use aes_gcm_siv::{aead::{Aead, Payload}, Aes256GcmSiv, KeyInit, Nonce};
use cw_tkdf::{
    compute_cache_key, ct_eq32, eval_tree_ct, parse_rational_ct, CwPprf, Hasher32, NodeCapCache, WIRE_VERSION,
};
use hmac::{Hmac, Mac};
use sha2::{Digest, Sha256};
use tiny_keccak::{Hasher, Kmac};

struct Sha256Hasher(Sha256);
impl Hasher32 for Sha256Hasher {
    fn update(&mut self, data: &[u8]) { self.0.update(data); }
    fn finalize(self) -> [u8; 32] { self.0.finalize().into() }
}

fn hmac_sha256(k: &[u8; 32], m: &[u8]) -> [u8; 32] {
    let mut mac = <Hmac<Sha256> as Mac>::new_from_slice(k).expect("32B key");
    mac.update(m);
    mac.finalize().into_bytes().into()
}
fn kmac256(k: &[u8; 32], m: &[u8]) -> [u8; 32] {
    let mut km = Kmac::v256(k, b"CW-TKDF-v3");
    km.update(m);
    let mut out = [0u8; 32];
    km.finalize(&mut out);
    out
}
fn encode_tlv(dom: &str, fields: &[(u8, &[u8])]) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(b"CWV3");
    out.extend_from_slice(&((fields.len() + 1) as u16).to_be_bytes());
    out.push(0x01); out.extend_from_slice(&(dom.len() as u32).to_be_bytes()); out.extend_from_slice(dom.as_bytes());
    for (t, v) in fields { out.push(*t); out.extend_from_slice(&(v.len() as u32).to_be_bytes()); out.extend_from_slice(v); }
    out
}
fn hex(b: &[u8]) -> String { b.iter().map(|x| format!("{:02x}", x)).collect() }

fn hte_siv_cmt_hedge_enc(k_eff: &[u8; 32], n: &[u8; 12], ad: &[u8], pt: &[u8]) -> Vec<u8> {
    let l1  = hmac_sha256(k_eff, &encode_tlv("CW-TKDF-v3/AEAD-HTE-1",   &[(0x02, n), (0x02, ad)]));
    let p1  = hmac_sha256(&l1,   &encode_tlv("CW-TKDF-v3/AEAD-RTC-P-1", &[(0x02, n)]));
    let lp1 = hmac_sha256(&l1,   &encode_tlv("CW-TKDF-v3/AEAD-RTC-L-1", &[(0x02, n)]));
    let l2  = kmac256(k_eff,     &encode_tlv("CW-TKDF-v3/AEAD-HTE-2",   &[(0x02, n), (0x02, ad)]));
    let p2  = kmac256(&l2,       &encode_tlv("CW-TKDF-v3/AEAD-RTC-P-2", &[(0x02, n)]));
    let lp2 = kmac256(&l2,       &encode_tlv("CW-TKDF-v3/AEAD-RTC-L-2", &[(0x02, n)]));
    let mut lp = [0u8; 32];
    for i in 0..32 { lp[i] = lp1[i] ^ lp2[i]; }
    let cipher = Aes256GcmSiv::new_from_slice(&lp).unwrap();
    let mut ct = cipher.encrypt(Nonce::from_slice(n), Payload { msg: pt, aad: b"" }).unwrap();
    let t_siv = &ct[ct.len() - 16..];
    let t1 = hmac_sha256(&p1, &encode_tlv("CW-TKDF-v3/AEAD-CMT-1", &[(0x02, t_siv)]));
    let t2 = kmac256(&p2,     &encode_tlv("CW-TKDF-v3/AEAD-CMT-2", &[(0x02, t_siv)]));
    ct.extend_from_slice(&t1);
    ct.extend_from_slice(&t2);
    ct
}
fn hte_siv_cmt_hedge_dec(k_eff: &[u8; 32], n: &[u8; 12], ad: &[u8], ct: &[u8]) -> Option<Vec<u8>> {
    if ct.len() < 80 { return None; }
    let (siv_ct, tags) = ct.split_at(ct.len() - 64);
    let (t1_in, t2_in): ([u8; 32], [u8; 32]) = (tags[0..32].try_into().ok()?, tags[32..64].try_into().ok()?);
    let t_siv = &siv_ct[siv_ct.len() - 16..];
    let l1  = hmac_sha256(k_eff, &encode_tlv("CW-TKDF-v3/AEAD-HTE-1",   &[(0x02, n), (0x02, ad)]));
    let p1  = hmac_sha256(&l1,   &encode_tlv("CW-TKDF-v3/AEAD-RTC-P-1", &[(0x02, n)]));
    let lp1 = hmac_sha256(&l1,   &encode_tlv("CW-TKDF-v3/AEAD-RTC-L-1", &[(0x02, n)]));
    let l2  = kmac256(k_eff,     &encode_tlv("CW-TKDF-v3/AEAD-HTE-2",   &[(0x02, n), (0x02, ad)]));
    let p2  = kmac256(&l2,       &encode_tlv("CW-TKDF-v3/AEAD-RTC-P-2", &[(0x02, n)]));
    let lp2 = kmac256(&l2,       &encode_tlv("CW-TKDF-v3/AEAD-RTC-L-2", &[(0x02, n)]));
    let t1_exp = hmac_sha256(&p1, &encode_tlv("CW-TKDF-v3/AEAD-CMT-1", &[(0x02, t_siv)]));
    let t2_exp = kmac256(&p2,     &encode_tlv("CW-TKDF-v3/AEAD-CMT-2", &[(0x02, t_siv)]));
    if (ct_eq32(&t1_in, &t1_exp) & ct_eq32(&t2_in, &t2_exp)) == 0 { return None; }
    let mut lp = [0u8; 32];
    for i in 0..32 { lp[i] = lp1[i] ^ lp2[i]; }
    let cipher = Aes256GcmSiv::new_from_slice(&lp).unwrap();
    cipher.decrypt(Nonce::from_slice(n), Payload { msg: siv_ct, aad: b"" }).ok()
}

#[test]
fn generate_real_kats_and_tamper_checks() {
    let p53 = parse_rational_ct([5,0,0], [3,0,0], 256).unwrap();
    let root = [0x42u8; 32]; let dummy = [0x99u8; 32]; let tid = [0x11u8; 32];
    let b_sha2 = eval_tree_ct(hmac_sha256, &root, &dummy, &tid, 1, 256, &p53).unwrap();
    let b_kmac = eval_tree_ct(kmac256,     &root, &dummy, &tid, 1, 256, &p53).unwrap();
    let mut pprf = CwPprf::<16, 16>::new(tid, 1, 256, root).unwrap();
    assert_eq!(pprf.eval_base(hmac_sha256, &p53).unwrap(), b_sha2);
    pprf.puncture(hmac_sha256, &p53, false).unwrap();
    assert!(pprf.eval_base(hmac_sha256, &p53).is_none());

    let mut k_eff = [0u8; 32];
    for i in 0..32 { k_eff[i] = b_sha2[i] ^ b_kmac[i]; }
    let nonce = [0,0,0,1, 0,0,0,0,0,0,0,7];
    let ad = encode_tlv("CW-TKDF-v3/AEAD-AD", &[(0x04, &WIRE_VERSION.to_be_bytes()), (0x02, b"kat-ad")]);
    let pt = b"CW-TKDF v3.5 committing MRAE vector";
    let ct = hte_siv_cmt_hedge_enc(&k_eff, &nonce, &ad, pt);
    assert_eq!(hte_siv_cmt_hedge_dec(&k_eff, &nonce, &ad, &ct).unwrap(), pt);

    // Mandatory 1-bit tamper rejection across C_raw, T_siv, T_cmt^(1), T_cmt^(2)
    for &idx in &[0usize, pt.len() + 4, ct.len() - 60, ct.len() - 4] {
        let mut bad = ct.clone();
        bad[idx] ^= 0x01;
        assert!(hte_siv_cmt_hedge_dec(&k_eff, &nonce, &ad, &bad).is_none(), "tamper at {} accepted", idx);
    }

    let ck_r1 = compute_cache_key(Sha256Hasher(Sha256::new()), 0x11, 1, b"sub", b"C").unwrap();
    let ck_r2 = compute_cache_key(Sha256Hasher(Sha256::new()), 0x12, 1, b"sub", b"C").unwrap();
    let mut cache = NodeCapCache::<4>::new();
    cache.insert(ck_r1, 0x11, 1, p53, b_sha2).unwrap();
    cache.insert(ck_r2, 0x12, 1, p53, b_kmac).unwrap();
    assert_ne!(cache.get(&ck_r1, 0x11, 1).unwrap(), cache.get(&ck_r2, 0x12, 1).unwrap());

    println!("KAT_VERSION=0x{:04x}", WIRE_VERSION);
    println!("KAT_B_5_3_HMAC_SHA256={}", hex(&b_sha2));
    println!("KAT_B_5_3_KMAC256={}", hex(&b_kmac));
    println!("KAT_HTE_SIV_CMT_HEDGE_CT={}", hex(&ct));
}
