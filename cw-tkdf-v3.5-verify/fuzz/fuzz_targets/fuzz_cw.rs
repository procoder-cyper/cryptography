#![no_main]
use cw_tkdf::{
    compute_cache_key, eval_tree_ct, parse_rational_ct, u192_from_be_slice,
    validate_cw_path_fixed_ct, CwPathFixed, CwPprf, Hasher32, NodeCapCache,
};
use libfuzzer_sys::fuzz_target;

struct ToyHash([u8; 32], usize);
impl Hasher32 for ToyHash {
    fn update(&mut self, d: &[u8]) { for &b in d { let i = self.1 & 31; self.0[i] = self.0[i].wrapping_add(b).rotate_left(3) ^ (self.1 as u8); self.1 += 1; } }
    fn finalize(self) -> [u8; 32] { self.0 }
}
fn fuzz_prf(k: &[u8; 32], m: &[u8]) -> [u8; 32] {
    let mut o = *k;
    for (i, &x) in m.iter().enumerate() { o[i & 31] = o[i & 31].wrapping_add(x).rotate_left(3) ^ (i as u8); }
    o
}

fuzz_target!(|data: &[u8]| {
    if data.len() < 48 { return; }
    let d_cfg = u16::from_be_bytes([data[0], data[1]]) % 260;
    let a_len = (data[2] as usize) % 26;
    let b_len = (data[3] as usize) % 26;
    if 4 + a_len + b_len <= data.len() {
        if let (Some(a), Some(b)) = (u192_from_be_slice(&data[4..4+a_len]), u192_from_be_slice(&data[4+a_len..4+a_len+b_len])) {
            if let Some(p) = parse_rational_ct(a, b, d_cfg) {
                assert_eq!(validate_cw_path_fixed_ct(&p, d_cfg), 1);
                let _ = eval_tree_ct(fuzz_prf, &[1;32], &[2;32], &[3;32], 1, d_cfg, &p);
            }
        }
    }
    let mut bits = [0u8; 32];
    bits.copy_from_slice(&data[16..48]);
    let raw = CwPathFixed { depth: u16::from_be_bytes([data[4], data[5]]), bits };
    let valid = validate_cw_path_fixed_ct(&raw, d_cfg);
    assert_eq!(eval_tree_ct(fuzz_prf, &[1;32], &[2;32], &[3;32], 1, d_cfg, &raw).is_some(), valid == 1);

    if let Ok(mut pprf) = CwPprf::<16, 16>::new([3;32], 1, d_cfg.min(256), [1;32]) {
        let _ = pprf.eval_base(fuzz_prf, &raw);
        let _ = pprf.puncture(fuzz_prf, &raw, (data[6] & 1) == 1);
        let _ = pprf.eval_base(fuzz_prf, &raw);
    }
    let mut cache = NodeCapCache::<4>::new();
    let ck1 = compute_cache_key(ToyHash([0;32],0), 0x01, 1, b"s", &data[..16]).unwrap();
    let ck2 = compute_cache_key(ToyHash([0;32],0), 0x02, 1, b"s", &data[..16]).unwrap();
    if valid == 1 && raw.depth <= 256 {
        let _ = cache.insert(ck1, 0x01, 1, raw, [0xAA; 32]);
        let _ = cache.insert(ck2, 0x02, 1, raw, [0xBB; 32]);
        assert_ne!(cache.get(&ck1, 0x01, 1), cache.get(&ck2, 0x02, 1));
        cache.evict_path(0x01, &raw, true);
        assert!(cache.get(&ck1, 0x01, 1).is_none());
    }
});
