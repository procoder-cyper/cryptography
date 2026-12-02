use criterion::{black_box, criterion_group, criterion_main, Criterion};
use cw_tkdf::{compute_cache_key, eval_tree_ct, parse_rational_ct, CwPprf, Hasher32, NodeCapCache, U192};
use hmac::{Hmac, Mac};
use sha2::{Digest, Sha256};
use tiny_keccak::{Hasher, Kmac};

struct Sha256Hasher(Sha256);
impl Hasher32 for Sha256Hasher {
    fn update(&mut self, data: &[u8]) { self.0.update(data); }
    fn finalize(self) -> [u8; 32] { self.0.finalize().into() }
}
fn hmac_sha256(k: &[u8; 32], m: &[u8]) -> [u8; 32] {
    let mut mac = <Hmac<Sha256> as Mac>::new_from_slice(k).unwrap();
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
fn add192(a: U192, b: U192) -> U192 {
    let s0 = (a[0] as u128) + (b[0] as u128);
    let s1 = (a[1] as u128) + (b[1] as u128) + (s0 >> 64);
    [s0 as u64, s1 as u64, ((a[2] as u128) + (b[2] as u128) + (s1 >> 64)) as u64]
}
fn fib(n: usize) -> U192 { let (mut a, mut b) = ([1,0,0],[1,0,0]); for _ in 2..n { let c = add192(a,b); a=b; b=c; } b }

fn bench_suite(c: &mut Criterion) {
    let (f258, f257) = (fib(258), fib(257));
    let p53 = parse_rational_ct([5,0,0], [3,0,0], 256).unwrap();
    let root = [0x42u8; 32]; let dummy = [0x99u8; 32]; let tid = [0x11u8; 32];

    c.bench_function("parse_rational_ct_depth0", |b| b.iter(|| parse_rational_ct(black_box([1,0,0]), black_box([1,0,0]), 256)));
    c.bench_function("parse_rational_ct_depth256", |b| b.iter(|| parse_rational_ct(black_box(f258), black_box(f257), 256)));
    c.bench_function("cold_eval_tree_ct_hmac_256", |b| b.iter(|| eval_tree_ct(hmac_sha256, &root, &dummy, &tid, 1, 256, black_box(&p53))));
    c.bench_function("cold_eval_tree_ct_kmac_256", |b| b.iter(|| eval_tree_ct(kmac256, &root, &dummy, &tid, 1, 256, black_box(&p53))));
    c.bench_function("baseline_flat_hkdf_1prf", |b| b.iter(|| hmac_sha256(black_box(&root), black_box(&[0u8; 116]))));
    c.bench_function("baseline_binary_trie_256", |b| b.iter(|| {
        let mut s = root;
        for step in 0..256u16 { s = hmac_sha256(&s, black_box(&[step as u8; 116])); }
        s
    }));

    let ck = compute_cache_key(Sha256Hasher(Sha256::new()), 0x01, 1, b"sub", b"C").unwrap();
    let mut cache = NodeCapCache::<8>::new();
    cache.insert(ck, 0x01, 1, p53, [0x55; 32]).unwrap();
    c.bench_function("hot_nodecap_cache_m1_msgkey", |b| b.iter(|| {
        let nk = cache.get(black_box(&ck), 0x01, 1).unwrap();
        hmac_sha256(&nk, black_box(&[0u8; 116]))
    }));
    c.bench_function("pprf_puncture_point_depth3", |b| b.iter(|| {
        let mut p = CwPprf::<16, 16>::new(tid, 1, 256, root).unwrap();
        p.puncture(hmac_sha256, black_box(&p53), false).unwrap();
    }));
}
criterion_group!(benches, bench_suite);
criterion_main!(benches);
