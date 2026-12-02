use cw_tkdf::{eval_tree_ct, parse_rational_ct, U192};
use dudect_bencher::{ctbench_main, rand::Rng, BenchRng, Class, CtRunner};
use hmac::{Hmac, Mac};
use sha2::Sha256;

fn hmac_sha256(k: &[u8; 32], m: &[u8]) -> [u8; 32] {
    let mut mac = <Hmac<Sha256> as Mac>::new_from_slice(k).unwrap();
    mac.update(m);
    mac.finalize().into_bytes().into()
}
fn add192(a: U192, b: U192) -> U192 {
    let s0 = (a[0] as u128) + (b[0] as u128);
    let s1 = (a[1] as u128) + (b[1] as u128) + (s0 >> 64);
    [s0 as u64, s1 as u64, ((a[2] as u128) + (b[2] as u128) + (s1 >> 64)) as u64]
}
fn fib(n: usize) -> U192 {
    let (mut a, mut b) = ([1, 0, 0], [1, 0, 0]);
    for _ in 2..n {
        let c = add192(a, b);
        a = b;
        b = c;
    }
    b
}

fn ct_parse_and_eval(runner: &mut CtRunner, rng: &mut BenchRng) {
    let (f258, f257) = (fib(258), fib(257));
    let root = [0x42u8; 32];
    let dummy = [0x99u8; 32];
    let tid = [0x11u8; 32];
    let mut inputs = Vec::with_capacity(2000);
    let mut classes = Vec::with_capacity(2000);
    for _ in 0..2000 {
        if rng.gen::<bool>() {
            inputs.push(([1, 0, 0], [1, 0, 0]));
            classes.push(Class::Left);
        } else {
            inputs.push((f258, f257));
            classes.push(Class::Right);
        }
    }
    for (class, (a, b)) in classes.into_iter().zip(inputs.into_iter()) {
        runner.run_one(class, || {
            let p = parse_rational_ct(a, b, 256).unwrap();
            eval_tree_ct(hmac_sha256, &root, &dummy, &tid, 1, 256, &p)
        });
    }
}

ctbench_main!(ct_parse_and_eval);
