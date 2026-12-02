#![no_std]
use core::{hint::black_box, ptr::write_volatile, sync::atomic::{compiler_fence, Ordering}};

pub type U192 = [u64; 3]; // little-endian [lo, mid, hi]
pub const WIRE_VERSION: u16 = 0x0304;

pub trait Hasher32 {
    fn update(&mut self, data: &[u8]);
    fn finalize(self) -> [u8; 32];
}

#[inline(never)]
pub fn ct_zeroize_bytes(b: &mut [u8]) {
    for x in b.iter_mut() { unsafe { write_volatile(x, 0); } }
    compiler_fence(Ordering::SeqCst);
}
#[inline(never)]
pub fn ct_zeroize_u64s(w: &mut [u64]) {
    for x in w.iter_mut() { unsafe { write_volatile(x, 0); } }
    compiler_fence(Ordering::SeqCst);
}
#[inline(always)] fn ct_mask8(c: u8) -> u8 { black_box(0u8.wrapping_sub(black_box(c) & 1)) }
#[inline(always)] fn ct_mask64(c: u8) -> u64 { black_box(0u64.wrapping_sub((black_box(c) & 1) as u64)) }
#[inline(always)] fn ct_sel8(c: u8, a: u8, b: u8) -> u8 { let m = ct_mask8(c); (a & m) | (b & !m) }
#[inline(always)] fn ct_sel192(c: u8, a: U192, b: U192) -> U192 {
    let m = ct_mask64(c);
    [(a[0] & m) | (b[0] & !m), (a[1] & m) | (b[1] & !m), (a[2] & m) | (b[2] & !m)]
}
#[inline(always)] fn ct_sel32(c: u8, a: &[u8; 32], b: &[u8; 32]) -> [u8; 32] {
    let mut o = [0u8; 32];
    for i in 0..32 { o[i] = ct_sel8(c, a[i], b[i]); }
    o
}
#[inline(always)] pub fn ct_eq32(a: &[u8; 32], b: &[u8; 32]) -> u8 {
    let mut d = 0u8;
    for i in 0..32 { d |= a[i] ^ b[i]; }
    let d = black_box(d as u32);
    (((d | d.wrapping_neg()) >> 31) ^ 1) as u8
}
#[inline(always)] fn ct_eq192(a: U192, b: U192) -> u8 {
    let d = black_box((a[0] ^ b[0]) | (a[1] ^ b[1]) | (a[2] ^ b[2]));
    (((d | d.wrapping_neg()) >> 63) ^ 1) as u8
}
#[inline(always)] fn ct_sub_borrow64(a: u64, b: u64, bin: u64) -> (u64, u64) {
    let d = (a as u128).wrapping_sub(b as u128).wrapping_sub(bin as u128);
    (d as u64, ((d >> 127) & 1) as u64)
}
#[inline(always)] fn ct_sub192(a: U192, b: U192) -> U192 {
    let (r0, b0) = ct_sub_borrow64(a[0], b[0], 0);
    let (r1, b1) = ct_sub_borrow64(a[1], b[1], b0);
    let (r2, _)  = ct_sub_borrow64(a[2], b[2], b1);
    [r0, r1, r2]
}
#[inline(always)] fn ct_gt192(a: U192, b: U192) -> u8 {
    let (_, b0) = ct_sub_borrow64(b[0], a[0], 0);
    let (_, b1) = ct_sub_borrow64(b[1], a[1], b0);
    let (_, b2) = ct_sub_borrow64(b[2], a[2], b1);
    b2 as u8
}
#[inline(always)] fn ct_lt16(a: u16, b: u16) -> u8 { (((a as u32).wrapping_sub(b as u32) >> 31) & 1) as u8 }
#[inline(always)] fn ct_le16(a: u16, b: u16) -> u8 { ct_lt16(b, a) ^ 1 }

/// CONSTANT-TIME parser for fixed 23-byte big-endian integers strictly in [1, 2^178 - 1].
pub fn u192_from_be23_ct(b: &[u8; 23]) -> Option<U192> {
    let mut t = [0u8; 24];
    t[1..24].copy_from_slice(b);
    let hi  = u64::from_be_bytes([t[0],  t[1],  t[2],  t[3],  t[4],  t[5],  t[6],  t[7]]);
    let mid = u64::from_be_bytes([t[8],  t[9],  t[10], t[11], t[12], t[13], t[14], t[15]]);
    let lo  = u64::from_be_bytes([t[16], t[17], t[18], t[19], t[20], t[21], t[22], t[23]]);
    ct_zeroize_bytes(&mut t);
    let v = [lo, mid, hi];
    let ok = (ct_eq192(v, [0, 0, 0]) ^ 1) & ct_eq192([hi >> 50, 0, 0], [0, 0, 0]);
    if black_box(ok) == 1 { Some(v) } else { None }
}

/// PUBLIC-LENGTH minimal big-endian slice parser (rejects empty, >23B, leading 0x00, or >= 2^178).
pub fn u192_from_be_slice(s: &[u8]) -> Option<U192> {
    if s.is_empty() || s.len() > 23 || s[0] == 0 { return None; }
    let mut b = [0u8; 23];
    b[23 - s.len()..23].copy_from_slice(s);
    let r = u192_from_be23_ct(&b);
    ct_zeroize_bytes(&mut b);
    r
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CwPathFixed { pub depth: u16, pub bits: [u8; 32] }

#[inline(always)] fn get_bit(p: &CwPathFixed, i: u16) -> u8 { (p.bits[(i >> 3) as usize] >> (7 - (i & 7))) & 1 }
pub fn is_path_prefix(a: &CwPathFixed, b: &CwPathFixed) -> bool {
    if a.depth > b.depth { return false; }
    for i in 0..a.depth { if get_bit(a, i) != get_bit(b, i) { return false; } }
    true
}

/// CONSTANT-TIME validation: checks depth <= d_cfg <= 256 and every trailing bit j >= depth is 0.
pub fn validate_cw_path_fixed_ct(p: &CwPathFixed, d_cfg: u16) -> u8 {
    let mut err = 0u8;
    for j in 0..256u16 { err |= get_bit(p, j) & (ct_lt16(j, p.depth) ^ 1); }
    ct_le16(p.depth, d_cfg) & ct_le16(d_cfg, 256) & (err ^ 1)
}

/// CONSTANT-TIME Calkin-Wilf rational parser: fixed 256 subtractive steps + 8-stage barrel shift.
pub fn parse_rational_ct(a: U192, b: U192, d_cfg: u16) -> Option<CwPathFixed> {
    let ok = (ct_eq192(a, [0, 0, 0]) ^ 1) & (ct_eq192(b, [0, 0, 0]) ^ 1)
        & ct_eq192([a[2] >> 50, 0, 0], [0, 0, 0]) & ct_eq192([b[2] >> 50, 0, 0], [0, 0, 0])
        & ct_le16(d_cfg, 256);
    let (mut ca, mut cb, mut rev, mut d, mut done) = (a, b, [0u8; 256], 0u16, 0u8);
    for i in 0..256 {
        let eq = ct_eq192(ca, cb); let gt = ct_gt192(ca, cb);
        done |= eq; let act = 1 ^ done;
        let na = ct_sel192(gt, ct_sub192(ca, cb), ca);
        let nb = ct_sel192(gt, cb, ct_sub192(cb, ca));
        ca = ct_sel192(act, na, ca); cb = ct_sel192(act, nb, cb);
        rev[i] = gt & act; d = d.wrapping_add(act as u16);
    }
    let valid = ok & ct_eq192(ca, [1, 0, 0]) & ct_eq192(cb, [1, 0, 0]) & ct_le16(d, d_cfg);
    let mut buf = [0u8; 256];
    for k in 0..256 { buf[k] = rev[255 - k]; }
    let shift = 256u16.wrapping_sub(d) & 0xFF;
    let mut nx = [0u8; 256];
    for s in 0..8 {
        let step = 1usize << s; let ds = ((shift >> s) & 1) as u8;
        for k in 0..256 { nx[k] = ct_sel8(ds, if k + step < 256 { buf[k + step] } else { 0 }, buf[k]); }
        buf = nx;
    }
    let mut bits = [0u8; 32];
    for i in 0..32 { for j in 0..8 { bits[i] |= buf[8 * i + j] << (7 - j); } }
    ct_zeroize_u64s(&mut ca); ct_zeroize_u64s(&mut cb);
    ct_zeroize_bytes(&mut rev); ct_zeroize_bytes(&mut buf); ct_zeroize_bytes(&mut nx);
    if black_box(valid) == 1 { Some(CwPathFixed { depth: d, bits }) }
    else { ct_zeroize_bytes(&mut bits); None }
}

pub fn encode_child_fixed(tid: &[u8; 32], ep: u64, p: &CwPathFixed) -> [u8; 116] {
    let mut o = [0u8; 116];
    o[0..4].copy_from_slice(b"CWV3"); o[4..6].copy_from_slice(&4u16.to_be_bytes());
    o[6] = 0x01; o[7..11].copy_from_slice(&16u32.to_be_bytes()); o[11..27].copy_from_slice(b"CW-TKDF-v3/CHILD");
    o[27] = 0x02; o[28..32].copy_from_slice(&32u32.to_be_bytes()); o[32..64].copy_from_slice(tid);
    o[64] = 0x03; o[65..69].copy_from_slice(&8u32.to_be_bytes()); o[69..77].copy_from_slice(&ep.to_be_bytes());
    o[77] = 0x05; o[78..82].copy_from_slice(&34u32.to_be_bytes()); o[82..84].copy_from_slice(&p.depth.to_be_bytes());
    o[84..116].copy_from_slice(&p.bits);
    o
}

pub fn encode_nodebase_fixed(tid: &[u8; 32], ep: u64, p: &CwPathFixed) -> [u8; 119] {
    let mut o = [0u8; 119];
    o[0..4].copy_from_slice(b"CWV3"); o[4..6].copy_from_slice(&4u16.to_be_bytes());
    o[6] = 0x01; o[7..11].copy_from_slice(&19u32.to_be_bytes()); o[11..30].copy_from_slice(b"CW-TKDF-v3/NODEBASE");
    o[30] = 0x02; o[31..35].copy_from_slice(&32u32.to_be_bytes()); o[35..67].copy_from_slice(tid);
    o[67] = 0x03; o[68..72].copy_from_slice(&8u32.to_be_bytes()); o[72..80].copy_from_slice(&ep.to_be_bytes());
    o[80] = 0x05; o[81..85].copy_from_slice(&34u32.to_be_bytes()); o[85..87].copy_from_slice(&p.depth.to_be_bytes());
    o[87..119].copy_from_slice(&p.bits);
    o
}

/// SECURITY CONTRACT — CONSTANT-TIME (DEPTH-BLIND):
/// Always executes exactly `d_cfg` fixed-116B CHILD PRFs + 1 fixed-119B NODEBASE PRF.
/// Safe for secret paths `p` (requires `prf` to be constant-time for fixed-length inputs).
pub fn eval_tree_ct<F>(prf: F, root: &[u8; 32], dummy: &[u8; 32], tid: &[u8; 32], ep: u64, d_cfg: u16, p: &CwPathFixed) -> Option<[u8; 32]>
where F: Fn(&[u8; 32], &[u8]) -> [u8; 32] {
    if black_box(validate_cw_path_fixed_ct(p, d_cfg)) == 0 { return None; }
    let (mut sr, mut sd, mut pre) = (*root, *dummy, [0u8; 32]);
    let (mut sin, mut snx, mut msg) = ([0u8; 32], [0u8; 32], [0u8; 116]);
    for step in 0..d_cfg {
        let inp = ct_lt16(step, p.depth);
        let bit = get_bit(p, step);
        pre[(step >> 3) as usize] |= (bit & inp) << (7 - (step & 7));
        sin = ct_sel32(inp, &sr, &sd);
        msg = encode_child_fixed(tid, ep, &CwPathFixed { depth: step + 1, bits: pre });
        snx = prf(&sin, &msg);
        sr = ct_sel32(inp, &snx, &sr);
        sd = ct_sel32(inp, &sd, &snx);
    }
    let mut bmsg = encode_nodebase_fixed(tid, ep, p);
    let out = prf(&sr, &bmsg);
    ct_zeroize_bytes(&mut sr); ct_zeroize_bytes(&mut sd); ct_zeroize_bytes(&mut pre);
    ct_zeroize_bytes(&mut sin); ct_zeroize_bytes(&mut snx); ct_zeroize_bytes(&mut msg); ct_zeroize_bytes(&mut bmsg);
    Some(out)
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PprfErr { InvalidPath, CapacityExceeded }

/// SECURITY CONTRACT — PUBLIC-PATH VARIABLE-TIME API:
/// `CwPprf::eval_base` and `CwPprf::puncture` branch on path depth and set membership.
/// MUST ONLY be used on public paths; for secret paths use `eval_tree_ct`.
pub struct CwPprf<const MAX_S: usize, const MAX_B: usize> {
    tid: [u8; 32], ep: u64, d_cfg: u16,
    seeds: [Option<(CwPathFixed, [u8; 32])>; MAX_S],
    bases: [Option<(CwPathFixed, [u8; 32])>; MAX_B],
}
impl<const MAX_S: usize, const MAX_B: usize> Drop for CwPprf<MAX_S, MAX_B> {
    fn drop(&mut self) { self.zeroize_all(); }
}
impl<const MAX_S: usize, const MAX_B: usize> CwPprf<MAX_S, MAX_B> {
    pub fn new(tid: [u8; 32], ep: u64, d_cfg: u16, mut root_seed: [u8; 32]) -> Result<Self, PprfErr> {
        if d_cfg > 256 || MAX_S == 0 {
            ct_zeroize_bytes(&mut root_seed);
            return Err(PprfErr::CapacityExceeded);
        }
        let mut s = Self { tid, ep, d_cfg, seeds: [None; MAX_S], bases: [None; MAX_B] };
        s.seeds[0] = Some((CwPathFixed { depth: 0, bits: [0u8; 32] }, root_seed));
        ct_zeroize_bytes(&mut root_seed);
        Ok(s)
    }
    fn child(p: &CwPathFixed, dir: u8) -> CwPathFixed {
        let mut c = *p;
        c.bits[(p.depth >> 3) as usize] |= (dir & 1) << (7 - (p.depth & 7));
        c.depth += 1;
        c
    }
    fn clr(slot: &mut Option<(CwPathFixed, [u8; 32])>) {
        if let Some((_, ref mut k)) = slot { ct_zeroize_bytes(k); }
        *slot = None;
    }
    pub fn counts(&self) -> (usize, usize) {
        (self.seeds.iter().filter(|x| x.is_some()).count(), self.bases.iter().filter(|x| x.is_some()).count())
    }
    pub fn zeroize_all(&mut self) {
        for x in &mut self.seeds { Self::clr(x); }
        for x in &mut self.bases { Self::clr(x); }
    }
    pub fn eval_base<F>(&self, prf: F, q: &CwPathFixed) -> Option<[u8; 32]>
    where F: Fn(&[u8; 32], &[u8]) -> [u8; 32] {
        if validate_cw_path_fixed_ct(q, self.d_cfg) == 0 { return None; }
        for e in self.bases.iter().flatten() { if e.0 == *q { return Some(e.1); } }
        for e in self.seeds.iter().flatten() {
            if is_path_prefix(&e.0, q) {
                let (mut u, mut cur) = (e.0, e.1);
                while u.depth < q.depth {
                    let nu = Self::child(&u, get_bit(q, u.depth));
                    let mut m = encode_child_fixed(&self.tid, self.ep, &nu);
                    let nk = prf(&cur, &m);
                    ct_zeroize_bytes(&mut cur); ct_zeroize_bytes(&mut m);
                    cur = nk; u = nu;
                }
                let mut bm = encode_nodebase_fixed(&self.tid, self.ep, q);
                let out = prf(&cur, &bm);
                ct_zeroize_bytes(&mut cur); ct_zeroize_bytes(&mut bm);
                return Some(out);
            }
        }
        None
    }
    pub fn puncture<F>(&mut self, prf: F, ps: &CwPathFixed, subtree: bool) -> Result<(), PprfErr>
    where F: Fn(&[u8; 32], &[u8]) -> [u8; 32] {
        if validate_cw_path_fixed_ct(ps, self.d_cfg) == 0 { return Err(PprfErr::InvalidPath); }
        if let Some(i) = self.bases.iter().position(|e| matches!(e, Some((p, _)) if *p == *ps)) {
            Self::clr(&mut self.bases[i]);
            if subtree {
                for x in &mut self.bases { if matches!(x, Some((p, _)) if is_path_prefix(ps, p)) { Self::clr(x); } }
                for x in &mut self.seeds { if matches!(x, Some((p, _)) if is_path_prefix(ps, p)) { Self::clr(x); } }
            }
            return Ok(());
        }
        if let Some(si) = self.seeds.iter().position(|e| matches!(e, Some((s, _)) if is_path_prefix(s, ps))) {
            // Pre-copy capacity validation using ONLY public depth (zero secret copy on error)
            let sp_depth = self.seeds[si].as_ref().unwrap().0.depth;
            let st = (ps.depth - sp_depth) as usize;
            let add_s = st + if !subtree && ps.depth < self.d_cfg { 2 } else { 0 };
            let free_s = self.seeds.iter().filter(|x| x.is_none()).count() + 1;
            let free_b = self.bases.iter().filter(|x| x.is_none()).count();
            if add_s > free_s || st > free_b { return Err(PprfErr::CapacityExceeded); }
            let (mut u, mut cur) = self.seeds[si].unwrap();
            Self::clr(&mut self.seeds[si]);
            while u.depth < ps.depth {
                let b = get_bit(ps, u.depth);
                let mut bm = encode_nodebase_fixed(&self.tid, self.ep, &u);
                let bu = prf(&cur, &bm); ct_zeroize_bytes(&mut bm);
                let bs = self.bases.iter().position(|x| x.is_none()).unwrap();
                self.bases[bs] = Some((u, bu));
                let sbp = Self::child(&u, b ^ 1);
                let mut sm = encode_child_fixed(&self.tid, self.ep, &sbp);
                let sbk = prf(&cur, &sm); ct_zeroize_bytes(&mut sm);
                let ss = self.seeds.iter().position(|x| x.is_none()).unwrap();
                self.seeds[ss] = Some((sbp, sbk));
                let np = Self::child(&u, b);
                let mut nm = encode_child_fixed(&self.tid, self.ep, &np);
                let nk = prf(&cur, &nm); ct_zeroize_bytes(&mut nm);
                ct_zeroize_bytes(&mut cur); cur = nk; u = np;
            }
            if !subtree && ps.depth < self.d_cfg {
                for dir in 0..=1u8 {
                    let cp = Self::child(ps, dir);
                    let mut cm = encode_child_fixed(&self.tid, self.ep, &cp);
                    let ck = prf(&cur, &cm); ct_zeroize_bytes(&mut cm);
                    let sl = self.seeds.iter().position(|x| x.is_none()).unwrap();
                    self.seeds[sl] = Some((cp, ck));
                }
            }
            ct_zeroize_bytes(&mut cur);
            return Ok(());
        }
        if subtree {
            for x in &mut self.bases { if matches!(x, Some((p, _)) if is_path_prefix(ps, p)) { Self::clr(x); } }
            for x in &mut self.seeds { if matches!(x, Some((p, _)) if is_path_prefix(ps, p)) { Self::clr(x); } }
        }
        Ok(())
    }
}

/// Sec. 4.5 Role-Safe Hot-Path `NodeCapCache` Key Computation (uses tag 0x0A UINT8).
pub fn compute_cache_key<H: Hasher32>(
    mut hasher: H, role_id: u8, active_epoch: u64, sub_app_id: &[u8], tree_tuple_list: &[u8],
) -> Option<[u8; 32]> {
    let sub_len = u32::try_from(sub_app_id.len()).ok()?;
    let ttl_len = u32::try_from(tree_tuple_list.len()).ok()?;
    hasher.update(b"CWV3");
    hasher.update(&5u16.to_be_bytes());
    hasher.update(&[0x01]); hasher.update(&20u32.to_be_bytes()); hasher.update(b"CW-TKDF-v3/CACHE-KEY");
    hasher.update(&[0x0A]); hasher.update(&1u32.to_be_bytes());  hasher.update(&[role_id]);
    hasher.update(&[0x03]); hasher.update(&8u32.to_be_bytes());  hasher.update(&active_epoch.to_be_bytes());
    hasher.update(&[0x02]); hasher.update(&sub_len.to_be_bytes()); hasher.update(sub_app_id);
    hasher.update(&[0x07]); hasher.update(&ttl_len.to_be_bytes()); hasher.update(tree_tuple_list);
    Some(hasher.finalize())
}

#[derive(Clone, Copy)]
struct NodeCapSlot { cache_key: [u8; 32], role_id: u8, active_epoch: u64, path: CwPathFixed, node_key: [u8; 32] }

/// SECURITY CONTRACT — PUBLIC-PATH HOT-PATH CACHE (Role-Isolated, Zeroize-on-Evict/Drop):
/// MUST ONLY be used for public paths. Keys are strictly segregated by (cache_key, role_id, active_epoch).
pub struct NodeCapCache<const CAP: usize> { slots: [Option<NodeCapSlot>; CAP], next_evict: usize }
impl<const CAP: usize> Drop for NodeCapCache<CAP> {
    fn drop(&mut self) { self.zeroize_all(); }
}
impl<const CAP: usize> NodeCapCache<CAP> {
    pub fn new() -> Self { Self { slots: [None; CAP], next_evict: 0 } }
    fn clr(slot: &mut Option<NodeCapSlot>) {
        if let Some(ref mut e) = slot {
            ct_zeroize_bytes(&mut e.node_key);
            ct_zeroize_bytes(&mut e.cache_key);
            ct_zeroize_bytes(&mut e.path.bits);
        }
        *slot = None;
    }
    pub fn zeroize_all(&mut self) { for s in &mut self.slots { Self::clr(s); } }
    pub fn len(&self) -> usize { self.slots.iter().filter(|x| x.is_some()).count() }
    pub fn insert(&mut self, cache_key: [u8; 32], role_id: u8, active_epoch: u64, path: CwPathFixed, mut node_key: [u8; 32]) -> Result<(), PprfErr> {
        if validate_cw_path_fixed_ct(&path, 256) == 0 { ct_zeroize_bytes(&mut node_key); return Err(PprfErr::InvalidPath); }
        if CAP == 0 { ct_zeroize_bytes(&mut node_key); return Err(PprfErr::CapacityExceeded); }
        for s in &mut self.slots {
            if let Some(ref mut e) = s {
                if e.role_id == role_id && e.active_epoch == active_epoch && ct_eq32(&e.cache_key, &cache_key) == 1 {
                    ct_zeroize_bytes(&mut e.node_key);
                    e.path = path; e.node_key = node_key;
                    ct_zeroize_bytes(&mut node_key);
                    return Ok(());
                }
            }
        }
        let idx = if let Some(i) = self.slots.iter().position(|x| x.is_none()) { i } else {
            let i = self.next_evict % CAP; self.next_evict = (i + 1) % CAP; Self::clr(&mut self.slots[i]); i
        };
        self.slots[idx] = Some(NodeCapSlot { cache_key, role_id, active_epoch, path, node_key });
        ct_zeroize_bytes(&mut node_key);
        Ok(())
    }
    pub fn get(&self, cache_key: &[u8; 32], role_id: u8, active_epoch: u64) -> Option<[u8; 32]> {
        for e in self.slots.iter().flatten() {
            if e.role_id == role_id && e.active_epoch == active_epoch && ct_eq32(&e.cache_key, cache_key) == 1 {
                return Some(e.node_key);
            }
        }
        None
    }
    pub fn flush_epoch(&mut self, role_id: u8, epoch: u64) {
        for s in &mut self.slots {
            if matches!(s, Some(e) if e.role_id == role_id && e.active_epoch == epoch) { Self::clr(s); }
        }
    }
    pub fn flush_all_for_epoch(&mut self, epoch: u64) {
        for s in &mut self.slots {
            if matches!(s, Some(e) if e.active_epoch == epoch) { Self::clr(s); }
        }
    }
    pub fn evict_path(&mut self, role_id: u8, path: &CwPathFixed, subtree: bool) {
        for s in &mut self.slots {
            let hit = match s {
                Some(e) if e.role_id == role_id => if subtree { is_path_prefix(path, &e.path) } else { e.path == *path },
                _ => false,
            };
            if hit { Self::clr(s); }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    struct ToyHash([u8; 32], usize);
    impl Hasher32 for ToyHash {
        fn update(&mut self, d: &[u8]) { for &b in d { let i = self.1 & 31; self.0[i] = self.0[i].wrapping_add(b).rotate_left(3) ^ (self.1 as u8); self.1 += 1; } }
        fn finalize(self) -> [u8; 32] { self.0 }
    }
    fn add192(a: U192, b: U192) -> U192 {
        let s0 = (a[0] as u128) + (b[0] as u128);
        let s1 = (a[1] as u128) + (b[1] as u128) + (s0 >> 64);
        [s0 as u64, s1 as u64, ((a[2] as u128) + (b[2] as u128) + (s1 >> 64)) as u64]
    }
    fn fib(n: usize) -> U192 { let (mut a, mut b) = ([1,0,0],[1,0,0]); for _ in 2..n { let c = add192(a,b); a=b; b=c; } b }
    fn test_prf(k: &[u8; 32], m: &[u8]) -> [u8; 32] { let mut o = *k; for (i, &x) in m.iter().enumerate() { o[i & 31] = o[i & 31].wrapping_add(x).rotate_left(3) ^ (i as u8); } o }

    #[test]
    fn kat_all() {
        assert_eq!(parse_rational_ct([1,0,0],[1,0,0],256).unwrap(), CwPathFixed { depth: 0, bits: [0; 32] });
        assert_eq!(parse_rational_ct([5,0,0],[3,0,0],256).unwrap().bits[0], 0xa0);
        assert_eq!(parse_rational_ct([1,0,0],[257,0,0],256).unwrap(), CwPathFixed { depth: 256, bits: [0x00; 32] });
        assert_eq!(parse_rational_ct([257,0,0],[1,0,0],256).unwrap(), CwPathFixed { depth: 256, bits: [0xff; 32] });
        assert_eq!(parse_rational_ct(fib(258),fib(257),256).unwrap(), CwPathFixed { depth: 256, bits: [0x55; 32] });
        assert_eq!(parse_rational_ct(fib(257),fib(258),256).unwrap(), CwPathFixed { depth: 256, bits: [0xaa; 32] });
        assert!(parse_rational_ct([1,0,0],[258,0,0],256).is_none());
        assert!(parse_rational_ct(fib(258),fib(259),256).is_none());
        assert!(parse_rational_ct([4,0,0],[6,0,0],256).is_none());
        let p53 = parse_rational_ct([5,0,0],[3,0,0],256).unwrap();
        let p21 = parse_rational_ct([2,0,0],[1,0,0],256).unwrap();
        let w = encode_child_fixed(&[0u8; 32], 1, &p53);
        assert_eq!(&w[0..6], b"CWV3\x00\x04");
        assert_eq!(&w[77..85], &[5, 0, 0, 0, 0x22, 0, 3, 0xa0]);
        assert!(eval_tree_ct(test_prf, &[7;32], &[9;32], &[0;32], 1, 257, &p53).is_none());
        let mut pk = CwPprf::<16, 16>::new([0;32], 1, 256, [7;32]).unwrap();
        assert_eq!(pk.eval_base(test_prf, &p53), eval_tree_ct(test_prf, &[7;32], &[9;32], &[0;32], 1, 256, &p53));
        pk.puncture(test_prf, &p53, false).unwrap();
        assert_eq!(pk.counts(), (5, 3));
        assert!(pk.eval_base(test_prf, &p53).is_none());
        pk.puncture(test_prf, &p21, true).unwrap();
        assert_eq!(pk.counts(), (1, 1));
        assert!(pk.eval_base(test_prf, &p21).is_none());
        // M3-v34 regression test: NodeCapCache role isolation + subtree eviction + epoch flush
        let mut cache = NodeCapCache::<8>::new();
        let ck1 = compute_cache_key(ToyHash([0;32],0), 0x01, 7, b"app", b"shared_C").unwrap();
        let ck2 = compute_cache_key(ToyHash([0;32],0), 0x02, 7, b"app", b"shared_C").unwrap();
        assert_ne!(ck1, ck2);
        cache.insert(ck1, 0x01, 7, p53, [0x11; 32]).unwrap();
        cache.insert(ck2, 0x02, 7, p53, [0x22; 32]).unwrap();
        let k1 = cache.get(&ck1, 0x01, 7).unwrap();
        let k2 = cache.get(&ck2, 0x02, 7).unwrap();
        assert_eq!(k1, [0x11; 32]); assert_eq!(k2, [0x22; 32]);
        assert!(cache.get(&ck1, 0x02, 7).is_none());
        cache.evict_path(0x01, &p21, true); // evicts 0x01's 5/3 (child of R=2/1) without touching 0x02
        assert!(cache.get(&ck1, 0x01, 7).is_none());
        assert_eq!(cache.get(&ck2, 0x02, 7).unwrap(), [0x22; 32]);
        cache.flush_epoch(0x02, 7);
        assert!(cache.get(&ck2, 0x02, 7).is_none());
    }
}
