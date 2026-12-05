require import AllCore SmtMap Distr Real FSet StdRing StdBigop StdOrder FelTactic.
import Bigreal BRA RealOrder RField.

type key32, nonce12, ad, msg, ctxt, tag16, dom, bits.
op dkey : key32 distr.
op dtag16 : tag16 distr.
op mlen : msg -> int.
op dctxt : int -> ctxt distr.
op N_TAG : int. (* 2^128 for 128-bit GCM-SIV tag *)
axiom N_TAG_pos : 0 < N_TAG.
axiom dkey_ll : is_lossless dkey.
axiom dtag16_ll : is_lossless dtag16.
axiom dctxt_ll n : is_lossless (dctxt n).
axiom dtag16_uni t : mu1 dtag16 t = 1%r / N_TAG%r.

op xor32 : key32 -> key32 -> key32.
op prf_sha2, prf_kmac : key32 -> bits -> key32.
op enc_hte  : dom -> nonce12 -> ad -> bits.
op enc_rtcp : dom -> nonce12 -> bits.
op enc_rtcl : dom -> nonce12 -> bits.
op enc_cmt  : dom -> tag16 -> bits.
op d_hte, d_p, d_l, d_cmt, d_hte1, d_hte2, d_p1, d_p2, d_l1, d_l2, d_cmt1, d_cmt2 : dom.
op gcm_siv_enc : key32 -> nonce12 -> msg -> ctxt * tag16.
op gcm_siv_dec : key32 -> nonce12 -> ctxt * tag16 -> msg option.
axiom dom_neq : d_p <> d_l.
axiom enc_hte_inj  d n1 a1 n2 a2 : enc_hte d n1 a1 = enc_hte d n2 a2 => n1 = n2 /\ a1 = a2.
axiom enc_rtcp_inj d n1 n2       : enc_rtcp d n1 = enc_rtcp d n2 => n1 = n2.
axiom enc_cmt_inj  d t1 t2       : enc_cmt d t1 = enc_cmt d t2 => t1 = t2.
axiom enc_rtcp_rtcl_disj n1 n2   : enc_rtcp d_p n1 <> enc_rtcl d_l n2.

(* ===== 1. Hedged CMT-4 1-to-1 Collision Reduction ===== *)
op hedge_l1 k n a = prf_sha2 k (enc_hte d_hte1 n a).
op hedge_p1 k n a = prf_sha2 (hedge_l1 k n a) (enc_rtcp d_p1 n).
op hedge_k1 k n a = prf_sha2 (hedge_l1 k n a) (enc_rtcl d_l1 n).
op hedge_t1 k n a ts = prf_sha2 (hedge_p1 k n a) (enc_cmt d_cmt1 ts).
op hedge_l2 k n a = prf_kmac k (enc_hte d_hte2 n a).
op hedge_p2 k n a = prf_kmac (hedge_l2 k n a) (enc_rtcp d_p2 n).
op hedge_k2 k n a = prf_kmac (hedge_l2 k n a) (enc_rtcl d_l2 n).
op hedge_t2 k n a ts = prf_kmac (hedge_p2 k n a) (enc_cmt d_cmt2 ts).
op hedge_dec k n a (ct : ctxt * tag16 * key32 * key32) : msg option =
  let (c, ts, t1, t2) = ct in
  if t1 = hedge_t1 k n a ts /\ t2 = hedge_t2 k n a ts then
    gcm_siv_dec (xor32 (hedge_k1 k n a) (hedge_k2 k n a)) n (c, ts)
  else None.
pred is_coll (f : key32 -> bits -> key32) (x y : key32 * bits) =
  x <> y /\ f x.`1 x.`2 = f y.`1 y.`2.
op cmt4_win (u1 u2 : key32 * nonce12 * ad * msg) (ct : ctxt * tag16 * key32 * key32) : bool =
  u1 <> u2 /\ hedge_dec u1.`1 u1.`2 u1.`3 ct = Some u1.`4 /\ hedge_dec u2.`1 u2.`2 u2.`3 ct = Some u2.`4.

module type CMT4_Adv = {
  proc forge() : (key32 * nonce12 * ad * msg) * (key32 * nonce12 * ad * msg) * (ctxt * tag16 * key32 * key32)
}.
module CMT4_Exp (A : CMT4_Adv) = {
  proc main() : bool = {
    var u1, u2 : key32 * nonce12 * ad * msg; var ct : ctxt * tag16 * key32 * key32;
    (u1, u2, ct) <@ A.forge(); return cmt4_win u1 u2 ct;
  }
}.
module Red_CMT4_Hedge (A : CMT4_Adv) = {
  proc extract_sha2(k1:key32,n1:nonce12,a1:ad,k2:key32,n2:nonce12,a2:ad,ts:tag16) : (key32*bits)*(key32*bits) = {
    var l1,l2,p1,p2 : key32; var res : (key32*bits)*(key32*bits);
    l1 <- prf_sha2 k1 (enc_hte d_hte1 n1 a1); l2 <- prf_sha2 k2 (enc_hte d_hte1 n2 a2);
    p1 <- prf_sha2 l1 (enc_rtcp d_p1 n1);     p2 <- prf_sha2 l2 (enc_rtcp d_p1 n2);
    if (p1 <> p2) { res <- ((p1,enc_cmt d_cmt1 ts),(p2,enc_cmt d_cmt1 ts)); }
    elif (l1 <> l2 \/ n1 <> n2) { res <- ((l1,enc_rtcp d_p1 n1),(l2,enc_rtcp d_p1 n2)); }
    else { res <- ((k1,enc_hte d_hte1 n1 a1),(k2,enc_hte d_hte1 n2 a2)); }
    return res;
  }
  proc extract_kmac(k1:key32,n1:nonce12,a1:ad,k2:key32,n2:nonce12,a2:ad,ts:tag16) : (key32*bits)*(key32*bits) = {
    var l1,l2,p1,p2 : key32; var res : (key32*bits)*(key32*bits);
    l1 <- prf_kmac k1 (enc_hte d_hte2 n1 a1); l2 <- prf_kmac k2 (enc_hte d_hte2 n2 a2);
    p1 <- prf_kmac l1 (enc_rtcp d_p2 n1);     p2 <- prf_kmac l2 (enc_rtcp d_p2 n2);
    if (p1 <> p2) { res <- ((p1,enc_cmt d_cmt2 ts),(p2,enc_cmt d_cmt2 ts)); }
    elif (l1 <> l2 \/ n1 <> n2) { res <- ((l1,enc_rtcp d_p2 n1),(l2,enc_rtcp d_p2 n2)); }
    else { res <- ((k1,enc_hte d_hte2 n1 a1),(k2,enc_hte d_hte2 n2 a2)); }
    return res;
  }
  proc run_sha2() : (key32*bits)*(key32*bits) = {
    var u1,u2 : key32*nonce12*ad*msg; var ct : ctxt*tag16*key32*key32; var res : (key32*bits)*(key32*bits);
    (u1,u2,ct) <@ A.forge(); res <@ extract_sha2(u1.`1,u1.`2,u1.`3,u2.`1,u2.`2,u2.`3,ct.`2); return res;
  }
  proc run_kmac() : (key32*bits)*(key32*bits) = {
    var u1,u2 : key32*nonce12*ad*msg; var ct : ctxt*tag16*key32*key32; var res : (key32*bits)*(key32*bits);
    (u1,u2,ct) <@ A.forge(); res <@ extract_kmac(u1.`1,u1.`2,u1.`3,u2.`1,u2.`2,u2.`3,ct.`2); return res;
  }
}.
section CMT4_Proof.
  declare module A <: CMT4_Adv.
  lemma CMT4_Hedge_SHA2 &m :
    Pr[CMT4_Exp(A).main() @ &m : res] <= Pr[Red_CMT4_Hedge(A).run_sha2() @ &m : is_coll prf_sha2 res.`1 res.`2].
  proof.
    byequiv (_: ={glob A} ==> res{1} => is_coll prf_sha2 res{2}.`1 res{2}.`2) => //; proc; inline *; wp; call (_: true);
    skip => /> &1 &2 _ [[k1 n1 a1 m1] [k2 n2 a2 m2] [c ts t1 t2]];
    rewrite /cmt4_win /hedge_dec /is_coll /hedge_t1 /hedge_p1 /hedge_l1 /=; smt(enc_hte_inj enc_rtcp_inj).
  qed.
  lemma CMT4_Hedge_KMAC &m :
    Pr[CMT4_Exp(A).main() @ &m : res] <= Pr[Red_CMT4_Hedge(A).run_kmac() @ &m : is_coll prf_kmac res.`1 res.`2].
  proof.
    byequiv (_: ={glob A} ==> res{1} => is_coll prf_kmac res{2}.`1 res{2}.`2) => //; proc; inline *; wp; call (_: true);
    skip => /> &1 &2 _ [[k1 n1 a1 m1] [k2 n2 a2 m2] [c ts t1 t2]];
    rewrite /cmt4_win /hedge_dec /is_coll /hedge_t2 /hedge_p2 /hedge_l2 /=; smt(enc_hte_inj enc_rtcp_inj).
  qed.
end section CMT4_Proof.

(* ===== 2. Adversary-Facing Oracles vs. Game-Internal init() ===== *)
module type MRAE_Oracles = {
  proc enc(n:nonce12, a:ad, m:msg) : ctxt * tag16 * key32
  proc dec(n:nonce12, a:ad, ct:ctxt * tag16 * key32) : msg option
}.
module type MRAE_Adv (O : MRAE_Oracles) = { proc distinguish() : bool }.

module type PRF_O = { proc f(x:bits) : key32 }.
module type PRF_Adv (O : PRF_O) = { proc distinguish() : bool }.
module PRF_Real = {
  var k : key32
  proc init() : unit = { k <$ dkey; }
  proc f(x:bits) : key32 = { return prf_sha2 k x; }
}.
module PRF_Ideal = {
  var m : (bits, key32) fmap
  proc init() : unit = { m <- empty; }
  proc f(x:bits) : key32 = {
    var y : key32;
    if (x \notin m) { y <$ dkey; m.[x] <- y; } else { y <- oget m.[x]; }
    return y;
  }
}.
module PRF_Exp_Real  (A : PRF_Adv) = { proc main() : bool = { var b:bool; PRF_Real.init();  b <@ A(PRF_Real).distinguish();  return b; } }.
module PRF_Exp_Ideal (A : PRF_Adv) = { proc main() : bool = { var b:bool; PRF_Ideal.init(); b <@ A(PRF_Ideal).distinguish(); return b; } }.

module type MuPRF_O = { proc f(u:nonce12 * ad, x:bits) : key32 }.
module type MuPRF_Adv (O : MuPRF_O) = { proc distinguish() : bool }.
module MuPRF_Real = {
  var ks : (nonce12 * ad, key32) fmap
  proc init() : unit = { ks <- empty; }
  proc f(u:nonce12 * ad, x:bits) : key32 = {
    var k : key32;
    if (u \notin ks) { k <$ dkey; ks.[u] <- k; } else { k <- oget ks.[u]; }
    return prf_sha2 k x;
  }
}.
module MuPRF_Ideal = {
  var m : (nonce12 * ad * bits, key32) fmap
  proc init() : unit = { m <- empty; }
  proc f(u:nonce12 * ad, x:bits) : key32 = {
    var y : key32;
    if ((u.`1, u.`2, x) \notin m) { y <$ dkey; m.[(u.`1, u.`2, x)] <- y; } else { y <- oget m.[(u.`1, u.`2, x)]; }
    return y;
  }
}.
module MuPRF_Exp_Real  (A : MuPRF_Adv) = { proc main() : bool = { var b:bool; MuPRF_Real.init();  b <@ A(MuPRF_Real).distinguish();  return b; } }.
module MuPRF_Exp_Ideal (A : MuPRF_Adv) = { proc main() : bool = { var b:bool; MuPRF_Ideal.init(); b <@ A(MuPRF_Ideal).distinguish(); return b; } }.

op q_e : int.
axiom q_e_ge0 : 0 <= q_e.

module type MuSIV_O = {
  proc enc(u:nonce12 * ad, m:msg) : ctxt * tag16
  proc dec(u:nonce12 * ad, c:ctxt, ts:tag16) : msg option
}.
module type MuSIV_Adv (O : MuSIV_O) = { proc distinguish() : bool }.
module MuSIV_Real = {
  var ks : (nonce12 * ad, key32) fmap
  proc init() : unit = { ks <- empty; }
  proc getk(u:nonce12 * ad) : key32 = {
    var k : key32;
    if (u \notin ks) { k <$ dkey; ks.[u] <- k; } else { k <- oget ks.[u]; }
    return k;
  }
  proc enc(u:nonce12 * ad, m:msg) : ctxt * tag16 = { var k:key32; k <@ getk(u); return gcm_siv_enc k u.`1 m; }
  proc dec(u:nonce12 * ad, c:ctxt, ts:tag16) : msg option = { var k:key32; k <@ getk(u); return gcm_siv_dec k u.`1 (c,ts); }
}.
module MuSIV_Ideal = {
  var e : (nonce12 * ad * msg, ctxt * tag16) fmap
  var d : (nonce12 * ad * ctxt * tag16, msg) fmap
  var seen : (nonce12 * ad * tag16) fset
  var bad_siv_coll : bool
  var qe : int
  proc init() : unit = { e <- empty; d <- empty; seen <- fset0; bad_siv_coll <- false; qe <- 0; }
  proc enc(u:nonce12 * ad, m:msg) : ctxt * tag16 = {
    var c:ctxt; var ts:tag16;
    if ((u.`1, u.`2, m) \notin e) {
      c <$ dctxt (mlen m); ts <$ dtag16;
      if (qe < q_e) {
        if ((u.`1, u.`2, ts) \in seen) { bad_siv_coll <- true; }
        seen <- seen `|` fset1 (u.`1, u.`2, ts);
        qe <- qe + 1;
      }
      e.[(u.`1, u.`2, m)] <- (c, ts); d.[(u.`1, u.`2, c, ts)] <- m;
    } else { (c, ts) <- oget e.[(u.`1, u.`2, m)]; }
    return (c, ts);
  }
  proc dec(u:nonce12 * ad, c:ctxt, ts:tag16) : msg option = { return d.[(u.`1, u.`2, c, ts)]; }
}.
module MuSIV_Exp_Real  (A : MuSIV_Adv) = { proc main() : bool = { var b:bool; MuSIV_Real.init();  b <@ A(MuSIV_Real).distinguish();  return b; } }.
module MuSIV_Exp_Ideal (A : MuSIV_Adv) = { proc main() : bool = { var b:bool; MuSIV_Ideal.init(); b <@ A(MuSIV_Ideal).distinguish(); return b; } }.

(* ===== 3. Real Scheme G0_Real & Lockstep Reductions Red_HTE .. Red_CMT ===== *)
module G0_Real = {
  var k_eff : key32
  proc init() : unit = { k_eff <$ dkey; }
  proc enc(n:nonce12, a:ad, m:msg) : ctxt * tag16 * key32 = {
    var l, lp, p, t : key32; var c : ctxt; var ts : tag16;
    l <- prf_sha2 k_eff (enc_hte d_hte n a);
    lp <- prf_sha2 l (enc_rtcl d_l n); (c, ts) <- gcm_siv_enc lp n m;
    p <- prf_sha2 l (enc_rtcp d_p n);  t <- prf_sha2 p (enc_cmt d_cmt ts);
    return (c, ts, t);
  }
  proc dec(n:nonce12, a:ad, ct:ctxt * tag16 * key32) : msg option = {
    var l, lp, p, t : key32; var c : ctxt; var ts : tag16; var r : msg option;
    (c, ts, t) <- ct; l <- prf_sha2 k_eff (enc_hte d_hte n a); p <- prf_sha2 l (enc_rtcp d_p n);
    if (t = prf_sha2 p (enc_cmt d_cmt ts)) { lp <- prf_sha2 l (enc_rtcl d_l n); r <- gcm_siv_dec lp n (c, ts); }
    else { r <- None; }
    return r;
  }
}.
module MRAE_Exp_Real (D : MRAE_Adv) = { proc main() : bool = { var b:bool; G0_Real.init(); b <@ D(G0_Real).distinguish(); return b; } }.

module Red_HTE (O : PRF_O) : MRAE_Oracles = {
  proc enc(n:nonce12, a:ad, m:msg) : ctxt * tag16 * key32 = {
    var l, lp, p, t : key32; var c : ctxt; var ts : tag16;
    l <@ O.f(enc_hte d_hte n a);
    lp <- prf_sha2 l (enc_rtcl d_l n); (c, ts) <- gcm_siv_enc lp n m;
    p <- prf_sha2 l (enc_rtcp d_p n);  t <- prf_sha2 p (enc_cmt d_cmt ts);
    return (c, ts, t);
  }
  proc dec(n:nonce12, a:ad, ct:ctxt * tag16 * key32) : msg option = {
    var l, lp, p, t : key32; var c : ctxt; var ts : tag16; var r : msg option;
    (c, ts, t) <- ct; l <@ O.f(enc_hte d_hte n a); p <- prf_sha2 l (enc_rtcp d_p n);
    if (t = prf_sha2 p (enc_cmt d_cmt ts)) { lp <- prf_sha2 l (enc_rtcl d_l n); r <- gcm_siv_dec lp n (c, ts); }
    else { r <- None; }
    return r;
  }
}.
module Red_HTE_Adv (D : MRAE_Adv) (O : PRF_O) = {
  proc distinguish() : bool = { var b:bool; b <@ D(Red_HTE(O)).distinguish(); return b; }
}.

module Red_RTC (O : MuPRF_O) : MRAE_Oracles = {
  proc enc(n:nonce12, a:ad, m:msg) : ctxt * tag16 * key32 = {
    var lp, p, t : key32; var c : ctxt; var ts : tag16;
    lp <@ O.f((n,a), enc_rtcl d_l n); (c, ts) <- gcm_siv_enc lp n m;
    p <@ O.f((n,a), enc_rtcp d_p n);  t <- prf_sha2 p (enc_cmt d_cmt ts);
    return (c, ts, t);
  }
  proc dec(n:nonce12, a:ad, ct:ctxt * tag16 * key32) : msg option = {
    var lp, p, t : key32; var c : ctxt; var ts : tag16; var r : msg option;
    (c, ts, t) <- ct; p <@ O.f((n,a), enc_rtcp d_p n);
    if (t = prf_sha2 p (enc_cmt d_cmt ts)) { lp <@ O.f((n,a), enc_rtcl d_l n); r <- gcm_siv_dec lp n (c, ts); }
    else { r <- None; }
    return r;
  }
}.
module Red_RTC_Adv (D : MRAE_Adv) (O : MuPRF_O) = {
  proc distinguish() : bool = { var b:bool; b <@ D(Red_RTC(O)).distinguish(); return b; }
}.

module Red_SIV (O : MuSIV_O) = {
  var fp : (nonce12 * ad, key32) fmap
  proc init_fp() : unit = { fp <- empty; }
  proc getp(n:nonce12, a:ad) : key32 = {
    var p : key32;
    if ((n,a) \notin fp) { p <$ dkey; fp.[(n,a)] <- p; } else { p <- oget fp.[(n,a)]; }
    return p;
  }
  proc enc(n:nonce12, a:ad, m:msg) : ctxt * tag16 * key32 = {
    var p, t : key32; var c : ctxt; var ts : tag16;
    (c, ts) <@ O.enc((n,a), m); p <@ getp(n,a); t <- prf_sha2 p (enc_cmt d_cmt ts); return (c, ts, t);
  }
  proc dec(n:nonce12, a:ad, ct:ctxt * tag16 * key32) : msg option = {
    var p, t : key32; var c : ctxt; var ts : tag16; var r : msg option;
    (c, ts, t) <- ct; p <@ getp(n,a);
    if (t = prf_sha2 p (enc_cmt d_cmt ts)) { r <@ O.dec((n,a), c, ts); } else { r <- None; }
    return r;
  }
}.
module Red_SIV_Adv (D : MRAE_Adv) (O : MuSIV_O) = {
  proc distinguish() : bool = { var b:bool; Red_SIV(O).init_fp(); b <@ D(Red_SIV(O)).distinguish(); return b; }
}.

module Red_CMT (O : MuPRF_O) : MRAE_Oracles = {
  proc enc(n:nonce12, a:ad, m:msg) : ctxt * tag16 * key32 = {
    var t : key32; var c : ctxt; var ts : tag16;
    (c, ts) <@ MuSIV_Ideal.enc((n,a), m); t <@ O.f((n,a), enc_cmt d_cmt ts); return (c, ts, t);
  }
  proc dec(n:nonce12, a:ad, ct:ctxt * tag16 * key32) : msg option = {
    var t, e : key32; var c : ctxt; var ts : tag16; var r : msg option;
    (c, ts, t) <- ct; e <@ O.f((n,a), enc_cmt d_cmt ts);
    if (t = e) { r <@ MuSIV_Ideal.dec((n,a), c, ts); } else { r <- None; }
    return r;
  }
}.
module Red_CMT_Adv (D : MRAE_Adv) (O : MuPRF_O) = {
  proc distinguish() : bool = { var b:bool; MuSIV_Ideal.init(); b <@ D(Red_CMT(O)).distinguish(); return b; }
}.
module MRAE_Exp_Ideal (D : MRAE_Adv) = {
  proc main() : bool = { var b:bool; MuPRF_Ideal.init(); MuSIV_Ideal.init(); b <@ D(Red_CMT(MuPRF_Ideal)).distinguish(); return b; }
}.

(* ===== 4. Finite Sum & Tag-Collision Helpers + MRAE Bridges & FEL Birthday Bound ===== *)
lemma sum_k_div_N (q : int) :
  0 <= q => bigi predT (fun k => k%r / N_TAG%r) 0 q = (q * (q - 1))%r / (2 * N_TAG)%r.
proof.
  elim/intind: q => [|q hq ih].
  + by rewrite /bigi range_geq // big_nil /#.
  + rewrite /bigi rangeSr // big_rcons /predT /= -/bigi ih.
    rewrite !fromintM !fromintD !fromintB /=; field; smt(N_TAG_pos).
qed.

lemma mu_seen_le (s : (nonce12 * ad * tag16) fset) (n : nonce12) (a : ad) :
  mu dtag16 (fun ts => (n, a, ts) \in s) <= (card s)%r / N_TAG%r.
proof.
  elim/fset_ind: s => [|x s hnotin ih].
  + rewrite fcards0 /= (mu_eq _ _ pred0) ?mu0; smt(in_fset0).
  + rewrite fcardU1 hnotin /= fromintD.
    have hsplit : mu dtag16 (fun ts => (n, a, ts) \in s `|` fset1 x) <=
                  mu dtag16 (fun ts => (n, a, ts) \in s) +
                  mu dtag16 (fun ts => (n, a, ts) = x).
    + rewrite -(mu_or dtag16 (fun ts => (n, a, ts) \in s) (fun ts => (n, a, ts) = x)).
      apply mu_sub => ts; smt(in_fsetU1).
    have hpt : mu dtag16 (fun ts => (n, a, ts) = x) <= 1%r / N_TAG%r.
    + case: (x.`1 = n /\ x.`2 = a) => [heq | hneq].
      - have -> : (fun ts => (n, a, ts) = x) = pred1 x.`3 by apply fun_ext => ts; smt().
        by rewrite dtag16_uni.
      - rewrite (mu_eq _ _ pred0) ?mu0; smt(N_TAG_pos).
    smt(N_TAG_pos).
qed.

section MRAE_Proof.
  declare module D <: MRAE_Adv{-G0_Real, -PRF_Real, -PRF_Ideal, -MuPRF_Real, -MuPRF_Ideal, -MuSIV_Real, -MuSIV_Ideal, -Red_SIV}.

  lemma Hop0_Real &m :
    Pr[MRAE_Exp_Real(D).main() @ &m : res] = Pr[PRF_Exp_Real(Red_HTE_Adv(D)).main() @ &m : res].
  proof.
    byequiv => //; proc; inline *; wp; call (_: G0_Real.k_eff{1} = PRF_Real.k{2});
    [ proc; inline *; auto | proc; inline *; auto | auto ].
  qed.

  lemma Bridge_G1 &m :
    Pr[PRF_Exp_Ideal(Red_HTE_Adv(D)).main() @ &m : res] = Pr[MuPRF_Exp_Real(Red_RTC_Adv(D)).main() @ &m : res].
  proof.
    byequiv => //; proc; inline *; wp.
    call (_: forall n a, PRF_Ideal.m{1}.[enc_hte d_hte n a] = MuPRF_Real.ks{2}.[(n,a)]).
    - proc.
      seq 2 1 : (={n,a,m} /\ lp{1} = lp{2} /\
        (forall n0 a0, PRF_Ideal.m{1}.[enc_hte d_hte n0 a0] = MuPRF_Real.ks{2}.[(n0,a0)]) /\
        (n{2},a{2}) \in MuPRF_Real.ks{2} /\ MuPRF_Real.ks{2}.[(n{2},a{2})] = Some l{1}).
      + inline *; sp; wp; if; [ smt(@SmtMap)
        | auto => /> &1 &2 h hnot y _; smt(@SmtMap enc_hte_inj)
        | auto => /> &1 &2 h hin; smt(@SmtMap) ].
      + inline *; wp; sp; rcondf{2} 1; [ auto => />; smt() | auto => />; smt() ].
    - proc.
      seq 3 2 : (={n,a,c,ts,t} /\ p{1} = p{2} /\
        (forall n0 a0, PRF_Ideal.m{1}.[enc_hte d_hte n0 a0] = MuPRF_Real.ks{2}.[(n0,a0)]) /\
        (n{2},a{2}) \in MuPRF_Real.ks{2} /\ MuPRF_Real.ks{2}.[(n{2},a{2})] = Some l{1}).
      + inline *; sp; wp; if; [ smt(@SmtMap)
        | auto => /> &1 &2 h hnot y _; smt(@SmtMap enc_hte_inj)
        | auto => /> &1 &2 h hin; smt(@SmtMap) ].
      + if; [ smt()
        | inline *; wp; sp; rcondf{2} 1; [ auto => />; smt() | auto => />; smt() ]
        | auto ].
    - auto => />; smt(@SmtMap).
  qed.

  lemma Bridge_G2 &m :
    Pr[MuPRF_Exp_Ideal(Red_RTC_Adv(D)).main() @ &m : res] = Pr[MuSIV_Exp_Real(Red_SIV_Adv(D)).main() @ &m : res].
  proof.
    byequiv => //; proc; inline *; wp.
    call (_: (forall n a, MuPRF_Ideal.m{1}.[(n,a,enc_rtcl d_l n)] = MuSIV_Real.ks{2}.[(n,a)]) /\
             (forall n a, MuPRF_Ideal.m{1}.[(n,a,enc_rtcp d_p n)] = Red_SIV.fp{2}.[(n,a)])).
    - proc.
      seq 2 1 : (={n,a,m,c,ts} /\
        (forall n0 a0, MuPRF_Ideal.m{1}.[(n0,a0,enc_rtcl d_l n0)] = MuSIV_Real.ks{2}.[(n0,a0)]) /\
        (forall n0 a0, MuPRF_Ideal.m{1}.[(n0,a0,enc_rtcp d_p n0)] = Red_SIV.fp{2}.[(n0,a0)])).
      + inline *; sp; wp; if; [ smt(@SmtMap)
        | auto => /> &1 &2 h1 h2 hnot y _; smt(@SmtMap enc_rtcp_rtcl_disj)
        | auto => /> &1 &2 h1 h2 hin; smt(@SmtMap) ].
      + inline *; sp; wp; if; [ smt(@SmtMap)
        | auto => /> &1 &2 h1 h2 hnot y _; smt(@SmtMap enc_rtcp_rtcl_disj)
        | auto => /> &1 &2 h1 h2 hin; smt(@SmtMap) ].
    - proc.
      seq 2 2 : (={n,a,c,ts,t,p} /\
        (forall n0 a0, MuPRF_Ideal.m{1}.[(n0,a0,enc_rtcl d_l n0)] = MuSIV_Real.ks{2}.[(n0,a0)]) /\
        (forall n0 a0, MuPRF_Ideal.m{1}.[(n0,a0,enc_rtcp d_p n0)] = Red_SIV.fp{2}.[(n0,a0)])).
      + inline *; sp; wp; if; [ smt(@SmtMap)
        | auto => /> &1 &2 h1 h2 hnot y _; smt(@SmtMap enc_rtcp_rtcl_disj)
        | auto => /> &1 &2 h1 h2 hin; smt(@SmtMap) ].
      + if; [ smt()
        | inline *; sp; wp; if; [ smt(@SmtMap)
          | auto => /> &1 &2 h1 h2 hnot y _; smt(@SmtMap enc_rtcp_rtcl_disj)
          | auto => /> &1 &2 h1 h2 hin; smt(@SmtMap) ]
        | auto ].
    - auto => />; smt(@SmtMap).
  qed.

  lemma Bridge_G3 &m :
    Pr[MuSIV_Exp_Ideal(Red_SIV_Adv(D)).main() @ &m : res] = Pr[MuPRF_Exp_Real(Red_CMT_Adv(D)).main() @ &m : res].
  proof.
    byequiv => //; proc; inline *; wp.
    call (_: ={glob MuSIV_Ideal} /\ Red_SIV.fp{1} = MuPRF_Real.ks{2}).
    - proc.
      seq 1 1 : (={n,a,m,c,ts,glob MuSIV_Ideal} /\ Red_SIV.fp{1} = MuPRF_Real.ks{2}).
      + inline *; sp; if; [ smt() | wp; do 2! rnd; auto => /> | auto ].
      + inline *; sp; wp; if; [ smt() | auto => /> | auto => /> ].
    - proc.
      seq 2 2 : (={n,a,c,ts,t,glob MuSIV_Ideal} /\ Red_SIV.fp{1} = MuPRF_Real.ks{2} /\
                 prf_sha2 p{1} (enc_cmt d_cmt ts{1}) = e{2}).
      + inline *; sp; wp; if; [ smt() | auto => /> | auto => /> ].
      + if; [ smt() | inline *; auto => /> | auto ].
    - auto => />.
  qed.

  lemma Bridge_G4 &m :
    Pr[MuPRF_Exp_Ideal(Red_CMT_Adv(D)).main() @ &m : res] = Pr[MRAE_Exp_Ideal(D).main() @ &m : res].
  proof.
    byequiv => //; proc; inline *; wp;
    call (_: ={glob MuPRF_Ideal, glob MuSIV_Ideal}); [ proc; inline *; sim | proc; inline *; sim | auto ].
  qed.

  lemma MRAE_Security_Bound &m :
    `| Pr[MRAE_Exp_Real(D).main() @ &m : res] - Pr[MRAE_Exp_Ideal(D).main() @ &m : res] |
    <= `| Pr[PRF_Exp_Real(Red_HTE_Adv(D)).main() @ &m : res] - Pr[PRF_Exp_Ideal(Red_HTE_Adv(D)).main() @ &m : res] |
     + `| Pr[MuPRF_Exp_Real(Red_RTC_Adv(D)).main() @ &m : res] - Pr[MuPRF_Exp_Ideal(Red_RTC_Adv(D)).main() @ &m : res] |
     + `| Pr[MuSIV_Exp_Real(Red_SIV_Adv(D)).main() @ &m : res] - Pr[MuSIV_Exp_Ideal(Red_SIV_Adv(D)).main() @ &m : res] |
     + `| Pr[MuPRF_Exp_Real(Red_CMT_Adv(D)).main() @ &m : res] - Pr[MuPRF_Exp_Ideal(Red_CMT_Adv(D)).main() @ &m : res] |.
  proof.
    rewrite (Hop0_Real &m) -(Bridge_G4 &m) (Bridge_G1 &m) (Bridge_G2 &m) (Bridge_G3 &m); smt(ler_dist_add).
  qed.

  lemma Bad_SIV_Coll_Bound &m :
    Pr[MRAE_Exp_Ideal(D).main() @ &m : MuSIV_Ideal.bad_siv_coll] <= (q_e * (q_e - 1))%r / (2 * N_TAG)%r.
  proof.
    have Hfel : Pr[MRAE_Exp_Ideal(D).main() @ &m : MuSIV_Ideal.bad_siv_coll] <=
                bigi predT (fun k => k%r / N_TAG%r) 0 q_e.
    - fel 2 MuSIV_Ideal.qe (fun k => k%r / N_TAG%r) q_e MuSIV_Ideal.bad_siv_coll
        [Red_CMT(MuPRF_Ideal).enc : ((n, a, m) \notin MuSIV_Ideal.e /\ MuSIV_Ideal.qe < q_e)]
        (card MuSIV_Ideal.seen <= MuSIV_Ideal.qe /\ 0 <= MuSIV_Ideal.qe).
      + done.
      + inline *; auto => />; smt(fcards0).
      + move=> k; proc.
        seq 1 : MuSIV_Ideal.bad_siv_coll (k%r / N_TAG%r) 1%r 1%r 0%r.
        * call (_: true); skip; smt().
        * inline MuSIV_Ideal.enc; sp; rcondt 1; [ auto | ].
          rcondt 3; [ auto | ].
          wp; rnd (fun ts => (u.`1, u.`2, ts) \in MuSIV_Ideal.seen); rnd; skip => /> &hr hcard _ _ _.
          have := mu_seen_le MuSIV_Ideal.seen{hr} n{hr} a{hr}; smt(N_TAG_pos weight_d).
        * hoare; call (_: !MuSIV_Ideal.bad_siv_coll ==> !MuSIV_Ideal.bad_siv_coll);
          [ proc; if; auto | auto ].
        * smt().
      + move=> k; proc.
        call (_: card MuSIV_Ideal.seen <= MuSIV_Ideal.qe /\ 0 <= MuSIV_Ideal.qe /\ MuSIV_Ideal.qe <= k + 1);
        [ proc; if; auto | ].
        inline MuSIV_Ideal.enc; sp; rcondt 1; [ auto | ].
        rcondt 3; [ auto | auto => />; smt(fcardU1 fcard_ge0) ].
      + move=> b k; proc.
        call (_: card MuSIV_Ideal.seen <= MuSIV_Ideal.qe /\ 0 <= MuSIV_Ideal.qe /\
                 MuSIV_Ideal.bad_siv_coll = b /\ MuSIV_Ideal.qe = k);
        [ proc; if; auto | ].
        inline MuSIV_Ideal.enc; sp; if; [ rcondf 3; [ auto | auto ] | auto ].
      + move=> b k; proc.
        if; [ call (_: true); auto | auto ];
        call (_: card MuSIV_Ideal.seen <= MuSIV_Ideal.qe /\ 0 <= MuSIV_Ideal.qe /\
                 MuSIV_Ideal.bad_siv_coll = b /\ MuSIV_Ideal.qe = k);
        [ proc; if; auto | auto ].
    by rewrite (sum_k_div_N q_e q_e_ge0) in Hfel.
  qed.
end section MRAE_Proof.
