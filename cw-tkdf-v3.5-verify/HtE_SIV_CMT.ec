require import AllCore SmtMap Distr Real FSet StdRing StdBigop StdOrder FelTactic.
import Bigreal BRA RealOrder.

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
    skip => /> [[k1 n1 a1 m1] [k2 n2 a2 m2] [c ts t1 t2]];
    rewrite /cmt4_win /hedge_dec /is_coll /hedge_t1 /hedge_p1 /hedge_l1 /=; smt(enc_hte_inj enc_rtcp_inj).
  qed.
  lemma CMT4_Hedge_KMAC &m :
    Pr[CMT4_Exp(A).main() @ &m : res] <= Pr[Red_CMT4_Hedge(A).run_kmac() @ &m : is_coll prf_kmac res.`1 res.`2].
  proof.
    byequiv (_: ={glob A} ==> res{1} => is_coll prf_kmac res{2}.`1 res{2}.`2) => //; proc; inline *; wp; call (_: true);
    skip => /> [[k1 n1 a1 m1
