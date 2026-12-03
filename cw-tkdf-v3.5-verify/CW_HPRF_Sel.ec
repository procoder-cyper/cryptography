require import AllCore SmtMap Distr Real List StdOrder.
import RealOrder.

type seed32, path, epoch, subapp, msgid, bits.
op dseed : seed32 distr.
axiom dseed_ll : is_lossless dseed.
op prf : seed32 -> bits -> seed32.
op enc_cstep, enc_eroot : epoch -> bits.
op enc_child : epoch -> path -> bool -> bits.
op enc_base  : epoch -> path -> bits.
op enc_nkey  : epoch -> subapp -> path -> bits.
op enc_mkey  : epoch -> msgid -> path -> bits.

axiom disj_ce e1 e2          : enc_cstep e1 <> enc_eroot e2.
axiom disj_cb e1 p1 b1 e2 p2 : enc_child e1 p1 b1 <> enc_base e2 p2.
axiom disj_lr e1 p1 e2 p2    : enc_child e1 p1 false <> enc_child e2 p2 true.
axiom enc_nkey_inj e s1 p1 s2 p2 : enc_nkey e s1 p1 = enc_nkey e s2 p2 => s1 = s2 /\ p1 = p2.
axiom enc_mkey_inj e m1 p1 m2 p2 : enc_mkey e m1 p1 = enc_mkey e m2 p2 => m1 = m2 /\ p1 = p2.

(* Single-key & Multi-instance PRF Oracles (no init exposed to adversaries) *)
module type PRF_O = { proc f(x:bits) : seed32 }.
module PRF_Real = { var k:seed32  proc init() : unit = { k <$ dseed; }  proc f(x:bits) : seed32 = { return prf k x; } }.
module PRF_Ideal = {
  var m:(bits,seed32) fmap  proc init() : unit = { m <- empty; }
  proc f(x:bits) : seed32 = { var y:seed32; if (x \notin m) { y <$ dseed; m.[x] <- y; } else { y <- oget m.[x]; } return y; }
}.

module type MuPRF_Node_O = { proc f(i:epoch * path, x:bits) : seed32 }.
module type MuPRF_Node_Adv (O : MuPRF_Node_O) = { proc distinguish() : bool }.
module MuPRF_Node_Real = {
  var ks:(epoch * path, seed32) fmap  proc init() : unit = { ks <- empty; }
  proc f(i:epoch * path, x:bits) : seed32 = {
    var k:seed32; if (i \notin ks) { k <$ dseed; ks.[i] <- k; } else { k <- oget ks.[i]; } return prf k x;
  }
}.
module MuPRF_Node_Ideal = {
  var m:(epoch * path * bits, seed32) fmap  proc init() : unit = { m <- empty; }
  proc f(i:epoch * path, x:bits) : seed32 = {
    var y:seed32; if ((i.`1,i.`2,x) \notin m) { y <$ dseed; m.[(i.`1,i.`2,x)] <- y; } else { y <- oget m.[(i.`1,i.`2,x)]; } return y;
  }
}.
module MuPRF_Node_Exp_Real  (A : MuPRF_Node_Adv) = { proc main() : bool = { var b:bool; MuPRF_Node_Real.init();  b <@ A(MuPRF_Node_Real).distinguish();  return b; } }.
module MuPRF_Node_Exp_Ideal (A : MuPRF_Node_Adv) = { proc main() : bool = { var b:bool; MuPRF_Node_Ideal.init(); b <@ A(MuPRF_Node_Ideal).distinguish(); return b; } }.

module type MuPRF_Msg_O = { proc f(i:epoch * path * subapp, x:bits) : seed32 }.
module type MuPRF_Msg_Adv (O : MuPRF_Msg_O) = { proc distinguish() : bool }.
module MuPRF_Msg_Real = {
  var ks:(epoch * path * subapp, seed32) fmap  proc init() : unit = { ks <- empty; }
  proc f(i:epoch * path * subapp, x:bits) : seed32 = {
    var k:seed32; if (i \notin ks) { k <$ dseed; ks.[i] <- k; } else { k <- oget ks.[i]; } return prf k x;
  }
}.
module MuPRF_Msg_Ideal = {
  var m:(epoch * path * subapp * bits, seed32) fmap  proc init() : unit = { m <- empty; }
  proc f(i:epoch * path * subapp, x:bits) : seed32 = {
    var y:seed32; if ((i.`1,i.`2,i.`3,x) \notin m) { y <$ dseed; m.[(i.`1,i.`2,i.`3,x)] <- y; } else { y <- oget m.[(i.`1,i.`2,i.`3,x)]; } return y;
  }
}.
module MuPRF_Msg_Exp_Real  (A : MuPRF_Msg_Adv) = { proc main() : bool = { var b:bool; MuPRF_Msg_Real.init();  b <@ A(MuPRF_Msg_Real).distinguish();  return b; } }.
module MuPRF_Msg_Exp_Ideal (A : MuPRF_Msg_Adv) = { proc main() : bool = { var b:bool; MuPRF_Msg_Ideal.init(); b <@ A(MuPRF_Msg_Ideal).distinguish(); return b; } }.

module type Sel_Oracles = { proc eval_msg(e:epoch, p:path, s:subapp, mid:msgid) : seed32 }.
module type Sel_Adv (O : Sel_Oracles) = { proc distinguish() : bool }.

(* Stage 0->1: Single-Epoch Chain Step Hybrid (gap <= Adv^PRF(2) per step via disj_ce) *)
module Chain_Step_Red (O : PRF_O) = {
  proc step(e:epoch) : seed32 * seed32 = { var c1, s0 : seed32; c1 <@ O.f(enc_cstep e); s0 <@ O.f(enc_eroot e); return (c1, s0); }
}.
module Chain_Step_Real       = { proc run(e:epoch) : seed32 * seed32 = { var c0, c1, s0 : seed32; c0 <$ dseed; c1 <- prf c0 (enc_cstep e); s0 <- prf c0 (enc_eroot e); return (c1, s0); } }.
module Chain_Step_Ideal      = { proc run(e:epoch) : seed32 * seed32 = { var c1, s0 : seed32; c1 <$ dseed; s0 <$ dseed; return (c1, s0); } }.
module Chain_Step_Real_Wrap  = { proc run(e:epoch) : seed32 * seed32 = { var r : seed32 * seed32; PRF_Real.init();  r <@ Chain_Step_Red(PRF_Real).step(e);  return r; } }.
module Chain_Step_Ideal_Wrap = { proc run(e:epoch) : seed32 * seed32 = { var r : seed32 * seed32; PRF_Ideal.init(); r <@ Chain_Step_Red(PRF_Ideal).step(e); return r; } }.

(* Stage 1->2: Per-Seed 3-Output Tree Expansion (gap <= Adv^PRF(3) per uncompromised seed via disj_cb, disj_lr) *)
module Tree_Expand_Red (O : PRF_O) = {
  proc expand(e:epoch, p:path) : seed32 * seed32 * seed32 = {
    var sl, sr, b : seed32; sl <@ O.f(enc_child e p false); sr <@ O.f(enc_child e p true); b <@ O.f(enc_base e p); return (sl, sr, b);
  }
}.
module Tree_Expand_Real       = { proc run(e:epoch, p:path) : seed32 * seed32 * seed32 = { var s, sl, sr, b : seed32; s <$ dseed; sl <- prf s (enc_child e p false); sr <- prf s (enc_child e p true); b <- prf s (enc_base e p); return (sl, sr, b); } }.
module Tree_Expand_Ideal      = { proc run(e:epoch, p:path) : seed32 * seed32 * seed32 = { var sl, sr, b : seed32; sl <$ dseed; sr <$ dseed; b <$ dseed; return (sl, sr, b); } }.
module Tree_Expand_Real_Wrap  = { proc run(e:epoch, p:path) : seed32 * seed32 * seed32 = { var r : seed32 * seed32 * seed32; PRF_Real.init();  r <@ Tree_Expand_Red(PRF_Real).expand(e, p);  return r; } }.
module Tree_Expand_Ideal_Wrap = { proc run(e:epoch, p:path) : seed32 * seed32 * seed32 = { var r : seed32 * seed32 * seed32; PRF_Ideal.init(); r <@ Tree_Expand_Red(PRF_Ideal).expand(e, p); return r; } }.

(* Stage 2->3 & 3->4: Uniform Node Bases B_{p,e} -> Uniform Node Keys K_{p,e} -> Uniform Challenge K_{msg,i} *)
module H2_UnifBase = {
  var bases : (epoch * path, seed32) fmap
  proc init() : unit = { bases <- empty; }
  proc eval_msg(e:epoch, p:path, s:subapp, mid:msgid) : seed32 = {
    var b, kp : seed32;
    if ((e,p) \notin bases) { b <$ dseed; bases.[(e,p)] <- b; } else { b <- oget bases.[(e,p)]; }
    kp <- prf b (enc_nkey e s p); return prf kp (enc_mkey e mid p);
  }
}.
module Red_NodeBase (O : MuPRF_Node_O) : Sel_Oracles = {
  proc eval_msg(e:epoch, p:path, s:subapp, mid:msgid) : seed32 = { var kp : seed32; kp <@ O.f((e,p), enc_nkey e s p); return prf kp (enc_mkey e mid p); }
}.
module Red_NodeBase_Adv (A : Sel_Adv) (O : MuPRF_Node_O) = { proc distinguish() : bool = { var b:bool; b <@ A(Red_NodeBase(O)).distinguish(); return b; } }.
module Red_MsgKey (O : MuPRF_Msg_O) : Sel_Oracles = {
  proc eval_msg(e:epoch, p:path, s:subapp, mid:msgid) : seed32 = { var km : seed32; km <@ O.f((e,p,s), enc_mkey e mid p); return km; }
}.
module Red_MsgKey_Adv (A : Sel_Adv) (O : MuPRF_Msg_O) = { proc distinguish() : bool = { var b:bool; b <@ A(Red_MsgKey(O)).distinguish(); return b; } }.
module H2_Exp (A : Sel_Adv) = { proc main() : bool = { var b:bool; H2_UnifBase.init(); b <@ A(H2_UnifBase).distinguish(); return b; } }.
module H4_Exp (A : Sel_Adv) = { proc main() : bool = { var b:bool; MuPRF_Msg_Ideal.init(); b <@ A(Red_MsgKey(MuPRF_Msg_Ideal)).distinguish(); return b; } }.

section Theorem1_Proofs.
  lemma Chain_Step_Real_Eq (e0 : epoch) &m (P : seed32 * seed32 -> bool) :
    Pr[ Chain_Step_Real.run(e0) @ &m : P res ] = Pr[ Chain_Step_Real_Wrap.run(e0) @ &m : P res ].
  proof. byequiv => //; proc; inline *; auto. qed.

  lemma Chain_Step_Ideal_Eq (e0 : epoch) &m (P : seed32 * seed32 -> bool) :
    Pr[ Chain_Step_Ideal.run(e0) @ &m : P res ] = Pr[ Chain_Step_Ideal_Wrap.run(e0) @ &m : P res ].
  proof.
    byequiv => //; proc; inline *.
    rcondt{2} ^if; [ auto => />; smt(emptyE) | ].
    rcondt{2} ^if; [ auto => /> y _; smt(disj_ce get_setE emptyE mem_dom) | auto => /> ].
  qed.

  lemma Tree_Expand_Real_Eq (e0 : epoch) (p0 : path) &m (P : seed32 * seed32 * seed32 -> bool) :
    Pr[ Tree_Expand_Real.run(e0, p0) @ &m : P res ] = Pr[ Tree_Expand_Real_Wrap.run(e0, p0) @ &m : P res ].
  proof. byequiv => //; proc; inline *; auto. qed.

  lemma Tree_Expand_Ideal_Eq (e0 : epoch) (p0 : path) &m (P : seed32 * seed32 * seed32 -> bool) :
    Pr[ Tree_Expand_Ideal.run(e0, p0) @ &m : P res ] = Pr[ Tree_Expand_Ideal_Wrap.run(e0, p0) @ &m : P res ].
  proof.
    byequiv => //; proc; inline *.
    rcondt{2} ^if; [ auto => />; smt(emptyE) | ].
    rcondt{2} ^if; [ auto => /> y1 _; smt(disj_lr get_setE emptyE mem_dom) | ].
    rcondt{2} ^if; [ auto => /> y1 _ y2 _; smt(disj_cb disj_lr get_setE emptyE mem_dom) | auto => /> ].
  qed.

  declare module A <: Sel_Adv{-H2_UnifBase, -MuPRF_Node_Real, -MuPRF_Node_Ideal, -MuPRF_Msg_Real, -MuPRF_Msg_Ideal}.

  lemma Hop_H2_Real &m :
    Pr[ H2_Exp(A).main() @ &m : res ] = Pr[ MuPRF_Node_Exp_Real(Red_NodeBase_Adv(A)).main() @ &m : res ].
  proof.
    byequiv => //; proc; inline *; wp; call (_: H2_UnifBase.bases{1} = MuPRF_Node_Real.ks{2});
    [ proc; inline *; if; [ smt() | auto => /> | auto => /> ] | auto ].
  qed.

  lemma Bridge_H2_H3 &m :
    Pr[ MuPRF_Node_Exp_Ideal(Red_NodeBase_Adv(A)).main() @ &m : res ] =
    Pr[ MuPRF_Msg_Exp_Real(Red_MsgKey_Adv(A)).main() @ &m : res ].
  proof.
    byequiv => //; proc; inline *; wp.
    call (_: forall e p s, MuPRF_Node_Ideal.m{1}.[(e, p, enc_nkey e s p)] = MuPRF_Msg_Real.ks{2}.[(e, p, s)]).
- proc; inline *; if; [ smt(mem_dom) | auto => /> &1 &2 h hnot y _; smt(enc_nkey_inj get_setE mem_dom) | auto => /> &1 &2 h hin; smt(mem_dom) ].
- auto => />; smt(emptyE).
  qed.

  lemma Hop_H4_Ideal &m :
    Pr[ MuPRF_Msg_Exp_Ideal(Red_MsgKey_Adv(A)).main() @ &m : res ] = Pr[ H4_Exp(A).main() @ &m : res ].
  proof.
    byequiv => //; proc; inline *; wp; call (_: ={glob MuPRF_Msg_Ideal}); [ proc; inline *; sim | auto ].
  qed.

  lemma Theorem1_Node_To_Ideal_Bound &m :
    `| Pr[ H2_Exp(A).main() @ &m : res ] - Pr[ H4_Exp(A).main() @ &m : res ] |
    <= `| Pr[ MuPRF_Node_Exp_Real(Red_NodeBase_Adv(A)).main() @ &m : res ] - Pr[ MuPRF_Node_Exp_Ideal(Red_NodeBase_Adv(A)).main() @ &m : res ] |
     + `| Pr[ MuPRF_Msg_Exp_Real(Red_MsgKey_Adv(A)).main() @ &m : res ] - Pr[ MuPRF_Msg_Exp_Ideal(Red_MsgKey_Adv(A)).main() @ &m : res ] |.
  proof.
    rewrite (Hop_H2_Real &m) -(Hop_H4_Ideal &m) (Bridge_H2_H3 &m); smt(ler_dist_add).
  qed.
end section Theorem1_Proofs.
