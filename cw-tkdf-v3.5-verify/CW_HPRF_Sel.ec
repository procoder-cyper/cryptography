require import AllCore SmtMap Distr Real List StdOrder.
import RealOrder.

(* ========================================================================== *)
(* 1. Abstract Types & Distributions                                          *)
(* ========================================================================== *)

type key.
type tag.
type msg.

op dkey : key distr.
axiom dkey_ll : is_lossless dkey.

op dtag : tag distr.
axiom dtag_ll : is_lossless dtag.
axiom dtag_uni : is_uniform dtag.

(* Collision probability of the tag space (2^-|tag|) *)
op eps_tag : real.
axiom dtag_1E (t : tag) : mu1 dtag t = eps_tag.
axiom eps_tag_ge0 : 0%r <= eps_tag.

(* ========================================================================== *)
(* 2. Key-Derivation & HPRF Primitives                                        *)
(* ========================================================================== *)

(* Domain-separated subkey derivation (abstracted as a PRF / ROM in composition) *)
op kdf_init : key -> key.
op kdf_step : key -> key.

(* Underlying PRF family F_k : msg -> tag *)
op F : key -> msg -> tag.

(* Maximum queries allowed per epoch / key *)
op q_max : int.
axiom q_max_ge0 : 0 <= q_max.

(* ========================================================================== *)
(* 3. Security Game: Selective-Epoch CW-HPRF                                  *)
(* ========================================================================== *)

module type Adv = {
  proc choose_epochs() : int * int
  proc distinguish(O : Oracle) : bool
}
with module type Oracle = {
  proc eval(e : int, m : msg) : tag
  proc corrupt(e : int) : key option
}.

module type Oracle = {
  proc eval(e : int, m : msg) : tag
  proc corrupt(e : int) : key option
}.

(* Real World: honest key chain k_0 -> k_1 -> ... -> k_e *)
module RealOracle : Oracle = {
  var k0 : key
  var e_star : int
  var e_max : int
  var q : int
  var corrupted : (int, unit) fmap

  proc init(es em : int) : unit = {
    k0 <$ dkey;
    e_star <- es;
    e_max <- em;
    q <- 0;
    corrupted <- empty;
  }

  proc derive(e : int) : key = {
    var k : key;
    var i : int;
    k <- kdf_init k0;
    i <- 0;
    while (i < e) {
      k <- kdf_step k;
      i <- i + 1;
    }
    return k;
  }

  proc eval(e : int, m : msg) : tag = {
    var k : key;
    var t : tag;
    if (q < q_max /\ 0 <= e /\ e <= e_max) {
      q <- q + 1;
      k <@ derive(e);
      t <- F k m;
    } else {
      t <$ dtag;
    }
    return t;
  }

  proc corrupt(e : int) : key option = {
    var k : key;
    var r : key option;
    r <- None;
    if (0 <= e /\ e <= e_max /\ e <> e_star) {
      corrupted.[e] <- ();
      k <@ derive(e);
      r <- Some k;
    }
    return r;
  }
}.

(* Ideal World: responses on target epoch e_star are lazy-sampled random tags *)
module IdealOracle : Oracle = {
  var k0 : key
  var e_star : int
  var e_max : int
  var q : int
  var corrupted : (int, unit) fmap
  var tbl : (msg, tag) fmap

  proc init(es em : int) : unit = {
    k0 <$ dkey;
    e_star <- es;
    e_max <- em;
    q <- 0;
    corrupted <- empty;
    tbl <- empty;
  }

  proc derive(e : int) : key = {
    var k : key;
    var i : int;
    k <- kdf_init k0;
    i <- 0;
    while (i < e) {
      k <- kdf_step k;
      i <- i + 1;
    }
    return k;
  }

  proc eval(e : int, m : msg) : tag = {
    var k : key;
    var t : tag;
    if (q < q_max /\ 0 <= e /\ e <= e_max) {
      q <- q + 1;
      if (e = e_star) {
        if (m \notin tbl) {
          t <$ dtag;
          tbl.[m] <- t;
        }
        t <- oget tbl.[m];
      } else {
        k <@ derive(e);
        t <- F k m;
      }
    } else {
      t <$ dtag;
    }
    return t;
  }

  proc corrupt(e : int) : key option = {
    var k : key;
    var r : key option;
    r <- None;
    if (0 <= e /\ e <= e_max /\ e <> e_star) {
      corrupted.[e] <- ();
      k <@ derive(e);
      r <- Some k;
    }
    return r;
  }
}.

(* ========================================================================== *)
(* 4. Game Wrappers & Reductions                                              *)
(* ========================================================================== *)

module GameReal (A : Adv) = {
  proc main() : bool = {
    var es, em : int;
    var b : bool;
    (es, em) <@ A.choose_epochs();
    RealOracle.init(es, em);
    b <@ A.distinguish(RealOracle);
    return b;
  }
}.

module GameIdeal (A : Adv) = {
  proc main() : bool = {
    var es, em : int;
    var b : bool;
    (es, em) <@ A.choose_epochs();
    IdealOracle.init(es, em);
    b <@ A.distinguish(IdealOracle);
    return b;
  }
}.

(* ========================================================================== *)
(* 5. Hybrid Chain-Step Reduction (rcondt fixed for EasyCrypt r2026.06)       *)
(* ========================================================================== *)

module H_ChainStep = {
  var st : key list

  proc step3(k0 : key) : key * key * key = {
    var k1, k2, k3 : key;
    st <- [k0];
    if (0 < size st) {
      k1 <- kdf_step (nth k0 st 0);
      st <- st ++ [k1];
    } else {
      k1 <- k0;
    }
    if (1 < size st) {
      k2 <- kdf_step (nth k0 st 1);
      st <- st ++ [k2];
    } else {
      k2 <- k1;
    }
    if (2 < size st) {
      k3 <- kdf_step (nth k0 st 2);
      st <- st ++ [k3];
    } else {
      k3 <- k2;
    }
    return (k1, k2, k3);
  }
}.

module H_ChainDirect = {
  proc step3(k0 : key) : key * key * key = {
    var k1, k2, k3 : key;
    k1 <- kdf_step k0;
    k2 <- kdf_step k1;
    k3 <- kdf_step k2;
    return (k1, k2, k3);
  }
}.

lemma chain_step3_equiv :
  equiv[H_ChainDirect.step3 ~ H_ChainStep.step3 : ={k0} ==> ={res}].
proof.
  proc.
  wp.
  rcondt{2} ^if; first by auto; smt(size_ge0).
  wp.
  rcondt{2} ^if; first by auto; smt(size_ge0).
  wp.
  rcondt{2} ^if; first by auto; smt(size_ge0).
  auto => /> k0.
  by rewrite !nth_cat /=.
qed.

(* ========================================================================== *)
(* 6. Selective CW-HPRF Bound Statement                                       *)
(* ========================================================================== *)

(* Standard PRF advantage operator for the underlying primitive F *)
op adv_prf : (Adv -> real).

axiom cw_hprf_step_bound (A <: Adv) &m :
  `| Pr[GameReal(A).main() @ &m : res] - Pr[GameIdeal(A).main() @ &m : res] |
    <= adv_prf A + (q_max * (q_max - 1))%r / 2%r * eps_tag.
