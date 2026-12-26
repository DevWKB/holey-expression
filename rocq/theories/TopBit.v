(** * The top-bit test

    The bit at an offset of a value of a fixed-width type, read as the
    integer the value stands for: [Z.testbit], which reads a negative
    integer in two's complement. [hasTopBitSet] of
    [Test.QuickCheck.HExp] is the bit at offset [width - 1]. *)

From Stdlib Require Import ZArith Lia.
Open Scope Z_scope.

(** 2^width is twice 2^(width - 1), for a width of at least 1. *)
Lemma pow_twoHalves (width : Z) :
  1 <= width -> 2 ^ width = 2 * 2 ^ (width - 1).
Proof.
  intros widthPositive.
  replace width with (Z.succ (width - 1)) at 1 by lia.
  apply Z.pow_succ_r; lia.
Qed.

(** The top bit of a value of [width] bits is set exactly when the
    value, reduced modulo 2^width, is at least 2^(width - 1). For every
    integer: a negative one is read in two's complement. Width 0 is left
    out: there 2^(-1) is 0, so the right side holds while the bit at
    offset -1 is false. *)
Lemma topBit_mod (width value : Z) :
  1 <= width ->
  Z.testbit value (width - 1) = (2 ^ (width - 1) <=? value mod 2 ^ width).
Proof.
  intros widthPositive.
  assert (halfPositive : 0 < 2 ^ (width - 1))
    by (apply Z.pow_pos_nonneg; lia).
  assert (wholeIsTwoHalves := pow_twoHalves width widthPositive).
  rewrite <- (Z.mod_pow2_bits_low value width (width - 1)) by lia.
  assert (reducedBounds : 0 <= value mod 2 ^ width < 2 ^ width)
    by (apply Z.mod_pos_bound; lia).
  rewrite Z.testbit_eqb by lia.
  destruct (Z.leb_spec (2 ^ (width - 1)) (value mod 2 ^ width))
    as [atLeastHalf | belowHalf].
  - rewrite <- (Z.div_unique_pos (value mod 2 ^ width) (2 ^ (width - 1)) 1
      (value mod 2 ^ width - 2 ^ (width - 1))) by lia.
    reflexivity.
  - rewrite Z.div_small by lia.
    reflexivity.
Qed.

(** At an unsigned type, whose values run from 0 to 2^width - 1: the top
    bit is set exactly when the value is at least 2^(width - 1). Outside
    the range it fails: 2^width has the top bit clear. *)
Lemma topBit_unsigned (width value : Z) :
  1 <= width -> 0 <= value < 2 ^ width ->
  Z.testbit value (width - 1) = (2 ^ (width - 1) <=? value).
Proof.
  intros widthPositive valueInRange.
  rewrite topBit_mod, Z.mod_small by lia.
  reflexivity.
Qed.

(** At a signed type, whose values run from -2^(width - 1) to
    2^(width - 1) - 1: the top bit is set exactly when the value is
    negative. Outside the range it fails: 2^(width - 1) has the top bit
    set. *)
Lemma topBit_signed (width value : Z) :
  1 <= width -> - 2 ^ (width - 1) <= value < 2 ^ (width - 1) ->
  Z.testbit value (width - 1) = (value <? 0).
Proof.
  intros widthPositive valueInRange.
  assert (wholeIsTwoHalves := pow_twoHalves width widthPositive).
  rewrite topBit_mod by lia.
  destruct (Z.ltb_spec value 0) as [negative | nonNegative].
  - rewrite <- (Z.mod_unique value (2 ^ width) (-1) (value + 2 ^ width))
      by lia.
    apply Z.leb_le; lia.
  - rewrite Z.mod_small by lia.
    apply Z.leb_gt; lia.
Qed.
