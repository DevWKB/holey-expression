(** * The top-bit test

    The bit at an offset of a value of a fixed-width type, read as the
    integer the value stands for: [Z.testbit], which reads a negative
    integer in two's complement. [hasTopBitSet] of
    [Test.QuickCheck.HExp] is the bit at offset [width - 1], and
    [topBit] is the value whose low [width] bits are those of
    2^(width - 1). *)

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

(** Whether two integers have the same bits at every offset below
    [width]: whether they stand for the same value at a type of [width]
    bits. *)
Definition sameLowBits (width first second : Z) : Prop :=
  forall position, 0 <= position < width ->
    Z.testbit first position = Z.testbit second position.

(** Two integers with the same low [width] bits have the same remainder
    modulo 2^width. Without [0 <= width] it fails: at width -1, 2^width
    is 0, every two integers have the same bits below the width, and
    1 mod 0 is 1 while 0 mod 0 is 0. *)
Lemma lowBits_mod (width first second : Z) :
  0 <= width -> sameLowBits width first second ->
  first mod 2 ^ width = second mod 2 ^ width.
Proof.
  intros widthNonNegative lowBitsAgree.
  apply Z.bits_inj'; intros position positionNonNegative.
  rewrite !Z.testbit_mod_pow2 by assumption.
  destruct (Z.ltb_spec position width) as [inside | outside].
  - apply lowBitsAgree; lia.
  - reflexivity.
Qed.

(** At an unsigned type, whose values run from 0 to 2^width - 1: a
    value whose low bits are those of 2^(width - 1) is 2^(width - 1).
    Outside the range it fails: 2^(width - 1) + 2^width has the same
    low bits (at width 1, 3 has the low bits of 1). *)
Lemma onlyTopBit_unsigned (width value : Z) :
  0 <= value < 2 ^ width ->
  sameLowBits width value (2 ^ (width - 1)) ->
  value = 2 ^ (width - 1).
Proof.
  intros valueInRange lowBitsAgree.
  destruct (Z.ltb_spec width 1) as [widthNonPositive | widthPositive].
  - (* Below width 1 the range holds 0 alone, or nothing, and
       2^(width - 1) is 0. *)
    rewrite Z.pow_neg_r by lia.
    destruct (Z.ltb_spec width 0) as [widthNegative | widthZero].
    + rewrite Z.pow_neg_r in valueInRange by lia.
      lia.
    + replace width with 0 in valueInRange by lia.
      simpl in valueInRange.
      lia.
  - assert (wholeIsTwoHalves := pow_twoHalves width widthPositive).
    assert (halfPositive : 0 < 2 ^ (width - 1))
      by (apply Z.pow_pos_nonneg; lia).
    rewrite <- (Z.mod_small value (2 ^ width)),
      <- (Z.mod_small (2 ^ (width - 1)) (2 ^ width)) by lia.
    apply lowBits_mod; [lia | assumption].
Qed.

(** At a signed type, whose values run from -2^(width - 1) to
    2^(width - 1) - 1: a value whose low bits are those of
    2^(width - 1) is -2^(width - 1), the least of the range. Outside the
    range it fails: 2^(width - 1) has the same low bits (at width 1, 1
    rather than -1). *)
Lemma onlyTopBit_signed (width value : Z) :
  - 2 ^ (width - 1) <= value < 2 ^ (width - 1) ->
  sameLowBits width value (2 ^ (width - 1)) ->
  value = - 2 ^ (width - 1).
Proof.
  intros valueInRange lowBitsAgree.
  destruct (Z.ltb_spec width 1) as [widthNonPositive | widthPositive].
  - (* Below width 1, 2^(width - 1) is 0 and the range is empty. *)
    rewrite Z.pow_neg_r in valueInRange by lia.
    lia.
  - assert (wholeIsTwoHalves := pow_twoHalves width widthPositive).
    (* Both integers lie in the signed range, where the signed remainder
       is the identity, so equal remainders make them equal. *)
    rewrite <- (Z.smod_pow2_small value width),
      <- (Z.smod_pow2_small (- 2 ^ (width - 1)) width) by lia.
    apply Z.smod_inj_mod.
    rewrite (lowBits_mod width value (2 ^ (width - 1)))
      by (assumption || lia).
    replace (- 2 ^ (width - 1)) with (2 ^ (width - 1) + (-1) * 2 ^ width)
      by lia.
    rewrite Z.mod_add by lia.
    reflexivity.
Qed.

(** Half the greatest unsigned value, rounded down, plus one, is
    2^(width - 1). At width 0 it fails: (1 - 1) / 2 + 1 is 1, while
    2^(-1) is 0. *)
Lemma halfMaximum_succ (width : Z) :
  1 <= width -> (2 ^ width - 1) / 2 + 1 = 2 ^ (width - 1).
Proof.
  intros widthPositive.
  assert (wholeIsTwoHalves := pow_twoHalves width widthPositive).
  assert (halfPositive : 0 < 2 ^ (width - 1))
    by (apply Z.pow_pos_nonneg; lia).
  rewrite <- (Z.div_unique_pos (2 ^ width - 1) 2 (2 ^ (width - 1) - 1) 1)
    by lia.
  lia.
Qed.

(** At an unsigned type, the top bit is set exactly when the value is
    at least the value whose low bits are those of 2^(width - 1). At
    width 0 it fails: 0 and 0 are in range, the bit at offset -1 is
    clear, and 0 is at least 0. Outside the ranges it fails as
    [topBit_unsigned] and [onlyTopBit_unsigned] do. *)
Lemma topBit_atLeastTopBit (width topValue value : Z) :
  1 <= width -> 0 <= topValue < 2 ^ width -> 0 <= value < 2 ^ width ->
  sameLowBits width topValue (2 ^ (width - 1)) ->
  Z.testbit value (width - 1) = (topValue <=? value).
Proof.
  intros widthPositive topInRange valueInRange lowBitsAgree.
  rewrite (onlyTopBit_unsigned width topValue) by assumption.
  apply topBit_unsigned; assumption.
Qed.
