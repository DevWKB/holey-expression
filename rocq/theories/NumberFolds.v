(** * The number and clock folds
    The library's [naturalFold], [integerFold] and [boundedFold], which are
    its [digitsFold], and its [decimalFold] and [clockFold], each the fold of
    a machine that reads a character at a time ([foldFilling]); and the
    character automaton of its [realFloatFold], whose fold is
    [HoleyExp.MachineFolds]'s. [digitsFold] holds its fillings
    ([digitsFold_holdsFillings]), so it keeps them. [decimalFold] and
    [clockFold] keep them ([decimalFold_keepsFillings],
    [clockFold_keepsFillings]), as [realFloatFold] does, and none of the
    three holds them ([decimalFold_doesNotHold], [clockFold_doesNotHold],
    [realFloatFold_doesNotHold]): at 5 each shows a filling, and at 5 with a
    point or a colon after it a reason, neither rejected nor ended.
    The machines have the library's states and steps. The shapes differ from
    the library's in four places:
    - a text is a list of characters, as in [HoleyExp.Folds]. Which
      characters are digits, exponent marks and exponent signs are tests,
      any functions, and the minus, the point and the colon are any
      characters;
    - the value of the digits read, the library's [Magnitude], is of any
      type, with any [noDigits], [pushDigit] and [magnitudeValue], and so are
      the limits, as a test that gives the reason for digits out of them, and
      the values the fillings are made of. No theorem here looks at a value;
    - the messages are arguments, any functions of the state and the
      character read, where the library builds them from what may come next;
    - the count of a decimal's fraction digits is a [nat], where the library
      has an [Int], and the values of a clock's later fields are in [Z],
      where the library has an [Integer] and a [Word64].
    Type parameters: [Character] is the type of the characters, [State] the
    type of a machine's states, [Magnitude] the type of the values of the
    digits read, and [Number] the type of the fillings. *)

From Stdlib Require Import List Bool Arith ZArith.
From Stdlib Require Ascii String.
From HoleyExp Require Import Folds TextReadFolds MachineFolds.
Import ListNotations.

(** ** Steps that advance or reject *)

(** The step of a machine that advances on a character or rejects at it: a
    rejected state stays as it is; any other goes where [advance] takes it,
    or, where that is nowhere, is [rejected] with the reason [unexpected]
    gives. The library's [advanceOrReject], which builds that reason from
    what may come next in the state. *)
Definition advanceOrReject {Character State : Type}
    (advance : State -> Character -> option State)
    (rejection : State -> option (list Character))
    (rejected : list Character -> State)
    (unexpected : State -> Character -> list Character)
    (state : State) (character : Character) : State :=
  match rejection state with
  | Some _ => state
  | None =>
      match advance state character with
      | Some next => next
      | None => rejected (unexpected state character)
      end
  end.

Section NumberFolds.
Context {Character : Type} `{CharacterEq Character}.

(** Whether two characters are the same. *)
Definition sameCharacter (first second : Character) : bool :=
  if characterEqDec first second then true else false.

(** A character is the same as itself. *)
Lemma sameCharacter_refl (character : Character) :
  sameCharacter character character = true.
Proof.
  unfold sameCharacter.
  destruct (characterEqDec character character) as [_ | differ];
    [reflexivity | contradiction differ; reflexivity].
Qed.

(** Which characters are digits. *)
Context (isDigit : Character -> bool).

Section DigitValues.
Context {Magnitude Number : Type}.

(** The value of no digits, and the value of digits with one more. *)
Context (noDigits : Magnitude)
  (pushDigit : Magnitude -> Character -> Magnitude).

(** ** Integral numbers *)

Section DigitsFold.

(** Where an integral filling has got to: the library's
    [DigitsReading]. *)
Inductive DigitsReading : Type :=
  (** Nothing is read yet. *)
  | DigitsStart
  (** A minus is read. *)
  | DigitsMinus
  (** Digits are read: whether the number is negative, and its digits so
      far. *)
  | DigitsRead (isNegative : bool) (digits : Magnitude)
  (** The number is rejected, for this reason. *)
  | DigitsRejected (reason : list Character).

(** The minus, and whether the number may start with one; why digits are
    out of the limits, if they are; the reason a state without a filling
    makes; the reason for a character that can't come next; and the filling
    of a number's sign and digits. *)
Context (minus : Character) (allowsMinus : bool)
  (outOfLimits : bool -> Magnitude -> option (list Character))
  (missing : DigitsReading -> list Character)
  (unexpected : DigitsReading -> Character -> list Character)
  (valueOf : bool -> Magnitude -> Number).

(** The state after a character that should be a digit, from [state], whose
    number has the sign [isNegative] and the digits [digits]. The library's
    [readDigit], with its [checked] inline. *)
Definition readDigit (state : DigitsReading) (isNegative : bool)
    (digits : Magnitude) (character : Character) : DigitsReading :=
  if isDigit character then
    match outOfLimits isNegative (pushDigit digits character) with
    | Some reason => DigitsRejected reason
    | None => DigitsRead isNegative (pushDigit digits character)
    end
  else DigitsRejected (unexpected state character).

(** The step on a character: the library's [readCharacter] in
    [digitsFold]. *)
Definition digitsStep (state : DigitsReading) (character : Character)
  : DigitsReading :=
  match state with
  | DigitsStart =>
      if allowsMinus && sameCharacter character minus then DigitsMinus
      else readDigit state false noDigits character
  | DigitsMinus => readDigit state true noDigits character
  | DigitsRead isNegative digits =>
      readDigit state isNegative digits character
  | DigitsRejected _ => state
  end.

(** The filling a state makes, or why it makes none: the library's [result]
    in [digitsFold]. *)
Definition digitsResult (state : DigitsReading)
  : list Character + Number :=
  match state with
  | DigitsRead isNegative digits => inr (valueOf isNegative digits)
  | DigitsRejected reason => inl reason
  | _ => inl (missing state)
  end.

(** Why a state is rejected, if it is: the library's [rejection] in
    [digitsFold]. *)
Definition digitsRejection (state : DigitsReading)
  : option (list Character) :=
  match state with
  | DigitsRejected reason => Some reason
  | _ => None
  end.

(** The library's [digitsFold]: an optional minus, when it is allowed, and
    digits within the limits. [naturalFold] allows no minus and has no
    limits, [integerFold] allows one and has none, and [boundedFold] has its
    type's. *)
Definition digitsFold : FillingFold Character Number :=
  foldFilling digitsStep digitsResult digitsRejection DigitsStart.

(** [digitsFold] holds its fillings, so it keeps them too: past a digit, a
    character is another digit, or rejects. So [naturalFold], [integerFold]
    and [boundedFold] do, at every type. *)
Theorem digitsFold_holdsFillings : HoldsFillings digitsFold.
Proof.
  apply foldFilling_holdsFillings.
  - intros state rejected.
    destruct state; try reflexivity. contradiction rejected. reflexivity.
  - intros state character _ makesFilling.
    destruct state as [| | isNegative digits | reason];
      try discriminate makesFilling.
    cbn [digitsStep]. unfold readDigit.
    destruct (isDigit character); [| left; discriminate].
    destruct (outOfLimits _ _); [left; discriminate | right; reflexivity].
Qed.

End DigitsFold.

(** ** Exact decimals *)

Section DecimalFold.

(** Where a decimal filling has got to: the library's [DecimalReading]. Each
    state past the sign holds whether the number is negative and all its
    digits so far. *)
Inductive DecimalReading : Type :=
  (** Nothing is read yet. *)
  | DecimalStart
  (** A minus is read. *)
  | DecimalMinus
  (** Digits are read, and no point. *)
  | DecimalWhole (isNegative : bool) (digits : Magnitude)
  (** The point is read, and no digit after it. *)
  | DecimalPoint (isNegative : bool) (digits : Magnitude)
  (** This many digits are read after the point. *)
  | DecimalFraction (isNegative : bool) (digits : Magnitude)
      (fractionLength : nat)
  (** The number is rejected, for this reason. *)
  | DecimalRejected (reason : list Character).

(** The minus and the point; the reason a state without a filling makes; the
    reason for a character that can't come next; and the filling of a
    number's sign, its digits and how many of them follow the point. *)
Context (minus point : Character)
  (missing : DecimalReading -> list Character)
  (unexpected : DecimalReading -> Character -> list Character)
  (valueOf : bool -> Magnitude -> nat -> Number).

(** The state a character takes a state to, if it can come next: the
    library's [advance] in [decimalFold], with its [pushTo] inline. *)
Definition decimalAdvance (state : DecimalReading) (character : Character)
  : option DecimalReading :=
  (* The state after the digit, if the character is one. *)
  let digitTo (next : DecimalReading) : option DecimalReading :=
    if isDigit character then Some next else None in
  match state with
  | DecimalStart =>
      if sameCharacter character minus then Some DecimalMinus
      else digitTo (DecimalWhole false (pushDigit noDigits character))
  | DecimalMinus =>
      digitTo (DecimalWhole true (pushDigit noDigits character))
  | DecimalWhole isNegative digits =>
      if sameCharacter character point
      then Some (DecimalPoint isNegative digits)
      else digitTo (DecimalWhole isNegative (pushDigit digits character))
  | DecimalPoint isNegative digits =>
      digitTo (DecimalFraction isNegative (pushDigit digits character) 1)
  | DecimalFraction isNegative digits fractionLength =>
      digitTo (DecimalFraction isNegative (pushDigit digits character)
                 (S fractionLength))
  | DecimalRejected _ => None
  end.

(** The filling a state makes, or why it makes none: the library's [result]
    in [decimalFold]. *)
Definition decimalResult (state : DecimalReading)
  : list Character + Number :=
  match state with
  | DecimalWhole isNegative digits => inr (valueOf isNegative digits 0)
  | DecimalFraction isNegative digits fractionLength =>
      inr (valueOf isNegative digits fractionLength)
  | DecimalRejected reason => inl reason
  | _ => inl (missing state)
  end.

(** Why a state is rejected, if it is: the library's [rejection] in
    [decimalFold]. *)
Definition decimalRejection (state : DecimalReading)
  : option (list Character) :=
  match state with
  | DecimalRejected reason => Some reason
  | _ => None
  end.

(** The step on a character: the library's [advanceOrReject], as
    [decimalFold] uses it. *)
Definition decimalStep : DecimalReading -> Character -> DecimalReading :=
  advanceOrReject decimalAdvance decimalRejection DecimalRejected unexpected.

(** The library's [decimalFold]: an optional minus, digits, and an optional
    point and digits. *)
Definition decimalFold : FillingFold Character Number :=
  foldFilling decimalStep decimalResult decimalRejection DecimalStart.

(** A rejected state makes its reason. *)
Lemma decimal_rejectedMakesReason :
  RejectedMakesReason decimalResult decimalRejection.
Proof.
  intros state rejected.
  destruct state; try reflexivity; contradiction rejected; reflexivity.
Qed.

(** [decimalFold] keeps its fillings. *)
Theorem decimalFold_keepsFillings : KeepsFillings decimalFold.
Proof.
  apply foldFilling_keepsFillings. exact decimal_rejectedMakesReason.
Qed.

(** [decimalFold] doesn't hold its fillings, when some character is a digit:
    past a whole number, the point makes a reason, and the fold reads on.
    With no digit it shows no filling, and so holds them. *)
Theorem decimalFold_doesNotHold (digit : Character) :
  isDigit digit = true -> ~ HoldsFillings decimalFold.
Proof.
  intros digitIs holds. unfold decimalFold, foldFilling in holds.
  rewrite (foldChunks_holdsFillings _ _ _ (foldFilling_readsInTurn _ _ _)
             (foldFilling_rejectionStays _ _ _) decimal_rejectedMakesReason)
    in holds.
  unfold readingAfter in holds. setoid_rewrite stateAfter_machine in holds.
  (* The states that a text of digits, and then the point, goes through. *)
  assert (pointRead : forall (isNegative : bool) (digits : Magnitude),
    decimalStep (DecimalWhole isNegative digits) point
    = DecimalPoint isNegative digits)
    by (intros isNegative digits; cbn; rewrite sameCharacter_refl;
        reflexivity).
  assert (minusRead : decimalStep DecimalMinus digit
                      = DecimalWhole true (pushDigit noDigits digit))
    by (cbn; rewrite digitIs; reflexivity).
  destruct (sameCharacter digit minus) eqn:digitIsMinus.
  - (* The digit is the minus too: the second one is a digit. *)
    assert (startRead : decimalStep DecimalStart digit = DecimalMinus)
      by (cbn; rewrite digitIsMinus; reflexivity).
    specialize (holds [digit; digit] [point]).
    unfold readUnlessRejected in holds. cbn -[decimalStep] in holds.
    rewrite startRead in holds. cbn -[decimalStep] in holds.
    rewrite minusRead in holds. cbn -[decimalStep] in holds.
    rewrite pointRead in holds. discriminate (holds eq_refl eq_refl).
  - assert (startRead : decimalStep DecimalStart digit
                        = DecimalWhole false (pushDigit noDigits digit))
      by (cbn; rewrite digitIsMinus, digitIs; reflexivity).
    specialize (holds [digit] [point]).
    unfold readUnlessRejected in holds. cbn -[decimalStep] in holds.
    rewrite startRead in holds. cbn -[decimalStep] in holds.
    rewrite pointRead in holds. discriminate (holds eq_refl eq_refl).
Qed.

End DecimalFold.

(** ** Durations *)

Section ClockFold.

(** Where a clock filling has got to: the library's [ClockReading]. *)
Inductive ClockReading : Type :=
  (** Nothing is read yet. *)
  | ClockStart
  (** The digits of the first field are read. *)
  | ClockFirst (digits : Magnitude)
  (** A later field is being read: the value of the fields before it, in its
      unit; how many fields after the first there are, this one included; and
      how many digits this field has, and their value. *)
  | ClockLater (before : Z) (fields fieldDigits : nat) (value : Z)
  (** The duration is rejected, for this reason. *)
  | ClockRejected (reason : list Character).

(** The colon; the value of a digit, and of the first field's digits; the
    reason a state without a filling makes; the reason for a character that
    can't come next; and the filling of a count of seconds. *)
Context (colon : Character) (digitValue : Character -> Z)
  (magnitudeValue : Magnitude -> Z)
  (missing : ClockReading -> list Character)
  (unexpected : ClockReading -> Character -> list Character)
  (valueOf : Z -> Number).

(** The value of the fields before a field, joined with the field's own
    value, in the field's unit: the library's [withField]. *)
Definition withField (before value : Z) : Z := (before * 60 + value)%Z.

(** The state a character takes a state to, if it can come next: the
    library's [advance] in [clockFold]. *)
Definition clockAdvance (state : ClockReading) (character : Character)
  : option ClockReading :=
  (* The character's value as a digit. *)
  let digit : Z := digitValue character in
  match state with
  | ClockStart =>
      if isDigit character
      then Some (ClockFirst (pushDigit noDigits character)) else None
  | ClockFirst digits =>
      if isDigit character
      then Some (ClockFirst (pushDigit digits character))
      else if sameCharacter character colon
      then Some (ClockLater (magnitudeValue digits) 1 0 0)
      else None
  | ClockLater before fields 0 _ =>
      if isDigit character && (digit <=? 5)%Z
      then Some (ClockLater before fields 1 digit) else None
  | ClockLater before fields 1 tens =>
      if isDigit character
      then Some (ClockLater before fields 2 (tens * 10 + digit)%Z) else None
  | ClockLater before fields 2 value =>
      if sameCharacter character colon && (fields <? 2)
      then Some (ClockLater (withField before value) (S fields) 0 0)
      else None
  | _ => None
  end.

(** The filling a state makes, or why it makes none: the library's [result]
    in [clockFold]. *)
Definition clockResult (state : ClockReading) : list Character + Number :=
  match state with
  | ClockFirst digits => inr (valueOf (magnitudeValue digits))
  | ClockLater before _ 2 value => inr (valueOf (withField before value))
  | ClockRejected reason => inl reason
  | _ => inl (missing state)
  end.

(** Why a state is rejected, if it is: the library's [rejection] in
    [clockFold]. *)
Definition clockRejection (state : ClockReading)
  : option (list Character) :=
  match state with
  | ClockRejected reason => Some reason
  | _ => None
  end.

(** The step on a character: the library's [advanceOrReject], as
    [clockFold] uses it. *)
Definition clockStep : ClockReading -> Character -> ClockReading :=
  advanceOrReject clockAdvance clockRejection ClockRejected unexpected.

(** The library's [clockFold]: seconds, minutes and seconds, or hours,
    minutes and seconds, joined by colons. *)
Definition clockFold : FillingFold Character Number :=
  foldFilling clockStep clockResult clockRejection ClockStart.

(** A rejected state makes its reason. *)
Lemma clock_rejectedMakesReason :
  RejectedMakesReason clockResult clockRejection.
Proof.
  intros state rejected.
  destruct state; try (contradiction rejected; reflexivity). reflexivity.
Qed.

(** [clockFold] keeps its fillings. *)
Theorem clockFold_keepsFillings : KeepsFillings clockFold.
Proof.
  apply foldFilling_keepsFillings. exact clock_rejectedMakesReason.
Qed.

(** [clockFold] doesn't hold its fillings, when some character is a digit and
    the colon isn't one: past the first field, the colon makes a reason, and
    the fold reads on. With no digit it shows no filling; and if the colon
    were a digit, the first field would read it, so the fold would never
    leave that field, and would show a filling until it ends. *)
Theorem clockFold_doesNotHold (digit : Character) :
  isDigit digit = true -> isDigit colon = false ->
  ~ HoldsFillings clockFold.
Proof.
  intros digitIs colonIs holds. unfold clockFold, foldFilling in holds.
  rewrite (foldChunks_holdsFillings _ _ _ (foldFilling_readsInTurn _ _ _)
             (foldFilling_rejectionStays _ _ _) clock_rejectedMakesReason)
    in holds.
  unfold readingAfter in holds. setoid_rewrite stateAfter_machine in holds.
  (* The states that the digit, and then the colon, go through. *)
  assert (startRead : clockStep ClockStart digit
                      = ClockFirst (pushDigit noDigits digit))
    by (cbn; rewrite digitIs; reflexivity).
  assert (colonRead : forall digits : Magnitude,
    clockStep (ClockFirst digits) colon
    = ClockLater (magnitudeValue digits) 1 0 0)
    by (intros digits; cbn; rewrite colonIs, sameCharacter_refl;
        reflexivity).
  specialize (holds [digit] [colon]).
  unfold readUnlessRejected in holds. cbn -[clockStep] in holds.
  rewrite startRead in holds. cbn -[clockStep] in holds.
  rewrite colonRead in holds. discriminate (holds eq_refl eq_refl).
Qed.

End ClockFold.

End DigitValues.

(** ** Floating-point numbers *)

Section FloatAutomaton.
Context {Number : Type}.

(** Where a floating-point filling has got to, in the grammar of what [show]
    prints for a finite number: the library's [FloatState]. *)
Inductive FloatState : Type :=
  (** Nothing is read yet. *)
  | FloatStart
  (** A minus is read. *)
  | FloatMinus
  (** Digits are read, and no point. *)
  | FloatWhole
  (** The point is read, and no digit after it. *)
  | FloatDot
  (** Digits are read after the point. *)
  | FloatFraction
  (** The exponent mark is read. *)
  | FloatExponentMark
  (** The exponent's sign is read. *)
  | FloatExponentSign
  (** Digits of the exponent are read. *)
  | FloatExponent
  (** The number is rejected, for this reason. *)
  | FloatRejected (reason : list Character).

(** The minus and the point; which characters are exponent marks, and which
    are signs of an exponent; the reason a state without a filling makes; the
    reason for a character that can't come next; and the conversion of a
    number's text. *)
Context (minus point : Character)
  (isExponentMark isExponentSign : Character -> bool)
  (missing : FloatState -> list Character)
  (unexpected : FloatState -> Character -> list Character)
  (convert : list Character -> list Character + Number).

(** The state a character takes a state to, if it can come next: the
    library's [advance] in [realFloatFold]. *)
Definition floatAdvance (state : FloatState) (character : Character)
  : option FloatState :=
  (* The state after the digit, if the character is one. *)
  let digitTo (next : FloatState) : option FloatState :=
    if isDigit character then Some next else None in
  match state with
  | FloatStart =>
      if sameCharacter character minus then Some FloatMinus
      else digitTo FloatWhole
  | FloatMinus => digitTo FloatWhole
  | FloatWhole =>
      if sameCharacter character point then Some FloatDot
      else if isExponentMark character then Some FloatExponentMark
      else digitTo FloatWhole
  | FloatDot => digitTo FloatFraction
  | FloatFraction =>
      if isExponentMark character then Some FloatExponentMark
      else digitTo FloatFraction
  | FloatExponentMark =>
      if isExponentSign character then Some FloatExponentSign
      else digitTo FloatExponent
  | FloatExponentSign => digitTo FloatExponent
  | FloatExponent => digitTo FloatExponent
  | FloatRejected _ => None
  end.

(** What a state that isn't rejected makes of the text read: the library's
    [result] in [realFloatFold]. *)
Definition floatConvert (state : FloatState) (text : list Character)
  : list Character + Number :=
  match state with
  | FloatWhole | FloatFraction | FloatExponent => convert text
  | _ => inl (missing state)
  end.

(** Why a state is rejected, if it is: the library's [rejection] in
    [realFloatFold]. *)
Definition floatRejection (state : FloatState) : option (list Character) :=
  match state with
  | FloatRejected reason => Some reason
  | _ => None
  end.

(** The step on a character: the library's [readCharacter] in
    [realFloatFold]. *)
Definition floatStep : FloatState -> Character -> FloatState :=
  advanceOrReject floatAdvance floatRejection FloatRejected unexpected.

(** The library's [realFloatFold], with its own automaton. *)
Definition libraryFloatFold : FillingFold Character Number :=
  realFloatFold floatStep floatConvert floatRejection FloatStart.

(** [realFloatFold], with its own automaton, doesn't hold its fillings, when
    some digit isn't the minus and the conversion reads it: past a whole
    number, the point makes a reason, and the fold reads on. With no digit it
    shows no filling; nor does it when the minus is the only digit, so that a
    number has at least two characters, and the conversion reads only texts
    of one; nor when the conversion reads no text. *)
Theorem realFloatFold_doesNotHold (digit : Character) :
  isDigit digit = true -> digit <> minus ->
  isFilling (convert [digit]) = true ->
  ~ HoldsFillings libraryFloatFold.
Proof.
  intros digitIs notMinus converts holds.
  unfold libraryFloatFold, realFloatFold in holds.
  rewrite (foldChunks_holdsFillings _ _ _ (keptTextStep_readsInTurn _ _ _)
             (keptTextStep_rejectionStays _ _ _)
             (keptText_rejectedMakesReason _ _)) in holds.
  (* The states that the digit, and then the point, go through. *)
  assert (startRead : floatStep FloatStart digit = FloatWhole).
  { cbn. unfold sameCharacter.
    destruct (characterEqDec digit minus) as [isMinus | _];
      [contradiction notMinus | rewrite digitIs; reflexivity]. }
  assert (pointRead : floatStep FloatWhole point = FloatDot)
    by (cbn; rewrite sameCharacter_refl; reflexivity).
  specialize (holds [digit] [point]).
  unfold readingAfter, stateAfter, keptTextStep, keptTextResult,
    keptTextRejection, readByCharacters, readUnlessRejected in holds.
  cbn -[floatStep] in holds. rewrite startRead in holds.
  cbn -[floatStep] in holds. rewrite pointRead in holds.
  discriminate (holds converts eq_refl).
Qed.

End FloatAutomaton.

End NumberFolds.

(** ** Worked examples

    The experiment [machine-fold-examples] evaluates the library's folds on
    the same pieces, with the same results. Digits are read as their value in
    [Z], and each message is the library's at the states where an example
    shows one. *)

Module NumberFoldExamples.
Import Ascii String.
Import FoldExamples SpanFoldExamples.

(** Whether a character is a decimal digit: the library's [isDigit]. *)
Definition isDecimalDigit (character : ascii) : bool :=
  (48 <=? nat_of_ascii character) && (nat_of_ascii character <=? 57).

(** The value of a decimal digit character. *)
Definition decimalDigitValue (character : ascii) : Z :=
  Z.of_nat (nat_of_ascii character - 48).

(** The value of digits with one more. *)
Definition pushDecimalDigit (digits : Z) (character : ascii) : Z :=
  (digits * 10 + decimalDigitValue character)%Z.

(** A magnitude with its sign: the library's [withSign]. *)
Definition withSign (isNegative : bool) (digits : Z) : Z :=
  if isNegative then (- digits)%Z else digits.

(** The library's [boundedFold] at [Word8]. *)
Definition word8Fold : FillingFold ascii Z :=
  digitsFold isDecimalDigit 0%Z pushDecimalDigit "-"%char false
    (fun _ digits =>
       if (255 <? digits)%Z then Some (textOf "out of range for Word8")
       else None)
    (fun _ => textOf "expecting a digit")
    (fun _ => unexpectedCharacter (textOf "a digit")) withSign.

(** The library's [integerFold]. *)
Definition signedFold : FillingFold ascii Z :=
  digitsFold isDecimalDigit 0%Z pushDecimalDigit "-"%char true
    (fun _ _ => None)
    (fun _ => textOf "expecting a digit")
    (fun _ => unexpectedCharacter (textOf "a digit")) withSign.

(** 256 is out of range, so the fold ends at 25; and a minus with no digit
    after it makes no filling to end at, so the fold rejects. *)
Example digits_cut :
  (foldOutputs (foldMore word8Fold (textOf "256")),
   foldOutputs (foldMore signedFold (textOf "-12")),
   foldOutputs (foldMore (foldMore signedFold (textOf "-")) (textOf "x")))
  = ((inl (textOf "out of range for Word8"), None,
      Some (25%Z, textOf "6")),
     (inr (-12)%Z, None, None),
     (inl (textOf "unexpected 'x', expecting a digit"),
      Some (textOf "unexpected 'x', expecting a digit"), None)).
Proof. reflexivity. Qed.

(** The library's [decimalFold], its filling as a number and how many of its
    digits follow the point. *)
Definition tenthsFold : FillingFold ascii (Z * nat) :=
  decimalFold isDecimalDigit 0%Z pushDecimalDigit "-"%char "."%char
    (fun _ => textOf "expecting a digit")
    (fun _ => unexpectedCharacter (textOf "a digit"))
    (fun isNegative digits fractionLength =>
       (withSign isNegative digits, fractionLength)).

(** At 5 and a point the fold shows a reason and reads on, so it doesn't hold
    the filling 5; a character that is no digit ends it at 5, and it hands
    back the point too. *)
Example decimal_cut :
  (foldOutputs (foldMore tenthsFold (textOf "-102.5")),
   foldOutputs (foldMore tenthsFold (textOf "5.")),
   foldOutputs (foldMore (foldMore tenthsFold (textOf "5.")) (textOf "x")))
  = ((inr ((-1025)%Z, 1), None, None),
     (inl (textOf "expecting a digit"), None, None),
     (inl (textOf "unexpected 'x', expecting a digit"), None,
      Some ((5%Z, 0), textOf ".x"))).
Proof. reflexivity. Qed.

(** The library's [clockFold]. *)
Definition secondsFold : FillingFold ascii Z :=
  clockFold isDecimalDigit 0%Z pushDecimalDigit ":"%char decimalDigitValue
    (fun digits => digits)
    (fun _ => textOf "expecting a digit from 0 to 5")
    (fun _ => unexpectedCharacter (textOf "a digit from 0 to 5"))
    (fun seconds => seconds).

(** An hour, 30 minutes and 5 seconds; a colon with nothing after it, at
    which the fold shows a reason and reads on; and a second field that can't
    be 60, so that the fold ends at the first one. *)
Example clock_cut :
  (foldOutputs (foldMore secondsFold (textOf "1:30:05")),
   foldOutputs (foldMore secondsFold (textOf "1:")),
   foldOutputs (foldMore (foldMore secondsFold (textOf "1:")) (textOf "60")))
  = ((inr 5405%Z, None, None),
     (inl (textOf "expecting a digit from 0 to 5"), None, None),
     (inl (textOf "unexpected '6', expecting a digit from 0 to 5"), None,
      Some (1%Z, textOf ":60"))).
Proof. reflexivity. Qed.

(** The library's [realFloatFold], its filling as the number's text. *)
Definition floatTextFold : FillingFold ascii (list ascii) :=
  libraryFloatFold isDecimalDigit "-"%char "."%char (memberOf (textOf "eE"))
    (memberOf (textOf "+-"))
    (fun _ => textOf "expecting a digit")
    (fun _ => unexpectedCharacter (textOf "a digit")) inr.

(** A number with every part; and 5 with a point, as for [decimalFold]. *)
Example float_cut :
  (foldOutputs (foldMore floatTextFold (textOf "-1.5e-3")),
   foldOutputs (foldMore floatTextFold (textOf "5.")),
   foldOutputs
     (foldMore (foldMore floatTextFold (textOf "5.")) (textOf "x")))
  = ((inr (textOf "-1.5e-3"), None, None),
     (inl (textOf "expecting a digit"), None, None),
     (inl (textOf "unexpected 'x', expecting a digit"), None,
      Some (textOf "5", textOf ".x"))).
Proof. reflexivity. Qed.

End NumberFoldExamples.
