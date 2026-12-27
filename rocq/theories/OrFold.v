(** * The either folds

    The library's [orFold], a fold of two alternatives that both read
    every chunk, and [eitherFold], the same for folds of different
    fillings: a translation of [LeftPast], [withEndValue],
    [settledRightValue], [alternativesWith], [orFold] and [eitherFold] of
    [Data.HoleyExp.FillingFolds].

    Over two lawful folds, the either fold shows, after any pieces, a
    function of their text ([orOutputsAt]), and so it is lawful. It keeps
    its fillings when both sides are lawful and keep theirs. Keeping them
    alone is not enough ([OrFoldExamples.orFold_keeping_needsLawful]).

    Both commute with mapping over the fillings, whether or not the sides
    are lawful ([orFold_mapped], [eitherFold_mapped]).

    The shapes differ from the library's in three places:
    - the join of two reasons, the library's [bothReasons], is an
      argument: any function will do;
    - the local definitions of [alternativesWith] are at the top level,
      for proofs to use: [pastKept] and [settledRight] as the pair
      [settledSides], and [pastAfter];
    - its three outputs are one table, [eitherOutputs], over which sides
      have rejected, where the library matches on that once per output.

    Type parameters: [Character] is the type of the characters, and
    [Filling] the type of the fillings; [Left] and [Right] are the types
    of the two sides' fillings when they differ. *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require Ascii String.
From HoleyExp Require Import Folds TextReadFolds MachineFolds.
Import ListNotations.

(** ** The folds *)

Section OrFold.
Context {Character Filling : Type}.

(** Joins the reasons of two alternatives that both fail. *)
Context (bothReasons : list Character -> list Character -> list Character).

(** What the either fold keeps of its left fold's past: the library's
    [LeftPast]. *)
Inductive LeftPast : Type :=
(** The right fold reads on: the left fold before any text, and the
    chunks read since, latest first. *)
| LeftSince (leftStart : FillingFold Character Filling)
    (chunksRead : list (list Character))
(** The right fold has ended, with its value settled, or has rejected:
    nothing is kept. *)
| LeftForgotten.

(** [sideFold] with the value of its end replaced, reading on as
    [sideFold] does: the library's [withEndValue]. *)
CoFixpoint withEndValue (endValue : Filling)
    (sideFold : FillingFold Character Filling)
  : FillingFold Character Filling :=
  MkFillingFold (fillingSoFar sideFold) (fillingRejected sideFold)
    (option_map (mapEnded (fun _ => endValue)) (fillingEnded sideFold))
    (fun chunk => withEndValue endValue (foldMore sideFold chunk)).

(** The value of the right fold's end: the left fold's filling at the
    text before that end if it shows one, and otherwise [rightValue]. The
    library's [settledRightValue]. *)
Definition settledRightValue (leftStart : FillingFold Character Filling)
    (chunksRead : list (list Character)) (rightValue : Filling)
    (handedBack : list Character) : Filling :=
  match runFold leftStart
          (dropEnd (length handedBack) (concatReversed chunksRead)) with
  | inl _ => rightValue
  | inr leftValue => leftValue
  end.

(** What is kept of the left fold's past from here on, and the right fold
    with the value of its end settled once it has ended: the library's
    local [pastKept] and [settledRight]. *)
Definition settledSides (leftPast : LeftPast)
    (rightFold : FillingFold Character Filling)
  : LeftPast * FillingFold Character Filling :=
  match leftPast with
  | LeftForgotten => (leftPast, rightFold)
  | LeftSince leftStart chunksRead =>
      match fillingRejected rightFold, fillingEnded rightFold with
      | Some _, _ => (LeftForgotten, rightFold)
      | None, Some (rightValue, handedBack) =>
          (LeftForgotten,
           withEndValue
             (settledRightValue leftStart chunksRead rightValue handedBack)
             rightFold)
      | None, None => (leftPast, rightFold)
      end
  end.

(** The past kept, after reading [chunk]: the library's local
    [pastAfter]. *)
Definition pastAfter (pastKept : LeftPast) (chunk : list Character)
  : LeftPast :=
  match pastKept with
  | LeftSince leftStart chunksRead => LeftSince leftStart (chunk :: chunksRead)
  | LeftForgotten => LeftForgotten
  end.

(** [change] applied to the reason of [wholeReading], a filling left as
    it is: the library's [first] on [Either]. *)
Definition mapReason (change : list Character -> list Character)
    (wholeReading : list Character + Filling) : list Character + Filling :=
  match wholeReading with
  | inl reason => inl (change reason)
  | inr value => inr value
  end.

(** The end of two sides that both read the same text: once both have
    ended, the longer reading, which hands back less, or the left one's
    when they are as long. *)
Definition longerEnd (leftEnded rightEnded : option (Filling * list Character))
  : option (Filling * list Character) :=
  match leftEnded, rightEnded with
  | Some (leftValue, leftBack), Some (rightValue, rightBack) =>
      if length rightBack <? length leftBack then Some (rightValue, rightBack)
      else Some (leftValue, leftBack)
  | _, _ => None
  end.

(** What the either fold shows, from what its two sides show, the right
    side's end settled: the library's local [soFar], its
    [fillingRejected] and its local [ended], as one table over which
    sides have rejected. *)
Definition eitherOutputs
    (leftOutputs rightOutputs
      : (list Character + Filling) * option (list Character)
        * option (Filling * list Character))
  : (list Character + Filling) * option (list Character)
    * option (Filling * list Character) :=
  match leftOutputs, rightOutputs with
  | (leftSoFar, leftRejected, leftEnded),
    (rightSoFar, rightRejected, rightEnded) =>
      match leftRejected, rightRejected with
      | Some leftReason, Some rightReason =>
          (inl (bothReasons leftReason rightReason),
           Some (bothReasons leftReason rightReason), None)
      | Some leftReason, None =>
          (mapReason (bothReasons leftReason) rightSoFar, None, rightEnded)
      | None, Some rightReason =>
          (mapReason (fun leftReason => bothReasons leftReason rightReason)
             leftSoFar, None, leftEnded)
      | None, None =>
          (match leftSoFar with
           | inl leftReason => mapReason (bothReasons leftReason) rightSoFar
           | inr leftValue => inr leftValue
           end, None, longerEnd leftEnded rightEnded)
      end
  end.

(** The either fold of two folds that have read the same text, given what
    it keeps of the left fold's past: the library's
    [alternativesWith]. *)
CoFixpoint alternativesWith (leftPast : LeftPast)
    (leftFold rightFold : FillingFold Character Filling)
  : FillingFold Character Filling :=
  (* The past kept from here on, and the right fold, its end settled. *)
  let settled : LeftPast * FillingFold Character Filling :=
    settledSides leftPast rightFold in
  (* What the either fold shows. *)
  let outputs : (list Character + Filling) * option (list Character)
                * option (Filling * list Character) :=
    eitherOutputs (foldOutputs leftFold) (foldOutputs (snd settled)) in
  MkFillingFold (fst (fst outputs)) (snd (fst outputs)) (snd outputs)
    (fun chunk =>
       alternativesWith (pastAfter (fst settled) chunk)
         (foldMore leftFold chunk) (foldMore (snd settled) chunk)).

(** Both folds read every chunk, and the left one's filling counts when
    both accept: the library's [orFold]. *)
Definition orFold (leftFold rightFold : FillingFold Character Filling)
  : FillingFold Character Filling :=
  alternativesWith (LeftSince leftFold []) leftFold rightFold.

(** ** What the either fold shows *)

(** An end of the right fold with its value settled, after
    [chunksRead]. *)
Definition settledEnd (leftStart : FillingFold Character Filling)
    (chunksRead : list (list Character)) (ended : Filling * list Character)
  : Filling * list Character :=
  (settledRightValue leftStart chunksRead (fst ended) (snd ended), snd ended).

(** What the either fold shows after [text]: the table of what each side
    shows after it, the right side's end settled by the left fold's
    reading of the text before that end. *)
Definition orOutputsAt (leftFold rightFold : FillingFold Character Filling)
    (text : list Character)
  : (list Character + Filling) * option (list Character)
    * option (Filling * list Character) :=
  eitherOutputs (foldOutputs (foldMore leftFold text))
    (fillingSoFar (foldMore rightFold text),
     fillingRejected (foldMore rightFold text),
     option_map (settledEnd leftFold [text])
       (fillingEnded (foldMore rightFold text))).

(** The outputs of [alternativesWith] are the table's. *)
Lemma alternativesWith_outputs (leftPast : LeftPast)
    (leftFold rightFold : FillingFold Character Filling) :
  foldOutputs (alternativesWith leftPast leftFold rightFold)
  = eitherOutputs (foldOutputs leftFold)
      (foldOutputs (snd (settledSides leftPast rightFold))).
Proof.
  unfold foldOutputs at 1. cbn [alternativesWith fillingSoFar
    fillingRejected fillingEnded].
  destruct (eitherOutputs _ _) as [[soFar rejected] ended]. reflexivity.
Qed.

(** The settled value depends only on the text of the chunks read, and
    stays the same when more text is read and handed back. *)
Lemma settledRightValue_more (leftStart : FillingFold Character Filling)
    (chunksRead laterChunks : list (list Character)) (rightValue : Filling)
    (handedBack more : list Character) :
  concatReversed laterChunks = concatReversed chunksRead ++ more ->
  settledRightValue leftStart laterChunks rightValue (handedBack ++ more)
  = settledRightValue leftStart chunksRead rightValue handedBack.
Proof.
  intros laterText. unfold settledRightValue.
  rewrite laterText, dropEnd_app. reflexivity.
Qed.

(** At a text split at the right fold's end, the settled value is the left
    fold's filling of the text before the end, if it shows one. *)
Lemma settledRightValue_split (leftStart : FillingFold Character Filling)
    (beforeEnd handedBack : list Character) (rightValue : Filling) :
  settledRightValue leftStart [beforeEnd ++ handedBack] rightValue handedBack
  = match runFold leftStart beforeEnd with
    | inl _ => rightValue
    | inr leftValue => leftValue
    end.
Proof.
  change handedBack with ([] ++ handedBack) at 2.
  rewrite (settledRightValue_more leftStart [beforeEnd]).
  - unfold settledRightValue, concatReversed, dropEnd. cbn [rev app concat].
    rewrite app_nil_r, Nat.sub_0_r, firstn_all. reflexivity.
  - unfold concatReversed. cbn [rev app concat]. rewrite !app_nil_r.
    reflexivity.
Qed.

(** ** The either fold is lawful *)

Section TwoSides.

(** The two sides, both lawful. *)
Context (leftFold rightFold : FillingFold Character Filling)
  (leftLawful : Lawful leftFold) (rightLawful : Lawful rightFold).

(** [reached] is the either fold having read [pieces]. Both sides have
    read them, and the right one reads on, with the left fold's past
    kept; or it has rejected; or it has ended, and has its settled
    value. In the last two cases the past is forgotten. *)
Definition RepresentsEither (pieces : list (list Character))
    (reached : FillingFold Character Filling) : Prop :=
  (* Each side, having read the pieces. *)
  let leftReached : FillingFold Character Filling :=
    fold_left foldMore pieces leftFold in
  let rightReached : FillingFold Character Filling :=
    fold_left foldMore pieces rightFold in
  reached = alternativesWith (LeftSince leftFold (rev pieces))
              leftReached rightReached
  \/ (fillingRejected rightReached <> None
      /\ reached = alternativesWith LeftForgotten leftReached rightReached)
  \/ (exists (rightValue : Filling) (handedBack : list Character),
        fillingEnded rightReached = Some (rightValue, handedBack)
        /\ reached
           = alternativesWith LeftForgotten leftReached
               (withEndValue
                  (settledRightValue leftFold [concat pieces] rightValue
                     handedBack)
                  rightReached)).

(** The either fold's invariant is kept by reading a chunk. *)
Lemma representsEither_step (pieces : list (list Character))
    (reached : FillingFold Character Filling) (chunk : list Character) :
  RepresentsEither pieces reached ->
  RepresentsEither (pieces ++ [chunk]) (foldMore reached chunk).
Proof.
  unfold RepresentsEither. rewrite !fold_left_app. cbn [fold_left].
  destruct (rightLawful pieces chunk)
    as (_ & _ & rejectionFinal & endFinal & _).
  rewrite concat_app. cbn [concat]. rewrite app_nil_r.
  intros [pastKept | [[rejected isReached]
                     | (rightValue & handedBack & endedIs & isReached)]].
  - subst reached. cbn [alternativesWith foldMore]. unfold settledSides.
    destruct (fillingRejected (fold_left foldMore pieces rightFold))
      as [reason |] eqn:rejectedIs.
    { right. left. split; [| reflexivity].
      apply rejectionFinal. discriminate. }
    destruct (fillingEnded (fold_left foldMore pieces rightFold))
      as [[rightValue handedBack] |] eqn:endedIs.
    + right. right. exists rightValue, (handedBack ++ chunk).
      split; [exact (proj1 (endFinal _ _ eq_refl)) |].
      cbn [fst snd pastAfter withEndValue foldMore].
      rewrite (settledRightValue_more leftFold (rev pieces));
        [reflexivity |].
      unfold concatReversed. rewrite rev_involutive. cbn [rev app concat].
      apply app_nil_r.
    + left. cbn [fst snd pastAfter]. rewrite rev_unit. reflexivity.
  - right. left. subst reached.
    split; [exact (proj2 (rejectionFinal rejected)) | reflexivity].
  - right. right. subst reached. exists rightValue, (handedBack ++ chunk).
    split; [exact (proj1 (endFinal _ _ endedIs)) |].
    rewrite (settledRightValue_more leftFold [concat pieces]);
      [reflexivity |].
    unfold concatReversed. cbn [rev app concat]. rewrite !app_nil_r.
    reflexivity.
Qed.

(** Under the either fold's invariant, the fold shows [orOutputsAt] of the
    text read. *)
Lemma representsEither_outputs (pieces : list (list Character))
    (reached : FillingFold Character Filling) :
  RepresentsEither pieces reached ->
  foldOutputs reached = orOutputsAt leftFold rightFold (concat pieces).
Proof.
  intros represents. unfold orOutputsAt.
  destruct (lawful_pieces leftFold leftLawful pieces)
    as (leftSoFar & leftRejected & leftEnded).
  destruct (lawful_pieces rightFold rightLawful pieces)
    as (rightSoFar & rightRejected & rightEnded).
  destruct (rightLawful pieces []) as (_ & _ & _ & _ & neverBoth & _).
  unfold foldOutputs at 2.
  rewrite <- leftSoFar, <- leftRejected, <- leftEnded, <- rightSoFar,
    <- rightRejected, <- rightEnded.
  destruct represents
    as [isReached | [[rejected isReached]
                    | (rightValue & handedBack & endedIs & isReached)]];
    subst reached; rewrite alternativesWith_outputs;
    unfold settledSides, foldOutputs.
  - destruct (fillingRejected (fold_left foldMore pieces rightFold))
      as [reason |] eqn:rejectedIs.
    { destruct neverBoth as [notRejected | notEnded]; [discriminate |].
      cbn [snd]. rewrite rejectedIs, notEnded. reflexivity. }
    destruct (fillingEnded (fold_left foldMore pieces rightFold))
      as [[rightValue handedBack] |] eqn:endedIs; cbn [snd];
      [| rewrite rejectedIs, endedIs; reflexivity].
    cbn [withEndValue fillingSoFar fillingRejected fillingEnded].
    rewrite rejectedIs, endedIs.
    cbn [option_map]. unfold mapEnded, settledEnd. cbn [fst snd].
    (* The same text, as its pieces and joined. *)
    unfold settledRightValue, concatReversed. rewrite rev_involutive.
    cbn [rev app concat]. rewrite app_nil_r. reflexivity.
  - destruct neverBoth as [notRejected | notEnded]; [contradiction |].
    cbn [snd]. rewrite notEnded. reflexivity.
  - cbn [snd withEndValue fillingSoFar fillingRejected fillingEnded].
    rewrite endedIs. reflexivity.
Qed.

(** The either fold of two lawful folds shows, after any pieces,
    [orOutputsAt] of their text. *)
Theorem orFold_reached (pieces : list (list Character)) :
  foldOutputs (fold_left foldMore pieces (orFold leftFold rightFold))
  = orOutputsAt leftFold rightFold (concat pieces).
Proof.
  revert pieces.
  apply (outputs_byInvariant _ RepresentsEither).
  - left. reflexivity.
  - exact representsEither_step.
  - exact representsEither_outputs.
Qed.

(** Where the left side shows a filling and has not rejected, the either
    fold shows that filling. *)
Lemma orOutputsAt_leftFilling (text : list Character) (value : Filling) :
  fillingSoFar (foldMore leftFold text) = inr value ->
  fillingRejected (foldMore leftFold text) = None ->
  fst (fst (orOutputsAt leftFold rightFold text)) = inr value.
Proof.
  intros soFarIs notRejected. unfold orOutputsAt, foldOutputs, eitherOutputs.
  rewrite soFarIs, notRejected.
  destruct (fillingRejected (foldMore rightFold text)); reflexivity.
Qed.

(** Where the left side shows a reason, and the right one a filling and
    has not rejected, the either fold shows the right filling. *)
Lemma orOutputsAt_rightFilling (text leftReason : list Character)
    (value : Filling) :
  fillingSoFar (foldMore leftFold text) = inl leftReason ->
  fillingSoFar (foldMore rightFold text) = inr value ->
  fillingRejected (foldMore rightFold text) = None ->
  fst (fst (orOutputsAt leftFold rightFold text)) = inr value.
Proof.
  intros leftIs rightIs notRejected.
  unfold orOutputsAt, foldOutputs, eitherOutputs.
  rewrite leftIs, rightIs, notRejected.
  destruct (fillingRejected (foldMore leftFold text)); reflexivity.
Qed.

End TwoSides.

(** An ended lawful fold shows its value at the text before its end, and
    has not rejected there. *)
Lemma lawful_beforeEnd (sideFold : FillingFold Character Filling)
    (text handedBack : list Character) (value : Filling) :
  Lawful sideFold ->
  fillingEnded (foldMore sideFold text) = Some (value, handedBack) ->
  exists beforeEnd : list Character,
    text = beforeEnd ++ handedBack
    /\ fillingSoFar (foldMore sideFold beforeEnd) = inr value
    /\ fillingRejected (foldMore sideFold beforeEnd) = None.
Proof.
  intros lawful endedIs.
  pose proof (lawful_byTextRead sideFold lawful) as byTextRead.
  destruct (byTextRead text []) as (_ & _ & _ & endFilling).
  destruct (endFilling value handedBack endedIs)
    as (beforeEnd & textIs & fillingIs).
  exists beforeEnd. split; [exact textIs |]. split; [exact fillingIs |].
  (* A rejected fold shows a reason, not a filling. *)
  destruct (byTextRead beforeEnd []) as (rejectionFinal & _).
  destruct (fillingRejected (foldMore sideFold beforeEnd)) as [reason |];
    [| reflexivity].
  destruct rejectionFinal as [[wholeReason reasonIs] _]; [discriminate |].
  rewrite fillingIs in reasonIs. discriminate.
Qed.

(** Over two lawful folds, [orOutputsAt] keeps the last four fold
    laws. *)
Theorem orOutputsAt_lawfulByTextRead
    (leftFold rightFold : FillingFold Character Filling) :
  Lawful leftFold -> Lawful rightFold ->
  LawfulByTextRead
    (fun text => fst (fst (orOutputsAt leftFold rightFold text)))
    (fun text => snd (fst (orOutputsAt leftFold rightFold text)))
    (fun text => snd (orOutputsAt leftFold rightFold text)).
Proof.
  intros leftLawful rightLawful text more.
  destruct (lawful_byTextRead leftFold leftLawful text more)
    as (leftRejection & leftEnd & leftNeverBoth & _).
  destruct (lawful_byTextRead rightFold rightLawful text more)
    as (rightRejection & rightEnd & rightNeverBoth & _).
  (* The end is a side's own: the left one's, or the right one's,
     settled. *)
  assert (endOfSide : forall (value : Filling) (back : list Character),
    snd (orOutputsAt leftFold rightFold text) = Some (value, back) ->
    fillingEnded (foldMore leftFold text) = Some (value, back)
    \/ exists rightValue : Filling,
         fillingEnded (foldMore rightFold text) = Some (rightValue, back)
         /\ value = settledRightValue leftFold [text] rightValue back).
  { intros value back. unfold orOutputsAt, eitherOutputs, foldOutputs.
    destruct (fillingRejected (foldMore leftFold text)),
      (fillingRejected (foldMore rightFold text)),
      (fillingEnded (foldMore leftFold text)) as [[leftValue leftBack] |],
      (fillingEnded (foldMore rightFold text)) as [[rightValue rightBack] |];
      cbn [option_map settledEnd longerEnd fst snd]; try discriminate;
      try (destruct (_ <? _));
      intros endedIs; injection endedIs as valueIs backIs; subst value back;
      first [left; reflexivity
            | right; exists rightValue; split; reflexivity]. }
  split; [| split; [| split]].
  - (* A rejection is final: both sides have rejected. *)
    unfold orOutputsAt, eitherOutputs, foldOutputs.
    destruct (fillingRejected (foldMore leftFold text)) as [leftReason |],
      (fillingRejected (foldMore rightFold text)) as [rightReason |];
      cbn [fst snd]; intros rejected; try contradiction.
    split; [eexists; reflexivity |].
    destruct leftRejection as [_ leftStays]; [discriminate |].
    destruct rightRejection as [_ rightStays]; [discriminate |].
    destruct (fillingRejected (foldMore leftFold (text ++ more)));
      [| contradiction].
    destruct (fillingRejected (foldMore rightFold (text ++ more)));
      [discriminate | contradiction].
  - (* An end is final: the same side's, settled at the same text. *)
    intros value back.
    (* The settled value stays the same. *)
    assert (settledSame : forall rightValue : Filling, forall rightBack,
      settledRightValue leftFold [text ++ more] rightValue (rightBack ++ more)
      = settledRightValue leftFold [text] rightValue rightBack).
    { intros rightValue rightBack. apply settledRightValue_more.
      unfold concatReversed. cbn [rev app concat]. rewrite !app_nil_r.
      reflexivity. }
    unfold orOutputsAt, eitherOutputs, foldOutputs.
    destruct (fillingRejected (foldMore leftFold text)) as [leftReason |],
      (fillingRejected (foldMore rightFold text)) as [rightReason |];
      cbn [fst snd]; [discriminate | | |].
    + destruct leftRejection as [_ leftStays]; [discriminate |].
      destruct (fillingRejected (foldMore leftFold (text ++ more)));
        [| contradiction].
      destruct (fillingEnded (foldMore rightFold text))
        as [[rightValue rightBack] |]; [| discriminate].
      destruct (rightEnd _ _ eq_refl) as [endedOn notRejected].
      rewrite endedOn, notRejected. cbn [option_map fst snd].
      unfold settledEnd. cbn [fst snd]. rewrite settledSame.
      intros endedIs. injection endedIs as valueIs backIs.
      subst value back. split; reflexivity.
    + destruct rightRejection as [_ rightStays]; [discriminate |].
      destruct (fillingRejected (foldMore rightFold (text ++ more)));
        [| contradiction].
      intros endedIs. destruct (leftEnd _ _ endedIs) as [endedOn notRejected].
      rewrite endedOn, notRejected. split; reflexivity.
    + destruct (fillingEnded (foldMore leftFold text))
        as [[leftValue leftBack] |]; [| discriminate].
      destruct (fillingEnded (foldMore rightFold text))
        as [[rightValue rightBack] |]; [| discriminate].
      destruct (leftEnd _ _ eq_refl) as [leftEndedOn leftNotRejected].
      destruct (rightEnd _ _ eq_refl) as [rightEndedOn rightNotRejected].
      rewrite leftEndedOn, leftNotRejected, rightEndedOn, rightNotRejected.
      cbn [option_map fst snd]. unfold settledEnd. cbn [fst snd longerEnd].
      rewrite settledSame, !length_app.
      (* Both texts handed back grow alike, so the same end is picked. *)
      replace (length rightBack + length more <? length leftBack + length more)
        with (length rightBack <? length leftBack)
        by (destruct (Nat.ltb_spec (length rightBack) (length leftBack)),
              (Nat.ltb_spec (length rightBack + length more)
                 (length leftBack + length more)); lia || reflexivity).
      destruct (length rightBack <? length leftBack);
        intros endedIs; injection endedIs as valueIs backIs;
        subst value back; split; reflexivity.
  - (* Never both rejected and ended. *)
    unfold orOutputsAt, eitherOutputs, foldOutputs.
    destruct (fillingRejected (foldMore leftFold text)),
      (fillingRejected (foldMore rightFold text)); cbn [fst snd]; auto.
  - (* The value is the whole reading of the text before the end. *)
    intros value back endedIs.
    destruct (endOfSide value back endedIs)
      as [leftEnded | (rightValue & rightEnded & valueIs)].
    + destruct (lawful_beforeEnd leftFold text back value leftLawful leftEnded)
        as (beforeEnd & textIs & soFarIs & notRejected).
      exists beforeEnd. split; [exact textIs |].
      apply orOutputsAt_leftFilling; assumption.
    + destruct (lawful_beforeEnd rightFold text back rightValue rightLawful
                  rightEnded) as (beforeEnd & textIs & soFarIs & notRejected).
      exists beforeEnd. split; [exact textIs |].
      rewrite textIs, settledRightValue_split in valueIs.
      unfold runFold in valueIs.
      destruct (lawful_byTextRead leftFold leftLawful beforeEnd [])
        as (leftRejectedReason & _).
      destruct (fillingSoFar (foldMore leftFold beforeEnd))
        as [leftReason | leftValue] eqn:leftSoFar; subst value.
      * exact (orOutputsAt_rightFilling leftFold rightFold beforeEnd
                 leftReason rightValue leftSoFar soFarIs notRejected).
      * (* The left side shows a filling there, so it has not
           rejected. *)
        apply orOutputsAt_leftFilling; [exact leftSoFar |].
        destruct (fillingRejected (foldMore leftFold beforeEnd));
          [| reflexivity].
        destruct leftRejectedReason as [[reason reasonIs] _];
          discriminate.
Qed.

(** The either fold of two lawful folds is lawful. *)
Theorem orFold_lawful (leftFold rightFold : FillingFold Character Filling) :
  Lawful leftFold -> Lawful rightFold -> Lawful (orFold leftFold rightFold).
Proof.
  intros leftLawful rightLawful.
  apply (lawful_byOutputsAt _ (orOutputsAt leftFold rightFold)).
  - exact (orFold_reached leftFold rightFold leftLawful rightLawful).
  - exact (orOutputsAt_lawfulByTextRead leftFold rightFold leftLawful
             rightLawful).
Qed.

(** ** The either fold keeps its fillings *)

(** A lawful side that has ended after [text ++ more], handing back
    [otherBack], hands back only text of [more] when [otherBack] is no
    longer than some suffix [keeperBack] of [more]: what the side that
    keeps its filling hands back. *)
Lemma handsBack_within (otherFold : FillingFold Character Filling)
    (text more keeperBack otherBack : list Character) (otherValue : Filling) :
  Lawful otherFold ->
  fillingEnded (foldMore otherFold (text ++ more))
    = Some (otherValue, otherBack) ->
  IsSuffix keeperBack more -> length otherBack <= length keeperBack ->
  IsSuffix otherBack more.
Proof.
  intros lawful endedIs [beforeKeeper moreIs] noLonger.
  destruct (lawful_beforeEnd otherFold _ _ _ lawful endedIs)
    as (beforeEnd & textIs & _).
  apply (isSuffix_by_length otherBack more (text ++ more)).
  - exists beforeEnd. exact textIs.
  - exists text. reflexivity.
  - rewrite moreIs, length_app. lia.
Qed.

(** The either fold of two lawful folds that keep their fillings keeps
    its fillings. Lawfulness is needed: a side that hands back text it
    has not read breaks it. *)
Theorem orFold_keepsFillings
    (leftFold rightFold : FillingFold Character Filling) :
  Lawful leftFold -> Lawful rightFold ->
  KeepsFillings leftFold -> KeepsFillings rightFold ->
  KeepsFillings (orFold leftFold rightFold).
Proof.
  intros leftLawful rightLawful leftKeeps rightKeeps text more showsFilling.
  (* What the either fold shows after one text. *)
  assert (shownAt : forall textRead : list Character,
    foldOutputs (foldMore (orFold leftFold rightFold) textRead)
    = orOutputsAt leftFold rightFold textRead).
  { intros textRead.
    pose proof (orFold_reached leftFold rightFold leftLawful rightLawful
      [textRead]) as reachedIs.
    cbn [fold_left concat] in reachedIs. rewrite app_nil_r in reachedIs.
    exact reachedIs. }
  (* A side shows a filling after the text. *)
  assert (sideShows :
    (exists value : Filling, runFold leftFold text = inr value)
    \/ (exists value : Filling, runFold rightFold text = inr value)).
  { destruct showsFilling as [value fillingIs].
    pose proof (f_equal (fun outputs => fst (fst outputs)) (shownAt text))
      as soFarIs.
    unfold runFold in *. cbn [foldOutputs fst] in soFarIs.
    rewrite fillingIs in soFarIs.
    unfold orOutputsAt, eitherOutputs, foldOutputs in soFarIs.
    destruct (fillingSoFar (foldMore leftFold text)) as [leftReason |];
      [| left; eexists; reflexivity].
    destruct (fillingSoFar (foldMore rightFold text)) as [rightReason |];
      [| right; eexists; reflexivity].
    destruct (fillingRejected (foldMore leftFold text)),
      (fillingRejected (foldMore rightFold text)); discriminate. }
  (* The either fold's rejection and end after all the text. *)
  assert (rejectedIs :
    fillingRejected (foldMore (orFold leftFold rightFold) (text ++ more))
    = snd (fst (orOutputsAt leftFold rightFold (text ++ more))))
    by exact (f_equal (fun outputs => snd (fst outputs)) (shownAt _)).
  assert (endedIs :
    fillingEnded (foldMore (orFold leftFold rightFold) (text ++ more))
    = snd (orOutputsAt leftFold rightFold (text ++ more)))
    by exact (f_equal snd (shownAt _)).
  rewrite rejectedIs, endedIs.
  unfold orOutputsAt, eitherOutputs, foldOutputs.
  destruct sideShows as [leftShows | rightShows].
  - destruct (leftKeeps text more leftShows) as [notRejected leftEndsLater].
    rewrite notRejected.
    destruct (fillingRejected (foldMore rightFold (text ++ more)));
      cbn [fst snd]; (split; [reflexivity |]); [exact leftEndsLater |].
    intros value back.
    destruct (fillingEnded (foldMore leftFold (text ++ more)))
      as [[leftValue leftBack] |]; [| discriminate].
    destruct (fillingEnded (foldMore rightFold (text ++ more)))
      as [[rightValue rightBack] |] eqn:rightEnded; [| discriminate].
    pose proof (leftEndsLater _ _ eq_refl) as leftWithin.
    unfold settledEnd, longerEnd. cbn [option_map fst snd].
    destruct (Nat.ltb_spec (length rightBack) (length leftBack))
      as [shorter | notShorter];
      intros pickedIs; injection pickedIs as _ backIs; subst back;
      [| exact leftWithin].
    exact (handsBack_within rightFold text more leftBack rightBack rightValue
             rightLawful rightEnded leftWithin (Nat.lt_le_incl _ _ shorter)).
  - destruct (rightKeeps text more rightShows) as [notRejected rightEndsLater].
    rewrite notRejected.
    destruct (fillingEnded (foldMore rightFold (text ++ more)))
      as [[rightValue rightBack] |] eqn:rightEnded.
    2:{ (* The right side reads on, so the either fold does. *)
      destruct (fillingRejected (foldMore leftFold (text ++ more))),
        (fillingEnded (foldMore leftFold (text ++ more)))
          as [[leftValue leftBack] |];
        (split; [reflexivity |]); intros value back; discriminate. }
    pose proof (rightEndsLater _ _ eq_refl) as rightWithin.
    destruct (fillingRejected (foldMore leftFold (text ++ more)));
      unfold settledEnd, longerEnd; cbn [option_map fst snd];
      (split; [reflexivity |]); intros value back.
    { intros pickedIs. injection pickedIs as _ backIs. subst back.
      exact rightWithin. }
    destruct (fillingEnded (foldMore leftFold (text ++ more)))
      as [[leftValue leftBack] |] eqn:leftEnded; [| discriminate].
    destruct (Nat.ltb_spec (length rightBack) (length leftBack))
      as [shorter | notShorter];
      intros pickedIs; injection pickedIs as _ backIs; subst back;
      [exact rightWithin |].
    exact (handsBack_within leftFold text more rightBack leftBack leftValue
             leftLawful leftEnded rightWithin notShorter).
Qed.

End OrFold.

(** ** The either fold commutes with mapping *)

Section OrFoldMapped.

(** [Mapped] is the type of the mapped fillings. *)
Context {Character Filling Mapped : Type}.

(** Joins the reasons of two alternatives that both fail. *)
Context (bothReasons : list Character -> list Character -> list Character).

(** The map over the fillings. *)
Context (change : Filling -> Mapped).

(** The table of outputs commutes with mapping: it only passes fillings
    on, and otherwise looks at which outputs are there, at reasons and at
    the texts handed back. *)
Lemma eitherOutputs_mapped
    (leftOutputs rightOutputs :
       (list Character + Filling) * option (list Character)
       * option (Filling * list Character)) :
  eitherOutputs bothReasons (mapOutputs change leftOutputs)
    (mapOutputs change rightOutputs)
  = mapOutputs change (eitherOutputs bothReasons leftOutputs rightOutputs).
Proof.
  destruct leftOutputs
    as [[[leftReason | leftValue] [leftRejected |]] [[leftEnd leftBack] |]],
    rightOutputs
    as [[[rightReason | rightValue] [rightRejected |]]
          [[rightEnd rightBack] |]];
    unfold eitherOutputs, longerEnd, mapReason, mapOutputs, mapFilling,
      option_map, mapEnded; cbn [fst snd];
    try reflexivity;
    destruct (length rightBack <? length leftBack); reflexivity.
Qed.

(** Replacing the value of a fold's end commutes with mapping. *)
Lemma withEndValue_mapped (endValue : Filling)
    (sideFold : FillingFold Character Filling)
    (mappedSide : FillingFold Character Mapped) :
  ShowsMapped change sideFold mappedSide ->
  ShowsMapped change (withEndValue endValue sideFold)
    (withEndValue (change endValue) mappedSide).
Proof.
  intros sideMapped pieces.
  induction pieces as [| piece laterPieces laterSame]
    in sideFold, mappedSide, sideMapped |- *; cbn [fold_left].
  - destruct (showsMapped_outputs _ _ _ sideMapped)
      as (soFarIs & rejectedIs & endedIs).
    unfold foldOutputs, mapOutputs.
    cbn [withEndValue fillingSoFar fillingRejected fillingEnded].
    rewrite soFarIs, rejectedIs, endedIs.
    destruct (fillingEnded sideFold); reflexivity.
  - exact (laterSame _ _ (showsMapped_more _ _ _ piece sideMapped)).
Qed.

(** The settled value of the right fold's end commutes with mapping. *)
Lemma settledRightValue_mapped
    (leftStart : FillingFold Character Filling)
    (mappedStart : FillingFold Character Mapped)
    (chunksRead : list (list Character)) (rightValue : Filling)
    (handedBack : list Character) :
  ShowsMapped change leftStart mappedStart ->
  settledRightValue mappedStart chunksRead (change rightValue) handedBack
  = change (settledRightValue leftStart chunksRead rightValue handedBack).
Proof.
  intros startMapped. unfold settledRightValue, runFold.
  destruct (showsMapped_outputs _ _ _
    (showsMapped_more _ _ _
       (dropEnd (length handedBack) (concatReversed chunksRead))
       startMapped)) as [readingIs _].
  rewrite readingIs.
  destruct (fillingSoFar (foldMore leftStart _)); reflexivity.
Qed.

(** What the mapped either fold keeps of its left fold's past corresponds
    to what the either fold keeps. *)
Inductive PastShowsMapped :
  LeftPast (Character := Character) (Filling := Filling) ->
  LeftPast (Character := Character) (Filling := Mapped) -> Prop :=
(** Both keep a past: the same chunks, and starts of which the one shows
    the map of the other. *)
| SinceMapped (leftStart : FillingFold Character Filling)
    (mappedStart : FillingFold Character Mapped)
    (chunksRead : list (list Character)) :
    ShowsMapped change leftStart mappedStart ->
    PastShowsMapped (LeftSince leftStart chunksRead)
      (LeftSince mappedStart chunksRead)
(** Neither keeps anything. *)
| ForgottenMapped : PastShowsMapped LeftForgotten LeftForgotten.

(** Settling the right fold's end commutes with mapping: the pasts kept
    still correspond, and the settled right folds do too. *)
Lemma settledSides_mapped
    (leftPast : LeftPast (Character := Character) (Filling := Filling))
    (mappedPast : LeftPast (Character := Character) (Filling := Mapped))
    (rightFold : FillingFold Character Filling)
    (mappedRight : FillingFold Character Mapped) :
  PastShowsMapped leftPast mappedPast ->
  ShowsMapped change rightFold mappedRight ->
  PastShowsMapped (fst (settledSides leftPast rightFold))
    (fst (settledSides mappedPast mappedRight))
  /\ ShowsMapped change (snd (settledSides leftPast rightFold))
       (snd (settledSides mappedPast mappedRight)).
Proof.
  intros pastMapped rightMapped.
  destruct pastMapped as [leftStart mappedStart chunksRead startMapped |];
    [| split; [constructor | exact rightMapped]].
  destruct (showsMapped_outputs _ _ _ rightMapped)
    as (_ & rejectedIs & endedIs).
  unfold settledSides. rewrite rejectedIs, endedIs.
  destruct (fillingRejected rightFold);
    [split; [constructor | exact rightMapped] |].
  destruct (fillingEnded rightFold) as [[rightValue handedBack] |];
    [| split; [constructor; exact startMapped | exact rightMapped]].
  unfold option_map, mapEnded. cbn [fst snd]. split; [constructor |].
  rewrite (settledRightValue_mapped leftStart mappedStart _ _ _ startMapped).
  apply withEndValue_mapped. exact rightMapped.
Qed.

(** The pasts kept still correspond a chunk later. *)
Lemma pastAfter_mapped
    (leftPast : LeftPast (Character := Character) (Filling := Filling))
    (mappedPast : LeftPast (Character := Character) (Filling := Mapped))
    (chunk : list Character) :
  PastShowsMapped leftPast mappedPast ->
  PastShowsMapped (pastAfter leftPast chunk) (pastAfter mappedPast chunk).
Proof.
  intros [leftStart mappedStart chunksRead startMapped |]; constructor.
  exact startMapped.
Qed.

(** The either fold, at any point of its reading, commutes with
    mapping. *)
Lemma alternativesWith_mapped
    (leftPast : LeftPast (Character := Character) (Filling := Filling))
    (mappedPast : LeftPast (Character := Character) (Filling := Mapped))
    (leftFold rightFold : FillingFold Character Filling)
    (mappedLeft mappedRight : FillingFold Character Mapped) :
  PastShowsMapped leftPast mappedPast ->
  ShowsMapped change leftFold mappedLeft ->
  ShowsMapped change rightFold mappedRight ->
  ShowsMapped change
    (alternativesWith bothReasons leftPast leftFold rightFold)
    (alternativesWith bothReasons mappedPast mappedLeft mappedRight).
Proof.
  intros pastMapped leftMapped rightMapped pieces.
  induction pieces as [| piece laterPieces laterSame]
    in leftPast, mappedPast, leftFold, mappedLeft, rightFold, mappedRight,
       pastMapped, leftMapped, rightMapped |- *; cbn [fold_left];
    destruct (settledSides_mapped _ _ _ _ pastMapped rightMapped)
      as [settledPast settledRight].
  - rewrite !alternativesWith_outputs, <- eitherOutputs_mapped.
    f_equal; [exact (leftMapped []) | exact (settledRight [])].
  - exact (laterSame _ _ _ _ _ _
      (pastAfter_mapped _ _ piece settledPast)
      (showsMapped_more _ _ _ piece leftMapped)
      (showsMapped_more _ _ _ piece settledRight)).
Qed.

(** [orFold] commutes with mapping: [orFold] of two folds that show the
    maps of the sides shows the map of [orFold] of the sides. No fold need
    be lawful. Each hypothesis is needed: beside a side rejected from the
    start, [orFold] shows the other side's filling, so the claim fails
    when that side shows any filling but the mapped one. *)
Theorem orFold_mapped (leftFold rightFold : FillingFold Character Filling)
    (mappedLeft mappedRight : FillingFold Character Mapped) :
  ShowsMapped change leftFold mappedLeft ->
  ShowsMapped change rightFold mappedRight ->
  ShowsMapped change (orFold bothReasons leftFold rightFold)
    (orFold bothReasons mappedLeft mappedRight).
Proof.
  intros leftMapped rightMapped.
  apply alternativesWith_mapped; [constructor | |]; assumption.
Qed.

End OrFoldMapped.

(** ** Alternatives of different fillings *)

Section EitherFold.
Context {Character Left Right : Type}.

(** Joins the reasons of two alternatives that both fail. *)
Context (bothReasons : list Character -> list Character -> list Character).

(** The two sides. *)
Context (leftFold : FillingFold Character Left)
  (rightFold : FillingFold Character Right).

(** [orFold] for folds of different fillings: the library's
    [eitherFold]. *)
Definition eitherFold : FillingFold Character (Left + Right) :=
  orFold bothReasons (mapFold inl leftFold) (mapFold inr rightFold).

(** [eitherFold] of two lawful folds is lawful. *)
Theorem eitherFold_lawful :
  Lawful leftFold -> Lawful rightFold -> Lawful eitherFold.
Proof.
  intros leftLawful rightLawful.
  apply orFold_lawful; apply mapFold_lawful; assumption.
Qed.

(** [eitherFold] of two lawful folds that keep their fillings keeps its
    fillings. *)
Theorem eitherFold_keepsFillings :
  Lawful leftFold -> Lawful rightFold ->
  KeepsFillings leftFold -> KeepsFillings rightFold ->
  KeepsFillings eitherFold.
Proof.
  intros leftLawful rightLawful leftKeeps rightKeeps.
  apply orFold_keepsFillings;
    first [apply mapFold_lawful | apply mapFold_keepsFillings]; assumption.
Qed.

End EitherFold.

(** A function on each side of a sum. *)
Definition mapSides {Left Right MappedLeft MappedRight : Type}
    (changeLeft : Left -> MappedLeft) (changeRight : Right -> MappedRight)
    (side : Left + Right) : MappedLeft + MappedRight :=
  match side with
  | inl leftValue => inl (changeLeft leftValue)
  | inr rightValue => inr (changeRight rightValue)
  end.

(** [eitherFold] commutes with mapping, with a function for each side:
    [eitherFold] of two folds that show the maps of the sides shows the
    map of [eitherFold] of the sides. No fold need be lawful; the
    hypotheses are needed as in [orFold_mapped]. *)
Theorem eitherFold_mapped
    {Character Left Right MappedLeft MappedRight : Type}
    (bothReasons : list Character -> list Character -> list Character)
    (changeLeft : Left -> MappedLeft) (changeRight : Right -> MappedRight)
    (leftFold : FillingFold Character Left)
    (mappedLeft : FillingFold Character MappedLeft)
    (rightFold : FillingFold Character Right)
    (mappedRight : FillingFold Character MappedRight) :
  ShowsMapped changeLeft leftFold mappedLeft ->
  ShowsMapped changeRight rightFold mappedRight ->
  ShowsMapped (mapSides changeLeft changeRight)
    (eitherFold bothReasons leftFold rightFold)
    (eitherFold bothReasons mappedLeft mappedRight).
Proof.
  intros leftMapped rightMapped. apply orFold_mapped;
    [apply (showsMapped_through changeLeft)
    | apply (showsMapped_through changeRight)];
    try assumption; reflexivity.
Qed.

(** ** Worked examples

    The experiment [combinator-fold-examples] evaluates the library's
    [orFold] and [eitherFold] over the same folds on the same pieces, with
    the same results. *)

Module OrFoldExamples.
Import Ascii String.
Import FoldExamples TextReadFoldExamples SpanFoldExamples.

(** The library's join of two reasons. *)
Definition joinedReasons (leftReason rightReason : list ascii)
  : list ascii :=
  (leftReason ++ textOf "; " ++ rightReason)%list.

(** Any text with no z, or a run of a's and b's. At [abz] the left side
    rejects and the right one ends, at [ab]; the left side shows a
    filling there, so that is the end's value. The end stays when more is
    read, and is the same with the text cut at [ab]. *)
Example right_end_settled :
  let anyButZ : FillingFold ascii (list ascii) :=
    delimitedFold pastDelimiterReason (forbiddenRejection (textOf "z")) [] in
  let alternatives : FillingFold ascii (list ascii + list ascii) :=
    eitherFold joinedReasons anyButZ lettersAB in
  (foldOutputs (foldMore alternatives (textOf "abz")),
   foldOutputs (foldMore alternatives (textOf "ab")),
   foldOutputs (foldMore (foldMore alternatives (textOf "ab")) (textOf "zy")))
  = ((inl (textOf "z; unexpected 'z', expecting a or b"), None,
      Some (inl (textOf "ab"), textOf "z")),
     (inr (inl (textOf "ab")), None, None),
     (inl (textOf "z; unexpected 'z', expecting a or b"), None,
      Some (inl (textOf "ab"), textOf "zy"))).
Proof. reflexivity. Qed.

(** A run of a's, or a run of a's and b's. At [aabx] the left side has
    ended at [aa] and the right one at [aab], the longer reading; the left
    side shows a reason there, so the end's value is the right side's
    own. Cut at [aa], the left side ends in the second piece, with the
    same end. *)
Example right_end_own_value :
  let lettersA : FillingFold ascii (list ascii) :=
    spanFold (textOf "expecting a") (memberOf (textOf "a"))
      (unexpectedCharacter (textOf "a")) in
  let alternatives : FillingFold ascii (list ascii + list ascii) :=
    eitherFold joinedReasons lettersA lettersAB in
  (foldOutputs (foldMore alternatives (textOf "aabx")),
   foldOutputs (foldMore (foldMore alternatives (textOf "aa")) (textOf "bx")))
  = ((inl (textOf
        "unexpected 'b', expecting a; unexpected 'x', expecting a or b"),
      None, Some (inr (textOf "aab"), textOf "x")),
     (inl (textOf
        "unexpected 'b', expecting a; unexpected 'x', expecting a or b"),
      None, Some (inr (textOf "aab"), textOf "x"))).
Proof. reflexivity. Qed.

(** The left side rejects at [abc] with [later], and at [abcd] with
    [first]. A rejected side is read on, so the either fold's reason
    follows, whether [abcd] is read whole or cut after [abc]. *)
Example rejected_side_read_on :
  let alternatives : FillingFold ascii (list ascii) :=
    orFold joinedReasons (lawfulFoldOf evenReading twoRejections)
      (rejectedFold (textOf "no")) in
  (foldOutputs (foldMore alternatives (textOf "abc")),
   foldOutputs (foldMore (foldMore alternatives (textOf "abc")) (textOf "d")),
   foldOutputs (foldMore alternatives (textOf "abcd")))
  = ((inl (textOf "later; no"), Some (textOf "later; no"), None),
     (inl (textOf "first; no"), Some (textOf "first; no"), None),
     (inl (textOf "first; no"), Some (textOf "first; no"), None)).
Proof. reflexivity. Qed.

(** A fold that shows no filling, and has always ended, handing back a z
    it has not read. It keeps its fillings, having none, and is not
    lawful. *)
Definition handsBackZ : FillingFold ascii (list ascii) :=
  foldByTextRead (fun _ => inl (textOf "no")) (fun _ => None)
    (fun _ => Some ([], textOf "z")) [].

(** Keeping fillings on both sides is not enough: beside a lawful fold
    that keeps its fillings, [handsBackZ] makes an either fold that shows
    the filling [ab] and, after [cd], ends handing back a z, which is not
    text read after [ab]. *)
Theorem orFold_keeping_needsLawful :
  let keepingEven : FillingFold ascii (list ascii) :=
    keepingFoldOf id evenReading twoRejections in
  Lawful keepingEven /\ KeepsFillings keepingEven
  /\ KeepsFillings handsBackZ
  /\ ~ KeepsFillings (orFold joinedReasons keepingEven handsBackZ).
Proof.
  intros keepingEven.
  split; [apply textReadFoldOf_lawful |].
  split; [apply keepingFoldOf_keepsFillings |].
  split; [intros text more [value fillingIs]; discriminate |].
  intros keeps.
  destruct (keeps (textOf "ab") (textOf "cd")) as [_ endsLater].
  { exists (textOf "ab"). reflexivity. }
  destruct (endsLater (textOf "") (textOf "z")) as [before moreIs].
  { vm_compute. reflexivity. }
  (* A text that ends in z is not [cd]. *)
  apply (f_equal (@rev ascii)) in moreIs. rewrite rev_app_distr in moreIs.
  discriminate.
Qed.

End OrFoldExamples.
