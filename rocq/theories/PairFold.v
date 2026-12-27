(** * The pair fold

    The library's [pairFold], two parts split at the first separator: a
    translation of [pairFold], [readingAt] and [endsEarly] of
    [Data.HoleyExp.FillingFolds].

    A pair of two lawful folds is lawful ([pairFold_lawful]). Both have to
    be ([PairFoldExamples.pairFold_needsLawfulFirst],
    [PairFoldExamples.pairFold_needsLawfulSecond]).

    A pair shows a filling only once a separator has come, and from there
    on it is its second fold, with the first part's value paired on
    ([pairFold_readsSecond]). So it keeps its fillings when its second fold
    does, and holds them when its second fold does, whatever its first
    fold, lawful or not ([pairFold_keepsFillings],
    [pairFold_holdsFillings]). When the first fold makes a value before
    some separator, the converses hold too
    ([pairFold_keepsFillings_onlyIf], [pairFold_holdsFillings_onlyIf]).

    The pair commutes with mapping over the fillings of its parts, whether
    or not they are lawful ([pairFold_mapped]).

    The shapes differ from the library's in three places:
    - the reason for a missing separator, the library's
      ["expecting " <> DT.show separator], is an argument: any reason will
      do;
    - the library's local [endedEarly] is at the top level, for proofs to
      use, and its local [more] is written inside [pairFold];
    - the reason of a pair without a second part, which the library writes
      once in [soFar] and once in [endedEarly], is [missingReason].

    Type parameters: [Character] is the type of the characters, and
    [FirstPart] and [SecondPart] are the types of the two parts'
    fillings. *)

From Stdlib Require Import List.
From Stdlib Require Ascii String.
From HoleyExp Require Import Folds TextReadFolds MachineFolds ValidateFold.
Import ListNotations.

(** ** What a part shows at a separator *)

Section Parts.
Context {Character Part : Type}.

(** What a part makes when the text after it is a separator: its value if
    it has ended there, handing nothing back, and otherwise its whole
    reading. The library's [readingAt]. *)
Definition readingAt (partFold : FillingFold Character Part)
  : list Character + Part :=
  match fillingEnded partFold with
  | Some (value, []) => inr value
  | _ => fillingSoFar partFold
  end.

(** Whether a part has ended before a separator could follow it: the
    library's [endsEarly]. *)
Definition endsEarly (partFold : FillingFold Character Part) : bool :=
  match fillingEnded partFold with
  | Some (_, _ :: _) => true
  | _ => false
  end.

(** [readingAt] looks only at a fold's outputs. *)
Lemma readingAt_outputs (partFold sameFold : FillingFold Character Part) :
  foldOutputs partFold = foldOutputs sameFold ->
  readingAt partFold = readingAt sameFold.
Proof.
  unfold foldOutputs, readingAt. intros sameOutputs.
  injection sameOutputs as soFarIs _ endedIs.
  rewrite soFarIs, endedIs. reflexivity.
Qed.

(** [endsEarly] looks only at a fold's outputs. *)
Lemma endsEarly_outputs (partFold sameFold : FillingFold Character Part) :
  foldOutputs partFold = foldOutputs sameFold ->
  endsEarly partFold = endsEarly sameFold.
Proof.
  unfold foldOutputs, endsEarly. intros sameOutputs.
  injection sameOutputs as _ _ endedIs. rewrite endedIs. reflexivity.
Qed.

(** A lawful fold that has read nothing has not ended early: there is no
    text to hand back. *)
Lemma lawful_startsLate (partFold : FillingFold Character Part) :
  Lawful partFold -> endsEarly partFold = false.
Proof.
  intros lawful. unfold endsEarly.
  destruct (lawful [] []) as (_ & _ & _ & _ & _ & endFilling).
  cbn [fold_left concat] in endFilling.
  destruct (fillingEnded partFold) as [[value [| backHead backRest]] |];
    try reflexivity.
  destruct (endFilling value (backHead :: backRest) eq_refl)
    as (beforeEnd & textIs & _).
  destruct beforeEnd; discriminate textIs.
Qed.

(** A lawful fold that has ended early stays so. *)
Lemma lawful_staysEarly (partFold : FillingFold Character Part)
    (text more : list Character) :
  Lawful partFold ->
  endsEarly (foldMore partFold text) = true ->
  endsEarly (foldMore partFold (text ++ more)) = true.
Proof.
  intros lawful. unfold endsEarly.
  destruct (lawful_byTextRead partFold lawful text more)
    as (_ & endFinal & _).
  destruct (fillingEnded (foldMore partFold text))
    as [[value [| backHead backRest]] |]; try discriminate.
  intros _. destruct (endFinal _ _ eq_refl) as [endedIs _].
  rewrite endedIs. reflexivity.
Qed.

End Parts.

(** ** The fold *)

Section PairFold.
Context {Character FirstPart SecondPart : Type} `{CharacterEq Character}.

(** The separator between the two parts. *)
Context (separator : Character).

(** The reason when the separator is missing. *)
Context (expecting : list Character).

(** The reason of a pair with no second part, from the first part's whole
    reading: the first part's reason, or else that the separator is
    missing. The library's local [soFar] and [reason]. *)
Definition missingReason (firstReading : list Character + FirstPart)
  : list Character :=
  match firstReading with
  | inl reason => reason
  | inr _ => expecting
  end.

(** The pair once its first part has ended before the separator: rejected,
    and reading on through the first part's fold. The library's local
    [endedEarly]. *)
CoFixpoint endedEarly (firstPartFold : FillingFold Character FirstPart)
  : FillingFold Character (FirstPart * SecondPart) :=
  MkFillingFold (inl (missingReason (fillingSoFar firstPartFold)))
    (Some (missingReason (fillingSoFar firstPartFold))) None
    (fun chunk => endedEarly (foldMore firstPartFold chunk)).

(** Two parts, split at the first separator: the library's [pairFold].
    [breakOn [separator]] is its [DT.break (== separator)]. *)
CoFixpoint pairFold (firstFold : FillingFold Character FirstPart)
    (secondFold : FillingFold Character SecondPart)
  : FillingFold Character (FirstPart * SecondPart) :=
  if endsEarly firstFold then endedEarly firstFold
  else
    MkFillingFold (inl (missingReason (fillingSoFar firstFold)))
      (fillingRejected firstFold) None
      (fun chunk =>
         match breakOn [separator] chunk with
         | (beforeSeparator, []) =>
             pairFold (foldMore firstFold beforeSeparator) secondFold
         | (beforeSeparator, (_ :: afterSeparator) as fromSeparator) =>
             if endsEarly (foldMore firstFold beforeSeparator)
             then foldMore (endedEarly (foldMore firstFold beforeSeparator))
                    fromSeparator
             else
               match readingAt (foldMore firstFold beforeSeparator) with
               | inl reason => rejectedFold reason
               | inr firstValue =>
                   mapFold (pair firstValue)
                     (foldMore secondFold afterSeparator)
               end
         end).

(** Reading a chunk in a pair that has not read a separator. *)
Lemma pairFold_more (firstFold : FillingFold Character FirstPart)
    (secondFold : FillingFold Character SecondPart)
    (chunk : list Character) :
  foldMore (pairFold firstFold secondFold) chunk
  = if endsEarly firstFold then endedEarly (foldMore firstFold chunk)
    else
      match breakOn [separator] chunk with
      | (beforeSeparator, []) =>
          pairFold (foldMore firstFold beforeSeparator) secondFold
      | (beforeSeparator, (_ :: afterSeparator) as fromSeparator) =>
          if endsEarly (foldMore firstFold beforeSeparator)
          then endedEarly
                 (foldMore (foldMore firstFold beforeSeparator) fromSeparator)
          else
            match readingAt (foldMore firstFold beforeSeparator) with
            | inl reason => rejectedFold reason
            | inr firstValue =>
                mapFold (pair firstValue) (foldMore secondFold afterSeparator)
            end
      end.
Proof.
  cbn [pairFold foldMore].
  destruct (endsEarly firstFold); [reflexivity |].
  cbn [foldMore].
  destruct (breakOn [separator] chunk)
    as [beforeSeparator [| separatorRead afterSeparator]];
    [reflexivity |].
  destruct (endsEarly (foldMore firstFold beforeSeparator)); reflexivity.
Qed.

(** What a pair that has not read a separator shows. *)
Lemma pairFold_outputs (firstFold : FillingFold Character FirstPart)
    (secondFold : FillingFold Character SecondPart) :
  foldOutputs (pairFold firstFold secondFold)
  = (inl (missingReason (fillingSoFar firstFold)),
     if endsEarly firstFold
     then Some (missingReason (fillingSoFar firstFold))
     else fillingRejected firstFold,
     None).
Proof.
  unfold foldOutputs.
  cbn [pairFold fillingSoFar fillingRejected fillingEnded].
  destruct (endsEarly firstFold); reflexivity.
Qed.

(** ** It is its second fold after the separator *)

(** When a pair shows a filling at a text, there are a first value and a
    text such that, on any more text, the pair is its second fold paired
    with that value, having read that text and the more text. Neither fold
    need be lawful. *)
Lemma pairFold_readsSecond (firstFold : FillingFold Character FirstPart)
    (secondFold : FillingFold Character SecondPart) (text : list Character)
    (pairValue : FirstPart * SecondPart) :
  runFold (pairFold firstFold secondFold) text = inr pairValue ->
  exists (firstValue : FirstPart) (afterSeparator : list Character),
    forall more : list Character,
      foldMore (pairFold firstFold secondFold) (text ++ more)
      = foldMore (mapFold (pair firstValue) secondFold)
          (afterSeparator ++ more).
Proof.
  unfold runFold. rewrite pairFold_more.
  destruct (endsEarly firstFold) eqn:earlyIs; [discriminate |].
  pose proof (breakOn_extend [separator] text) as extended.
  destruct (breakOn [separator] text)
    as [beforeSeparator [| separatorRead afterSeparator]] eqn:splitIs;
    cbn [fst snd] in extended.
  - pose proof (f_equal (fun outputs => fst (fst outputs))
      (pairFold_outputs (foldMore firstFold beforeSeparator) secondFold))
      as soFarIs.
    cbn [foldOutputs fst] in soFarIs. rewrite soFarIs. discriminate.
  - destruct (endsEarly (foldMore firstFold beforeSeparator))
      eqn:beforeEarly; [discriminate |].
    destruct (readingAt (foldMore firstFold beforeSeparator))
      as [reason | firstValue] eqn:readingIs; [discriminate |].
    intros _. exists firstValue, afterSeparator. intros more.
    rewrite pairFold_more, earlyIs, extended by discriminate. cbn [app].
    rewrite beforeEarly, readingIs. reflexivity.
Qed.

(** The pair keeps its fillings when its second fold does, whatever its
    first fold. *)
Theorem pairFold_keepsFillings
    (firstFold : FillingFold Character FirstPart)
    (secondFold : FillingFold Character SecondPart) :
  KeepsFillings secondFold -> KeepsFillings (pairFold firstFold secondFold).
Proof.
  intros secondKeeps text more [pairValue pairIs].
  destruct (pairFold_readsSecond _ _ _ _ pairIs)
    as (firstValue & afterSeparator & readsSecond).
  rewrite readsSecond.
  apply (proj2 (mapFold_keepsFillings (pair firstValue) secondFold)
           secondKeeps).
  exists pairValue. unfold runFold in *.
  rewrite <- (app_nil_r text), readsSecond, app_nil_r in pairIs.
  exact pairIs.
Qed.

(** The pair holds its fillings when its second fold does, whatever its
    first fold. *)
Theorem pairFold_holdsFillings
    (firstFold : FillingFold Character FirstPart)
    (secondFold : FillingFold Character SecondPart) :
  HoldsFillings secondFold -> HoldsFillings (pairFold firstFold secondFold).
Proof.
  intros secondHolds.
  split; [exact (pairFold_keepsFillings _ _ (proj1 secondHolds)) |].
  intros text more [pairValue pairIs].
  destruct (pairFold_readsSecond _ _ _ _ pairIs)
    as (firstValue & afterSeparator & readsSecond).
  unfold runFold. rewrite readsSecond.
  apply (proj2 (proj2 (mapFold_holdsFillings (pair firstValue) secondFold)
                  secondHolds)).
  exists pairValue. unfold runFold in *.
  rewrite <- (app_nil_r text), readsSecond, app_nil_r in pairIs.
  exact pairIs.
Qed.

Section ReachesSecond.

(** The two parts' folds. *)
Context (firstFold : FillingFold Character FirstPart)
  (secondFold : FillingFold Character SecondPart).

(** A text before a separator at which the first fold makes a value. *)
Context (beforeSeparator : list Character) (firstValue : FirstPart).

(** The text holds no separator, and the first fold makes its value there
    without ending early, before the text or in it. Without such a text,
    the pair never shows a filling, so it keeps and holds its fillings
    with any second fold. *)
Context (noSeparator : snd (breakOn [separator] beforeSeparator) = [])
  (startsLate : endsEarly firstFold = false)
  (endsLate : endsEarly (foldMore firstFold beforeSeparator) = false)
  (makesValue : readingAt (foldMore firstFold beforeSeparator)
                = inr firstValue).

(** After that text and a separator, the pair is its second fold, paired
    with the value. *)
Lemma pairFold_afterSeparator (text : list Character) :
  foldMore (pairFold firstFold secondFold)
    (beforeSeparator ++ separator :: text)
  = foldMore (mapFold (pair firstValue) secondFold) text.
Proof.
  rewrite pairFold_more, startsLate, breakOn_character_app
    by exact noSeparator.
  cbn [breakOn isPrefixOf].
  destruct (characterEqDec separator separator); [| contradiction].
  cbn [fst snd]. rewrite app_nil_r, endsLate, makesValue. reflexivity.
Qed.

(** When the pair keeps its fillings, so does its second fold. *)
Theorem pairFold_keepsFillings_onlyIf :
  KeepsFillings (pairFold firstFold secondFold) -> KeepsFillings secondFold.
Proof.
  intros pairKeeps.
  apply (mapFold_keepsFillings (pair firstValue)).
  intros text more. unfold runFold.
  rewrite <- !pairFold_afterSeparator, app_comm_cons, app_assoc.
  apply pairKeeps.
Qed.

(** When the pair holds its fillings, so does its second fold. *)
Theorem pairFold_holdsFillings_onlyIf :
  HoldsFillings (pairFold firstFold secondFold) -> HoldsFillings secondFold.
Proof.
  intros [pairKeeps pairReadsOn].
  split; [exact (pairFold_keepsFillings_onlyIf pairKeeps) |].
  apply (mapFold_holdsFillings (pair firstValue)).
  split; [exact (proj2 (mapFold_keepsFillings (pair firstValue) secondFold)
                   (pairFold_keepsFillings_onlyIf pairKeeps)) |].
  intros text more. unfold runFold.
  rewrite <- !pairFold_afterSeparator, app_comm_cons, app_assoc.
  apply pairReadsOn.
Qed.

End ReachesSecond.

(** ** It is lawful *)

Section LawfulParts.

(** The two parts' folds, both lawful. *)
Context (firstFold : FillingFold Character FirstPart)
  (secondFold : FillingFold Character SecondPart).
Context (firstLawful : Lawful firstFold) (secondLawful : Lawful secondFold).

(** What the pair shows having read [text] whole, by the text's split at
    its first separator. *)
Lemma pairFold_whole (text : list Character) :
  foldOutputs (foldMore (pairFold firstFold secondFold) text)
  = let (beforeSeparator, fromSeparator) := breakOn [separator] text in
    if endsEarly (foldMore firstFold beforeSeparator)
    then (inl (missingReason (runFold firstFold text)),
          Some (missingReason (runFold firstFold text)), None)
    else
      match fromSeparator with
      | [] =>
          (inl (missingReason (runFold firstFold text)),
           fillingRejected (foldMore firstFold text), None)
      | _ :: afterSeparator =>
          match readingAt (foldMore firstFold beforeSeparator) with
          | inl reason => (inl reason, Some reason, None)
          | inr firstValue =>
              foldOutputs (foldMore (mapFold (pair firstValue) secondFold)
                             afterSeparator)
          end
      end.
Proof.
  rewrite pairFold_more, (lawful_startsLate firstFold firstLawful).
  pose proof (breakOn_join [separator] text) as textIs.
  destruct (breakOn [separator] text)
    as [beforeSeparator [| separatorRead afterSeparator]];
    cbn [fst snd] in textIs.
  - rewrite app_nil_r in textIs. subst beforeSeparator.
    rewrite pairFold_outputs. unfold runFold.
    destruct (endsEarly (foldMore firstFold text)); reflexivity.
  - destruct (endsEarly (foldMore firstFold beforeSeparator)).
    + (* The first fold shows the same, cut at the separator or whole. *)
      pose proof (lawful_pieces firstFold firstLawful
        [beforeSeparator; separatorRead :: afterSeparator])
        as (soFarIs & _).
      cbn [fold_left concat] in soFarIs.
      rewrite app_nil_r, <- textIs in soFarIs.
      unfold runFold. rewrite <- soFarIs. reflexivity.
    + destruct (readingAt (foldMore firstFold beforeSeparator));
        reflexivity.
Qed.

(** [reached] is the pair having read [pieces]:
    - with no separator read, the pair of the first fold having read the
      pieces;
    - with the first part ended early, [endedEarly] of the first fold
      having read the pieces' text, in pieces of any kind, as the pair
      cuts a chunk at its separator;
    - with a separator read, the rejection by the first part, or the
      second fold paired with the first part's value, having read the text
      after the separator, in pieces of any kind. *)
Definition RepresentsPair (pieces : list (list Character))
    (reached : FillingFold Character (FirstPart * SecondPart)) : Prop :=
  let (beforeSeparator, fromSeparator) :=
    breakOn [separator] (concat pieces) in
  (fromSeparator = []
   /\ reached = pairFold (fold_left foldMore pieces firstFold) secondFold)
  \/ (endsEarly (foldMore firstFold beforeSeparator) = true
      /\ exists firstPieces : list (list Character),
           concat firstPieces = concat pieces
           /\ reached
              = endedEarly (fold_left foldMore firstPieces firstFold))
  \/ (endsEarly (foldMore firstFold beforeSeparator) = false
      /\ exists (separatorRead : Character)
                (secondPieces : list (list Character)),
           fromSeparator = separatorRead :: concat secondPieces
           /\ reached
              = match readingAt (foldMore firstFold beforeSeparator) with
                | inl reason => rejectedFold reason
                | inr firstValue =>
                    mapFold (pair firstValue)
                      (fold_left foldMore secondPieces secondFold)
                end).

(** The invariant is kept by reading a chunk. *)
Lemma representsPair_step (pieces : list (list Character))
    (reached : FillingFold Character (FirstPart * SecondPart))
    (chunk : list Character) :
  RepresentsPair pieces reached ->
  RepresentsPair (pieces ++ [chunk]) (foldMore reached chunk).
Proof.
  unfold RepresentsPair. rewrite concat_app. cbn [concat].
  rewrite app_nil_r.
  pose proof (breakOn_extend [separator] (concat pieces) chunk) as extended.
  pose proof (breakOn_character_app separator (concat pieces) chunk)
    as moved.
  pose proof (breakOn_join [separator] (concat pieces)) as textIs.
  destruct (breakOn [separator] (concat pieces))
    as [beforeSeparator fromSeparator].
  cbn [fst snd] in extended, moved, textIs.
  intros [[isNil isReached] | [[early (firstPieces & sameText & isReached)]
    | [late (separatorRead & secondPieces & fromIs & isReached)]]].
  - (* No separator before the chunk. *)
    subst fromSeparator reached. rewrite app_nil_r in textIs.
    subst beforeSeparator. rewrite moved by reflexivity.
    rewrite pairFold_more, (endsEarly_outputs _ _
      (lawful_outputs firstFold pieces firstLawful)).
    destruct (endsEarly (foldMore firstFold (concat pieces))) eqn:early.
    { right; left. split; [apply lawful_staysEarly; assumption |].
      exists (pieces ++ [chunk]).
      rewrite concat_app, fold_left_app. cbn [concat].
      rewrite app_nil_r. split; reflexivity. }
    pose proof (breakOn_join [separator] chunk) as chunkIs.
    destruct (breakOn [separator] chunk)
      as [chunkBefore [| separatorRead chunkAfter]];
      cbn [fst snd] in *.
    { rewrite app_nil_r in chunkIs. subst chunkBefore.
      left. rewrite fold_left_app. split; reflexivity. }
    (* The first fold shows the same at the separator, read in pieces or
       at once. *)
    assert (atSeparator :
      foldOutputs (foldMore (fold_left foldMore pieces firstFold) chunkBefore)
      = foldOutputs (foldMore firstFold (concat pieces ++ chunkBefore))).
    { pose proof (lawful_outputs firstFold (pieces ++ [chunkBefore])
        firstLawful) as shownAlike.
      rewrite fold_left_app, concat_app in shownAlike.
      cbn [concat] in shownAlike. rewrite app_nil_r in shownAlike.
      exact shownAlike. }
    rewrite (endsEarly_outputs _ _ atSeparator),
      (readingAt_outputs _ _ atSeparator).
    destruct (endsEarly (foldMore firstFold (concat pieces ++ chunkBefore)));
      right; [left | right]; (split; [reflexivity |]).
    + exists (pieces ++ [chunkBefore; separatorRead :: chunkAfter]).
      rewrite concat_app, fold_left_app. cbn [concat].
      rewrite app_nil_r, <- chunkIs. split; reflexivity.
    + exists separatorRead, [chunkAfter]. cbn [concat].
      rewrite app_nil_r. split; reflexivity.
  - (* The first part had ended early. *)
    subst reached.
    assert (textNow :
      concat (firstPieces ++ [chunk]) = concat pieces ++ chunk).
    { rewrite concat_app, sameText. cbn [concat].
      rewrite app_nil_r. reflexivity. }
    destruct fromSeparator as [| separatorRead afterSeparator].
    + rewrite moved by reflexivity. rewrite app_nil_r in textIs.
      subst beforeSeparator.
      right; left. split; [apply lawful_staysEarly; assumption |].
      exists (firstPieces ++ [chunk]).
      split; [exact textNow | rewrite fold_left_app; reflexivity].
    + rewrite extended by discriminate.
      right; left. split; [exact early |].
      exists (firstPieces ++ [chunk]).
      split; [exact textNow | rewrite fold_left_app; reflexivity].
  - (* The pair had read past a separator. *)
    subst fromSeparator reached. rewrite extended by discriminate.
    right; right. split; [exact late |].
    exists separatorRead, (secondPieces ++ [chunk]).
    split.
    + rewrite concat_app. cbn [concat app]. rewrite app_nil_r. reflexivity.
    + destruct (readingAt (foldMore firstFold beforeSeparator));
        [reflexivity | rewrite fold_left_app; reflexivity].
Qed.

(** Under the invariant, the pair shows what it shows having read the text
    whole. *)
Lemma representsPair_outputs (pieces : list (list Character))
    (reached : FillingFold Character (FirstPart * SecondPart)) :
  RepresentsPair pieces reached ->
  foldOutputs reached
  = foldOutputs (foldMore (pairFold firstFold secondFold) (concat pieces)).
Proof.
  unfold RepresentsPair. rewrite pairFold_whole.
  pose proof (breakOn_join [separator] (concat pieces)) as textIs.
  destruct (breakOn [separator] (concat pieces))
    as [beforeSeparator fromSeparator].
  cbn [fst snd] in textIs.
  intros [[isNil isReached] | [[early (firstPieces & sameText & isReached)]
    | [late (separatorRead & secondPieces & fromIs & isReached)]]];
    subst reached.
  - subst fromSeparator. rewrite app_nil_r in textIs.
    subst beforeSeparator.
    pose proof (lawful_outputs firstFold pieces firstLawful) as firstShows.
    rewrite pairFold_outputs, (endsEarly_outputs _ _ firstShows).
    injection firstShows as soFarIs rejectedIs _.
    rewrite soFarIs, rejectedIs. unfold runFold.
    destruct (endsEarly (foldMore firstFold (concat pieces))); reflexivity.
  - rewrite early. unfold runFold. rewrite <- sameText.
    destruct (lawful_pieces firstFold firstLawful firstPieces)
      as (soFarIs & _).
    rewrite <- soFarIs. reflexivity.
  - subst fromSeparator. rewrite late.
    destruct (readingAt (foldMore firstFold beforeSeparator))
      as [reason | firstValue]; [reflexivity |].
    rewrite <- mapFold_reached.
    apply lawful_outputs, mapFold_lawful, secondLawful.
Qed.

(** The pair of two lawful folds shows, after any pieces, what it shows
    having read their text whole. *)
Theorem pairFold_reached (pieces : list (list Character)) :
  foldOutputs (fold_left foldMore pieces (pairFold firstFold secondFold))
  = foldOutputs (foldMore (pairFold firstFold secondFold) (concat pieces)).
Proof.
  revert pieces.
  apply (outputs_byInvariant _ RepresentsPair
    (fun text =>
       foldOutputs (foldMore (pairFold firstFold secondFold) text))).
  - unfold RepresentsPair. cbn [concat breakOn isPrefixOf].
    left. split; reflexivity.
  - exact representsPair_step.
  - exact representsPair_outputs.
Qed.

(** The pair of two lawful folds keeps the last four fold laws, as a
    function of the text it has read whole. *)
Theorem pairFold_lawfulByTextRead :
  let shownAt (text : list Character) :=
    foldOutputs (foldMore (pairFold firstFold secondFold) text) in
  LawfulByTextRead (fun text => fst (fst (shownAt text)))
    (fun text => snd (fst (shownAt text)))
    (fun text => snd (shownAt text)).
Proof.
  intros shownAt text more. unfold shownAt. rewrite !pairFold_whole.
  pose proof (breakOn_extend [separator] text more) as extended.
  pose proof (breakOn_character_app separator text more) as moved.
  pose proof (breakOn_join [separator] text) as textIs.
  pose proof (breakOn_from [separator] text) as fromStarts.
  pose proof (breakOn_before [separator] text ltac:(discriminate))
    as beforeSplit.
  destruct (breakOn [separator] text) as [beforeSeparator fromSeparator].
  cbn [fst snd] in extended, moved, textIs, fromStarts, beforeSplit.
  (* The first part ended early: it stays so. *)
  destruct (endsEarly (foldMore firstFold beforeSeparator)) eqn:early.
  { (* The first part, split at the first separator of the longer text. *)
    assert (stillEarly : endsEarly (foldMore firstFold
              (fst (breakOn [separator] (text ++ more)))) = true).
    { destruct fromSeparator as [| separatorRead afterSeparator].
      - rewrite moved by reflexivity. rewrite app_nil_r in textIs.
        subst beforeSeparator. apply lawful_staysEarly; assumption.
      - rewrite extended by discriminate. exact early. }
    destruct (breakOn [separator] (text ++ more)) as [laterBefore laterFrom].
    cbn [fst] in stillEarly. rewrite stillEarly. cbn [fst snd].
    split; [intros _; split; [eexists; reflexivity | discriminate] |].
    split; [discriminate |].
    split; [right; reflexivity | discriminate]. }
  destruct fromSeparator as [| separatorRead afterSeparator].
  - (* No separator yet: a rejection is the first part's. *)
    rewrite app_nil_r in textIs. subst beforeSeparator.
    rewrite moved by reflexivity. cbn [fst snd].
    split; [| split; [discriminate |];
              split; [right; reflexivity | discriminate]].
    intros rejected. split; [eexists; reflexivity |].
    destruct (endsEarly (foldMore firstFold
      (text ++ fst (breakOn [separator] more)))); [discriminate |].
    pose proof (lawful_byTextRead firstFold firstLawful) as byTextRead.
    destruct (snd (breakOn [separator] more));
      [exact (proj2 (proj1 (byTextRead text more) rejected)) |].
    (* The first part is still rejected at the separator, so its whole
       reading there is a reason. *)
    pose proof (proj2 (proj1
      (byTextRead text (fst (breakOn [separator] more))) rejected))
      as stillRejected.
    destruct (byTextRead (text ++ fst (breakOn [separator] more)) [])
      as (rejectionFinal & _ & neverBoth & _).
    destruct (rejectionFinal stillRejected) as [[reason reasonIs] _].
    destruct neverBoth as [notRejected | notEnded]; [contradiction |].
    unfold readingAt. rewrite notEnded, reasonIs. discriminate.
  - rewrite extended by discriminate. cbn [app]. rewrite early.
    destruct (readingAt (foldMore firstFold beforeSeparator))
      as [reason | firstValue] eqn:readingIs.
    { (* Rejected at the separator. *)
      cbn [fst snd].
      split; [intros _; split; [eexists; reflexivity | discriminate] |].
      split; [discriminate |].
      split; [right; reflexivity | discriminate]. }
    (* Past the separator: the laws of the second fold, mapped. *)
    destruct (lawful_byTextRead _
      (mapFold_lawful (pair firstValue) secondFold secondLawful)
      afterSeparator more)
      as (rejectionFinal & endFinal & neverBoth & endFilling).
    unfold foldOutputs at 1 2 3 4 5 6 7. cbn [fst snd].
    split; [exact rejectionFinal |].
    split; [exact endFinal |].
    split; [exact neverBoth |].
    intros pairValue back endedIs.
    destruct (endFilling pairValue back endedIs)
      as (beforeEnd & afterIs & fillingIs).
    exists (beforeSeparator ++ separatorRead :: beforeEnd).
    split; [rewrite textIs, afterIs, <- app_assoc; reflexivity |].
    destruct fromStarts as [isNil | [afterStart startsIs]];
      [discriminate |].
    injection startsIs as isSeparator _. subst separatorRead.
    rewrite pairFold_whole, breakOn_character_app
      by (rewrite beforeSplit; reflexivity).
    cbn [breakOn isPrefixOf].
    destruct (characterEqDec separator separator); [| contradiction].
    cbn [fst snd]. rewrite app_nil_r, early, readingIs. exact fillingIs.
Qed.

(** The pair of two lawful folds is lawful, for every separator. *)
Theorem pairFold_lawful : Lawful (pairFold firstFold secondFold).
Proof.
  apply (lawful_byOutputsAt _ (fun text =>
    foldOutputs (foldMore (pairFold firstFold secondFold) text))).
  - exact pairFold_reached.
  - exact pairFold_lawfulByTextRead.
Qed.

End LawfulParts.

End PairFold.

(** ** It commutes with mapping *)

(** A function on each part of a pair. *)
Definition mapParts {FirstPart SecondPart MappedFirst MappedSecond : Type}
    (changeFirst : FirstPart -> MappedFirst)
    (changeSecond : SecondPart -> MappedSecond)
    (parts : FirstPart * SecondPart) : MappedFirst * MappedSecond :=
  (changeFirst (fst parts), changeSecond (snd parts)).

Section PairFoldMapped.

(** [MappedFirst] and [MappedSecond] are the types of the two parts'
    mapped fillings. *)
Context {Character FirstPart SecondPart MappedFirst MappedSecond : Type}
  `{CharacterEq Character}.

(** The maps over the two parts' fillings. *)
Context (changeFirst : FirstPart -> MappedFirst)
  (changeSecond : SecondPart -> MappedSecond).

(** What a part makes at a separator commutes with mapping. *)
Lemma readingAt_mapped (partFold : FillingFold Character FirstPart)
    (mappedPart : FillingFold Character MappedFirst) :
  ShowsMapped changeFirst partFold mappedPart ->
  readingAt mappedPart = mapFilling changeFirst (readingAt partFold).
Proof.
  intros partMapped. unfold readingAt.
  destruct (showsMapped_outputs _ _ _ partMapped)
    as (soFarIs & _ & endedIs).
  rewrite soFarIs, endedIs.
  destruct (fillingEnded partFold) as [[value [| backHead backRest]] |];
    reflexivity.
Qed.

(** Whether a part has ended early doesn't change under mapping. *)
Lemma endsEarly_mapped (partFold : FillingFold Character FirstPart)
    (mappedPart : FillingFold Character MappedFirst) :
  ShowsMapped changeFirst partFold mappedPart ->
  endsEarly mappedPart = endsEarly partFold.
Proof.
  intros partMapped. unfold endsEarly.
  destruct (showsMapped_outputs _ _ _ partMapped) as (_ & _ & endedIs).
  rewrite endedIs.
  destruct (fillingEnded partFold) as [[value [| backHead backRest]] |];
    reflexivity.
Qed.

(** The reason of a pair with no second part doesn't change under
    mapping. *)
Lemma missingReason_mapped (expecting : list Character)
    (partFold : FillingFold Character FirstPart)
    (mappedPart : FillingFold Character MappedFirst) :
  ShowsMapped changeFirst partFold mappedPart ->
  missingReason expecting (fillingSoFar mappedPart)
  = missingReason expecting (fillingSoFar partFold).
Proof.
  intros partMapped.
  destruct (showsMapped_outputs _ _ _ partMapped) as (soFarIs & _).
  rewrite soFarIs. destruct (fillingSoFar partFold); reflexivity.
Qed.

(** A pair whose first part has ended early commutes with mapping. *)
Lemma endedEarly_mapped (expecting : list Character)
    (firstFold : FillingFold Character FirstPart)
    (mappedFirst : FillingFold Character MappedFirst) :
  ShowsMapped changeFirst firstFold mappedFirst ->
  ShowsMapped (mapParts changeFirst changeSecond)
    (endedEarly expecting firstFold) (endedEarly expecting mappedFirst).
Proof.
  intros firstMapped pieces.
  induction pieces as [| piece laterPieces laterSame]
    in firstFold, mappedFirst, firstMapped |- *; cbn [fold_left].
  - unfold foldOutputs.
    cbn [endedEarly fillingSoFar fillingRejected fillingEnded].
    rewrite (missingReason_mapped _ _ _ firstMapped). reflexivity.
  - exact (laterSame _ _ (showsMapped_more _ _ _ piece firstMapped)).
Qed.

(** [pairFold] commutes with mapping, with a function for each part:
    [pairFold] of two folds that show the maps of the parts shows the map
    of [pairFold] of the parts. No fold need be lawful. Each hypothesis is
    needed: once a separator has come, the pair shows the value of the
    first part and the whole reading of the second, so the claim fails
    when a mapped part shows any filling but the mapped one there. *)
Theorem pairFold_mapped (separator : Character)
    (expecting : list Character)
    (firstFold : FillingFold Character FirstPart)
    (secondFold : FillingFold Character SecondPart)
    (mappedFirst : FillingFold Character MappedFirst)
    (mappedSecond : FillingFold Character MappedSecond) :
  ShowsMapped changeFirst firstFold mappedFirst ->
  ShowsMapped changeSecond secondFold mappedSecond ->
  ShowsMapped (mapParts changeFirst changeSecond)
    (pairFold separator expecting firstFold secondFold)
    (pairFold separator expecting mappedFirst mappedSecond).
Proof.
  intros firstMapped secondMapped pieces.
  induction pieces as [| piece laterPieces laterSame]
    in firstFold, mappedFirst, firstMapped |- *; cbn [fold_left].
  - rewrite !pairFold_outputs, (endsEarly_mapped _ _ firstMapped),
      (missingReason_mapped _ _ _ firstMapped).
    destruct (showsMapped_outputs _ _ _ firstMapped) as (_ & rejectedIs & _).
    rewrite rejectedIs. reflexivity.
  - rewrite !pairFold_more, (endsEarly_mapped _ _ firstMapped).
    destruct (endsEarly firstFold);
      [apply endedEarly_mapped, showsMapped_more, firstMapped |].
    destruct (breakOn [separator] piece)
      as [beforeSeparator [| separatorRead afterSeparator]];
      pose proof (showsMapped_more _ _ _ beforeSeparator firstMapped)
        as beforeMapped;
      [exact (laterSame _ _ beforeMapped) |].
    rewrite (endsEarly_mapped _ _ beforeMapped),
      (readingAt_mapped _ _ beforeMapped).
    destruct (endsEarly (foldMore firstFold beforeSeparator));
      [apply endedEarly_mapped, showsMapped_more, beforeMapped |].
    destruct (readingAt (foldMore firstFold beforeSeparator))
      as [reason | firstValue]; cbn [mapFilling].
    + unfold rejectedFold. rewrite !rejectedWith_reached. reflexivity.
    + apply (showsMapped_through changeSecond); [reflexivity |].
      apply showsMapped_more, secondMapped.
Qed.

End PairFoldMapped.

(** ** Worked examples

    The experiment [combinator-fold-examples] evaluates the library's
    [pairFold] over the same folds on the same pieces, with the same
    results. *)

Module PairFoldExamples.
Import Ascii String.
Import FoldExamples TextReadFoldExamples SpanFoldExamples ValidateFoldExamples.

(** The library's reason when the separator [;] is missing. *)
Definition expectingSemicolon : list ascii := textOf "expecting ';'".

(** At [abcd] the first part has ended at [ab], before any separator, so
    the pair is rejected. Its whole reading [abcd] is a filling, so the
    reason is that the separator is missing. The reason follows the first
    fold as it reads the separator and more: a text of odd length makes
    its reason [odd]. It is the same with [abcd;b] read whole. *)
Example first_ends_early :
  let pairOfParts : FillingFold ascii (list ascii * list ascii) :=
    pairFold ";"%char expectingSemicolon endsAtAb lettersAB in
  let afterEnd : FillingFold ascii (list ascii * list ascii) :=
    foldMore pairOfParts (textOf "abcd") in
  (foldOutputs afterEnd,
   foldOutputs (foldMore afterEnd (textOf ";")),
   foldOutputs (foldMore (foldMore afterEnd (textOf ";")) (textOf "b")),
   foldOutputs (foldMore pairOfParts (textOf "abcd;b")))
  = ((inl expectingSemicolon, Some expectingSemicolon, None),
     (inl (textOf "odd"), Some (textOf "odd"), None),
     (inl expectingSemicolon, Some expectingSemicolon, None),
     (inl expectingSemicolon, Some expectingSemicolon, None)).
Proof. reflexivity. Qed.

(** Two runs of a's and b's. The pair splits at the first separator only:
    the second one is read by the second part, which ends there, handing
    it back. *)
Example second_reads_separator :
  let pairOfParts : FillingFold ascii (list ascii * list ascii) :=
    pairFold ";"%char expectingSemicolon lettersAB lettersAB in
  let afterFirst : FillingFold ascii (list ascii * list ascii) :=
    foldMore pairOfParts (textOf "ab") in
  (foldOutputs afterFirst,
   foldOutputs (foldMore afterFirst (textOf ";a")),
   foldOutputs (foldMore (foldMore afterFirst (textOf ";a")) (textOf ";")))
  = ((inl expectingSemicolon, None, None),
     (inr (textOf "ab", textOf "a"), None, None),
     (inl (textOf "unexpected ';', expecting a or b"), None,
      Some ((textOf "ab", textOf "a"), textOf ";"))).
Proof. reflexivity. Qed.

(** The first part is no filling when the separator comes, so the pair is
    rejected with its reason, which stays as more is read. *)
Example first_no_filling_at_separator :
  let pairOfParts : FillingFold ascii (list ascii * list ascii) :=
    pairFold ";"%char expectingSemicolon endsAtAb lettersAB in
  let afterFirst : FillingFold ascii (list ascii * list ascii) :=
    foldMore pairOfParts (textOf "a") in
  (foldOutputs afterFirst,
   foldOutputs (foldMore afterFirst (textOf ";")),
   foldOutputs (foldMore (foldMore afterFirst (textOf ";")) (textOf "b")))
  = ((inl (textOf "odd"), None, None),
     (inl (textOf "odd"), Some (textOf "odd"), None),
     (inl (textOf "odd"), Some (textOf "odd"), None)).
Proof. reflexivity. Qed.

(** The first fold has to be lawful: with the unlawful [rejectsTrailingA],
    reading [a] then [b] rejects, while reading [ab] at once doesn't. *)
Theorem pairFold_needsLawfulFirst :
  ~ Lawful (pairFold ";"%char expectingSemicolon rejectsTrailingA lettersAB).
Proof.
  intros lawful.
  destruct (lawful [textOf "a"] (textOf "b")) as [chunking _].
  vm_compute in chunking. discriminate chunking.
Qed.

(** The second fold has to be lawful: with the unlawful
    [rejectsTrailingA], reading [;a] then [b] rejects, while reading [;ab]
    at once doesn't. *)
Theorem pairFold_needsLawfulSecond :
  ~ Lawful (pairFold ";"%char expectingSemicolon textFold rejectsTrailingA).
Proof.
  intros lawful.
  destruct (lawful [textOf ";a"] (textOf "b")) as [chunking _].
  vm_compute in chunking. discriminate chunking.
Qed.

End PairFoldExamples.
