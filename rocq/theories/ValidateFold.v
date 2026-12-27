(** * The fold with a check

    The library's [validateFold], a check on a fold's filling, such as a
    range: a translation of [validateFold] of
    [Data.HoleyExp.FillingFolds].

    What the fold with a check shows is a function of what its inner fold
    shows ([checkedOutputs]), whatever the inner fold. Over a lawful inner
    fold it is so after any pieces, as a function of their text
    ([validateOutputsAt]), and the fold with a check is lawful, for every
    check. The inner fold has to be lawful
    ([ValidateFoldExamples.validateFold_needsLawful]).

    Mapping over the checked values shows what a check after a map over
    the inner fold's fillings shows, exactly when the two checks agree
    ([validateFold_mapped], [validateFold_mapped_onlyIf]).

    The shapes differ from the library's in two places:
    - [checkReading] names the library's [>>= check] on [Either];
    - the library's local [checkedEnd] is at the top level, and so is its
      branch for an inner fold that has ended, as [validatedEnd], for
      proofs to use.

    Type parameters: [Character] is the type of the characters, [Filling]
    the type of the inner fold's fillings, and [Checked] the type of the
    checked values. *)

From Stdlib Require Import List ZArith.
From Stdlib Require Ascii String.
From HoleyExp Require Import Folds TextReadFolds MachineFolds.
Import ListNotations.

Section ValidateFold.
Context {Character Filling Checked : Type}.

(** The check: the checked value of a filling, or why the filling fails
    it. *)
Context (check : Filling -> list Character + Checked).

(** ** The fold *)

(** The check on the filling of [wholeReading], a reason left as it is:
    the library's [>>= check] on [Either]. *)
Definition checkReading (wholeReading : list Character + Filling)
  : list Character + Checked :=
  match wholeReading with
  | inl reason => inl reason
  | inr value => check value
  end.

(** The fold once [innerFold] has ended with a value that the check
    accepted as [checked]: ended with [checked] and the text the inner
    fold hands back, and still reading through the inner fold. The
    library's local [checkedEnd]. *)
CoFixpoint checkedEnd (checked : Checked)
    (innerFold : FillingFold Character Filling)
  : FillingFold Character Checked :=
  MkFillingFold (checkReading (fillingSoFar innerFold)) None
    (option_map (mapEnded (fun _ => checked)) (fillingEnded innerFold))
    (fun chunk => checkedEnd checked (foldMore innerFold chunk)).

(** The fold once [innerFold] has ended with [value]: rejected with the
    check's reason, or ended with the checked value. *)
Definition validatedEnd (value : Filling)
    (innerFold : FillingFold Character Filling)
  : FillingFold Character Checked :=
  match check value with
  | inl reason => rejectedFold reason
  | inr checked => checkedEnd checked innerFold
  end.

(** A check on the filling: the library's [validateFold]. *)
CoFixpoint validateFold (holeFold : FillingFold Character Filling)
  : FillingFold Character Checked :=
  match fillingEnded holeFold with
  | Some (value, _) => validatedEnd value holeFold
  | None =>
      MkFillingFold (checkReading (fillingSoFar holeFold))
        (fillingRejected holeFold) None
        (fun chunk => validateFold (foldMore holeFold chunk))
  end.

(** ** What it shows *)

(** What [validateFold] shows, from the [outputs] its inner fold
    shows. *)
Definition checkedOutputs
    (outputs : (list Character + Filling) * option (list Character)
               * option (Filling * list Character))
  : (list Character + Checked) * option (list Character)
    * option (Checked * list Character) :=
  match outputs with
  | (soFar, rejected, None) => (checkReading soFar, rejected, None)
  | (soFar, _, Some (value, handedBack)) =>
      match check value with
      | inl reason => (inl reason, Some reason, None)
      | inr checked =>
          (checkReading soFar, None, Some (checked, handedBack))
      end
  end.

(** What [validateFold] over [holeFold] shows after [text]. *)
Definition validateOutputsAt (holeFold : FillingFold Character Filling)
    (text : list Character)
  : (list Character + Checked) * option (list Character)
    * option (Checked * list Character) :=
  checkedOutputs (foldOutputs (foldMore holeFold text)).

(** Once the inner fold has ended with [value], [validatedEnd] shows the
    [checkedOutputs] of what it shows. *)
Lemma validatedEnd_outputs (value : Filling) (handedBack : list Character)
    (innerFold : FillingFold Character Filling) :
  fillingEnded innerFold = Some (value, handedBack) ->
  foldOutputs (validatedEnd value innerFold)
  = checkedOutputs (foldOutputs innerFold).
Proof.
  intros endedIs. unfold validatedEnd, checkedOutputs, foldOutputs.
  rewrite endedIs.
  destruct (check value) as [reason | checked]; [reflexivity |].
  cbn [checkedEnd fillingSoFar fillingRejected fillingEnded].
  rewrite endedIs. reflexivity.
Qed.

(** Reading a chunk in [validatedEnd] reads it in the inner fold. *)
Lemma validatedEnd_more (value : Filling)
    (innerFold : FillingFold Character Filling) (chunk : list Character) :
  foldMore (validatedEnd value innerFold) chunk
  = validatedEnd value (foldMore innerFold chunk).
Proof. unfold validatedEnd. destruct (check value); reflexivity. Qed.

(** Reading a chunk in [validateFold] reads it in the inner fold, and
    gives its [validatedEnd] if the inner fold had ended before. *)
Lemma validateFold_more (holeFold : FillingFold Character Filling)
    (chunk : list Character) :
  foldMore (validateFold holeFold) chunk
  = match fillingEnded holeFold with
    | Some (value, _) => validatedEnd value (foldMore holeFold chunk)
    | None => validateFold (foldMore holeFold chunk)
    end.
Proof.
  cbn [validateFold foldMore].
  destruct (fillingEnded holeFold) as [[value handedBack] |];
    [apply validatedEnd_more | reflexivity].
Qed.

(** [validateFold] shows the [checkedOutputs] of what its inner fold
    shows, lawful or not. *)
Lemma validateFold_outputs (holeFold : FillingFold Character Filling) :
  foldOutputs (validateFold holeFold)
  = checkedOutputs (foldOutputs holeFold).
Proof.
  destruct (fillingEnded holeFold) as [[value handedBack] |] eqn:endedIs.
  - rewrite <- (validatedEnd_outputs value handedBack holeFold endedIs).
    unfold foldOutputs.
    cbn [validateFold fillingSoFar fillingRejected fillingEnded].
    rewrite endedIs. reflexivity.
  - unfold foldOutputs.
    cbn [validateFold fillingSoFar fillingRejected fillingEnded].
    rewrite endedIs. reflexivity.
Qed.

(** ** It is lawful *)

Section LawfulInner.

(** The inner fold, which is lawful. *)
Context (holeFold : FillingFold Character Filling)
  (lawful : Lawful holeFold).

(** [reached] is the fold with a check having read [pieces]:
    [validateFold] of the inner fold having read them, or, when that has
    ended, its [validatedEnd]. *)
Definition RepresentsValidated (pieces : list (list Character))
    (reached : FillingFold Character Checked) : Prop :=
  (* The inner fold, having read the pieces. *)
  let innerReached : FillingFold Character Filling :=
    fold_left foldMore pieces holeFold in
  reached = validateFold innerReached
  \/ exists (value : Filling) (handedBack : list Character),
       fillingEnded innerReached = Some (value, handedBack)
       /\ reached = validatedEnd value innerReached.

(** The invariant is kept by reading a chunk. *)
Lemma representsValidated_step (pieces : list (list Character))
    (reached : FillingFold Character Checked) (chunk : list Character) :
  RepresentsValidated pieces reached ->
  RepresentsValidated (pieces ++ [chunk]) (foldMore reached chunk).
Proof.
  unfold RepresentsValidated. rewrite fold_left_app. cbn [fold_left].
  destruct (lawful pieces chunk) as (_ & _ & _ & endFinal & _).
  intros [isReached | (value & handedBack & endedIs & isReached)];
    subst reached.
  - rewrite validateFold_more.
    destruct (fillingEnded (fold_left foldMore pieces holeFold))
      as [[value handedBack] |]; [| left; reflexivity].
    right. exists value, (handedBack ++ chunk).
    split; [exact (proj1 (endFinal _ _ eq_refl)) | reflexivity].
  - right. exists value, (handedBack ++ chunk).
    split; [exact (proj1 (endFinal _ _ endedIs)) |].
    apply validatedEnd_more.
Qed.

(** Under the invariant, the fold shows [validateOutputsAt] of the text
    read. *)
Lemma representsValidated_outputs (pieces : list (list Character))
    (reached : FillingFold Character Checked) :
  RepresentsValidated pieces reached ->
  foldOutputs reached = validateOutputsAt holeFold (concat pieces).
Proof.
  intros represents. unfold validateOutputsAt.
  rewrite <- (lawful_outputs holeFold pieces lawful).
  destruct represents
    as [isReached | (value & handedBack & endedIs & isReached)];
    subst reached;
    [apply validateFold_outputs
    | exact (validatedEnd_outputs _ _ _ endedIs)].
Qed.

(** The fold with a check over a lawful fold shows, after any pieces,
    [validateOutputsAt] of their text. *)
Theorem validateFold_reached (pieces : list (list Character)) :
  foldOutputs (fold_left foldMore pieces (validateFold holeFold))
  = validateOutputsAt holeFold (concat pieces).
Proof.
  revert pieces.
  apply (outputs_byInvariant _ RepresentsValidated).
  - left. reflexivity.
  - exact representsValidated_step.
  - exact representsValidated_outputs.
Qed.

(** Over a lawful fold, [validateOutputsAt] keeps the last four fold
    laws. *)
Theorem validateOutputsAt_lawfulByTextRead :
  LawfulByTextRead
    (fun text => fst (fst (validateOutputsAt holeFold text)))
    (fun text => snd (fst (validateOutputsAt holeFold text)))
    (fun text => snd (validateOutputsAt holeFold text)).
Proof.
  intros text more.
  pose proof (lawful_byTextRead holeFold lawful) as byTextRead.
  destruct (byTextRead text more)
    as (rejectionFinal & endFinal & _ & endFilling).
  unfold validateOutputsAt, checkedOutputs, foldOutputs.
  destruct (fillingEnded (foldMore holeFold text))
    as [[value handedBack] |] eqn:endedIs.
  - destruct (endFinal _ _ eq_refl) as [endedOn _]. rewrite endedOn.
    destruct (check value) as [reason | checked] eqn:checkIs;
      cbn [fst snd].
    + (* The check rejects the end's value, now and after more text. *)
      split; [intros _; split; [eexists; reflexivity | discriminate] |].
      split; [discriminate |].
      split; [right; reflexivity | discriminate].
    + split; [intros rejected; contradiction rejected; reflexivity |].
      split.
      { intros shownValue back shownIs. injection shownIs as valueIs backIs.
        subst shownValue back. split; reflexivity. }
      split; [left; reflexivity |].
      (* The value is the whole reading of the text before the end. *)
      intros shownValue back shownIs. injection shownIs as valueIs backIs.
      subst shownValue back.
      destruct (endFilling _ _ eq_refl) as (beforeEnd & textIs & fillingIs).
      exists beforeEnd. split; [exact textIs |].
      rewrite fillingIs. cbn [checkReading].
      destruct (fillingEnded (foldMore holeFold beforeEnd))
        as [[earlierValue earlierBack] |] eqn:endedBefore;
        [| exact checkIs].
      (* An inner fold that has ended there already has ended with the
         same value, since an end is final, so the check accepts it. *)
      destruct (byTextRead beforeEnd handedBack) as (_ & endStays & _).
      destruct (endStays _ _ endedBefore) as [sameEnd _].
      rewrite <- textIs, endedIs in sameEnd.
      injection sameEnd as valueIs _. subst earlierValue.
      rewrite checkIs. reflexivity.
  - (* The inner fold has not ended: a rejection is its own. *)
    cbn [fst snd].
    split; [| split; [discriminate |];
              split; [right; reflexivity | discriminate]].
    intros rejected.
    destruct (rejectionFinal rejected) as [[reason reasonIs] staysRejected].
    split; [exists reason; rewrite reasonIs; reflexivity |].
    destruct (byTextRead (text ++ more) []) as (_ & _ & neverBoth & _).
    destruct neverBoth as [notRejected | notEnded]; [contradiction |].
    rewrite notEnded. exact staysRejected.
Qed.

(** The fold with a check over a lawful fold is lawful, for every
    check. *)
Theorem validateFold_lawful : Lawful (validateFold holeFold).
Proof.
  apply (lawful_byOutputsAt _ (validateOutputsAt holeFold)).
  - exact validateFold_reached.
  - exact validateOutputsAt_lawfulByTextRead.
Qed.

End LawfulInner.

End ValidateFold.

(** ** It commutes with mapping *)

Section Mapped.

(** [MappedFilling] is the type of the inner fold's mapped fillings, and
    [MappedChecked] that of the mapped checked values. *)
Context {Character Filling Checked MappedFilling MappedChecked : Type}.

(** The check on the inner fold's fillings, and the one on the mapped
    fillings. *)
Context (check : Filling -> list Character + Checked)
  (mappedCheck : MappedFilling -> list Character + MappedChecked).

(** The map over the inner fold's fillings, and the one over the checked
    values. *)
Context (change : Filling -> MappedFilling)
  (changeChecked : Checked -> MappedChecked).

Section ChecksAgree.

(** The two checks agree: checking a mapped filling gives the map of what
    checking the filling gives, or the same reason. *)
Context (checksAgree : forall value : Filling,
  mappedCheck (change value) = mapFilling changeChecked (check value)).

(** The check on a whole reading commutes with mapping. *)
Lemma checkReading_mapped (wholeReading : list Character + Filling) :
  checkReading mappedCheck (mapFilling change wholeReading)
  = mapFilling changeChecked (checkReading check wholeReading).
Proof.
  destruct wholeReading as [reason | value];
    [reflexivity | apply checksAgree].
Qed.

(** What the fold with a check shows, from what its inner fold shows,
    commutes with mapping. *)
Lemma checkedOutputs_mapped
    (outputs : (list Character + Filling) * option (list Character)
               * option (Filling * list Character)) :
  checkedOutputs mappedCheck (mapOutputs change outputs)
  = mapOutputs changeChecked (checkedOutputs check outputs).
Proof.
  destruct outputs as [[soFar rejected] [[value handedBack] |]];
    unfold checkedOutputs, mapOutputs, option_map, mapEnded;
    cbn [fst snd]; rewrite checkReading_mapped; [| reflexivity].
  rewrite checksAgree. destruct (check value); reflexivity.
Qed.

(** The fold once its inner fold has ended commutes with mapping. The
    inner fold need not have ended, as an unlawful one may not stay
    ended. *)
Lemma validatedEnd_mapped (value : Filling)
    (innerFold : FillingFold Character Filling)
    (mappedInner : FillingFold Character MappedFilling) :
  ShowsMapped change innerFold mappedInner ->
  ShowsMapped changeChecked (validatedEnd check value innerFold)
    (validatedEnd mappedCheck (change value) mappedInner).
Proof.
  intros innerMapped pieces.
  induction pieces as [| piece laterPieces laterSame]
    in innerFold, mappedInner, innerMapped |- *; cbn [fold_left].
  - destruct (showsMapped_outputs _ _ _ innerMapped)
      as (soFarIs & _ & endedIs).
    unfold validatedEnd. rewrite checksAgree.
    destruct (check value) as [reason | checked]; [reflexivity |].
    unfold foldOutputs, mapOutputs.
    cbn [mapFilling checkedEnd fillingSoFar fillingRejected fillingEnded].
    rewrite soFarIs, endedIs, checkReading_mapped.
    destruct (fillingEnded innerFold); reflexivity.
  - rewrite !validatedEnd_more.
    apply laterSame, showsMapped_more, innerMapped.
Qed.

(** [validateFold] commutes with mapping: when the two checks agree, the
    mapped check over a fold that shows the map of the inner fold shows
    the map of the fold with a check. No fold need be lawful. The
    hypothesis on the folds is needed: under checks that accept every
    filling as it is, [validateFold] shows its inner fold's whole reading,
    so the claim fails when [mappedFold] shows any but the mapped one. *)
Theorem validateFold_mapped (holeFold : FillingFold Character Filling)
    (mappedFold : FillingFold Character MappedFilling) :
  ShowsMapped change holeFold mappedFold ->
  ShowsMapped changeChecked (validateFold check holeFold)
    (validateFold mappedCheck mappedFold).
Proof.
  intros foldMapped pieces.
  induction pieces as [| piece laterPieces laterSame]
    in holeFold, mappedFold, foldMapped |- *; cbn [fold_left].
  - rewrite !validateFold_outputs, <- checkedOutputs_mapped.
    f_equal. exact (foldMapped []).
  - rewrite !validateFold_more.
    destruct (showsMapped_outputs _ _ _ foldMapped) as (_ & _ & endedIs).
    rewrite endedIs.
    pose proof (showsMapped_more _ _ _ piece foldMapped) as laterMapped.
    destruct (fillingEnded holeFold) as [[value handedBack] |];
      [apply validatedEnd_mapped | apply laterSame]; exact laterMapped.
Qed.

End ChecksAgree.

(** The checks have to agree: if the mapped check over the mapped fold
    shows the map of the fold with a check, for every lawful fold, then
    the checks agree at every filling. The fold that shows one filling
    whatever it reads tells them apart there. *)
Theorem validateFold_mapped_onlyIf :
  (forall holeFold : FillingFold Character Filling, Lawful holeFold ->
     ShowsMapped changeChecked (validateFold check holeFold)
       (validateFold mappedCheck (mapFold change holeFold))) ->
  forall value : Filling,
    mappedCheck (change value) = mapFilling changeChecked (check value).
Proof.
  intros commutes value.
  exact (f_equal (fun outputs => fst (fst outputs))
    (commutes (wholeFold (fun _ => inr value)) (wholeFold_lawful _) [])).
Qed.

End Mapped.

(** ** Worked examples

    The experiment [combinator-fold-examples] evaluates the library's
    [validateFold] over the same folds on the same pieces, with the same
    results. *)

Module ValidateFoldExamples.
Import Ascii String.
Import FoldExamples TextReadFoldExamples SpanFoldExamples.

(** The lawful fold that reads a text of even length as itself, and any
    other as the reason [odd], and, having read [abcd], ends at [ab]. *)
Definition endsAtAb : FillingFold ascii (list ascii) :=
  lawfulFoldOf evenReading (endAtAbcd 4).

(** The check that accepts a text of more than 2 characters. *)
Definition longerThanTwo (text : list ascii) : list ascii + list ascii :=
  if Nat.ltb 2 (List.length text) then inr text else inl (textOf "short").

(** At [ab] the check fails the filling, and the fold reads on. At [abcd]
    the inner fold has ended at [ab], which the check rejects, so the fold
    is rejected with the check's reason. That is its whole reading too,
    though the check accepts the inner whole reading [abcd]. *)
Example check_rejects_end :
  (* The inner fold with the check on its length. *)
  let validated : FillingFold ascii (list ascii) :=
    validateFold longerThanTwo endsAtAb in
  (foldOutputs (foldMore validated (textOf "ab")),
   foldOutputs (foldMore validated (textOf "abcd")),
   foldOutputs (foldMore (foldMore validated (textOf "abcd")) (textOf "ef")))
  = ((inl (textOf "short"), None, None),
     (inl (textOf "short"), Some (textOf "short"), None),
     (inl (textOf "short"), Some (textOf "short"), None)).
Proof. reflexivity. Qed.

(** With the check that gives a text's length, the fold ends with 2, the
    length of [ab]. Its whole reading follows the inner fold's past the
    end, so it is the same whether [abcdef] is read whole or cut after
    [abcd]. *)
Example checked_reading_moves :
  (* The inner fold with its fillings' lengths as checked values. *)
  let validated : FillingFold ascii nat :=
    validateFold (fun text => inr (List.length text)) endsAtAb in
  (foldOutputs (foldMore validated (textOf "abcd")),
   foldOutputs (foldMore (foldMore validated (textOf "abcd")) (textOf "ef")),
   foldOutputs (foldMore validated (textOf "abcdef")))
  = ((inr 4, None, Some (2, textOf "cd")),
     (inr 6, None, Some (2, textOf "cdef")),
     (inr 6, None, Some (2, textOf "cdef"))).
Proof. reflexivity. Qed.

(** A rejection of the inner fold is passed on, with its reason. *)
Example inner_rejection_passed_on :
  foldOutputs (foldMore (validateFold longerThanTwo lettersAB) (textOf "xa"))
  = (inl (textOf "unexpected 'x', expecting a or b"),
     Some (textOf "unexpected 'x', expecting a or b"), None).
Proof. reflexivity. Qed.

(** The inner fold has to be lawful. With the check that accepts every
    filling as it is, the unlawful [rejectsTrailingA] stays unlawful:
    reading [a] then [b] rejects, while reading [ab] at once doesn't. *)
Theorem validateFold_needsLawful :
  ~ Lawful (validateFold inr rejectsTrailingA).
Proof.
  intros lawful.
  destruct (lawful [textOf "a"] (textOf "b")) as [chunking _].
  vm_compute in chunking. discriminate chunking.
Qed.

End ValidateFoldExamples.
