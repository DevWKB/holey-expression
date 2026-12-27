(** * Folds by the text read

    A fold whose outputs are functions of all the text it has read, and
    the tests' random lawful folds, which are such folds: a translation
    of [foldByTextRead], [LawfulStop], [textReadOutputs] (for
    [EveryLawfulFold]) and [lawfulFoldOf] of [Test.Helpers], and of
    [stopOfFold] of [FillingFoldsSpec].

    A fold by the text read is lawful exactly when its outputs keep the
    last four fold laws as functions of the text read: chunking and the
    empty text come free. A random lawful fold, given by a whole reading
    and a stop, is lawful; and every lawful fold shows what the random
    lawful fold read off it shows, after any pieces. So the random lawful
    folds are every lawful fold.

    The shapes differ from the tests' in four places:
    - the tests' family argument of [textReadOutputs] is not modelled:
      the Rocq definition is the one for [EveryLawfulFold];
    - the random functions of a [RandomLawfulFold] are any functions;
    - the tests walk the prefixes of the text read, shortest first,
      keeping the fillings seen so far; here the shortest prefix that
      stops the fold is found by [shortestAccepted], the prefix fold's
      search, and the fillings of a prefix's prefixes are [fillingsOf];
    - a position is an integer, [Z], which holds every [Int]; for a
      positive count of fillings, the tests' [mod] and [Z.modulo] agree.

    Type parameters: [Character] is the type of the characters, and
    [Filling] the type of the fillings. *)

From Stdlib Require Import List Bool Arith ZArith Lia.
From Stdlib Require Ascii String.
From HoleyExp Require Import Folds.
Import ListNotations.

(** ** Folds by their outputs *)

Section ByTextRead.
Context {Character Filling : Type}.

(** The fold having read [textRead], whose filling so far, rejection and
    end are [soFarOf], [rejectedOf] and [endedOf] of all the text it has
    read: the tests' [foldByTextRead]. *)
CoFixpoint foldByTextRead
    (soFarOf : list Character -> list Character + Filling)
    (rejectedOf : list Character -> option (list Character))
    (endedOf : list Character -> option (Filling * list Character))
    (textRead : list Character) : FillingFold Character Filling :=
  MkFillingFold (soFarOf textRead) (rejectedOf textRead) (endedOf textRead)
    (fun moreText =>
       foldByTextRead soFarOf rejectedOf endedOf (textRead ++ moreText)).

(** Reading [moreText] is reading it after the text read. *)
Lemma foldByTextRead_more
    (soFarOf : list Character -> list Character + Filling)
    (rejectedOf : list Character -> option (list Character))
    (endedOf : list Character -> option (Filling * list Character))
    (textRead moreText : list Character) :
  foldMore (foldByTextRead soFarOf rejectedOf endedOf textRead) moreText
  = foldByTextRead soFarOf rejectedOf endedOf (textRead ++ moreText).
Proof. reflexivity. Qed.

(** Reading [pieces] is reading their text after the text read. *)
Lemma foldByTextRead_reached
    (soFarOf : list Character -> list Character + Filling)
    (rejectedOf : list Character -> option (list Character))
    (endedOf : list Character -> option (Filling * list Character))
    (textRead : list Character) (pieces : list (list Character)) :
  fold_left foldMore pieces (foldByTextRead soFarOf rejectedOf endedOf textRead)
  = foldByTextRead soFarOf rejectedOf endedOf (textRead ++ concat pieces).
Proof.
  revert textRead.
  induction pieces as [| piece laterPieces laterReached]; intros textRead.
  - cbn [fold_left concat]. rewrite app_nil_r. reflexivity.
  - cbn [fold_left concat]. rewrite foldByTextRead_more, laterReached,
      app_assoc.
    reflexivity.
Qed.

(** The last four fold laws, on outputs given as functions of the text
    read, at every text [textRead] and more text [more] after it: a
    rejection is final, and its whole reading is a reason; an end is
    final, and hands back what is read after it; a fold is never both
    rejected and ended; and an ended fold's filling is the whole reading
    of the text before its end. *)
Definition LawfulByTextRead
    (soFarOf : list Character -> list Character + Filling)
    (rejectedOf : list Character -> option (list Character))
    (endedOf : list Character -> option (Filling * list Character)) : Prop :=
  forall textRead more : list Character,
    (rejectedOf textRead <> None ->
       (exists reason : list Character, soFarOf textRead = inl reason)
       /\ rejectedOf (textRead ++ more) <> None)
    /\ (forall (value : Filling) (back : list Character),
          endedOf textRead = Some (value, back) ->
          endedOf (textRead ++ more) = Some (value, back ++ more)
          /\ rejectedOf (textRead ++ more) = None)
    /\ (rejectedOf textRead = None \/ endedOf textRead = None)
    /\ (forall (value : Filling) (back : list Character),
          endedOf textRead = Some (value, back) ->
          exists beforeEnd : list Character,
            textRead = beforeEnd ++ back /\ soFarOf beforeEnd = inr value).

(** A fold by the text read, started at the empty text, is lawful exactly
    when its outputs keep the last four fold laws as functions of the
    text read. The first two laws, chunking and the empty text, hold of
    every fold by the text read. *)
Theorem foldByTextRead_lawful
    (soFarOf : list Character -> list Character + Filling)
    (rejectedOf : list Character -> option (list Character))
    (endedOf : list Character -> option (Filling * list Character)) :
  Lawful (foldByTextRead soFarOf rejectedOf endedOf [])
  <-> LawfulByTextRead soFarOf rejectedOf endedOf.
Proof.
  split.
  - intros lawful textRead more.
    pose proof (lawful [textRead] more) as lawsAt. cbv zeta in lawsAt.
    rewrite foldByTextRead_reached in lawsAt.
    unfold runFold in lawsAt.
    cbn [concat app foldMore fillingSoFar fillingRejected fillingEnded
      foldByTextRead] in lawsAt.
    rewrite app_nil_r in lawsAt.
    destruct lawsAt as (_ & _ & rejectionFinal & endFinal & neverBoth
      & endFilling).
    split; [exact rejectionFinal |].
    split; [exact endFinal |].
    split; [exact neverBoth | exact endFilling].
  - intros byTextRead pieces more. cbv zeta.
    rewrite foldByTextRead_reached. unfold runFold, foldOutputs.
    cbn [app foldMore fillingSoFar fillingRejected fillingEnded
      foldByTextRead].
    destruct (byTextRead (concat pieces) more)
      as (rejectionFinal & endFinal & neverBoth & endFilling).
    split; [reflexivity |].
    split; [rewrite app_nil_r; reflexivity |].
    split; [exact rejectionFinal |].
    split; [exact endFinal |].
    split; [exact neverBoth | exact endFilling].
Qed.

(** A lawful fold's outputs, as functions of the text it has read whole,
    keep the last four fold laws. *)
Lemma lawful_byTextRead (holeFold : FillingFold Character Filling) :
  Lawful holeFold ->
  LawfulByTextRead (fun textRead => fillingSoFar (foldMore holeFold textRead))
    (fun textRead => fillingRejected (foldMore holeFold textRead))
    (fun textRead => fillingEnded (foldMore holeFold textRead)).
Proof.
  intros lawful textRead more.
  pose proof (lawful [textRead] more) as lawsAt. cbv zeta in lawsAt.
  cbn [fold_left concat] in lawsAt. rewrite app_nil_r in lawsAt.
  destruct lawsAt as (chunking & _ & rejectionFinal & endFinal & neverBoth
    & endFilling).
  unfold foldOutputs in chunking.
  injection chunking as soFarSame rejectedSame endedSame.
  rewrite <- rejectedSame, <- endedSame.
  split; [exact rejectionFinal |].
  split; [exact endFinal |].
  split; [exact neverBoth | exact endFilling].
Qed.

(** Whether a whole reading is a filling: the tests' [isRight]. *)
Definition isFilling (wholeReading : list Character + Filling) : bool :=
  match wholeReading with
  | inl _ => false
  | inr _ => true
  end.

End ByTextRead.

(** ** Random lawful folds *)

(** Whether a fold by the text read stops at a text, and how: the tests'
    [LawfulStop]. Only the shortest prefix of the text read at which it
    stops decides how. [Character] is the type of the characters. *)
Inductive LawfulStop (Character : Type) : Type :=
(** It reads on. *)
| LawfulReadsOn
(** It rejects, for [reason]. *)
| LawfulRejects (reason : list Character)
(** It ends at one of the text's prefixes whose whole reading is a
    filling, shortest first: the one at [position], counted modulo how
    many there are. With no such prefix, it reads on. *)
| LawfulEnds (position : Z).
Arguments LawfulReadsOn {Character}.
Arguments LawfulRejects {Character}.
Arguments LawfulEnds {Character}.

Section TextReadFold.
Context {Character Filling : Type}.

(** The whole reading of each text, and the stop at each text: the
    random functions of the tests' [RandomLawfulFold], as any
    functions. *)
Context (readingOf : list Character -> list Character + Filling)
  (stopOf : list Character -> LawfulStop Character).

(** The fillings of [text]'s prefixes whose whole reading is a filling,
    shortest first, the empty prefix included, each with its prefix's
    length: the tests' list of fillings, in reading order. *)
Definition fillingsOf (text : list Character) : list (Filling * nat) :=
  flat_map
    (fun count =>
       match readingOf (firstn count text) with
       | inl _ => []
       | inr value => [(value, count)]
       end)
    (seq 0 (S (length text))).

(** The filling an end at [position] picks among those of [prefix]'s
    prefixes, with its prefix's length: the one at [position] modulo
    their number. None when there are none. *)
Definition pickedFilling (prefix : list Character) (position : Z)
  : option (Filling * nat) :=
  (* The fillings of the prefix's prefixes. *)
  let fillings : list (Filling * nat) := fillingsOf prefix in
  nth_error fillings (Z.to_nat (position mod Z.of_nat (length fillings))).

(** Whether [prefix] stops the fold: its stop rejects, or ends with a
    filling to pick. *)
Definition isStoppingPrefix (prefix : list Character) : bool :=
  match stopOf prefix with
  | LawfulReadsOn => false
  | LawfulRejects _ => true
  | LawfulEnds position =>
      match pickedFilling prefix position with
      | Some _ => true
      | None => false
      end
  end.

(** What the fold by the text read shows having read [textRead]: the
    tests' [textReadOutputs] for [EveryLawfulFold]. Until the shortest
    prefix that stops it: its whole reading, neither rejected nor ended.
    If that prefix rejects: rejected, with the text's own reason if its
    stop gives one, and otherwise the prefix's; its whole reading is the
    reading's reason, or the rejection's when the reading is a filling.
    If that prefix ends: ended with the filling it picks, handing back
    the rest of the text, and its whole reading is the text's. *)
Definition textReadOutputs (textRead : list Character)
  : (list Character + Filling) * option (list Character)
    * option (Filling * list Character) :=
  match shortestAccepted isStoppingPrefix textRead with
  | None => (readingOf textRead, None, None)
  | Some count =>
      match stopOf (firstn count textRead) with
      | LawfulRejects firstReason =>
          (* The text's own reason, if its stop gives one. *)
          let reasonNow : list Character :=
            match stopOf textRead with
            | LawfulRejects textReason => textReason
            | _ => firstReason
            end in
          (match readingOf textRead with
           | inl reason => inl reason
           | inr _ => inl reasonNow
           end, Some reasonNow, None)
      | LawfulEnds position =>
          match pickedFilling (firstn count textRead) position with
          | Some (value, endLength) =>
              (readingOf textRead, None,
               Some (value, skipn endLength textRead))
          (* Never reached: a stopping prefix that ends has a filling to
             pick. It reads on, as the tests' walk does. *)
          | None => (readingOf textRead, None, None)
          end
      (* Never reached: a stopping prefix doesn't read on. It reads on,
         as the tests' walk does. *)
      | LawfulReadsOn => (readingOf textRead, None, None)
      end
  end.

(** The fold by the text read: the tests' [lawfulFoldOf]. *)
Definition lawfulFoldOf : FillingFold Character Filling :=
  foldByTextRead (fun textRead => fst (fst (textReadOutputs textRead)))
    (fun textRead => snd (fst (textReadOutputs textRead)))
    (fun textRead => snd (textReadOutputs textRead)) [].

(** Having read [pieces], the fold by the text read shows what
    [textReadOutputs] gives for their text. *)
Lemma lawfulFoldOf_reached (pieces : list (list Character)) :
  foldOutputs (fold_left foldMore pieces lawfulFoldOf)
  = textReadOutputs (concat pieces).
Proof.
  unfold lawfulFoldOf. rewrite foldByTextRead_reached.
  unfold foldOutputs.
  cbn [app fillingSoFar fillingRejected fillingEnded foldByTextRead].
  destruct (textReadOutputs (concat pieces)) as [[soFar rejected] ended].
  reflexivity.
Qed.

(** A filling and a length are among [text]'s fillings exactly when the
    length is at most [text]'s, and the prefix that long has that
    filling as its whole reading. *)
Lemma fillingsOf_in (text : list Character) (value : Filling)
    (prefixLength : nat) :
  In (value, prefixLength) (fillingsOf text)
  <-> prefixLength <= length text
      /\ readingOf (firstn prefixLength text) = inr value.
Proof.
  unfold fillingsOf. rewrite in_flat_map. split.
  - intros (count & inSeq & inFillings). apply in_seq in inSeq.
    destruct (readingOf (firstn count text)) as [reason | filling]
      eqn:readingIs; [contradiction inFillings |].
    destruct inFillings as [sameEntry | []].
    injection sameEntry as sameValue sameLength. subst filling count.
    split; [lia | exact readingIs].
  - intros (lengthBound & readingIs). exists prefixLength.
    split; [apply in_seq; lia |].
    rewrite readingIs. left. reflexivity.
Qed.

(** The filling an end picks is among the prefix's fillings. *)
Lemma pickedFilling_in (prefix : list Character) (position : Z)
    (value : Filling) (endLength : nat) :
  pickedFilling prefix position = Some (value, endLength) ->
  In (value, endLength) (fillingsOf prefix).
Proof. unfold pickedFilling. apply nth_error_In. Qed.

(** The shortest stopping prefix of a text stays the shortest as more
    text is read, and is a prefix of the text. *)
Lemma stoppingPrefix_extends (textRead more : list Character)
    (count : nat) :
  shortestAccepted isStoppingPrefix textRead = Some count ->
  shortestAccepted isStoppingPrefix (textRead ++ more) = Some count
  /\ firstn count (textRead ++ more) = firstn count textRead.
Proof.
  intros foundIs.
  destruct (shortestAccepted_found _ _ _ foundIs) as [countBound _].
  split; [apply shortestAccepted_extends; exact foundIs |].
  rewrite firstn_app. replace (count - length textRead) with 0 by lia.
  apply app_nil_r.
Qed.

(** Part 1 of the claim that folds by the text read are every lawful
    fold: for every whole reading and every stop, the fold by the text
    read is lawful. *)
Theorem lawfulFoldOf_lawful : Lawful lawfulFoldOf.
Proof.
  apply foldByTextRead_lawful. intros textRead more.
  destruct (shortestAccepted isStoppingPrefix textRead) as [count |]
    eqn:stoppedAt.
  2:{ (* No prefix stops the fold: neither rejected nor ended. *)
    unfold textReadOutputs. rewrite stoppedAt. cbn [fst snd].
    split; [intros notRejected; contradiction notRejected; reflexivity |].
    split; [intros value back isEnded; discriminate |].
    split; [left; reflexivity |].
    intros value back isEnded. discriminate. }
  destruct (shortestAccepted_found _ _ _ stoppedAt)
    as [countBound stopsThere].
  destruct (stoppingPrefix_extends textRead more count stoppedAt)
    as [stoppedLater samePrefix].
  unfold textReadOutputs. rewrite stoppedAt, stoppedLater, samePrefix.
  unfold isStoppingPrefix in stopsThere.
  destruct (stopOf (firstn count textRead)) as [| firstReason | position]
    eqn:stopIs; [discriminate | |].
  - (* The stopping prefix rejects: rejected, with a reason as the whole
       reading, at the text and after more. *)
    cbn [fst snd].
    split.
    { intros _. split; [| discriminate].
      destruct (readingOf textRead) as [reason | value];
        eexists; reflexivity. }
    split; [intros value back isEnded; discriminate |].
    split; [right; reflexivity |].
    intros value back isEnded. discriminate.
  - destruct (pickedFilling (firstn count textRead) position)
      as [[value endLength] |] eqn:pickedIs; [| discriminate].
    pose proof (pickedFilling_in _ _ _ _ pickedIs) as inFillings.
    apply fillingsOf_in in inFillings.
    destruct inFillings as [endBound readingIs].
    rewrite length_firstn in endBound.
    rewrite firstn_firstn in readingIs.
    replace (Nat.min endLength count) with endLength in readingIs by lia.
    cbn [fst snd].
    split; [intros notRejected; contradiction notRejected; reflexivity |].
    split.
    { (* An end is final: what follows is handed back too. *)
      intros endedValue back isEnded. injection isEnded as sameValue
        sameBack.
      subst endedValue back. split; [| reflexivity].
      rewrite skipn_app. replace (endLength - length textRead) with 0
        by lia.
      reflexivity. }
    split; [left; reflexivity |].
    (* The filling is the whole reading of the text before the end, the
       prefix as long as the picked one. *)
    intros endedValue back isEnded. injection isEnded as sameValue sameBack.
    subst endedValue back.
    exists (firstn endLength textRead).
    split; [symmetry; apply firstn_skipn |].
    unfold textReadOutputs.
    destruct (Nat.lt_ge_cases endLength count) as [shorter | notShorter].
    + (* A shorter prefix doesn't stop the fold yet. *)
      rewrite (shortestAccepted_before _ _ _ _ stoppedAt shorter).
      exact readingIs.
    + (* The stopping prefix itself has ended there. *)
      replace endLength with count in * by lia.
      rewrite (shortestAccepted_self _ _ _ stoppedAt).
      rewrite firstn_firstn, Nat.min_id, stopIs, pickedIs.
      exact readingIs.
Qed.

End TextReadFold.

(** ** The fold read off a lawful fold *)

(** The position of [target] among [lengths], or their number if it is
    not there: the spec's [length (takeWhile (/= target) lengths)]. *)
Fixpoint positionIn (target : nat) (lengths : list nat) : nat :=
  match lengths with
  | [] => 0
  | entry :: laterEntries =>
      if Nat.eqb entry target then 0 else S (positionIn target laterEntries)
  end.

(** An entry's position picks that entry. *)
Lemma positionIn_found (target : nat) (lengths : list nat) :
  In target lengths ->
  nth_error lengths (positionIn target lengths) = Some target.
Proof.
  induction lengths as [| entry laterEntries laterFound];
    intros inLengths; [contradiction inLengths |].
  cbn [positionIn]. destruct (Nat.eqb entry target) eqn:sameEntry.
  - apply Nat.eqb_eq in sameEntry. subst entry. reflexivity.
  - destruct inLengths as [isEntry | inLater].
    + subst entry. rewrite Nat.eqb_refl in sameEntry. discriminate.
    + cbn [nth_error]. exact (laterFound inLater).
Qed.

Section ReadOff.
Context {Character Filling : Type}.

(** The lawful fold the stop is read off. *)
Context (holeFold : FillingFold Character Filling).

(** The stop read off [holeFold] at [text]: the spec's [stopOfFold]. Its
    rejection's reason; or, once it has ended, the position of the text
    before the end among the text's prefixes whose reading is a filling,
    shortest first; otherwise reading on. *)
Definition stopOfFold (text : list Character) : LawfulStop Character :=
  match fillingRejected (foldMore holeFold text) with
  | Some reason => LawfulRejects reason
  | None =>
      match fillingEnded (foldMore holeFold text) with
      | Some (_, handedBack) =>
          LawfulEnds
            (Z.of_nat
               (positionIn (length text - length handedBack)
                  (map snd (fillingsOf (runFold holeFold) text))))
      | None => LawfulReadsOn
      end
  end.

(** Once a lawful fold has ended at a text, the stop read off it picks
    the fold's filling, with the length of the text before its end. *)
Lemma readOff_picks (text : list Character) (value : Filling)
    (back : list Character) :
  Lawful holeFold ->
  fillingEnded (foldMore holeFold text) = Some (value, back) ->
  pickedFilling (runFold holeFold) text
    (Z.of_nat
       (positionIn (length text - length back)
          (map snd (fillingsOf (runFold holeFold) text))))
  = Some (value, length text - length back).
Proof.
  intros lawful endedIs.
  destruct (lawful_byTextRead holeFold lawful text [])
    as (_ & _ & _ & endFilling).
  destruct (endFilling value back endedIs)
    as (beforeEnd & splitIs & beforeIs).
  (* The text before the end has the fold's filling, so it is among the
     text's fillings. *)
  assert (inFillings :
    In (value, length beforeEnd) (fillingsOf (runFold holeFold) text)).
  { apply fillingsOf_in. rewrite splitIs, length_app.
    split; [lia |].
    rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r.
    exact beforeIs. }
  replace (length text - length back) with (length beforeEnd)
    by (rewrite splitIs, length_app; lia).
  pose proof (positionIn_found (length beforeEnd)
    (map snd (fillingsOf (runFold holeFold) text))) as positionIs.
  rewrite nth_error_map in positionIs.
  destruct (nth_error (fillingsOf (runFold holeFold) text)
              (positionIn (length beforeEnd)
                 (map snd (fillingsOf (runFold holeFold) text))))
    as [[pickedValue pickedLength] |] eqn:pickedIs;
    [| discriminate (positionIs
                       (in_map snd _ _ inFillings))].
  injection (positionIs (in_map snd _ _ inFillings)) as sameLength.
  cbn [snd] in sameLength. subst pickedLength.
  (* The position is below the number of fillings, so modulo leaves it. *)
  assert (positionBound :
    positionIn (length beforeEnd)
      (map snd (fillingsOf (runFold holeFold) text))
    < length (fillingsOf (runFold holeFold) text)).
  { apply nth_error_Some. rewrite pickedIs. discriminate. }
  unfold pickedFilling.
  rewrite Z.mod_small by (split; [apply Nat2Z.is_nonneg |];
    apply Nat2Z.inj_lt; exact positionBound).
  rewrite Nat2Z.id, pickedIs.
  (* The picked filling is the whole reading of the text before the
     end, which is the fold's filling. *)
  apply nth_error_In, fillingsOf_in in pickedIs.
  destruct pickedIs as [_ pickedReading].
  rewrite splitIs, firstn_app, firstn_all, Nat.sub_diag, firstn_O,
    app_nil_r in pickedReading.
  unfold runFold in pickedReading.
  rewrite beforeIs in pickedReading. injection pickedReading as sameValue.
  subst pickedValue. reflexivity.
Qed.

(** A prefix stops the fold read off a lawful fold exactly when the fold
    has rejected or ended there. *)
Lemma readOff_stops (prefix : list Character) :
  Lawful holeFold ->
  isStoppingPrefix (runFold holeFold) stopOfFold prefix = true
  <-> fillingRejected (foldMore holeFold prefix) <> None
      \/ fillingEnded (foldMore holeFold prefix) <> None.
Proof.
  intros lawful. unfold isStoppingPrefix, stopOfFold.
  destruct (fillingRejected (foldMore holeFold prefix)) as [reason |];
    [split; [intros _; left; discriminate | reflexivity] |].
  destruct (fillingEnded (foldMore holeFold prefix))
    as [[value back] |] eqn:endedIs.
  - rewrite (readOff_picks prefix value back lawful endedIs).
    split; [intros _; right; discriminate | reflexivity].
  - split; [discriminate |].
    intros [rejected | ended]; contradiction.
Qed.

(** Part 2 of the claim that folds by the text read are every lawful
    fold: a lawful fold, after any pieces, shows what the fold by the
    text read off it shows, whose whole reading is the fold's and whose
    stop is [stopOfFold].

    The hypothesis is needed. [endedFold value (inl reason) []] has
    ended before reading anything, with a reason as its whole reading,
    so it breaks the last fold law. It shows no filling, so the stop read
    off it finds none to pick, and the fold read off it reads on: before
    any text, one has ended and the other has not. *)
Theorem lawfulFold_readOff :
  Lawful holeFold ->
  forall pieces : list (list Character),
    foldOutputs
      (fold_left foldMore pieces (lawfulFoldOf (runFold holeFold) stopOfFold))
    = foldOutputs (fold_left foldMore pieces holeFold).
Proof.
  intros lawful pieces.
  rewrite lawfulFoldOf_reached.
  (* The lawful fold, having read the pieces, shows what it shows having
     read their text at once. *)
  pose proof (lawful pieces []) as lawsAt. cbv zeta in lawsAt.
  destruct lawsAt as (chunking & emptyText & _).
  rewrite <- emptyText, chunking, app_nil_r.
  generalize (concat pieces) as textRead. intros textRead.
  pose proof (lawful_byTextRead holeFold lawful) as byTextRead.
  unfold textReadOutputs.
  destruct (shortestAccepted (isStoppingPrefix (runFold holeFold) stopOfFold)
              textRead) as [count |] eqn:stoppedAt.
  2:{ (* No prefix stops the read-off fold, the text included, so the
         fold has neither rejected nor ended. *)
    pose proof (find_none _ _ stoppedAt (length textRead)) as notStopped.
    cbv beta in notStopped. rewrite firstn_all in notStopped.
    assert (notStopping :
      isStoppingPrefix (runFold holeFold) stopOfFold textRead = false)
      by (apply notStopped, in_seq; lia).
    unfold foldOutputs, runFold.
    destruct (fillingRejected (foldMore holeFold textRead)) as [reason |]
      eqn:rejectedIs.
    { assert (stops :
        isStoppingPrefix (runFold holeFold) stopOfFold textRead = true)
        by (apply readOff_stops; [exact lawful |];
            left; rewrite rejectedIs; discriminate).
      rewrite stops in notStopping. discriminate. }
    destruct (fillingEnded (foldMore holeFold textRead)) as [ended |]
      eqn:endedIs; [| reflexivity].
    assert (stops :
      isStoppingPrefix (runFold holeFold) stopOfFold textRead = true)
      by (apply readOff_stops; [exact lawful |];
          right; rewrite endedIs; discriminate).
    rewrite stops in notStopping. discriminate. }
  destruct (shortestAccepted_found _ _ _ stoppedAt) as [countBound stopsThere].
  apply readOff_stops in stopsThere; [| exact lawful].
  (* The text is the stopping prefix, then the rest. *)
  assert (splitIs : textRead = firstn count textRead ++ skipn count textRead)
    by (symmetry; apply firstn_skipn).
  destruct (byTextRead (firstn count textRead) (skipn count textRead))
    as (rejectionFinal & endFinal & _ & endFilling).
  rewrite <- splitIs in rejectionFinal, endFinal.
  unfold stopOfFold at 1.
  destruct (fillingRejected (foldMore holeFold (firstn count textRead)))
    as [firstReason |] eqn:rejectedThere.
  - (* Rejected at the stopping prefix: rejected at the text, with a
       reason as its whole reading, and not ended. *)
    destruct rejectionFinal as [_ rejectedNow]; [discriminate |].
    destruct (fillingRejected (foldMore holeFold textRead))
      as [reasonNow |] eqn:rejectedIs; [| contradiction rejectedNow;
                                          reflexivity].
    destruct (byTextRead textRead [])
      as (rejectionAtText & _ & neverBoth & _).
    rewrite app_nil_r in rejectionAtText.
    destruct rejectionAtText as [[wholeReason soFarIs] _];
      [rewrite rejectedIs; discriminate |].
    destruct neverBoth as [notRejected | notEnded];
      [rewrite rejectedIs in notRejected; discriminate |].
    unfold stopOfFold. rewrite rejectedIs.
    unfold runFold, foldOutputs. rewrite soFarIs, rejectedIs, notEnded.
    reflexivity.
  - destruct (fillingEnded (foldMore holeFold (firstn count textRead)))
      as [[value back] |] eqn:endedThere.
    2:{ destruct stopsThere as [rejected | ended]; contradiction. }
    (* Ended at the stopping prefix: ended at the text with the same
       filling, handing back the rest, and not rejected. *)
    rewrite (readOff_picks _ value back lawful endedThere).
    destruct (endFinal value back eq_refl) as [endedNow notRejected].
    destruct (endFilling value back eq_refl)
      as (beforeEnd & prefixSplit & _).
    unfold foldOutputs, runFold. rewrite endedNow, notRejected.
    (* What is handed back is the text after the part before the end. *)
    replace (length (firstn count textRead) - length back)
      with (length beforeEnd)
      by (rewrite prefixSplit, length_app; lia).
    replace (skipn (length beforeEnd) textRead)
      with (back ++ skipn count textRead).
    { reflexivity. }
    assert (wholeSplit :
      textRead = beforeEnd ++ (back ++ skipn count textRead))
      by (rewrite app_assoc, <- prefixSplit; exact splitIs).
    transitivity
      (skipn (length beforeEnd)
         (beforeEnd ++ (back ++ skipn count textRead))).
    { rewrite skipn_app, skipn_all, Nat.sub_diag, skipn_O. reflexivity. }
    rewrite <- wholeSplit. reflexivity.
Qed.

End ReadOff.

(** ** Worked examples

    Over [ascii] characters, each also evaluated with the tests'
    [textReadOutputs] for [EveryLawfulFold], or the last with the spec's
    [stopOfFold], with the same expected value. In all but the last, the
    whole reading of a text is the text itself when its length is even,
    and the reason [odd] otherwise. *)

Module TextReadFoldExamples.
Import Ascii String.
Import FoldExamples.

(** The whole reading of the examples: the text when its length is
    even, and the reason [odd] otherwise. *)
Definition evenReading (text : list ascii) : list ascii + list ascii :=
  if Nat.even (List.length text) then inr text else inl (textOf "odd").

(** A stop that rejects with [first] at [ab], and with [later] at
    [abc]. *)
Definition twoRejections (text : list ascii) : LawfulStop ascii :=
  if list_eq_dec ascii_dec text (textOf "ab")
  then LawfulRejects (textOf "first")
  else if list_eq_dec ascii_dec text (textOf "abc")
  then LawfulRejects (textOf "later")
  else LawfulReadsOn.

(** At [abc], the fold rejects with the text's own reason, and shows
    the reading's reason; at [abcd], whose stop reads on, it rejects with
    the first reason, and shows it in place of the filling [abcd]. *)
Example rejection_reason_changes :
  (textReadOutputs evenReading twoRejections (textOf "abc"),
   textReadOutputs evenReading twoRejections (textOf "abcd"))
  = ((inl (textOf "odd"), Some (textOf "later"), None),
     (inl (textOf "first"), Some (textOf "first"), None)).
Proof. reflexivity. Qed.

(** A stop that ends at [position] at [abcd], and reads on elsewhere. *)
Definition endAtAbcd (position : Z) (text : list ascii) : LawfulStop ascii :=
  if list_eq_dec ascii_dec text (textOf "abcd")
  then LawfulEnds position
  else LawfulReadsOn.

(** The prefixes of [abcd] whose reading is a filling are the empty
    one, [ab] and [abcd]. Position -1 is 2 modulo 3: the fold ends at
    [abcd], and having read [abcdef] it hands back [ef]. *)
Example end_position_negative :
  textReadOutputs evenReading (endAtAbcd (-1)) (textOf "abcdef")
  = (inr (textOf "abcdef"), None, Some (textOf "abcd", textOf "ef")).
Proof. reflexivity. Qed.

(** Position 4 is 1 modulo 3: the fold ends at [ab], handing back
    [cd]. *)
Example end_position_wraps :
  textReadOutputs evenReading (endAtAbcd 4) (textOf "abcd")
  = (inr (textOf "abcd"), None, Some (textOf "ab", textOf "cd")).
Proof. reflexivity. Qed.

(** With every reading a reason, an end has no filling to pick, so a
    stop that ends everywhere never stops the fold. *)
Example end_without_fillings_reads_on :
  textReadOutputs (fun _ : list ascii => @inl _ (list ascii) (textOf "none"))
    (fun _ : list ascii => LawfulEnds 0) (textOf "abc")
  = (inl (textOf "none"), None, None).
Proof. reflexivity. Qed.

(** The delimited fold that ends at a dot, with nothing forbidden. *)
Definition dotFold : FillingFold ascii (list ascii) :=
  delimitedFold pastDelimiterReason (fun _ => None) (textOf ".").

(** The stop read off the delimited fold reads on at [ab]; at [ab.c], the
    fold has ended at [ab], the third of the prefixes [ab.c]'s fillings
    come from (the empty one, [a] and [ab]), so the stop ends at
    position 2. *)
Example stop_read_off_delimited_fold :
  (stopOfFold dotFold (textOf "ab"), stopOfFold dotFold (textOf "ab.c"))
  = (LawfulReadsOn, LawfulEnds 2).
Proof. reflexivity. Qed.

End TextReadFoldExamples.
