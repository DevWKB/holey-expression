(** * Folds by the text read

    A fold whose outputs are functions of all the text it has read, and
    the tests' random lawful folds, which are such folds, in each family:
    a translation of [foldByTextRead], [LawfulStop], [TextReadFamily],
    [textReadOutputs], [textReadFoldOf], [lawfulFoldOf], [keepingFoldOf]
    and [heldFoldOf] of [Test.Helpers], and of [stopOfFold] of
    [FillingFoldsSpec].

    A fold by the text read is lawful exactly when its outputs keep the
    last four fold laws as functions of the text read: chunking and the
    empty text come free. A random lawful fold, given by a whole reading
    and a stop, is lawful; and every lawful fold shows what the random
    lawful fold read off it shows, after any pieces. So the random lawful
    folds are every lawful fold. The same holds of the folds that keep
    their fillings, and of those that hold them. The keeping fold, given
    by a whole reading and a stop, is lawful and keeps its fillings, and
    every lawful fold that keeps its fillings shows what the keeping
    fold read off it shows. Likewise for the held fold, the keeping fold
    over the held reading, and the folds that hold their fillings.

    The shapes differ from the tests' in five places:
    - the tests' family [FillingsHeld] is not a family here: the held
      fold is the keeping fold over a reading of its own,
      [heldReading], as the metatheory defines it, where the tests
      change the reading shown inside their walk;
    - [asReason] and [asFilling], which make a filling a reason and a
      reason a filling, are any functions, where the tests take a
      filling's text as its reason and a reason's text as its filling;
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

(** [holeFold]'s outputs are functions of the text it has read: after
    any pieces, they are [soFarOf], [rejectedOf] and [endedOf] of the
    pieces' joined text. *)
Definition OutputsByTextRead (holeFold : FillingFold Character Filling)
    (soFarOf : list Character -> list Character + Filling)
    (rejectedOf : list Character -> option (list Character))
    (endedOf : list Character -> option (Filling * list Character)) : Prop :=
  forall pieces : list (list Character),
    foldOutputs (fold_left foldMore pieces holeFold)
    = (soFarOf (concat pieces), rejectedOf (concat pieces),
       endedOf (concat pieces)).

(** A fold whose outputs are functions of the text it has read shows,
    after any pieces and then more text, those functions of the pieces'
    text and the more text. *)
Lemma outputsByTextRead_more (holeFold : FillingFold Character Filling)
    (soFarOf : list Character -> list Character + Filling)
    (rejectedOf : list Character -> option (list Character))
    (endedOf : list Character -> option (Filling * list Character)) :
  OutputsByTextRead holeFold soFarOf rejectedOf endedOf ->
  forall (pieces : list (list Character)) (more : list Character),
    fillingSoFar (foldMore (fold_left foldMore pieces holeFold) more)
      = soFarOf (concat pieces ++ more)
    /\ fillingRejected (foldMore (fold_left foldMore pieces holeFold) more)
      = rejectedOf (concat pieces ++ more)
    /\ fillingEnded (foldMore (fold_left foldMore pieces holeFold) more)
      = endedOf (concat pieces ++ more).
Proof.
  intros byTextRead pieces more.
  pose proof (byTextRead (pieces ++ [more])) as outputsAfter.
  rewrite fold_left_app, concat_app in outputsAfter.
  cbn [fold_left concat] in outputsAfter. rewrite app_nil_r in outputsAfter.
  unfold foldOutputs in outputsAfter.
  injection outputsAfter as soFarIs rejectedIs endedIs.
  split; [exact soFarIs |]. split; [exact rejectedIs | exact endedIs].
Qed.

(** A fold whose outputs are functions of the text it has read is lawful
    exactly when those functions keep the last four fold laws. The first
    two laws, chunking and the empty text, hold of every such fold. *)
Theorem lawful_byOutputs (holeFold : FillingFold Character Filling)
    (soFarOf : list Character -> list Character + Filling)
    (rejectedOf : list Character -> option (list Character))
    (endedOf : list Character -> option (Filling * list Character)) :
  OutputsByTextRead holeFold soFarOf rejectedOf endedOf ->
  Lawful holeFold <-> LawfulByTextRead soFarOf rejectedOf endedOf.
Proof.
  intros byTextRead.
  (* The outputs after the pieces, and after more text: the functions
     of the text read. *)
  pose proof (byTextRead) as outputsAt.
  pose proof (outputsByTextRead_more holeFold soFarOf rejectedOf endedOf
    byTextRead) as outputsMore.
  split.
  - intros lawful textRead more.
    pose proof (lawful [textRead] more) as lawsAt. cbv zeta in lawsAt.
    destruct (outputsMore [] textRead) as (soFarIs & rejectedIs & endedIs).
    destruct (outputsMore [textRead] more)
      as (soFarMore & rejectedMore & endedMore).
    cbn [fold_left concat app] in *. rewrite app_nil_r in *.
    unfold runFold in lawsAt.
    (* Under the laws' binders, so [setoid_rewrite]. *)
    setoid_rewrite soFarIs in lawsAt; setoid_rewrite rejectedIs in lawsAt;
      setoid_rewrite endedIs in lawsAt;
      setoid_rewrite rejectedMore in lawsAt;
      setoid_rewrite endedMore in lawsAt.
    destruct lawsAt as (_ & _ & rejectionFinal & endFinal & neverBoth
      & endFilling).
    split; [exact rejectionFinal |].
    split; [exact endFinal |].
    split; [exact neverBoth |].
    intros value back endedAt.
    destruct (endFilling value back endedAt)
      as (beforeEnd & textSplit & beforeEndFilling).
    exists beforeEnd. split; [exact textSplit |].
    destruct (outputsMore [] beforeEnd) as (soFarBefore & _ & _).
    cbn [fold_left concat app] in soFarBefore.
    rewrite <- soFarBefore. exact beforeEndFilling.
  - intros lawfulByText pieces more. cbv zeta.
    unfold runFold, foldOutputs.
    destruct (outputsMore pieces more)
      as (soFarMore & rejectedMore & endedMore).
    destruct (outputsMore [] (concat pieces ++ more))
      as (soFarWhole & rejectedWhole & endedWhole).
    destruct (outputsMore pieces [])
      as (soFarEmpty & rejectedEmpty & endedEmpty).
    pose proof (outputsAt pieces) as outputsReached.
    unfold foldOutputs in outputsReached.
    injection outputsReached as soFarReached rejectedReached endedReached.
    cbn [fold_left concat app] in soFarWhole, rejectedWhole, endedWhole.
    rewrite app_nil_r in soFarEmpty, rejectedEmpty, endedEmpty.
    (* Under the laws' binders, so [setoid_rewrite]. *)
    setoid_rewrite soFarMore; setoid_rewrite rejectedMore;
      setoid_rewrite endedMore; setoid_rewrite soFarWhole;
      setoid_rewrite rejectedWhole; setoid_rewrite endedWhole;
      setoid_rewrite soFarEmpty; setoid_rewrite rejectedEmpty;
      setoid_rewrite endedEmpty; setoid_rewrite soFarReached;
      setoid_rewrite rejectedReached; setoid_rewrite endedReached.
    destruct (lawfulByText (concat pieces) more)
      as (rejectionFinal & endFinal & neverBoth & endFilling).
    split; [reflexivity |].
    split; [reflexivity |].
    split; [exact rejectionFinal |].
    split; [exact endFinal |].
    split; [exact neverBoth |].
    intros value back endedAt.
    destruct (endFilling value back endedAt)
      as (beforeEnd & textSplit & beforeEndFilling).
    exists beforeEnd. split; [exact textSplit |].
    destruct (outputsMore [] beforeEnd) as (soFarBefore & _ & _).
    cbn [fold_left concat app] in soFarBefore.
    rewrite soFarBefore. exact beforeEndFilling.
Qed.

(** [lawful_byOutputs] with the three functions given as one: a fold that
    shows [outputsAt] of the text read, after any pieces, is lawful
    exactly when [outputsAt] keeps the last four fold laws. *)
Theorem lawful_byOutputsAt (holeFold : FillingFold Character Filling)
    (outputsAt : list Character
      -> (list Character + Filling) * option (list Character)
         * option (Filling * list Character)) :
  (forall pieces : list (list Character),
     foldOutputs (fold_left foldMore pieces holeFold)
     = outputsAt (concat pieces)) ->
  Lawful holeFold
  <-> LawfulByTextRead (fun text => fst (fst (outputsAt text)))
        (fun text => snd (fst (outputsAt text)))
        (fun text => snd (outputsAt text)).
Proof.
  intros reachedShows. apply lawful_byOutputs. intros pieces.
  rewrite reachedShows.
  destruct (outputsAt (concat pieces)) as [[soFar rejected] ended].
  reflexivity.
Qed.

(** A fold shows [outputsAt] of the text read, after any pieces, when an
    invariant [Represents] holds of it before any piece, is kept by
    reading a chunk, and gives those outputs. [Represents pieces reached]
    says that [reached] is a fold reached by reading [pieces]. *)
Theorem outputs_byInvariant (holeFold : FillingFold Character Filling)
    (Represents : list (list Character) -> FillingFold Character Filling
      -> Prop)
    (outputsAt : list Character
      -> (list Character + Filling) * option (list Character)
         * option (Filling * list Character)) :
  Represents [] holeFold ->
  (forall (pieces : list (list Character))
      (reached : FillingFold Character Filling) (chunk : list Character),
     Represents pieces reached ->
     Represents (pieces ++ [chunk]) (foldMore reached chunk)) ->
  (forall (pieces : list (list Character))
      (reached : FillingFold Character Filling),
     Represents pieces reached ->
     foldOutputs reached = outputsAt (concat pieces)) ->
  forall pieces : list (list Character),
    foldOutputs (fold_left foldMore pieces holeFold)
    = outputsAt (concat pieces).
Proof.
  intros startHolds stepHolds givesOutputs pieces. apply givesOutputs.
  induction pieces as [| chunk pieces reachedHolds] using rev_ind;
    [exact startHolds |].
  rewrite fold_left_app. exact (stepHolds _ _ chunk reachedHolds).
Qed.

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
  apply lawful_byOutputs. intros pieces.
  rewrite foldByTextRead_reached. reflexivity.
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

(** Which folds by the text read: the tests' [TextReadFamily]. Every
    lawful fold; or only those that keep their fillings, which show a
    filling read past their end as a reason, by [asReason]. [Character]
    and [Filling] are the types of the characters and the fillings. *)
Inductive TextReadFamily (Character Filling : Type) : Type :=
(** The stop as given: every lawful fold. *)
| EveryLawfulFold
(** Once a prefix makes a filling, a stop ends at the longest such
    prefix, and a filling read past that end is shown as a reason. *)
| FillingsKept (asReason : Filling -> list Character).
Arguments EveryLawfulFold {Character Filling}.
Arguments FillingsKept {Character Filling}.

Section TextReadFold.
Context {Character Filling : Type}.

(** The family of the fold by the text read. *)
Context (family : TextReadFamily Character Filling).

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

(** How the family stops at [prefix], the shortest prefix that stops
    the fold. A family that keeps its fillings ends at the longest
    filling of the prefix's prefixes, the one at position -1, when there
    is one; otherwise it stops as [stopOf] says. *)
Definition familyStop (prefix : list Character) : LawfulStop Character :=
  match family, fillingsOf prefix with
  | FillingsKept _, _ :: _ => LawfulEnds (-1)
  | _, _ => stopOf prefix
  end.

(** The whole reading shown having read past an end, handing back
    [handedBack]: for a family that keeps its fillings, a filling read
    past the end is a reason, by [asReason]; otherwise [wholeReading]
    itself. The tests' [shownReading]. *)
Definition shownReading (handedBack : list Character)
    (wholeReading : list Character + Filling) : list Character + Filling :=
  match family, handedBack, wholeReading with
  | FillingsKept asReason, _ :: _, inr value => inl (asReason value)
  | _, _, _ => wholeReading
  end.

(** What the fold by the text read shows having read [textRead]: the
    tests' [textReadOutputs]. Until the shortest prefix that stops it:
    its whole reading, neither rejected nor ended. If the family's stop
    there ([familyStop]) rejects: rejected, with the text's own reason
    if its stop gives one, and otherwise the prefix's; its whole reading
    is the reading's reason, or the rejection's when the reading is a
    filling. If it ends: ended with the filling it picks, handing back
    the rest of the text, and its whole reading is the text's, as
    [shownReading] shows it. *)
Definition textReadOutputs (textRead : list Character)
  : (list Character + Filling) * option (list Character)
    * option (Filling * list Character) :=
  match shortestAccepted isStoppingPrefix textRead with
  | None => (readingOf textRead, None, None)
  | Some count =>
      match familyStop (firstn count textRead) with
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
              (shownReading (skipn endLength textRead) (readingOf textRead),
               None, Some (value, skipn endLength textRead))
          (* Never reached: a stopping prefix that ends has a filling to
             pick. It reads on, as the tests' walk does. *)
          | None => (readingOf textRead, None, None)
          end
      (* Never reached: a stopping prefix doesn't read on. It reads on,
         as the tests' walk does. *)
      | LawfulReadsOn => (readingOf textRead, None, None)
      end
  end.

(** The fold by the text read of the family: the tests'
    [textReadFoldOf]. *)
Definition textReadFoldOf : FillingFold Character Filling :=
  foldByTextRead (fun textRead => fst (fst (textReadOutputs textRead)))
    (fun textRead => snd (fst (textReadOutputs textRead)))
    (fun textRead => snd (textReadOutputs textRead)) [].

(** Having read [pieces], the fold by the text read shows what
    [textReadOutputs] gives for their text. *)
Lemma textReadFoldOf_reached (pieces : list (list Character)) :
  foldOutputs (fold_left foldMore pieces textReadFoldOf)
  = textReadOutputs (concat pieces).
Proof.
  unfold textReadFoldOf. rewrite foldByTextRead_reached.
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

(** An end has a filling to pick exactly when the prefix's prefixes
    have a filling, at any position. *)
Lemma pickedFilling_some_iff (prefix : list Character) (position : Z) :
  pickedFilling prefix position <> None <-> fillingsOf prefix <> [].
Proof.
  unfold pickedFilling. cbv zeta.
  destruct (fillingsOf prefix) as [| firstFilling laterFillings].
  - rewrite nth_error_nil. split; intros notNone; contradiction notNone;
      reflexivity.
  - split; [intros _; discriminate | intros _].
    apply nth_error_Some.
    (* The position modulo a positive count is below the count. *)
    pose proof (Z.mod_pos_bound position
      (Z.of_nat (length (firstFilling :: laterFillings)))) as positionBound.
    cbn [length] in *. lia.
Qed.

(** The family's stop at a prefix that stops the fold doesn't read on,
    and an end there has a filling to pick. *)
Lemma familyStop_stops (prefix : list Character) :
  isStoppingPrefix prefix = true ->
  (familyStop prefix = LawfulReadsOn -> False)
  /\ (forall position : Z,
        familyStop prefix = LawfulEnds position ->
        pickedFilling prefix position <> None).
Proof.
  intros stops.
  (* The stop as [stopOf] gives it, which the family keeps unless it ends
     at the longest filling. *)
  assert (stopOfStops :
    (stopOf prefix = LawfulReadsOn -> False)
    /\ (forall position : Z,
          stopOf prefix = LawfulEnds position ->
          pickedFilling prefix position <> None)).
  { unfold isStoppingPrefix in stops.
    split; [intros readsOn; rewrite readsOn in stops; discriminate |].
    intros position endsIs. rewrite endsIs in stops.
    destruct (pickedFilling prefix position); [discriminate |].
    discriminate stops. }
  unfold familyStop.
  destruct family as [| asReason]; [exact stopOfStops |].
  destruct (fillingsOf prefix) as [| firstFilling laterFillings]
    eqn:fillingsIs; [exact stopOfStops |].
  split; [discriminate |].
  intros position endsIs. injection endsIs as positionIs. subst position.
  apply pickedFilling_some_iff. rewrite fillingsIs. discriminate.
Qed.

(** With nothing handed back, the whole reading is shown as it is. *)
Lemma shownReading_nil (wholeReading : list Character + Filling) :
  shownReading [] wholeReading = wholeReading.
Proof. unfold shownReading. destruct family; reflexivity. Qed.

(** An entry of the fillings of a prefix of [text] is an entry of
    [text]'s fillings. *)
Lemma fillingsOf_firstn (text : list Character) (count : nat)
    (value : Filling) (prefixLength : nat) :
  In (value, prefixLength) (fillingsOf (firstn count text)) ->
  In (value, prefixLength) (fillingsOf text).
Proof.
  intros inShorter.
  apply fillingsOf_in in inShorter as [lengthBound readingIs].
  rewrite length_firstn in lengthBound. rewrite firstn_firstn in readingIs.
  replace (Nat.min prefixLength count) with prefixLength in readingIs
    by lia.
  apply fillingsOf_in. split; [lia | exact readingIs].
Qed.

(** The filling an end at position -1 picks has the longest prefix:
    every entry of the fillings is at most as long. *)
Lemma pickedFilling_longest (prefix : list Character) (value : Filling)
    (endLength : nat) :
  pickedFilling prefix (-1) = Some (value, endLength) ->
  forall (otherValue : Filling) (otherLength : nat),
    In (otherValue, otherLength) (fillingsOf prefix) ->
    otherLength <= endLength.
Proof.
  intros pickedIs otherValue otherLength inFillings.
  apply fillingsOf_in in inFillings as [otherBound otherReading].
  unfold pickedFilling, fillingsOf in pickedIs. cbv zeta in pickedIs.
  (* The fillings are those of the prefixes shorter than the other
     entry's, then the later ones, the other entry first. *)
  replace (S (length prefix))
    with (otherLength + (S (length prefix) - otherLength)) in pickedIs
    by lia.
  rewrite seq_app, flat_map_app in pickedIs. cbn [Nat.add] in pickedIs.
  set (shorterFillings := flat_map _ (seq 0 otherLength)) in pickedIs.
  set (laterFillings := flat_map _ (seq otherLength _)) in pickedIs.
  (* Every later entry is at least as long as the other one. *)
  assert (laterLonger : forall (entryValue : Filling) (entryLength : nat),
    In (entryValue, entryLength) laterFillings -> otherLength <= entryLength).
  { intros entryValue entryLength inLater. unfold laterFillings in inLater.
    apply in_flat_map in inLater as (count & inSeq & inEntry).
    apply in_seq in inSeq.
    destruct (readingOf (firstn count prefix)); [contradiction inEntry |].
    destruct inEntry as [sameEntry | []].
    injection sameEntry as _ sameLength. lia. }
  (* The other entry is a later one, so there are later ones. *)
  assert (laterSome : 0 < length laterFillings).
  { assert (inLater : In (otherValue, otherLength) laterFillings).
    { unfold laterFillings. apply in_flat_map. exists otherLength.
      split; [apply in_seq; lia |].
      rewrite otherReading. left. reflexivity. }
    destruct (length laterFillings) eqn:lengthIs; [| lia].
    apply length_zero_iff_nil in lengthIs. rewrite lengthIs in inLater.
    contradiction inLater. }
  (* -1 modulo the number of entries is the last one, a later entry. *)
  rewrite length_app in pickedIs.
  rewrite <- (Z.mod_unique (-1)
    (Z.of_nat (length shorterFillings + length laterFillings)) (-1)
    (Z.of_nat (length shorterFillings + length laterFillings) - 1))
    in pickedIs by lia.
  replace (Z.to_nat
             (Z.of_nat (length shorterFillings + length laterFillings) - 1))
    with (length shorterFillings + (length laterFillings - 1)) in pickedIs
    by lia.
  rewrite nth_error_app2 in pickedIs by lia.
  replace (length shorterFillings + (length laterFillings - 1)
           - length shorterFillings)
    with (length laterFillings - 1) in pickedIs by lia.
  apply nth_error_In in pickedIs. exact (laterLonger _ _ pickedIs).
Qed.

(** An end at position -1 picks the longest prefix of [prefix] whose
    reading is a filling: the one with that filling, no longer prefix of
    [prefix] having a filling. *)
Lemma pickedFilling_longest_iff (prefix : list Character) (value : Filling)
    (endLength : nat) :
  pickedFilling prefix (-1) = Some (value, endLength)
  <-> endLength <= length prefix
      /\ readingOf (firstn endLength prefix) = inr value
      /\ forall longer : nat,
           endLength < longer -> longer <= length prefix ->
           isFilling (readingOf (firstn longer prefix)) = false.
Proof.
  split.
  - intros pickedIs.
    pose proof (proj1 (fillingsOf_in _ _ _)
      (pickedFilling_in _ _ _ _ pickedIs)) as [endBound readingIs].
    split; [exact endBound |]. split; [exact readingIs |].
    intros longer longerAfter longerBound.
    destruct (readingOf (firstn longer prefix)) as [reason | longerValue]
      eqn:longerReading; [reflexivity |].
    (* A longer prefix with a filling would be picked over the end. *)
    assert (longerIn : In (longerValue, longer) (fillingsOf prefix))
      by (apply fillingsOf_in;
          split; [exact longerBound | exact longerReading]).
    pose proof (pickedFilling_longest _ _ _ pickedIs _ _ longerIn). lia.
  - intros (endBound & readingIs & noLonger).
    assert (endIn : In (value, endLength) (fillingsOf prefix))
      by (apply fillingsOf_in; split; [exact endBound | exact readingIs]).
    destruct (pickedFilling prefix (-1)) as [[pickedValue pickedLength] |]
      eqn:pickedIs.
    + pose proof (pickedFilling_longest _ _ _ pickedIs _ _ endIn)
        as notShorter.
      pose proof (proj1 (fillingsOf_in _ _ _)
        (pickedFilling_in _ _ _ _ pickedIs))
        as [pickedBound pickedReading].
      destruct (Nat.eq_dec pickedLength endLength) as [sameLength | longer].
      * subst pickedLength. rewrite readingIs in pickedReading.
        injection pickedReading as sameValue. subst pickedValue.
        reflexivity.
      * (* The picked prefix is longer, and has a filling. *)
        pose proof (noLonger pickedLength ltac:(lia) pickedBound)
          as notFilling.
        rewrite pickedReading in notFilling. discriminate notFilling.
    + (* The end's entry makes the fillings non-empty, so an end picks
         one. *)
      exfalso. apply (proj2 (pickedFilling_some_iff prefix (-1))).
      * intros noFillings. rewrite noFillings in endIn. exact endIn.
      * exact pickedIs.
Qed.

(** An end at position -1 picks nothing exactly when no prefix of
    [prefix] has a filling. *)
Lemma pickedFilling_none_iff (prefix : list Character) :
  pickedFilling prefix (-1) = None
  <-> forall count : nat,
        count <= length prefix ->
        isFilling (readingOf (firstn count prefix)) = false.
Proof.
  split.
  - intros noneIs count countBound.
    destruct (readingOf (firstn count prefix)) as [reason | value]
      eqn:readingIs; [reflexivity |].
    exfalso. apply (proj2 (pickedFilling_some_iff prefix (-1))).
    + intros noFillings.
      assert (countIn : In (value, count) (fillingsOf prefix))
        by (apply fillingsOf_in; split; [exact countBound | exact readingIs]).
      rewrite noFillings in countIn. exact countIn.
    + exact noneIs.
  - intros noFilling.
    destruct (pickedFilling prefix (-1)) as [[value endLength] |]
      eqn:pickedIs; [| reflexivity].
    apply pickedFilling_in, fillingsOf_in in pickedIs.
    destruct pickedIs as [endBound readingIs].
    pose proof (noFilling endLength endBound) as notFilling.
    rewrite readingIs in notFilling. discriminate notFilling.
Qed.

(** Reading one more character: an end at position -1 picks the longer
    text itself when its reading is a filling, and what it picked before
    otherwise. *)
Lemma pickedFilling_snoc (prefix : list Character) (character : Character) :
  pickedFilling (prefix ++ [character]) (-1)
  = match readingOf (prefix ++ [character]) with
    | inr value => Some (value, S (length prefix))
    | inl _ => pickedFilling prefix (-1)
    end.
Proof.
  (* The prefixes of the longer text no longer than [prefix] are those
     of [prefix]. *)
  assert (shorterPrefixes : forall count : nat,
            count <= length prefix ->
            firstn count (prefix ++ [character]) = firstn count prefix).
  { intros count countBound. rewrite firstn_app.
    replace (count - length prefix) with 0 by lia. apply app_nil_r. }
  (* The longer text is its own longest prefix. *)
  assert (wholeIs : firstn (S (length prefix)) (prefix ++ [character])
                    = prefix ++ [character]).
  { apply firstn_all2. rewrite length_app. cbn [length]. lia. }
  destruct (readingOf (prefix ++ [character])) as [reason | value]
    eqn:longerReading.
  - destruct (pickedFilling prefix (-1)) as [[value endLength] |]
      eqn:pickedIs.
    + apply pickedFilling_longest_iff in pickedIs.
      destruct pickedIs as (endBound & readingIs & noLonger).
      apply pickedFilling_longest_iff.
      rewrite length_app. cbn [length].
      split; [lia |].
      split; [rewrite shorterPrefixes by lia; exact readingIs |].
      intros longer longerAfter longerBound.
      destruct (Nat.eq_dec longer (S (length prefix))) as [isWhole | notWhole].
      * subst longer. rewrite wholeIs, longerReading. reflexivity.
      * rewrite shorterPrefixes by lia. apply noLonger; lia.
    + pose proof (proj1 (pickedFilling_none_iff prefix) pickedIs) as noFilling.
      apply (proj2 (pickedFilling_none_iff (prefix ++ [character]))).
      rewrite length_app. cbn [length].
      intros count countBound.
      destruct (Nat.eq_dec count (S (length prefix))) as [isWhole | notWhole].
      * subst count. rewrite wholeIs, longerReading. reflexivity.
      * rewrite shorterPrefixes by lia. apply noFilling; lia.
  - apply pickedFilling_longest_iff.
    rewrite length_app. cbn [length].
    split; [lia |].
    split; [rewrite wholeIs; exact longerReading |].
    intros longer longerAfter longerBound. lia.
Qed.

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
    fold, and the lawfulness in part 1 of the claim for those that keep
    their fillings: for every family, whole reading and stop, the fold
    by the text read is lawful. *)
Theorem textReadFoldOf_lawful : Lawful textReadFoldOf.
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
  destruct (familyStop_stops _ stopsThere) as [notReadsOn endsPick].
  destruct (familyStop (firstn count textRead)) as [| firstReason | position]
    eqn:stopIs; [contradiction (notReadsOn eq_refl) | |].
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
  - pose proof (endsPick position eq_refl) as hasPick.
    destruct (pickedFilling (firstn count textRead) position)
      as [[value endLength] |] eqn:pickedIs;
      [| contradiction hasPick; reflexivity].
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
      rewrite skipn_all2 by (rewrite length_firstn; lia).
      cbn [fst]. rewrite shownReading_nil. exact readingIs.
Qed.

End TextReadFold.

(** The fold by the text read of every lawful fold: the tests'
    [lawfulFoldOf]. *)
Definition lawfulFoldOf {Character Filling : Type}
    (readingOf : list Character -> list Character + Filling)
    (stopOf : list Character -> LawfulStop Character)
  : FillingFold Character Filling :=
  textReadFoldOf EveryLawfulFold readingOf stopOf.

(** The fold by the text read that keeps its fillings, showing a filling
    read past its end as a reason by [asReason]: the tests'
    [keepingFoldOf]. *)
Definition keepingFoldOf {Character Filling : Type}
    (asReason : Filling -> list Character)
    (readingOf : list Character -> list Character + Filling)
    (stopOf : list Character -> LawfulStop Character)
  : FillingFold Character Filling :=
  textReadFoldOf (FillingsKept asReason) readingOf stopOf.

(** Readings and stops that agree at every text give the same outputs
    at every text, for every family. *)
Lemma textReadOutputs_ext {Character Filling : Type}
    (family : TextReadFamily Character Filling)
    (readingOf sameReadingOf : list Character -> list Character + Filling)
    (stopOf sameStopOf : list Character -> LawfulStop Character) :
  (forall text : list Character, readingOf text = sameReadingOf text) ->
  (forall text : list Character, stopOf text = sameStopOf text) ->
  forall textRead : list Character,
    textReadOutputs family readingOf stopOf textRead
    = textReadOutputs family sameReadingOf sameStopOf textRead.
Proof.
  intros sameReading sameStop textRead.
  (* The fillings, the ends picked, the stopping prefixes and the
     family's stops agree at every text. *)
  assert (sameFillings : forall text : list Character,
    fillingsOf readingOf text = fillingsOf sameReadingOf text).
  { intros text. unfold fillingsOf. apply flat_map_ext. intros count.
    rewrite sameReading. reflexivity. }
  assert (samePicked : forall (prefix : list Character) (position : Z),
    pickedFilling readingOf prefix position
    = pickedFilling sameReadingOf prefix position).
  { intros prefix position. unfold pickedFilling.
    rewrite sameFillings. reflexivity. }
  assert (sameStopping : forall prefix : list Character,
    isStoppingPrefix readingOf stopOf prefix
    = isStoppingPrefix sameReadingOf sameStopOf prefix).
  { intros prefix. unfold isStoppingPrefix. rewrite sameStop.
    destruct (sameStopOf prefix) as [| reason | position];
      [reflexivity | reflexivity |].
    rewrite samePicked. reflexivity. }
  assert (sameFamilyStop : forall prefix : list Character,
    familyStop family readingOf stopOf prefix
    = familyStop family sameReadingOf sameStopOf prefix).
  { intros prefix. unfold familyStop. rewrite sameFillings, sameStop.
    reflexivity. }
  unfold textReadOutputs. rewrite (shortestAccepted_ext _ _ sameStopping).
  destruct (shortestAccepted (isStoppingPrefix sameReadingOf sameStopOf)
              textRead) as [count |]; [| rewrite sameReading; reflexivity].
  rewrite sameFamilyStop.
  destruct (familyStop family sameReadingOf sameStopOf (firstn count textRead))
    as [| firstReason | position];
    [rewrite sameReading; reflexivity | rewrite sameStop, sameReading;
                                        reflexivity |].
  rewrite samePicked.
  destruct (pickedFilling sameReadingOf (firstn count textRead) position)
    as [[value endLength] |]; rewrite sameReading; reflexivity.
Qed.

Section KeepingFold.
Context {Character Filling : Type}.

(** How the keeping fold shows a filling read past its end as a
    reason. *)
Context (asReason : Filling -> list Character).

(** The whole reading and the stop of the keeping fold. *)
Context (readingOf : list Character -> list Character + Filling)
  (stopOf : list Character -> LawfulStop Character).

(** Part 1 of the claim for the folds by the text read that keep their
    fillings: for every whole reading and every stop, the keeping fold
    keeps its fillings. It is lawful by [textReadFoldOf_lawful]. *)
Theorem keepingFoldOf_keepsFillings :
  KeepsFillings (keepingFoldOf asReason readingOf stopOf).
Proof.
  unfold KeepsFillings, runFold, keepingFoldOf, textReadFoldOf.
  intros text more [value runIs].
  rewrite foldByTextRead_more in *.
  cbn [app fillingSoFar fillingRejected fillingEnded foldByTextRead] in *.
  unfold textReadOutputs in *.
  destruct (shortestAccepted (isStoppingPrefix readingOf stopOf) text)
    as [count |] eqn:stoppedAt.
  - (* A prefix of the text stops the fold. Showing a filling, it has
       ended at the text itself, and stays ended there. *)
    destruct (shortestAccepted_found _ _ _ stoppedAt)
      as [countBound stopsThere].
    destruct (stoppingPrefix_extends _ _ text more count stoppedAt)
      as [stoppedLater samePrefix].
    rewrite stoppedLater, samePrefix.
    destruct (familyStop_stops (FillingsKept asReason) readingOf stopOf _
                stopsThere) as [notReadsOn endsPick].
    destruct (familyStop (FillingsKept asReason) readingOf stopOf
                (firstn count text)) as [| firstReason | position]
      eqn:stopIs; [contradiction (notReadsOn eq_refl) | |].
    + (* Rejected, its whole reading is a reason. *)
      cbv zeta in runIs. cbn [fst] in runIs.
      destruct (readingOf text); discriminate runIs.
    + pose proof (endsPick position eq_refl) as hasPick.
      destruct (pickedFilling readingOf (firstn count text) position)
        as [[endValue endLength] |] eqn:pickedIs;
        [| contradiction hasPick; reflexivity].
      cbn [fst snd] in *.
      pose proof (pickedFilling_in _ _ _ _ _ pickedIs) as inFillings.
      apply fillingsOf_in in inFillings as [endBound _].
      rewrite length_firstn in endBound.
      (* Nothing is handed back at the text: a filling read past the end
         would be shown as a reason. *)
      assert (endsAtText : skipn endLength text = []).
      { destruct (skipn endLength text) as [| handedFirst handedLater];
          [reflexivity |].
        unfold shownReading in runIs.
        destruct (readingOf text); discriminate runIs. }
      pose proof (length_skipn endLength text) as handedLength.
      rewrite endsAtText in handedLength. cbn [length] in handedLength.
      split; [reflexivity |].
      intros endedValue back endedIs. injection endedIs as _ backIs.
      subst back. exists [].
      rewrite skipn_app, endsAtText.
      replace (endLength - length text) with 0 by lia.
      reflexivity.
  - (* No prefix of the text stops the fold: its reading is a filling. *)
    cbn [fst] in runIs.
    destruct (shortestAccepted (isStoppingPrefix readingOf stopOf)
                (text ++ more)) as [count |] eqn:stoppedLater;
      [| cbn [fst snd]; split;
         [reflexivity | intros endedValue back endedIs; discriminate endedIs]].
    destruct (shortestAccepted_found _ _ _ stoppedLater)
      as [countBound stopsThere].
    (* The stopping prefix is longer than the text. *)
    assert (longer : length text < count).
    { apply Nat.nle_gt. intros notLonger.
      unfold shortestAccepted in stoppedAt.
      pose proof (find_none _ _ stoppedAt count) as notStopping.
      cbv beta in notStopping.
      rewrite firstn_app in stopsThere.
      replace (count - length text) with 0 in stopsThere by lia.
      rewrite firstn_O, app_nil_r in stopsThere.
      rewrite notStopping in stopsThere; [discriminate | apply in_seq; lia]. }
    (* So the text's filling is among the stopping prefix's, and the
       family ends at the longest. *)
    assert (inFillings : In (value, length text)
      (fillingsOf readingOf (firstn count (text ++ more)))).
    { apply fillingsOf_in. rewrite length_firstn, length_app.
      split; [lia |].
      rewrite firstn_firstn.
      replace (Nat.min (length text) count) with (length text) by lia.
      rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r.
      exact runIs. }
    assert (stopIs : familyStop (FillingsKept asReason) readingOf stopOf
      (firstn count (text ++ more)) = LawfulEnds (-1)).
    { unfold familyStop.
      destruct (fillingsOf readingOf (firstn count (text ++ more)));
        [contradiction inFillings | reflexivity]. }
    assert (hasPick : pickedFilling readingOf (firstn count (text ++ more))
                        (-1) <> None).
    { apply pickedFilling_some_iff. intros noFillings.
      rewrite noFillings in inFillings. contradiction inFillings. }
    rewrite stopIs.
    destruct (pickedFilling readingOf (firstn count (text ++ more)) (-1))
      as [[endValue endLength] |] eqn:pickedIs;
      [| contradiction hasPick; reflexivity].
    cbn [fst snd]. split; [reflexivity |].
    intros endedValue back endedIs. injection endedIs as _ backIs.
    subst back.
    pose proof (pickedFilling_longest _ _ _ _ pickedIs _ _ inFillings)
      as endLonger.
    (* The end is at the text or later, so what it hands back ends the
       more text. *)
    exists (firstn (endLength - length text) more).
    rewrite skipn_app, (@skipn_all2 _ endLength text) by lia.
    cbn [app]. symmetry. apply firstn_skipn.
Qed.

End KeepingFold.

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
  unfold lawfulFoldOf. rewrite textReadFoldOf_reached.
  (* The lawful fold, having read the pieces, shows what it shows having
     read their text at once. *)
  pose proof (lawful pieces []) as lawsAt. cbv zeta in lawsAt.
  destruct lawsAt as (chunking & emptyText & _).
  rewrite <- emptyText, chunking, app_nil_r.
  generalize (concat pieces) as textRead. intros textRead.
  pose proof (lawful_byTextRead holeFold lawful) as byTextRead.
  (* For every lawful fold, the family's stop is the stop, and the whole
     reading is shown as it is. *)
  unfold textReadOutputs. cbn [familyStop shownReading].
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

(** For a lawful fold that keeps its fillings, the fold by the text read
    off it shows the same at every text, whether or not it keeps its
    fillings. Where the two could differ, at a stopping prefix whose
    prefixes have a filling, the fold has not rejected, since it keeps
    its fillings. So it has ended at the longest filling, which both
    pick, and no filling is read past that end. *)
Lemma keptOutputs_readOff (asReason : Filling -> list Character) :
  Lawful holeFold -> KeepsFillings holeFold ->
  forall textRead : list Character,
    textReadOutputs (FillingsKept asReason) (runFold holeFold) stopOfFold
      textRead
    = textReadOutputs EveryLawfulFold (runFold holeFold) stopOfFold textRead.
Proof.
  intros lawful keeps textRead.
  (* The fold read off the lawful fold shows what the lawful fold
     shows. *)
  assert (readOffIs :
    textReadOutputs EveryLawfulFold (runFold holeFold) stopOfFold textRead
    = foldOutputs (foldMore holeFold textRead)).
  { pose proof (lawfulFold_readOff lawful [textRead]) as readOff.
    unfold lawfulFoldOf in readOff. rewrite textReadFoldOf_reached in readOff.
    cbn [fold_left concat] in readOff. rewrite app_nil_r in readOff.
    exact readOff. }
  destruct (shortestAccepted (isStoppingPrefix (runFold holeFold) stopOfFold)
              textRead) as [count |] eqn:stoppedAt.
  2:{ unfold textReadOutputs. rewrite stoppedAt. reflexivity. }
  destruct (fillingsOf (runFold holeFold) (firstn count textRead))
    as [| [someValue someLength] laterFillings] eqn:fillingsIs.
  - (* No filling at the stopping prefix: both stop as the stop does. *)
    assert (sameStop :
      familyStop (FillingsKept asReason) (runFold holeFold) stopOfFold
        (firstn count textRead)
      = familyStop EveryLawfulFold (runFold holeFold) stopOfFold
          (firstn count textRead))
      by (unfold familyStop; rewrite fillingsIs; reflexivity).
    unfold textReadOutputs. rewrite stoppedAt, sameStop.
    destruct (familyStop EveryLawfulFold (runFold holeFold) stopOfFold
                (firstn count textRead)) as [| firstReason | position];
      [reflexivity | reflexivity |].
    (* An end has no filling to pick. *)
    assert (noPick :
      pickedFilling (runFold holeFold) (firstn count textRead) position
      = None).
    { destruct (pickedFilling (runFold holeFold) (firstn count textRead)
                  position) as [picked |] eqn:pickedIs; [| reflexivity].
      exfalso.
      apply (proj1 (pickedFilling_some_iff (runFold holeFold)
                      (firstn count textRead) position));
        [rewrite pickedIs; discriminate | exact fillingsIs]. }
    rewrite noPick. reflexivity.
  - (* A filling at the stopping prefix: the fold, keeping it, is not
       rejected at the text. *)
    assert (inSome : In (someValue, someLength)
      (fillingsOf (runFold holeFold) (firstn count textRead)))
      by (rewrite fillingsIs; left; reflexivity).
    apply fillingsOf_in in inSome as [someBound someReading].
    rewrite length_firstn in someBound.
    rewrite firstn_firstn in someReading.
    replace (Nat.min someLength count) with someLength in someReading
      by lia.
    destruct (keeps (firstn someLength textRead) (skipn someLength textRead)
                (ex_intro _ someValue someReading)) as [notRejected _].
    rewrite firstn_skipn in notRejected.
    destruct (shortestAccepted_found _ _ _ stoppedAt)
      as [countBound stopsThere].
    destruct (familyStop_stops EveryLawfulFold (runFold holeFold) stopOfFold
                _ stopsThere) as [notReadsOn endsPick].
    unfold textReadOutputs in readOffIs |- *. rewrite stoppedAt in *.
    destruct (familyStop EveryLawfulFold (runFold holeFold) stopOfFold
                (firstn count textRead)) as [| firstReason | position]
      eqn:everyStopIs; [contradiction (notReadsOn eq_refl) | |].
    + (* Rejected, which a fold keeping its fillings is not. *)
      exfalso. cbv zeta in readOffIs. unfold foldOutputs in readOffIs.
      injection readOffIs as _ rejectedIs _.
      rewrite <- rejectedIs in notRejected. discriminate notRejected.
    + pose proof (endsPick position eq_refl) as hasPick.
      destruct (pickedFilling (runFold holeFold) (firstn count textRead)
                  position) as [[value endLength] |] eqn:pickedIs;
        [| contradiction hasPick; reflexivity].
      unfold foldOutputs in readOffIs.
      pose proof (f_equal snd readOffIs) as endedIs. cbn [snd] in endedIs.
      pose proof (pickedFilling_in _ _ _ _ _ pickedIs) as inFillings.
      (* The family that keeps its fillings picks the longest filling,
         which is the one the fold ended at. *)
      assert (keptStopIs :
        familyStop (FillingsKept asReason) (runFold holeFold) stopOfFold
          (firstn count textRead) = LawfulEnds (-1))
        by (unfold familyStop; rewrite fillingsIs; reflexivity).
      assert (keptHasPick :
        pickedFilling (runFold holeFold) (firstn count textRead) (-1)
        <> None)
        by (apply pickedFilling_some_iff; rewrite fillingsIs; discriminate).
      destruct (pickedFilling (runFold holeFold) (firstn count textRead) (-1))
        as [[keptValue keptLength] |] eqn:keptPickedIs;
        [| contradiction keptHasPick; reflexivity].
      pose proof (pickedFilling_longest _ _ _ _ keptPickedIs _ _ inFillings)
        as endShorter.
      pose proof (pickedFilling_in _ _ _ _ _ keptPickedIs) as inKept.
      apply fillingsOf_in in inKept as [keptBound keptReading].
      apply fillingsOf_in in inFillings as [endBound endReading].
      rewrite length_firstn in keptBound, endBound.
      rewrite firstn_firstn in keptReading, endReading.
      replace (Nat.min keptLength count) with keptLength in keptReading
        by lia.
      replace (Nat.min endLength count) with endLength in endReading by lia.
      (* Keeping the filling of the kept end's text, the fold hands back
         a suffix of the text after it, so that end is no longer. *)
      destruct (keeps (firstn keptLength textRead)
                  (skipn keptLength textRead)
                  (ex_intro _ keptValue keptReading)) as [_ keptBack].
      rewrite firstn_skipn in keptBack.
      destruct (keptBack value (skipn endLength textRead) (eq_sym endedIs))
        as [beforeEnd suffixIs].
      assert (sameLength : keptLength = endLength).
      { apply (f_equal (@length Character)) in suffixIs.
        rewrite length_app, !length_skipn in suffixIs. lia. }
      subst keptLength.
      rewrite keptReading in endReading. injection endReading as sameValue.
      subst keptValue.
      rewrite keptStopIs, keptPickedIs.
      (* No filling is read past the end: the fold, keeping its fillings,
         would hand back nothing. *)
      cbn [shownReading].
      destruct (runFold holeFold textRead) as [reason | filling] eqn:runIs.
      * unfold shownReading. destruct (skipn endLength textRead); reflexivity.
      * destruct (keeps textRead [] (ex_intro _ filling runIs))
          as [_ fillingBack].
        rewrite app_nil_r in fillingBack.
        destruct (fillingBack value (skipn endLength textRead) (eq_sym endedIs))
          as [beforeNothing nothingIs].
        symmetry in nothingIs. apply app_eq_nil in nothingIs as [_ nothingBack].
        rewrite nothingBack. reflexivity.
Qed.

(** Part 2 of the claim for the folds by the text read that keep their
    fillings: a lawful fold that keeps its fillings, after any pieces,
    shows what the fold by the text read off it that keeps its fillings
    shows, for any [asReason].

    Keeping its fillings is needed. The fold by the text read whose
    whole reading is the text when its length is even, and the reason
    [odd] otherwise, and whose stop rejects at [ab] ([evenReading] and
    [twoRejections] of the examples), is lawful ([textReadFoldOf_lawful])
    but doesn't keep its fillings: the empty text's reading is a
    filling, and at [ab] it rejects. The keeping fold read off it ends
    at the empty prefix there, handing back [ab]. Being lawful is needed
    as in [lawfulFold_readOff]. *)
Theorem keepingFold_readOff (asReason : Filling -> list Character) :
  Lawful holeFold -> KeepsFillings holeFold ->
  forall pieces : list (list Character),
    foldOutputs
      (fold_left foldMore pieces
         (keepingFoldOf asReason (runFold holeFold) stopOfFold))
    = foldOutputs (fold_left foldMore pieces holeFold).
Proof.
  intros lawful keeps pieces.
  rewrite <- (lawfulFold_readOff lawful pieces).
  unfold keepingFoldOf, lawfulFoldOf. rewrite !textReadFoldOf_reached.
  apply keptOutputs_readOff; assumption.
Qed.

End ReadOff.

(** ** Folds by the text read that hold their fillings *)

Section HeldFold.
Context {Character Filling : Type}.

(** How the held fold shows a filling read past its end as a reason, and
    a reason it holds as a filling. *)
Context (asReason : Filling -> list Character)
  (asFilling : list Character -> Filling).

(** The whole reading and the stop that the held fold is made from. *)
Context (readingOf : list Character -> list Character + Filling)
  (stopOf : list Character -> LawfulStop Character).

(** The held reading of [text]: its reason made a filling by
    [asFilling] when a prefix of [text] makes a filling and no prefix of
    [text] stops the fold; otherwise its whole reading. *)
Definition heldReading (text : list Character) : list Character + Filling :=
  match readingOf text with
  | inr value => inr value
  | inl reason =>
      match fillingsOf readingOf text,
            shortestAccepted (isStoppingPrefix readingOf stopOf) text with
      | _ :: _, None => inr (asFilling reason)
      | _, _ => inl reason
      end
  end.

(** The fold by the text read that holds its fillings: the keeping fold
    over the held reading. The tests' [heldFoldOf]. *)
Definition heldFoldOf : FillingFold Character Filling :=
  keepingFoldOf asReason heldReading stopOf.

(** A prefix stops the fold over the held reading exactly when it stops
    the fold over the reading: the held reading's prefixes have a
    filling exactly when the reading's do. *)
Lemma heldReading_stopsAlike (prefix : list Character) :
  isStoppingPrefix heldReading stopOf prefix
  = isStoppingPrefix readingOf stopOf prefix.
Proof.
  assert (sameSome : fillingsOf heldReading prefix <> []
                     <-> fillingsOf readingOf prefix <> []).
  { split; intros notEmpty.
    - (* A held filling's prefix, or a shorter one, makes a filling. *)
      destruct (fillingsOf heldReading prefix)
        as [| [heldValue heldLength] laterHeld] eqn:heldIs;
        [contradiction notEmpty; reflexivity |].
      assert (inHeld : In (heldValue, heldLength)
                         (fillingsOf heldReading prefix))
        by (rewrite heldIs; left; reflexivity).
      apply fillingsOf_in in inHeld as [heldBound heldReadingIs].
      unfold heldReading in heldReadingIs.
      destruct (readingOf (firstn heldLength prefix)) as [reason | value]
        eqn:plainIs.
      + destruct (fillingsOf readingOf (firstn heldLength prefix))
          as [| [plainValue plainLength] laterPlain] eqn:plainFillingsIs;
          [discriminate heldReadingIs |].
        assert (inPlain : In (plainValue, plainLength)
                  (fillingsOf readingOf (firstn heldLength prefix)))
          by (rewrite plainFillingsIs; left; reflexivity).
        apply fillingsOf_firstn in inPlain.
        intros noFillings. rewrite noFillings in inPlain.
        contradiction inPlain.
      + assert (inPlain : In (value, heldLength) (fillingsOf readingOf prefix))
          by (apply fillingsOf_in; split; [lia | exact plainIs]).
        intros noFillings. rewrite noFillings in inPlain.
        contradiction inPlain.
    - (* A filling of the reading is a filling of the held reading. *)
      destruct (fillingsOf readingOf prefix)
        as [| [plainValue plainLength] laterPlain] eqn:plainIs;
        [contradiction notEmpty; reflexivity |].
      assert (inPlain : In (plainValue, plainLength)
                          (fillingsOf readingOf prefix))
        by (rewrite plainIs; left; reflexivity).
      apply fillingsOf_in in inPlain as [plainBound plainReading].
      assert (inHeld : In (plainValue, plainLength)
                         (fillingsOf heldReading prefix)).
      { apply fillingsOf_in. split; [exact plainBound |].
        unfold heldReading. rewrite plainReading. reflexivity. }
      intros noFillings. rewrite noFillings in inHeld.
      contradiction inHeld. }
  unfold isStoppingPrefix.
  destruct (stopOf prefix) as [| reason | position];
    [reflexivity | reflexivity |].
  destruct (pickedFilling heldReading prefix position) eqn:heldPick;
    destruct (pickedFilling readingOf prefix position) eqn:plainPick;
    try reflexivity; exfalso.
  - apply (proj2 (pickedFilling_some_iff readingOf prefix position));
      [| exact plainPick].
    apply sameSome, (pickedFilling_some_iff heldReading prefix position).
    rewrite heldPick. discriminate.
  - apply (proj2 (pickedFilling_some_iff heldReading prefix position));
      [| exact heldPick].
    apply sameSome, (pickedFilling_some_iff readingOf prefix position).
    rewrite plainPick. discriminate.
Qed.

(** Part 1 of the claim for the folds by the text read that hold their
    fillings: for every whole reading and every stop, the held fold
    holds its fillings. It is lawful by [textReadFoldOf_lawful]. *)
Theorem heldFoldOf_holdsFillings : HoldsFillings heldFoldOf.
Proof.
  split; [apply keepingFoldOf_keepsFillings |].
  (* The held reading stops where the reading does. *)
  assert (sameStopping : forall text : list Character,
    shortestAccepted (isStoppingPrefix heldReading stopOf) text
    = shortestAccepted (isStoppingPrefix readingOf stopOf) text)
    by (apply shortestAccepted_ext; apply heldReading_stopsAlike).
  intros text more [value runIs].
  destruct (keepingFoldOf_keepsFillings asReason heldReading stopOf text more
              (ex_intro _ value runIs)) as [notRejected _].
  unfold heldFoldOf, keepingFoldOf, textReadFoldOf, runFold in *.
  rewrite foldByTextRead_more in *.
  cbn [app fillingSoFar fillingRejected fillingEnded foldByTextRead] in *.
  unfold textReadOutputs in *.
  rewrite sameStopping in runIs, notRejected |- *.
  destruct (shortestAccepted (isStoppingPrefix readingOf stopOf)
              (text ++ more)) as [count |] eqn:stoppedLater.
  - (* Stopped, and not rejected: ended. *)
    left.
    destruct (shortestAccepted_found _ _ _ stoppedLater) as [_ stopsThere].
    rewrite <- heldReading_stopsAlike in stopsThere.
    destruct (familyStop_stops (FillingsKept asReason) heldReading stopOf _
                stopsThere) as [notReadsOn endsPick].
    destruct (familyStop (FillingsKept asReason) heldReading stopOf
                (firstn count (text ++ more))) as [| firstReason | position]
      eqn:stopIs; [contradiction (notReadsOn eq_refl) | |].
    + cbv zeta in notRejected. cbn [fst snd] in notRejected.
      discriminate notRejected.
    + pose proof (endsPick position eq_refl) as hasPick.
      destruct (pickedFilling heldReading (firstn count (text ++ more))
                  position) as [[endValue endLength] |];
        [cbn [snd]; discriminate | contradiction hasPick; reflexivity].
  - (* Not stopped: the held reading is a filling. *)
    right. cbn [fst].
    (* No prefix of the text stops it either. *)
    assert (stoppedBefore :
      shortestAccepted (isStoppingPrefix readingOf stopOf) text = None).
    { destruct (shortestAccepted (isStoppingPrefix readingOf stopOf) text)
        as [count |] eqn:stoppedAt; [| reflexivity].
      rewrite (shortestAccepted_extends _ _ more _ stoppedAt)
        in stoppedLater.
      discriminate stoppedLater. }
    rewrite stoppedBefore in runIs. cbn [fst] in runIs.
    (* The text's prefixes make a filling, so the longer text's do. *)
    assert (someFilling : exists (fillingValue : Filling)
                                 (fillingLength : nat),
      In (fillingValue, fillingLength) (fillingsOf readingOf text)).
    { unfold heldReading in runIs.
      destruct (readingOf text) as [reason | plainValue] eqn:plainIs.
      - destruct (fillingsOf readingOf text)
          as [| [fillingValue fillingLength] laterFillings];
          [discriminate runIs |].
        exists fillingValue, fillingLength. left. reflexivity.
      - exists plainValue, (length text). apply fillingsOf_in.
        rewrite firstn_all. split; [lia | exact plainIs]. }
    destruct someFilling as (fillingValue & fillingLength & inText).
    assert (inLonger : In (fillingValue, fillingLength)
                         (fillingsOf readingOf (text ++ more))).
    { apply (fillingsOf_firstn readingOf (text ++ more) (length text)).
      rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r.
      exact inText. }
    unfold heldReading.
    destruct (readingOf (text ++ more)) as [reason | plainValue];
      [| exists plainValue; reflexivity].
    rewrite stoppedLater.
    destruct (fillingsOf readingOf (text ++ more));
      [contradiction inLonger |].
    exists (asFilling reason). reflexivity.
Qed.

End HeldFold.

Section HeldReadOff.
Context {Character Filling : Type}.

(** The lawful fold the held fold is read off. *)
Context (holeFold : FillingFold Character Filling).

(** For a lawful fold that holds its fillings, the held reading of the
    reading and stop read off it is the fold's own reading: where they
    could differ, a prefix has made a filling, so the fold, holding it,
    shows a filling or has ended, and an end stops the fold read off
    it. *)
Lemma heldReading_readOff (asFilling : list Character -> Filling) :
  Lawful holeFold -> HoldsFillings holeFold ->
  forall text : list Character,
    heldReading asFilling (runFold holeFold) (stopOfFold holeFold) text
    = runFold holeFold text.
Proof.
  intros lawful holds text. unfold heldReading.
  destruct (runFold holeFold text) as [reason | value] eqn:runIs;
    [| reflexivity].
  destruct (fillingsOf (runFold holeFold) text)
    as [| [fillingValue fillingLength] laterFillings] eqn:fillingsIs;
    [reflexivity |].
  destruct (shortestAccepted
              (isStoppingPrefix (runFold holeFold) (stopOfFold holeFold))
              text) as [count |] eqn:stoppedAt; [reflexivity |].
  exfalso.
  assert (inFillings : In (fillingValue, fillingLength)
                         (fillingsOf (runFold holeFold) text))
    by (rewrite fillingsIs; left; reflexivity).
  apply fillingsOf_in in inFillings as [fillingBound fillingReading].
  destruct holds as [_ holdsAfter].
  destruct (holdsAfter (firstn fillingLength text) (skipn fillingLength text)
              (ex_intro _ fillingValue fillingReading))
    as [ended | [someValue showsFilling]];
    rewrite firstn_skipn in *.
  - (* Ended at the text: the text stops the fold read off it. *)
    assert (stops :
      isStoppingPrefix (runFold holeFold) (stopOfFold holeFold) text = true)
      by (apply readOff_stops; [exact lawful | right; exact ended]).
    unfold shortestAccepted in stoppedAt.
    pose proof (find_none _ _ stoppedAt (length text)) as notStopping.
    cbv beta in notStopping. rewrite firstn_all in notStopping.
    rewrite notStopping in stops; [discriminate | apply in_seq; lia].
  - (* A filling at the text, whose reading is a reason. *)
    unfold runFold in runIs, showsFilling.
    rewrite runIs in showsFilling. discriminate showsFilling.
Qed.

(** Part 2 of the claim for the folds by the text read that hold their
    fillings: a lawful fold that holds its fillings, after any pieces,
    shows what the held fold read off it shows, for any [asReason] and
    [asFilling].

    Holding its fillings is needed. A fold that keeps its fillings, and
    shows [5] as a filling and [5.] as a reason, neither rejected nor
    ended, doesn't hold them. The held fold read off it shows [5.] as a
    filling. Being lawful is needed as in [lawfulFold_readOff]. *)
Theorem heldFold_readOff (asReason : Filling -> list Character)
    (asFilling : list Character -> Filling) :
  Lawful holeFold -> HoldsFillings holeFold ->
  forall pieces : list (list Character),
    foldOutputs
      (fold_left foldMore pieces
         (heldFoldOf asReason asFilling (runFold holeFold)
            (stopOfFold holeFold)))
    = foldOutputs (fold_left foldMore pieces holeFold).
Proof.
  intros lawful holds pieces.
  rewrite <- (keepingFold_readOff holeFold asReason lawful (proj1 holds)
                pieces).
  unfold heldFoldOf, keepingFoldOf. rewrite !textReadFoldOf_reached.
  apply textReadOutputs_ext;
    [intros text; apply heldReading_readOff; assumption |
     intros text; reflexivity].
Qed.

End HeldReadOff.

(** ** Worked examples

    Over [ascii] characters, each also evaluated with the tests'
    [textReadOutputs] for the same family ([FillingsHeld] for the held
    reading), or the last with the spec's [stopOfFold], with the same
    expected value. [asReason] and [asFilling] are the identity, as in
    the tests. Most take as the whole reading of a text the text itself
    when its length is even, and the reason [odd] otherwise. *)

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
  (textReadOutputs EveryLawfulFold evenReading twoRejections
     (textOf "abc"),
   textReadOutputs EveryLawfulFold evenReading twoRejections
     (textOf "abcd"))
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
  textReadOutputs EveryLawfulFold evenReading (endAtAbcd (-1))
    (textOf "abcdef")
  = (inr (textOf "abcdef"), None, Some (textOf "abcd", textOf "ef")).
Proof. reflexivity. Qed.

(** Position 4 is 1 modulo 3: the fold ends at [ab], handing back
    [cd]. *)
Example end_position_wraps :
  textReadOutputs EveryLawfulFold evenReading (endAtAbcd 4) (textOf "abcd")
  = (inr (textOf "abcd"), None, Some (textOf "ab", textOf "cd")).
Proof. reflexivity. Qed.

(** With every reading a reason, an end has no filling to pick, so a
    stop that ends everywhere never stops the fold. *)
Example end_without_fillings_reads_on :
  textReadOutputs EveryLawfulFold
    (fun _ : list ascii => @inl _ (list ascii) (textOf "none"))
    (fun _ : list ascii => LawfulEnds 0) (textOf "abc")
  = (inl (textOf "none"), None, None).
Proof. reflexivity. Qed.

(** With the stop that rejects at [ab], the fold that keeps its fillings
    ends there instead, at [ab], the longest prefix of [ab] whose reading
    is a filling. At [abc] it hands back [c], where the fold of every
    lawful fold rejects with [later]; at [abcd] it hands back [cd], and
    shows the filling [abcd], read past its end, as a reason. *)
Example kept_ends_instead_of_rejecting :
  (textReadOutputs (FillingsKept id) evenReading twoRejections
     (textOf "abc"),
   textReadOutputs (FillingsKept id) evenReading twoRejections
     (textOf "abcd"))
  = ((inl (textOf "odd"), None, Some (textOf "ab", textOf "c")),
     (inl (textOf "abcd"), None, Some (textOf "ab", textOf "cd"))).
Proof. reflexivity. Qed.

(** The fold that keeps its fillings ends at the longest prefix whose
    reading is a filling: with the stop that ends at position 0 at
    [abcd], it ends at [abcd] itself, where the fold of every lawful
    fold ends at the empty prefix. *)
Example kept_picks_longest :
  textReadOutputs (FillingsKept id) evenReading (endAtAbcd 0) (textOf "abcd")
  = (inr (textOf "abcd"), None, Some (textOf "abcd", textOf "")).
Proof. reflexivity. Qed.

(** The held fold of a reading that is a filling only of the empty
    text, with the stop that ends at position 0 at [abcd]. At [abc],
    which nothing stops, it shows the reason [no] as a filling. At
    [abcd] it ends at [abc], the longest prefix whose held reading is a
    filling, with that filling [no], handing back [d]; the fold of every
    lawful fold, and the one that keeps its fillings, end at the empty
    prefix there. *)
Example held_ends_at_held_filling :
  (* The reading: the empty text for the empty text, and the reason [no]
     otherwise. *)
  let emptyOnlyReading (text : list ascii) : list ascii + list ascii :=
    match text with
    | [] => inr []
    | _ :: _ => inl (textOf "no")
    end in
  (* Its held reading, with the same stop. *)
  let heldEmptyOnly : list ascii -> list ascii + list ascii :=
    heldReading id emptyOnlyReading (endAtAbcd 0) in
  (textReadOutputs (FillingsKept id) heldEmptyOnly (endAtAbcd 0)
     (textOf "abc"),
   textReadOutputs (FillingsKept id) heldEmptyOnly (endAtAbcd 0)
     (textOf "abcd"))
  = ((inr (textOf "no"), None, None),
     (inl (textOf "no"), None, Some (textOf "no", textOf "d"))).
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
