(** * The list fold

    The library's [listFold], one or more items split at a separator: a
    translation of [listFold] of [Data.HoleyExp.FillingFolds].

    A list over a lawful item fold is lawful ([listFold_lawful]). The item
    fold has to be ([ListFoldExamples.listFold_needsLawful]).

    Over a lawful item fold that keeps its fillings, the list keeps its
    fillings exactly when the item fold, on texts without the separator,
    shows a filling until it ends, once it has shown one ([HoldsBefore],
    [listFold_keepsFillings], [listFold_keepsFillings_onlyIf]). A fold
    that holds its fillings does ([holdsFillings_holdsBefore]).

    The list commutes with mapping over its items, whether or not the item
    fold is lawful ([listFold_mapped]).

    The shapes differ from the library's in three places:
    - the library reads a chunk by splitting it at its first separator, and
      reads the rest of the chunk with a new [afterItems], fed under
      [foldMore]. A corecursive call can't stand there, so the walk through
      a chunk is a function of its own, [readItems], by recursion on the
      chunk. [afterItems_more] is the library's equation, for every fold;
    - the library's local [afterItems] is split in two: [readingList] while
      the current item reads on, and [stoppedList] once it has stopped;
    - the library asks whether the list has stopped, with
      [fillingStopped], and [itemStopped] asks it of the current item's
      fold, which decides it.

    Type parameters: [Character] is the type of the characters, and [Item]
    is the type of the items. *)

From Stdlib Require Import List Lia.
From Stdlib Require Ascii String.
From HoleyExp Require Import Folds TextReadFolds MachineFolds ValidateFold
  PairFold.
Import ListNotations.

(** ** The fold *)

Section ItemsRead.
Context {Character Item : Type}.

(** Whether the list stops at an item: the item's fold has rejected, or
    has ended before a separator could follow it. *)
Definition itemStopped (currentFold : FillingFold Character Item) : bool :=
  match fillingRejected currentFold with
  | Some _ => true
  | None => endsEarly currentFold
  end.

(** The items read so far, latest first, followed by the last one, in
    reading order. The library's local [withItems]. *)
Definition withItems (itemsSoFar : list Item) (lastItem : Item)
  : list Item :=
  rev (lastItem :: itemsSoFar).

(** The list ended at [items], before a rejected item, with the text since
    the separator before that item handed back, latest chunk first. It
    reads on through the rejected item's fold. The library's local
    [endedAtItems]. *)
CoFixpoint endedAtItems (items : list Item)
    (handedBack : list (list Character))
    (rejectedItemFold : FillingFold Character Item)
  : FillingFold Character (list Item) :=
  MkFillingFold
    (mapFilling (fun lastItem => items ++ [lastItem])
       (fillingSoFar rejectedItemFold))
    None
    (Some (items, concatReversed handedBack))
    (fun chunk =>
       endedAtItems items (chunk :: handedBack)
         (foldMore rejectedItemFold chunk)).

(** The list stopped at its current item: that item's fold with the items
    before put on, or [endedAtItems] when a later item is rejected. The
    first two cases of the library's local [afterItems]. *)
Definition stoppedList (itemsSoFar : list Item)
    (sinceSeparator : list (list Character))
    (currentFold : FillingFold Character Item)
  : FillingFold Character (list Item) :=
  if endsEarly currentFold then mapFold (withItems itemsSoFar) currentFold
  else
    match itemsSoFar with
    | [] => mapFold (withItems itemsSoFar) currentFold
    | _ :: _ => endedAtItems (rev itemsSoFar) sinceSeparator currentFold
    end.

End ItemsRead.

Section ListFold.
Context {Character Item : Type} `{CharacterEq Character}.

(** The separator between two items. *)
Context (separator : Character).

(** The fold each item is read by. *)
Context (itemFold : FillingFold Character Item).

(** Reads [chunk], a character at a time, with the chunk's text since its
    last separator in [beforeSeparator]. The result is [inl] with the items
    read so far, latest first, the text since the last separator, latest
    chunk first, and the current item's fold, all at the chunk's end; or
    [inr] with the list, once it has stopped at a separator in the
    chunk. *)
Fixpoint readItems (itemsSoFar : list Item)
    (sinceSeparator : list (list Character))
    (currentFold : FillingFold Character Item)
    (beforeSeparator chunk : list Character)
  : (list Item * list (list Character) * FillingFold Character Item)
    + FillingFold Character (list Item) :=
  match chunk with
  | [] =>
      inl (itemsSoFar, beforeSeparator :: sinceSeparator,
           foldMore currentFold beforeSeparator)
  | character :: laterText =>
      if characterEqDec separator character then
        if itemStopped (foldMore currentFold beforeSeparator)
        then inr (foldMore
                    (stoppedList itemsSoFar (beforeSeparator :: sinceSeparator)
                       (foldMore currentFold beforeSeparator))
                    chunk)
        else
          match readingAt (foldMore currentFold beforeSeparator) with
          | inl reason =>
              inr (match itemsSoFar with
                   | [] => rejectedFold reason
                   | _ :: _ =>
                       endedFold (rev itemsSoFar) (inl reason)
                         (chunk :: beforeSeparator :: sinceSeparator)
                   end)
          | inr finished =>
              if itemStopped itemFold
              then inr (foldMore
                          (stoppedList (finished :: itemsSoFar) [[character]]
                             itemFold)
                          laterText)
              else readItems (finished :: itemsSoFar) [[character]] itemFold
                     [] laterText
          end
      else readItems itemsSoFar sinceSeparator currentFold
             (beforeSeparator ++ [character]) laterText
  end.

(** The list while its current item reads on: the last case of the
    library's local [afterItems], with its local [more]. *)
CoFixpoint readingList (itemsSoFar : list Item)
    (sinceSeparator : list (list Character))
    (currentFold : FillingFold Character Item)
  : FillingFold Character (list Item) :=
  MkFillingFold (mapFilling (withItems itemsSoFar) (fillingSoFar currentFold))
    None None
    (fun chunk =>
       match readItems itemsSoFar sinceSeparator currentFold [] chunk with
       | inl (itemsNow, sinceNow, foldNow) =>
           if itemStopped foldNow then stoppedList itemsNow sinceNow foldNow
           else readingList itemsNow sinceNow foldNow
       | inr listStopped => listStopped
       end).

(** The list with the items read so far, latest first, the text read since
    the last separator, that separator included, latest chunk first, and
    the current item's fold: the library's local [afterItems]. *)
Definition afterItems (itemsSoFar : list Item)
    (sinceSeparator : list (list Character))
    (currentFold : FillingFold Character Item)
  : FillingFold Character (list Item) :=
  if itemStopped currentFold
  then stoppedList itemsSoFar sinceSeparator currentFold
  else readingList itemsSoFar sinceSeparator currentFold.

(** One or more items, separated by the separator: the library's
    [listFold]. *)
Definition listFold : FillingFold Character (list Item) :=
  afterItems [] [] itemFold.

(** The list that a walk through a chunk gives. *)
Definition listAfterWalk
    (walked : (list Item * list (list Character) * FillingFold Character Item)
              + FillingFold Character (list Item))
  : FillingFold Character (list Item) :=
  match walked with
  | inl (itemsNow, sinceNow, foldNow) => afterItems itemsNow sinceNow foldNow
  | inr listStopped => listStopped
  end.

(** Reading a chunk is the walk through it, while the current item reads
    on. *)
Lemma afterItems_walk (itemsSoFar : list Item)
    (sinceSeparator : list (list Character))
    (currentFold : FillingFold Character Item) (chunk : list Character) :
  foldMore (afterItems itemsSoFar sinceSeparator currentFold) chunk
  = if itemStopped currentFold
    then foldMore (stoppedList itemsSoFar sinceSeparator currentFold) chunk
    else listAfterWalk
           (readItems itemsSoFar sinceSeparator currentFold [] chunk).
Proof.
  unfold afterItems. destruct (itemStopped currentFold); reflexivity.
Qed.

(** The walk, by the chunk's split at its first separator. *)
Lemma readItems_split (chunk : list Character) (itemsSoFar : list Item)
    (sinceSeparator : list (list Character))
    (currentFold : FillingFold Character Item)
    (beforeSeparator : list Character) :
  listAfterWalk
    (readItems itemsSoFar sinceSeparator currentFold beforeSeparator chunk)
  = let (chunkBefore, fromSeparator) := breakOn [separator] chunk in
    let itemText : list Character := beforeSeparator ++ chunkBefore in
    match fromSeparator with
    | [] =>
        afterItems itemsSoFar (itemText :: sinceSeparator)
          (foldMore currentFold itemText)
    | separatorRead :: afterSeparator =>
        if itemStopped (foldMore currentFold itemText)
        then foldMore
               (afterItems itemsSoFar (itemText :: sinceSeparator)
                  (foldMore currentFold itemText))
               fromSeparator
        else
          match readingAt (foldMore currentFold itemText) with
          | inl reason =>
              match itemsSoFar with
              | [] => rejectedFold reason
              | _ :: _ =>
                  endedFold (rev itemsSoFar) (inl reason)
                    (fromSeparator :: itemText :: sinceSeparator)
              end
          | inr finished =>
              foldMore
                (afterItems (finished :: itemsSoFar) [[separatorRead]]
                   itemFold)
                afterSeparator
          end
    end.
Proof.
  revert beforeSeparator.
  induction chunk as [| character laterText laterSplit];
    intros beforeSeparator; cbn [readItems breakOn isPrefixOf].
  - cbn [listAfterWalk]. rewrite app_nil_r. reflexivity.
  - destruct (characterEqDec separator character).
    + cbv zeta. rewrite !app_nil_r.
      destruct (itemStopped (foldMore currentFold beforeSeparator))
        eqn:stopped.
      { rewrite afterItems_walk, stopped. reflexivity. }
      destruct (readingAt (foldMore currentFold beforeSeparator));
        [reflexivity |].
      rewrite afterItems_walk. destruct (itemStopped itemFold); reflexivity.
    + rewrite laterSplit.
      destruct (breakOn [separator] laterText)
        as [laterBefore fromSeparator].
      rewrite <- !app_assoc. reflexivity.
Qed.

(** Reading a chunk while the current item reads on, as the library's
    local [more] does it: split at the chunk's first separator, with the
    rest of the chunk read by the list that follows. *)
Lemma afterItems_more (itemsSoFar : list Item)
    (sinceSeparator : list (list Character))
    (currentFold : FillingFold Character Item) (chunk : list Character) :
  itemStopped currentFold = false ->
  foldMore (afterItems itemsSoFar sinceSeparator currentFold) chunk
  = let (beforeSeparator, fromSeparator) := breakOn [separator] chunk in
    match fromSeparator with
    | [] =>
        afterItems itemsSoFar (beforeSeparator :: sinceSeparator)
          (foldMore currentFold beforeSeparator)
    | separatorRead :: afterSeparator =>
        if itemStopped (foldMore currentFold beforeSeparator)
        then foldMore
               (afterItems itemsSoFar (beforeSeparator :: sinceSeparator)
                  (foldMore currentFold beforeSeparator))
               fromSeparator
        else
          match readingAt (foldMore currentFold beforeSeparator) with
          | inl reason =>
              match itemsSoFar with
              | [] => rejectedFold reason
              | _ :: _ =>
                  endedFold (rev itemsSoFar) (inl reason)
                    (fromSeparator :: beforeSeparator :: sinceSeparator)
              end
          | inr finished =>
              foldMore
                (afterItems (finished :: itemsSoFar) [[separatorRead]]
                   itemFold)
                afterSeparator
          end
    end.
Proof.
  intros readsOn. rewrite afterItems_walk, readsOn.
  exact (readItems_split chunk itemsSoFar sinceSeparator currentFold []).
Qed.

(** The whole reading of a list is that of its current item, after the
    items before it. *)
Lemma afterItems_soFar (itemsSoFar : list Item)
    (sinceSeparator : list (list Character))
    (currentFold : FillingFold Character Item) :
  fillingSoFar (afterItems itemsSoFar sinceSeparator currentFold)
  = mapFilling (withItems itemsSoFar) (fillingSoFar currentFold).
Proof.
  unfold afterItems, stoppedList.
  destruct (itemStopped currentFold); [| reflexivity].
  destruct (endsEarly currentFold); [reflexivity |].
  destruct itemsSoFar; reflexivity.
Qed.

(** What a list shows, when its current item's fold has not both rejected
    and ended: that fold's outputs, after the items before it, except that
    an end handing back nothing is not yet the list's, and that a rejected
    item after a separator ends the list at the items before it. *)
Lemma afterItems_outputs (itemsSoFar : list Item)
    (sinceSeparator : list (list Character))
    (currentFold : FillingFold Character Item) :
  fillingRejected currentFold = None \/ fillingEnded currentFold = None ->
  foldOutputs (afterItems itemsSoFar sinceSeparator currentFold)
  = (mapFilling (withItems itemsSoFar) (fillingSoFar currentFold),
     match itemsSoFar with
     | [] => fillingRejected currentFold
     | _ :: _ => None
     end,
     if endsEarly currentFold
     then option_map (mapEnded (withItems itemsSoFar))
            (fillingEnded currentFold)
     else
       match itemsSoFar, fillingRejected currentFold with
       | _ :: _, Some _ =>
           Some (rev itemsSoFar, concatReversed sinceSeparator)
       | _, _ => None
       end).
Proof.
  intros neverBoth. unfold foldOutputs. rewrite afterItems_soFar.
  unfold afterItems, itemStopped, stoppedList.
  destruct (endsEarly currentFold) eqn:early.
  - assert (notRejected : fillingRejected currentFold = None).
    { destruct neverBoth as [notRejected | notEnded]; [assumption |].
      unfold endsEarly in early. rewrite notEnded in early. discriminate. }
    rewrite notRejected.
    cbn [mapFold fillingRejected fillingEnded]. rewrite notRejected.
    destruct itemsSoFar; reflexivity.
  - destruct (fillingRejected currentFold) as [reason |] eqn:rejected.
    + destruct neverBoth as [notRejected | notEnded]; [discriminate |].
      destruct itemsSoFar; [| reflexivity].
      cbn [mapFold fillingRejected fillingEnded].
      rewrite rejected, notEnded. reflexivity.
    + destruct itemsSoFar; reflexivity.
Qed.

(** ** When it keeps its fillings *)

(** On texts without the separator, once the item fold shows a filling, it
    shows one until it ends. A fold that holds its fillings does so on
    every text ([holdsFillings_holdsBefore]). *)
Definition HoldsBefore : Prop :=
  forall text more : list Character,
    snd (breakOn [separator] (text ++ more)) = [] ->
    (exists value : Item, runFold itemFold text = inr value) ->
    fillingEnded (foldMore itemFold (text ++ more)) <> None
    \/ exists value : Item, runFold itemFold (text ++ more) = inr value.

(** An item fold that holds its fillings does so on the texts without the
    separator. *)
Lemma holdsFillings_holdsBefore : HoldsFillings itemFold -> HoldsBefore.
Proof. intros [_ readsOn] text more _. apply readsOn. Qed.

(** The start of a text without the separator holds none. *)
Lemma noSeparator_start (text more : list Character) :
  snd (breakOn [separator] (text ++ more)) = [] ->
  snd (breakOn [separator] text) = [].
Proof.
  intros noSeparator.
  destruct (snd (breakOn [separator] text)) as [| separatorRead afterSeparator]
    eqn:fromSeparator; [reflexivity |].
  rewrite breakOn_extend, fromSeparator in noSeparator
    by (rewrite fromSeparator; discriminate).
  discriminate.
Qed.

(** When the list keeps its fillings, [HoldsBefore] holds of the item fold,
    lawful or not, if it has not stopped before any text. The list of a
    fold that has is that fold with its fillings in lists, and never cuts
    its text at a separator, so it keeps its fillings when the fold
    does. *)
Theorem listFold_keepsFillings_onlyIf :
  itemStopped itemFold = false -> KeepsFillings listFold -> HoldsBefore.
Proof.
  intros startsReading listKeeps text more noSeparator [value textFilling].
  (* The list, having read a first item of any text without the
     separator. *)
  assert (firstItem : forall itemText : list Character,
    snd (breakOn [separator] itemText) = [] ->
    foldMore listFold itemText
    = afterItems [] [itemText] (foldMore itemFold itemText)).
  { intros itemText itemNoSeparator.
    unfold listFold. rewrite afterItems_more by exact startsReading.
    pose proof (breakOn_join [separator] itemText) as itemTextIs.
    destruct (breakOn [separator] itemText) as [itemBefore itemFrom].
    cbn [fst snd] in *. subst itemFrom. rewrite app_nil_r in itemTextIs.
    subst itemBefore. reflexivity. }
  assert (listFilling :
    exists items : list Item, runFold listFold text = inr items).
  { exists [value]. unfold runFold in *.
    rewrite firstItem by exact (noSeparator_start _ _ noSeparator).
    rewrite afterItems_soFar, textFilling. reflexivity. }
  destruct (fillingEnded (foldMore itemFold (text ++ more)))
    as [[endValue handedBack] |] eqn:itemEnded; [left; discriminate | right].
  (* The item has not stopped, or the list would have rejected here. *)
  assert (readsOn : itemStopped (foldMore itemFold (text ++ more)) = false).
  { destruct (listKeeps text more listFilling) as [notRejected _].
    rewrite firstItem in notRejected by exact noSeparator.
    unfold afterItems in notRejected. unfold itemStopped in *.
    unfold stoppedList, endsEarly in *. rewrite itemEnded in *.
    destruct (fillingRejected (foldMore itemFold (text ++ more)))
      as [reason |] eqn:itemRejected; [| reflexivity].
    cbn [mapFold fillingRejected] in notRejected.
    rewrite itemRejected in notRejected. discriminate notRejected. }
  (* Nor does the list reject at a separator after the text. *)
  destruct (listKeeps text (more ++ [separator]) listFilling)
    as [notRejected _].
  rewrite app_assoc in notRejected. unfold listFold in notRejected.
  rewrite afterItems_more, breakOn_character_app in notRejected
    by assumption.
  cbn [breakOn isPrefixOf] in notRejected.
  destruct (characterEqDec separator separator); [| contradiction].
  cbn [fst snd] in notRejected. rewrite app_nil_r, readsOn in notRejected.
  unfold readingAt in notRejected. rewrite itemEnded in notRejected.
  unfold runFold.
  destruct (fillingSoFar (foldMore itemFold (text ++ more)))
    as [reason | laterValue]; [discriminate notRejected |].
  exists laterValue. reflexivity.
Qed.

(** ** Where the list is after a text *)

(** Where the list is after [text], from the items read so far, latest
    first, and the current item's text. The result is [inl] with the items
    so far and the current item's text, when the list is at an item: its
    fold has read that text, also when it has stopped, since a stopped list
    reads on through it. It is [inr] when the list has stopped at a
    separator, since the item before it made no filling: the items before
    that item, its reason, and the text since the separator before it. *)
Fixpoint positionFrom (itemsSoFar : list Item)
    (itemText text : list Character)
  : (list Item * list Character)
    + (list Item * list Character * list Character) :=
  match text with
  | [] => inl (itemsSoFar, itemText)
  | character :: laterText =>
      if characterEqDec separator character then
        if itemStopped (foldMore itemFold itemText)
        then inl (itemsSoFar, itemText ++ text)
        else
          match readingAt (foldMore itemFold itemText) with
          | inl reason =>
              inr (itemsSoFar, reason, separator :: itemText ++ text)
          | inr finished => positionFrom (finished :: itemsSoFar) [] laterText
          end
      else positionFrom itemsSoFar (itemText ++ [character]) laterText
  end.

(** The list at a position: what it is having read the current item's text
    in one piece. *)
Definition listAt
    (position : (list Item * list Character)
                + (list Item * list Character * list Character))
  : FillingFold Character (list Item) :=
  match position with
  | inl (itemsNow, itemText) =>
      afterItems itemsNow [separator :: itemText] (foldMore itemFold itemText)
  | inr ([], reason, _) => rejectedFold reason
  | inr ((_ :: _) as itemsNow, reason, handedBack) =>
      endedFold (rev itemsNow) (inl reason) [handedBack]
  end.

(** The items read so far at a position, and the text since the separator
    after them, that separator included. *)
Definition itemsAndText
    (position : (list Item * list Character)
                + (list Item * list Character * list Character))
  : list Item * list Character :=
  match position with
  | inl (itemsNow, itemText) => (itemsNow, separator :: itemText)
  | inr (itemsNow, _, sinceSeparator) => (itemsNow, sinceSeparator)
  end.

(** The items at a position are those it started from, with the text all
    since then, or the last of them was read before a separator: the text
    splits there, and that item made a filling at the separator. *)
Lemma positionFrom_lastItem (text : list Character) (itemsSoFar : list Item)
    (itemText : list Character) :
  itemsAndText (positionFrom itemsSoFar itemText text)
    = (itemsSoFar, separator :: itemText ++ text)
  \/ exists (finished : Item) (itemsBefore : list Item)
            (joinedText lastText sinceSeparator : list Character),
       itemsAndText (positionFrom itemsSoFar itemText text)
         = (finished :: itemsBefore, separator :: sinceSeparator)
       /\ text = joinedText ++ separator :: sinceSeparator
       /\ positionFrom itemsSoFar itemText joinedText
          = inl (itemsBefore, lastText)
       /\ itemStopped (foldMore itemFold lastText) = false
       /\ readingAt (foldMore itemFold lastText) = inr finished.
Proof.
  revert itemsSoFar itemText.
  induction text as [| character laterText laterLast];
    intros itemsSoFar itemText; cbn [positionFrom].
  - left. cbn [itemsAndText]. rewrite app_nil_r. reflexivity.
  - destruct (characterEqDec separator character) as [isSeparator | other].
    + subst character.
      destruct (itemStopped (foldMore itemFold itemText)) eqn:stopped;
        [left; reflexivity |].
      destruct (readingAt (foldMore itemFold itemText))
        as [reason | finished] eqn:readingIs; [left; reflexivity |].
      right.
      destruct (laterLast (finished :: itemsSoFar) [])
        as [laterIs | (lastFinished & itemsBefore & joinedText & lastText
             & sinceSeparator & laterIs & textIs & joinedAt & lastReadsOn
             & lastReading)].
      * exists finished, itemsSoFar, [], itemText, laterText.
        cbn [positionFrom app] in *. repeat split; assumption.
      * exists lastFinished, itemsBefore,
          (separator :: joinedText), lastText, sinceSeparator.
        cbn [positionFrom].
        destruct (characterEqDec separator separator); [| contradiction].
        rewrite stopped, readingIs, textIs in *.
        repeat split; assumption.
    + destruct (laterLast itemsSoFar (itemText ++ [character]))
        as [laterIs | (finished & itemsBefore & joinedText & lastText
             & sinceSeparator & laterIs & textIs & joinedAt & lastReadsOn
             & lastReading)].
      * left. rewrite laterIs, <- app_assoc. reflexivity.
      * right. exists finished, itemsBefore, (character :: joinedText),
          lastText, sinceSeparator.
        cbn [positionFrom].
        destruct (characterEqDec separator character); [contradiction |].
        rewrite textIs in *. repeat split; assumption.
Qed.

(** Reading on never drops an item, and as long as it adds none, all the
    text is the current item's. *)
Lemma positionFrom_grows (text : list Character)
    (itemsSoFar itemsNow : list Item) (itemText textNow : list Character) :
  positionFrom itemsSoFar itemText text = inl (itemsNow, textNow) ->
  length itemsSoFar <= length itemsNow
  /\ (length itemsNow <= length itemsSoFar ->
        itemsNow = itemsSoFar /\ textNow = itemText ++ text).
Proof.
  revert itemsSoFar itemText.
  induction text as [| character laterText laterGrows];
    intros itemsSoFar itemText; cbn [positionFrom].
  - intros positionIs. injection positionIs as <- <-.
    rewrite app_nil_r. auto.
  - destruct (characterEqDec separator character).
    + destruct (itemStopped (foldMore itemFold itemText)).
      { intros positionIs. injection positionIs as <- <-. auto. }
      destruct (readingAt (foldMore itemFold itemText)); [discriminate |].
      intros positionIs. apply laterGrows in positionIs.
      cbn [length] in positionIs. split; lia.
    + intros positionIs. apply laterGrows in positionIs.
      rewrite <- app_assoc in positionIs. exact positionIs.
Qed.

(** ** It is lawful *)

Section LawfulItem.

(** The item fold is lawful. *)
Context (itemLawful : Lawful itemFold).

(** Whether an item has stopped looks only at its fold's outputs. *)
Lemma itemStopped_outputs (currentFold sameFold : FillingFold Character Item) :
  foldOutputs currentFold = foldOutputs sameFold ->
  itemStopped currentFold = itemStopped sameFold.
Proof.
  intros sameOutputs. unfold itemStopped.
  rewrite (endsEarly_outputs _ _ sameOutputs).
  injection sameOutputs as _ rejectedIs _. rewrite rejectedIs. reflexivity.
Qed.

(** An item's fold never both rejects and ends. *)
Lemma item_neverBoth (itemText : list Character) :
  fillingRejected (foldMore itemFold itemText) = None
  \/ fillingEnded (foldMore itemFold itemText) = None.
Proof. apply (lawful_byTextRead itemFold itemLawful itemText []). Qed.

(** An item that has rejected stays so, and never ends early. *)
Lemma item_staysRejected (itemText more : list Character) :
  fillingRejected (foldMore itemFold itemText) <> None ->
  fillingRejected (foldMore itemFold (itemText ++ more)) <> None
  /\ endsEarly (foldMore itemFold (itemText ++ more)) = false.
Proof.
  intros rejected.
  destruct (lawful_byTextRead itemFold itemLawful itemText more)
    as (rejectionFinal & _).
  destruct (rejectionFinal rejected) as [_ stillRejected].
  split; [exact stillRejected |].
  destruct (item_neverBoth (itemText ++ more)) as [notRejected | notEnded];
    [contradiction |].
  unfold endsEarly. rewrite notEnded. reflexivity.
Qed.

(** An item that has stopped stays so. *)
Lemma itemStopped_stays (itemText more : list Character) :
  itemStopped (foldMore itemFold itemText) = true ->
  itemStopped (foldMore itemFold (itemText ++ more)) = true.
Proof.
  unfold itemStopped. pose proof (item_staysRejected itemText more) as stays.
  destruct (fillingRejected (foldMore itemFold itemText)).
  - intros _. destruct stays as [stillRejected _]; [discriminate |].
    destruct (fillingRejected (foldMore itemFold (itemText ++ more)));
      [reflexivity | contradiction].
  - intros early. rewrite lawful_staysEarly by assumption.
    destruct (fillingRejected _); reflexivity.
Qed.

(** What an item makes at a separator is its whole reading there. *)
Lemma readingAt_whole (itemText : list Character) (finished : Item) :
  readingAt (foldMore itemFold itemText) = inr finished ->
  runFold itemFold itemText = inr finished.
Proof.
  unfold readingAt.
  destruct (lawful_byTextRead itemFold itemLawful itemText [])
    as (_ & _ & _ & endFilling).
  destruct (fillingEnded (foldMore itemFold itemText))
    as [[value [| backHead backRest]] |]; try (intros soFarIs; exact soFarIs).
  intros valueIs. injection valueIs as <-.
  destruct (endFilling value [] eq_refl) as (beforeEnd & textIs & fillingIs).
  rewrite app_nil_r in textIs. subst beforeEnd. exact fillingIs.
Qed.

(** From a stopped item, all more text is that item's. *)
Lemma positionFrom_stopped (more : list Character) (itemsSoFar : list Item)
    (itemText : list Character) :
  itemStopped (foldMore itemFold itemText) = true ->
  positionFrom itemsSoFar itemText more = inl (itemsSoFar, itemText ++ more).
Proof.
  revert itemText.
  induction more as [| character laterText laterStopped];
    intros itemText stopped; cbn [positionFrom].
  - rewrite app_nil_r. reflexivity.
  - destruct (characterEqDec separator character).
    + rewrite stopped. reflexivity.
    + rewrite laterStopped by (apply itemStopped_stays; exact stopped).
      rewrite <- app_assoc. reflexivity.
Qed.

(** Reading more text goes on from the position reached. *)
Lemma positionFrom_app (text more : list Character) (itemsSoFar : list Item)
    (itemText : list Character) :
  positionFrom itemsSoFar itemText (text ++ more)
  = match positionFrom itemsSoFar itemText text with
    | inl (itemsNow, textNow) => positionFrom itemsNow textNow more
    | inr (itemsNow, reason, sinceSeparator) =>
        inr (itemsNow, reason, sinceSeparator ++ more)
    end.
Proof.
  revert itemsSoFar itemText.
  induction text as [| character laterText laterMore];
    intros itemsSoFar itemText; cbn [app positionFrom]; [reflexivity |].
  destruct (characterEqDec separator character); [| apply laterMore].
  destruct (itemStopped (foldMore itemFold itemText)) eqn:stopped.
  - rewrite positionFrom_stopped by (apply itemStopped_stays; exact stopped).
    rewrite <- app_assoc. reflexivity.
  - destruct (readingAt (foldMore itemFold itemText)); [| apply laterMore].
    cbn [app]. rewrite <- app_assoc. reflexivity.
Qed.

(** A current item that reads on holds no separator, when it held none
    before the text. *)
Lemma positionFrom_noSeparator (text : list Character)
    (itemsSoFar itemsNow : list Item) (itemText textNow : list Character) :
  snd (breakOn [separator] itemText) = [] ->
  positionFrom itemsSoFar itemText text = inl (itemsNow, textNow) ->
  itemStopped (foldMore itemFold textNow) = false ->
  snd (breakOn [separator] textNow) = [].
Proof.
  revert itemsSoFar itemText.
  induction text as [| character laterText laterNone];
    intros itemsSoFar itemText noSeparator; cbn [positionFrom].
  - intros positionIs _. injection positionIs as _ <-. exact noSeparator.
  - destruct (characterEqDec separator character) as [| other].
    + destruct (itemStopped (foldMore itemFold itemText)) eqn:stopped.
      { (* The item had stopped before the separator. *)
        intros positionIs readsOn. injection positionIs as _ <-.
        rewrite itemStopped_stays in readsOn by assumption.
        discriminate. }
      destruct (readingAt (foldMore itemFold itemText)); [discriminate |].
      apply laterNone. reflexivity.
    + apply laterNone.
      rewrite breakOn_character_app by exact noSeparator.
      cbn [breakOn isPrefixOf].
      destruct (characterEqDec separator character); [contradiction |].
      reflexivity.
Qed.

(** [currentFold] is the item fold having read [itemText], in pieces of any
    kind. *)
Definition HasRead (currentFold : FillingFold Character Item)
    (itemText : list Character) : Prop :=
  exists itemPieces : list (list Character),
    concat itemPieces = itemText
    /\ currentFold = fold_left foldMore itemPieces itemFold.

(** It shows what the item fold shows having read the text whole. *)
Lemma hasRead_outputs (currentFold : FillingFold Character Item)
    (itemText : list Character) :
  HasRead currentFold itemText ->
  foldOutputs currentFold = foldOutputs (foldMore itemFold itemText).
Proof.
  intros (itemPieces & <- & ->). apply lawful_outputs, itemLawful.
Qed.

(** Reading more text, it has read that text too. *)
Lemma hasRead_more (currentFold : FillingFold Character Item)
    (itemText more : list Character) :
  HasRead currentFold itemText ->
  HasRead (foldMore currentFold more) (itemText ++ more).
Proof.
  intros (itemPieces & <- & ->). exists (itemPieces ++ [more]).
  rewrite concat_app, fold_left_app. cbn [concat fold_left].
  rewrite app_nil_r. split; reflexivity.
Qed.

(** A stopped list, reading on, is the stopped list of its item reading
    on. *)
Lemma stoppedList_more (itemsSoFar : list Item)
    (sinceSeparator : list (list Character))
    (currentFold : FillingFold Character Item)
    (itemText chunk : list Character) :
  HasRead currentFold itemText ->
  itemStopped currentFold = true ->
  foldMore (stoppedList itemsSoFar sinceSeparator currentFold) chunk
  = afterItems itemsSoFar (chunk :: sinceSeparator)
      (foldMore currentFold chunk).
Proof.
  intros hasRead stopped.
  pose proof (hasRead_outputs _ _ hasRead) as shownNow.
  pose proof (hasRead_outputs _ _ (hasRead_more _ _ chunk hasRead))
    as shownLater.
  rewrite (itemStopped_outputs _ _ shownNow) in stopped.
  unfold afterItems.
  rewrite (itemStopped_outputs _ _ shownLater), itemStopped_stays
    by exact stopped.
  unfold stoppedList.
  rewrite (endsEarly_outputs _ _ shownLater), (endsEarly_outputs _ _ shownNow).
  destruct (endsEarly (foldMore itemFold itemText)) eqn:early.
  - rewrite lawful_staysEarly by assumption. reflexivity.
  - (* It has rejected, so it doesn't end later. *)
    unfold itemStopped in stopped. rewrite early in stopped.
    destruct (item_staysRejected itemText chunk) as [_ notEarly].
    { intros notRejected. rewrite notRejected in stopped. discriminate. }
    rewrite notEarly. destruct itemsSoFar; reflexivity.
Qed.

(** [reached] is the list at a position, with the current item's text, and
    the text handed back, read in pieces of any kind. *)
Definition RepresentsList
    (position : (list Item * list Character)
                + (list Item * list Character * list Character))
    (reached : FillingFold Character (list Item)) : Prop :=
  match position with
  | inl (itemsNow, itemText) =>
      exists (sinceSeparator : list (list Character))
             (currentFold : FillingFold Character Item),
        HasRead currentFold itemText
        /\ (itemsNow <> [] ->
              concatReversed sinceSeparator = separator :: itemText)
        /\ reached = afterItems itemsNow sinceSeparator currentFold
  | inr ([], reason, _) => reached = rejectedFold reason
  | inr ((_ :: _) as itemsNow, reason, handedBack) =>
      exists handedPieces : list (list Character),
        concatReversed handedPieces = handedBack
        /\ reached = endedFold (rev itemsNow) (inl reason) handedPieces
  end.

(** What the list shows at an item, by the item fold's outputs. *)
Lemma listAt_outputs (itemsNow : list Item) (itemText : list Character) :
  foldOutputs (listAt (inl (itemsNow, itemText)))
  = (mapFilling (withItems itemsNow) (runFold itemFold itemText),
     match itemsNow with
     | [] => fillingRejected (foldMore itemFold itemText)
     | _ :: _ => None
     end,
     if endsEarly (foldMore itemFold itemText)
     then option_map (mapEnded (withItems itemsNow))
            (fillingEnded (foldMore itemFold itemText))
     else
       match itemsNow, fillingRejected (foldMore itemFold itemText) with
       | _ :: _, Some _ => Some (rev itemsNow, separator :: itemText)
       | _, _ => None
       end).
Proof.
  cbn [listAt]. rewrite afterItems_outputs by apply item_neverBoth.
  unfold concatReversed. cbn [rev app concat]. rewrite app_nil_r.
  reflexivity.
Qed.

(** A list at a position shows what [listAt] shows there. *)
Lemma representsList_outputs
    (position : (list Item * list Character)
                + (list Item * list Character * list Character))
    (reached : FillingFold Character (list Item)) :
  RepresentsList position reached ->
  foldOutputs reached = foldOutputs (listAt position).
Proof.
  destruct position as [[itemsNow itemText]
    | [[[| lastItem itemsBefore] reason] handedBack]].
  - intros (sinceSeparator & currentFold & hasRead & sinceIs & ->).
    pose proof (hasRead_outputs _ _ hasRead) as shownNow.
    rewrite listAt_outputs, afterItems_outputs.
    + rewrite (endsEarly_outputs _ _ shownNow).
      injection shownNow as soFarIs rejectedIs endedIs.
      rewrite soFarIs, rejectedIs, endedIs.
      destruct itemsNow; [reflexivity |].
      rewrite sinceIs by discriminate. reflexivity.
    + injection shownNow as _ rejectedIs endedIs.
      rewrite rejectedIs, endedIs. apply item_neverBoth.
  - intros ->. reflexivity.
  - intros (handedPieces & <- & ->). unfold foldOutputs.
    cbn [listAt endedFold fillingSoFar fillingRejected fillingEnded].
    unfold concatReversed at 2. cbn [rev app concat].
    rewrite app_nil_r. reflexivity.
Qed.

(** The walk through a chunk gives the list at the position after it. *)
Lemma readItems_represents (chunk : list Character) (itemsSoFar : list Item)
    (sinceSeparator : list (list Character))
    (currentFold : FillingFold Character Item)
    (itemText beforeSeparator : list Character) :
  HasRead currentFold itemText ->
  (itemsSoFar <> [] ->
     concatReversed sinceSeparator = separator :: itemText) ->
  RepresentsList
    (positionFrom itemsSoFar (itemText ++ beforeSeparator) chunk)
    (listAfterWalk
       (readItems itemsSoFar sinceSeparator currentFold beforeSeparator
          chunk)).
Proof.
  revert itemsSoFar sinceSeparator currentFold itemText beforeSeparator.
  induction chunk as [| character laterText laterRepresents];
    intros itemsSoFar sinceSeparator currentFold itemText beforeSeparator
      hasRead sinceIs;
    pose proof (hasRead_more _ _ beforeSeparator hasRead) as hasReadBefore;
    cbn [positionFrom readItems].
  - exists (beforeSeparator :: sinceSeparator),
      (foldMore currentFold beforeSeparator).
    split; [exact hasReadBefore |]. split; [| reflexivity].
    intros hasItems. rewrite concatReversed_cons, sinceIs by exact hasItems.
    reflexivity.
  - destruct (characterEqDec separator character) as [isSeparator |].
    2: { rewrite <- app_assoc. apply laterRepresents; assumption. }
    subst character.
    pose proof (hasRead_outputs _ _ hasReadBefore) as shownBefore.
    rewrite <- (itemStopped_outputs _ _ shownBefore),
      <- (readingAt_outputs _ _ shownBefore).
    destruct (itemStopped (foldMore currentFold beforeSeparator))
      eqn:stopped.
    { cbn [listAfterWalk].
      rewrite (stoppedList_more _ _ _ _ _ hasReadBefore stopped).
      eexists _, _. split; [apply hasRead_more, hasReadBefore |].
      split; [| reflexivity].
      intros hasItems. rewrite !concatReversed_cons, sinceIs
        by exact hasItems.
      reflexivity. }
    destruct (readingAt (foldMore currentFold beforeSeparator))
      as [reason | finished].
    + destruct itemsSoFar; [reflexivity |].
      exists ((separator :: laterText) :: beforeSeparator :: sinceSeparator).
      split; [| reflexivity].
      rewrite !concatReversed_cons, sinceIs by discriminate. reflexivity.
    + destruct (itemStopped itemFold) eqn:startStopped.
      { (* A fold that has stopped before any text has stopped here. *)
        pose proof (lawful_outputs itemFold [] itemLawful) as shownStart.
        cbn [fold_left concat] in shownStart.
        rewrite (itemStopped_outputs _ _ shownStart) in startStopped.
        apply (itemStopped_stays _ (itemText ++ beforeSeparator))
          in startStopped.
        cbn [app] in startStopped.
        rewrite (itemStopped_outputs _ _ shownBefore), startStopped
          in stopped.
        discriminate stopped. }
      apply (laterRepresents (finished :: itemsSoFar) [[separator]] itemFold
               [] []); [| reflexivity].
      exists []. split; reflexivity.
Qed.

(** Reading a chunk takes the list to the position after it. *)
Lemma representsList_more (chunk : list Character)
    (position : (list Item * list Character)
                + (list Item * list Character * list Character))
    (reached : FillingFold Character (list Item)) :
  RepresentsList position reached ->
  RepresentsList
    (match position with
     | inl (itemsNow, itemText) => positionFrom itemsNow itemText chunk
     | inr (itemsNow, reason, sinceSeparator) =>
         inr (itemsNow, reason, sinceSeparator ++ chunk)
     end)
    (foldMore reached chunk).
Proof.
  destruct position as [[itemsNow itemText]
    | [[[| lastItem itemsBefore] reason] handedBack]].
  - intros (sinceSeparator & currentFold & hasRead & sinceIs & ->).
    rewrite afterItems_walk.
    destruct (itemStopped currentFold) eqn:stopped.
    + rewrite (stoppedList_more _ _ _ _ _ hasRead stopped).
      rewrite (itemStopped_outputs _ _ (hasRead_outputs _ _ hasRead))
        in stopped.
      rewrite positionFrom_stopped by exact stopped.
      eexists _, _. split; [apply hasRead_more, hasRead |].
      split; [| reflexivity].
      intros hasItems. rewrite concatReversed_cons, sinceIs
        by exact hasItems.
      reflexivity.
    + pose proof (readItems_represents chunk itemsNow sinceSeparator
        currentFold itemText [] hasRead sinceIs) as represents.
      rewrite app_nil_r in represents. exact represents.
  - intros ->. reflexivity.
  - intros (handedPieces & <- & ->). exists (chunk :: handedPieces).
    split; [apply concatReversed_cons | reflexivity].
Qed.

(** After any pieces, the list shows what it shows at the position after
    their text. So it shows the same read in pieces or whole. *)
Theorem listFold_reached (pieces : list (list Character)) :
  foldOutputs (fold_left foldMore pieces listFold)
  = foldOutputs (listAt (positionFrom [] [] (concat pieces))).
Proof.
  revert pieces.
  apply (outputs_byInvariant _
    (fun pieces => RepresentsList (positionFrom [] [] (concat pieces)))
    (fun text => foldOutputs (listAt (positionFrom [] [] text)))).
  - exists [], itemFold. split; [| split; [contradiction | reflexivity]].
    exists []. split; reflexivity.
  - intros pieces reached chunk represents.
    rewrite concat_app. cbn [concat]. rewrite app_nil_r, positionFrom_app.
    exact (representsList_more chunk _ _ represents).
  - intros pieces reached. apply representsList_outputs.
Qed.

(** What the list shows having read [text] whole. *)
Lemma listFold_whole (text : list Character) :
  foldOutputs (foldMore listFold text)
  = foldOutputs (listAt (positionFrom [] [] text)).
Proof.
  pose proof (listFold_reached [text]) as reachedShows.
  cbn [fold_left concat] in reachedShows. rewrite app_nil_r in reachedShows.
  exact reachedShows.
Qed.

(** When an item is read whole and the next text is all its own, so is any
    shorter text. *)
Lemma positionFrom_shorter (itemsSoFar : list Item)
    (shorter more : list Character) :
  positionFrom itemsSoFar [] (shorter ++ more)
    = inl (itemsSoFar, shorter ++ more) ->
  positionFrom itemsSoFar [] shorter = inl (itemsSoFar, shorter).
Proof.
  rewrite positionFrom_app.
  destruct (positionFrom itemsSoFar [] shorter)
    as [[itemsNow textNow] | [[itemsNow reason] sinceSeparator]]
    eqn:shorterIs; [| discriminate].
  intros laterIs. apply positionFrom_grows in shorterIs, laterIs.
  destruct shorterIs as [_ noneAdded]. destruct laterIs as [atMost _].
  destruct (noneAdded atMost) as [-> ->]. reflexivity.
Qed.

(** After a separator that an item was read before, the list reads the next
    item from its start. *)
Lemma positionFrom_joined (itemsBefore : list Item) (finished : Item)
    (joinedText lastText laterText : list Character) :
  positionFrom [] [] joinedText = inl (itemsBefore, lastText) ->
  itemStopped (foldMore itemFold lastText) = false ->
  readingAt (foldMore itemFold lastText) = inr finished ->
  positionFrom [] [] (joinedText ++ separator :: laterText)
  = positionFrom (finished :: itemsBefore) [] laterText.
Proof.
  intros joinedAt lastReadsOn lastReading.
  rewrite positionFrom_app, joinedAt. cbn [positionFrom].
  destruct (characterEqDec separator separator); [| contradiction].
  rewrite lastReadsOn, lastReading. reflexivity.
Qed.

(** When the list hands back the text since the separator after its items,
    the text before that separator makes those items. *)
Lemma items_beforeSeparator (text sinceSeparator : list Character)
    (lastItem : Item) (itemsBefore : list Item) :
  itemsAndText (positionFrom [] [] text)
    = (lastItem :: itemsBefore, sinceSeparator) ->
  exists beforeEnd : list Character,
    text = beforeEnd ++ sinceSeparator
    /\ fillingSoFar (listAt (positionFrom [] [] beforeEnd))
       = inr (rev (lastItem :: itemsBefore)).
Proof.
  intros itemsAre.
  destruct (positionFrom_lastItem text [] [])
    as [sinceStart | (finished & earlierItems & joinedText & lastText
         & sinceText & joinedIs & textIs & joinedAt & _ & lastReading)].
  - rewrite sinceStart in itemsAre. discriminate itemsAre.
  - rewrite joinedIs in itemsAre. injection itemsAre as <- <- <-.
    exists joinedText. split; [exact textIs |].
    rewrite joinedAt. cbn [listAt]. rewrite afterItems_soFar.
    apply readingAt_whole in lastReading. unfold runFold in lastReading.
    rewrite lastReading. reflexivity.
Qed.

(** When the list is at an item, there is a text before the item's, after
    which the list shows any shorter text of the item's as that item. *)
Lemma item_beforeText (text itemText : list Character)
    (itemsNow : list Item) :
  positionFrom [] [] text = inl (itemsNow, itemText) ->
  exists beforeItem : list Character,
    text = beforeItem ++ itemText
    /\ forall shorter more : list Character,
         itemText = shorter ++ more ->
         positionFrom [] [] (beforeItem ++ shorter)
         = inl (itemsNow, shorter).
Proof.
  intros positionIs.
  destruct (positionFrom_lastItem text [] [])
    as [sinceStart | (finished & itemsBefore & joinedText & lastText
         & sinceText & joinedIs & textIs & joinedAt & lastReadsOn
         & lastReading)].
  - rewrite positionIs in sinceStart. cbn [itemsAndText app] in sinceStart.
    injection sinceStart as -> ->.
    exists []. split; [reflexivity |].
    intros shorter more ->. apply positionFrom_shorter in positionIs.
    exact positionIs.
  - rewrite positionIs in joinedIs. cbn [itemsAndText] in joinedIs.
    injection joinedIs as -> ->.
    exists (joinedText ++ [separator]). rewrite <- app_assoc.
    split; [exact textIs |].
    intros shorter more sinceIs. rewrite <- app_assoc. cbn [app].
    rewrite (positionFrom_joined _ _ _ _ _ joinedAt lastReadsOn lastReading).
    rewrite textIs, (positionFrom_joined _ _ _ _ _ joinedAt lastReadsOn
      lastReading), sinceIs in positionIs.
    exact (positionFrom_shorter _ _ _ positionIs).
Qed.

(** The list keeps the last four fold laws, as a function of the text it
    has read. *)
Theorem listFold_lawfulByTextRead :
  let shownAt (text : list Character) :=
    foldOutputs (listAt (positionFrom [] [] text)) in
  LawfulByTextRead (fun text => fst (fst (shownAt text)))
    (fun text => snd (fst (shownAt text)))
    (fun text => snd (shownAt text)).
Proof.
  intros shownAt text more. unfold shownAt.
  pose proof (items_beforeSeparator text) as beforeSeparator.
  rewrite positionFrom_app.
  destruct (positionFrom [] [] text)
    as [[itemsNow itemText]
       | [[[| lastItem itemsBefore] reason] handedBack]] eqn:positionIs.
  - rewrite listAt_outputs. cbn [fst snd].
    destruct (lawful_byTextRead itemFold itemLawful itemText more)
      as (rejectionFinal & endFinal & _ & endFilling).
    pose proof (item_neverBoth itemText) as neverBoth.
    pose proof (positionFrom_stopped more itemsNow itemText) as staysAt.
    unfold itemStopped in staysAt.
    destruct (endsEarly (foldMore itemFold itemText)) eqn:early.
    + (* The item has ended early: the laws of the item fold, mapped. *)
      assert (notRejected :
        fillingRejected (foldMore itemFold itemText) = None).
      { destruct neverBoth as [notRejected | notEnded]; [assumption |].
        unfold endsEarly in early. rewrite notEnded in early. discriminate. }
      rewrite notRejected in *. rewrite staysAt by reflexivity.
      rewrite listAt_outputs, lawful_staysEarly by assumption. cbn [fst snd].
      split; [destruct itemsNow; contradiction |].
      split; [| split; [left; destruct itemsNow; reflexivity |]].
      * intros items back endedIs.
        destruct (fillingEnded (foldMore itemFold itemText))
          as [[value itemBack] |]; [| discriminate endedIs].
        cbn in endedIs. injection endedIs as <- <-.
        destruct (endFinal value itemBack eq_refl)
          as [laterEnded laterNotRejected].
        rewrite laterEnded, laterNotRejected.
        split; [reflexivity | destruct itemsNow; reflexivity].
      * intros items back endedIs.
        destruct (fillingEnded (foldMore itemFold itemText))
          as [[value itemBack] |]; [| discriminate endedIs].
        cbn in endedIs. injection endedIs as <- <-.
        destruct (endFilling value itemBack eq_refl)
          as (beforeEnd & itemTextIs & fillingIs).
        destruct (item_beforeText _ _ _ positionIs)
          as (beforeItem & textIs & shorterAt).
        exists (beforeItem ++ beforeEnd).
        rewrite <- app_assoc, <- itemTextIs. split; [exact textIs |].
        rewrite (shorterAt _ _ itemTextIs), listAt_outputs. cbn [fst].
        unfold runFold. rewrite fillingIs. reflexivity.
    + destruct (fillingRejected (foldMore itemFold itemText))
        as [reason |] eqn:rejected.
      * (* The item is rejected, and so is the first one's list; a later
           one ends the list. *)
        rewrite staysAt by reflexivity. rewrite listAt_outputs. cbn [fst snd].
        destruct (rejectionFinal ltac:(discriminate))
          as [[soFarReason soFarIs] _].
        destruct (item_staysRejected itemText more) as [stays notEarly].
        { rewrite rejected. discriminate. }
        rewrite notEarly.
        destruct (fillingRejected (foldMore itemFold (itemText ++ more)));
          [| contradiction].
        destruct itemsNow as [| lastItem itemsBefore].
        { split; [| split; [discriminate |];
                    split; [right; reflexivity | discriminate]].
          intros _. split; [| discriminate].
          exists soFarReason. unfold runFold. rewrite soFarIs. reflexivity. }
        split; [contradiction |].
        split; [| split; [left; reflexivity |]].
        -- intros items back endedIs. injection endedIs as <- <-.
           split; reflexivity.
        -- intros items back endedIs. injection endedIs as <- <-.
           exact (beforeSeparator _ _ _ eq_refl).
      * (* The item reads on. *)
        split; [destruct itemsNow; contradiction |].
        split; [destruct itemsNow; discriminate |].
        split; [right; destruct itemsNow; reflexivity |].
        destruct itemsNow; discriminate.
  - (* The first item made no filling at its separator. *)
    cbn. split; [intros _; split; [eexists; reflexivity | discriminate] |].
    split; [discriminate |].
    split; [right; reflexivity | discriminate].
  - (* A later item made no filling at its separator. *)
    unfold foldOutputs.
    cbn [listAt endedFold fillingSoFar fillingRejected fillingEnded fst snd].
    unfold concatReversed. cbn [rev app concat]. rewrite !app_nil_r.
    split; [contradiction |].
    split; [| split; [left; reflexivity |]].
    + intros items back endedIs. injection endedIs as <- <-.
      split; reflexivity.
    + intros items back endedIs. injection endedIs as <- <-.
      exact (beforeSeparator _ _ _ eq_refl).
Qed.

(** The list over a lawful item fold is lawful, for every separator. *)
Theorem listFold_lawful : Lawful listFold.
Proof.
  apply (lawful_byOutputsAt _
    (fun text => foldOutputs (listAt (positionFrom [] [] text)))).
  - exact listFold_reached.
  - exact listFold_lawfulByTextRead.
Qed.

(** At a position, the list has not rejected, and an end hands back only
    text at the end of [readLast]. *)
Definition StopsWithin
    (position : (list Item * list Character)
                + (list Item * list Character * list Character))
    (readLast : list Character) : Prop :=
  snd (fst (foldOutputs (listAt position))) = None
  /\ forall (items : list Item) (back : list Character),
       snd (foldOutputs (listAt position)) = Some (items, back) ->
       IsSuffix back readLast.

(** Once an item has been read, the list never rejects, and an end hands
    back only text since the separator after that item. *)
Lemma laterItem_stops (text : list Character) (lastItem : Item)
    (itemsBefore : list Item) (itemText : list Character) :
  StopsWithin (positionFrom (lastItem :: itemsBefore) itemText text)
    (separator :: itemText ++ text).
Proof.
  revert lastItem itemsBefore itemText.
  assert (atItem : forall (lastItem : Item) (itemsBefore : list Item)
                          (itemText : list Character),
    StopsWithin (inl (lastItem :: itemsBefore, itemText))
      (separator :: itemText)).
  { intros lastItem itemsBefore itemText. unfold StopsWithin.
    rewrite listAt_outputs. cbn [fst snd]. split; [reflexivity |].
    intros items back.
    destruct (lawful_byTextRead itemFold itemLawful itemText [])
      as (_ & _ & _ & endFilling).
    destruct (endsEarly (foldMore itemFold itemText)).
    - destruct (fillingEnded (foldMore itemFold itemText))
        as [[value itemBack] |]; [| discriminate].
      cbn. intros endedIs. injection endedIs as _ <-.
      destruct (endFilling value itemBack eq_refl)
        as (beforeEnd & itemTextIs & _).
      exists (separator :: beforeEnd). rewrite itemTextIs. reflexivity.
    - destruct (fillingRejected (foldMore itemFold itemText));
        [| discriminate].
      intros endedIs. injection endedIs as _ <-. exists []. reflexivity. }
  induction text as [| character laterText laterStops];
    intros lastItem itemsBefore itemText; cbn [positionFrom].
  - rewrite app_nil_r. apply atItem.
  - destruct (characterEqDec separator character) as [isSeparator |].
    + subst character.
      destruct (itemStopped (foldMore itemFold itemText));
        [apply atItem |].
      destruct (readingAt (foldMore itemFold itemText))
        as [reason | finished].
      * split; [reflexivity |]. unfold foldOutputs.
        cbn [listAt endedFold fillingEnded snd].
        unfold concatReversed. cbn [rev app concat]. rewrite app_nil_r.
        intros items back endedIs. injection endedIs as _ <-.
        exists []. reflexivity.
      * destruct (laterStops finished (lastItem :: itemsBefore) [])
          as [notRejected handsBack].
        split; [exact notRejected |].
        intros items back endedIs.
        destruct (handsBack items back endedIs) as [beforeBack laterIs].
        exists (separator :: itemText ++ beforeBack).
        cbn [app] in *. rewrite <- app_assoc, <- laterIs. reflexivity.
    + specialize (laterStops lastItem itemsBefore (itemText ++ [character])).
      rewrite <- app_assoc in laterStops. exact laterStops.
Qed.

Section KeepingItem.

(** The item fold keeps its fillings, and on texts without the separator
    shows a filling until it ends. *)
Context (itemKeeps : KeepsFillings itemFold) (itemHolds : HoldsBefore).

(** From an item that shows a filling, the list never rejects, and an end
    hands back only text read after the filling. The current item's text is
    [itemText], where it shows a filling, and [moreItem], and holds no
    separator. *)
Lemma fillingItem_stops (more : list Character) (itemsNow : list Item)
    (itemText moreItem : list Character) :
  (exists value : Item, runFold itemFold itemText = inr value) ->
  snd (breakOn [separator] (itemText ++ moreItem)) = [] ->
  StopsWithin (positionFrom itemsNow (itemText ++ moreItem) more)
    (moreItem ++ more).
Proof.
  intros itemFilling.
  assert (atItem : forall laterItem : list Character,
    StopsWithin (inl (itemsNow, itemText ++ laterItem)) laterItem).
  { intros laterItem. unfold StopsWithin. rewrite listAt_outputs.
    cbn [fst snd].
    destruct (itemKeeps itemText laterItem itemFilling)
      as [notRejected handsBack].
    rewrite notRejected.
    split; [destruct itemsNow; reflexivity |].
    intros items back.
    destruct (endsEarly (foldMore itemFold (itemText ++ laterItem)));
      [| destruct itemsNow; discriminate].
    destruct (fillingEnded (foldMore itemFold (itemText ++ laterItem)))
      as [[value itemBack] |]; [| discriminate].
    cbn. intros endedIs. injection endedIs as _ <-.
    exact (handsBack value itemBack eq_refl). }
  revert moreItem.
  induction more as [| character laterText laterStops];
    intros moreItem noSeparator; cbn [positionFrom].
  - rewrite app_nil_r. apply atItem.
  - destruct (characterEqDec separator character) as [isSeparator |].
    + subst character.
      destruct (itemStopped (foldMore itemFold (itemText ++ moreItem)))
        eqn:stopped.
      { rewrite <- app_assoc. apply atItem. }
      (* The item makes a filling at the separator, so it joins the
         list. *)
      assert (joins : exists finished : Item,
        readingAt (foldMore itemFold (itemText ++ moreItem)) = inr finished).
      { unfold itemStopped in stopped. unfold endsEarly in stopped.
        destruct (fillingRejected _); [discriminate |].
        unfold readingAt.
        destruct (itemHolds itemText moreItem noSeparator itemFilling)
          as [hasEnded | [value fillingIs]].
        - destruct (fillingEnded (foldMore itemFold (itemText ++ moreItem)))
            as [[value [| backHead backRest]] |];
            [exists value; reflexivity | discriminate | contradiction].
        - destruct (fillingEnded (foldMore itemFold (itemText ++ moreItem)))
            as [[endValue [| backHead backRest]] |];
            [exists endValue; reflexivity | discriminate |].
          exists value. exact fillingIs. }
      destruct joins as [finished readingIs]. rewrite readingIs.
      destruct (laterItem_stops laterText finished itemsNow [])
        as [notRejected handsBack].
      split; [exact notRejected |].
      intros items back endedIs.
      destruct (handsBack items back endedIs) as [beforeBack laterIs].
      exists (moreItem ++ beforeBack).
      cbn [app] in laterIs. rewrite <- app_assoc, <- laterIs. reflexivity.
    + rewrite <- app_assoc.
      replace (moreItem ++ character :: laterText)
        with ((moreItem ++ [character]) ++ laterText)
        by (rewrite <- app_assoc; reflexivity).
      apply laterStops.
      rewrite app_assoc, breakOn_character_app by exact noSeparator.
      cbn [breakOn isPrefixOf].
      destruct (characterEqDec separator character); [contradiction |].
      reflexivity.
Qed.

(** The list keeps its fillings, for every separator. The item fold has to
    be lawful and to keep its fillings
    ([ListFoldExamples.listFold_keeping_needsLawful],
    [ListFoldExamples.listFold_keeping_needsKeeping]), and [HoldsBefore] is
    needed too ([listFold_keepsFillings_onlyIf]). *)
Theorem listFold_keepsFillings : KeepsFillings listFold.
Proof.
  intros text more [items listFilling].
  pose proof (listFold_whole text) as shownAt.
  pose proof (listFold_whole (text ++ more)) as shownLater.
  rewrite positionFrom_app in shownLater.
  unfold runFold in listFilling.
  injection shownAt as soFarIs _ _. rewrite listFilling in soFarIs.
  destruct (positionFrom [] [] text)
    as [[itemsNow itemText]
       | [[[| lastItem itemsBefore] reason] handedBack]] eqn:positionIs;
    [| discriminate soFarIs | discriminate soFarIs].
  cbn [listAt] in soFarIs. rewrite afterItems_soFar in soFarIs.
  assert (itemFilling :
    exists value : Item, runFold itemFold itemText = inr value).
  { unfold runFold.
    destruct (fillingSoFar (foldMore itemFold itemText)) as [reason | value];
      [discriminate soFarIs | exists value; reflexivity]. }
  (* The item has not stopped at its filling. *)
  assert (readsOn : itemStopped (foldMore itemFold itemText) = false).
  { destruct (itemKeeps itemText [] itemFilling) as [notRejected handsBack].
    rewrite app_nil_r in notRejected, handsBack.
    unfold itemStopped, endsEarly. rewrite notRejected.
    destruct (fillingEnded (foldMore itemFold itemText))
      as [[value [| backHead backRest]] |]; try reflexivity.
    destruct (handsBack value (backHead :: backRest) eq_refl)
      as [beforeBack noText].
    destruct beforeBack; discriminate noText. }
  destruct (fillingItem_stops more itemsNow itemText [] itemFilling)
    as [notRejected handsBack].
  { rewrite app_nil_r.
    exact (positionFrom_noSeparator text [] _ [] _ eq_refl positionIs
             readsOn). }
  rewrite app_nil_r, <- shownLater in notRejected, handsBack.
  split; [exact notRejected | exact handsBack].
Qed.

End KeepingItem.

End LawfulItem.

End ListFold.

(** ** It commutes with mapping *)

Section ListFoldMapped.

(** [Mapped] is the type of the mapped items. *)
Context {Character Item Mapped : Type} `{CharacterEq Character}.

(** The map over the items. *)
Context (change : Item -> Mapped).

(** The separator between two items. *)
Context (separator : Character).

(** Whether an item has stopped doesn't change under mapping. *)
Lemma itemStopped_mapped (currentFold : FillingFold Character Item)
    (mappedCurrent : FillingFold Character Mapped) :
  ShowsMapped change currentFold mappedCurrent ->
  itemStopped mappedCurrent = itemStopped currentFold.
Proof.
  intros currentMapped. unfold itemStopped.
  rewrite (endsEarly_mapped _ _ _ currentMapped).
  destruct (showsMapped_outputs _ _ _ currentMapped)
    as (_ & rejectedIs & _).
  rewrite rejectedIs. reflexivity.
Qed.

(** The map of the items so far, followed by the map of the last one, is the
    map of them all. *)
Lemma withItems_mapped (itemsSoFar : list Item) (lastItem : Item) :
  withItems (map change itemsSoFar) (change lastItem)
  = map change (withItems itemsSoFar lastItem).
Proof. unfold withItems. rewrite map_rev. reflexivity. Qed.

(** A list ended before a rejected item commutes with mapping. *)
Lemma endedAtItems_mapped (items : list Item)
    (handedBack : list (list Character))
    (rejectedItemFold : FillingFold Character Item)
    (mappedRejected : FillingFold Character Mapped) :
  ShowsMapped change rejectedItemFold mappedRejected ->
  ShowsMapped (map change) (endedAtItems items handedBack rejectedItemFold)
    (endedAtItems (map change items) handedBack mappedRejected).
Proof.
  intros rejectedMapped pieces.
  induction pieces as [| piece laterPieces laterSame]
    in handedBack, rejectedItemFold, mappedRejected, rejectedMapped |- *;
    cbn [fold_left].
  - unfold foldOutputs.
    cbn [endedAtItems fillingSoFar fillingRejected fillingEnded].
    destruct (showsMapped_outputs _ _ _ rejectedMapped) as (soFarIs & _).
    rewrite soFarIs.
    destruct (fillingSoFar rejectedItemFold); cbn; [reflexivity |].
    rewrite map_app. reflexivity.
  - exact (laterSame _ _ _ (showsMapped_more _ _ _ piece rejectedMapped)).
Qed.

(** A list stopped at its current item commutes with mapping. *)
Lemma stoppedList_mapped (itemsSoFar : list Item)
    (sinceSeparator : list (list Character))
    (currentFold : FillingFold Character Item)
    (mappedCurrent : FillingFold Character Mapped) :
  ShowsMapped change currentFold mappedCurrent ->
  ShowsMapped (map change) (stoppedList itemsSoFar sinceSeparator currentFold)
    (stoppedList (map change itemsSoFar) sinceSeparator mappedCurrent).
Proof.
  intros currentMapped. unfold stoppedList.
  rewrite (endsEarly_mapped _ _ _ currentMapped).
  destruct (endsEarly currentFold);
    [apply (showsMapped_through change);
       [apply withItems_mapped | exact currentMapped] |].
  destruct itemsSoFar as [| lastItem itemsBefore]; cbn [map].
  - apply (showsMapped_through change);
      [exact (withItems_mapped []) | exact currentMapped].
  - change (change lastItem :: map change itemsBefore)
      with (map change (lastItem :: itemsBefore)).
    rewrite <- map_rev. apply endedAtItems_mapped, currentMapped.
Qed.

Section MappedItem.

(** The item fold, and a fold that shows its map. *)
Context (itemFold : FillingFold Character Item)
  (mappedItem : FillingFold Character Mapped).
Context (itemMapped : ShowsMapped change itemFold mappedItem).

(** What two walks through one chunk give, over a fold and over its map:
    the items so far mapped, the same text, and a current item's fold that
    shows the map; or two stopped lists, the one showing the map of the
    other. *)
Definition WalksMapped
    (walked : (list Item * list (list Character) * FillingFold Character Item)
              + FillingFold Character (list Item))
    (mappedWalked :
      (list Mapped * list (list Character) * FillingFold Character Mapped)
      + FillingFold Character (list Mapped)) : Prop :=
  match walked, mappedWalked with
  | inl (itemsNow, sinceNow, foldNow),
    inl (mappedItems, mappedSince, mappedNow) =>
      mappedItems = map change itemsNow
      /\ mappedSince = sinceNow
      /\ ShowsMapped change foldNow mappedNow
  | inr listStopped, inr mappedStopped =>
      ShowsMapped (map change) listStopped mappedStopped
  | _, _ => False
  end.

(** The walk through a chunk commutes with mapping. *)
Lemma readItems_mapped (chunk : list Character) (itemsSoFar : list Item)
    (sinceSeparator : list (list Character))
    (currentFold : FillingFold Character Item)
    (mappedCurrent : FillingFold Character Mapped)
    (beforeSeparator : list Character) :
  ShowsMapped change currentFold mappedCurrent ->
  WalksMapped
    (readItems separator itemFold itemsSoFar sinceSeparator currentFold
       beforeSeparator chunk)
    (readItems separator mappedItem (map change itemsSoFar) sinceSeparator
       mappedCurrent beforeSeparator chunk).
Proof.
  revert itemsSoFar sinceSeparator currentFold mappedCurrent beforeSeparator.
  induction chunk as [| character laterText laterMapped];
    intros itemsSoFar sinceSeparator currentFold mappedCurrent beforeSeparator
      currentMapped;
    pose proof (showsMapped_more _ _ _ beforeSeparator currentMapped)
      as beforeMapped;
    cbn [readItems].
  - split; [reflexivity |]. split; [reflexivity | exact beforeMapped].
  - destruct (characterEqDec separator character);
      [| apply laterMapped; exact currentMapped].
    rewrite (itemStopped_mapped _ _ beforeMapped),
      (readingAt_mapped _ _ _ beforeMapped).
    destruct (itemStopped (foldMore currentFold beforeSeparator));
      [apply showsMapped_more, stoppedList_mapped, beforeMapped |].
    destruct (readingAt (foldMore currentFold beforeSeparator))
      as [reason | finished]; cbn [mapFilling].
    + destruct itemsSoFar as [| lastItem itemsBefore]; cbn [map];
        intros pieces.
      * unfold rejectedFold. rewrite !rejectedWith_reached. reflexivity.
      * rewrite !endedFold_reached.
        change (change lastItem :: map change itemsBefore)
          with (map change (lastItem :: itemsBefore)).
        rewrite <- map_rev. reflexivity.
    + rewrite (itemStopped_mapped _ _ itemMapped).
      destruct (itemStopped itemFold).
      * apply showsMapped_more.
        exact (stoppedList_mapped (finished :: itemsSoFar) _ _ _ itemMapped).
      * exact (laterMapped (finished :: itemsSoFar) _ _ _ [] itemMapped).
Qed.

(** A list with its items so far and its current item commutes with
    mapping. *)
Lemma afterItems_mapped (itemsSoFar : list Item)
    (sinceSeparator : list (list Character))
    (currentFold : FillingFold Character Item)
    (mappedCurrent : FillingFold Character Mapped) :
  ShowsMapped change currentFold mappedCurrent ->
  ShowsMapped (map change)
    (afterItems separator itemFold itemsSoFar sinceSeparator currentFold)
    (afterItems separator mappedItem (map change itemsSoFar) sinceSeparator
       mappedCurrent).
Proof.
  intros currentMapped pieces.
  induction pieces as [| piece laterPieces laterSame]
    in itemsSoFar, sinceSeparator, currentFold, mappedCurrent, currentMapped
      |- *;
    pose proof (stoppedList_mapped itemsSoFar sinceSeparator _ _
      currentMapped) as stoppedMapped;
    cbn [fold_left].
  - unfold afterItems. rewrite (itemStopped_mapped _ _ currentMapped).
    destruct (itemStopped currentFold); [exact (stoppedMapped []) |].
    unfold foldOutputs.
    cbn [readingList fillingSoFar fillingRejected fillingEnded].
    destruct (showsMapped_outputs _ _ _ currentMapped) as (soFarIs & _).
    rewrite soFarIs.
    destruct (fillingSoFar currentFold); cbn [mapFilling mapOutputs];
      [reflexivity |].
    rewrite withItems_mapped. reflexivity.
  - rewrite !afterItems_walk, (itemStopped_mapped _ _ currentMapped).
    destruct (itemStopped currentFold);
      [exact (stoppedMapped (piece :: laterPieces)) |].
    pose proof (readItems_mapped piece itemsSoFar sinceSeparator _ _ []
      currentMapped) as walksMapped.
    destruct (readItems separator itemFold itemsSoFar sinceSeparator
      currentFold [] piece)
      as [[[itemsNow sinceNow] foldNow] | listStopped];
      destruct (readItems separator mappedItem (map change itemsSoFar)
        sinceSeparator mappedCurrent [] piece)
        as [[[mappedItems mappedSince] mappedNow] | mappedStopped];
      cbn [WalksMapped listAfterWalk] in *; try contradiction.
    + destruct walksMapped as (-> & -> & nowMapped).
      exact (laterSame _ _ _ _ nowMapped).
    + exact (walksMapped laterPieces).
Qed.

(** [listFold] commutes with mapping: [listFold] of a fold that shows the
    map of the item fold shows the map of [listFold] of the item fold. No
    fold need be lawful. The hypothesis is needed: the whole reading of a
    text without the separator is that of its one item, so the claim fails
    when the mapped fold makes anything but the map of it. *)
Theorem listFold_mapped :
  ShowsMapped (map change) (listFold separator itemFold)
    (listFold separator mappedItem).
Proof. exact (afterItems_mapped [] [] _ _ itemMapped). Qed.

End MappedItem.

End ListFoldMapped.

(** ** Worked examples

    The experiment [combinator-fold-examples] evaluates the library's
    [listFold] over the same folds on the same pieces, with the same
    results. *)

Module ListFoldExamples.
Import Ascii String.
Import FoldExamples TextReadFoldExamples SpanFoldExamples ValidateFoldExamples.

(** The second item, [abcd], has ended at [ab], before any separator, so
    the list ends there, handing back [cd]. Its whole reading follows the
    item's fold as it reads the separator and more. It is the same with
    [ab;abcd;b] read whole. *)
Example item_ends_early :
  (* Items read by the fold that ends at [ab]. *)
  let itemsList : FillingFold ascii (list (list ascii)) :=
    listFold ";"%char endsAtAb in
  let afterEnd : FillingFold ascii (list (list ascii)) :=
    foldMore itemsList (textOf "ab;abcd") in
  let endItems : list (list ascii) := map textOf ["ab"; "ab"]%string%list in
  (foldOutputs afterEnd,
   foldOutputs (foldMore afterEnd (textOf ";")),
   foldOutputs (foldMore (foldMore afterEnd (textOf ";")) (textOf "b")),
   foldOutputs (foldMore itemsList (textOf "ab;abcd;b")))
  = ((inr (map textOf ["ab"; "abcd"]%string%list), None,
      Some (endItems, textOf "cd")),
     (inl (textOf "odd"), None, Some (endItems, textOf "cd;")),
     (inr (map textOf ["ab"; "abcd;b"]%string%list), None,
      Some (endItems, textOf "cd;b")),
     (inr (map textOf ["ab"; "abcd;b"]%string%list), None,
      Some (endItems, textOf "cd;b"))).
Proof. reflexivity. Qed.

(** The second item, [a], is no filling when the separator after it comes,
    so the list ends at the item before it, handing back the text from the
    separator before [a]. Its whole reading is the reason of [a], which
    stays as more is read. *)
Example item_no_filling_at_separator :
  (* Items read by the fold that ends at [ab]. *)
  let itemsList : FillingFold ascii (list (list ascii)) :=
    listFold ";"%char endsAtAb in
  let afterFirst : FillingFold ascii (list (list ascii)) :=
    foldMore itemsList (textOf "ab;a") in
  (foldOutputs afterFirst,
   foldOutputs (foldMore afterFirst (textOf ";b")),
   foldOutputs (foldMore (foldMore afterFirst (textOf ";b")) (textOf "c")))
  = ((inl (textOf "odd"), None, None),
     (inl (textOf "odd"), None, Some ([textOf "ab"]%list, textOf ";a;b")),
     (inl (textOf "odd"), None, Some ([textOf "ab"]%list, textOf ";a;bc"))).
Proof. reflexivity. Qed.

(** Two runs of a's and b's, and then an item [xa], which its fold rejects:
    the list ends at the items before it, handing back the text from the
    separator before [x]. *)
Example later_item_rejected :
  (* Items that are runs of a's and b's. *)
  let itemsList : FillingFold ascii (list (list ascii)) :=
    listFold ";"%char lettersAB in
  let afterTwo : FillingFold ascii (list (list ascii)) :=
    foldMore itemsList (textOf "ab;b") in
  let twoItems : list (list ascii) := map textOf ["ab"; "b"]%string%list in
  (foldOutputs afterTwo,
   foldOutputs (foldMore afterTwo (textOf ";xa")),
   foldOutputs (foldMore (foldMore afterTwo (textOf ";xa")) (textOf ";b")))
  = ((inr twoItems, None, None),
     (inl (textOf "unexpected 'x', expecting a or b"), None,
      Some (twoItems, textOf ";xa")),
     (inl (textOf "unexpected 'x', expecting a or b"), None,
      Some (twoItems, textOf ";xa;b"))).
Proof. reflexivity. Qed.

(** The item fold has to be lawful: with the unlawful [rejectsTrailingA],
    reading [a] then [b] rejects, while reading [ab] at once doesn't. *)
Theorem listFold_needsLawful :
  ~ Lawful (listFold ";"%char rejectsTrailingA).
Proof.
  intros lawful.
  destruct (lawful [textOf "a"]%list (textOf "b")) as [chunking _].
  vm_compute in chunking. discriminate chunking.
Qed.

(** Every text as itself, except at a first chunk that begins with x: there
    the fold has ended at the empty text, handing back the chunk, and the
    next chunk it reads makes it reject. So its end isn't final, and it is
    not lawful. *)
Definition endsBeforeX : FillingFold ascii (list ascii) :=
  MkFillingFold (inr []%list) None None
    (fun chunk =>
       if isPrefixOf (textOf "x") chunk
       then MkFillingFold (inl (textOf "an x")) None (Some ([]%list, chunk))
              (fun _ => rejectedFold (textOf "read on after its end"))
       else foldMore textFold chunk).

(** An item fold that holds its fillings is not enough when it is not
    lawful: the list over [endsBeforeX] shows the filling [a] at [a], and
    rejects at [a;x;b], where the item [x] has ended and its fold reads
    [;b] on. *)
Theorem listFold_keeping_needsLawful :
  HoldsFillings endsBeforeX
  /\ ~ KeepsFillings (listFold ";"%char endsBeforeX).
Proof.
  split.
  - (* Any fold that, read whole, ends at a text that begins with x, and
       otherwise shows the text, holds its fillings. *)
    assert (holds : forall shownFold : FillingFold ascii (list ascii),
      (forall text : list ascii,
         foldOutputs (foldMore shownFold text)
         = if isPrefixOf (textOf "x") text
           then (inl (textOf "an x"), None, Some ([]%list, text))
           else (inr text, None, None)) ->
      HoldsFillings shownFold).
    { intros shownFold shows.
      split; intros text more [value fillingIs];
        pose proof (shows text) as shownAt;
        pose proof (shows (text ++ more)%list) as shownLater;
        unfold runFold in *;
        destruct (isPrefixOf (textOf "x") text) eqn:startsX;
        injection shownAt as soFarIs _ _;
        rewrite fillingIs in soFarIs; try discriminate soFarIs;
        destruct (isPrefixOf (textOf "x") (text ++ more)) eqn:laterStartsX;
        injection shownLater as laterSoFar laterRejected laterEnded;
        rewrite ?laterSoFar, ?laterRejected, ?laterEnded.
      - split; [reflexivity |]. intros endValue back endedIs.
        injection endedIs as _ <-.
        (* A text that begins with x only once more is read is empty. *)
        destruct text as [| textHead textRest];
          [exists []%list; reflexivity |].
        cbn in startsX, laterStartsX. rewrite startsX in laterStartsX.
        discriminate laterStartsX.
      - split; [reflexivity | discriminate].
      - left. discriminate.
      - right. eexists. reflexivity. }
    apply holds. intros text. cbn [endsBeforeX foldMore].
    destruct (isPrefixOf (textOf "x") text); [reflexivity |].
    pose proof (wholeFold_shows (@inr (list ascii) (list ascii))
      [text]%list) as textShown.
    cbn [fold_left List.concat] in textShown. rewrite app_nil_r in textShown.
    exact textShown.
  - intros keeps.
    destruct (keeps (textOf "a") (textOf ";x;b")) as [notRejected _].
    { exists [textOf "a"]%list. reflexivity. }
    vm_compute in notRejected. discriminate notRejected.
Qed.

(** The lawful fold that shows every text as itself and, having read 2
    characters, has ended at the first of them. *)
Definition endsAfterOne : FillingFold ascii (list ascii) :=
  foldByTextRead inr (fun _ => None)
    (fun text =>
       match text with
       | firstCharacter :: secondCharacter :: textRest =>
           Some ([firstCharacter]%list, secondCharacter :: textRest)
       | _ => None
       end)
    []%list.

(** A lawful item fold that shows a filling until it ends, on every text, is
    not enough when it doesn't keep its fillings: the list over
    [endsAfterOne] shows the filling [ab] at [ab], and has ended there at
    [a], handing back [b], which was read before the filling. *)
Theorem listFold_keeping_needsKeeping :
  Lawful endsAfterOne /\ HoldsBefore ";"%char endsAfterOne
  /\ ~ KeepsFillings (listFold ";"%char endsAfterOne).
Proof.
  split.
  { apply foldByTextRead_lawful. intros text more.
    split; [contradiction |].
    split; [| split; [left; reflexivity |]];
      destruct text as [| firstCharacter [| secondCharacter textRest]];
      try discriminate; intros value back endedIs;
      injection endedIs as <- <-.
    - split; reflexivity.
    - exists [firstCharacter]%list. split; reflexivity. }
  split.
  - intros text more _ _. right. exists (text ++ more)%list. reflexivity.
  - intros keeps.
    destruct (keeps (textOf "ab") []%list) as [_ handsBack].
    { exists [textOf "ab"]%list. reflexivity. }
    destruct (handsBack [textOf "a"]%list (textOf "b") eq_refl)
      as [beforeBack noText].
    destruct beforeBack; discriminate noText.
Qed.

End ListFoldExamples.
