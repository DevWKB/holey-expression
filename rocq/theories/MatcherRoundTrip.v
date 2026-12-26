(** * The round trip: matching a rendering gives back its fillings

    On a delimited schema whose empty holes are each read by a fold that
    agrees, until they end ([FoldsAgreeUntilEnded]), with the tests'
    delimited fold up to their first delimiter, matching a rendering of
    the schema, then finishing, gives back the fillings, however the
    input is split ([matchIncrementalWith_round_trip]); with every
    placeholder the unit, a delimited schema matches
    ([delimited_matches]). Matching a proper prefix of the rendering, in
    any non-empty pieces and with no finish, is partial
    ([matchIncrementalWith_prefix_partial]). On a schema where no empty
    index repeats, any input that starts with what the schema renders
    before its first ambiguous hole, in any non-empty pieces, fails with
    that hole's message, and so does its finish
    ([matchIncrementalWith_ambiguous]). On a schema where an empty
    index comes before any ambiguous hole ([stopBeforeAmbiguous]), with
    that index read by a fold that rejects whatever it reads, any input
    that starts with what the schema renders before the index's first
    occurrence, in any non-empty pieces, fails with that rejection, and
    so does its finish ([matchIncrementalWith_rejected]). The four
    proofs go by one induction through the matcher's nodes and runs
    ([node_reads]), over any claim about the match at a position and the
    characters the schema renders from there up to its first ambiguous
    hole or stop hole ([charactersBeforeStop]), that a literal, an empty
    hole read by the delimited fold, the failure at the first ambiguous
    hole and the match at a stop hole keep, that moves to a match that is
    the same on every first text, and, when no hole is
    ambiguous and no stop hole occurs, an empty hole read to the end of
    input and the done match. The stop holes are given empty holes where the
    walk stops, whatever follows; the rejection proof gives the rejected
    index, the other three none. The walk carries, from position to
    position, whether a stop comes before any ambiguous hole: from where
    it stands, just as from the start. So it meets an ambiguous hole only
    when no stop comes first from the start. The walk takes any folds,
    and asks its facts about holes (read by a fold that agrees with the
    delimited fold until they end, defined, the filling ending at its
    delimiter, the rejection accepting its prefixes, the read-back law)
    only of the holes it reaches, before any stop hole ([ReachedHole]).
    The
    round trip's claim is that the match ahead reads those characters
    ([ReadsAhead]); the prefix claim, that it is partial on every proper
    prefix of them ([PartialAhead]); the failure claim, that it fails at
    the first ambiguous hole on every input that starts with them
    ([FailsAhead]); the rejection claim, that it fails with the
    rejection on every such input. Its steps:
    - the delimited fold, fed a filling and its delimiter in any chunks,
      reads on until the chunk that completes the delimiter, and there
      ends with the filling, handing back the delimiter and the rest of
      that chunk;
    - [fillEmptyHoles], the props as the matcher leaves them, each index
      filled at its first empty occurrence; filling holes leaves every
      delimiter found as it is;
    - [firstDelimiter], the delimiter at an index's first empty
      occurrence, which the fold of that index is given;
    - a literal read from a first text that may be empty, and the
      characters of joined texts;
    - the characters a schema renders from a position on, up to its
      first ambiguous hole, which the delimiter found there starts; the
      search for a delimiter reads only the kinds of the holes ahead; and
      the cut of the input where a literal or a filling and its
      delimiter end ([pieces_cut]);
    - [SchemaAt], where the match stands in the schema: the holes behind
      it, the occurrences of empty holes among them with their
      delimiters, and no ambiguous hole behind it; its steps, and what
      holds at the hole it stands at: at the first ambiguous hole, when
      no empty index repeats, the matcher finds it empty with no
      delimiter, and fails;
    - a literal, and an empty hole read by the delimited fold, each cut
      where it ends ([lit_cut], [scan_cut]), a cut carrying either claim
      back across it ([CutsTo]), and the fold reading on while short of
      its delimiter ([scan_reading]);
    - a literal, and an empty hole read by the delimited fold, each
      reading the characters ahead: the fold ends at a non-empty
      delimiter, and reads to the end of input at the empty one;
    - the same two, each partial on every proper prefix: inside the
      literal, or short of the end of the delimiter, the match waits;
    - the same two, each carrying the failure back across its cut,
      whatever input follows; a failed match stays failed;
    - the scan by a fold that agrees with the delimited fold until they
      end is the same as the delimited fold's ([resultsRelate_scanFrom]),
      and a match the same as another on every first text cuts to it on
      the same text ([cutsTo_same]), so each claim moves across;
    - the scan of a hole whose fold rejects whatever it reads fails on
      its first text, and stays failed ([scan_fails_rejecting]);
    - every ambiguous hole ahead lies ahead and is empty
      ([ambiguous_ahead]), so a hole the walk reaches is before the
      first ambiguous hole, which occurs once ([reached_before]): a hole
      up to which an index has not occurred lies before that index's
      first occurrence ([before_first_occurrence]). Likewise, a hole the
      walk that stops at the rejected index reaches is before that
      index, at any of its occurrences ([reached_before_rejected]).

    Each hypothesis is needed:
    - the filling ends at the first occurrence of its delimiter.
      Otherwise the fold ends early: with the filling [a-b] and the
      delimiter [-], it ends after [a];
    - the rejection accepts every prefix of the filling. Otherwise the
      fold rejects: a rejection of [a] rejects the filling [ab] on its
      first chunk;
    - while the fold reads on, the delimiter is empty, or not all of the
      filling and the delimiter is read. Otherwise the fold has ended:
      with the delimiter [-], having read [ab-], it doesn't read on;
    - where the fold ends, the delimiter is not empty: the empty
      delimiter is never found, and the fold ends only at the end of
      input;
    - the text known to be filling, read past the delimiter, is within
      the filling only when the delimiter is not empty. With the empty
      delimiter nothing is held back: having read [ab] with the filling
      [a], the text known to be filling is [ab]. Matching a rendering
      never reads past such a filling: a hole's delimiter is empty only
      when no characters follow the hole in the rendering
      ([delimiter_rest]);
    - a literal read in the piece [piece] after a first text still wants
      some of [piece]. Otherwise the literal is read whole earlier, and
      the match after it starts on the empty input: with the literal
      [ab], the first text [ab] and the piece [c], the match after it is
      started on the empty input and then fed [c], which differs from
      starting it on [c] when it fails on the empty input;
    - the characters of joined texts, and so of a rendering, are the
      joined characters only under the append and unit laws of
      [toCharacters]: one that drops a character on append breaks it;
    - an empty delimiter is followed by nothing only when [isUnit] holds
      exactly of the texts with no characters. Otherwise a literal that
      is not a unit but has no characters stops the search: it is the
      delimiter [""], with more text after it;
    - the round trip and the prefix claim need a schema with no
      ambiguous hole: in [empty 1 +> empty 2], hole 1 has no delimiter,
      and the match fails there;
    - at the first ambiguous hole the match fails only when no empty
      index repeats. On [empty 1 +> "a" +> empty 2 +> empty 1], the
      ambiguous hole is 2, but the matcher has filled 1 by then, finds a
      delimiter, and reads on. On [empty 1 +> "-" +> empty 2 +> "-" +>
      empty 1 +> empty 3], the ambiguous hole is the second 1, which the
      matcher reads as a literal;
    - the hole the match stands at is defined only when every index of
      the structure is: the matcher fails at an undefined one;
    - a repeated empty index, read back as a literal, has its
      placeholder's characters only under the read-back law: a
      [fillingToText] that drops its last character breaks it on
      ["a" +> empty 1 +> "b" +> empty 1 +> "c"];
    - the input is cut in a piece only when no piece is empty: an empty
      piece would hold the end of a literal and none of its text;
    - the fold read to the end of input gives the filling only when
      nothing follows it: with the empty delimiter, the filling [a] and
      the input [ab], the filling read is [ab];
    - the round trip needs non-empty pieces: an empty piece ends the
      input. On ["a" +> empty 1 +> "b"] with the filling [x], the pieces
      [a], [""] and [xb] end hole 1 with the empty filling, and [b]
      fails at the end of input. The prefix claim needs them too: the
      pieces [a] and [""] fail at [b];
    - the prefix claim needs a proper prefix: on a schema that ends with
      a literal, the whole rendering is done before any finish;
    - each empty hole the walk reaches is read by a fold that agrees with
      the delimited fold until they end. A fold that ends after one
      character does not, and ends early: with the filling [xy] it ends
      after [x]. The counterexamples of [FoldsAgreeOnPieces] show that
      each part of the agreement is needed. A reason for an ended fold is
      free: it shows only once the fold has ended
      ([readFrom_agreeUntilEnded]);
    - the failure claim asks its facts only of the holes before the
      first ambiguous hole, and each of them is needed there. On
      ["a" +> empty 1 +> "-" +> empty 2 +> empty 3], an undefined hole
      before 2 fails as undefined first; hole 1 read by a fold that ends
      after one character, with the filling [xy], ends after [x], and
      the literal [-] meets [y];
    - the failure claim needs the input to start with all the characters
      before the first ambiguous hole: on that schema, with the filling
      [x], the input [ax] is partial;
    - the failure claim needs neither the read-back law, since no empty
      index repeats, nor the first two text laws, since its input is
      stated as characters;
    - a stop hole is empty: a filled one is read as a literal, not
      stopped at, so the walk goes past it, where no hole counts as
      reached and it has no facts about holes;
    - the walk reaches an empty delimiter or the end of the schema only
      when no stop hole occurs: the claim at a stop hole, such as a
      failure there, need not hold at the done match;
    - the walk asks no empty index to occur once at an ambiguous hole,
      nor the claim to hold there, when a stop comes first: it never
      gets past the stop hole;
    - the rejection claim needs the rejected index empty, with no
      ambiguous hole up to and including its first occurrence. An
      ambiguous hole before it fails first: on ["a" +> empty 1 +>
      empty 2 +> "." +> empty 3], with 2 rejected, the match fails at
      hole 1 as ambiguous. A filled index is read as a literal, and its
      fold is never called;
    - the rejection claim needs its fold to reject whatever it reads: a
      fold that reads on keeps the match partial;
    - the rejection claim asks its facts only of the holes before the
      rejected index, and needs the read-back law for them: a later
      occurrence of a repeated index before it is read as a literal;
    - the rejection claim needs no fact about the holes after the
      rejected index, which the match never reaches, so ambiguous holes
      and any folds may come after it.

    Type parameters: [Character] is the type of the characters of the
    input, [Text] the type of the text between holes, and [Filling] the
    type of the fillings. *)

From Stdlib Require Import NArith List Bool Arith Lia.
From Stdlib Require String.
From HoleyExp Require NatMap NatSet.
From HoleyExp Require Import HExp Reachable RenderingAndSchemas Folds
  Matcher MatcherFunction MatcherFunctionViews MatcherRejection Renaming.
Import ListNotations.

(** ** The delimited fold on a filling and its delimiter *)

Section DelimitedFoldOnFilling.
Context {Character : Type} `{CharacterEq Character}.

(** The reason the fold's whole reading gives once it has ended. *)
Context (pastDelimiter : list Character).
(** Why a text known to be filling is rejected, if it is. *)
Context (rejection : list Character -> option (list Character)).
(** The delimiter, and the filling it ends. *)
Context (delimiterText filling : list Character).

(** The filling ends where the delimiter first occurs. *)
Hypothesis endsAtDelimiter :
  delimiterSplit delimiterText (filling ++ delimiterText)
  = (filling, delimiterText).
(** The rejection accepts every prefix of the filling. *)
Hypothesis acceptsFilling : forall prefix : list Character,
  IsPrefix prefix filling -> rejection prefix = None.

(** With a non-empty delimiter, the filling, the delimiter and any text
    after it split at the delimiter into the filling and the rest. *)
Lemma delimiterSplit_past (extra : list Character) :
  delimiterText <> [] ->
  delimiterSplit delimiterText (filling ++ delimiterText ++ extra)
  = (filling, delimiterText ++ extra).
Proof.
  intros delimiterNotNil.
  pose proof endsAtDelimiter as splitIs.
  rewrite (delimiterSplit_nonempty _ _ delimiterNotNil) in splitIs.
  rewrite (delimiterSplit_nonempty _ _ delimiterNotNil).
  assert (foundIn : snd (breakOn delimiterText (filling ++ delimiterText))
                    <> []) by (rewrite splitIs; exact delimiterNotNil).
  rewrite app_assoc, (breakOn_extend _ _ extra foundIn), splitIs.
  reflexivity.
Qed.

(** Read up to the filling, its delimiter and anything after, the text
    the fold knows to be filling is a prefix of the filling, unless the
    delimiter is empty and text past the filling is read. *)
Lemma certainText_within_filling (textSoFar extra : list Character) :
  delimiterText <> [] \/ extra = [] ->
  IsPrefix textSoFar (filling ++ delimiterText ++ extra) ->
  IsPrefix (certainText delimiterText textSoFar) filling.
Proof.
  intros someDelimiter isPrefix.
  assert (wholeIsPrefix : IsPrefix (filling ++ delimiterText)
                            (filling ++ delimiterText ++ extra))
    by (exists extra; rewrite app_assoc; reflexivity).
  destruct (Nat.le_gt_cases (length textSoFar)
              (length (filling ++ delimiterText))) as [shortText | longText].
  - (* Within the filling and the delimiter. *)
    pose proof (isPrefix_by_length _ _ _ isPrefix wholeIsPrefix shortText)
      as withinWhole.
    destruct (delimiterRead delimiterText textSoFar) eqn:isRead.
    + rewrite (delimiterRead_only_at_end _ _ endsAtDelimiter _ withinWhole
                 isRead), (certainText_whole _ _ endsAtDelimiter).
      exists []. rewrite app_nil_r. reflexivity.
    + destruct withinWhole as [afterText afterIs].
      apply app_eq_app in afterIs
        as [middle [[fillingIs afterTextIs] | [textIs delimiterIs]]].
      * (* No further than the filling: the text known to be filling is
           a prefix of the text read. *)
        destruct (certainText_prefix delimiterText textSoFar)
          as [heldText heldIs].
        rewrite fillingIs. exists (heldText ++ middle).
        rewrite app_assoc, <- heldIs. reflexivity.
      * (* Into the delimiter: the part of it read is held back. *)
        subst textSoFar.
        assert (notSplit : snd (delimiterSplit delimiterText
                                  (filling ++ middle)) = []).
        { destruct (snd (delimiterSplit delimiterText (filling ++ middle)))
            as [| splitHead splitRest] eqn:splitIs; [reflexivity |].
          exfalso. unfold delimiterRead in isRead. rewrite splitIs in isRead.
          destruct delimiterText as [| delimiterHead delimiterRest].
          - simpl in splitIs. discriminate.
          - simpl in isRead. discriminate. }
        assert (middleHeld : length middle
                             <= heldBack delimiterText (filling ++ middle)).
        { destruct middle as [| middleHead middleRest]; [simpl; lia |].
          assert (afterNotNil : afterText <> []).
          { intros afterNil. subst afterText. rewrite app_nil_r in delimiterIs.
            subst delimiterText. unfold delimiterRead in isRead.
            rewrite endsAtDelimiter in isRead. simpl in isRead.
            discriminate. }
          unfold heldBack. apply heldBackFrom_max.
          - rewrite delimiterIs, !length_app.
            destruct afterText; [contradiction afterNotNil; reflexivity |].
            simpl. lia.
          - apply isPrefixOf_spec. unfold takeEnd. rewrite length_app.
            replace (length filling + length (middleHead :: middleRest)
                     - length (middleHead :: middleRest))
              with (length filling) by lia.
            rewrite skipn_app, skipn_all, Nat.sub_diag. simpl.
            exists afterText. exact delimiterIs. }
        unfold certainText. rewrite notSplit. cbv beta iota.
        unfold dropEnd.
        set (heldCount := heldBack delimiterText (filling ++ middle))
          in *.
        rewrite firstn_app, length_app.
        replace (length filling + length middle - heldCount
                 - length filling) with 0 by lia.
        rewrite firstn_O, app_nil_r.
        eexists. symmetry. apply firstn_skipn.
  - (* Past the delimiter: the delimiter is not empty, and the text known
       to be filling is the text before it. *)
    pose proof (isPrefix_by_length _ _ _ wholeIsPrefix isPrefix
                  (Nat.lt_le_incl _ _ longText)) as [pastText textIs].
    assert (delimiterNotNil : delimiterText <> []).
    { destruct someDelimiter as [notNil | extraNil]; [exact notNil |].
      subst extra. rewrite app_nil_r in isPrefix.
      destruct isPrefix as [restText restIs].
      apply (f_equal (@length Character)) in restIs.
      rewrite !length_app in *. lia. }
    unfold certainText.
    rewrite textIs, <- app_assoc,
      (delimiterSplit_past pastText delimiterNotNil).
    destruct delimiterText as [| delimiterHead delimiterRest];
      [contradiction delimiterNotNil; reflexivity |].
    exists []. rewrite app_nil_r. reflexivity.
Qed.

(** Having read a prefix [textSoFar] of the filling and the delimiter,
    short of all of both unless the delimiter is empty, the fold neither
    rejects nor has found the delimiter. *)
Lemma readFrom_before_end (textSoFar : list Character) :
  IsPrefix textSoFar (filling ++ delimiterText) ->
  delimiterText = []
  \/ length textSoFar < length (filling ++ delimiterText) ->
  rejection (certainText delimiterText textSoFar) = None
  /\ delimiterRead delimiterText textSoFar = false.
Proof.
  intros isPrefix shortOrEmpty. split.
  - apply acceptsFilling, (certainText_within_filling _ [] (or_intror eq_refl)).
    rewrite app_nil_r. exact isPrefix.
  - destruct (delimiterRead delimiterText textSoFar) eqn:isRead;
      [exfalso | reflexivity].
    pose proof (delimiterRead_only_at_end _ _ endsAtDelimiter _ isPrefix
                  isRead) as textIs.
    destruct shortOrEmpty as [delimiterNil | shorter].
    + subst delimiterText. discriminate.
    + rewrite textIs in shorter. lia.
Qed.

(** The fold having read [textSoFar], fed [chunks], is the fold having
    read their text too, while all of it is short of the filling and the
    delimiter, unless the delimiter is empty. *)
Lemma readFrom_chunks (chunks : list (list Character)) :
  forall textSoFar : list Character,
  IsPrefix (textSoFar ++ concat chunks) (filling ++ delimiterText) ->
  delimiterText = []
  \/ length (textSoFar ++ concat chunks)
     < length (filling ++ delimiterText) ->
  fold_left foldMore chunks
    (readFrom pastDelimiter rejection delimiterText textSoFar)
  = readFrom pastDelimiter rejection delimiterText
      (textSoFar ++ concat chunks).
Proof.
  induction chunks as [| firstChunk laterChunks laterRead];
    intros textSoFar isPrefix shortOrEmpty.
  - simpl. rewrite app_nil_r. reflexivity.
  - cbn [fold_left concat] in *.
    destruct (readFrom_before_end textSoFar) as [notRejected notRead].
    + apply (isPrefix_app_l _ (firstChunk ++ concat laterChunks)).
      exact isPrefix.
    + destruct shortOrEmpty as [delimiterNil | shorter];
        [left; exact delimiterNil |].
      right. rewrite length_app in shorter. lia.
    + rewrite readFrom_more, notRejected, notRead, app_assoc.
      apply laterRead; rewrite <- app_assoc; assumption.
Qed.

(** Before the delimiter is read whole, the fold, fed chunks, is the
    fold having read their text, and reads on with all of it as its
    filling so far. With the empty delimiter: any prefix of the
    filling. *)
Lemma delimitedFold_reading (chunks : list (list Character)) :
  IsPrefix (concat chunks) (filling ++ delimiterText) ->
  delimiterText = []
  \/ length (concat chunks) < length (filling ++ delimiterText) ->
  let reached := fold_left foldMore chunks
                   (delimitedFold pastDelimiter rejection delimiterText) in
  reached = readFrom pastDelimiter rejection delimiterText (concat chunks)
  /\ ReadsOn reached /\ fillingSoFar reached = inr (concat chunks).
Proof.
  intros isPrefix shortOrEmpty reached.
  assert (reachedIs : reached = readFrom pastDelimiter rejection
                                  delimiterText (concat chunks))
    by exact (readFrom_chunks chunks [] isPrefix shortOrEmpty).
  destruct (readFrom_before_end (concat chunks) isPrefix shortOrEmpty)
    as [notRejected notRead].
  pose proof (readFrom_outputs pastDelimiter rejection delimiterText
                (concat chunks)) as outputsAre.
  rewrite notRejected, notRead, <- reachedIs in outputsAre.
  unfold foldOutputs in outputsAre.
  injection outputsAre as soFarIs rejectedIs endedIs.
  split; [exact reachedIs |].
  split; [split; assumption | exact soFarIs].
Qed.

(** The chunk that completes the delimiter ends the fold with the
    filling, handing back the delimiter and the rest of that chunk. *)
Lemma delimitedFold_ending (earlierChunks : list (list Character))
    (lastChunk extra : list Character) :
  delimiterText <> [] ->
  length (concat earlierChunks) < length (filling ++ delimiterText) ->
  concat earlierChunks ++ lastChunk = filling ++ delimiterText ++ extra ->
  let reached := fold_left foldMore (earlierChunks ++ [lastChunk])
                   (delimitedFold pastDelimiter rejection delimiterText) in
  fillingRejected reached = None
  /\ fillingEnded reached = Some (filling, delimiterText ++ extra).
Proof.
  intros delimiterNotNil shorter readIs reached.
  assert (earlierPrefix : IsPrefix (concat earlierChunks)
                            (filling ++ delimiterText)).
  { apply (isPrefix_by_length _ _ (filling ++ delimiterText ++ extra)).
    - exists lastChunk. symmetry. exact readIs.
    - exists extra. rewrite app_assoc. reflexivity.
    - lia. }
  destruct (readFrom_before_end (concat earlierChunks) earlierPrefix
              (or_intror shorter)) as [notRejected notRead].
  assert (reachedIs : reached = readFrom pastDelimiter rejection
                                  delimiterText
                                  (filling ++ delimiterText ++ extra)).
  { unfold reached, delimitedFold. rewrite fold_left_app.
    rewrite (readFrom_chunks earlierChunks [] earlierPrefix
               (or_intror shorter)).
    cbn [fold_left app]. rewrite readFrom_more, notRejected, notRead, readIs.
    reflexivity. }
  assert (wholeAccepted : rejection (certainText delimiterText
                            (filling ++ delimiterText ++ extra)) = None).
  { apply acceptsFilling,
      (certainText_within_filling _ extra (or_introl delimiterNotNil)).
    exists []. rewrite app_nil_r. reflexivity. }
  pose proof (readFrom_outputs pastDelimiter rejection delimiterText
                (filling ++ delimiterText ++ extra)) as outputsAre.
  rewrite wholeAccepted in outputsAre.
  unfold delimiterRead in outputsAre.
  rewrite (delimiterSplit_past extra delimiterNotNil) in outputsAre.
  destruct delimiterText as [| delimiterHead delimiterRest];
    [contradiction delimiterNotNil; reflexivity |].
  rewrite <- reachedIs in outputsAre.
  unfold foldOutputs in outputsAre. cbn [fst snd app] in outputsAre.
  injection outputsAre as _ rejectedIs endedIs.
  split; assumption.
Qed.

End DelimitedFoldOnFilling.

(** ** Holes filled as the matcher fills them *)

Section FilledHoles.
Context {Text : Type} `{TextMonoid Text} {Filling : Type}
  `{HoleFilling Text Filling}.

(** [hprops] with each of [holes], in order, filled with [fillingOf]
    where it is still empty: as the matcher fills an index at its first
    empty occurrence and reads its later occurrences as filled. *)
Definition fillEmptyHoles (fillingOf : HoleIndex -> Filling)
    (holes : list HoleIndex) (hprops : HoleProps Filling)
  : HoleProps Filling :=
  fold_left (fun propsSoFar hole =>
               if NatSet.member hole (emptyHolesHP propsSoFar)
               then emptyHole2Filled propsSoFar hole (fillingOf hole)
               else propsSoFar)
    holes hprops.

(** Filling the holes from [firstHole] on fills [firstHole], if it is
    empty, then the later holes. *)
Lemma fillEmptyHoles_cons (fillingOf : HoleIndex -> Filling)
    (firstHole : HoleIndex) (laterHoles : list HoleIndex)
    (hprops : HoleProps Filling) :
  fillEmptyHoles fillingOf (firstHole :: laterHoles) hprops
  = fillEmptyHoles fillingOf laterHoles
      (if NatSet.member firstHole (emptyHolesHP hprops)
       then emptyHole2Filled hprops firstHole (fillingOf firstHole)
       else hprops).
Proof. reflexivity. Qed.

(** Filling the holes [firstHoles] then [laterHoles] fills the first,
    then the later. *)
Lemma fillEmptyHoles_app (fillingOf : HoleIndex -> Filling)
    (firstHoles laterHoles : list HoleIndex) (hprops : HoleProps Filling) :
  fillEmptyHoles fillingOf (firstHoles ++ laterHoles) hprops
  = fillEmptyHoles fillingOf laterHoles
      (fillEmptyHoles fillingOf firstHoles hprops).
Proof. apply fold_left_app. Qed.

(** An index is filled with its filling if it was empty and is among
    the holes; otherwise it keeps its kind. *)
Lemma fillEmptyHoles_kind (fillingOf : HoleIndex -> Filling)
    (holes : list HoleIndex) :
  forall (hprops : HoleProps Filling) (hole : HoleIndex),
  holeKind (fillEmptyHoles fillingOf holes hprops) hole
  = if NatSet.member hole (emptyHolesHP hprops)
       && existsb (N.eqb hole) holes
    then NFilled hole (fillingOf hole) else holeKind hprops hole.
Proof.
  induction holes as [| firstHole laterHoles laterKind];
    intros hprops hole.
  - simpl. rewrite andb_false_r. reflexivity.
  - rewrite fillEmptyHoles_cons, laterKind. cbn [existsb].
    destruct (NatSet.member firstHole (emptyHolesHP hprops)) eqn:firstEmpty.
    + unfold emptyHole2Filled, holeKind, caseHole.
      cbn [emptyHolesHP filledHolesHP pluggedHolesHP].
      rewrite NatSet.member_delete, NatMap.lookup_insert.
      destruct (N.eqb hole firstHole) eqn:sameHole; [| reflexivity].
      apply N.eqb_eq in sameHole. subst hole.
      rewrite firstEmpty. reflexivity.
    + destruct (N.eqb hole firstHole) eqn:sameHole; [| reflexivity].
      apply N.eqb_eq in sameHole. subst hole.
      rewrite firstEmpty. reflexivity.
Qed.

(** Filling functions that agree on [holes] fill them alike. *)
Lemma fillEmptyHoles_agree (fillingOf otherFillingOf : HoleIndex -> Filling)
    (holes : list HoleIndex) :
  forall hprops : HoleProps Filling,
  (forall hole : HoleIndex, In hole holes ->
     fillingOf hole = otherFillingOf hole) ->
  fillEmptyHoles fillingOf holes hprops
  = fillEmptyHoles otherFillingOf holes hprops.
Proof.
  induction holes as [| firstHole laterHoles laterAgree];
    intros hprops sameFillings; [reflexivity |].
  rewrite !fillEmptyHoles_cons, (sameFillings firstHole (or_introl eq_refl)).
  apply laterAgree. intros hole inLater.
  apply sameFillings. right. exact inLater.
Qed.

(** Filling the hole [hole], still empty and not among [seenHoles], with
    [filling] is filling [seenHoles] then [hole], with [filling] given
    for [hole]: what the matcher does at its first empty occurrence. *)
Lemma fillEmptyHoles_update (fillingOf : HoleIndex -> Filling)
    (seenHoles : list HoleIndex) (hole : HoleIndex) (filling : Filling)
    (hprops : HoleProps Filling) :
  ~ In hole seenHoles ->
  NatSet.member hole
    (emptyHolesHP (fillEmptyHoles fillingOf seenHoles hprops)) = true ->
  emptyHole2Filled (fillEmptyHoles fillingOf seenHoles hprops) hole filling
  = fillEmptyHoles
      (fun someHole => if N.eqb someHole hole then filling
                       else fillingOf someHole)
      (seenHoles ++ [hole]) hprops.
Proof.
  intros notSeen stillEmpty.
  rewrite fillEmptyHoles_app, fillEmptyHoles_cons.
  rewrite (fillEmptyHoles_agree
             (fun someHole => if N.eqb someHole hole then filling
                              else fillingOf someHole)
             fillingOf seenHoles hprops).
  - rewrite stillEmpty, N.eqb_refl. reflexivity.
  - intros seenHole inSeen.
    destruct (N.eqb_spec seenHole hole) as [sameHole | _];
      [subst seenHole; contradiction | reflexivity].
Qed.

(** A delimiter found in [hprops] is found in [propsNow] too, when the
    two agree on the kind of every index that is not empty in [hprops]:
    the search stops at an empty hole, so it reads no other kind. *)
Lemma delimiter_same_kinds (hprops propsNow : HoleProps Filling)
    (delimiterFound : Text) :
  (forall hole : HoleIndex,
     NatSet.member hole (emptyHolesHP hprops) = false ->
     holeKind propsNow hole = holeKind hprops hole) ->
  forall (rest : IHExp Text) (laterHoles : list HoleIndex),
  delimiter hprops laterHoles rest = Some delimiterFound ->
  delimiter propsNow laterHoles rest = Some delimiterFound.
Proof.
  intros sameKinds.
  (* The step at a hole of the run, for any rest of the search. *)
  assert (atHole : forall (rest : IHExp Text) (hole : HoleIndex)
                          (afterHole : list HoleIndex),
            (delimiter hprops afterHole rest = Some delimiterFound ->
             delimiter propsNow afterHole rest = Some delimiterFound) ->
            delimiter hprops (hole :: afterHole) rest = Some delimiterFound ->
            delimiter propsNow (hole :: afterHole) rest
            = Some delimiterFound).
  { intros rest hole afterHole laterFound.
    rewrite !delimiter_cons, !caseHole_kind.
    destruct (NatSet.member hole (emptyHolesHP hprops)) eqn:holeEmpty.
    - intros found. exfalso.
      unfold holeKind, caseHole in found. rewrite holeEmpty in found.
      simpl in found. discriminate found.
    - rewrite (sameKinds hole holeEmpty).
      destruct (holeKind hprops hole) as
        [emptyHole | filledHole filling | pluggedHole filling | undefHole];
        try (intros found; discriminate found);
        destruct (isUnit (fillingToText filling));
        [exact laterFound | intros found; exact found
        | exact laterFound | intros found; exact found]. }
  intros rest.
  induction rest as [chunkText | prefix holeRun afterNode afterFound];
    intros laterHoles;
    induction laterHoles as [| hole afterHole laterFound];
    try (apply atHole; exact laterFound).
  - intros found. exact found.
  - rewrite !delimiter_nil_compose.
    destruct (isUnit prefix); [apply afterFound | intros found; exact found].
Qed.

(** Filling empty holes leaves a found delimiter as it is: its search
    meets no empty hole before it, and nothing else changed. *)
Lemma delimiter_filled_same (fillingOf : HoleIndex -> Filling)
    (readHoles laterHoles : list HoleIndex) (rest : IHExp Text)
    (hprops : HoleProps Filling) (delimiterFound : Text) :
  delimiter hprops laterHoles rest = Some delimiterFound ->
  delimiter (fillEmptyHoles fillingOf readHoles hprops) laterHoles rest
  = Some delimiterFound.
Proof.
  apply delimiter_same_kinds. intros hole notEmpty.
  rewrite fillEmptyHoles_kind, notEmpty. reflexivity.
Qed.

(** The search for a delimiter reads only the kinds of the holes ahead:
    props that agree on the kind of every hole among [laterHoles] and in
    [rest] give the same delimiter. The identity renaming of
    [delimiter_renamed]. *)
Lemma delimiter_region_kinds (hprops propsNow : HoleProps Filling) :
  forall (rest : IHExp Text) (laterHoles : list HoleIndex),
  (forall hole : HoleIndex,
     In hole (laterHoles ++ holeIndices rest) ->
     holeKind propsNow hole = holeKind hprops hole) ->
  delimiter propsNow laterHoles rest = delimiter hprops laterHoles rest.
Proof.
  intros rest laterHoles sameKinds.
  rewrite <- (map_id laterHoles) at 1.
  rewrite <- (renameStructure_id rest) at 1.
  apply delimiter_renamed. intros hole inRegion.
  rewrite renameHole_id. exact (sameKinds hole inRegion).
Qed.

(** Where no hole ahead, among [laterHoles] and in [rest], is both empty
    and among [readHoles], filling [readHoles] leaves the delimiter as it
    is, whether there is one or not. *)
Lemma delimiter_filled_apart (fillingOf : HoleIndex -> Filling)
    (readHoles laterHoles : list HoleIndex) (rest : IHExp Text)
    (hprops : HoleProps Filling) :
  (forall hole : HoleIndex,
     In hole (laterHoles ++ holeIndices rest) ->
     NatSet.member hole (emptyHolesHP hprops) = true ->
     ~ In hole readHoles) ->
  delimiter (fillEmptyHoles fillingOf readHoles hprops) laterHoles rest
  = delimiter hprops laterHoles rest.
Proof.
  intros apart. apply delimiter_region_kinds. intros hole ahead.
  rewrite fillEmptyHoles_kind.
  destruct (NatSet.member hole (emptyHolesHP hprops)) eqn:isEmpty;
    [| reflexivity].
  destruct (existsb (N.eqb hole) readHoles) eqn:isRead; [| reflexivity].
  exfalso. apply (apart hole ahead isEmpty).
  apply existsb_exists in isRead as [readHole [inRead sameHole]].
  apply N.eqb_eq in sameHole. subst readHole. exact inRead.
Qed.

(** Each empty hole's occurrence, in reading order, from the holes
    [runHoles] of a run before [rest] on, with its delimiter there. *)
Fixpoint delimitersFrom (hprops : HoleProps Filling)
    (runHoles : list HoleIndex) (rest : IHExp Text) {struct rest}
  : list (HoleIndex * option Text) :=
  (* The occurrences from the holes [runHoles] of the run on. *)
  let fix inRun (runHoles : list HoleIndex)
    : list (HoleIndex * option Text) :=
    match runHoles with
    | hole :: afterHole =>
        (if NatSet.member hole (emptyHolesHP hprops)
         then [(hole, delimiter hprops afterHole rest)] else [])
        ++ inRun afterHole
    | [] =>
        match rest with
        | IChunk _ => []
        | ICompose _ holeRun afterNode =>
            delimitersFrom hprops (nonEmptyToList holeRun) afterNode
        end
    end in
  inRun runHoles.

(** The occurrences from the hole [hole] of a run on. *)
Lemma delimitersFrom_cons (hprops : HoleProps Filling) (hole : HoleIndex)
    (afterHole : list HoleIndex) (rest : IHExp Text) :
  delimitersFrom hprops (hole :: afterHole) rest
  = (if NatSet.member hole (emptyHolesHP hprops)
     then [(hole, delimiter hprops afterHole rest)] else [])
    ++ delimitersFrom hprops afterHole rest.
Proof. destruct rest; reflexivity. Qed.

(** No occurrence follows the last chunk. *)
Lemma delimitersFrom_nil_chunk (hprops : HoleProps Filling)
    (chunkText : Text) :
  delimitersFrom hprops [] (IChunk chunkText) = [].
Proof. reflexivity. Qed.

(** At the end of a run, the occurrences of the next node's run. *)
Lemma delimitersFrom_nil_compose (hprops : HoleProps Filling)
    (prefix : Text) (holeRun : NonEmpty HoleIndex)
    (afterNode : IHExp Text) :
  delimitersFrom hprops [] (ICompose prefix holeRun afterNode)
  = delimitersFrom hprops (nonEmptyToList holeRun) afterNode.
Proof. reflexivity. Qed.

(** The delimiter at the first occurrence of the empty hole [hole];
    [None] if it has none, or is not an empty hole of [expression]. *)
Definition firstDelimiter (expression : HExp Text Filling)
    (hole : HoleIndex) : option Text :=
  match find (fun occurrence => N.eqb (fst occurrence) hole)
              (delimitersFrom (props expression) []
                 (structure expression)) with
  | Some (_, delimiterFound) => delimiterFound
  | None => None
  end.

End FilledHoles.

(** ** A literal from a first text that may be empty *)

Section LiteralFromFirstText.
Context {Text Filling Character : Type} `{CharacterEq Character}.

(** The views of a literal's results, given the text read. *)
Context (view : list Character -> HExp Text Filling * HExp Text Filling).
(** The match after the literal, on the input after it. *)
Context (onRest : list Character -> IncResult Text Filling Character).

(** A literal started on [firstText], then read in the piece [piece]
    after the pieces [earlier]: the match goes on with the input after
    the literal, and the later pieces. [firstText] may be empty, as the
    text an earlier part of the match hands on can be. *)
Lemma lit_pieces_read_from (literal firstText wantedAtPiece piece restInput
                            : list Character)
    (earlier laterPieces : list (list Character)) :
  Forall (fun earlierPiece => earlierPiece <> []) earlier ->
  literal = firstText ++ concat earlier ++ wantedAtPiece ->
  wantedAtPiece <> [] -> piece = wantedAtPiece ++ restInput ->
  SameResult (feedPieces (lit literal view onRest firstText)
                (earlier ++ piece :: laterPieces))
    (feedPieces (onRest restInput) laterPieces).
Proof.
  intros nonEmpty literalIs wantedNotEmpty pieceIs.
  destruct firstText as [| firstHead firstRest].
  - (* Started on nothing, the literal is partial and reads on from the
       first piece, as a literal started on that piece. *)
    assert (literalNotEmpty : literal <> []).
    { rewrite literalIs. simpl. intros isNil.
      apply app_eq_nil in isNil as [_ wantedNil]. contradiction. }
    assert (firstNotEmpty : forall (firstPiece : list Character)
                                   (piecesAfter : list (list Character)),
              earlier ++ piece :: laterPieces = firstPiece :: piecesAfter ->
              firstPiece <> []).
    { intros firstPiece piecesAfter piecesAre.
      destruct earlier as [| earlierHead earlierRest].
      - injection piecesAre as pieceIsFirst _. subst firstPiece piece.
        apply app_not_nil. exact wantedNotEmpty.
      - injection piecesAre as headIsFirst _. subst firstPiece.
        apply Forall_cons_iff in nonEmpty as [headNotEmpty _].
        exact headNotEmpty. }
    destruct (earlier ++ piece :: laterPieces) as [| firstPiece piecesAfter]
      eqn:piecesAre; [destruct earlier; discriminate |].
    rewrite (feedPieces_lit_nil view onRest literal firstPiece piecesAfter
               literalNotEmpty (firstNotEmpty _ _ eq_refl)).
    change (SameResult (matchPieces (lit literal view onRest)
                          (firstPiece :: piecesAfter))
              (feedPieces (onRest restInput) laterPieces)).
    rewrite <- piecesAre.
    apply (lit_pieces_read view onRest literal wantedAtPiece piece
             restInput earlier laterPieces nonEmpty literalIs
             (or_intror wantedNotEmpty) pieceIs).
  - (* A non-empty first text is a first piece. *)
    apply (lit_pieces_read view onRest literal wantedAtPiece piece
             restInput ((firstHead :: firstRest) :: earlier) laterPieces).
    + constructor; [discriminate | exact nonEmpty].
    + rewrite literalIs. cbn [concat]. rewrite app_assoc. reflexivity.
    + right. exact wantedNotEmpty.
    + exact pieceIs.
Qed.

(** A literal started on [firstText], then fed non-empty pieces that make
    a proper prefix of it, is partial. *)
Lemma lit_pieces_partial_from (literal firstText wanted : list Character)
    (pieces : list (list Character)) :
  Forall (fun piece => piece <> []) pieces ->
  literal = firstText ++ concat pieces ++ wanted -> wanted <> [] ->
  resultOutcome (feedPieces (lit literal view onRest firstText) pieces)
  = Partial.
Proof.
  intros nonEmpty literalIs wantedNotEmpty.
  destruct firstText as [| firstHead firstRest].
  - (* Started on nothing, the literal waits for the first piece. *)
    assert (literalNotEmpty : literal <> []).
    { rewrite literalIs. simpl. intros isNil.
      apply app_eq_nil in isNil as [_ wantedNil]. contradiction. }
    destruct pieces as [| firstPiece laterPieces].
    + destruct (lit_pieces_partial view onRest literal wanted []
                  (Forall_nil _) literalIs wantedNotEmpty)
        as [_ [outcomeIs _]].
      exact outcomeIs.
    + pose proof nonEmpty as firstAndLater.
      apply Forall_cons_iff in firstAndLater as [firstNotEmpty _].
      rewrite (feedPieces_lit_nil view onRest literal firstPiece laterPieces
                 literalNotEmpty firstNotEmpty).
      destruct (lit_pieces_partial view onRest literal wanted
                  (firstPiece :: laterPieces) nonEmpty literalIs
                  wantedNotEmpty)
        as [_ [outcomeIs _]].
      exact outcomeIs.
  - (* A non-empty first text is a first piece. *)
    destruct (lit_pieces_partial view onRest literal wanted
                ((firstHead :: firstRest) :: pieces))
      as [_ [outcomeIs _]];
      [constructor; [discriminate | exact nonEmpty]
      | rewrite literalIs; cbn [concat]; rewrite app_assoc; reflexivity
      | exact wantedNotEmpty
      | exact outcomeIs].
Qed.

End LiteralFromFirstText.

(** ** Rendering, in characters *)

Section RenderedCharacters.
Context {Text Character : Type} `{TextMonoid Text}
  `{TextLike Text Character}.

(** Under the append and unit laws, the characters of joined texts are
    the joined characters of each. *)
Lemma concatTexts_characters (texts : list Text) :
  (forall first second : Text,
     toCharacters (textAppend first second)
     = toCharacters first ++ toCharacters second) ->
  toCharacters textUnit = [] ->
  toCharacters (concatTexts texts) = concat (map toCharacters texts).
Proof.
  intros appendLaw unitLaw.
  induction texts as [| firstText laterTexts laterCharacters];
    [exact unitLaw |].
  cbn [concatTexts fold_right map concat].
  unfold concatTexts in laterCharacters.
  rewrite appendLaw, laterCharacters. reflexivity.
Qed.

End RenderedCharacters.

(** ** The schema side: what is rendered ahead of a position *)

Section SchemaSide.
Context {Text Filling Character : Type} `{TextMonoid Text}
  `{TextLike Text Character} `{HoleFilling Text Filling}.

(** The characters the hole [hole] renders in plugged mode: its
    filling's text, or its placeholder's when it is empty or
    undefined. *)
Definition holeCharacters (placeholder : HoleIndex -> Text)
    (hprops : HoleProps Filling) (hole : HoleIndex) : list Character :=
  toCharacters (pieceText (fun text => text) placeholder FilledAsPlugged
                  (HolePiece (holeKind hprops hole))).

(** The characters [subStructure] renders in plugged mode. *)
Fixpoint structureCharacters (placeholder : HoleIndex -> Text)
    (hprops : HoleProps Filling) (subStructure : IHExp Text)
  : list Character :=
  match subStructure with
  | IChunk chunkText => toCharacters chunkText
  | ICompose prefix holeRun afterNode =>
      toCharacters prefix
      ++ concat (map (holeCharacters placeholder hprops)
                   (nonEmptyToList holeRun))
      ++ structureCharacters placeholder hprops afterNode
  end.

(** The characters rendered from the holes [laterHoles] of a run on,
    then [rest]. *)
Definition restCharacters (placeholder : HoleIndex -> Text)
    (hprops : HoleProps Filling) (laterHoles : list HoleIndex)
    (rest : IHExp Text) : list Character :=
  concat (map (holeCharacters placeholder hprops) laterHoles)
  ++ structureCharacters placeholder hprops rest.

(** The characters from the hole [hole] on: its own, then those after
    it. *)
Lemma restCharacters_cons (placeholder : HoleIndex -> Text)
    (hprops : HoleProps Filling) (hole : HoleIndex)
    (afterHole : list HoleIndex) (rest : IHExp Text) :
  restCharacters placeholder hprops (hole :: afterHole) rest
  = holeCharacters placeholder hprops hole
    ++ restCharacters placeholder hprops afterHole rest.
Proof.
  unfold restCharacters. cbn [map concat]. rewrite app_assoc. reflexivity.
Qed.

(** At the end of a run before a node: its prefix's characters, then
    those from its run on. *)
Lemma restCharacters_nil_compose (placeholder : HoleIndex -> Text)
    (hprops : HoleProps Filling) (prefix : Text)
    (holeRun : NonEmpty HoleIndex) (afterNode : IHExp Text) :
  restCharacters placeholder hprops [] (ICompose prefix holeRun afterNode)
  = toCharacters prefix
    ++ restCharacters placeholder hprops (nonEmptyToList holeRun)
         afterNode.
Proof. reflexivity. Qed.

(** Under the append and unit laws, a rendering's characters are the
    characters its structure renders. *)
Lemma renderWith_characters (placeholder : HoleIndex -> Text)
    (expression : HExp Text Filling) :
  (forall first second : Text,
     toCharacters (textAppend first second)
     = toCharacters first ++ toCharacters second) ->
  toCharacters textUnit = [] ->
  toCharacters (renderWith FilledAsPlugged placeholder expression)
  = structureCharacters placeholder (props expression)
      (structure expression).
Proof.
  intros appendLaw unitLaw.
  unfold renderWith, expressionPieces.
  rewrite (concatTexts_characters _ appendLaw unitLaw), map_map.
  induction (structure expression) as
    [chunkText | prefix holeRun afterNode afterCharacters].
  - simpl. apply app_nil_r.
  - rewrite piecesFrom_ICompose. cbn [map concat structureCharacters].
    rewrite map_app, concat_app, map_map, afterCharacters. reflexivity.
Qed.

(** Whether the hole [hole], before the holes [afterHole] of its run and
    then [rest], is ambiguous: empty, with no delimiter. *)
Definition isAmbiguousAt (hprops : HoleProps Filling) (hole : HoleIndex)
    (afterHole : list HoleIndex) (rest : IHExp Text) : bool :=
  caseHole hole hprops false true (fun _ => false) (fun _ => false)
  && match delimiter hprops afterHole rest with
     | None => true
     | Some _ => false
     end.

(** An ambiguous hole is empty. *)
Lemma isAmbiguousAt_empty (hprops : HoleProps Filling) (hole : HoleIndex)
    (afterHole : list HoleIndex) (rest : IHExp Text) :
  isAmbiguousAt hprops hole afterHole rest = true ->
  NatSet.member hole (emptyHolesHP hprops) = true.
Proof.
  unfold isAmbiguousAt. intros ambiguousHere.
  apply andb_prop in ambiguousHere as [holeEmpty _].
  unfold caseHole in holeEmpty.
  destruct (NatSet.member hole (emptyHolesHP hprops)); [reflexivity |].
  destruct (NatMap.lookup hole (filledHolesHP hprops));
    [discriminate holeEmpty |].
  destruct (NatMap.lookup hole (pluggedHolesHP hprops));
    discriminate holeEmpty.
Qed.

(** Whether the hole [hole] is one of the holes [stopHoles] and empty: a
    walk that stops at those holes stops there. A filled or plugged hole
    is read as a literal, so it is never a stop. *)
Definition isStopAt (stopHoles : list HoleIndex)
    (hprops : HoleProps Filling) (hole : HoleIndex) : bool :=
  caseHole hole hprops false true (fun _ => false) (fun _ => false)
  && existsb (N.eqb hole) stopHoles.

(** The characters rendered in plugged mode from the holes [laterHoles]
    of a run on, then [rest], up to the first ambiguous hole or empty
    hole of [stopHoles]: all of them if there is none. A match reads
    these before it fails at that hole. *)
Fixpoint charactersBeforeStop (stopHoles : list HoleIndex)
    (placeholder : HoleIndex -> Text) (hprops : HoleProps Filling)
    (laterHoles : list HoleIndex) (rest : IHExp Text) {struct rest}
  : list Character :=
  (* The characters from the holes [runHoles] of the run on. *)
  let fix inRun (runHoles : list HoleIndex) : list Character :=
    match runHoles with
    | hole :: afterHole =>
        if isAmbiguousAt hprops hole afterHole rest
           || isStopAt stopHoles hprops hole
        then []
        else holeCharacters placeholder hprops hole ++ inRun afterHole
    | [] =>
        match rest with
        | IChunk chunkText => toCharacters chunkText
        | ICompose prefix holeRun afterNode =>
            toCharacters prefix
            ++ charactersBeforeStop stopHoles placeholder hprops
                 (nonEmptyToList holeRun) afterNode
        end
    end in
  inRun laterHoles.

(** From the hole [hole] on: nothing, if it is ambiguous or a stop;
    otherwise its own characters, then those after it. *)
Lemma charactersBeforeStop_cons (stopHoles : list HoleIndex)
    (placeholder : HoleIndex -> Text) (hprops : HoleProps Filling)
    (hole : HoleIndex) (afterHole : list HoleIndex) (rest : IHExp Text) :
  charactersBeforeStop stopHoles placeholder hprops (hole :: afterHole) rest
  = if isAmbiguousAt hprops hole afterHole rest
       || isStopAt stopHoles hprops hole
    then []
    else holeCharacters placeholder hprops hole
         ++ charactersBeforeStop stopHoles placeholder hprops afterHole rest.
Proof. destruct rest; reflexivity. Qed.

(** At the end of a run before a node: its prefix's characters, then
    those from its run on. *)
Lemma charactersBeforeStop_nil_compose (stopHoles : list HoleIndex)
    (placeholder : HoleIndex -> Text) (hprops : HoleProps Filling)
    (prefix : Text) (holeRun : NonEmpty HoleIndex) (afterNode : IHExp Text) :
  charactersBeforeStop stopHoles placeholder hprops []
    (ICompose prefix holeRun afterNode)
  = toCharacters prefix
    ++ charactersBeforeStop stopHoles placeholder hprops
         (nonEmptyToList holeRun) afterNode.
Proof. reflexivity. Qed.

(** A hole of [stopHoles] that is empty is a stop. *)
Lemma isStopAt_member (stopHoles : list HoleIndex)
    (hprops : HoleProps Filling) (hole : HoleIndex) :
  In hole stopHoles ->
  NatSet.member hole (emptyHolesHP hprops) = true ->
  isStopAt stopHoles hprops hole = true.
Proof.
  intros inStops isEmpty. unfold isStopAt, caseHole. rewrite isEmpty.
  apply existsb_exists. exists hole. split; [exact inStops |].
  apply N.eqb_refl.
Qed.

(** A stop is one of [stopHoles], and empty. *)
Lemma isStopAt_true (stopHoles : list HoleIndex)
    (hprops : HoleProps Filling) (hole : HoleIndex) :
  isStopAt stopHoles hprops hole = true ->
  In hole stopHoles /\ NatSet.member hole (emptyHolesHP hprops) = true.
Proof.
  unfold isStopAt. intros stopHere.
  apply andb_prop in stopHere as [holeEmpty inStops].
  apply existsb_exists in inStops as [stopHole [inList sameHole]].
  apply N.eqb_eq in sameHole. subst stopHole.
  split; [exact inList |].
  unfold caseHole in holeEmpty.
  destruct (NatSet.member hole (emptyHolesHP hprops)); [reflexivity |].
  destruct (NatMap.lookup hole (filledHolesHP hprops));
    [discriminate holeEmpty |].
  destruct (NatMap.lookup hole (pluggedHolesHP hprops));
    discriminate holeEmpty.
Qed.

(** Whether, reading in order from the holes [laterHoles] of a run on and
    then [rest], an empty hole of [stopHoles] comes before any ambiguous
    hole: the walk that stops at [stopHoles] stops there before it can
    fail at an ambiguous hole. A hole that is both is ambiguous, since
    the matcher fails there before its fold reads. *)
Fixpoint stopBeforeAmbiguous (stopHoles : list HoleIndex)
    (hprops : HoleProps Filling) (laterHoles : list HoleIndex)
    (rest : IHExp Text) {struct rest} : bool :=
  (* The answer from the holes [runHoles] of the run on. *)
  let fix inRun (runHoles : list HoleIndex) : bool :=
    match runHoles with
    | hole :: afterHole =>
        if isAmbiguousAt hprops hole afterHole rest then false
        else if isStopAt stopHoles hprops hole then true
        else inRun afterHole
    | [] =>
        match rest with
        | IChunk _ => false
        | ICompose _ holeRun afterNode =>
            stopBeforeAmbiguous stopHoles hprops (nonEmptyToList holeRun)
              afterNode
        end
    end in
  inRun laterHoles.

(** From the hole [hole] on: no, if it is ambiguous; yes, if it is a
    stop; otherwise the answer after it. *)
Lemma stopBeforeAmbiguous_cons (stopHoles : list HoleIndex)
    (hprops : HoleProps Filling) (hole : HoleIndex)
    (afterHole : list HoleIndex) (rest : IHExp Text) :
  stopBeforeAmbiguous stopHoles hprops (hole :: afterHole) rest
  = if isAmbiguousAt hprops hole afterHole rest then false
    else if isStopAt stopHoles hprops hole then true
    else stopBeforeAmbiguous stopHoles hprops afterHole rest.
Proof. destruct rest; reflexivity. Qed.

(** At the end of a run before a node: the answer from its run on. *)
Lemma stopBeforeAmbiguous_nil_compose (stopHoles : list HoleIndex)
    (hprops : HoleProps Filling) (prefix : Text)
    (holeRun : NonEmpty HoleIndex) (afterNode : IHExp Text) :
  stopBeforeAmbiguous stopHoles hprops [] (ICompose prefix holeRun afterNode)
  = stopBeforeAmbiguous stopHoles hprops (nonEmptyToList holeRun)
      afterNode.
Proof. reflexivity. Qed.

(** When a stop comes first, some hole of [stopHoles] is empty. *)
Lemma stopBeforeAmbiguous_true (stopHoles : list HoleIndex)
    (hprops : HoleProps Filling) :
  forall (rest : IHExp Text) (laterHoles : list HoleIndex),
  stopBeforeAmbiguous stopHoles hprops laterHoles rest = true ->
  exists stopHole : HoleIndex,
    In stopHole stopHoles
    /\ NatSet.member stopHole (emptyHolesHP hprops) = true.
Proof.
  intros rest.
  induction rest as [chunkText | prefix holeRun afterNode afterStop];
    intros laterHoles;
    induction laterHoles as [| hole afterHole laterStop];
    try (rewrite stopBeforeAmbiguous_cons;
         destruct (isAmbiguousAt hprops hole afterHole _);
         [discriminate |];
         destruct (isStopAt stopHoles hprops hole) eqn:stopHere;
         [intros _; exists hole; exact (isStopAt_true _ _ _ stopHere)
         | exact laterStop]).
  - discriminate.
  - rewrite stopBeforeAmbiguous_nil_compose. apply afterStop.
Qed.

(** The empty holes among [runHoles], a run before [rest], that have no
    delimiter: the local [inRun] of [ambiguousHoles]. *)
Fixpoint ambiguousInRun (hprops : HoleProps Filling)
    (runHoles : list HoleIndex) (rest : IHExp Text) : list HoleIndex :=
  match runHoles with
  | [] => []
  | hole :: afterHole =>
      if isAmbiguousAt hprops hole afterHole rest
      then hole :: ambiguousInRun hprops afterHole rest
      else ambiguousInRun hprops afterHole rest
  end.

(** The empty holes of [subStructure] that have no delimiter: the local
    [fromNode] of [ambiguousHoles]. *)
Fixpoint ambiguousFrom (hprops : HoleProps Filling)
    (subStructure : IHExp Text) : list HoleIndex :=
  match subStructure with
  | IChunk _ => []
  | ICompose _ holeRun afterNode =>
      ambiguousInRun hprops (nonEmptyToList holeRun) afterNode
      ++ ambiguousFrom hprops afterNode
  end.

(** The library's ambiguous holes are those [ambiguousFrom] finds from
    the start. *)
Lemma ambiguousHoles_from (expression : HExp Text Filling) :
  ambiguousHoles expression
  = ambiguousFrom (props expression) (structure expression).
Proof.
  unfold ambiguousHoles.
  induction (structure expression) as
    [chunkText | prefix holeRun afterNode afterSame]; [reflexivity |].
  cbn [ambiguousFrom]. rewrite <- afterSame. f_equal.
  induction (nonEmptyToList holeRun) as [| hole afterHole afterInRun];
    [reflexivity |].
  cbn [ambiguousInRun]. rewrite <- afterInRun. reflexivity.
Qed.

(** With no stop holes and no ambiguous hole ahead, the characters before
    the first one are all those rendered from there. *)
Lemma charactersBeforeStop_all (placeholder : HoleIndex -> Text)
    (hprops : HoleProps Filling) :
  forall (rest : IHExp Text) (laterHoles : list HoleIndex),
  ambiguousInRun hprops laterHoles rest ++ ambiguousFrom hprops rest = [] ->
  charactersBeforeStop [] placeholder hprops laterHoles rest
  = restCharacters placeholder hprops laterHoles rest.
Proof.
  (* The step at a hole of the run, for any rest. *)
  assert (atHole : forall (rest : IHExp Text) (hole : HoleIndex)
                          (afterHole : list HoleIndex),
            (ambiguousInRun hprops afterHole rest ++ ambiguousFrom hprops rest
             = [] ->
             charactersBeforeStop [] placeholder hprops afterHole rest
             = restCharacters placeholder hprops afterHole rest) ->
            ambiguousInRun hprops (hole :: afterHole) rest
            ++ ambiguousFrom hprops rest = [] ->
            charactersBeforeStop [] placeholder hprops (hole :: afterHole)
              rest
            = restCharacters placeholder hprops (hole :: afterHole) rest).
  { intros rest hole afterHole laterAll noneAhead.
    rewrite charactersBeforeStop_cons, restCharacters_cons.
    unfold isStopAt. rewrite andb_false_r, orb_false_r.
    cbn [ambiguousInRun] in noneAhead.
    destruct (isAmbiguousAt hprops hole afterHole rest);
      [discriminate noneAhead |].
    rewrite (laterAll noneAhead). reflexivity. }
  intros rest.
  induction rest as [chunkText | prefix holeRun afterNode afterAll];
    intros laterHoles;
    induction laterHoles as [| hole afterHole laterAll];
    try (apply atHole; exact laterAll).
  - intros _. unfold restCharacters. reflexivity.
  - intros noneAhead.
    rewrite charactersBeforeStop_nil_compose,
      restCharacters_nil_compose.
    rewrite afterAll; [reflexivity | exact noneAhead].
Qed.

(** Every ambiguous hole ahead, from the holes [laterHoles] of a run on
    and then [rest], is among the holes ahead, and is empty. *)
Lemma ambiguous_ahead (hprops : HoleProps Filling) :
  forall (rest : IHExp Text) (laterHoles : list HoleIndex)
         (ambiguousHole : HoleIndex),
  In ambiguousHole
    (ambiguousInRun hprops laterHoles rest ++ ambiguousFrom hprops rest) ->
  In ambiguousHole (laterHoles ++ holeIndices rest)
  /\ NatSet.member ambiguousHole (emptyHolesHP hprops) = true.
Proof.
  (* The step at a hole of the run, for any rest. *)
  assert (atHole : forall (rest : IHExp Text) (hole : HoleIndex)
                          (afterHole : list HoleIndex),
            (forall ambiguousHole : HoleIndex,
               In ambiguousHole
                 (ambiguousInRun hprops afterHole rest
                  ++ ambiguousFrom hprops rest) ->
               In ambiguousHole (afterHole ++ holeIndices rest)
               /\ NatSet.member ambiguousHole (emptyHolesHP hprops) = true)
            -> forall ambiguousHole : HoleIndex,
               In ambiguousHole
                 (ambiguousInRun hprops (hole :: afterHole) rest
                  ++ ambiguousFrom hprops rest) ->
               In ambiguousHole ((hole :: afterHole) ++ holeIndices rest)
               /\ NatSet.member ambiguousHole (emptyHolesHP hprops) = true).
  { intros rest hole afterHole laterAhead ambiguousHole inAmbiguous.
    cbn [ambiguousInRun] in inAmbiguous. cbn [app In].
    destruct (isAmbiguousAt hprops hole afterHole rest) eqn:ambiguousHere.
    - cbn [app In] in inAmbiguous.
      destruct inAmbiguous as [isHole | inLater].
      + subst ambiguousHole. split; [left; reflexivity |].
        exact (isAmbiguousAt_empty _ _ _ _ ambiguousHere).
      + destruct (laterAhead ambiguousHole inLater) as [ahead isEmpty].
        split; [right; exact ahead | exact isEmpty].
    - destruct (laterAhead ambiguousHole inAmbiguous) as [ahead isEmpty].
      split; [right; exact ahead | exact isEmpty]. }
  intros rest.
  induction rest as [chunkText | prefix holeRun afterNode afterAhead];
    intros laterHoles;
    induction laterHoles as [| hole afterHole laterAhead];
    try (apply atHole; exact laterAhead).
  - intros ambiguousHole inAmbiguous. contradiction inAmbiguous.
  - intros ambiguousHole inAmbiguous.
    cbn [ambiguousInRun ambiguousFrom app] in inAmbiguous.
    rewrite app_nil_l, holeIndices_ICompose.
    exact (afterAhead (nonEmptyToList holeRun) ambiguousHole inAmbiguous).
Qed.

(** The delimiter found starts the characters ahead, up to the first
    ambiguous hole or stop. When its characters are empty, nothing
    follows it, nothing ahead is ambiguous, and no hole ahead is empty:
    an empty delimiter is only the last chunk, every literal the search
    passes over has no characters, and every hole it passes over is
    filled or plugged. *)
Lemma delimiter_rest (stopHoles : list HoleIndex)
    (placeholder : HoleIndex -> Text) (hprops : HoleProps Filling)
    (delimiterFound : Text) :
  (forall text : Text, isUnit text = true <-> toCharacters text = []) ->
  forall (rest : IHExp Text) (laterHoles : list HoleIndex),
  delimiter hprops laterHoles rest = Some delimiterFound ->
  exists more : list Character,
    charactersBeforeStop stopHoles placeholder hprops laterHoles rest
    = toCharacters delimiterFound ++ more
    /\ (toCharacters delimiterFound = [] ->
        more = []
        /\ ambiguousInRun hprops laterHoles rest ++ ambiguousFrom hprops rest
           = []
        /\ Forall
             (fun hole => NatSet.member hole (emptyHolesHP hprops) = false)
             (laterHoles ++ holeIndices rest)).
Proof.
  intros unitLaw.
  (* A literal that isn't a unit has characters. *)
  assert (notUnitCharacters : forall text : Text,
            isUnit text = false -> toCharacters text <> []).
  { intros text notUnit isEmpty. apply unitLaw in isEmpty.
    rewrite isEmpty in notUnit. discriminate. }
  (* The step at a hole of the run, for any rest of the search. *)
  assert (atHole : forall (rest : IHExp Text) (hole : HoleIndex)
                          (afterHole : list HoleIndex),
            (delimiter hprops afterHole rest = Some delimiterFound ->
             exists more : list Character,
               charactersBeforeStop stopHoles placeholder hprops afterHole
                 rest
               = toCharacters delimiterFound ++ more
               /\ (toCharacters delimiterFound = [] ->
                   more = []
                   /\ ambiguousInRun hprops afterHole rest
                      ++ ambiguousFrom hprops rest = []
                   /\ Forall
                        (fun hole =>
                           NatSet.member hole (emptyHolesHP hprops) = false)
                        (afterHole ++ holeIndices rest))) ->
            delimiter hprops (hole :: afterHole) rest = Some delimiterFound
            -> exists more : list Character,
                 charactersBeforeStop stopHoles placeholder hprops
                   (hole :: afterHole) rest
                 = toCharacters delimiterFound ++ more
                 /\ (toCharacters delimiterFound = [] ->
                     more = []
                     /\ ambiguousInRun hprops (hole :: afterHole) rest
                        ++ ambiguousFrom hprops rest = []
                     /\ Forall
                          (fun hole =>
                             NatSet.member hole (emptyHolesHP hprops) = false)
                          ((hole :: afterHole) ++ holeIndices rest))).
  { intros rest hole afterHole laterRest.
    rewrite delimiter_cons, charactersBeforeStop_cons.
    cbn [ambiguousInRun].
    unfold isAmbiguousAt, isStopAt, holeCharacters. rewrite !caseHole_kind.
    destruct (holeKind hprops hole) as
      [emptyHole | filledHole filling | pluggedHole filling | undefHole]
      eqn:kindIs;
      try (intros found; discriminate found);
      (* A filled or plugged hole is not empty. *)
      assert (notEmpty : NatSet.member hole (emptyHolesHP hprops) = false)
        by (unfold holeKind, caseHole in kindIs;
            destruct (NatSet.member hole (emptyHolesHP hprops));
            [discriminate kindIs | reflexivity]);
      cbn [pieceText];
      destruct (isUnit (fillingToText filling)) eqn:fillingUnit;
      (* A unit filling has no characters, and the search goes on; any
         other is the delimiter. *)
      solve [ intros found;
              rewrite (proj1 (unitLaw _) fillingUnit);
              destruct (laterRest found) as [more [charactersAre emptyCase]];
              exists more; split; [exact charactersAre |];
              intros isEmpty;
              destruct (emptyCase isEmpty)
                as [moreNil [noneAhead noEmptyAhead]];
              split; [exact moreNil |]; split; [exact noneAhead |];
              constructor; [exact notEmpty | exact noEmptyAhead]
            | intros found; injection found as foundIs; subst delimiterFound;
              eexists; split; [reflexivity |];
              intros isEmpty;
              contradiction (notUnitCharacters _ fillingUnit isEmpty) ]. }
  intros rest.
  induction rest as [chunkText | prefix holeRun afterNode afterFound];
    intros laterHoles;
    induction laterHoles as [| hole afterHole laterFound];
    try (apply atHole; exact laterFound).
  - intros found. injection found as foundIs. subst delimiterFound.
    exists []. split; [cbn; rewrite app_nil_r; reflexivity |].
    intros _. split; [reflexivity |]. split; [reflexivity |].
    simpl. constructor.
  - rewrite delimiter_nil_compose, charactersBeforeStop_nil_compose.
    destruct (isUnit prefix) eqn:prefixUnit.
    + rewrite (proj1 (unitLaw _) prefixUnit). apply afterFound.
    + intros found. injection found as foundIs. subst delimiterFound.
      eexists. split; [reflexivity |]. intros isEmpty.
      contradiction (notUnitCharacters _ prefixUnit isEmpty).
Qed.

End SchemaSide.

(** The input, [firstText] then [pieces], holds [wanted] then [more]:
    [wanted] ends in the first text, or in a piece, of which it wants a
    non-empty part. [Character] is the type of the characters. *)
Lemma pieces_cut {Character : Type} (pieces : list (list Character)) :
  forall firstText wanted more : list Character,
  Forall (fun piece => piece <> []) pieces ->
  firstText ++ concat pieces = wanted ++ more ->
  (exists firstRest : list Character,
     firstText = wanted ++ firstRest /\ firstRest ++ concat pieces = more)
  \/ (exists (earlier : list (list Character))
             (wantedAtPiece piece restInput : list Character)
             (laterPieces : list (list Character)),
        pieces = earlier ++ piece :: laterPieces
        /\ wanted = firstText ++ concat earlier ++ wantedAtPiece
        /\ wantedAtPiece <> [] /\ piece = wantedAtPiece ++ restInput
        /\ restInput ++ concat laterPieces = more).
Proof.
  induction pieces as [| piece laterPieces laterCut];
    intros firstText wanted more nonEmpty inputIs;
    apply app_eq_app in inputIs as
      [middle [[firstIs moreIs] | [wantedIs piecesAre]]].
  - (* All of [wanted] is in the first text. *)
    left. exists middle. split; [exact firstIs |].
    rewrite moreIs. reflexivity.
  - cbn [concat] in piecesAre. symmetry in piecesAre.
    apply app_eq_nil in piecesAre as [middleNil moreNil]. subst.
    left. exists []. rewrite !app_nil_r. split; reflexivity.
  - left. exists middle. split; [exact firstIs |].
    rewrite moreIs. reflexivity.
  - (* [wanted] goes past the first text: read the next piece as part of
       it. *)
    destruct middle as [| middleHead middleRest].
    + left. exists []. rewrite wantedIs, !app_nil_r.
      simpl in piecesAre |- *.
      split; [reflexivity | exact piecesAre].
    + apply Forall_cons_iff in nonEmpty as [pieceNotEmpty laterNotEmpty].
      assert (joinedIs : (firstText ++ piece) ++ concat laterPieces
                         = wanted ++ more).
      { rewrite <- app_assoc. cbn [concat] in piecesAre.
        rewrite wantedIs, <- app_assoc, <- piecesAre. reflexivity. }
      destruct (laterCut (firstText ++ piece) wanted more laterNotEmpty
                  joinedIs)
        as [[firstRest [joinedFirst restIs]]
           | [earlier [wantedAtPiece [cutPiece [restInput
               [laterAfter [laterAre [wantedThere [wantedNotEmpty
                 [cutPieceIs restInputIs]]]]]]]]]].
      * right. exists [], (middleHead :: middleRest), piece, firstRest,
          laterPieces.
        rewrite wantedIs, <- app_assoc in joinedFirst.
        apply app_inv_head in joinedFirst.
        split; [reflexivity |]. split; [exact wantedIs |].
        split; [discriminate |]. split; [exact joinedFirst | exact restIs].
      * right. exists (piece :: earlier), wantedAtPiece, cutPiece, restInput,
          laterAfter.
        split; [rewrite laterAre; reflexivity |].
        split; [rewrite wantedThere; cbn [concat];
                rewrite !app_assoc; reflexivity |].
        split; [exact wantedNotEmpty |].
        split; [exact cutPieceIs | exact restInputIs].
Qed.

(** In a list of holes that the index [marked] splits into
    [holesBefore], [marked] and [holesAfter], a hole up to which [marked]
    has not occurred lies in [holesBefore]. *)
Lemma before_first_occurrence (marked hole : HoleIndex)
    (upToHole laterHoles holesBefore holesAfter : list HoleIndex) :
  (upToHole ++ [hole]) ++ laterHoles = holesBefore ++ marked :: holesAfter
  -> ~ In marked (upToHole ++ [hole]) -> In hole holesBefore.
Proof.
  intros indicesAre notUpToHole.
  destruct (app_eq_app _ _ _ _ indicesAre)
    as [between [[upToHoleIs splitRest] | [beforeIs _]]].
  - (* The holes up to [hole] run past [holesBefore]: by no more than
       nothing, since [marked] is not among them. *)
    destruct between as [| betweenFirst betweenRest].
    + rewrite app_nil_r in upToHoleIs.
      rewrite <- upToHoleIs. apply in_or_app. right. apply in_eq.
    + injection splitRest as firstIs _. subst betweenFirst.
      contradiction notUpToHole. rewrite upToHoleIs.
      apply in_or_app. right. apply in_eq.
  - rewrite beforeIs. apply in_or_app. left.
    apply in_or_app. right. apply in_eq.
Qed.

(** ** Where the match stands in the schema *)

Section SchemaState.
Context {Text : Type} `{TextMonoid Text} {Filling : Type}
  `{HoleFilling Text Filling}.

(** The schema the match reads. *)
Context (expSchema : HExp Text Filling).

(** The occurrences [seenEntries] of empty holes behind the match, each
    with its delimiter, in reading order, all among the holes [seenHoles]
    behind it; the match stands before the holes [laterHoles] of a run,
    then [rest]. Any hole may be behind, ambiguous ones included. *)
Definition OccurrencesBehind (seenHoles : list HoleIndex)
    (seenEntries : list (HoleIndex * option Text))
    (laterHoles : list HoleIndex) (rest : IHExp Text) : Prop :=
  delimitersFrom (props expSchema) [] (structure expSchema)
    = seenEntries ++ delimitersFrom (props expSchema) laterHoles rest
  /\ Forall (fun occurrence => In (fst occurrence) seenHoles) seenEntries.

(** Where the match stands in [expSchema]: past the holes [seenHoles], in
    reading order, with the occurrences [seenEntries] behind it; before
    the holes [laterHoles] of the run, then [rest]. No ambiguous hole is
    behind it: the ambiguous holes ahead are all of the schema's. *)
Definition SchemaAt (seenHoles : list HoleIndex)
    (seenEntries : list (HoleIndex * option Text))
    (laterHoles : list HoleIndex) (rest : IHExp Text) : Prop :=
  seenHoles ++ laterHoles ++ holeIndices rest
    = holeIndices (structure expSchema)
  /\ OccurrencesBehind seenHoles seenEntries laterHoles rest
  /\ ambiguousInRun (props expSchema) laterHoles rest
     ++ ambiguousFrom (props expSchema) rest
     = ambiguousHoles expSchema.

(** At the start, no occurrence is behind. *)
Lemma occurrencesBehind_start :
  OccurrencesBehind [] [] [] (structure expSchema).
Proof. split; [reflexivity | constructor]. Qed.

(** The match starts before the whole structure. *)
Lemma schemaAt_start : SchemaAt [] [] [] (structure expSchema).
Proof.
  split; [reflexivity |]. split; [exact occurrencesBehind_start |].
  rewrite ambiguousHoles_from. reflexivity.
Qed.

(** At the end of a run before a node, the occurrences behind are those
    before the node's run. *)
Lemma occurrencesBehind_enter_run (seenHoles : list HoleIndex)
    (seenEntries : list (HoleIndex * option Text)) (prefix : Text)
    (holeRun : NonEmpty HoleIndex) (afterNode : IHExp Text) :
  OccurrencesBehind seenHoles seenEntries []
    (ICompose prefix holeRun afterNode) ->
  OccurrencesBehind seenHoles seenEntries (nonEmptyToList holeRun)
    afterNode.
Proof.
  intros [entriesAre entriesSeen].
  rewrite delimitersFrom_nil_compose in entriesAre.
  split; [exact entriesAre | exact entriesSeen].
Qed.

(** At the end of a run before a node, the match goes on before the
    node's run. *)
Lemma schemaAt_enter_run (seenHoles : list HoleIndex)
    (seenEntries : list (HoleIndex * option Text)) (prefix : Text)
    (holeRun : NonEmpty HoleIndex) (afterNode : IHExp Text) :
  SchemaAt seenHoles seenEntries [] (ICompose prefix holeRun afterNode) ->
  SchemaAt seenHoles seenEntries (nonEmptyToList holeRun) afterNode.
Proof.
  intros [indicesAre [behind ambiguousAre]].
  rewrite holeIndices_ICompose in indicesAre.
  split; [exact indicesAre |].
  split; [exact (occurrencesBehind_enter_run _ _ _ _ _ behind)
         | exact ambiguousAre].
Qed.

(** Past the hole [hole], ambiguous or not, it is among the holes behind,
    and so is its occurrence, if it is empty. *)
Lemma occurrencesBehind_hole (seenHoles : list HoleIndex)
    (seenEntries : list (HoleIndex * option Text)) (hole : HoleIndex)
    (afterHole : list HoleIndex) (rest : IHExp Text) :
  OccurrencesBehind seenHoles seenEntries (hole :: afterHole) rest ->
  OccurrencesBehind (seenHoles ++ [hole])
    (seenEntries
     ++ (if NatSet.member hole (emptyHolesHP (props expSchema))
         then [(hole, delimiter (props expSchema) afterHole rest)]
         else []))
    afterHole rest.
Proof.
  intros [entriesAre entriesSeen].
  split; [rewrite <- app_assoc, <- delimitersFrom_cons; exact entriesAre |].
  apply Forall_app. split.
  - apply (Forall_impl _ (fun occurrence seen => in_or_app _ _ _
                            (or_introl seen))).
    exact entriesSeen.
  - destruct (NatSet.member hole (emptyHolesHP (props expSchema)));
      constructor; [| constructor].
    apply in_or_app. right. left. reflexivity.
Qed.

(** Past the hole [hole], if it is not ambiguous, it is among the holes
    seen, and so is its occurrence, if it is empty. *)
Lemma schemaAt_hole (seenHoles : list HoleIndex)
    (seenEntries : list (HoleIndex * option Text)) (hole : HoleIndex)
    (afterHole : list HoleIndex) (rest : IHExp Text) :
  isAmbiguousAt (props expSchema) hole afterHole rest = false ->
  SchemaAt seenHoles seenEntries (hole :: afterHole) rest ->
  SchemaAt (seenHoles ++ [hole])
    (seenEntries
     ++ (if NatSet.member hole (emptyHolesHP (props expSchema))
         then [(hole, delimiter (props expSchema) afterHole rest)]
         else []))
    afterHole rest.
Proof.
  intros notAmbiguous [indicesAre [behind ambiguousAre]].
  split; [rewrite <- app_assoc; exact indicesAre |].
  split; [exact (occurrencesBehind_hole _ _ _ _ _ behind) |].
  cbn [ambiguousInRun] in ambiguousAre.
  rewrite notAmbiguous in ambiguousAre. exact ambiguousAre.
Qed.

(** At an ambiguous hole, the match stands at the schema's first
    ambiguous hole. *)
Lemma schemaAt_ambiguous (seenHoles : list HoleIndex)
    (seenEntries : list (HoleIndex * option Text)) (hole : HoleIndex)
    (afterHole : list HoleIndex) (rest : IHExp Text) :
  isAmbiguousAt (props expSchema) hole afterHole rest = true ->
  SchemaAt seenHoles seenEntries (hole :: afterHole) rest ->
  exists laterAmbiguous : list HoleIndex,
    ambiguousHoles expSchema = hole :: laterAmbiguous.
Proof.
  intros ambiguousHere [_ [_ ambiguousAre]].
  cbn [ambiguousInRun] in ambiguousAre. rewrite ambiguousHere in ambiguousAre.
  eexists. rewrite <- ambiguousAre. reflexivity.
Qed.

(** The walk that stops at the holes [stopHoles] reaches the hole
    [hole]: it stands at [hole] somewhere in the schema, [hole] is not
    ambiguous there, and neither [hole] nor any hole behind it is a
    stop hole. *)
Definition ReachedHole (stopHoles : list HoleIndex) (hole : HoleIndex)
  : Prop :=
  exists (seenHoles : list HoleIndex)
         (seenEntries : list (HoleIndex * option Text))
         (afterHole : list HoleIndex) (rest : IHExp Text),
    SchemaAt seenHoles seenEntries (hole :: afterHole) rest
    /\ isAmbiguousAt (props expSchema) hole afterHole rest = false
    /\ ~ In hole stopHoles
    /\ Forall (fun seenHole => ~ In seenHole stopHoles) seenHoles.

(** No hole of [stopHoles] occurs in the structure. *)
Definition StopsAbsent (stopHoles : list HoleIndex) : Prop :=
  forall hole : HoleIndex,
  In hole stopHoles -> ~ In hole (holeIndices (structure expSchema)).

(** No empty index of the schema occurs twice. *)
Definition NoRepeatedEmpty : Prop :=
  forall hole : HoleIndex, In hole (repeatedHoles expSchema) ->
  NatSet.member hole (emptyHolesHP (props expSchema)) = false.

(** When no empty index repeats, no empty hole ahead of the match is
    among the holes behind it. *)
Lemma schemaAt_unseen_ahead (seenHoles : list HoleIndex)
    (seenEntries : list (HoleIndex * option Text))
    (laterHoles : list HoleIndex) (rest : IHExp Text) :
  NoRepeatedEmpty ->
  SchemaAt seenHoles seenEntries laterHoles rest ->
  forall hole : HoleIndex,
  In hole (laterHoles ++ holeIndices rest) ->
  NatSet.member hole (emptyHolesHP (props expSchema)) = true ->
  ~ In hole seenHoles.
Proof.
  intros emptyOnce [indicesAre _] hole ahead isEmpty seen.
  rewrite (emptyOnce hole) in isEmpty; [discriminate isEmpty |].
  apply (proj2 (proj2 (repeatedHoles_spec expSchema) hole)).
  rewrite <- indicesAre, count_occ_app.
  (* Stated at [HoleIndex], as the goal's count is, so that [lia] sees
     one term. *)
  apply (@count_occ_In HoleIndex N.eq_dec) in seen, ahead. lia.
Qed.

(** The match stands at a hole of the structure. *)
Lemma schemaAt_occurs (seenHoles : list HoleIndex)
    (seenEntries : list (HoleIndex * option Text)) (hole : HoleIndex)
    (afterHole : list HoleIndex) (rest : IHExp Text) :
  SchemaAt seenHoles seenEntries (hole :: afterHole) rest ->
  In hole (holeIndices (structure expSchema)).
Proof.
  intros [indicesAre _]. rewrite <- indicesAre.
  apply in_or_app. right. left. reflexivity.
Qed.

(** A hole the walk reaches occurs in the structure. *)
Lemma reachedHole_occurs (stopHoles : list HoleIndex) (hole : HoleIndex) :
  ReachedHole stopHoles hole -> In hole (holeIndices (structure expSchema)).
Proof.
  intros [seenHoles [seenEntries [afterHole [rest [here _]]]]].
  exact (schemaAt_occurs _ _ _ _ _ here).
Qed.

(** A defined hole is not undefined. *)
Lemma holeKind_defined (hprops : HoleProps Filling) (hole : HoleIndex) :
  IsDefined hole hprops -> holeKind hprops hole <> NUndef hole.
Proof.
  unfold IsDefined, isDefined, holeKind, caseHole, NatSet.member.
  rewrite !NatMap.member_lookup.
  destruct (NatMap.lookup hole (emptyHolesHP hprops));
    destruct (NatMap.lookup hole (filledHolesHP hprops));
    destruct (NatMap.lookup hole (pluggedHolesHP hprops));
    simpl; congruence.
Qed.

(** A hole is empty, by its kind, exactly when it is in the empty
    set. *)
Lemma holeKind_empty (hprops : HoleProps Filling) (hole : HoleIndex) :
  holeKind hprops hole = NEmpty hole
  <-> NatSet.member hole (emptyHolesHP hprops) = true.
Proof.
  unfold holeKind, caseHole.
  destruct (NatSet.member hole (emptyHolesHP hprops)); [tauto |].
  destruct (NatMap.lookup hole (filledHolesHP hprops));
    [| destruct (NatMap.lookup hole (pluggedHolesHP hprops))];
    split; discriminate.
Qed.

(** Each empty hole's filling. *)
Context (fillingOf : HoleIndex -> Filling).

(** A hole defined in the schema stays defined once the holes
    [seenHoles] are filled. *)
Lemma fillEmptyHoles_defined (seenHoles : list HoleIndex)
    (hole : HoleIndex) :
  IsDefined hole (props expSchema) ->
  holeKind (fillEmptyHoles fillingOf seenHoles (props expSchema)) hole
  <> NUndef hole.
Proof.
  intros holeDefined. rewrite fillEmptyHoles_kind.
  destruct (_ && _); [discriminate |].
  apply holeKind_defined. exact holeDefined.
Qed.

(** A hole empty in the schema stays empty once the holes [seenHoles]
    are filled, if it is not among them. *)
Lemma fillEmptyHoles_unseen_empty (seenHoles : list HoleIndex)
    (hole : HoleIndex) :
  ~ In hole seenHoles ->
  NatSet.member hole (emptyHolesHP (props expSchema)) = true ->
  NatSet.member hole
    (emptyHolesHP (fillEmptyHoles fillingOf seenHoles (props expSchema)))
  = true.
Proof.
  intros notSeen emptyInSchema.
  apply holeKind_empty. rewrite fillEmptyHoles_kind, emptyInSchema.
  replace (existsb (N.eqb hole) seenHoles) with false.
  - apply holeKind_empty. exact emptyInSchema.
  - symmetry. apply Bool.not_true_iff_false. intros found.
    apply existsb_exists in found as [seenHole [inSeen sameHole]].
    apply N.eqb_eq in sameHole. subst seenHole.
    exact (notSeen inSeen).
Qed.

(** A hole empty in [hprops] once the holes [seenHoles] are filled is
    empty in [hprops] and not among them. *)
Lemma fillEmptyHoles_empty_unseen (hprops : HoleProps Filling)
    (seenHoles : list HoleIndex) (hole : HoleIndex) :
  holeKind (fillEmptyHoles fillingOf seenHoles hprops) hole = NEmpty hole ->
  NatSet.member hole (emptyHolesHP hprops) = true /\ ~ In hole seenHoles.
Proof.
  intros kindIs. rewrite fillEmptyHoles_kind in kindIs.
  destruct (NatSet.member hole (emptyHolesHP hprops)
            && existsb (N.eqb hole) seenHoles) eqn:filledBehind;
    [discriminate |].
  apply holeKind_empty in kindIs. rewrite kindIs in filledBehind.
  cbn [andb] in filledBehind.
  split; [exact kindIs |].
  intros seen. apply Bool.not_true_iff_false in filledBehind.
  apply filledBehind, existsb_exists. exists hole.
  split; [exact seen | apply N.eqb_refl].
Qed.

(** At a hole empty in the schema and not behind the match, the delimiter
    of its first occurrence is the schema's delimiter there, whether there
    is one or not: no occurrence of it is behind. *)
Lemma occurrencesBehind_first_delimiter (seenHoles : list HoleIndex)
    (seenEntries : list (HoleIndex * option Text)) (hole : HoleIndex)
    (afterHole : list HoleIndex) (rest : IHExp Text) :
  OccurrencesBehind seenHoles seenEntries (hole :: afterHole) rest ->
  NatSet.member hole (emptyHolesHP (props expSchema)) = true ->
  ~ In hole seenHoles ->
  firstDelimiter expSchema hole = delimiter (props expSchema) afterHole rest.
Proof.
  intros [entriesAre entriesSeen] emptyInSchema notSeen.
  unfold firstDelimiter.
  rewrite entriesAre, delimitersFrom_cons, emptyInSchema.
  rewrite find_app_none.
  - cbn [app find fst]. rewrite N.eqb_refl. reflexivity.
  - intros occurrence inSeen. apply N.eqb_neq. intros sameHole.
    apply notSeen. rewrite <- sameHole.
    rewrite Forall_forall in entriesSeen. exact (entriesSeen _ inSeen).
Qed.

(** A hole the match finds empty, with the holes behind it filled, is
    empty in the schema and not among the holes behind; it has a
    delimiter there, if it is not ambiguous, and that is the delimiter of
    its first occurrence. *)
Lemma schemaAt_empty (seenHoles : list HoleIndex)
    (seenEntries : list (HoleIndex * option Text)) (hole : HoleIndex)
    (afterHole : list HoleIndex) (rest : IHExp Text) :
  isAmbiguousAt (props expSchema) hole afterHole rest = false ->
  SchemaAt seenHoles seenEntries (hole :: afterHole) rest ->
  holeKind (fillEmptyHoles fillingOf seenHoles (props expSchema)) hole
  = NEmpty hole ->
  NatSet.member hole (emptyHolesHP (props expSchema)) = true
  /\ ~ In hole seenHoles
  /\ exists delimiterFound : Text,
       delimiter (props expSchema) afterHole rest = Some delimiterFound
       /\ firstDelimiter expSchema hole = Some delimiterFound.
Proof.
  intros notAmbiguous [_ [behind _]] kindIs.
  destruct (fillEmptyHoles_empty_unseen (props expSchema) seenHoles hole
              kindIs) as [emptyInSchema notSeen].
  split; [exact emptyInSchema |]. split; [exact notSeen |].
  unfold isAmbiguousAt in notAmbiguous.
  replace (caseHole hole (props expSchema) false true (fun _ => false)
             (fun _ => false)) with true in notAmbiguous
    by (unfold caseHole; rewrite emptyInSchema; reflexivity).
  destruct (delimiter (props expSchema) afterHole rest)
    as [delimiterFound |] eqn:delimiterIs; [| discriminate].
  exists delimiterFound. split; [reflexivity |].
  rewrite (occurrencesBehind_first_delimiter _ _ _ _ _ behind emptyInSchema
             notSeen).
  exact delimiterIs.
Qed.

End SchemaState.

Section SchemaLiterals.
Context {Text Filling Character : Type} `{TextMonoid Text}
  `{TextLike Text Character} `{HoleFilling Text Filling}.

(** The schema the match reads, each hole's placeholder in its
    rendering, and each empty hole's filling. *)
Context (expSchema : HExp Text Filling) (placeholder : HoleIndex -> Text)
  (fillingOf : HoleIndex -> Filling).

(** A hole the match reads as a literal, filled or plugged once the
    holes behind it are filled, has the characters the rendering puts
    there: its filling's, or, for a repeated empty index filled earlier,
    its placeholder's, by the read-back law for that hole. *)
Lemma schemaAt_literal (seenHoles : list HoleIndex)
    (seenEntries : list (HoleIndex * option Text)) (hole : HoleIndex)
    (afterHole : list HoleIndex) (rest : IHExp Text) (filling : Filling) :
  (NatSet.member hole (emptyHolesHP (props expSchema)) = true ->
   In hole (repeatedHoles expSchema) ->
   toCharacters (fillingToText (fillingOf hole))
   = toCharacters (placeholder hole)) ->
  SchemaAt expSchema seenHoles seenEntries (hole :: afterHole) rest ->
  holeKind (fillEmptyHoles fillingOf seenHoles (props expSchema)) hole
    = NFilled hole filling
  \/ holeKind (fillEmptyHoles fillingOf seenHoles (props expSchema)) hole
     = NPlugged hole filling ->
  toCharacters (fillingToText filling)
  = holeCharacters placeholder (props expSchema) hole.
Proof.
  intros readBack here kindIs.
  unfold holeCharacters.
  rewrite fillEmptyHoles_kind in kindIs.
  destruct (NatSet.member hole (emptyHolesHP (props expSchema))
            && existsb (N.eqb hole) seenHoles) eqn:filledBehind.
  - (* Filled by the match at an earlier occurrence: a repeated empty
       index. *)
    destruct kindIs as [filledIs | pluggedIs]; [| discriminate].
    injection filledIs as fillingIs. subst filling.
    apply andb_prop in filledBehind as [isEmpty seenBefore].
    assert (kindEmpty : holeKind (props expSchema) hole = NEmpty hole)
      by (apply holeKind_empty; exact isEmpty).
    rewrite kindEmpty. cbn [pieceText].
    apply readBack; [exact isEmpty |].
    apply (proj2 (proj2 (repeatedHoles_spec expSchema) hole)).
    destruct here as [indicesAre _]. rewrite <- indicesAre.
    apply existsb_exists in seenBefore as [seenHole [inSeen sameHole]].
    apply N.eqb_eq in sameHole. subst seenHole.
    rewrite count_occ_app. cbn [count_occ app].
    destruct (N.eq_dec hole hole) as [_ | different];
      [| contradiction different; reflexivity].
    (* Stated at [HoleIndex], as the goal's count is, so that [lia] sees
       one term. *)
    apply (@count_occ_In HoleIndex N.eq_dec) in inSeen. lia.
  - destruct kindIs as [filledIs | pluggedIs];
      [rewrite filledIs | rewrite pluggedIs]; reflexivity.
Qed.

End SchemaLiterals.

(** ** Reading the characters ahead *)

Section ReadingAhead.
Context {Text Filling Character : Type} `{CharacterEq Character}.

(** The match [continuation], started on any first text and fed any
    non-empty pieces that together make [ahead], is the same, once
    finished, as [expected]. *)
Definition ReadsAhead
    (continuation : list Character -> IncResult Text Filling Character)
    (ahead : list Character) (expected : IncResult Text Filling Character)
  : Prop :=
  forall (firstText : list Character) (pieces : list (list Character)),
  Forall (fun piece => piece <> []) pieces ->
  firstText ++ concat pieces = ahead ->
  SameResult (finish (feedPieces (continuation firstText) pieces))
    expected.

(** The match [continuation], started on any first text and fed any
    non-empty pieces that make a proper prefix of [ahead], is
    partial. *)
Definition PartialAhead
    (continuation : list Character -> IncResult Text Filling Character)
    (ahead : list Character) : Prop :=
  forall (firstText : list Character) (pieces : list (list Character)),
  Forall (fun piece => piece <> []) pieces ->
  IsPrefix (firstText ++ concat pieces) ahead ->
  length (firstText ++ concat pieces) < length ahead ->
  resultOutcome (feedPieces (continuation firstText) pieces) = Partial.

(** The result [incResult] has failed with the message [message], with
    any input unread. *)
Definition FailsWith (message : FailureMessage Character)
    (incResult : IncResult Text Filling Character) : Prop :=
  exists unread : list Character,
    resultOutcome incResult = Failed unread message.

(** The match [continuation], started on any first text and fed any
    non-empty pieces that together start with [ahead], has failed with
    [message], and so has its finish. *)
Definition FailsAhead (message : FailureMessage Character)
    (continuation : list Character -> IncResult Text Filling Character)
    (ahead : list Character) : Prop :=
  forall (firstText : list Character) (pieces : list (list Character)),
  Forall (fun piece => piece <> []) pieces ->
  IsPrefix ahead (firstText ++ concat pieces) ->
  FailsWith message (feedPieces (continuation firstText) pieces)
  /\ FailsWith message (finish (feedPieces (continuation firstText) pieces)).

(** The match [continuation], started on any first text and fed any
    non-empty pieces that make [readText], is, cut there, the match
    [continuationAfter] started on a first text and fed non-empty pieces
    that make [readAfter]. *)
Definition CutsTo
    (continuation : list Character -> IncResult Text Filling Character)
    (readText : list Character)
    (continuationAfter : list Character -> IncResult Text Filling Character)
    (readAfter : list Character) : Prop :=
  forall (firstText : list Character) (pieces : list (list Character)),
  Forall (fun piece => piece <> []) pieces ->
  firstText ++ concat pieces = readText ->
  exists (firstTextAfter : list Character)
         (piecesAfter : list (list Character)),
    Forall (fun piece => piece <> []) piecesAfter
    /\ firstTextAfter ++ concat piecesAfter = readAfter
    /\ SameResult (feedPieces (continuation firstText) pieces)
         (feedPieces (continuationAfter firstTextAfter) piecesAfter).

(** With nothing ahead, only the empty input is left: the match is the
    one finished on it. *)
Lemma readsAhead_nil
    (continuation : list Character -> IncResult Text Filling Character)
    (expected : IncResult Text Filling Character) :
  SameResult (finish (continuation [])) expected ->
  ReadsAhead continuation [] expected.
Proof.
  intros finished firstText pieces nonEmpty inputIs.
  apply app_eq_nil in inputIs as [firstNil piecesNil]. subst firstText.
  destruct pieces as [| piece laterPieces]; [exact finished |].
  apply Forall_cons_iff in nonEmpty as [pieceNotEmpty _].
  apply app_eq_nil in piecesNil as [pieceNil _].
  contradiction.
Qed.

(** Nothing is a proper prefix of nothing. *)
Lemma partialAhead_nil
    (continuation : list Character -> IncResult Text Filling Character) :
  PartialAhead continuation [].
Proof.
  intros firstText pieces _ _ shorter. simpl in shorter. lia.
Qed.

(** A match the same as another on every first text cuts to it on the
    same text, in the same pieces. *)
Lemma cutsTo_same
    (continuation continuationSame
       : list Character -> IncResult Text Filling Character)
    (readText : list Character) :
  (forall firstText : list Character,
     SameResult (continuation firstText) (continuationSame firstText)) ->
  CutsTo continuation readText continuationSame readText.
Proof.
  intros same firstText pieces nonEmpty inputIs.
  exists firstText, pieces.
  split; [exact nonEmpty |]. split; [exact inputIs |].
  apply sameResult_feedPieces, same.
Qed.

(** A cut carries the round trip's claim back across it. *)
Lemma readsAhead_cut
    (continuation : list Character -> IncResult Text Filling Character)
    (readText : list Character)
    (continuationAfter : list Character -> IncResult Text Filling Character)
    (readAfter : list Character)
    (expected : IncResult Text Filling Character) :
  CutsTo continuation readText continuationAfter readAfter ->
  ReadsAhead continuationAfter readAfter expected ->
  ReadsAhead continuation readText expected.
Proof.
  intros cuts afterReads firstText pieces nonEmpty inputIs.
  destruct (cuts firstText pieces nonEmpty inputIs)
    as [firstTextAfter [piecesAfter [afterNotEmpty [afterIs sameAfter]]]].
  eapply sameResult_trans; [apply sameResult_finish; exact sameAfter |].
  exact (afterReads firstTextAfter piecesAfter afterNotEmpty afterIs).
Qed.

(** A cut to a proper prefix of what the match after it is partial on
    leaves the match partial. *)
Lemma partialAhead_cut
    (continuation : list Character -> IncResult Text Filling Character)
    (readText : list Character)
    (continuationAfter : list Character -> IncResult Text Filling Character)
    (readAfter aheadAfter firstText : list Character)
    (pieces : list (list Character)) :
  CutsTo continuation readText continuationAfter readAfter ->
  PartialAhead continuationAfter aheadAfter ->
  IsPrefix readAfter aheadAfter -> length readAfter < length aheadAfter ->
  Forall (fun piece => piece <> []) pieces ->
  firstText ++ concat pieces = readText ->
  resultOutcome (feedPieces (continuation firstText) pieces) = Partial.
Proof.
  intros cuts partialAfter afterPrefix afterShorter nonEmpty inputIs.
  destruct (cuts firstText pieces nonEmpty inputIs)
    as [firstTextAfter [piecesAfter [afterNotEmpty [afterIs sameAfter]]]].
  destruct (sameAfter []) as [_ sameOutcome].
  (* No further pieces: the outcomes themselves are equal. *)
  change (resultOutcome (feedPieces (continuation firstText) pieces)
          = resultOutcome (feedPieces (continuationAfter firstTextAfter)
                             piecesAfter))
    in sameOutcome.
  rewrite sameOutcome.
  apply partialAfter;
    [exact afterNotEmpty | rewrite afterIs; exact afterPrefix
    | rewrite afterIs; exact afterShorter].
Qed.

(** A result the same as a failed one has failed with the same
    message. *)
Lemma failsWith_same (first second : IncResult Text Filling Character)
    (message : FailureMessage Character) :
  SameResult first second -> FailsWith message second ->
  FailsWith message first.
Proof.
  intros same [unread secondFailed]. exists unread.
  destruct (same []) as [_ sameOutcome].
  exact (eq_trans sameOutcome secondFailed).
Qed.

(** A cut, whatever input follows what it cuts, carries the failure
    claim back across it. *)
Lemma failsAhead_cut (message : FailureMessage Character)
    (continuation : list Character -> IncResult Text Filling Character)
    (readText : list Character)
    (continuationAfter : list Character -> IncResult Text Filling Character)
    (readAfter : list Character) :
  (forall extra : list Character,
     CutsTo continuation (readText ++ extra) continuationAfter
       (readAfter ++ extra)) ->
  FailsAhead message continuationAfter readAfter ->
  FailsAhead message continuation readText.
Proof.
  intros cuts afterFails firstText pieces nonEmpty [extra inputIs].
  destruct (cuts extra firstText pieces nonEmpty inputIs)
    as [firstTextAfter [piecesAfter [afterNotEmpty [afterIs sameAfter]]]].
  destruct (afterFails firstTextAfter piecesAfter afterNotEmpty
              (ex_intro _ extra afterIs))
    as [failsNow failsFinished].
  split.
  - exact (failsWith_same _ _ message sameAfter failsNow).
  - exact (failsWith_same _ _ message (sameResult_finish _ _ sameAfter)
             failsFinished).
Qed.

(** A failed match has failed on any input, and so has its finish. *)
Lemma failsAhead_failed (message : FailureMessage Character)
    (views : HExp Text Filling * HExp Text Filling) :
  FailsAhead message (fun inputText => failedResult views inputText message)
    [].
Proof.
  intros firstText pieces _ _.
  rewrite finish_feedPieces, !feedPieces_failed.
  split; exists firstText; reflexivity.
Qed.

(** A scan of the hole [hole] whose fold [holeFold] rejects with
    [reason] whatever it reads fails with that rejection on any input,
    and so does its finish. *)
Lemma scan_fails_rejecting (hole : HoleIndex)
    (viewsOf : list Character + Filling
               -> HExp Text Filling * HExp Text Filling)
    (onFilling : Filling -> list Character
                 -> IncResult Text Filling Character)
    (holeFold : FillingFold Character Filling)
    (reason ahead : list Character) :
  (forall text : list Character,
     fillingRejected (foldMore holeFold text) = Some reason) ->
  FailsAhead (HoleRejected hole reason)
    (scanFrom hole viewsOf onFilling (MkHoleProgress holeFold [])) ahead.
Proof.
  intros rejectsAll firstText pieces _ _.
  (* The scan has failed on its first text, and stays failed. *)
  pose proof (sameResult_feedPieces _ _ pieces
                (scanFrom_rejected_same hole viewsOf onFilling holeFold []
                   firstText reason (rejectsAll firstText)))
    as sameFed.
  rewrite feedPieces_failed in sameFed.
  split.
  - apply (failsWith_same _ _ _ sameFed). exists firstText. reflexivity.
  - apply (failsWith_same _ _ _ (sameResult_finish _ _ sameFed)).
    exists firstText. reflexivity.
Qed.

(** A literal, cut where it ends: the match [onRest] on the characters
    [more] after it. *)
Lemma lit_cut (literal more : list Character)
    (view : list Character -> HExp Text Filling * HExp Text Filling)
    (onRest : list Character -> IncResult Text Filling Character) :
  CutsTo (lit literal view onRest) (literal ++ more) onRest more.
Proof.
  intros firstText pieces nonEmpty inputIs.
  destruct (pieces_cut pieces firstText literal more nonEmpty inputIs)
    as [[firstRest [firstIs restIs]]
       | [earlier [wantedAtPiece [piece [restInput [laterPieces
           [piecesAre [literalIs [wantedNotEmpty [pieceIs restIs]]]]]]]]]].
  - (* The literal ends in the first text. *)
    exists firstRest, pieces.
    split; [exact nonEmpty | split; [exact restIs |]].
    subst firstText. apply sameResult_feedPieces.
    unfold lit. apply literalFrom_read.
  - (* The literal ends in a piece. *)
    exists restInput, laterPieces.
    subst pieces.
    apply Forall_app in nonEmpty as [earlierNotEmpty pieceAndLater].
    apply Forall_cons_iff in pieceAndLater as [_ laterNotEmpty].
    split; [exact laterNotEmpty | split; [exact restIs |]].
    exact (lit_pieces_read_from view onRest literal firstText
             wantedAtPiece piece restInput earlier laterPieces
             earlierNotEmpty literalIs wantedNotEmpty pieceIs).
Qed.

(** A literal, then what [onRest] reads after it. *)
Lemma lit_reads (literal more : list Character)
    (view : list Character -> HExp Text Filling * HExp Text Filling)
    (onRest : list Character -> IncResult Text Filling Character)
    (expected : IncResult Text Filling Character) :
  ReadsAhead onRest more expected ->
  ReadsAhead (lit literal view onRest) (literal ++ more) expected.
Proof.
  intros restReads.
  exact (readsAhead_cut _ _ _ _ _ (lit_cut literal more view onRest)
           restReads).
Qed.

(** A literal, then what [onRest] is partial on after it. *)
Lemma lit_partial (literal more : list Character)
    (view : list Character -> HExp Text Filling * HExp Text Filling)
    (onRest : list Character -> IncResult Text Filling Character) :
  PartialAhead onRest more ->
  PartialAhead (lit literal view onRest) (literal ++ more).
Proof.
  intros restPartial firstText pieces nonEmpty inputPrefix inputShorter.
  destruct (properPrefix_app _ literal more inputPrefix inputShorter)
    as [[[wanted literalIs] shorterThanLiteral]
       | [moreRead [inputIs [readPrefix readShorter]]]].
  - (* The input ends inside the literal. *)
    apply (lit_pieces_partial_from view onRest literal firstText wanted
             pieces nonEmpty).
    + rewrite literalIs, <- app_assoc. reflexivity.
    + intros wantedNil. subst wanted.
      rewrite app_nil_r in literalIs. rewrite literalIs in shorterThanLiteral.
      lia.
  - (* The input runs past the literal: the match after it is fed a
       proper prefix of [more]. *)
    exact (partialAhead_cut _ _ _ _ _ firstText pieces
             (lit_cut literal moreRead view onRest) restPartial readPrefix
             readShorter nonEmpty inputIs).
Qed.

(** A literal, then the failure of [onRest] on what starts with the
    characters after it. *)
Lemma lit_fails (message : FailureMessage Character)
    (literal more : list Character)
    (view : list Character -> HExp Text Filling * HExp Text Filling)
    (onRest : list Character -> IncResult Text Filling Character) :
  FailsAhead message onRest more ->
  FailsAhead message (lit literal view onRest) (literal ++ more).
Proof.
  intros restFails.
  apply (failsAhead_cut message _ _ onRest more); [| exact restFails].
  intros extra. rewrite <- app_assoc.
  exact (lit_cut literal (more ++ extra) view onRest).
Qed.

End ReadingAhead.

(** ** An empty hole read by the delimited fold *)

Section ScanAhead.
Context {Text Character : Type} `{CharacterEq Character}.

(** The fold's reason once ended, its rejection, its delimiter, and the
    filling the delimiter ends. *)
Context (pastDelimiter : list Character)
  (rejection : list Character -> option (list Character))
  (delimiterText filling : list Character).

(** The filling ends where the delimiter first occurs. *)
Hypothesis endsAtDelimiter :
  delimiterSplit delimiterText (filling ++ delimiterText)
  = (filling, delimiterText).
(** The rejection accepts every prefix of the filling. *)
Hypothesis acceptsFilling : forall prefix : list Character,
  IsPrefix prefix filling -> rejection prefix = None.

(** The hole read, the views while its fold reads, the match after its
    filling, and the result the match is to be the same as. *)
Context (hole : HoleIndex)
  (viewsOf : list Character + list Character
             -> HExp Text (list Character) * HExp Text (list Character))
  (onFilling : list Character -> list Character
               -> IncResult Text (list Character) Character)
  (expected : IncResult Text (list Character) Character).

(** The scan of the hole by the delimited fold, from nothing read. *)
Let scanFromStart
  : list Character -> IncResult Text (list Character) Character :=
  scanFrom hole viewsOf onFilling
    (MkHoleProgress (delimitedFold pastDelimiter rejection delimiterText) []).

(** With a non-empty delimiter, the scan, cut where the fold ends: the
    match after the filling, on the delimiter and the characters [more]
    after it. *)
Lemma scan_cut (more : list Character) :
  delimiterText <> [] ->
  CutsTo scanFromStart (filling ++ delimiterText ++ more)
    (onFilling filling) (delimiterText ++ more).
Proof.
  intros delimiterNotNil firstText pieces nonEmpty inputIs.
  assert (someDelimiter : 0 < length delimiterText)
    by (destruct delimiterText; [contradiction | simpl; lia]).
  rewrite app_assoc in inputIs.
  destruct (pieces_cut pieces firstText (filling ++ delimiterText) more
              nonEmpty inputIs)
    as [[firstRest [firstIs restIs]]
       | [earlier [wantedAtPiece [piece [restInput [laterPieces
           [piecesAre [wantedIs [wantedNotEmpty [pieceIs restIs]]]]]]]]]].
  - (* The fold ends in the first text. *)
    exists (delimiterText ++ firstRest), pieces.
    split; [exact nonEmpty |].
    split; [rewrite <- app_assoc, restIs; reflexivity |].
    destruct (delimitedFold_ending pastDelimiter rejection delimiterText
                filling endsAtDelimiter acceptsFilling [] firstText firstRest
                delimiterNotNil)
      as [notRejected ended];
      [simpl; rewrite length_app; lia
      | simpl; rewrite firstIs, <- app_assoc; reflexivity |].
    apply sameResult_feedPieces.
    exact (scanFrom_ended_same hole viewsOf onFilling _ [] firstText
             filling _ notRejected ended).
  - (* The fold ends in a piece. *)
    exists (delimiterText ++ restInput), laterPieces.
    subst pieces.
    apply Forall_app in nonEmpty as [earlierNotEmpty pieceAndLater].
    apply Forall_cons_iff in pieceAndLater as [pieceNotEmpty laterNotEmpty].
    split; [exact laterNotEmpty |].
    split; [rewrite <- app_assoc, restIs; reflexivity |].
    assert (wantedLength : 0 < length wantedAtPiece)
      by (destruct wantedAtPiece; [contradiction | simpl; lia]).
    destruct (delimitedFold_ending pastDelimiter rejection delimiterText
                filling endsAtDelimiter acceptsFilling (firstText :: earlier)
                piece restInput delimiterNotNil)
      as [notRejected ended];
      [cbn [concat]; rewrite wantedIs, !length_app; lia
      | cbn [concat];
        rewrite pieceIs, (app_assoc filling), wantedIs, !app_assoc;
        reflexivity |].
    replace (earlier ++ piece :: laterPieces)
      with ((earlier ++ [piece]) ++ laterPieces)
      by (rewrite <- app_assoc; reflexivity).
    rewrite feedPieces_app.
    apply sameResult_feedPieces.
    apply (scanFrom_pieces_ended hole viewsOf onFilling (earlier ++ [piece])
             _ [] firstText filling (delimiterText ++ restInput)).
    + apply Forall_app. split; [exact earlierNotEmpty |].
      constructor; [exact pieceNotEmpty | constructor].
    + (* Before the piece, the fold reads on: short of the delimiter. *)
      intros count countLess.
      rewrite length_app in countLess. cbn [length] in countLess.
      rewrite firstn_app.
      replace (count - length earlier) with 0 by lia.
      cbn [firstn]. rewrite app_nil_r.
      (* The pieces before [count] and those from it make the earlier
         pieces. *)
      assert (earlierSplit : concat earlier
                             = concat (firstn count earlier)
                               ++ concat (skipn count earlier))
        by (rewrite <- concat_app, firstn_skipn; reflexivity).
      pose proof (delimitedFold_reading pastDelimiter rejection delimiterText
                    filling endsAtDelimiter acceptsFilling
                    (firstText :: firstn count earlier))
        as reading.
      cbv zeta in reading.
      destruct reading as [_ [readsOn _]]; [| | exact readsOn].
      * exists (concat (skipn count earlier) ++ wantedAtPiece).
        cbn [concat]. rewrite wantedIs, earlierSplit, !app_assoc.
        reflexivity.
      * right. cbn [concat]. rewrite wantedIs, earlierSplit, !length_app.
        lia.
    + exact notRejected.
    + exact ended.
Qed.

(** With a non-empty delimiter: the fold ends at the delimiter, handing
    it back with the text after it, and the match goes on there. *)
Lemma scan_reads_delimited (more : list Character) :
  delimiterText <> [] ->
  ReadsAhead (onFilling filling) (delimiterText ++ more) expected ->
  ReadsAhead scanFromStart (filling ++ delimiterText ++ more) expected.
Proof.
  intros delimiterNotNil afterReads.
  exact (readsAhead_cut _ _ _ _ _ (scan_cut more delimiterNotNil)
           afterReads).
Qed.

(** While the input read is a prefix of the filling and the delimiter,
    short of all of it unless the delimiter is empty, the fold reads on:
    the scan is partial, and at the end of input it goes on with all the
    input read as the filling, from nothing. *)
Lemma scan_reading (firstText : list Character)
    (pieces : list (list Character)) :
  Forall (fun piece => piece <> []) pieces ->
  IsPrefix (firstText ++ concat pieces) (filling ++ delimiterText) ->
  delimiterText = []
  \/ length (firstText ++ concat pieces) < length (filling ++ delimiterText)
  ->
  resultOutcome (feedPieces (scanFromStart firstText) pieces) = Partial
  /\ finish (feedPieces (scanFromStart firstText) pieces)
     = finish (onFilling (firstText ++ concat pieces) []).
Proof.
  intros nonEmpty [afterInput inputIn] shortOrEmpty.
  (* After the first text and any of the pieces, the fold reads on, with
     all of it as its filling so far. *)
  assert (readingAt : forall count : nat,
            let reached := fold_left foldMore
                             (firstText :: firstn count pieces)
                             (delimitedFold pastDelimiter rejection
                                delimiterText) in
            ReadsOn reached
            /\ fillingSoFar reached
               = inr (concat (firstText :: firstn count pieces))).
  { intros count.
    (* The pieces before [count] and those from it make the pieces. *)
    assert (piecesSplit : concat pieces
                          = concat (firstn count pieces)
                            ++ concat (skipn count pieces))
      by (rewrite <- concat_app, firstn_skipn; reflexivity).
    pose proof (delimitedFold_reading pastDelimiter rejection delimiterText
                  filling endsAtDelimiter acceptsFilling
                  (firstText :: firstn count pieces))
      as reading.
    cbv zeta in reading. cbv zeta.
    destruct reading as [_ readsOnAndSoFar]; [| | exact readsOnAndSoFar].
    - exists (concat (skipn count pieces) ++ afterInput).
      rewrite inputIn, piecesSplit. cbn [concat]. rewrite !app_assoc.
      reflexivity.
    - destruct shortOrEmpty as [delimiterNil | shorter];
        [left; exact delimiterNil | right].
      rewrite piecesSplit, !length_app in shorter. cbn [concat].
      rewrite !length_app. lia. }
  destruct (scanFrom_pieces_reading hole viewsOf onFilling pieces
              (delimitedFold pastDelimiter rejection delimiterText) []
              firstText nonEmpty)
    as [_ [outcomeIs finishIs]];
    [intros count _; exact (proj1 (readingAt count)) |].
  unfold scanFromStart. split; [exact outcomeIs |].
  rewrite finishIs.
  destruct (readingAt (length pieces)) as [_ soFarIs].
  rewrite firstn_all in soFarIs. rewrite soFarIs.
  reflexivity.
Qed.

(** With the empty delimiter, the fold reads to the end of input: the
    filling is all of it, and the match goes on from nothing. *)
Lemma scan_reads_to_end :
  delimiterText = [] ->
  ReadsAhead (onFilling filling) [] expected ->
  ReadsAhead scanFromStart filling expected.
Proof.
  intros delimiterNil afterReads firstText pieces nonEmpty inputIs.
  destruct (scan_reading firstText pieces nonEmpty)
    as [_ finishIs];
    [exists []; rewrite delimiterNil, inputIs, !app_nil_r; reflexivity
    | left; exact delimiterNil |].
  rewrite finishIs, inputIs.
  exact (afterReads [] [] (Forall_nil _) eq_refl).
Qed.

(** With a non-empty delimiter, the scan is partial short of the end of
    the delimiter, and past it is the match after the filling, fed a
    proper prefix of the delimiter and what follows. *)
Lemma scan_partial_delimited (more : list Character) :
  delimiterText <> [] ->
  PartialAhead (onFilling filling) (delimiterText ++ more) ->
  PartialAhead scanFromStart (filling ++ delimiterText ++ more).
Proof.
  intros delimiterNotNil afterPartial firstText pieces nonEmpty inputPrefix
    inputShorter.
  (* The input ends short of the end of the delimiter, or runs past it;
     split at the filling and the delimiter together. *)
  pose proof (properPrefix_app (firstText ++ concat pieces)
                (filling ++ delimiterText) more)
    as inputCases.
  rewrite <- app_assoc in inputCases.
  destruct (inputCases inputPrefix inputShorter)
    as [[readPrefix readShorter]
       | [moreRead [inputIs [[moreAfter moreIs] readShorter]]]].
  - (* Short of the end of the delimiter, the fold reads on. *)
    exact (proj1 (scan_reading firstText pieces nonEmpty readPrefix
                    (or_intror readShorter))).
  - (* Past it, the match after the filling is fed the delimiter and a
       proper prefix of [more]. *)
    rewrite <- app_assoc in inputIs.
    apply (partialAhead_cut _ _ _ _ (delimiterText ++ more) firstText pieces
             (scan_cut moreRead delimiterNotNil) afterPartial);
      [| | exact nonEmpty | exact inputIs].
    + exists moreAfter. rewrite moreIs, app_assoc. reflexivity.
    + rewrite !length_app. lia.
Qed.

(** With the empty delimiter, the fold reads on over every proper prefix
    of the filling. The claim after the filling is not needed: nothing
    is a proper prefix of nothing. *)
Lemma scan_partial_to_end :
  delimiterText = [] ->
  PartialAhead (onFilling filling) [] ->
  PartialAhead scanFromStart filling.
Proof.
  intros delimiterNil _ firstText pieces nonEmpty inputPrefix _.
  destruct (scan_reading firstText pieces nonEmpty) as [outcomeIs _];
    [rewrite delimiterNil, app_nil_r; exact inputPrefix
    | left; exact delimiterNil
    | exact outcomeIs].
Qed.

(** With a non-empty delimiter, the scan fails on what starts with the
    filling, the delimiter and [more] when the match after the filling
    fails on what starts with the delimiter and [more]. *)
Lemma scan_fails_delimited (message : FailureMessage Character)
    (more : list Character) :
  delimiterText <> [] ->
  FailsAhead message (onFilling filling) (delimiterText ++ more) ->
  FailsAhead message scanFromStart (filling ++ delimiterText ++ more).
Proof.
  intros delimiterNotNil afterFails.
  apply (failsAhead_cut message _ _ (onFilling filling)
           (delimiterText ++ more));
    [| exact afterFails].
  intros extra. rewrite <- !app_assoc.
  exact (scan_cut (more ++ extra) delimiterNotNil).
Qed.

End ScanAhead.

(** ** The round trip *)

Section DelimitedSchema.
Context {Text Character : Type} `{TextMonoid Text}
  `{TextLike Text Character} `{HoleFilling Text (list Character)}.

(** The delimiter of the index [hole] in [expSchema], as characters: the
    one at its first empty occurrence, or none. *)
Definition firstDelimiterCharacters (expSchema : HExp Text (list Character))
    (hole : HoleIndex) : list Character :=
  match firstDelimiter expSchema hole with
  | Some delimiterFound => toCharacters delimiterFound
  | None => []
  end.

(** Each index of [expSchema] read by the delimited fold up to its first
    delimiter, with the reason [pastDelimiterOf] and the rejection
    [rejectionOf] of that index. *)
Definition firstDelimitedFolds `{CharacterEq Character}
    (expSchema : HExp Text (list Character))
    (pastDelimiterOf : HoleIndex -> list Character)
    (rejectionOf : HoleIndex -> list Character -> option (list Character))
    (hole : HoleIndex) : FillingFold Character (list Character) :=
  delimitedFold (pastDelimiterOf hole) (rejectionOf hole)
    (firstDelimiterCharacters expSchema hole).

(** An index that occurs in the structure of [expSchema] and is empty in
    its props. *)
Definition IsEmptyOccurrence (expSchema : HExp Text (list Character))
    (hole : HoleIndex) : Prop :=
  In hole (holeIndices (structure expSchema))
  /\ NatSet.member hole (emptyHolesHP (props expSchema)) = true.

(** [expSchema] with each empty hole filled with [fillingOf]. *)
Definition expFilledWith (expSchema : HExp Text (list Character))
    (fillingOf : HoleIndex -> list Character) : HExp Text (list Character) :=
  MkHExp (structure expSchema)
    (fillEmptyHoles fillingOf (holeIndices (structure expSchema))
       (props expSchema)).

End DelimitedSchema.

Section MatchingRenderings.
Context {Text Character : Type} `{TextMonoid Text} `{CharacterEq Character}
  `{TextLike Text Character} `{HoleFilling Text (list Character)}.

(** A text's characters are joined on append. *)
Hypothesis appendCharacters : forall first second : Text,
  toCharacters (textAppend first second)
  = toCharacters first ++ toCharacters second.
(** The unit text has no characters. *)
Hypothesis unitCharacters : toCharacters textUnit = [].
(** A text is the unit exactly when it has no characters. *)
Hypothesis unitExactlyEmpty : forall text : Text,
  isUnit text = true <-> toCharacters text = [].

(** The schema, each hole's placeholder in its rendering, and each
    index's reason once its fold has ended, and rejection. *)
Context (expSchema : HExp Text (list Character))
  (placeholder : HoleIndex -> Text)
  (pastDelimiterOf : HoleIndex -> list Character)
  (rejectionOf : HoleIndex -> list Character -> option (list Character)).

(** Each empty hole's filling: the characters of its placeholder. *)
Let fillingOf (hole : HoleIndex) : list Character :=
  toCharacters (placeholder hole).
(** Each index's delimiter: the one at its first empty occurrence. *)
Let delimiterOf : HoleIndex -> list Character :=
  firstDelimiterCharacters expSchema.
(** Each index read by the delimited fold up to its delimiter. *)
Let holeFold : HoleIndex -> FillingFold Character (list Character) :=
  firstDelimitedFolds expSchema pastDelimiterOf rejectionOf.

(** The schema with each empty hole filled with its filling. *)
Let expFilled : HExp Text (list Character) :=
  expFilledWith expSchema fillingOf.

Section NodeReads.

(** The fold the match is given for each index. *)
Variable givenFold : HoleIndex -> FillingFold Character (list Character).
(** The holes at which the walk stops: the claim holds there whatever is
    ahead, such as when the match fails there on any input. *)
Variable stopHoles : list HoleIndex.
(** Every stop hole is empty in the schema. Otherwise a filled stop hole
    is read as a literal, not stopped at, and no hole after it counts as
    reached, so the walk has no facts about those holes. *)
Hypothesis stopsEmpty : forall hole : HoleIndex,
  In hole stopHoles -> NatSet.member hole (emptyHolesHP (props expSchema))
  = true.
(** Each empty hole the walk reaches is read by a fold that agrees, until
    they end, with the delimited fold up to its first delimiter. *)
Hypothesis reachedFoldsAgree : forall hole : HoleIndex,
  ReachedHole expSchema stopHoles hole -> IsEmptyOccurrence expSchema hole
  -> FoldsAgreeUntilEnded (holeFold hole) (givenFold hole).
(** Every index the walk reaches is defined. *)
Hypothesis reachedDefined : forall hole : HoleIndex,
  ReachedHole expSchema stopHoles hole -> IsDefined hole (props expSchema).
(** Each empty hole the walk reaches has a filling that ends where its
    delimiter first occurs. *)
Hypothesis reachedFillingsEnd : forall hole : HoleIndex,
  ReachedHole expSchema stopHoles hole -> IsEmptyOccurrence expSchema hole ->
  delimiterSplit (delimiterOf hole) (fillingOf hole ++ delimiterOf hole)
  = (fillingOf hole, delimiterOf hole).
(** Each empty hole the walk reaches has a rejection that accepts every
    prefix of its filling. *)
Hypothesis reachedFillingsAccepted : forall (hole : HoleIndex)
    (prefix : list Character),
  ReachedHole expSchema stopHoles hole -> IsEmptyOccurrence expSchema hole ->
  IsPrefix prefix (fillingOf hole) -> rejectionOf hole prefix = None.
(** Each repeated empty index the walk reaches has a filling that reads
    back as its characters. *)
Hypothesis reachedReadBack : forall hole : HoleIndex,
  ReachedHole expSchema stopHoles hole -> IsEmptyOccurrence expSchema hole ->
  In hole (repeatedHoles expSchema) ->
  toCharacters (fillingToText (fillingOf hole)) = fillingOf hole.

(** A claim about a match, as a function of its first input, and the
    characters ahead of it. *)
Variable AheadClaim :
  (list Character -> IncResult Text (list Character) Character)
  -> list Character -> Prop.

(** The claim moves from a match to one that is the same on every first
    text. *)
Hypothesis sameKeeps : forall (continuation continuationSame
    : list Character -> IncResult Text (list Character) Character)
    (ahead : list Character),
  (forall firstText : list Character,
     SameResult (continuation firstText) (continuationSame firstText)) ->
  AheadClaim continuationSame ahead -> AheadClaim continuation ahead.
(** A literal keeps the claim: from the match after it on the characters
    after it, to the literal on the literal and those characters. *)
Hypothesis literalKeeps : forall (literal more : list Character)
    (view : list Character
            -> HExp Text (list Character) * HExp Text (list Character))
    (onRest : list Character -> IncResult Text (list Character) Character),
  AheadClaim onRest more ->
  AheadClaim (lit literal view onRest) (literal ++ more).
(** An empty hole read by the delimited fold, its delimiter not empty,
    keeps the claim: from the match after the filling on the delimiter
    and the characters after it, to the scan on the filling before
    them. *)
Hypothesis delimitedKeeps : forall (pastDelimiter : list Character)
    (rejection : list Character -> option (list Character))
    (delimiterText filling : list Character),
  delimiterSplit delimiterText (filling ++ delimiterText)
  = (filling, delimiterText) ->
  (forall prefix : list Character,
     IsPrefix prefix filling -> rejection prefix = None) ->
  forall (hole : HoleIndex)
    (viewsOf : list Character + list Character
               -> HExp Text (list Character) * HExp Text (list Character))
    (onFilling : list Character -> list Character
                 -> IncResult Text (list Character) Character)
    (more : list Character),
  delimiterText <> [] ->
  AheadClaim (onFilling filling) (delimiterText ++ more) ->
  AheadClaim
    (scanFrom hole viewsOf onFilling
       (MkHoleProgress (delimitedFold pastDelimiter rejection delimiterText)
          []))
    (filling ++ delimiterText ++ more).
(** An empty hole read by the delimited fold, its delimiter empty, keeps
    the claim: from the match after the filling on nothing, to the scan
    on the filling. The walk meets such a hole only when no hole is
    ambiguous and no stop hole occurs: every hole after it is filled or
    plugged. *)
Hypothesis toEndKeeps :
  ambiguousHoles expSchema = [] -> StopsAbsent expSchema stopHoles ->
  forall (pastDelimiter : list Character)
    (rejection : list Character -> option (list Character))
    (delimiterText filling : list Character),
  delimiterSplit delimiterText (filling ++ delimiterText)
  = (filling, delimiterText) ->
  (forall prefix : list Character,
     IsPrefix prefix filling -> rejection prefix = None) ->
  forall (hole : HoleIndex)
    (viewsOf : list Character + list Character
               -> HExp Text (list Character) * HExp Text (list Character))
    (onFilling : list Character -> list Character
                 -> IncResult Text (list Character) Character),
  delimiterText = [] ->
  AheadClaim (onFilling filling) [] ->
  AheadClaim
    (scanFrom hole viewsOf onFilling
       (MkHoleProgress (delimitedFold pastDelimiter rejection delimiterText)
          []))
    filling.
(** The claim holds of the done match with nothing ahead. The walk
    reaches it only when no hole is ambiguous and no stop hole occurs. *)
Hypothesis doneKeeps :
  ambiguousHoles expSchema = [] -> StopsAbsent expSchema stopHoles ->
  AheadClaim (doneResult expFilled) [].
(** If the schema has an ambiguous hole, and no stop comes before the
    first one, no empty index repeats. Otherwise the match may not fail
    there: on [empty 1 +> "a" +> empty 2 +> empty 1], the ambiguous hole
    is 2, but the matcher has filled 1 by then, finds a delimiter, and
    reads on. The walk asks this only when no stop comes first: with the
    stop hole 1 there, the walk stops at it and never gets to 2. *)
Hypothesis ambiguousOnce :
  stopBeforeAmbiguous stopHoles (props expSchema) [] (structure expSchema)
  = false ->
  ambiguousHoles expSchema <> [] -> NoRepeatedEmpty expSchema.
(** The claim holds of the failure at the schema's first ambiguous hole,
    with nothing ahead, when no stop comes before it. With a stop before
    it the walk never gets there, and the claim, such as a failure at
    the stop, need not hold there. *)
Hypothesis ambiguousKeeps : forall (hole : HoleIndex)
    (laterAmbiguous : list HoleIndex)
    (views : HExp Text (list Character) * HExp Text (list Character)),
  stopBeforeAmbiguous stopHoles (props expSchema) [] (structure expSchema)
  = false ->
  ambiguousHoles expSchema = hole :: laterAmbiguous ->
  AheadClaim (fun inputText =>
                failedResult views inputText (AmbiguousHole hole)) [].
(** The claim holds at a stop hole, whatever is ahead. *)
Hypothesis stopKeeps : forall (hole : HoleIndex)
    (viewsOf : list Character + list Character
               -> HExp Text (list Character) * HExp Text (list Character))
    (onFilling : list Character -> list Character
                 -> IncResult Text (list Character) Character)
    (ahead : list Character),
  In hole stopHoles ->
  AheadClaim
    (scanFrom hole viewsOf onFilling (MkHoleProgress (givenFold hole) []))
    ahead.

(** From any position in the schema with no stop hole behind it, and
    from which a stop comes before any ambiguous hole just when it does
    from the start, the matcher at that node, given the folds
    [givenFold] and with the holes behind it filled, and the characters
    the schema renders from there up to its first ambiguous hole or stop
    meet the claim. By induction on the structure ahead, with an inner
    induction on the run's holes for the nested [holes]. *)
Lemma node_reads (rest : IHExp Text) :
  forall (matchedNodes : list (Text * NonEmpty HoleIndex))
         (prefixProps : HoleProps (list Character))
         (seenHoles : list HoleIndex)
         (seenEntries : list (HoleIndex * option Text)),
  SchemaAt expSchema seenHoles seenEntries [] rest ->
  Forall (fun seenHole => ~ In seenHole stopHoles) seenHoles ->
  stopBeforeAmbiguous stopHoles (props expSchema) [] rest
  = stopBeforeAmbiguous stopHoles (props expSchema) []
      (structure expSchema) ->
  AheadClaim
    (node (structure expSchema) givenFold matchedNodes prefixProps
       (fillEmptyHoles fillingOf seenHoles (props expSchema)) rest)
    (charactersBeforeStop stopHoles placeholder (props expSchema) [] rest).
Proof.
  induction rest as [chunkText | nodePrefix holeRun afterNode afterReads];
    intros matchedNodes prefixProps seenHoles seenEntries schemaAt
      noStopBehind sameStopFirst;
    cbn [node].
  - (* The last chunk: every hole is behind, and the match is done. *)
    assert (allSeen : seenHoles = holeIndices (structure expSchema)).
    { destruct schemaAt as [indicesAre _]. rewrite <- indicesAre.
      simpl. rewrite app_nil_r. reflexivity. }
    (* Every hole is behind, and none of them is a stop hole. *)
    assert (stopsAbsent : StopsAbsent expSchema stopHoles).
    { intros stopHole inStops inIndices. rewrite <- allSeen in inIndices.
      rewrite Forall_forall in noStopBehind.
      exact (noStopBehind stopHole inIndices inStops). }
    change (charactersBeforeStop stopHoles placeholder (props expSchema) []
              (IChunk chunkText))
      with (toCharacters chunkText).
    rewrite <- (app_nil_r (toCharacters chunkText)) at 2.
    apply literalKeeps.
    rewrite allSeen. apply doneKeeps; [| exact stopsAbsent].
    destruct schemaAt as [_ [_ ambiguousAre]].
    rewrite <- ambiguousAre. reflexivity.
  - (* A node: its prefix, then its run. *)
    rewrite charactersBeforeStop_nil_compose.
    apply literalKeeps.
    match goal with
    | |- AheadClaim (?holesFrom [] _ _ _) _ =>
        enough (holesReads :
          forall (laterHoles doneHoles : list HoleIndex)
                 (runPrefixProps : HoleProps (list Character))
                 (seenNow : list HoleIndex)
                 (entriesNow : list (HoleIndex * option Text)),
          SchemaAt expSchema seenNow entriesNow laterHoles afterNode ->
          Forall (fun seenHole => ~ In seenHole stopHoles) seenNow ->
          stopBeforeAmbiguous stopHoles (props expSchema) laterHoles
            afterNode
          = stopBeforeAmbiguous stopHoles (props expSchema) []
              (structure expSchema) ->
          AheadClaim
            (holesFrom doneHoles runPrefixProps
               (fillEmptyHoles fillingOf seenNow (props expSchema))
               laterHoles)
            (charactersBeforeStop stopHoles placeholder (props expSchema)
               laterHoles afterNode))
    end.
    { eapply holesReads;
        [eapply schemaAt_enter_run; exact schemaAt | exact noStopBehind
        | exact sameStopFirst]. }
    induction laterHoles as [| hole holesAfter laterReads];
      intros doneHoles runPrefixProps seenNow entriesNow schemaNow stopsNow
        stopFirstNow;
      cbv beta iota zeta.
    + (* No hole left: the rest of the schema comes next. *)
      exact (afterReads _ _ _ _ schemaNow stopsNow stopFirstNow).
    + rewrite charactersBeforeStop_cons.
      rewrite stopBeforeAmbiguous_cons in stopFirstNow.
      destruct (isAmbiguousAt (props expSchema) hole holesAfter afterNode)
        eqn:ambiguousHere.
      { (* The schema's first ambiguous hole: no empty index repeats, so
           the matcher finds it empty with no delimiter, and fails. *)
        destruct (schemaAt_ambiguous expSchema seenNow entriesNow hole
                    holesAfter afterNode ambiguousHere schemaNow)
          as [laterAmbiguous ambiguousAre].
        (* No stop comes before this hole, from here or from the
           start. *)
        assert (noStopFirst :
                  stopBeforeAmbiguous stopHoles (props expSchema) []
                    (structure expSchema)
                  = false)
          by (rewrite <- stopFirstNow, ?ambiguousHere; reflexivity).
        pose proof (ambiguousOnce noStopFirst
                      ltac:(rewrite ambiguousAre; discriminate))
          as emptyOnce.
        pose proof (schemaAt_unseen_ahead expSchema seenNow entriesNow
                      (hole :: holesAfter) afterNode emptyOnce schemaNow)
          as unseenAhead.
        pose proof (isAmbiguousAt_empty _ _ _ _ ambiguousHere)
          as emptyInSchema.
        unfold isAmbiguousAt in ambiguousHere.
        apply andb_prop in ambiguousHere as [_ noDelimiter].
        assert (notSeen : ~ In hole seenNow)
          by (apply unseenAhead; [simpl; left; reflexivity
                                 | exact emptyInSchema]).
        pose proof (fillEmptyHoles_unseen_empty expSchema fillingOf seenNow
                      hole notSeen emptyInSchema)
          as emptyThere.
        assert (noDelimiterThere :
                  delimiter (fillEmptyHoles fillingOf seenNow
                               (props expSchema)) holesAfter afterNode
                  = None).
        { rewrite delimiter_filled_apart.
          - destruct (delimiter (props expSchema) holesAfter afterNode);
              [discriminate noDelimiter | reflexivity].
          - intros someHole ahead isEmpty.
            apply unseenAhead; [simpl; right; exact ahead | exact isEmpty]. }
        unfold caseHole. rewrite emptyThere, noDelimiterThere.
        exact (ambiguousKeeps hole laterAmbiguous _ noStopFirst
                 ambiguousAre). }
      cbn [orb].
      destruct (isStopAt stopHoles (props expSchema) hole) eqn:stopHere.
      { (* A stop hole: empty, and not behind, so the matcher reads it
           with its given fold, where the claim holds whatever is
           ahead. *)
        destruct (isStopAt_true stopHoles (props expSchema) hole stopHere)
          as [inStops emptyInSchema].
        assert (notSeen : ~ In hole seenNow).
        { intros seen. rewrite Forall_forall in stopsNow.
          exact (stopsNow hole seen inStops). }
        pose proof (fillEmptyHoles_unseen_empty expSchema fillingOf seenNow
                      hole notSeen emptyInSchema)
          as emptyThere.
        assert (kindEmpty :
                  holeKind (fillEmptyHoles fillingOf seenNow
                              (props expSchema)) hole
                  = NEmpty hole)
          by (apply holeKind_empty; exact emptyThere).
        destruct (schemaAt_empty expSchema fillingOf seenNow entriesNow hole
                    holesAfter afterNode ambiguousHere schemaNow kindEmpty)
          as [_ [_ [delimiterFound [delimiterIs _]]]].
        unfold caseHole. rewrite emptyThere.
        rewrite (delimiter_filled_same fillingOf seenNow holesAfter afterNode
                   (props expSchema) delimiterFound delimiterIs).
        apply stopKeeps. exact inStops. }
      (* The hole is not a stop hole, since every stop hole is empty. *)
      assert (notStop : ~ In hole stopHoles).
      { intros inStops.
        rewrite (isStopAt_member stopHoles (props expSchema) hole inStops
                   (stopsEmpty hole inStops))
          in stopHere.
        discriminate stopHere. }
      assert (stopsNext :
                Forall (fun seenHole => ~ In seenHole stopHoles)
                  (seenNow ++ [hole]))
        by (apply Forall_app; split;
            [exact stopsNow | constructor; [exact notStop | constructor]]).
      (* Past the hole, a stop comes first just when it does from the
         start. *)
      rewrite ?ambiguousHere, ?stopHere in stopFirstNow.
      cbv iota in stopFirstNow.
      (* Past the hole, the match goes on with the holes after it. *)
      pose proof (fun nextPrefixProps : HoleProps (list Character) =>
                    laterReads (hole :: doneHoles) nextPrefixProps
                      (seenNow ++ [hole]) _
                      (schemaAt_hole expSchema seenNow entriesNow hole
                         holesAfter afterNode ambiguousHere schemaNow)
                      stopsNext stopFirstNow)
        as nextReads.
      (* What is ambiguous past the hole: all of the schema's. *)
      destruct (schemaAt_hole expSchema seenNow entriesNow hole holesAfter
                  afterNode ambiguousHere schemaNow)
        as [_ [_ aheadIs]].
      assert (occursHere : In hole (holeIndices (structure expSchema)))
        by exact (schemaAt_occurs expSchema seenNow entriesNow hole
                    holesAfter afterNode schemaNow).
      assert (reached : ReachedHole expSchema stopHoles hole)
        by (exists seenNow, entriesNow, holesAfter, afterNode;
            split; [exact schemaNow |];
            split; [exact ambiguousHere |];
            split; [exact notStop | exact stopsNow]).
      (* The read-back law at this hole, in the form [schemaAt_literal]
         takes it. *)
      assert (readBackHere :
                NatSet.member hole (emptyHolesHP (props expSchema)) = true ->
                In hole (repeatedHoles expSchema) ->
                toCharacters (fillingToText (fillingOf hole))
                = toCharacters (placeholder hole))
        by (intros isEmpty repeated;
            exact (reachedReadBack hole reached (conj occursHere isEmpty)
                     repeated)).
      unfold caseHole.
      destruct (NatSet.member hole
                  (emptyHolesHP
                     (fillEmptyHoles fillingOf seenNow (props expSchema))))
        eqn:emptyThere.
      * (* An empty hole: read by its fold, up to its delimiter. *)
        assert (kindEmpty :
                  holeKind (fillEmptyHoles fillingOf seenNow
                              (props expSchema)) hole
                  = NEmpty hole)
          by (apply holeKind_empty; exact emptyThere).
        destruct (schemaAt_empty expSchema fillingOf seenNow entriesNow hole
                    holesAfter afterNode ambiguousHere schemaNow kindEmpty)
          as [emptyInSchema [_ [delimiterFound [delimiterIs firstIs]]]].
        rewrite (delimiter_filled_same fillingOf seenNow holesAfter afterNode
                   (props expSchema) delimiterFound delimiterIs).
        assert (occurs : IsEmptyOccurrence expSchema hole)
          by (split; [exact occursHere | exact emptyInSchema]).
        assert (delimiterOfIs : delimiterOf hole = toCharacters delimiterFound)
          by (unfold delimiterOf, firstDelimiterCharacters;
              rewrite firstIs; reflexivity).
        pose proof (reachedFillingsEnd hole reached occurs) as endsAt.
        rewrite delimiterOfIs in endsAt.
        pose proof (fun prefix : list Character =>
                      reachedFillingsAccepted hole prefix reached occurs)
          as accepts.
        (* The rendering puts the placeholder at an empty hole. *)
        assert (hereIs : holeCharacters placeholder (props expSchema) hole
                         = fillingOf hole).
        { unfold holeCharacters.
          rewrite (proj2 (holeKind_empty _ _) emptyInSchema).
          reflexivity. }
        rewrite hereIs.
        (* The props the matcher fills are those with the hole seen. *)
        assert (propsNext :
                  emptyHole2Filled
                    (fillEmptyHoles fillingOf seenNow (props expSchema)) hole
                    (fillingOf hole)
                  = fillEmptyHoles fillingOf (seenNow ++ [hole])
                      (props expSchema))
          by (rewrite fillEmptyHoles_app, fillEmptyHoles_cons, emptyThere;
              reflexivity).
        destruct (delimiter_rest stopHoles placeholder (props expSchema)
                    delimiterFound unitExactlyEmpty afterNode holesAfter
                    delimiterIs)
          as [more [restIs nothingAfter]].
        rewrite restIs.
        (* The scan by the given fold is the same as the delimited fold's,
           which the rest of the step reads. *)
        match goal with
        | |- context [scanFrom ?scannedHole ?viewsOf ?onFilling
                        (MkHoleProgress (givenFold hole) [])] =>
            apply (sameKeeps
                     (scanFrom scannedHole viewsOf onFilling
                        (MkHoleProgress (givenFold hole) []))
                     (scanFrom scannedHole viewsOf onFilling
                        (MkHoleProgress (holeFold hole) [])));
            [ intros firstText; apply sameResult_sym;
              exact (resultsRelate_scanFrom eq eq scannedHole scannedHole
                       viewsOf viewsOf onFilling onFilling
                       (fun _ => eq_refl) eq_refl (fun _ _ => eq_refl)
                       (fun _ _ => sameResult_refl _)
                       (holeFold hole) (givenFold hole) [] firstText
                       (reachedFoldsAgree hole reached occurs))
            | ]
        end.
        change (holeFold hole)
          with (delimitedFold (pastDelimiterOf hole) (rejectionOf hole)
                  (delimiterOf hole)).
        rewrite delimiterOfIs.
        cbv beta iota.
        pose proof (nextReads
                      (fst (filledWith hole runPrefixProps
                              (fillEmptyHoles fillingOf seenNow
                                 (props expSchema))
                              (fillingOf hole))))
          as filledReads.
        rewrite <- propsNext, restIs in filledReads.
        revert endsAt nothingAfter filledReads.
        destruct (toCharacters delimiterFound)
          as [| delimiterHead delimiterTail];
          intros endsAt nothingAfter filledReads.
        -- (* The empty delimiter: the fold reads to the end of input, and
              nothing follows the filling. *)
           destruct (nothingAfter eq_refl)
             as [moreNil [noneAfter noEmptyAhead]].
           rewrite moreNil in filledReads |- *.
           rewrite !app_nil_r.
           assert (noneAmbiguous : ambiguousHoles expSchema = [])
             by (rewrite <- aheadIs; exact noneAfter).
           (* No stop hole occurs: none is behind, the hole is not one,
              and every hole ahead is filled or plugged. *)
           assert (stopsAbsent : StopsAbsent expSchema stopHoles).
           { intros stopHole inStops inIndices.
             destruct schemaNow as [indicesAre _].
             rewrite <- indicesAre in inIndices.
             apply in_app_or in inIndices as [inSeen | inLater].
             - rewrite Forall_forall in stopsNow.
               exact (stopsNow stopHole inSeen inStops).
             - simpl in inLater. destruct inLater as [isHole | inAhead].
               + subst stopHole. exact (notStop inStops).
               + rewrite Forall_forall in noEmptyAhead.
                 pose proof (noEmptyAhead stopHole inAhead) as notEmpty.
                 rewrite (stopsEmpty stopHole inStops) in notEmpty.
                 discriminate notEmpty. }
           apply (toEndKeeps noneAmbiguous stopsAbsent (pastDelimiterOf hole)
                    (rejectionOf hole) []
                    (fillingOf hole) endsAt accepts hole _ _ eq_refl).
           exact filledReads.
        -- (* A delimiter with characters: the fold ends at it. *)
           apply (delimitedKeeps (pastDelimiterOf hole)
                    (rejectionOf hole) (delimiterHead :: delimiterTail)
                    (fillingOf hole) endsAt accepts hole _ _ more);
             [discriminate | exact filledReads].
      * destruct (NatMap.lookup hole
                    (filledHolesHP
                       (fillEmptyHoles fillingOf seenNow (props expSchema))))
          as [filling |] eqn:filledThere.
        -- (* A filled hole: its filling is read as a literal. *)
           assert (kindFilled :
                     holeKind (fillEmptyHoles fillingOf seenNow
                                 (props expSchema)) hole
                     = NFilled hole filling)
             by (unfold holeKind, caseHole; rewrite emptyThere, filledThere;
                 reflexivity).
           rewrite <- (schemaAt_literal expSchema placeholder fillingOf
                         seenNow entriesNow hole holesAfter afterNode filling
                         readBackHere schemaNow (or_introl kindFilled)).
           apply literalKeeps.
           pose proof (nextReads (reachedFilled hole runPrefixProps filling))
             as filledReads.
           rewrite fillEmptyHoles_app, fillEmptyHoles_cons, emptyThere
             in filledReads.
           exact filledReads.
        -- destruct (NatMap.lookup hole
                       (pluggedHolesHP
                          (fillEmptyHoles fillingOf seenNow
                             (props expSchema))))
             as [filling |] eqn:pluggedThere.
           ++ (* A plugged hole: its filling is read as a literal. *)
              assert (kindPlugged :
                        holeKind (fillEmptyHoles fillingOf seenNow
                                    (props expSchema)) hole
                        = NPlugged hole filling)
                by (unfold holeKind, caseHole;
                    rewrite emptyThere, filledThere, pluggedThere;
                    reflexivity).
              rewrite <- (schemaAt_literal expSchema placeholder fillingOf
                            seenNow entriesNow hole holesAfter afterNode
                            filling readBackHere schemaNow
                            (or_intror kindPlugged)).
              apply literalKeeps.
              pose proof (nextReads
                            (reachedPlugged hole runPrefixProps filling))
                as pluggedReads.
              rewrite fillEmptyHoles_app, fillEmptyHoles_cons, emptyThere
                in pluggedReads.
              exact pluggedReads.
           ++ (* An undefined hole: impossible, every index is defined. *)
              exfalso.
              apply (fillEmptyHoles_defined expSchema fillingOf seenNow hole
                       (reachedDefined hole reached)).
              unfold holeKind, caseHole.
              rewrite emptyThere, filledThere, pluggedThere. reflexivity.
Qed.

End NodeReads.

Section RoundTrip.

(** No empty hole is ambiguous. *)
Hypothesis noAmbiguous : ambiguousHoles expSchema = [].
(** Every index of the structure is defined. *)
Hypothesis allDefined :
  IndicesDefined (structure expSchema) (props expSchema).
(** Each empty hole's filling ends where its delimiter first occurs. *)
Hypothesis fillingsEnd : forall hole : HoleIndex,
  IsEmptyOccurrence expSchema hole ->
  delimiterSplit (delimiterOf hole) (fillingOf hole ++ delimiterOf hole)
  = (fillingOf hole, delimiterOf hole).
(** Each empty hole's rejection accepts every prefix of its filling. *)
Hypothesis fillingsAccepted : forall (hole : HoleIndex)
    (prefix : list Character),
  IsEmptyOccurrence expSchema hole -> IsPrefix prefix (fillingOf hole) ->
  rejectionOf hole prefix = None.
(** A repeated empty index's filling reads back as its characters. *)
Hypothesis repeatedReadBack : forall hole : HoleIndex,
  IsEmptyOccurrence expSchema hole -> In hole (repeatedHoles expSchema) ->
  toCharacters (fillingToText (fillingOf hole)) = fillingOf hole.
(** The fold the match is given for each index. *)
Variable givenFold : HoleIndex -> FillingFold Character (list Character).
(** Each empty hole is read by a fold that agrees, until they end, with
    the delimited fold up to its first delimiter. *)
Hypothesis foldsAgree : forall hole : HoleIndex,
  IsEmptyOccurrence expSchema hole ->
  FoldsAgreeUntilEnded (holeFold hole) (givenFold hole).

(** The walk, with the given folds, given its facts about the holes it
    reaches by this section's facts about every hole. *)
Let walkEveryHole :=
  node_reads givenFold []
    (fun (hole : HoleIndex) (inNil : In hole []) => False_ind _ inNil)
    (fun hole _ occurs => foldsAgree hole occurs)
    (fun hole reached =>
       allDefined hole (reachedHole_occurs expSchema [] hole reached))
    (fun hole _ => fillingsEnd hole)
    (fun hole prefix _ => fillingsAccepted hole prefix)
    (fun hole _ => repeatedReadBack hole).

(** With no ambiguous hole, there is none ahead of the start. *)
Lemma none_ambiguous_from_start :
  ambiguousInRun (props expSchema) [] (structure expSchema)
  ++ ambiguousFrom (props expSchema) (structure expSchema) = [].
Proof. rewrite <- ambiguousHoles_from. exact noAmbiguous. Qed.

(** The round trip: matching the rendering, in any non-empty pieces,
    then finishing, is done with each empty hole filled with its
    filling, nothing left over, and any further input left over too. *)
Theorem matchIncrementalWith_round_trip (pieces : list (list Character)) :
  Forall (fun piece => piece <> []) pieces ->
  concat pieces
  = toCharacters (renderWith FilledAsPlugged placeholder expSchema) ->
  SameResult
    (finish (matchPieces (matchIncrementalWith expSchema givenFold) pieces))
    (doneResult expFilled []).
Proof.
  intros nonEmpty inputIs.
  rewrite (renderWith_characters placeholder expSchema appendCharacters
             unitCharacters) in inputIs.
  (* The round trip's claim at each position: the match ahead reads the
     characters ahead, and is done with [expFilled]. *)
  unshelve epose proof (walkEveryHole
                          (fun continuation ahead =>
                             ReadsAhead continuation ahead
                               (doneResult expFilled []))
                          _ _ _ _ _ _ _ _ (structure expSchema) []
                          emptyHoleProps [] [] (schemaAt_start expSchema)
                          (Forall_nil _) eq_refl)
    as startReads; cbv beta.
  - intros continuation continuationSame ahead same.
    exact (readsAhead_cut _ ahead _ ahead _ (cutsTo_same _ _ ahead same)).
  - intros literal more view onRest. apply lit_reads.
  - intros pastDelimiter rejection delimiterText filling endsAt accepts
      hole viewsOf onFilling more.
    apply scan_reads_delimited; [exact endsAt | exact accepts].
  - intros _ _ pastDelimiter rejection delimiterText filling endsAt accepts
      hole viewsOf onFilling.
    apply scan_reads_to_end; [exact endsAt | exact accepts].
  - intros _ _. apply readsAhead_nil, sameResult_refl.
  - intros _ someAmbiguous. contradiction (someAmbiguous noAmbiguous).
  - intros hole laterAmbiguous views _ ambiguousAre.
    rewrite noAmbiguous in ambiguousAre. discriminate ambiguousAre.
  - intros hole viewsOf onFilling ahead inNil. destruct inNil.
  - rewrite (charactersBeforeStop_all placeholder (props expSchema)
               (structure expSchema) [] none_ambiguous_from_start)
      in startReads.
    unfold matchIncrementalWith.
    destruct pieces as [| firstPiece laterPieces].
    + exact (startReads [] [] (Forall_nil _) inputIs).
    + apply Forall_cons_iff in nonEmpty as [_ laterNotEmpty].
      exact (startReads firstPiece laterPieces laterNotEmpty inputIs).
Qed.

(** Every proper prefix of the rendering, in any non-empty pieces and
    with no finish, is partial. *)
Theorem matchIncrementalWith_prefix_partial
    (pieces : list (list Character)) :
  Forall (fun piece => piece <> []) pieces ->
  IsPrefix (concat pieces)
    (toCharacters (renderWith FilledAsPlugged placeholder expSchema)) ->
  length (concat pieces)
  < length (toCharacters (renderWith FilledAsPlugged placeholder expSchema))
  ->
  resultOutcome
    (matchPieces (matchIncrementalWith expSchema givenFold) pieces)
  = Partial.
Proof.
  intros nonEmpty inputPrefix inputShorter.
  rewrite (renderWith_characters placeholder expSchema appendCharacters
             unitCharacters) in inputPrefix, inputShorter.
  (* The prefix claim at each position: the match ahead is partial on
     every proper prefix of the characters ahead. *)
  unshelve epose proof (walkEveryHole PartialAhead _ _ _ _ _ _ _ _
                          (structure expSchema) [] emptyHoleProps [] []
                          (schemaAt_start expSchema) (Forall_nil _) eq_refl)
    as startPartial.
  - intros continuation continuationSame ahead same partialSame
      firstTextAhead piecesAhead aheadNotEmpty aheadPrefix aheadShorter.
    exact (partialAhead_cut _ _ _ _ ahead firstTextAhead piecesAhead
             (cutsTo_same _ _ _ same) partialSame aheadPrefix aheadShorter
             aheadNotEmpty eq_refl).
  - intros literal more view onRest. apply lit_partial.
  - intros pastDelimiter rejection delimiterText filling endsAt accepts
      hole viewsOf onFilling more.
    apply scan_partial_delimited; [exact endsAt | exact accepts].
  - intros _ _ pastDelimiter rejection delimiterText filling endsAt accepts
      hole viewsOf onFilling.
    apply scan_partial_to_end; [exact endsAt | exact accepts].
  - intros _ _. apply partialAhead_nil.
  - intros _ someAmbiguous. contradiction (someAmbiguous noAmbiguous).
  - intros hole laterAmbiguous views _ ambiguousAre.
    rewrite noAmbiguous in ambiguousAre. discriminate ambiguousAre.
  - intros hole viewsOf onFilling ahead inNil. destruct inNil.
  - rewrite (charactersBeforeStop_all placeholder (props expSchema)
               (structure expSchema) [] none_ambiguous_from_start)
      in startPartial.
    unfold matchIncrementalWith.
    destruct pieces as [| firstPiece laterPieces].
    + exact (startPartial [] [] (Forall_nil _) inputPrefix inputShorter).
    + apply Forall_cons_iff in nonEmpty as [_ laterNotEmpty].
      exact (startPartial firstPiece laterPieces laterNotEmpty inputPrefix
               inputShorter).
Qed.

End RoundTrip.

Section AmbiguousMatch.

(** The fold the match is given for each index. *)
Context (givenFold : HoleIndex -> FillingFold Character (list Character)).
(** The schema's first ambiguous hole, and the ambiguous holes after
    it. *)
Context (firstAmbiguous : HoleIndex) (laterAmbiguous : list HoleIndex).
Hypothesis ambiguousAre :
  ambiguousHoles expSchema = firstAmbiguous :: laterAmbiguous.
(** The holes of the structure before the first ambiguous one, and
    after it. *)
Context (holesBefore holesAfter : list HoleIndex).
Hypothesis indicesSplit : holeIndices (structure expSchema)
  = holesBefore ++ firstAmbiguous :: holesAfter.
(** No empty index occurs twice. *)
Hypothesis emptyOnce : NoRepeatedEmpty expSchema.
(** Every index before the first ambiguous hole is defined. *)
Hypothesis definedBefore : forall hole : HoleIndex,
  In hole holesBefore -> IsDefined hole (props expSchema).
(** Each empty hole before it has a filling that ends where its
    delimiter first occurs. *)
Hypothesis fillingsEndBefore : forall hole : HoleIndex,
  In hole holesBefore -> IsEmptyOccurrence expSchema hole ->
  delimiterSplit (delimiterOf hole) (fillingOf hole ++ delimiterOf hole)
  = (fillingOf hole, delimiterOf hole).
(** Each empty hole before it has a rejection that accepts every prefix
    of its filling. *)
Hypothesis fillingsAcceptedBefore : forall (hole : HoleIndex)
    (prefix : list Character),
  In hole holesBefore -> IsEmptyOccurrence expSchema hole ->
  IsPrefix prefix (fillingOf hole) -> rejectionOf hole prefix = None.
(** Each empty hole before it is read by a fold that agrees, until they
    end, with the delimited fold up to its first delimiter. *)
Hypothesis foldsAgreeBefore : forall hole : HoleIndex,
  In hole holesBefore -> IsEmptyOccurrence expSchema hole ->
  FoldsAgreeUntilEnded (holeFold hole) (givenFold hole).

(** A hole the walk reaches is before the first ambiguous hole: that
    hole lies ahead of every hole the walk reaches, and occurs once. *)
Lemma reached_before (stopHoles : list HoleIndex) (hole : HoleIndex) :
  ReachedHole expSchema stopHoles hole -> In hole holesBefore.
Proof.
  intros [seenHoles [seenEntries [afterHole [rest [here [notAmbiguous _]]]]]].
  destruct here as [indicesAre [_ ambiguousAhead]].
  cbn [ambiguousInRun] in ambiguousAhead.
  rewrite notAmbiguous, ambiguousAre in ambiguousAhead.
  destruct (ambiguous_ahead (props expSchema) rest afterHole firstAmbiguous)
    as [firstAhead firstEmpty];
    [rewrite ambiguousAhead; apply in_eq |].
  (* The first ambiguous hole is empty, so not repeated: it occurs once,
     ahead, and not among the holes up to the reached one. *)
  assert (occursOnce :
            count_occ N.eq_dec (holeIndices (structure expSchema))
              firstAmbiguous < 2).
  { destruct (Nat.lt_ge_cases
                (count_occ N.eq_dec (holeIndices (structure expSchema))
                   firstAmbiguous) 2)
      as [fewer | repeated]; [exact fewer |].
    apply (proj2 (proj2 (repeatedHoles_spec expSchema) firstAmbiguous))
      in repeated.
    rewrite (emptyOnce firstAmbiguous repeated) in firstEmpty.
    discriminate firstEmpty. }
  assert (notUpToHole : ~ In firstAmbiguous (seenHoles ++ [hole])).
  { rewrite <- indicesAre in occursOnce.
    replace (seenHoles ++ (hole :: afterHole) ++ holeIndices rest)
      with ((seenHoles ++ [hole]) ++ afterHole ++ holeIndices rest)
      in occursOnce by (rewrite <- !app_assoc; reflexivity).
    rewrite count_occ_app in occursOnce.
    (* Stated at [HoleIndex], as the count in [occursOnce] is, so that
       [lia] sees one term. *)
    apply (@count_occ_In HoleIndex N.eq_dec) in firstAhead.
    apply (@count_occ_not_In HoleIndex N.eq_dec). lia. }
  rewrite indicesSplit in indicesAre.
  replace (seenHoles ++ (hole :: afterHole) ++ holeIndices rest)
    with ((seenHoles ++ [hole]) ++ afterHole ++ holeIndices rest)
    in indicesAre by (rewrite <- !app_assoc; reflexivity).
  exact (before_first_occurrence firstAmbiguous hole seenHoles _
           holesBefore holesAfter indicesAre notUpToHole).
Qed.

(** The match of any input that starts with what the schema renders
    before its first ambiguous hole, in any non-empty pieces, fails with
    that hole's message, and so does its finish. *)
Theorem matchIncrementalWith_ambiguous (pieces : list (list Character)) :
  Forall (fun piece => piece <> []) pieces ->
  IsPrefix
    (charactersBeforeStop [] placeholder (props expSchema) []
       (structure expSchema))
    (concat pieces) ->
  FailsWith (AmbiguousHole firstAmbiguous)
    (matchPieces (matchIncrementalWith expSchema givenFold) pieces)
  /\ FailsWith (AmbiguousHole firstAmbiguous)
       (finish (matchPieces (matchIncrementalWith expSchema givenFold)
                  pieces)).
Proof.
  intros nonEmpty inputStarts.
  (* The failure claim at each position: the match ahead fails at the
     first ambiguous hole on every input that starts with the characters
     ahead. *)
  unshelve epose proof (node_reads givenFold []
                          (fun (hole : HoleIndex) (inNil : In hole []) =>
                             False_ind _ inNil)
                          _ _ _ _ _
                          (FailsAhead (AmbiguousHole firstAmbiguous))
                          _ _ _ _ _ _ _ _ (structure expSchema) []
                          emptyHoleProps [] [] (schemaAt_start expSchema)
                          (Forall_nil _) eq_refl)
    as startFails.
  - intros hole reached occurs.
    exact (foldsAgreeBefore hole (reached_before [] hole reached) occurs).
  - intros hole reached.
    exact (definedBefore hole (reached_before [] hole reached)).
  - intros hole reached.
    exact (fillingsEndBefore hole (reached_before [] hole reached)).
  - intros hole prefix reached.
    exact (fillingsAcceptedBefore hole prefix
             (reached_before [] hole reached)).
  - (* No empty index repeats, so no read-back law is needed. *)
    intros hole _ [_ isEmpty] repeated.
    rewrite (emptyOnce hole repeated) in isEmpty. discriminate isEmpty.
  - intros continuation continuationSame ahead same.
    exact (failsAhead_cut _ _ ahead _ ahead
             (fun extra => cutsTo_same _ _ (ahead ++ extra) same)).
  - intros literal more view onRest. apply lit_fails.
  - intros pastDelimiter rejection delimiterText filling endsAt accepts
      hole viewsOf onFilling more.
    apply scan_fails_delimited; [exact endsAt | exact accepts].
  - intros noneAmbiguous. rewrite ambiguousAre in noneAmbiguous.
    discriminate noneAmbiguous.
  - intros noneAmbiguous. rewrite ambiguousAre in noneAmbiguous.
    discriminate noneAmbiguous.
  - intros _ _. exact emptyOnce.
  - intros hole otherAmbiguous views _ ambiguousHere.
    rewrite ambiguousAre in ambiguousHere.
    injection ambiguousHere as sameHole _. subst hole.
    apply failsAhead_failed.
  - intros hole viewsOf onFilling ahead inNil. destruct inNil.
  - unfold matchIncrementalWith.
    destruct pieces as [| firstPiece laterPieces].
    + exact (startFails [] [] (Forall_nil _) inputStarts).
    + apply Forall_cons_iff in nonEmpty as [_ laterNotEmpty].
      exact (startFails firstPiece laterPieces laterNotEmpty inputStarts).
Qed.

End AmbiguousMatch.

Section RejectedMatch.

(** The fold the match is given for each index. *)
Context (givenFold : HoleIndex -> FillingFold Character (list Character)).
(** The index whose fold rejects, and the reason it rejects with. *)
Context (rejectedHole : HoleIndex) (rejectionReason : list Character).
(** Reading the schema in order, an empty occurrence of the rejected
    index comes before any ambiguous hole: the index is empty, and no
    hole up to and including its first occurrence is ambiguous. *)
Hypothesis rejectedFirst :
  stopBeforeAmbiguous [rejectedHole] (props expSchema) []
    (structure expSchema)
  = true.
(** The holes of the structure before an occurrence of the rejected
    index, and after it. *)
Context (holesBefore holesAfter : list HoleIndex).
Hypothesis indicesSplit : holeIndices (structure expSchema)
  = holesBefore ++ rejectedHole :: holesAfter.
(** Every index before it is defined. *)
Hypothesis definedBefore : forall hole : HoleIndex,
  In hole holesBefore -> IsDefined hole (props expSchema).
(** Each empty hole before it has a filling that ends where its
    delimiter first occurs. *)
Hypothesis fillingsEndBefore : forall hole : HoleIndex,
  In hole holesBefore -> IsEmptyOccurrence expSchema hole ->
  delimiterSplit (delimiterOf hole) (fillingOf hole ++ delimiterOf hole)
  = (fillingOf hole, delimiterOf hole).
(** Each empty hole before it has a rejection that accepts every prefix
    of its filling. *)
Hypothesis fillingsAcceptedBefore : forall (hole : HoleIndex)
    (prefix : list Character),
  In hole holesBefore -> IsEmptyOccurrence expSchema hole ->
  IsPrefix prefix (fillingOf hole) -> rejectionOf hole prefix = None.
(** Each repeated empty index before it has a filling that reads back as
    its characters. *)
Hypothesis readBackBefore : forall hole : HoleIndex,
  In hole holesBefore -> IsEmptyOccurrence expSchema hole ->
  In hole (repeatedHoles expSchema) ->
  toCharacters (fillingToText (fillingOf hole)) = fillingOf hole.
(** Each empty hole before it is read by a fold that agrees, until they
    end, with the delimited fold up to its first delimiter. *)
Hypothesis foldsAgreeBefore : forall hole : HoleIndex,
  In hole holesBefore -> IsEmptyOccurrence expSchema hole ->
  FoldsAgreeUntilEnded (holeFold hole) (givenFold hole).
(** The rejected index's fold rejects with the reason, whatever it
    reads. *)
Hypothesis rejectsAlways : forall text : list Character,
  fillingRejected (foldMore (givenFold rejectedHole) text)
  = Some rejectionReason.

(** A hole the walk that stops at the rejected index reaches is before
    it: neither that hole nor any behind it is the rejected index, so the
    rejected index has not occurred up to it. *)
Lemma reached_before_rejected (hole : HoleIndex) :
  ReachedHole expSchema [rejectedHole] hole -> In hole holesBefore.
Proof.
  intros [seenHoles [seenEntries [afterHole [rest
            [[indicesAre _] [_ [notStop noStopBehind]]]]]]].
  apply (before_first_occurrence rejectedHole hole seenHoles
           (afterHole ++ holeIndices rest) holesBefore holesAfter).
  - rewrite <- indicesSplit, <- indicesAre, <- !app_assoc. reflexivity.
  - intros upToHole.
    apply in_app_or in upToHole as [inSeen | [isHole | []]].
    + rewrite Forall_forall in noStopBehind.
      exact (noStopBehind rejectedHole inSeen (in_eq _ _)).
    + subst hole. exact (notStop (in_eq _ _)).
Qed.

(** The match of any input that starts with what the schema renders
    before the rejected index's first occurrence, in any non-empty
    pieces, fails with that hole's rejection, and so does its finish. *)
Theorem matchIncrementalWith_rejected (pieces : list (list Character)) :
  Forall (fun piece => piece <> []) pieces ->
  IsPrefix
    (charactersBeforeStop [rejectedHole] placeholder (props expSchema) []
       (structure expSchema))
    (concat pieces) ->
  FailsWith (HoleRejected rejectedHole rejectionReason)
    (matchPieces (matchIncrementalWith expSchema givenFold) pieces)
  /\ FailsWith (HoleRejected rejectedHole rejectionReason)
       (finish (matchPieces (matchIncrementalWith expSchema givenFold)
                  pieces)).
Proof.
  intros nonEmpty inputStarts.
  (* The rejected index is empty: the walk stops there. *)
  assert (rejectedEmpty :
            NatSet.member rejectedHole (emptyHolesHP (props expSchema))
            = true).
  { destruct (stopBeforeAmbiguous_true [rejectedHole] (props expSchema)
                (structure expSchema) [] rejectedFirst)
      as [stopHole [[isRejected | []] isEmpty]].
    subst stopHole. exact isEmpty. }
  (* The rejected index occurs, so the walk never gets past it. *)
  assert (rejectedOccurs :
            In rejectedHole (holeIndices (structure expSchema)))
    by (rewrite indicesSplit; apply in_or_app; right; apply in_eq).
  (* The failure claim at each position: the match ahead fails at the
     rejected hole on every input that starts with the characters
     ahead. *)
  unshelve epose proof (node_reads givenFold [rejectedHole] _ _ _ _ _ _
                          (FailsAhead
                             (HoleRejected rejectedHole rejectionReason))
                          _ _ _ _ _ _ _ _ (structure expSchema) []
                          emptyHoleProps [] [] (schemaAt_start expSchema)
                          (Forall_nil _) eq_refl)
    as startFails.
  - intros hole [isRejected | []]. subst hole. exact rejectedEmpty.
  - intros hole reached occurs.
    exact (foldsAgreeBefore hole (reached_before_rejected hole reached)
             occurs).
  - intros hole reached.
    exact (definedBefore hole (reached_before_rejected hole reached)).
  - intros hole reached.
    exact (fillingsEndBefore hole (reached_before_rejected hole reached)).
  - intros hole prefix reached.
    exact (fillingsAcceptedBefore hole prefix
             (reached_before_rejected hole reached)).
  - intros hole reached.
    exact (readBackBefore hole (reached_before_rejected hole reached)).
  - intros continuation continuationSame ahead same.
    exact (failsAhead_cut _ _ ahead _ ahead
             (fun extra => cutsTo_same _ _ (ahead ++ extra) same)).
  - intros literal more view onRest. apply lit_fails.
  - intros pastDelimiter rejection delimiterText filling endsAt accepts
      hole viewsOf onFilling more.
    apply scan_fails_delimited; [exact endsAt | exact accepts].
  - intros _ stopsAbsent.
    contradiction (stopsAbsent rejectedHole (in_eq _ _) rejectedOccurs).
  - intros _ stopsAbsent.
    contradiction (stopsAbsent rejectedHole (in_eq _ _) rejectedOccurs).
  - intros noStopFirst. rewrite rejectedFirst in noStopFirst.
    discriminate noStopFirst.
  - intros hole laterAmbiguous views noStopFirst.
    rewrite rejectedFirst in noStopFirst. discriminate noStopFirst.
  - intros hole viewsOf onFilling ahead [isRejected | []]. subst hole.
    apply scan_fails_rejecting. exact rejectsAlways.
  - unfold matchIncrementalWith.
    destruct pieces as [| firstPiece laterPieces].
    + exact (startFails [] [] (Forall_nil _) inputStarts).
    + apply Forall_cons_iff in nonEmpty as [_ laterNotEmpty].
      exact (startFails firstPiece laterPieces laterNotEmpty inputStarts).
Qed.

End RejectedMatch.

End MatchingRenderings.

Section DelimitedMatches.
Context {Text Character : Type} `{TextMonoid Text} `{CharacterEq Character}
  `{TextLike Text Character} `{HoleFilling Text (list Character)}.

(** A text's characters are joined on append. *)
Hypothesis appendCharacters : forall first second : Text,
  toCharacters (textAppend first second)
  = toCharacters first ++ toCharacters second.
(** The unit text has no characters. *)
Hypothesis unitCharacters : toCharacters textUnit = [].
(** A text is the unit exactly when it has no characters. *)
Hypothesis unitExactlyEmpty : forall text : Text,
  isUnit text = true <-> toCharacters text = [].

(** The schema, and each index's reason once its fold has ended, and
    rejection. *)
Context (expSchema : HExp Text (list Character))
  (pastDelimiterOf : HoleIndex -> list Character)
  (rejectionOf : HoleIndex -> list Character -> option (list Character)).

(** No empty hole is ambiguous. *)
Hypothesis noAmbiguous : ambiguousHoles expSchema = [].
(** Every index of the structure is defined. *)
Hypothesis allDefined :
  IndicesDefined (structure expSchema) (props expSchema).
(** Each empty hole's rejection accepts the empty filling. *)
Hypothesis emptyAccepted : forall hole : HoleIndex,
  IsEmptyOccurrence expSchema hole -> rejectionOf hole [] = None.
(** The empty filling reads back as no characters, if an empty index
    repeats. *)
Hypothesis emptyReadBack : forall hole : HoleIndex,
  IsEmptyOccurrence expSchema hole -> In hole (repeatedHoles expSchema) ->
  toCharacters (fillingToText []) = [].
(** The fold the match is given for each index. *)
Context (givenFold : HoleIndex -> FillingFold Character (list Character)).
(** Each empty hole is read by a fold that agrees, until they end, with
    the delimited fold up to its first delimiter. *)
Hypothesis foldsAgree : forall hole : HoleIndex,
  IsEmptyOccurrence expSchema hole ->
  FoldsAgreeUntilEnded
    (firstDelimitedFolds expSchema pastDelimiterOf rejectionOf hole)
    (givenFold hole).

(** A delimited schema matches: its rendering with every placeholder the
    unit, in any non-empty pieces, then finished, is done with each empty
    hole filled with the empty filling. *)
Corollary delimited_matches (pieces : list (list Character)) :
  Forall (fun piece => piece <> []) pieces ->
  concat pieces
  = toCharacters (renderWith FilledAsPlugged (fun _ => textUnit) expSchema) ->
  SameResult
    (finish (matchPieces (matchIncrementalWith expSchema givenFold)
               pieces))
    (doneResult (expFilledWith expSchema (fun _ => [])) []).
Proof.
  intros nonEmpty inputIs.
  replace (fun _ : HoleIndex => @nil Character)
    with (fun _ : HoleIndex => toCharacters (textUnit (Text := Text)))
    by (rewrite unitCharacters; reflexivity).
  apply (matchIncrementalWith_round_trip appendCharacters unitCharacters
           unitExactlyEmpty expSchema (fun _ => textUnit) pastDelimiterOf
           rejectionOf noAmbiguous allDefined);
    [| | | exact foldsAgree | exact nonEmpty | exact inputIs].
  - (* The empty filling ends where any delimiter starts. *)
    intros hole _. rewrite unitCharacters. apply delimiterSplit_self.
  - (* Its only prefix is itself. *)
    intros hole prefix occurs [rest restIs]. rewrite unitCharacters in restIs.
    symmetry in restIs. apply app_eq_nil in restIs as [prefixNil _].
    subst prefix. exact (emptyAccepted hole occurs).
  - intros hole occurs repeated. rewrite unitCharacters.
    exact (emptyReadBack hole occurs repeated).
Qed.

End DelimitedMatches.

(** ** Worked examples

    Over [string] text and fillings. Each is also evaluated against the
    Haskell library and the tests, with the same expected value. *)

Module MatcherRoundTripExamples.
Import FoldExamples MatcherFunctionExamples Ascii String.
Local Open Scope string_scope.
Local Open Scope N_scope.

(** Hole 1, [-], hole 2, [,], and hole 1 again. *)
Definition repeatedSchema : StringExp :=
  empty 1 +> chunk "-" +> empty 2 +> chunk "," +> empty 1.

(** Each index's fold is given the delimiter at its first empty
    occurrence; an index that is not an empty hole has none. *)
Example first_delimiters :
  (firstDelimiter repeatedSchema 1, firstDelimiter repeatedSchema 2,
   firstDelimiter repeatedSchema 3)
  = (Some "-", Some ",", None).
Proof. reflexivity. Qed.

(** Filling the holes in reading order fills each index once. *)
Example fill_in_reading_order :
  propsView
    (MkHExp (structure repeatedSchema)
       (fillEmptyHoles (fun hole => if N.eqb hole 1 then "x" else "y")
          [1; 2; 1] (props repeatedSchema)))
  = ([], [(1, "x"); (2, "y")], []).
Proof. reflexivity. Qed.

(** The placeholders [x] for hole 1 and [y] for every other hole. *)
Definition letterPlaceholder (hole : HoleIndex) : string :=
  if N.eqb hole 1 then "x" else "y".

(** The characters rendered from the start are the rendering's. *)
Example rendered_from_the_start :
  restCharacters letterPlaceholder (props repeatedSchema) []
    (structure repeatedSchema)
  = list_ascii_of_string "x-y,x".
Proof. reflexivity. Qed.

(** [a], hole 1, [-], then holes 2 and 3 in one run: hole 2 is the first
    ambiguous hole. *)
Definition expAmbiguousRun : StringExp :=
  chunk "a" +> empty 1 +> chunk "-" +> empty 2 +> empty 3.

(** The characters it renders before its first ambiguous hole, with the
    placeholder [x] for hole 1: [ax-]. *)
Example rendered_before_the_ambiguous_hole :
  (ambiguousHoles expAmbiguousRun,
   charactersBeforeStop [] letterPlaceholder (props expAmbiguousRun) []
     (structure expAmbiguousRun))
  = ([2], list_ascii_of_string "ax-").
Proof. reflexivity. Qed.

(** No hole of the schema is ambiguous, from the start. *)
Example none_ambiguous_from_the_start :
  ambiguousFrom (props repeatedSchema) (structure repeatedSchema) = [].
Proof. reflexivity. Qed.

(** [repeatedSchema] with its fillings as lists of characters, as the
    matcher reads it. *)
Definition repeatedSchemaRead : HExp string (list ascii) :=
  fmap list_ascii_of_string repeatedSchema.

(** Its rendering [x-y,x] in the pieces [x-], [y,] and [x], each index
    read by the tests' delimited fold up to its first delimiter, then
    finished: done, nothing left over, with 1 filled with [x] and 2 with
    [y] in both views. *)
Example round_trip_in_pieces :
  let finished : IncResult string (list ascii) ascii :=
    finish (matchPieces
              (matchIncrementalWith repeatedSchemaRead
                 (firstDelimitedFolds repeatedSchemaRead
                    (fun _ => pastDelimiterReason) (fun _ _ => None)))
              [textOf "x-"; textOf "y,"; textOf "x"]) in
  (resultOutcome finished, viewProps (fst (resultViews finished)),
   viewProps (snd (resultViews finished)))
  = (Done [], ([], [(1, "x"); (2, "y")], []),
     ([], [(1, "x"); (2, "y")], [])).
Proof. reflexivity. Qed.

(** The proper prefix [x-y,] of that rendering, in the pieces [x-] and
    [y,], with no finish: partial. *)
Example prefix_partial_in_pieces :
  resultOutcome
    (matchPieces
       (matchIncrementalWith repeatedSchemaRead
          (firstDelimitedFolds repeatedSchemaRead
             (fun _ => pastDelimiterReason) (fun _ _ => None)))
       [textOf "x-"; textOf "y,"])
  = Partial.
Proof. reflexivity. Qed.

(** [expAmbiguousRun] with its fillings as lists of characters, as the
    matcher reads it. *)
Definition expAmbiguousRunRead : HExp string (list ascii) :=
  fmap list_ascii_of_string expAmbiguousRun.

(** The input [ax-zz], which starts with [ax-], what [expAmbiguousRun]
    renders before its first ambiguous hole, in the pieces [a], [x-z] and
    [z], each index read by the tests' delimited fold up to its first
    delimiter: it fails at hole 2, with [z] unread, and so does its
    finish. *)
Example ambiguous_in_pieces :
  let matched : IncResult string (list ascii) ascii :=
    matchPieces
      (matchIncrementalWith expAmbiguousRunRead
         (firstDelimitedFolds expAmbiguousRunRead
            (fun _ => pastDelimiterReason) (fun _ _ => None)))
      [textOf "a"; textOf "x-z"; textOf "z"] in
  (resultOutcome matched, resultOutcome (finish matched))
  = (Failed (textOf "z") (AmbiguousHole 2),
     Failed (textOf "z") (AmbiguousHole 2)).
Proof. reflexivity. Qed.

(** An empty piece ends the input. On [repeatedSchemaRead], read as in
    [round_trip_in_pieces], the pieces [x-] and the empty one fail at the
    end of input wanting [,], and so do [x-], the empty one and [y,x],
    once finished: the empty piece ends hole 2 with nothing read. On
    [expAmbiguousRunRead], [a] and the empty piece fail wanting [-], not
    at the ambiguous hole. *)
Example empty_piece_ends_the_input :
  (* The match on [repeatedSchemaRead], each index read by the delimited
     fold up to its first delimiter. *)
  let repeatedMatch : list ascii -> IncResult string (list ascii) ascii :=
    matchIncrementalWith repeatedSchemaRead
      (firstDelimitedFolds repeatedSchemaRead
         (fun _ => pastDelimiterReason) (fun _ _ => None)) in
  (* The match on [expAmbiguousRunRead], read in the same way. *)
  let ambiguousMatch : list ascii -> IncResult string (list ascii) ascii :=
    matchIncrementalWith expAmbiguousRunRead
      (firstDelimitedFolds expAmbiguousRunRead
         (fun _ => pastDelimiterReason) (fun _ _ => None)) in
  (resultOutcome (matchPieces repeatedMatch [textOf "x-"; []]),
   resultOutcome
     (finish (matchPieces repeatedMatch [textOf "x-"; []; textOf "y,x"])),
   resultOutcome (matchPieces ambiguousMatch [textOf "a"; []]))
  = (Failed [] (EndBeforeLiteral (textOf ",")),
     Failed [] (EndBeforeLiteral (textOf ",")),
     Failed [] (EndBeforeLiteral (textOf "-"))).
Proof. reflexivity. Qed.

(** [a], hole 1, [-], hole 4 filled with [q], [,], hole 2, [.] and hole
    3, with its fillings as lists of characters, as the matcher reads
    it. *)
Definition expSharedRead : HExp string (list ascii) :=
  fmap list_ascii_of_string
    (chunk "a" +> empty 1 +> chunk "-" +> filled 4 "q" +> chunk ","
     +> empty 2 +> chunk "." +> empty 3).

(** The input [ax-q,zz], which starts with [ax-q,], what [expSharedRead]
    renders before hole 2 with the placeholder [x] for hole 1, in the
    pieces [a], [x-q] and [,zz], with hole 2 read by a fold that rejects
    with [no] and every other index by the tests' delimited fold up to
    its first delimiter: it fails with hole 2's rejection, with [zz]
    unread, and so does its finish. *)
Example rejected_in_pieces :
  let matched : IncResult string (list ascii) ascii :=
    matchPieces
      (matchIncrementalWith expSharedRead
         (fun hole =>
            if N.eqb hole 2 then rejectedFold (textOf "no")
            else firstDelimitedFolds expSharedRead
                   (fun _ => pastDelimiterReason) (fun _ _ => None) hole))
      [textOf "a"; textOf "x-q"; textOf ",zz"] in
  (charactersBeforeStop [2] letterPlaceholder (props expSharedRead) []
     (structure expSharedRead),
   resultOutcome matched, resultOutcome (finish matched))
  = (textOf "ax-q,",
     Failed (textOf "zz") (HoleRejected 2 (textOf "no")),
     Failed (textOf "zz") (HoleRejected 2 (textOf "no"))).
Proof. reflexivity. Qed.

End MatcherRoundTripExamples.
