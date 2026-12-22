(** * The round trip: matching a rendering gives back its fillings

    The steps from which the round trip is built: on a schema whose empty
    holes are each read by the tests' delimited fold up to their
    delimiter, matching a rendering of the schema gives back the
    fillings, however the input is split. This file holds the steps:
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
      characters of joined texts.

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
      [a], the text known to be filling is [ab];
    - a literal read in the piece [piece] after a first text still wants
      some of [piece]. Otherwise the literal is read whole earlier, and
      the match after it starts on the empty input: with the literal
      [ab], the first text [ab] and the piece [c], the match after it is
      started on the empty input and then fed [c], which differs from
      starting it on [c] when it fails on the empty input;
    - the characters of joined texts are the joined characters only
      under the append and unit laws of [toCharacters]: one that drops a
      character on append breaks it.

    Type parameters: [Character] is the type of the characters of the
    input, [Text] the type of the text between holes, and [Filling] the
    type of the fillings. *)

From Stdlib Require Import NArith List Bool Arith Lia.
From Stdlib Require String.
From HoleyExp Require NatMap NatSet.
From HoleyExp Require Import HExp Folds MatcherFunction MatcherRejection.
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

(** A case split over a hole is one over its kind. [Result] is the type
    of the result. *)
Lemma caseHole_kind {Result : Type} (hole : HoleIndex)
    (hprops : HoleProps Filling) (onUndef onEmpty : Result)
    (onFilled onPlugged : Filling -> Result) :
  caseHole hole hprops onUndef onEmpty onFilled onPlugged
  = match holeKind hprops hole with
    | NUndef _ => onUndef
    | NEmpty _ => onEmpty
    | NFilled _ filling => onFilled filling
    | NPlugged _ filling => onPlugged filling
    end.
Proof.
  unfold holeKind, caseHole.
  destruct (NatSet.member hole (emptyHolesHP hprops)); [reflexivity |].
  destruct (NatMap.lookup hole (filledHolesHP hprops)); [reflexivity |].
  destruct (NatMap.lookup hole (pluggedHolesHP hprops)); reflexivity.
Qed.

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

(** The search for a delimiter after the hole [hole], at the holes of
    its run still to come. *)
Lemma delimiter_cons (hprops : HoleProps Filling) (hole : HoleIndex)
    (afterHole : list HoleIndex) (rest : IHExp Text) :
  delimiter hprops (hole :: afterHole) rest
  = caseHole hole hprops None None
      (fun filling => if isUnit (fillingToText filling)
                      then delimiter hprops afterHole rest
                      else Some (fillingToText filling))
      (fun filling => if isUnit (fillingToText filling)
                      then delimiter hprops afterHole rest
                      else Some (fillingToText filling)).
Proof. destruct rest; reflexivity. Qed.

(** The search for a delimiter at the end of a run, before a node. *)
Lemma delimiter_nil_compose (hprops : HoleProps Filling) (prefix : Text)
    (holeRun : NonEmpty HoleIndex) (afterNode : IHExp Text) :
  delimiter hprops [] (ICompose prefix holeRun afterNode)
  = if isUnit prefix
    then delimiter hprops (nonEmptyToList holeRun) afterNode
    else Some prefix.
Proof. reflexivity. Qed.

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
    destruct (literalFrom_partial view onRest [] [] literal literalNotEmpty)
      as [_ [_ [_ moreIs]]].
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
    unfold feedPieces at 1. cbn [fold_left]. unfold feed at 2.
    unfold lit at 1. cbn [app] in moreIs.
    rewrite (moreIs firstPiece (firstNotEmpty _ _ eq_refl)).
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

(** ** Worked examples

    Over [string] text and fillings. Each is also evaluated against the
    Haskell library and the tests, with the same expected value. *)

Module MatcherRoundTripExamples.
Import String.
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

End MatcherRoundTripExamples.
