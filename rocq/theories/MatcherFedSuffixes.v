(** * Every fed text is a suffix of a piece

    The matcher feeds a hole's fold the rest of the text the fold starts
    on, then each later piece of input whole. When every empty hole is
    read by a fold that hands back fed suffixes of its first delimiter
    ([HandsBackAfter]), every text a fold is fed is empty or a suffix of
    one piece. Such a fold, whenever it ends while reading on, hands back
    a suffix of that delimiter, then a suffix of one of the texts it was
    fed; its fillings, its rejections and its outputs past its end are
    any. The tests' delimited fold is one ([delimitedFold_hands_back]). A
    guarded fold ([guardedFold]), which rejects any other text, makes the
    claim one about results: the match with guarded folds agrees with the
    match with the plain ones.

    The theorem is [matchIncrementalWith_fed_suffixes]: over any text
    type, schema, folds that hand back so, and any guard that allows
    every piece suffix, the guarded match agrees with the plain one after
    each prefix of the pieces and after the finish. The walk over the
    schema ([node_agrees]) is made of two steps:
    - a literal, on an input that is a suffix of a piece or the delimiter
      still pending followed by one, hands its continuation such an input,
      with what is left of the delimiter pending ([lit_agrees]);
    - a hole whose fold hands back fed suffixes gives the same results
      guarded and plain, when it starts on a suffix of a piece and its
      continuations agree ([scanFrom_agrees]).

    Agreement is the same views and the same outcome after any further
    pieces that are each empty or a suffix of a piece ([AgreeOnPieces]).
    It is weaker than [SameResult], which also compares two results under
    further texts that are suffixes of no piece; there a guard rejects
    and the plain fold reads on.

    Type parameters: [Text] is the type of the text between holes,
    [Filling] the type of the fillings, and [Character] the type of the
    characters of the input. *)

From Stdlib Require Import NArith List Arith Lia.
From HoleyExp Require Import HExp Matcher Folds MatcherFunction
  MatcherRoundTrip.
Import ListNotations.

(** ** Suffixes of pieces *)

Section PieceSuffixes.
Context {Character : Type}.

(** The texts: the pieces of an input, or the texts a fold was fed. *)
Variable pieces : list (list Character).

(** [text] is empty, or a suffix of one of [pieces]. *)
Definition IsPieceSuffix (text : list Character) : Prop :=
  text = [] \/ exists piece : list Character,
                 In piece pieces /\ IsSuffix text piece.

(** A suffix of a piece's suffix is one too. *)
Lemma isPieceSuffix_suffix (shorter longer : list Character) :
  IsSuffix shorter longer -> IsPieceSuffix longer -> IsPieceSuffix shorter.
Proof.
  intros [before longerIs] [longerNil | [piece [pieceIn [pieceBefore
                                                          pieceIs]]]].
  - left. rewrite longerNil in longerIs. symmetry in longerIs.
    apply app_eq_nil in longerIs as [_ shorterNil]. exact shorterNil.
  - right. exists piece. split; [exact pieceIn |].
    exists (pieceBefore ++ before). rewrite pieceIs, longerIs, app_assoc.
    reflexivity.
Qed.

End PieceSuffixes.

(** A text that is empty or a suffix of one of [texts], each of them
    empty or a suffix of one of [pieces], is empty or a suffix of one of
    [pieces]. *)
Lemma isPieceSuffix_within {Character : Type}
    (pieces texts : list (list Character)) (text : list Character) :
  Forall (IsPieceSuffix pieces) texts -> IsPieceSuffix texts text ->
  IsPieceSuffix pieces text.
Proof.
  intros textsSuffixes [textNil | [fedText [fedIn textSuffix]]];
    [left; exact textNil |].
  exact (isPieceSuffix_suffix pieces text fedText textSuffix
           (proj1 (Forall_forall _ _) textsSuffixes fedText fedIn)).
Qed.

(** ** Hand-backs of fed suffixes *)

Section HandBack.
Context {Character : Type} `{CharacterEq Character}.

(** Fed [pieces] in turn, after the texts [fedBefore], [holeFold] hands
    back fed suffixes of [delimiterText]: if it ends on a piece while
    reading on, and does not reject there, it hands back a suffix of
    [delimiterText], then a text that is empty or a suffix of one of the
    texts fed, those of [fedBefore] and the pieces up to that one. A
    rejection asks nothing, since the matcher stops there, and nor does
    what follows an end. [Filling] is the type of the fillings. *)
Fixpoint HandsBackOnPieces {Filling : Type} (delimiterText : list Character)
    (fedBefore : list (list Character))
    (holeFold : FillingFold Character Filling)
    (pieces : list (list Character)) : Prop :=
  match pieces with
  | [] => True
  | piece :: laterPieces =>
      match fillingRejected (foldMore holeFold piece),
            fillingEnded (foldMore holeFold piece) with
      | Some _, _ => True
      | None, Some (_, handedBack) =>
          exists pendingPart afterPart : list Character,
            handedBack = pendingPart ++ afterPart
            /\ IsSuffix pendingPart delimiterText
            /\ IsPieceSuffix (piece :: fedBefore) afterPart
      | None, None =>
          HandsBackOnPieces delimiterText (piece :: fedBefore)
            (foldMore holeFold piece) laterPieces
      end
  end.

(** [holeFold], after the texts [fedBefore], hands back fed suffixes of
    [delimiterText] on any pieces fed in turn. The tests' delimited fold
    does, with its own delimiter ([delimitedFold_hands_back]). Two folds
    that don't, with the delimiter [a]: one that ends after two texts,
    handing back all it read, hands back [abcd] in the pieces [ab] and
    [cd], and nothing after a suffix of [a] is a suffix of either; the
    delimited fold of [abc], in the pieces [xab] and [cz], hands back
    [abcz], and nothing after a suffix of [a] is a suffix of [xab] or
    [cz]. Like [FoldsAgreeUntilEnded], a plain [forall] over the pieces,
    so proofs go by induction. [Filling] is the type of the fillings. *)
Definition HandsBackAfter {Filling : Type} (delimiterText : list Character)
    (fedBefore : list (list Character))
    (holeFold : FillingFold Character Filling) : Prop :=
  forall pieces : list (list Character),
    HandsBackOnPieces delimiterText fedBefore holeFold pieces.

(** The delimiter is read in [textSoFar ++ chunk] but not in
    [textSoFar]: what follows the text before the delimiter is the
    delimiter, then a suffix of [chunk]. The delimiter can't end in
    [textSoFar], since it would have been read there. *)
Lemma delimiterSplit_hands_back (delimiterText textSoFar chunk
                                 : list Character) :
  delimiterRead delimiterText textSoFar = false ->
  delimiterRead delimiterText (textSoFar ++ chunk) = true ->
  exists afterDelimiter : list Character,
    snd (delimiterSplit delimiterText (textSoFar ++ chunk))
    = delimiterText ++ afterDelimiter
    /\ IsSuffix afterDelimiter chunk.
Proof.
  unfold delimiterRead, delimiterSplit.
  destruct delimiterText as [| delimiterHead delimiterRest];
    [discriminate |].
  intros notReadBefore readNow.
  destruct (snd (breakOn (delimiterHead :: delimiterRest) textSoFar))
    as [| fromHead fromRest] eqn:fromBefore; [| discriminate].
  pose proof (breakOn_from (delimiterHead :: delimiterRest)
                (textSoFar ++ chunk)) as fromNow.
  pose proof (breakOn_join (delimiterHead :: delimiterRest)
                (textSoFar ++ chunk)) as joinNow.
  destruct (snd (breakOn (delimiterHead :: delimiterRest)
                   (textSoFar ++ chunk)))
    as [| nowHead nowRest]; [discriminate |].
  destruct fromNow as [isNil | [afterDelimiter fromIs]]; [discriminate |].
  exists afterDelimiter. split; [exact fromIs |].
  rewrite fromIs in joinNow.
  remember (fst (breakOn (delimiterHead :: delimiterRest)
                   (textSoFar ++ chunk))) as beforeDelimiter.
  (* With no delimiter read in it, [textSoFar] is all text before one. *)
  pose proof (breakOn_join (delimiterHead :: delimiterRest) textSoFar)
    as joinBefore.
  rewrite fromBefore, app_nil_r in joinBefore.
  destruct (Nat.le_gt_cases
              (length (beforeDelimiter ++ delimiterHead :: delimiterRest))
              (length textSoFar)) as [endsBefore | endsAfter].
  - (* The delimiter would occur whole in [textSoFar]. *)
    exfalso.
    assert (inText : IsPrefix (beforeDelimiter ++ delimiterHead
                                 :: delimiterRest) textSoFar).
    { apply (isPrefix_by_length _ _ (textSoFar ++ chunk));
        [| exists chunk; reflexivity | exact endsBefore].
      exists afterDelimiter. rewrite joinNow, app_assoc. reflexivity. }
    destruct inText as [afterInText textIs].
    assert (starts : isPrefixOf (delimiterHead :: delimiterRest)
                       ((delimiterHead :: delimiterRest) ++ afterInText)
                     = true)
      by (apply isPrefixOf_spec; exists afterInText; reflexivity).
    rewrite (breakOn_first (delimiterHead :: delimiterRest) textSoFar
               beforeDelimiter) in starts; [discriminate | |].
    + rewrite textIs, <- app_assoc. reflexivity.
    + rewrite <- joinBefore, textIs, !length_app. simpl. lia.
  - (* The delimiter ends in [chunk], so what follows it is in [chunk]. *)
    assert (textFirst : IsPrefix textSoFar
                          (beforeDelimiter ++ delimiterHead :: delimiterRest)).
    { apply (isPrefix_by_length _ _ (textSoFar ++ chunk));
        [exists chunk; reflexivity | | lia].
      exists afterDelimiter. rewrite joinNow, app_assoc. reflexivity. }
    destruct textFirst as [chunkStart startIs].
    exists chunkStart.
    rewrite app_assoc, startIs, <- app_assoc in joinNow.
    exact (app_inv_head _ _ _ joinNow).
Qed.

(** The delimited fold, having read [textSoFar] without reading its
    delimiter in it, hands back fed suffixes of its delimiter, after any
    texts fed before: once it ends, it hands back the delimiter, then a
    suffix of the chunk that completed it. With any rejection and any
    reason for its whole reading. With the delimiter read in [textSoFar]
    it has ended already, and reading on hands back what it held, then
    the chunk. *)
Lemma readFrom_hands_back (pastDelimiter : list Character)
    (rejection : list Character -> option (list Character))
    (delimiterText textSoFar : list Character)
    (fedBefore : list (list Character)) :
  delimiterRead delimiterText textSoFar = false ->
  HandsBackAfter delimiterText fedBefore
    (readFrom pastDelimiter rejection delimiterText textSoFar).
Proof.
  intros notReadBefore pieces. revert textSoFar fedBefore notReadBefore.
  induction pieces as [| piece laterPieces laterHandBack];
    intros textSoFar fedBefore notReadBefore; [exact I |].
  cbn [HandsBackOnPieces]. rewrite readFrom_more, notReadBefore.
  destruct (rejection (certainText delimiterText textSoFar))
    as [reason |]; [exact I |].
  pose proof (readFrom_outputs pastDelimiter rejection delimiterText
                (textSoFar ++ piece)) as outputsNow.
  pose proof (f_equal (fun outputs => snd (fst outputs)) outputsNow)
    as rejectedNow.
  pose proof (f_equal snd outputsNow) as endedNow.
  cbn [fst snd foldOutputs] in rejectedNow, endedNow.
  rewrite rejectedNow, endedNow.
  (* A rejection asks nothing. *)
  destruct (rejection (certainText delimiterText (textSoFar ++ piece)))
    as [reasonNow |]; [exact I |].
  destruct (delimiterRead delimiterText (textSoFar ++ piece)) eqn:readNow.
  - (* The delimiter is read in this piece: the fold hands it back, then
       a suffix of the piece. *)
    destruct (delimiterSplit_hands_back delimiterText textSoFar piece
                notReadBefore readNow)
      as [afterDelimiter [splitIs afterSuffix]].
    exists delimiterText, afterDelimiter.
    split; [exact splitIs |]. split; [exists []; reflexivity |].
    right. exists piece. split; [left; reflexivity | exact afterSuffix].
  - exact (laterHandBack (textSoFar ++ piece) (piece :: fedBefore) readNow).
Qed.

(** The tests' delimited fold hands back fed suffixes of its delimiter,
    after any texts fed before. *)
Lemma delimitedFold_hands_back (pastDelimiter : list Character)
    (rejection : list Character -> option (list Character))
    (delimiterText : list Character) (fedBefore : list (list Character)) :
  HandsBackAfter delimiterText fedBefore
    (delimitedFold pastDelimiter rejection delimiterText).
Proof.
  (* No delimiter is read in the empty text: the empty one never is, and
     any other is longer. *)
  apply readFrom_hands_back. destruct delimiterText; reflexivity.
Qed.

End HandBack.

(** ** Agreement on pieces *)

Section FedSuffixes.
Context {Text Filling Character : Type} `{CharacterEq Character}.

(** The input's pieces. *)
Variable inputPieces : list (list Character).

(** The input [inputText], given while [pendingDelimiter] is still to be
    read: empty or a suffix of a piece, or the delimiter followed by one.
    A hole's fold hands on the second, with what it hands back of the
    delimiter pending. *)
Definition PendingInput (pendingDelimiter inputText : list Character)
  : Prop :=
  IsPieceSuffix inputPieces inputText
  \/ exists afterDelimiter : list Character,
       inputText = pendingDelimiter ++ afterDelimiter
       /\ IsPieceSuffix inputPieces afterDelimiter.

(** With no pending delimiter, an input is pending when it is empty or a
    suffix of a piece. *)
Lemma pendingInput_nil (inputText : list Character) :
  PendingInput [] inputText <-> IsPieceSuffix inputPieces inputText.
Proof.
  split; [| intros isSuffix; left; exact isSuffix].
  intros [isSuffix | [afterDelimiter [inputIs afterSuffix]]];
    [exact isSuffix | subst inputText; exact afterSuffix].
Qed.

(** An input that is empty or a suffix of a piece is pending after any
    delimiter. *)
Lemma pendingInput_of_pieceSuffix (pendingDelimiter inputText
                                   : list Character) :
  IsPieceSuffix inputPieces inputText ->
  PendingInput pendingDelimiter inputText.
Proof. intros isSuffix. left. exact isSuffix. Qed.

(** The results [resultGuarded] and [resultPlain] agree: the same views
    and the same outcome. Unlike [SameResult], no further input is
    compared. *)
Definition Agree
    (resultGuarded resultPlain : IncResult Text Filling Character) : Prop :=
  resultViews resultGuarded = resultViews resultPlain
  /\ resultOutcome resultGuarded = resultOutcome resultPlain.

(** The results [resultGuarded] and [resultPlain] agree after any further
    pieces that are each empty or a suffix of a piece. *)
Definition AgreeOnPieces
    (resultGuarded resultPlain : IncResult Text Filling Character) : Prop :=
  forall further : list (list Character),
    Forall (IsPieceSuffix inputPieces) further ->
    Agree (feedPieces resultGuarded further)
      (feedPieces resultPlain further).

(** Every result agrees with itself. *)
Lemma agreeOnPieces_refl (incResult : IncResult Text Filling Character) :
  AgreeOnPieces incResult incResult.
Proof. intros further _. split; reflexivity. Qed.

(** Results the same as two that agree agree too. *)
Lemma sameResult_agree
    (resultGuarded guardedSame resultPlain plainSame
     : IncResult Text Filling Character) :
  SameResult resultGuarded guardedSame -> SameResult resultPlain plainSame ->
  AgreeOnPieces guardedSame plainSame ->
  AgreeOnPieces resultGuarded resultPlain.
Proof.
  intros guardedIs plainIs agree further fedSuffixes.
  destruct (guardedIs further) as [guardedViews guardedOutcome].
  destruct (plainIs further) as [plainViews plainOutcome].
  destruct (agree further fedSuffixes) as [sameViews sameOutcome].
  split; congruence.
Qed.

(** ** A literal *)

(** A literal from [progress], on [inputText], before two continuations
    that agree on every input [allowedRest] allows. If the literal is
    read whole in [inputText], the input after it is allowed; and every
    input that is empty or a suffix of a piece is allowed, for the literal
    read in a later piece. Then the two literals agree. Without the first
    hypothesis, the continuations can be given an input on which they
    differ. *)
Lemma literalFrom_agrees (allowedRest : list Character -> Prop)
    (view : list Character -> HExp Text Filling * HExp Text Filling)
    (onRestGuarded onRestPlain
     : list Character -> IncResult Text Filling Character) :
  (forall text : list Character,
     IsPieceSuffix inputPieces text -> allowedRest text) ->
  (forall restInput : list Character, allowedRest restInput ->
     AgreeOnPieces (onRestGuarded restInput) (onRestPlain restInput)) ->
  forall (progress : LiteralProgress Character) (inputText : list Character),
  (forall restInput : list Character,
     inputText = literalWanted progress ++ restInput ->
     allowedRest restInput) ->
  AgreeOnPieces (literalFrom view onRestGuarded progress inputText)
    (literalFrom view onRestPlain progress inputText).
Proof.
  intros suffixAllowed restsAgree progress inputText restAllowed further
    fedSuffixes.
  revert progress inputText restAllowed fedSuffixes.
  induction further as [| nextPiece laterPieces laterAgree];
    intros [readSoFar wanted] inputText restAllowed fedSuffixes;
    cbn [literalWanted] in restAllowed;
    destruct (isPrefixOf wanted inputText) eqn:starts.
  1, 3:
    (* The literal is read whole in the input. *)
    apply isPrefixOf_spec in starts as [restInput inputIs];
    subst inputText;
    refine (sameResult_agree _ _ _ _
              (literalFrom_read view onRestGuarded readSoFar wanted
                 restInput)
              (literalFrom_read view onRestPlain readSoFar wanted restInput)
              _ _ fedSuffixes);
    apply restsAgree, restAllowed; reflexivity.
  all: destruct (isPrefixOf inputText wanted) eqn:inside.
  2, 4:
    (* The input breaks the literal. *)
    assert (notStarting : ~ IsPrefix wanted inputText)
      by (rewrite <- isPrefixOf_spec, starts; discriminate);
    assert (notInside : ~ IsPrefix inputText wanted)
      by (rewrite <- isPrefixOf_spec, inside; discriminate);
    exact (sameResult_agree _ _ _ _
             (literalFrom_failed view onRestGuarded readSoFar wanted
                inputText notStarting notInside)
             (literalFrom_failed view onRestPlain readSoFar wanted
                inputText notStarting notInside)
             (agreeOnPieces_refl _) _ fedSuffixes).
  all:
    (* The input is a proper prefix of what is wanted. *)
    apply isPrefixOf_spec in inside as [wantedNow wantedIs];
    subst wanted;
    assert (wantedNotEmpty : wantedNow <> [])
      by (intros wantedNil; subst wantedNow; rewrite app_nil_r in starts;
          rewrite (proj2 (isPrefixOf_spec inputText inputText)
                     (ex_intro _ [] (eq_sym (app_nil_r inputText))))
            in starts;
          discriminate);
    destruct (literalFrom_partial view onRestGuarded readSoFar inputText
                wantedNow wantedNotEmpty)
      as [guardedViews [guardedOutcome [guardedEnd guardedMore]]];
    destruct (literalFrom_partial view onRestPlain readSoFar inputText
                wantedNow wantedNotEmpty)
      as [plainViews [plainOutcome [plainEnd plainMore]]].
  - cbn [feedPieces fold_left]. split; congruence.
  - rewrite !feedPieces_cons.
    destruct nextPiece as [| nextHead nextRest].
    + rewrite guardedEnd, plainEnd, !feedPieces_failed. split; reflexivity.
    + rewrite guardedMore, plainMore by discriminate.
      apply Forall_cons_iff in fedSuffixes as [nextSuffix laterSuffixes].
      apply laterAgree; [| exact laterSuffixes].
      cbn [literalWanted]. intros restInput nextIs.
      apply suffixAllowed, (isPieceSuffix_suffix inputPieces restInput
                              (nextHead :: nextRest));
        [exists wantedNow; exact nextIs | exact nextSuffix].
Qed.

(** A literal [literal], on an input pending [pendingDelimiter], before
    two continuations that agree on every input pending what is left of
    the delimiter once the literal is read. Then the two literals agree,
    whatever the literal: on the delimiter followed by a suffix of a
    piece, a literal that starts the delimiter leaves the rest of it
    pending, one that the delimiter starts leaves nothing pending, and
    any other fails at once. *)
Lemma lit_agrees (literal pendingDelimiter : list Character)
    (view : list Character -> HExp Text Filling * HExp Text Filling)
    (onRestGuarded onRestPlain
     : list Character -> IncResult Text Filling Character) :
  (forall restInput : list Character,
     PendingInput (skipn (length literal) pendingDelimiter) restInput ->
     AgreeOnPieces (onRestGuarded restInput) (onRestPlain restInput)) ->
  forall inputText : list Character,
  PendingInput pendingDelimiter inputText ->
  AgreeOnPieces (lit literal view onRestGuarded inputText)
    (lit literal view onRestPlain inputText).
Proof.
  intros restsAgree inputText pending.
  apply (literalFrom_agrees
           (PendingInput (skipn (length literal) pendingDelimiter)));
    [intros text; apply pendingInput_of_pieceSuffix | exact restsAgree |].
  cbn [literalWanted]. intros restInput inputIs.
  destruct pending
    as [inputSuffix | [afterDelimiter [inputDelimited afterSuffix]]].
  - (* What follows the literal in a piece's suffix is one too. *)
    apply pendingInput_of_pieceSuffix.
    apply (isPieceSuffix_suffix inputPieces restInput inputText);
      [exists literal; exact inputIs | exact inputSuffix].
  - destruct (Nat.le_gt_cases (length literal) (length pendingDelimiter))
      as [literalShorter | literalLonger].
    + (* The literal starts the delimiter: the rest of it stays
         pending. *)
      destruct (isPrefix_by_length literal pendingDelimiter inputText
                  (ex_intro _ restInput inputIs)
                  (ex_intro _ afterDelimiter inputDelimited) literalShorter)
        as [pendingAfter pendingIs].
      subst pendingDelimiter.
      rewrite skipn_app, skipn_all, Nat.sub_diag. cbn [app skipn].
      right. exists afterDelimiter. split; [| exact afterSuffix].
      rewrite inputIs, <- app_assoc in inputDelimited.
      exact (app_inv_head _ _ _ inputDelimited).
    + (* The delimiter starts the literal: what follows the literal
         follows the delimiter. *)
      destruct (isPrefix_by_length pendingDelimiter literal inputText
                  (ex_intro _ afterDelimiter inputDelimited)
                  (ex_intro _ restInput inputIs) ltac:(lia))
        as [literalAfter literalIs].
      rewrite skipn_all2 by lia.
      apply (proj2 (pendingInput_nil restInput)).
      apply (isPieceSuffix_suffix inputPieces restInput afterDelimiter);
        [| exact afterSuffix].
      exists literalAfter. subst literal.
      rewrite inputDelimited, <- app_assoc in inputIs.
      exact (app_inv_head _ _ _ inputIs).
Qed.

(** ** A hole *)

(** The scan of the hole [hole], guarded and plain, from the fold
    [foldNow] having read [textRead], fed the texts [fedBefore] before,
    on [inputText]. Hypotheses:
    - every input that is empty or a suffix of a piece is allowed by the
      guard. Otherwise the guard rejects the first input;
    - the continuations agree on every hand-back made of a suffix of
      [delimiterText], then a text that is empty or a suffix of a piece.
      Otherwise they can differ on the hand-back;
    - [foldNow], after [fedBefore], hands back fed suffixes of
      [delimiterText]. Otherwise a fold that hands back all it was fed,
      in the pieces [ab] and [cd], hands back [abcd];
    - every text of [fedBefore] is empty or a suffix of a piece.
      Otherwise [foldNow] may hand back a suffix of one that is not;
    - [inputText] is empty or a suffix of a piece.
    Then the guarded scan and the plain one agree. Whatever [foldNow]
    shows before it reads [inputText] asks nothing: the scan feeds it
    first. *)
Lemma scanFrom_agrees (hole : HoleIndex)
    (viewsOf : list Character + Filling
               -> HExp Text Filling * HExp Text Filling)
    (onFillingGuarded onFillingPlain
     : Filling -> list Character -> IncResult Text Filling Character)
    (isAllowedText : list Character -> bool)
    (guardReason delimiterText : list Character) :
  (forall text : list Character, IsPieceSuffix inputPieces text ->
     isAllowedText text = true) ->
  (forall (filling : Filling) (pendingPart afterPart : list Character),
     IsSuffix pendingPart delimiterText ->
     IsPieceSuffix inputPieces afterPart ->
     AgreeOnPieces (onFillingGuarded filling (pendingPart ++ afterPart))
       (onFillingPlain filling (pendingPart ++ afterPart))) ->
  forall (foldNow : FillingFold Character Filling)
         (fedBefore : list (list Character))
         (textRead inputText : list Character),
  HandsBackAfter delimiterText fedBefore foldNow ->
  Forall (IsPieceSuffix inputPieces) fedBefore ->
  IsPieceSuffix inputPieces inputText ->
  AgreeOnPieces
    (scanFrom hole viewsOf onFillingGuarded
       (MkHoleProgress (guardedFold isAllowedText guardReason foldNow)
          textRead)
       inputText)
    (scanFrom hole viewsOf onFillingPlain (MkHoleProgress foldNow textRead)
       inputText).
Proof.
  intros suffixAllowed fillingsAgree foldNow fedBefore textRead inputText
    handsBack fedBeforeSuffixes inputSuffix further fedSuffixes.
  revert foldNow fedBefore textRead inputText handsBack fedBeforeSuffixes
    inputSuffix fedSuffixes.
  induction further as [| nextPiece laterPieces laterAgree];
    intros foldNow fedBefore textRead inputText handsBack fedBeforeSuffixes
      inputSuffix fedSuffixes;
    pose proof (guardedFold_allowed isAllowedText guardReason foldNow
                  inputText (suffixAllowed inputText inputSuffix))
      as guardedIs;
    destruct (fillingRejected (foldMore foldNow inputText))
      as [reason |] eqn:rejected.
  1, 3:
    (* The fold rejects the input, guarded or not. *)
    refine (sameResult_agree _ _ _ _
              (scanFrom_rejected_same hole viewsOf onFillingGuarded _
                 textRead inputText reason _)
              (scanFrom_rejected_same hole viewsOf onFillingPlain foldNow
                 textRead inputText reason rejected)
              (agreeOnPieces_refl _) _ fedSuffixes);
    rewrite guardedIs; exact rejected.
  all: destruct (fillingEnded (foldMore foldNow inputText))
         as [[filling handedBack] |] eqn:ended.
  1, 3:
    (* The fold ends on the input, handing back a suffix of the
       delimiter, then a suffix of the input or of a text fed before. *)
    pose proof (handsBack [inputText]) as handsBackNow;
    cbn [HandsBackOnPieces] in handsBackNow;
    rewrite rejected, ended in handsBackNow; cbv beta iota in handsBackNow;
    destruct handsBackNow
      as [pendingPart [afterPart [handedIs [pendingSuffix afterFed]]]];
    refine (sameResult_agree _ _ _ _
              (scanFrom_ended_same hole viewsOf onFillingGuarded _
                 textRead inputText filling handedBack _ _)
              (scanFrom_ended_same hole viewsOf onFillingPlain foldNow
                 textRead inputText filling handedBack rejected ended)
              _ _ fedSuffixes);
    [rewrite guardedIs; exact rejected | rewrite guardedIs; exact ended |];
    rewrite handedIs; apply fillingsAgree; [exact pendingSuffix |];
    exact (isPieceSuffix_within inputPieces (inputText :: fedBefore)
             afterPart (Forall_cons _ inputSuffix fedBeforeSuffixes)
             afterFed).
  all:
    (* The fold reads on. *)
    assert (plainReadsOn : ReadsOn (foldMore foldNow inputText))
      by (split; assumption);
    assert (guardedReadsOn :
      ReadsOn (foldMore (guardedFold isAllowedText guardReason foldNow)
                 inputText))
      by (rewrite guardedIs; split; assumption);
    assert (sameSoFar :
      fillingSoFar (foldMore (guardedFold isAllowedText guardReason foldNow)
                      inputText)
      = fillingSoFar (foldMore foldNow inputText))
      by (rewrite guardedIs; reflexivity);
    destruct (scanFrom_reading hole viewsOf onFillingGuarded _ textRead
                inputText guardedReadsOn)
      as [guardedViews [guardedOutcome [guardedEnd guardedMore]]];
    destruct (scanFrom_reading hole viewsOf onFillingPlain foldNow textRead
                inputText plainReadsOn)
      as [plainViews [plainOutcome [plainEnd plainMore]]];
    rewrite sameSoFar in guardedViews, guardedEnd;
    rewrite guardedIs in guardedMore.
  - cbn [feedPieces fold_left]. split; congruence.
  - rewrite !feedPieces_cons.
    destruct nextPiece as [| nextHead nextRest].
    + (* The end of input ends the filling there, handing back nothing. *)
      unfold finish, feed in guardedEnd, plainEnd.
      rewrite guardedEnd, plainEnd.
      destruct (fillingSoFar (foldMore foldNow inputText))
        as [reason | parsed]; [split; reflexivity |].
      rewrite <- !feedPieces_cons.
      apply (fillingsAgree parsed [] []);
        [exists delimiterText; rewrite app_nil_r; reflexivity
        | left; reflexivity | exact fedSuffixes].
    + rewrite guardedMore, plainMore by discriminate.
      apply Forall_cons_iff in fedSuffixes as [nextSuffix laterSuffixes].
      apply (laterAgree _ (inputText :: fedBefore));
        [| constructor; assumption | exact nextSuffix | exact laterSuffixes].
      (* Reading on, the fold still hands back fed suffixes, with the
         input among the texts fed. *)
      intros laterFoldPieces.
      pose proof (handsBack (inputText :: laterFoldPieces))
        as handsBackLater.
      cbn [HandsBackOnPieces] in handsBackLater.
      rewrite rejected, ended in handsBackLater. exact handsBackLater.
Qed.

End FedSuffixes.

(** ** The walk over a schema *)

Section FedSuffixWalk.
Context {Text Character : Type} `{TextMonoid Text} `{CharacterEq Character}
  `{TextLike Text Character} `{HoleFilling Text (list Character)}.

(** The input's pieces. *)
Variable inputPieces : list (list Character).
(** The schema matched. *)
Variable expSchema : HExp Text (list Character).
(** The fold of each index, unguarded. *)
Variable plainFolds : HoleIndex -> FillingFold Character (list Character).
(** The guard: whether a guarded fold may be fed a text. *)
Variable isAllowedText : list Character -> bool.
(** The reason a guarded fold rejects with, fed a text the guard does not
    allow. *)
Variable guardReason : list Character.

(** The guard allows every text that is empty or a suffix of a piece.
    Otherwise it can reject the first text fed: on [empty 1 +> "a" +>
    empty 2] with the piece [xa], a guard that allows nothing fails hole
    1, while the plain match reads on. *)
Hypothesis suffixAllowed : forall text : list Character,
  IsPieceSuffix inputPieces text -> isAllowedText text = true.

(** Each empty index's fold hands back fed suffixes of the delimiter at
    the index's first occurrence. Otherwise a fold can hand back text
    that spans pieces, or what follows a delimiter other than the first
    ([HandsBackAfter] gives both). A filled or plugged hole's fold is
    never called, so it may be any. *)
Hypothesis emptyHandsBack : forall hole : HoleIndex,
  NatSet.member hole (emptyHolesHP (props expSchema)) = true ->
  HandsBackAfter (firstDelimiterCharacters expSchema hole) []
    (plainFolds hole).

(** The same folds, guarded. *)
Let guardedFolds (hole : HoleIndex) : FillingFold Character (list Character) :=
  guardedFold isAllowedText guardReason (plainFolds hole).

(** At a position with the schema props [schemaProps], before the holes
    [laterHoles] of a run, then [rest], the text [pendingDelimiter] still
    to be read is empty, or a suffix of the characters of the delimiter
    the search finds there. *)
Definition PendingAhead (schemaProps : HoleProps (list Character))
    (laterHoles : list HoleIndex) (rest : IHExp Text)
    (pendingDelimiter : list Character) : Prop :=
  pendingDelimiter = []
  \/ exists delimiterFound : Text,
       delimiter schemaProps laterHoles rest = Some delimiterFound
       /\ IsSuffix pendingDelimiter (toCharacters delimiterFound).

(** A literal [literalText] that the search for a delimiter meets, at a
    node's prefix or at a filled or plugged hole, keeps the pending text
    ahead once the literal's characters are read. The search there gives
    what it gives past the literal, if the literal is the unit, and the
    literal otherwise. A unit literal is skipped, so the delimiter ahead
    stays; any other is the delimiter, at least as long as the pending
    text, so nothing stays pending. *)
Lemma pendingAhead_literal (schemaProps : HoleProps (list Character))
    (laterHoles laterAfter : list HoleIndex) (rest restAfter : IHExp Text)
    (literalText : Text) (pendingDelimiter : list Character) :
  delimiter schemaProps laterHoles rest
  = (if isUnit literalText then delimiter schemaProps laterAfter restAfter
     else Some literalText) ->
  PendingAhead schemaProps laterHoles rest pendingDelimiter ->
  PendingAhead schemaProps laterAfter restAfter
    (skipn (length (toCharacters literalText)) pendingDelimiter).
Proof.
  intros searchIs [pendingNil | [delimiterFound [foundIs pendingSuffix]]].
  - left. subst pendingDelimiter. apply skipn_nil.
  - destruct pendingSuffix as [beforePending delimiterIs].
    rewrite searchIs in foundIs.
    destruct (isUnit literalText).
    + (* What is left of a suffix of the delimiter is one too. *)
      right. exists delimiterFound. split; [exact foundIs |].
      exists (beforePending
              ++ firstn (length (toCharacters literalText)) pendingDelimiter).
      rewrite delimiterIs, <- app_assoc, firstn_skipn. reflexivity.
    + left. injection foundIs as literalIs. subst delimiterFound.
      apply skipn_all2. rewrite delimiterIs, length_app. lia.
Qed.

(** At a hole empty in [schemaProps], the search for a delimiter stops
    with none, so nothing is pending there. *)
Lemma pendingAhead_empty (schemaProps : HoleProps (list Character))
    (hole : HoleIndex) (afterHole : list HoleIndex) (rest : IHExp Text)
    (pendingDelimiter : list Character) :
  NatSet.member hole (emptyHolesHP schemaProps) = true ->
  PendingAhead schemaProps (hole :: afterHole) rest pendingDelimiter ->
  pendingDelimiter = [].
Proof.
  intros emptyHere [pendingNil | [delimiterFound [foundIs _]]];
    [exact pendingNil |].
  rewrite delimiter_cons, caseHole_kind,
    (proj2 (holeKind_empty _ _) emptyHere) in foundIs.
  discriminate foundIs.
Qed.

(** From any position in the schema, with the holes [seenHoles] behind it
    filled with any fillings [fillingOf], the occurrences behind it
    recorded, and a text [pendingDelimiter] pending that is empty or a
    suffix of the delimiter ahead: on any input pending that text, the
    match with guarded folds agrees with the plain one. By induction on
    the structure ahead, with an inner induction on the run's holes for
    the nested [holes]. *)
Lemma node_agrees (rest : IHExp Text) :
  forall (matchedNodes : list (Text * NonEmpty HoleIndex))
         (prefixProps : HoleProps (list Character))
         (fillingOf : HoleIndex -> list Character)
         (seenHoles : list HoleIndex)
         (seenEntries : list (HoleIndex * option Text))
         (pendingDelimiter : list Character),
  OccurrencesBehind expSchema seenHoles seenEntries [] rest ->
  PendingAhead (fillEmptyHoles fillingOf seenHoles (props expSchema)) []
    rest pendingDelimiter ->
  forall inputText : list Character,
  PendingInput inputPieces pendingDelimiter inputText ->
  AgreeOnPieces inputPieces
    (node (structure expSchema) guardedFolds matchedNodes prefixProps
       (fillEmptyHoles fillingOf seenHoles (props expSchema)) rest
       inputText)
    (node (structure expSchema) plainFolds matchedNodes prefixProps
       (fillEmptyHoles fillingOf seenHoles (props expSchema)) rest
       inputText).
Proof.
  induction rest as [chunkText | nodePrefix holeRun afterNode afterAgrees];
    intros matchedNodes prefixProps fillingOf seenHoles seenEntries
      pendingDelimiter behind pendingAhead inputText pending;
    cbn [node].
  - (* The last chunk: past it the match is done, alike on both sides. *)
    apply (lit_agrees inputPieces (toCharacters chunkText) pendingDelimiter);
      [| exact pending].
    intros restInput _. apply agreeOnPieces_refl.
  - (* A node: its prefix, then its run. *)
    apply (lit_agrees inputPieces (toCharacters nodePrefix) pendingDelimiter);
      [| exact pending].
    intros restInput pendingRest.
    pose proof (pendingAhead_literal _ _ _ _ _ nodePrefix pendingDelimiter
                  (delimiter_nil_compose _ nodePrefix holeRun afterNode)
                  pendingAhead)
      as pendingRun.
    match goal with
    | |- AgreeOnPieces _ (?holesGuarded [] _ _ _ _)
           (?holesPlain [] _ _ _ _) =>
        enough (holesAgree :
          forall (laterHoles doneHoles : list HoleIndex)
                 (runPrefixProps : HoleProps (list Character))
                 (fillingNow : HoleIndex -> list Character)
                 (seenNow : list HoleIndex)
                 (entriesNow : list (HoleIndex * option Text))
                 (pendingNow : list Character),
          OccurrencesBehind expSchema seenNow entriesNow laterHoles
            afterNode ->
          PendingAhead (fillEmptyHoles fillingNow seenNow (props expSchema))
            laterHoles afterNode pendingNow ->
          forall inputNow : list Character,
          PendingInput inputPieces pendingNow inputNow ->
          AgreeOnPieces inputPieces
            (holesGuarded doneHoles runPrefixProps
               (fillEmptyHoles fillingNow seenNow (props expSchema))
               laterHoles inputNow)
            (holesPlain doneHoles runPrefixProps
               (fillEmptyHoles fillingNow seenNow (props expSchema))
               laterHoles inputNow))
    end.
    { eapply holesAgree;
        [eapply occurrencesBehind_enter_run; exact behind | exact pendingRun
        | exact pendingRest]. }
    induction laterHoles as [| hole holesAfter laterAgree];
      intros doneHoles runPrefixProps fillingNow seenNow entriesNow
        pendingNow behindNow pendingAheadNow inputNow pendingIn;
      cbv beta iota zeta.
    + (* No hole left: the rest of the schema comes next. *)
      exact (afterAgrees _ _ _ _ _ _ behindNow pendingAheadNow inputNow
               pendingIn).
    + unfold caseHole.
      destruct (NatSet.member hole
                  (emptyHolesHP
                     (fillEmptyHoles fillingNow seenNow (props expSchema))))
        eqn:emptyThere.
      * (* An empty hole: nothing is pending, so the input is a suffix of
           a piece, and the hole's fold, which hands back fed suffixes of
           its first delimiter, reads it. *)
        pose proof (pendingAhead_empty _ hole holesAfter afterNode pendingNow
                      emptyThere pendingAheadNow)
          as pendingNil.
        subst pendingNow.
        apply (proj1 (pendingInput_nil inputPieces inputNow)) in pendingIn.
        destruct (delimiter
                    (fillEmptyHoles fillingNow seenNow (props expSchema))
                    holesAfter afterNode)
          as [delimiterHere |]; [| apply agreeOnPieces_refl].
        destruct (fillEmptyHoles_empty_unseen fillingNow (props expSchema)
                    seenNow hole (proj2 (holeKind_empty _ _) emptyThere))
          as [emptyInSchema notSeen].
        pose proof (occurrencesBehind_first_delimiter expSchema seenNow
                      entriesNow hole holesAfter afterNode behindNow
                      emptyInSchema notSeen)
          as firstIs.
        apply (scanFrom_agrees inputPieces hole _ _ _ isAllowedText
                 guardReason (firstDelimiterCharacters expSchema hole))
          with (fedBefore := []);
          [exact suffixAllowed | | exact (emptyHandsBack hole emptyInSchema)
          | constructor | exact pendingIn].
        intros filling pendingPart afterPart pendingSuffix afterSuffix.
        cbn [filledWith fst snd].
        rewrite (fillEmptyHoles_update fillingNow seenNow hole filling
                   (props expSchema) notSeen emptyThere).
        pose proof (occurrencesBehind_hole expSchema seenNow entriesNow hole
                      holesAfter afterNode behindNow)
          as behindNext.
        rewrite emptyInSchema in behindNext.
        apply (laterAgree _ _ _ _ _ pendingPart behindNext);
          [| right; exists afterPart; split; [reflexivity | exact afterSuffix]].
        (* What the hand-back leaves pending is a suffix of the delimiter
           ahead, if any, and empty if none. *)
        revert pendingSuffix.
        unfold firstDelimiterCharacters. rewrite firstIs.
        destruct (delimiter (props expSchema) holesAfter afterNode)
          as [delimiterFound |] eqn:schemaDelimiter;
          intros pendingSuffix.
        -- right. exists delimiterFound.
           split; [apply delimiter_filled_same; exact schemaDelimiter |].
           exact pendingSuffix.
        -- left. destruct pendingSuffix as [beforePending emptyIs].
           symmetry in emptyIs.
           apply app_eq_nil in emptyIs as [_ pendingNil]. exact pendingNil.
      * (* A filled or plugged hole leaves the props as they are, and its
           filling is read as a literal. *)
        assert (propsNext :
                  fillEmptyHoles fillingNow (seenNow ++ [hole])
                    (props expSchema)
                  = fillEmptyHoles fillingNow seenNow (props expSchema))
          by (rewrite fillEmptyHoles_app, fillEmptyHoles_cons, emptyThere;
              reflexivity).
        pose proof (fun nextPrefixProps : HoleProps (list Character) =>
                      laterAgree (hole :: doneHoles) nextPrefixProps
                        fillingNow (seenNow ++ [hole]))
          as nextAgree.
        rewrite propsNext in nextAgree.
        destruct (NatMap.lookup hole
                    (filledHolesHP
                       (fillEmptyHoles fillingNow seenNow (props expSchema))))
          as [filling |] eqn:filledThere;
          [| destruct (NatMap.lookup hole
                         (pluggedHolesHP
                            (fillEmptyHoles fillingNow seenNow
                               (props expSchema))))
               as [filling |] eqn:pluggedThere].
        1, 2:
          assert (searchIs :
                    delimiter
                      (fillEmptyHoles fillingNow seenNow (props expSchema))
                      (hole :: holesAfter) afterNode
                    = if isUnit (fillingToText filling)
                      then delimiter
                             (fillEmptyHoles fillingNow seenNow
                                (props expSchema))
                             holesAfter afterNode
                      else Some (fillingToText filling))
            by (rewrite delimiter_cons; unfold caseHole;
                rewrite emptyThere, filledThere; try rewrite pluggedThere;
                reflexivity);
          apply (lit_agrees inputPieces (toCharacters (fillingToText filling))
                   pendingNow); [| exact pendingIn];
          intros inputAfterFilling pendingAfterFilling;
          exact (nextAgree _ _ _
                   (occurrencesBehind_hole expSchema seenNow entriesNow hole
                      holesAfter afterNode behindNow)
                   (pendingAhead_literal _ _ _ _ _ _ _ searchIs
                      pendingAheadNow)
                   inputAfterFilling pendingAfterFilling).
        (* An undefined hole fails alike on both sides. *)
        apply agreeOnPieces_refl.
Qed.

(** The match from the start, on any input that is empty or a suffix of a
    piece: guarded, it agrees with the plain match. *)
Lemma start_agrees (inputText : list Character) :
  IsPieceSuffix inputPieces inputText ->
  AgreeOnPieces inputPieces
    (matchIncrementalWith expSchema guardedFolds inputText)
    (matchIncrementalWith expSchema plainFolds inputText).
Proof.
  intros inputSuffix.
  exact (node_agrees (structure expSchema) [] emptyHoleProps (fun _ => [])
           [] [] [] (occurrencesBehind_start expSchema) (or_introl eq_refl)
           inputText (proj2 (pendingInput_nil inputPieces inputText)
                        inputSuffix)).
Qed.

(** Started on the first of [pieces], fed the others, then the further
    pieces [further], all of them empty or suffixes of a piece: the match
    with guarded folds agrees with the plain one. *)
Lemma pieces_agree (pieces further : list (list Character)) :
  Forall (IsPieceSuffix inputPieces) pieces ->
  Forall (IsPieceSuffix inputPieces) further ->
  Agree
    (feedPieces (matchPieces (matchIncrementalWith expSchema guardedFolds)
                   pieces)
       further)
    (feedPieces (matchPieces (matchIncrementalWith expSchema plainFolds)
                   pieces)
       further).
Proof.
  intros piecesSuffixes furtherSuffixes.
  destruct pieces as [| firstPiece laterPieces]; cbn [matchPieces].
  - exact (start_agrees [] (or_introl eq_refl) further furtherSuffixes).
  - apply Forall_cons_iff in piecesSuffixes as [firstSuffix laterSuffixes].
    rewrite <- !feedPieces_app.
    exact (start_agrees firstPiece firstSuffix (laterPieces ++ further)
             (proj2 (Forall_app _ _ _) (conj laterSuffixes furtherSuffixes))).
Qed.

(** Every fed text is a suffix of a piece: the match with every fold
    guarded agrees with the plain match after each prefix of the pieces,
    and after the finish. *)
Theorem matchIncrementalWith_fed_suffixes (count : nat) :
  Agree
    (matchPieces (matchIncrementalWith expSchema guardedFolds)
       (firstn count inputPieces))
    (matchPieces (matchIncrementalWith expSchema plainFolds)
       (firstn count inputPieces))
  /\ Agree
       (finish (matchPieces (matchIncrementalWith expSchema guardedFolds)
                  inputPieces))
       (finish (matchPieces (matchIncrementalWith expSchema plainFolds)
                  inputPieces)).
Proof.
  (* Every piece of the input is a suffix of itself. *)
  assert (piecesSuffixes :
            forall pieces : list (list Character),
            (forall piece : list Character,
               In piece pieces -> In piece inputPieces) ->
            Forall (IsPieceSuffix inputPieces) pieces).
  { intros pieces within. apply Forall_forall. intros piece inPieces.
    right. exists piece.
    split; [exact (within piece inPieces) | exists []; reflexivity]. }
  split.
  - apply (pieces_agree (firstn count inputPieces) []); [| constructor].
    apply piecesSuffixes. intros piece inPrefix.
    rewrite <- (firstn_skipn count inputPieces).
    apply in_or_app. left. exact inPrefix.
  - (* The finish is feeding the empty piece. *)
    apply (pieces_agree inputPieces [[]]);
      [apply piecesSuffixes; intros piece inPieces; exact inPieces |].
    constructor; [left; reflexivity | constructor].
Qed.

End FedSuffixWalk.

(** ** Examples *)

Module MatcherFedSuffixesExamples.
Import FoldExamples MatcherFunctionExamples Ascii String.
Local Open Scope string_scope.
Local Open Scope N_scope.

(** Hole 1, [a], then holes 2 and 1 in one run, with its fillings as
    lists of characters, as the matcher reads it. [ambiguousHoles] calls
    hole 2 ambiguous, but the matcher reads it anyway: by then hole 1 is
    filled, and delimits it. *)
Definition expRefilledRead : HExp string (list ascii) :=
  fmap list_ascii_of_string
    (empty 1 +> chunk "a" +> empty 2 +> empty 1 : StringExp).

(** Whether [text] is empty or a suffix of one of [pieces]. *)
Definition isPieceSuffixOf (pieces : list (list ascii)) (text : list ascii)
  : bool :=
  match text with
  | [] => true
  | _ :: _ => existsb (fun piece => isPrefixOf (rev text) (rev piece)) pieces
  end.

(** The pieces [xa], [y] and [x]. *)
Definition refilledPieces : list (list ascii) :=
  [textOf "xa"; textOf "y"; textOf "x"].

(** Each index read by the tests' delimited fold up to its first
    delimiter. *)
Definition refilledPlainFolds (hole : HoleIndex)
  : FillingFold ascii (list ascii) :=
  firstDelimitedFolds expRefilledRead (fun _ => pastDelimiterReason)
    (fun _ _ => None) hole.

(** The same folds, guarded by [isPieceSuffixOf refilledPieces]. *)
Definition refilledGuardedFolds (hole : HoleIndex)
  : FillingFold ascii (list ascii) :=
  guardedFold (isPieceSuffixOf refilledPieces) (textOf "guard")
    (refilledPlainFolds hole).

(** After each prefix of the pieces the guarded and the plain match are
    both partial. At the finish both fail alike: hole 2's first delimiter
    is none, so its fold reads [yx] to the end, and the filled hole 1
    then wants its [x]. *)
Example fed_suffixes_in_pieces :
  (ambiguousHoles expRefilledRead,
   map (fun count : nat =>
          (resultOutcome
             (matchPieces (matchIncrementalWith expRefilledRead
                             refilledGuardedFolds)
                (firstn count refilledPieces)),
           resultOutcome
             (matchPieces (matchIncrementalWith expRefilledRead
                             refilledPlainFolds)
                (firstn count refilledPieces))))
     [0; 1; 2; 3]%nat,
   resultOutcome
     (finish (matchPieces (matchIncrementalWith expRefilledRead
                             refilledGuardedFolds)
                refilledPieces)),
   resultOutcome
     (finish (matchPieces (matchIncrementalWith expRefilledRead
                             refilledPlainFolds)
                refilledPieces)))
  = ([2],
     [(Partial, Partial); (Partial, Partial); (Partial, Partial);
      (Partial, Partial)],
     Failed [] (EndBeforeLiteral (textOf "x")),
     Failed [] (EndBeforeLiteral (textOf "x"))).
Proof. reflexivity. Qed.

(** Without the guard's hypothesis the two differ: on [empty 1 +> "a" +>
    empty 2] with the piece [xa], a guard that allows nothing fails hole
    1 at once, while the plain match reads on. *)
Example guard_allowing_nothing :
  let expCounterRead : HExp string (list ascii) :=
    fmap list_ascii_of_string (empty 1 +> chunk "a" +> empty 2 : StringExp) in
  let counterPlainFolds : HoleIndex -> FillingFold ascii (list ascii) :=
    firstDelimitedFolds expCounterRead (fun _ => pastDelimiterReason)
      (fun _ _ => None) in
  (resultOutcome
     (matchIncrementalWith expCounterRead
        (fun hole => guardedFold (fun _ => false) (textOf "guard")
                       (counterPlainFolds hole))
        (textOf "xa")),
   resultOutcome
     (matchIncrementalWith expCounterRead counterPlainFolds (textOf "xa")))
  = (Failed (textOf "xa") (HoleRejected 1 (textOf "guard")), Partial).
Proof. reflexivity. Qed.

End MatcherFedSuffixesExamples.
