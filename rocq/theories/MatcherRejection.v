(** * A rejection fails the match on its step, and at the end

    A one-hole match: an opening text, an empty hole, and a closing text
    that is the hole's delimiter. The hole is read by the tests' delimited
    fold, which rejects a set of forbidden characters. Fed the input in
    any non-empty pieces, the match has failed exactly when the text read
    past the opening holds a forbidden character: the rejection comes on
    the very step that reads the character, and stays
    ([rejects_on_step]).

    Two hypotheses, each needed:
    - no forbidden character occurs in the closing text. Otherwise a
      forbidden character that may start the delimiter is held back, and
      rejected one step late: with the opening [<], the closing [z>], [z]
      forbidden and the filling [az], the pieces [<az] and [z>] give a
      partial result after [<az], though a [z] has been read;
    - the filling ends at the first occurrence of the closing text.
      Otherwise the fold ends early: with the opening [<], the closing
      [>], [b] forbidden and the filling [a>b], the fold ends at the first
      [>], and the [b] is left over, read but never rejected.

    Nothing else is assumed: the opening text, the closing text (empty
    included, where the fold never ends) and the forbidden characters
    (none included) are any.

    At the end of input, the match has failed exactly when the filling
    holds a forbidden character ([rejects_at_end]). This needs only the
    second hypothesis: the fold rejects only the text known to be filling,
    and once all the input is read, that text is the filling. With the
    closing [z>] and [z] forbidden, the filling [a] read in [<a] and [z>]
    gives a match that is done: the [z] read is the closing text's.

    The text between holes, the input and the fillings are all lists of
    an abstract [Character] type with decidable equality. *)

From Stdlib Require Import NArith List Bool Arith Lia.
From HoleyExp Require NatMap NatSet.
From HoleyExp Require Import HExp Matcher Folds MatcherFunction.
Import ListNotations.

Section Rejection.
Context {Character : Type} `{CharacterEq Character}.

(** ** The setting *)

(** Lists of characters as the text between holes: append, the empty
    list, and a test for it. *)
#[local] Instance listTextMonoid : TextMonoid (list Character) := {
  textAppend := @app Character;
  textUnit := [];
  isUnit := fun text => match text with [] => true | _ :: _ => false end
}.

(** Lists of characters read as input as they are, and back. *)
#[local] Instance listTextLike : TextLike (list Character) Character := {
  toCharacters := fun text => text;
  fromCharacters := fun text => text
}.

(** Lists of characters as fillings, which stand as themselves. *)
#[local] Instance listHoleFilling
  : HoleFilling (list Character) (list Character) := {
  fillingToText := fun filling => filling
}.

(** A one-hole match: the text before the hole, the text after it, which
    ends its filling, and the characters its fold rejects. A record, so
    that none can be passed as another. *)
Record RejectionSetting := MkRejectionSetting {
  (** The text before the hole, read by the schema's literal. *)
  openingText : list Character;
  (** The text after the hole: the hole fold's delimiter. *)
  closingText : list Character;
  (** The characters the hole's fold rejects. *)
  forbiddenCharacters : list Character
}.

(** The setting's schema: the opening text, an empty hole 1, then the
    closing text. *)
Definition expBracketed (setting : RejectionSetting)
  : HExp (list Character) (list Character) :=
  chunk (openingText setting) +> empty 1%N +> chunk (closingText setting).

(** The setting's hole fold: the delimited fold ending at the closing
    text and rejecting the forbidden characters, for every hole.
    [pastDelimiter] is the reason an ended fold's whole reading gives. *)
Definition bracketFold (pastDelimiter : list Character)
    (setting : RejectionSetting) (hole : HoleIndex)
  : FillingFold Character (list Character) :=
  delimitedFold pastDelimiter
    (forbiddenRejection (forbiddenCharacters setting))
    (closingText setting).

(** Whether an outcome is a failure. *)
Definition IsFailed (outcome : Outcome Character) : Prop :=
  match outcome with
  | Failed _ _ => True
  | Partial | Done _ => False
  end.

(** Whether [text] holds a character of [forbidden]. *)
Definition HoldsForbidden (forbidden text : list Character) : Prop :=
  exists character, In character forbidden /\ In character text.

(** ** Forbidden characters *)

(** [memberOf] tests membership. *)
Lemma memberOf_spec (characters : list Character) (character : Character) :
  memberOf characters character = true <-> In character characters.
Proof.
  unfold memberOf. rewrite existsb_exists. split.
  - intros [candidate [inCandidates isSame]].
    destruct (characterEqDec candidate character) as [same | different];
      [subst candidate; exact inCandidates | discriminate].
  - intros inCharacters. exists character. split; [exact inCharacters |].
    destruct (characterEqDec character character) as [_ | different];
      [reflexivity | contradiction different; reflexivity].
Qed.

(** The forbidden-character rejection rejects exactly a text holding a
    forbidden character. *)
Lemma forbiddenRejection_spec (forbidden text : list Character) :
  forbiddenRejection forbidden text <> None <-> HoldsForbidden forbidden text.
Proof.
  unfold forbiddenRejection.
  destruct (find (memberOf forbidden) text) as [found |] eqn:foundIs;
    simpl.
  - apply find_some in foundIs as [inText isMember].
    apply memberOf_spec in isMember.
    split; [intros _; exists found; split; assumption | discriminate].
  - split; [intros notNone; contradiction notNone; reflexivity |].
    intros [character [inForbidden inText]].
    apply (find_none _ _ foundIs) in inText.
    apply not_true_iff_false in inText.
    contradiction inText. apply memberOf_spec, inForbidden.
Qed.

(** A text holds a forbidden character when one of its parts does. *)
Lemma holdsForbidden_app (forbidden first second : list Character) :
  HoldsForbidden forbidden (first ++ second)
  <-> HoldsForbidden forbidden first \/ HoldsForbidden forbidden second.
Proof.
  unfold HoldsForbidden. split.
  - intros [character [inForbidden inBoth]].
    apply in_app_or in inBoth as [inFirst | inSecond];
      [left | right]; exists character; split; assumption.
  - intros [[character [inForbidden inFirst]]
            | [character [inForbidden inSecond]]];
      exists character; split; try assumption; apply in_or_app;
      [left | right]; assumption.
Qed.

(** A prefix of a text with no forbidden character has none. *)
Lemma holdsForbidden_prefix (forbidden shorter longer : list Character) :
  IsPrefix shorter longer -> ~ HoldsForbidden forbidden longer ->
  ~ HoldsForbidden forbidden shorter.
Proof.
  intros [rest isRest] noneInLonger holdsShorter. apply noneInLonger.
  rewrite isRest. apply holdsForbidden_app. left. exact holdsShorter.
Qed.

(** A text that starts with a text holding a forbidden character holds
    one. *)
Lemma holdsForbidden_isPrefix (forbidden shorter longer : list Character) :
  IsPrefix shorter longer -> HoldsForbidden forbidden shorter ->
  HoldsForbidden forbidden longer.
Proof.
  intros [rest isRest] holdsShorter. rewrite isRest.
  apply holdsForbidden_app. left. exact holdsShorter.
Qed.

(** When the text known to be filling holds a forbidden character, so
    does the text read. *)
Lemma holdsForbidden_certain (forbidden closing text : list Character) :
  HoldsForbidden forbidden (certainText closing text) ->
  HoldsForbidden forbidden text.
Proof.
  apply holdsForbidden_isPrefix, certainText_prefix.
Qed.

(** Nothing read, nothing known to be filling holds a forbidden
    character. *)
Lemma notHolds_certain_nil (forbidden closing : list Character) :
  ~ HoldsForbidden forbidden (certainText closing []).
Proof.
  intros holds. apply holdsForbidden_certain in holds.
  destruct holds as [character [_ []]].
Qed.

(** Whether a text holds a forbidden character is decided. *)
Lemma holdsForbidden_decide (forbidden text : list Character) :
  HoldsForbidden forbidden text \/ ~ HoldsForbidden forbidden text.
Proof.
  destruct (forbiddenRejection forbidden text) eqn:rejected.
  - left. apply forbiddenRejection_spec. rewrite rejected. discriminate.
  - right. intros holds. apply forbiddenRejection_spec in holds.
    contradiction.
Qed.

(** A text with a forbidden character holds one with more after it. *)
Lemma holdsForbidden_extend (forbidden first second : list Character) :
  HoldsForbidden forbidden first ->
  HoldsForbidden forbidden (first ++ second).
Proof.
  intros holds. apply holdsForbidden_app. left. exact holds.
Qed.

(** The start of a prefix is a prefix. *)
Lemma isPrefix_app_l (first second text : list Character) :
  IsPrefix (first ++ second) text -> IsPrefix first text.
Proof.
  intros [rest isRest]. exists (second ++ rest). rewrite isRest.
  rewrite <- app_assoc. reflexivity.
Qed.

(** Where a literal starting the pieces' text ends: in the piece
    [piece], after the pieces [earlier], with [wanted] of it in that
    piece, before [rest]. Either no piece comes before, or the literal
    reaches into that piece. *)
Lemma pieces_split (literal : list Character) (pieces : list (list Character)) :
  Forall (fun piece => piece <> []) pieces -> pieces <> [] ->
  IsPrefix literal (concat pieces) ->
  exists (earlier : list (list Character)) (piece : list Character)
         (laterPieces : list (list Character)) (wanted rest : list Character),
    pieces = earlier ++ piece :: laterPieces
    /\ literal = concat earlier ++ wanted
    /\ (earlier = [] \/ wanted <> [])
    /\ piece = wanted ++ rest.
Proof.
  revert literal.
  induction pieces as [| firstPiece laterPieces laterSplit];
    intros literal nonEmpty notNil isPrefix;
    [contradiction notNil; reflexivity |].
  apply Forall_cons_iff in nonEmpty as [firstNotEmpty laterNotEmpty].
  assert (firstPrefix
          : IsPrefix firstPiece (concat (firstPiece :: laterPieces)))
    by (exists (concat laterPieces); reflexivity).
  destruct (Nat.le_gt_cases (length literal) (length firstPiece))
    as [fits | longer].
  - (* The literal ends in the first piece. *)
    destruct (isPrefix_by_length _ _ _ isPrefix firstPrefix fits)
      as [rest restIs].
    exists [], firstPiece, laterPieces, literal, rest.
    split; [reflexivity |]. split; [reflexivity |].
    split; [left; reflexivity | exact restIs].
  - (* The literal goes past the first piece. *)
    destruct (isPrefix_by_length _ _ _ firstPrefix isPrefix
                ltac:(lia)) as [literalRest literalIs].
    assert (restNotNil : literalRest <> []).
    { intros isNil. subst literalRest. rewrite app_nil_r in literalIs.
      subst literal. lia. }
    assert (restPrefix : IsPrefix literalRest (concat laterPieces)).
    { destruct isPrefix as [after afterIs]. exists after.
      rewrite literalIs, <- app_assoc in afterIs.
      apply app_inv_head in afterIs. exact afterIs. }
    assert (laterNotNil : laterPieces <> []).
    { intros isNil. subst laterPieces. destruct restPrefix as [after afterIs].
      apply (f_equal (@length Character)) in afterIs.
      rewrite length_app in afterIs.
      destruct literalRest; [contradiction restNotNil; reflexivity |].
      simpl in afterIs. lia. }
    destruct (laterSplit literalRest laterNotEmpty laterNotNil restPrefix)
      as [earlier [piece [piecesAfter [wanted [rest
           [piecesIs [restIs [someWanted pieceIs]]]]]]]].
    exists (firstPiece :: earlier), piece, piecesAfter, wanted, rest.
    split; [rewrite piecesIs; reflexivity |].
    split; [rewrite literalIs, restIs; cbn [concat]; apply app_assoc |].
    split; [| exact pieceIs].
    right. destruct someWanted as [isNil | notNilWanted];
      [| exact notNilWanted].
    subst earlier. cbn [concat app] in restIs. subst literalRest.
    exact restNotNil.
Qed.

(** Nothing read, no delimiter is read. *)
Lemma delimiterRead_nil (delimiterText : list Character) :
  delimiterRead delimiterText [] = false.
Proof.
  unfold delimiterRead, delimiterSplit.
  destruct delimiterText as [| delimiterHead delimiterRest]; [reflexivity |].
  simpl. destruct (isPrefixOf (delimiterHead :: delimiterRest) []);
    reflexivity.
Qed.

(** A done result's literal, read whole, gives a done result with
    nothing left over. *)
Lemma lit_whole_done (literal : list Character)
    (view : list Character -> HExp (list Character) (list Character)
                              * HExp (list Character) (list Character))
    (expDone : HExp (list Character) (list Character)) :
  resultOutcome (lit literal view (doneResult expDone) literal)
  = Done (Character := Character) [].
Proof.
  pose proof (literalFrom_read view (doneResult expDone) [] literal [])
    as sameDone.
  rewrite app_nil_r in sameDone.
  destruct (sameDone []) as [_ outcomeIs].
  cbn [feedPieces fold_left] in outcomeIs.
  unfold lit. rewrite outcomeIs. reflexivity.
Qed.

(** A done result's literal, read whole, then finished, is done with
    nothing left over. *)
Lemma lit_whole_finish (literal : list Character)
    (view : list Character -> HExp (list Character) (list Character)
                              * HExp (list Character) (list Character))
    (expDone : HExp (list Character) (list Character)) :
  resultOutcome (finish (lit literal view (doneResult expDone) literal))
  = Done (Character := Character) [].
Proof.
  pose proof (literalFrom_read view (doneResult expDone) [] literal [])
    as sameDone.
  rewrite app_nil_r in sameDone.
  destruct (sameDone [[]]) as [_ outcomeIs].
  cbn [feedPieces fold_left] in outcomeIs.
  unfold lit, finish. rewrite outcomeIs. reflexivity.
Qed.

(** The end of input after pieces is one more, empty, piece. *)
Lemma finish_feedPieces
    (incResult : IncResult (list Character) (list Character) Character)
    (pieces : list (list Character)) :
  finish (feedPieces incResult pieces) = feedPieces incResult (pieces ++ [[]]).
Proof.
  unfold finish, feedPieces. rewrite fold_left_app. reflexivity.
Qed.

(** ** The delimited fold, on a prefix of the filling and its delimiter *)

(** Having read the filling and the delimiter, the text known to be
    filling is the filling, when the filling ends at the delimiter's first
    occurrence. *)
Lemma certainText_whole (closing filling : list Character) :
  delimiterSplit closing (filling ++ closing) = (filling, closing) ->
  certainText closing (filling ++ closing) = filling.
Proof.
  intros splitIs. unfold certainText. rewrite splitIs. cbn [fst snd].
  destruct closing as [| closingHead closingRest]; [| reflexivity].
  (* With the empty delimiter, nothing is held back. *)
  rewrite app_nil_r. unfold dropEnd, heldBack. simpl.
  rewrite Nat.sub_0_r. apply firstn_all.
Qed.

(** Having read the filling and the delimiter, the delimiter is read,
    unless it is empty, when the filling ends at its first occurrence. *)
Lemma delimiterRead_whole (closing filling : list Character) :
  delimiterSplit closing (filling ++ closing) = (filling, closing) ->
  delimiterRead closing (filling ++ closing) = false -> closing = [].
Proof.
  intros splitIs notRead. unfold delimiterRead in notRead.
  rewrite splitIs in notRead. cbn [snd] in notRead.
  destruct closing; [reflexivity | discriminate].
Qed.

(** With a non-empty delimiter, the split at it is [breakOn]'s. *)
Lemma delimiterSplit_nonempty (delimiterText textSoFar : list Character) :
  delimiterText <> [] ->
  delimiterSplit delimiterText textSoFar = breakOn delimiterText textSoFar.
Proof.
  intros notNil. destruct delimiterText; [contradiction | reflexivity].
Qed.

(** A read delimiter is not empty, and is found in the text read. *)
Lemma delimiterRead_true (delimiterText textSoFar : list Character) :
  delimiterRead delimiterText textSoFar = true ->
  delimiterText <> [] /\ snd (breakOn delimiterText textSoFar) <> [].
Proof.
  unfold delimiterRead, delimiterSplit.
  destruct delimiterText as [| delimiterHead delimiterRest];
    [discriminate |].
  destruct (snd (breakOn (delimiterHead :: delimiterRest) textSoFar));
    [discriminate |].
  intros _. split; discriminate.
Qed.

Section ScanLemmas.
Context (pastDelimiter forbidden closing filling : list Character).

(** No forbidden character occurs in the delimiter. *)
Hypothesis closingAllowed : ~ HoldsForbidden forbidden closing.
(** The filling ends at the first occurrence of the delimiter. *)
Hypothesis endsAtClosing :
  delimiterSplit closing (filling ++ closing) = (filling, closing).

(** The fold, having read [textSoFar]. *)
Let foldAfter (textSoFar : list Character)
  : FillingFold Character (list Character) :=
  readFrom pastDelimiter (forbiddenRejection forbidden) closing textSoFar.

(** Before the delimiter is read, nothing is found at it. *)
Lemma delimiterRead_false_split (textSoFar : list Character) :
  delimiterRead closing textSoFar = false ->
  snd (delimiterSplit closing textSoFar) = [].
Proof.
  unfold delimiterRead, delimiterSplit.
  destruct closing as [| closingHead closingRest]; [reflexivity |].
  destruct (snd (breakOn (closingHead :: closingRest) textSoFar));
    [reflexivity | discriminate].
Qed.

(** Before the delimiter is read, the text known to be filling holds a
    forbidden character exactly when the text read does: what is held
    back starts the delimiter, which holds none. *)
Lemma certainText_holds (textSoFar : list Character) :
  delimiterRead closing textSoFar = false ->
  HoldsForbidden forbidden (certainText closing textSoFar)
  <-> HoldsForbidden forbidden textSoFar.
Proof.
  intros notRead. unfold certainText.
  rewrite (delimiterRead_false_split _ notRead).
  set (heldCount := heldBack closing textSoFar).
  assert (heldStarts : IsPrefix (takeEnd heldCount textSoFar) closing).
  { apply isPrefixOf_spec. apply heldBackFrom_prefix. }
  assert (heldAllowed : ~ HoldsForbidden forbidden
                            (takeEnd heldCount textSoFar))
    by exact (holdsForbidden_prefix _ _ _ heldStarts closingAllowed).
  assert (joinIs : textSoFar = dropEnd heldCount textSoFar
                               ++ takeEnd heldCount textSoFar)
    by (symmetry; apply firstn_skipn).
  split; intros holds.
  - rewrite joinIs. apply holdsForbidden_app. left. exact holds.
  - rewrite joinIs in holds. apply holdsForbidden_app in holds
      as [inKept | inHeld]; [exact inKept | contradiction].
Qed.

(** The delimiter is read only once all of the filling and the
    delimiter are. *)
Lemma delimiterRead_only_at_end (textSoFar : list Character) :
  IsPrefix textSoFar (filling ++ closing) ->
  delimiterRead closing textSoFar = true ->
  textSoFar = filling ++ closing.
Proof.
  intros [afterText isAfter] isRead.
  destruct (delimiterRead_true _ _ isRead) as [closingNotNil fromNotNil].
  pose proof (breakOn_extend closing textSoFar afterText fromNotNil)
    as extended.
  pose proof endsAtClosing as splitIs.
  rewrite (delimiterSplit_nonempty _ _ closingNotNil) in splitIs.
  rewrite <- isAfter, splitIs in extended.
  pose proof (f_equal fst extended) as fillingIs.
  pose proof (f_equal snd extended) as closingIsFrom.
  simpl in fillingIs, closingIsFrom.
  destruct (breakOn_from closing textSoFar)
    as [isNil | [fromAfter fromAfterIs]]; [contradiction |].
  rewrite fromAfterIs, <- app_assoc in closingIsFrom.
  assert (restNil : fromAfter ++ afterText = []).
  { apply (f_equal (@length Character)) in closingIsFrom.
    rewrite length_app in closingIsFrom.
    destruct (fromAfter ++ afterText); [reflexivity | simpl in *; lia]. }
  apply app_eq_nil in restNil as [fromAfterNil _]. subst fromAfter.
  pose proof (breakOn_join closing textSoFar) as joinIs.
  rewrite fromAfterIs, app_nil_r, <- fillingIs in joinIs.
  exact joinIs.
Qed.

(** The fold's rejection, having read [textSoFar]: that of the text
    known to be filling. *)
Lemma foldAfter_rejected (textSoFar : list Character) :
  fillingRejected (foldAfter textSoFar)
  = forbiddenRejection forbidden (certainText closing textSoFar).
Proof.
  unfold foldAfter. simpl.
  destruct (forbiddenRejection forbidden (certainText closing textSoFar));
    [reflexivity |].
  destruct (delimiterRead closing textSoFar); reflexivity.
Qed.

(** The fold's end, having read [textSoFar]: once the delimiter is read,
    and with no rejection, the text before the delimiter, handing back
    the rest. *)
Lemma foldAfter_ended (textSoFar : list Character) :
  fillingEnded (foldAfter textSoFar)
  = match forbiddenRejection forbidden (certainText closing textSoFar) with
    | Some _ => None
    | None =>
        if delimiterRead closing textSoFar
        then Some (fst (delimiterSplit closing textSoFar),
                   snd (delimiterSplit closing textSoFar))
        else None
    end.
Proof.
  unfold foldAfter. simpl.
  destruct (forbiddenRejection forbidden (certainText closing textSoFar));
    [reflexivity |].
  destruct (delimiterRead closing textSoFar); [| reflexivity].
  simpl. unfold concatReversed. simpl. rewrite app_nil_r. reflexivity.
Qed.

(** On a prefix [textSoFar] of the filling and the delimiter, the text
    known to be filling holds a forbidden character exactly when the text
    read does, whether the delimiter is read or not. *)
Lemma certainText_holds_prefix (textSoFar : list Character) :
  IsPrefix textSoFar (filling ++ closing) ->
  HoldsForbidden forbidden (certainText closing textSoFar)
  <-> HoldsForbidden forbidden textSoFar.
Proof.
  intros isPrefix.
  destruct (delimiterRead closing textSoFar) eqn:isRead;
    [| exact (certainText_holds _ isRead)].
  pose proof (delimiterRead_only_at_end _ isPrefix isRead) as textIs.
  destruct (delimiterRead_before closing textSoFar isRead)
    as [_ [_ certainIs]].
  rewrite certainIs, textIs, endsAtClosing. simpl.
  rewrite holdsForbidden_app.
  split; [intros holds; left; exact holds |].
  intros [holds | inClosing]; [exact holds | contradiction].
Qed.

(** With no forbidden character in the text known to be filling, the
    fold's rejection finds none. *)
Lemma forbiddenRejection_none (textSoFar : list Character) :
  ~ HoldsForbidden forbidden (certainText closing textSoFar) ->
  forbiddenRejection forbidden (certainText closing textSoFar) = None.
Proof.
  intros notHolds.
  destruct (forbiddenRejection forbidden (certainText closing textSoFar))
    eqn:rejected; [| reflexivity].
  exfalso. apply notHolds, forbiddenRejection_spec.
  rewrite rejected. discriminate.
Qed.

(** Having read [textSoFar], whose text known to be filling holds a
    forbidden character, the fold has rejected. *)
Lemma foldAfter_holds (textSoFar : list Character) :
  HoldsForbidden forbidden (certainText closing textSoFar) ->
  exists reason, fillingRejected (foldAfter textSoFar) = Some reason.
Proof.
  intros holds. apply forbiddenRejection_spec in holds.
  rewrite foldAfter_rejected.
  destruct (forbiddenRejection forbidden (certainText closing textSoFar))
    as [reason |]; [exists reason; reflexivity |].
  contradiction holds. reflexivity.
Qed.

(** Having read a prefix [textSoFar] of the filling and the delimiter
    whose text known to be filling holds no forbidden character, the fold
    has not rejected; it has ended with the filling, handing back the
    delimiter, once the delimiter is read, and not before. *)
Lemma foldAfter_allowed (textSoFar : list Character) :
  IsPrefix textSoFar (filling ++ closing) ->
  ~ HoldsForbidden forbidden (certainText closing textSoFar) ->
  fillingRejected (foldAfter textSoFar) = None
  /\ (delimiterRead closing textSoFar = true ->
      textSoFar = filling ++ closing
      /\ fillingEnded (foldAfter textSoFar) = Some (filling, closing))
  /\ (delimiterRead closing textSoFar = false ->
      fillingEnded (foldAfter textSoFar) = None).
Proof.
  intros isPrefix notHolds.
  rewrite foldAfter_rejected, foldAfter_ended,
    (forbiddenRejection_none _ notHolds).
  split; [reflexivity |]. split.
  - intros isRead. rewrite isRead.
    pose proof (delimiterRead_only_at_end _ isPrefix isRead) as textIs.
    split; [exact textIs |]. rewrite textIs, endsAtClosing. reflexivity.
  - intros notRead. rewrite notRead. reflexivity.
Qed.

(** Having read [textSoFar] before the delimiter, with no forbidden
    character in the text known to be filling, the fold reads on: more
    text appends to the text read. *)
Lemma foldAfter_more (textSoFar moreText : list Character) :
  ~ HoldsForbidden forbidden (certainText closing textSoFar) ->
  delimiterRead closing textSoFar = false ->
  foldMore (foldAfter textSoFar) moreText = foldAfter (textSoFar ++ moreText).
Proof.
  intros notHolds notRead. unfold foldAfter. rewrite readFrom_more.
  rewrite (forbiddenRejection_none _ notHolds), notRead. reflexivity.
Qed.

(** Having read [textSoFar] before the delimiter, with no forbidden
    character in the text known to be filling, the fold's reading is the
    text read. *)
Lemma foldAfter_soFar (textSoFar : list Character) :
  ~ HoldsForbidden forbidden (certainText closing textSoFar) ->
  delimiterRead closing textSoFar = false ->
  fillingSoFar (foldAfter textSoFar) = inr textSoFar.
Proof.
  intros notHolds notRead. unfold foldAfter. simpl.
  rewrite (forbiddenRejection_none _ notHolds), notRead. reflexivity.
Qed.

(** ** Scanning the hole *)

(** The hole read, its views while it is read, and the match after its
    filling: the library's [scan] arguments. *)
Context (hole : HoleIndex)
  (viewsOf : list Character + list Character
             -> HExp (list Character) (list Character)
                * HExp (list Character) (list Character))
  (onFilling : list Character -> list Character
               -> IncResult (list Character) (list Character) Character).

(** The match after the filling, given the filling and the delimiter
    handed back, has not failed. *)
Hypothesis afterFillingNotFailed :
  ~ IsFailed (resultOutcome (onFilling filling closing)).
(** The match after any filling, given the delimiter handed back, does
    not fail at the end of input. *)
Hypothesis afterFillingFinishes :
  forall parsed : list Character,
    ~ IsFailed (resultOutcome (finish (onFilling parsed closing))).

(** The hole's scan, from the fold [foldNow] having read [textRead], on
    [inputText]. *)
Let scanOn (foldNow : FillingFold Character (list Character))
    (textRead inputText : list Character)
  : IncResult (list Character) (list Character) Character :=
  scanFrom hole viewsOf onFilling (MkHoleProgress foldNow textRead) inputText.

(** A scan whose fold rejects on the input has failed, whatever pieces
    follow. *)
Lemma scanOn_rejected (foldNow : FillingFold Character (list Character))
    (textRead inputText reason : list Character)
    (pieces : list (list Character)) :
  fillingRejected (foldMore foldNow inputText) = Some reason ->
  IsFailed (resultOutcome (feedPieces (scanOn foldNow textRead inputText)
                             pieces)).
Proof.
  intros rejected.
  destruct pieces as [| firstPiece laterPieces].
  - unfold scanOn. simpl. rewrite rejected. exact I.
  - assert (firstIs :
              feed (scanOn foldNow textRead inputText) firstPiece
              = failedResult (viewsOf (inl reason)) (textRead ++ inputText)
                  (HoleRejected hole reason)).
    { unfold feed, scanOn. simpl. rewrite rejected. reflexivity. }
    unfold feedPieces. cbn [fold_left]. rewrite firstIs.
    fold (feedPieces (failedResult (viewsOf (inl reason))
                        (textRead ++ inputText) (HoleRejected hole reason))
            laterPieces).
    rewrite feedPieces_failed. exact I.
Qed.

(** A scan whose fold ends on the input goes on as the match after the
    filling. *)
Lemma scanOn_ended (foldNow : FillingFold Character (list Character))
    (textRead inputText parsed handedBack : list Character) :
  fillingRejected (foldMore foldNow inputText) = None ->
  fillingEnded (foldMore foldNow inputText) = Some (parsed, handedBack) ->
  resultOutcome (scanOn foldNow textRead inputText)
  = resultOutcome (onFilling parsed handedBack).
Proof.
  intros notRejected ended. unfold scanOn. simpl.
  rewrite notRejected, ended. reflexivity.
Qed.

(** A scan whose fold reads on is partial, and the next non-empty input
    goes on from the fold having read the input. *)
Lemma scanOn_reading (foldNow : FillingFold Character (list Character))
    (textRead inputText : list Character) :
  fillingRejected (foldMore foldNow inputText) = None ->
  fillingEnded (foldMore foldNow inputText) = None ->
  resultOutcome (scanOn foldNow textRead inputText) = Partial
  /\ (forall moreInput : list Character, moreInput <> [] ->
        resultMore (scanOn foldNow textRead inputText) moreInput
        = scanOn (foldMore foldNow inputText) (textRead ++ inputText)
            moreInput).
Proof.
  intros notRejected notEnded. unfold scanOn.
  split; [simpl; rewrite notRejected, notEnded; reflexivity |].
  intros [| moreHead moreRest] moreNotEmpty;
    [contradiction moreNotEmpty; reflexivity |].
  simpl. rewrite notRejected, notEnded. reflexivity.
Qed.

(** A scan whose fold ends on the input finishes as the match after the
    filling. *)
Lemma scanOn_ended_finish (foldNow : FillingFold Character (list Character))
    (textRead inputText parsed handedBack : list Character) :
  fillingRejected (foldMore foldNow inputText) = None ->
  fillingEnded (foldMore foldNow inputText) = Some (parsed, handedBack) ->
  resultOutcome (finish (scanOn foldNow textRead inputText))
  = resultOutcome (finish (onFilling parsed handedBack)).
Proof.
  intros notRejected ended. unfold finish, feed, scanOn. simpl.
  rewrite notRejected, ended. reflexivity.
Qed.

(** A scan whose fold reads on, its reading [parsed], ends its filling
    at the end of input: it finishes as the match after [parsed], with
    nothing handed back. *)
Lemma scanOn_reading_finish
    (foldNow : FillingFold Character (list Character))
    (textRead inputText parsed : list Character) :
  fillingRejected (foldMore foldNow inputText) = None ->
  fillingEnded (foldMore foldNow inputText) = None ->
  fillingSoFar (foldMore foldNow inputText) = inr parsed ->
  resultOutcome (finish (scanOn foldNow textRead inputText))
  = resultOutcome (finish (onFilling parsed [])).
Proof.
  intros notRejected notEnded readingIs. unfold finish, feed, scanOn.
  simpl. rewrite notRejected, notEnded, readingIs. reflexivity.
Qed.

(** One step of the hole's scan, from the fold having read [textSoFar]
    (no forbidden character known to be filling, the delimiter not read),
    on [inputText], within the filling and the delimiter: failed for good
    if the text known to be filling then holds a forbidden character;
    otherwise the match after the filling once the delimiter is read,
    which hasn't failed; otherwise partial, going on from the fold having
    read the input. *)
Lemma scan_step (textSoFar inputText textRead : list Character) :
  ~ HoldsForbidden forbidden (certainText closing textSoFar) ->
  delimiterRead closing textSoFar = false ->
  IsPrefix (textSoFar ++ inputText) (filling ++ closing) ->
  (HoldsForbidden forbidden (certainText closing (textSoFar ++ inputText)) ->
   forall pieces : list (list Character),
     IsFailed (resultOutcome
                 (feedPieces (scanOn (foldAfter textSoFar) textRead inputText)
                    pieces)))
  /\ (~ HoldsForbidden forbidden (certainText closing (textSoFar ++ inputText))
      -> delimiterRead closing (textSoFar ++ inputText) = true ->
      textSoFar ++ inputText = filling ++ closing
      /\ ~ IsFailed (resultOutcome
                       (scanOn (foldAfter textSoFar) textRead inputText)))
  /\ (~ HoldsForbidden forbidden (certainText closing (textSoFar ++ inputText))
      -> delimiterRead closing (textSoFar ++ inputText) = false ->
      resultOutcome (scanOn (foldAfter textSoFar) textRead inputText)
      = Partial
      /\ forall moreInput : list Character, moreInput <> [] ->
           resultMore (scanOn (foldAfter textSoFar) textRead inputText)
             moreInput
           = scanOn (foldAfter (textSoFar ++ inputText))
               (textRead ++ inputText) moreInput).
Proof.
  intros notHolds notRead readPrefix.
  pose proof (foldAfter_more textSoFar inputText notHolds notRead) as moreIs.
  split; [| split].
  - intros holds pieces.
    destruct (foldAfter_holds _ holds) as [reason rejected].
    apply (scanOn_rejected _ _ _ reason). rewrite moreIs. exact rejected.
  - intros notHoldsNow isRead.
    destruct (foldAfter_allowed _ readPrefix notHoldsNow)
      as [notRejected [whenRead _]].
    destruct (whenRead isRead) as [textIs ended].
    split; [exact textIs |].
    rewrite (scanOn_ended _ _ _ filling closing);
      [exact afterFillingNotFailed | rewrite moreIs; exact notRejected
      | rewrite moreIs; exact ended].
  - intros notHoldsNow notReadNow.
    destruct (foldAfter_allowed _ readPrefix notHoldsNow)
      as [notRejected [_ whenNotRead]].
    destruct (scanOn_reading (foldAfter textSoFar) textRead inputText)
      as [partialIs moreStep];
      [rewrite moreIs; exact notRejected
      | rewrite moreIs; exact (whenNotRead notReadNow) |].
    split; [exact partialIs |].
    intros moreInput moreNotEmpty.
    rewrite (moreStep moreInput moreNotEmpty), moreIs. reflexivity.
Qed.

(** The scan of the hole, from the fold having read [textSoFar] (no
    forbidden character known to be filling, the delimiter not read), on
    [inputText] and then the non-empty [pieces], all within the filling
    and the delimiter: it has failed exactly when the text known to be
    filling holds a forbidden character. *)
Lemma scan_pieces (pieces : list (list Character)) :
  forall textSoFar inputText textRead : list Character,
  ~ HoldsForbidden forbidden (certainText closing textSoFar) ->
  delimiterRead closing textSoFar = false ->
  Forall (fun piece => piece <> []) pieces ->
  IsPrefix (textSoFar ++ inputText ++ concat pieces) (filling ++ closing) ->
  IsFailed (resultOutcome
              (feedPieces (scanOn (foldAfter textSoFar) textRead inputText)
                 pieces))
  <-> HoldsForbidden forbidden
        (certainText closing (textSoFar ++ inputText ++ concat pieces)).
Proof.
  induction pieces as [| nextPiece laterPieces laterIff];
    intros textSoFar inputText textRead notHolds notRead nonEmpty isPrefix;
    assert (readPrefix : IsPrefix (textSoFar ++ inputText)
                           (filling ++ closing))
      by (eapply isPrefix_app_l; rewrite <- app_assoc; exact isPrefix);
    destruct (scan_step textSoFar inputText textRead notHolds notRead
                readPrefix) as [whenHolds [whenRead whenReading]];
    destruct (holdsForbidden_decide forbidden
                (certainText closing (textSoFar ++ inputText)))
      as [holds | notHoldsNow];
    (* With a forbidden character known to be filling, both sides hold:
       the text known to be filling only grows. *)
    try (split; intros _;
         [rewrite app_assoc; eapply holdsForbidden_isPrefix;
          [apply certainText_extends | exact holds]
         | apply whenHolds; exact holds]).
  - (* No pieces: the result is the scan's, which hasn't failed. *)
    cbn [concat feedPieces fold_left]. rewrite app_nil_r.
    split; [| intros holdsNow; contradiction].
    destruct (delimiterRead closing (textSoFar ++ inputText)) eqn:isRead.
    + destruct (whenRead notHoldsNow eq_refl) as [_ notFailed].
      intros failed. contradiction.
    + destruct (whenReading notHoldsNow eq_refl) as [partialIs _].
      rewrite partialIs. intros failed. destruct failed.
  - apply Forall_cons_iff in nonEmpty as [nextNotEmpty laterNotEmpty].
    destruct (delimiterRead closing (textSoFar ++ inputText)) eqn:isRead.
    + (* The delimiter is read: no input can follow. *)
      destruct (whenRead notHoldsNow eq_refl) as [textIs _].
      exfalso. apply nextNotEmpty.
      destruct isPrefix as [rest isRest].
      rewrite app_assoc, textIs in isRest. cbn [concat] in isRest.
      apply (f_equal (@length Character)) in isRest.
      rewrite !length_app in isRest.
      destruct nextPiece; [reflexivity | simpl in isRest; lia].
    + (* Still reading: the next piece goes on from the input read. *)
      destruct (whenReading notHoldsNow eq_refl) as [_ moreStep].
      unfold feedPieces. cbn [fold_left]. unfold feed at 2.
      rewrite (moreStep nextPiece nextNotEmpty).
      fold (feedPieces (scanOn (foldAfter (textSoFar ++ inputText))
                          (textRead ++ inputText) nextPiece) laterPieces).
      rewrite laterIff; [| exact notHoldsNow | exact isRead
                         | exact laterNotEmpty |].
      * cbn [concat]. rewrite <- !app_assoc. reflexivity.
      * cbn [concat] in isPrefix. rewrite <- !app_assoc. exact isPrefix.
Qed.

(** The scan of the hole, from the fold having read [textSoFar] (no
    forbidden character known to be filling, the delimiter not read), on
    [inputText] and then the non-empty [pieces], which together are the
    rest of the filling and the delimiter: at the end of input it has
    failed exactly when the filling holds a forbidden character. *)
Lemma scan_pieces_finish (pieces : list (list Character)) :
  forall textSoFar inputText textRead : list Character,
  ~ HoldsForbidden forbidden (certainText closing textSoFar) ->
  delimiterRead closing textSoFar = false ->
  Forall (fun piece => piece <> []) pieces ->
  textSoFar ++ inputText ++ concat pieces = filling ++ closing ->
  IsFailed (resultOutcome
              (finish (feedPieces
                         (scanOn (foldAfter textSoFar) textRead inputText)
                         pieces)))
  <-> HoldsForbidden forbidden filling.
Proof.
  induction pieces as [| nextPiece laterPieces laterIff];
    intros textSoFar inputText textRead notHolds notRead nonEmpty wholeIs;
    assert (readPrefix : IsPrefix (textSoFar ++ inputText)
                           (filling ++ closing))
      by (rewrite <- wholeIs, app_assoc; eexists; reflexivity);
    destruct (scan_step textSoFar inputText textRead notHolds notRead
                readPrefix) as [whenHolds [whenRead whenReading]];
    pose proof (foldAfter_more textSoFar inputText notHolds notRead)
      as moreIs;
    destruct (holdsForbidden_decide forbidden
                (certainText closing (textSoFar ++ inputText)))
      as [holds | notHoldsNow];
    (* With a forbidden character known to be filling, both sides hold:
       at the end, the text known to be filling is the filling. *)
    try (split; intros _;
         [rewrite <- (certainText_whole _ _ endsAtClosing), <- wholeIs,
            app_assoc;
          eapply holdsForbidden_isPrefix;
          [apply certainText_extends | exact holds]
         | rewrite finish_feedPieces; apply whenHolds; exact holds]).
  - (* No pieces: the text read is the filling and the delimiter, so the
       text known to be filling is the filling, which holds no forbidden
       character; the scan finishes without failing. *)
    cbn [concat] in wholeIs. rewrite app_nil_r in wholeIs.
    assert (notHoldsFilling : ~ HoldsForbidden forbidden filling)
      by (rewrite <- (certainText_whole _ _ endsAtClosing), <- wholeIs;
          exact notHoldsNow).
    split; [| intros holdsNow; contradiction].
    cbn [feedPieces fold_left].
    destruct (delimiterRead closing (textSoFar ++ inputText)) eqn:isRead.
    + (* The delimiter is read: the fold ends with the filling. *)
      destruct (foldAfter_allowed _ readPrefix notHoldsNow)
        as [notRejected [ended _]].
      destruct (ended isRead) as [_ endedIs].
      rewrite (scanOn_ended_finish _ _ _ filling closing);
        [intros failed; contradiction (afterFillingFinishes filling)
        | rewrite moreIs; exact notRejected
        | rewrite moreIs; exact endedIs].
    + (* The delimiter is not read, so it is empty: the fold reads on, and
         the end of input ends the filling there. *)
      destruct (foldAfter_allowed _ readPrefix notHoldsNow)
        as [notRejected [_ notEnded]].
      assert (closingNil : closing = []).
      { apply (delimiterRead_whole _ filling endsAtClosing).
        rewrite <- wholeIs. exact isRead. }
      rewrite (scanOn_reading_finish _ _ _ (textSoFar ++ inputText));
        [| rewrite moreIs; exact notRejected
        | rewrite moreIs; exact (notEnded isRead)
        | rewrite moreIs; exact (foldAfter_soFar _ notHoldsNow isRead)].
      pose proof (afterFillingFinishes (textSoFar ++ inputText))
        as finishes.
      rewrite closingNil in finishes. intros failed. contradiction.
  - apply Forall_cons_iff in nonEmpty as [nextNotEmpty laterNotEmpty].
    destruct (delimiterRead closing (textSoFar ++ inputText)) eqn:isRead.
    + (* The delimiter is read: no input can follow. *)
      destruct (whenRead notHoldsNow eq_refl) as [textIs _].
      exfalso. apply nextNotEmpty.
      rewrite app_assoc, textIs in wholeIs. cbn [concat] in wholeIs.
      apply (f_equal (@length Character)) in wholeIs.
      rewrite !length_app in wholeIs.
      destruct nextPiece; [reflexivity | simpl in wholeIs; lia].
    + (* Still reading: the next piece goes on from the input read. *)
      destruct (whenReading notHoldsNow eq_refl) as [_ moreStep].
      unfold feedPieces. cbn [fold_left]. unfold feed at 2.
      rewrite (moreStep nextPiece nextNotEmpty).
      fold (feedPieces (scanOn (foldAfter (textSoFar ++ inputText))
                          (textRead ++ inputText) nextPiece) laterPieces).
      apply laterIff; [exact notHoldsNow | exact isRead | exact laterNotEmpty
                      |].
      cbn [concat] in wholeIs. rewrite <- !app_assoc. exact wholeIs.
Qed.

(** ** The opening text, then the hole *)

(** The opening text, read by the schema's literal, with its views. *)
Context (opening : list Character)
  (openingView : list Character -> HExp (list Character) (list Character)
                                   * HExp (list Character) (list Character)).

(** The opening literal, then the hole's scan, fed the first pieces
    [earlier] of an input of the opening text, the filling and the
    delimiter: failed exactly when the text known to be filling, of the
    text read past the opening text, holds a forbidden character. *)
Lemma open_then_scan (earlier later : list (list Character)) :
  Forall (fun piece => piece <> []) (earlier ++ later) ->
  concat (earlier ++ later) = opening ++ filling ++ closing ->
  IsFailed (resultOutcome
              (matchPieces
                 (lit opening openingView
                    (fun restInput => scanOn (foldAfter []) [] restInput))
                 earlier))
  <-> HoldsForbidden forbidden
        (certainText closing (skipn (length opening) (concat earlier))).
Proof.
  intros nonEmpty concatIs.
  apply Forall_app in nonEmpty as [earlierNonEmpty _].
  assert (earlierPrefix : IsPrefix (concat earlier)
                            (opening ++ filling ++ closing))
    by (exists (concat later); rewrite <- concatIs, concat_app; reflexivity).
  assert (openingPrefix : IsPrefix opening (opening ++ filling ++ closing))
    by (exists (filling ++ closing); reflexivity).
  destruct (Nat.lt_ge_cases (length (concat earlier)) (length opening))
    as [inside | past].
  - (* The pieces end inside the opening text: partial, and nothing past
       it is read. *)
    destruct (isPrefix_by_length _ _ _ earlierPrefix openingPrefix
                (Nat.lt_le_incl _ _ inside)) as [wanted openingIs].
    assert (wantedNotNil : wanted <> []).
    { intros isNil. subst wanted. rewrite app_nil_r in openingIs.
      subst opening. lia. }
    destruct (lit_pieces_partial openingView
                (fun restInput => scanOn (foldAfter []) [] restInput)
                opening wanted earlier earlierNonEmpty openingIs
                wantedNotNil) as [_ [partialIs _]].
    rewrite partialIs. split; [intros failed; destruct failed |].
    intros holds. apply holdsForbidden_certain in holds.
    destruct holds as [character [_ inSkipped]].
    rewrite skipn_all2 in inSkipped by lia. destruct inSkipped.
  - (* The opening text is read: the scan goes on with the rest. *)
    destruct (isPrefix_by_length _ _ _ openingPrefix earlierPrefix past)
      as [afterOpening earlierIs].
    assert (skippedIs : skipn (length opening) (concat earlier)
                        = afterOpening)
      by (rewrite earlierIs, skipn_app, skipn_all, Nat.sub_diag; reflexivity).
    rewrite skippedIs.
    assert (afterPrefix : IsPrefix afterOpening (filling ++ closing)).
    { destruct earlierPrefix as [after afterIs]. exists after.
      rewrite earlierIs, <- app_assoc in afterIs.
      apply app_inv_head in afterIs. exact afterIs. }
    destruct earlier as [| firstPiece laterEarlier].
    + (* No pieces, so no opening text: the scan starts on nothing. *)
      cbn [concat] in earlierIs.
      destruct opening as [| openingHead openingRest];
        [| discriminate earlierIs].
      cbn [app] in earlierIs. subst afterOpening.
      pose proof (literalFrom_read openingView
                    (fun restInput => scanOn (foldAfter []) [] restInput)
                    [] [] []) as sameScan.
      destruct (sameScan []) as [_ outcomeIs].
      cbn [feedPieces fold_left app] in outcomeIs.
      cbn [matchPieces]. unfold lit. rewrite outcomeIs.
      pose proof (scan_pieces [] [] [] [] (notHolds_certain_nil _ _)
                    (delimiterRead_nil closing) ltac:(constructor)
                    ltac:(exists (filling ++ closing); reflexivity))
        as scanIff.
      cbn [feedPieces fold_left concat app] in scanIff. exact scanIff.
    + destruct (pieces_split opening (firstPiece :: laterEarlier)
                  earlierNonEmpty ltac:(discriminate)
                  ltac:(exists afterOpening; exact earlierIs))
        as [beforePieces [piece [piecesAfter [wanted [rest
             [piecesIs [openingIs [someWanted pieceIs]]]]]]]].
      rewrite piecesIs in earlierNonEmpty, earlierIs |- *.
      apply Forall_app in earlierNonEmpty
        as [beforeNonEmpty pieceAndAfterNonEmpty].
      apply Forall_cons_iff in pieceAndAfterNonEmpty as [_ afterNonEmpty].
      (* The text past the opening is the rest of its last piece, then
         the pieces after. *)
      assert (afterIs : afterOpening = rest ++ concat piecesAfter).
      { rewrite concat_app in earlierIs. cbn [concat] in earlierIs.
        rewrite pieceIs, openingIs in earlierIs.
        rewrite <- !app_assoc in earlierIs.
        apply app_inv_head, app_inv_head in earlierIs.
        symmetry. exact earlierIs. }
      pose proof (lit_pieces_read openingView
                    (fun restInput => scanOn (foldAfter []) [] restInput)
                    opening wanted piece rest beforePieces piecesAfter
                    beforeNonEmpty
                    openingIs someWanted pieceIs) as sameScan.
      destruct (sameScan []) as [_ outcomeIs].
      cbn [feedPieces fold_left] in outcomeIs. rewrite outcomeIs.
      rewrite afterIs.
      apply (scan_pieces piecesAfter [] rest []);
        [apply notHolds_certain_nil | apply delimiterRead_nil
        | exact afterNonEmpty | rewrite <- afterIs; exact afterPrefix].
Qed.

(** The opening literal, then the hole's scan, fed all the pieces of an
    input of the opening text, the filling and the delimiter: failed at
    the end of input exactly when the filling holds a forbidden
    character. *)
Lemma open_then_finish (pieces : list (list Character)) :
  Forall (fun piece => piece <> []) pieces ->
  concat pieces = opening ++ filling ++ closing ->
  IsFailed (resultOutcome
              (finish (matchPieces
                         (lit opening openingView
                            (fun restInput =>
                               scanOn (foldAfter []) [] restInput))
                         pieces)))
  <-> HoldsForbidden forbidden filling.
Proof.
  intros nonEmpty concatIs.
  destruct pieces as [| firstPiece laterPieces].
  - (* No pieces, so no input: the scan starts on nothing, and ends. *)
    cbn [concat] in concatIs. symmetry in concatIs.
    apply app_eq_nil in concatIs as [openingNil wholeNil].
    cbn [matchPieces]. rewrite openingNil.
    pose proof (literalFrom_read openingView
                  (fun restInput => scanOn (foldAfter []) [] restInput)
                  [] [] []) as sameScan.
    destruct (sameScan [[]]) as [_ outcomeIs].
    cbn [feedPieces fold_left app] in outcomeIs.
    unfold lit, finish. rewrite outcomeIs.
    pose proof (scan_pieces_finish [] [] [] [] (notHolds_certain_nil _ _)
                  (delimiterRead_nil closing) ltac:(constructor)
                  ltac:(rewrite wholeNil; reflexivity)) as scanIff.
    cbn [feedPieces fold_left] in scanIff. exact scanIff.
  - destruct (pieces_split opening (firstPiece :: laterPieces)
                nonEmpty ltac:(discriminate)
                ltac:(exists (filling ++ closing); exact concatIs))
      as [beforePieces [piece [piecesAfter [wanted [rest
           [piecesIs [openingIs [someWanted pieceIs]]]]]]]].
    rewrite piecesIs in nonEmpty, concatIs |- *.
    apply Forall_app in nonEmpty as [beforeNonEmpty pieceAndAfterNonEmpty].
    apply Forall_cons_iff in pieceAndAfterNonEmpty as [_ afterNonEmpty].
    (* The text past the opening is the rest of its last piece, then the
       pieces after. *)
    assert (afterIs : rest ++ concat piecesAfter = filling ++ closing).
    { rewrite concat_app in concatIs. cbn [concat] in concatIs.
      rewrite pieceIs, openingIs in concatIs.
      rewrite <- !app_assoc in concatIs.
      apply app_inv_head, app_inv_head in concatIs. exact concatIs. }
    pose proof (lit_pieces_read openingView
                  (fun restInput => scanOn (foldAfter []) [] restInput)
                  opening wanted piece rest beforePieces piecesAfter
                  beforeNonEmpty openingIs someWanted pieceIs) as sameScan.
    destruct (sameScan [[]]) as [_ outcomeIs].
    change (finish ?incResult) with (feedPieces incResult [[]]).
    rewrite outcomeIs.
    change (feedPieces (feedPieces ?incResult ?fed) [[]])
      with (finish (feedPieces incResult fed)).
    cbv beta.
    apply (scan_pieces_finish piecesAfter [] rest []);
      [apply notHolds_certain_nil | apply delimiterRead_nil
      | exact afterNonEmpty | exact afterIs].
Qed.

End ScanLemmas.

(** ** A rejection fails the match on its step *)

(** Fed any first pieces of the input, the match of the setting's schema
    has failed exactly when what they hold past the opening text has a
    forbidden character. The input is the opening text, a filling and
    the closing text, cut into non-empty pieces; no forbidden character
    occurs in the closing text, and the filling ends at the closing
    text's first occurrence. *)
Theorem rejects_on_step (setting : RejectionSetting)
    (pastDelimiter filling : list Character)
    (earlierPieces laterPieces : list (list Character)) :
  ~ HoldsForbidden (forbiddenCharacters setting) (closingText setting) ->
  delimiterSplit (closingText setting) (filling ++ closingText setting)
    = (filling, closingText setting) ->
  Forall (fun piece => piece <> []) (earlierPieces ++ laterPieces) ->
  concat (earlierPieces ++ laterPieces)
    = openingText setting ++ filling ++ closingText setting ->
  IsFailed (resultOutcome
              (matchPieces (matchIncrementalWith (expBracketed setting)
                              (bracketFold pastDelimiter setting))
                 earlierPieces))
  <-> HoldsForbidden (forbiddenCharacters setting)
        (skipn (length (openingText setting)) (concat earlierPieces)).
Proof.
  intros closingAllowed endsAtClosing nonEmpty concatIs.
  (* What is read past the opening text is a prefix of the filling and
     the closing text, so what of it is known to be filling holds a
     forbidden character exactly when it does. *)
  assert (pastPrefix : IsPrefix
                         (skipn (length (openingText setting))
                            (concat earlierPieces))
                         (filling ++ closingText setting)).
  { exists (skipn (length (openingText setting)
                   - length (concat earlierPieces))
              (concat laterPieces)).
    rewrite <- skipn_app, <- concat_app, concatIs, skipn_app, skipn_all,
      Nat.sub_diag.
    reflexivity. }
  rewrite <- (certainText_holds_prefix pastDelimiter _ _ _ closingAllowed
                endsAtClosing _ pastPrefix).
  unfold matchIncrementalWith, expBracketed at 1.
  cbn -[lit scanFrom matchPieces IsFailed HoldsForbidden bracketFold
        certainText].
  (* The composed schema's opening chunk is the opening text and the
     empty text. *)
  rewrite app_nil_r.
  refine (open_then_scan pastDelimiter (forbiddenCharacters setting)
            (closingText setting) filling endsAtClosing 1%N
            _ _ _ (openingText setting) _ earlierPieces laterPieces
            nonEmpty concatIs).
  (* The closing literal, read whole, is done. *)
  cbv beta. rewrite lit_whole_done. intros failed. destruct failed.
Qed.

(** ** A rejection fails the match at the end of input *)

(** At the end of input, the match of the setting's schema has failed
    exactly when the filling holds a forbidden character. The input is
    the opening text, the filling and the closing text, cut into
    non-empty pieces, and the filling ends at the closing text's first
    occurrence. The closing text may hold forbidden characters: the fold
    holds back what may start it, so only the filling is rejected. *)
Theorem rejects_at_end (setting : RejectionSetting)
    (pastDelimiter filling : list Character)
    (pieces : list (list Character)) :
  delimiterSplit (closingText setting) (filling ++ closingText setting)
    = (filling, closingText setting) ->
  Forall (fun piece => piece <> []) pieces ->
  concat pieces = openingText setting ++ filling ++ closingText setting ->
  IsFailed (resultOutcome
              (finish (matchPieces
                         (matchIncrementalWith (expBracketed setting)
                            (bracketFold pastDelimiter setting))
                         pieces)))
  <-> HoldsForbidden (forbiddenCharacters setting) filling.
Proof.
  intros endsAtClosing nonEmpty concatIs.
  unfold matchIncrementalWith, expBracketed at 1.
  cbn -[lit scanFrom matchPieces IsFailed HoldsForbidden bracketFold
        finish].
  (* The composed schema's opening chunk is the opening text and the
     empty text. *)
  rewrite app_nil_r.
  refine (open_then_finish pastDelimiter (forbiddenCharacters setting)
            (closingText setting) filling endsAtClosing 1%N
            _ _ _ _ (openingText setting) _ pieces nonEmpty concatIs).
  (* The closing literal, read whole, is done, and stays done at the end
     of input. *)
  - cbv beta. rewrite lit_whole_done. intros failed. destruct failed.
  - intros parsed. cbv beta. rewrite lit_whole_finish. intros failed.
    destruct failed.
Qed.

End Rejection.

(** ** Worked examples

    Over [ascii] characters: one rejection on its step, one
    counterexample for each hypothesis of [rejects_on_step], and, at the
    end of input, a closing text holding a forbidden character and the
    counterexample for the hypothesis [rejects_at_end] keeps. Each is
    also evaluated against the Haskell library, with the same expected
    value. *)

Module MatcherRejectionExamples.
Import FoldExamples Ascii String.
Local Open Scope char_scope.

#[local] Existing Instance listTextMonoid.
#[local] Existing Instance listTextLike.
#[local] Existing Instance listHoleFilling.

(** The match of a setting on input pieces given as strings. *)
Definition matchStrings (opening closing forbidden : string)
    (pieces : list string)
  : IncResult (list ascii) (list ascii) ascii :=
  matchPieces
    (matchIncrementalWith
       (expBracketed (MkRejectionSetting (textOf opening) (textOf closing)
                        (textOf forbidden)))
       (bracketFold pastDelimiterReason
          (MkRejectionSetting (textOf opening) (textOf closing)
             (textOf forbidden))))
    (map textOf pieces).

(** Whether an outcome is a failure, as a test. *)
Definition failedOutcome (outcome : Outcome ascii) : bool :=
  match outcome with
  | Failed _ _ => true
  | Partial | Done _ => false
  end.

(** [<ab>] with [z] forbidden, the input [<a], [bz], [>]: partial after
    [<a], failed on [bz], the step that reads the [z], and failed
    after. *)
Example rejected_on_its_step :
  map (fun count =>
         failedOutcome (resultOutcome
                          (matchStrings "<" ">" "z"
                             (firstn count ["<a"; "bz"; ">"]%string))))
    [1; 2; 3]%nat
  = [false; true; true].
Proof. reflexivity. Qed.

(** Without "no forbidden character in the closing text": with the
    closing [z>] and [z] forbidden, the filling [az] read in [<az] and
    [z>] gives a partial result after [<az], though a [z] has been read;
    the rejection comes one step late. *)
Example forbidden_in_closing_is_late :
  (failedOutcome (resultOutcome (matchStrings "<" "z>" "z" ["<az"%string])),
   failedOutcome (resultOutcome
                    (matchStrings "<" "z>" "z" ["<az"; "z>"]%string)))
  = (false, true).
Proof. reflexivity. Qed.

(** Without "the filling ends at the closing text": with the closing
    [>] and [b] forbidden, the filling [a>b] ends at the first [>], and
    [b>] is left over: the [b] is read but never rejected. *)
Example filling_past_closing_is_left_over :
  resultOutcome (matchStrings "<" ">" "b" ["<a>b>"%string])
  = Done (textOf "b>").
Proof. reflexivity. Qed.

(** At the end of input, a forbidden character in the closing text is not
    rejected: with the closing [z>] and [z] forbidden, the filling [a]
    read in [<a] and [z>] finishes done, and the filling [az] read in
    [<az] and [z>] finishes failed. *)
Example forbidden_in_closing_at_end :
  (failedOutcome (resultOutcome
                    (finish (matchStrings "<" "z>" "z" ["<a"; "z>"]%string))),
   failedOutcome (resultOutcome
                    (finish (matchStrings "<" "z>" "z"
                               ["<az"; "z>"]%string))))
  = (false, true).
Proof. reflexivity. Qed.

(** Without "the filling ends at the closing text", at the end of input:
    with the closing [>] and [b] forbidden, the filling [a>b] ends at the
    first [>], and the match finishes done, with [b>] left over. *)
Example filling_past_closing_at_end :
  resultOutcome (finish (matchStrings "<" ">" "b" ["<a>b>"%string]))
  = Done (textOf "b>").
Proof. reflexivity. Qed.

End MatcherRejectionExamples.
