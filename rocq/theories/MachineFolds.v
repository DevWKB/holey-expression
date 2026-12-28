(** * Folds of machines
    The library's [foldChunks]: a fold from a machine that reads a chunk
    at a time. Its step, the filling a state makes, why a state is
    rejected for good, and its first state are any functions and any
    state. When the step reads in turn ([ReadsInTurn]) and a rejected
    state stays as it is ([RejectionStays]), the fold shows, after any
    pieces, what the fold of the machine shows for their text
    ([machineExpected], the tests' [machineExpectedBy]); and so it is
    lawful. Neither hypothesis can be dropped: a fold for each breaks
    the first law.
    The translation of [foldChunks] follows the library's code:
    [completeAt], [latestWithin] with its worker [go] as one function,
    and [reading] with its [more] inline. The shapes differ from the
    library's in three places:
    - a text is a list of characters, as in [HoleyExp.Folds];
    - Rocq has no [seq]: the library forces each state it reaches, which
      changes nothing for states that converge;
    - the library's [<|>] on [Maybe] is a [match].
    Type parameters: [Character] is the type of the characters,
    [Filling] the type of the fillings, [State] the type of the
    machine's states, [CharacterState] the type of the states of a
    character automaton, and [Element] the type of a list's elements. *)

From Stdlib Require Import List Bool Arith ZArith Lia.
From Stdlib Require Ascii String.
From HoleyExp Require Import Folds TextReadFolds.
Import ListNotations.

(** The step that keeps each chunk, latest first: the library's
    [flip (:)] in [wholeFold]. *)
Definition keepChunk {Element : Type} (chunks : list (list Element))
    (chunk : list Element) : list (list Element) :=
  chunk :: chunks.

(** Two chunks kept one after the other join to what the two chunks
    kept as one join to. *)
Lemma keepChunk_joined {Element : Type} (chunks : list (list Element))
    (firstChunk secondChunk : list Element) :
  concatReversed (keepChunk (keepChunk chunks firstChunk) secondChunk)
  = concatReversed (keepChunk chunks (firstChunk ++ secondChunk)).
Proof.
  unfold keepChunk, concatReversed. cbn [rev].
  rewrite <- app_assoc. cbn [app]. rewrite !concat_app.
  cbn [concat]. rewrite ?app_nil_r. reflexivity.
Qed.

(** ** The fold of a chunk machine *)

Section ChunkFold.
Context {Character Filling State : Type}.

(** The step on a chunk, the filling a state makes, and why a state is
    rejected for good: the first three arguments of the library's
    [foldChunks]. *)
Context (step : State -> list Character -> State)
  (result : State -> list Character + Filling)
  (rejection : State -> option (list Character)).

(** The state, if it makes a filling, with nothing read since: the
    library's [completeAt]. *)
Definition completeAt (state : State)
  : option (State * list (list Character)) :=
  match result state with
  | inl _ => None
  | inr _ => Some (state, [])
  end.

(** The latest state that makes a filling after a non-empty proper
    prefix of [remaining], read from [state] a character at a time,
    before a state is rejected, with the rest of [remaining]; or [found]
    if there is none: the library's [latestWithin], with its worker [go]
    as one function, which the library starts at [None]. *)
Fixpoint latestWithin (found : option (State * list (list Character)))
    (state : State) (remaining : list Character)
  : option (State * list (list Character)) :=
  match remaining with
  | character :: (_ :: _) as later =>
      (* The state after the character. *)
      let afterCharacter : State := step state [character] in
      match rejection afterCharacter with
      | None =>
          latestWithin
            match completeAt afterCharacter with
            | Some _ => Some (afterCharacter, [later])
            | None => found
            end
            afterCharacter later
      | Some _ => found
      end
  | _ => found
  end.

(** The fold at a state that isn't rejected, with the last state that
    made a filling and the text read since it, latest chunk first: the
    library's [reading], with its [more] inline. On a chunk that takes
    it to a rejected state, it ends at the latest state that made a
    filling, if there is one, handing back what follows it, and rejects
    otherwise. *)
CoFixpoint reading (state : State)
    (lastComplete : option (State * list (list Character)))
  : FillingFold Character Filling :=
  MkFillingFold (result state) None None
    (fun newText =>
       match newText with
       | [] => reading state lastComplete
       | _ :: _ =>
           (* The state after the chunk. *)
           let next : State := step state newText in
           (* The last complete point before the end of the chunk. *)
           let sinceComplete : option (State * list (list Character)) :=
             match latestWithin None state newText with
             | Some found => Some found
             | None =>
                 match lastComplete with
                 | Some (endState, handedBack) =>
                     Some (endState, newText :: handedBack)
                 | None => None
                 end
             end in
           match rejection next with
           | None =>
               reading next
                 match completeAt next with
                 | Some complete => Some complete
                 | None => sinceComplete
                 end
           | Some reason =>
               match sinceComplete with
               | Some (endState, handedBack) =>
                   match result endState with
                   | inr value => endedFold value (result next) handedBack
                   | inl _ => rejectedFold reason
                   end
               | None => rejectedFold reason
               end
           end
       end).

(** The fold of the machine from [start]: the library's [foldChunks]. *)
Definition foldChunks (start : State) : FillingFold Character Filling :=
  match rejection start with
  | Some reason => rejectedFold reason
  | None => reading start (completeAt start)
  end.

(** Reading two non-empty chunks one after the other, from a state that
    isn't rejected, gives a state with the same result and rejection as
    reading them joined. *)
Definition ReadsInTurn : Prop :=
  forall (state : State) (firstChunk secondChunk : list Character),
    rejection state = None -> firstChunk <> [] -> secondChunk <> [] ->
    result (step (step state firstChunk) secondChunk)
      = result (step state (firstChunk ++ secondChunk))
    /\ rejection (step (step state firstChunk) secondChunk)
      = rejection (step state (firstChunk ++ secondChunk)).

(** A rejected state keeps its result and its reason, whatever non-empty
    chunk it reads. *)
Definition RejectionStays : Prop :=
  forall (state : State) (chunk : list Character),
    rejection state <> None -> chunk <> [] ->
    result (step state chunk) = result state
    /\ rejection (step state chunk) = rejection state.

(** The state after [text] read whole from [start]: [start] itself for
    the empty text. *)
Definition stateAfter (start : State) (text : list Character) : State :=
  match text with
  | [] => start
  | _ :: _ => step start text
  end.

(** Whether a state is rejected. *)
Definition isRejected (state : State) : bool :=
  match rejection state with
  | Some _ => true
  | None => false
  end.

(** What the state after [text] makes. *)
Definition readingAfter (start : State) (text : list Character)
  : list Character + Filling :=
  result (stateAfter start text).

(** The length of the shortest prefix of [text] whose state is
    rejected, if one is. *)
Definition firstRejected (start : State) (text : list Character)
  : option nat :=
  shortestAccepted (fun prefix => isRejected (stateAfter start prefix)) text.

(** The longest prefix of [text] shorter than [count] whose state makes
    a filling, with that filling and the prefix's length: none when
    [count] is 0. *)
Definition fillingBefore (start : State) (count : nat)
    (text : list Character) : option (Filling * nat) :=
  match count with
  | 0 => None
  | S shorter => pickedFilling (readingAfter start) (firstn shorter text) (-1)
  end.

(** What the fold of the machine from [start] shows, having read
    [text]: with no prefix whose state is rejected, what the text's
    state makes; otherwise, with the shortest such prefix, ended at the
    longest shorter prefix whose state makes a filling, handing back the
    rest, with the rejected prefix's result as its whole reading; or,
    with none, rejected with the reason, which is also its whole reading:
    the tests' [machineExpectedBy]. *)
Definition machineExpected (start : State) (text : list Character)
  : (list Character + Filling) * option (list Character)
    * option (Filling * list Character) :=
  match firstRejected start text with
  | None => (result (stateAfter start text), None, None)
  | Some count =>
      (* The state of the shortest rejected prefix. *)
      let rejectedState : State := stateAfter start (firstn count text) in
      match fillingBefore start count text with
      | Some (value, endLength) =>
          (result rejectedState, None, Some (value, skipn endLength text))
      | None =>
          match rejection rejectedState with
          | Some reason => (inl reason, Some reason, None)
          | None => (result rejectedState, None, None)
          end
      end
  end.

End ChunkFold.

(** ** What the fold of a chunk machine shows *)

Section ChunkFoldLaws.
Context {Character Filling State : Type}.

(** The machine. *)
Context (step : State -> list Character -> State)
  (result : State -> list Character + Filling)
  (rejection : State -> option (list Character)).

(** What the fold shows of a state: its result and its rejection. *)
Definition stateShown (state : State)
  : (list Character + Filling) * option (list Character) :=
  (result state, rejection state).

(** [state], which isn't rejected, shows what the state after
    [textRead] from [start] shows, and so does the state it reaches on
    each non-empty chunk, for the text read and the chunk. *)
Definition ObservedAs (start : State) (textRead : list Character)
    (state : State) : Prop :=
  rejection state = None
  /\ stateShown state = stateShown (stateAfter step start textRead)
  /\ forall chunk : list Character,
       chunk <> [] ->
       stateShown (step state chunk)
       = stateShown (stateAfter step start (textRead ++ chunk)).

(** A first state that isn't rejected is observed as the empty text. *)
Lemma observedAs_start (start : State) :
  rejection start = None -> ObservedAs start [] start.
Proof.
  intros notRejected. split; [exact notRejected |]. split; [reflexivity |].
  intros chunk nonEmpty.
  destruct chunk as [| character laterCharacters];
    [contradiction nonEmpty; reflexivity | reflexivity].
Qed.

(** Read in turn, a non-empty chunk that leaves the state unrejected
    takes a state observed as a text to one observed as the text and
    the chunk. *)
Lemma observedAs_step (readsInTurn : ReadsInTurn step result rejection)
    (start : State) (textRead chunk : list Character) (state : State) :
  ObservedAs start textRead state -> chunk <> [] ->
  rejection (step state chunk) = None ->
  ObservedAs start (textRead ++ chunk) (step state chunk).
Proof.
  intros (notRejected & _ & shownAfter) nonEmpty nextNotRejected.
  split; [exact nextNotRejected |].
  split; [exact (shownAfter chunk nonEmpty) |].
  intros laterChunk laterNonEmpty.
  destruct (readsInTurn state chunk laterChunk notRejected nonEmpty
              laterNonEmpty) as [resultSame rejectionSame].
  unfold stateShown at 1. rewrite resultSame, rejectionSame.
  rewrite <- app_assoc. apply shownAfter.
  destruct chunk; [contradiction nonEmpty; reflexivity | discriminate].
Qed.

(** Once the state after a prefix is rejected, the state after any
    longer text shows the same. *)
Lemma stateAfter_rejectedStays
    (readsInTurn : ReadsInTurn step result rejection)
    (rejectionStays : RejectionStays step result rejection)
    (start : State) (prefix more : list Character) :
  rejection (stateAfter step start prefix) <> None ->
  stateShown (stateAfter step start (prefix ++ more))
  = stateShown (stateAfter step start prefix).
Proof.
  intros prefixRejected.
  destruct more as [| moreCharacter laterMore];
    [rewrite app_nil_r; reflexivity |].
  (* The more text is not empty. *)
  assert (moreNonEmpty : moreCharacter :: laterMore <> []) by discriminate.
  destruct prefix as [| prefixCharacter laterPrefix].
  - cbn [stateAfter app] in *.
    destruct (rejectionStays start _ prefixRejected moreNonEmpty)
      as [resultSame rejectionSame].
    unfold stateShown. rewrite resultSame, rejectionSame. reflexivity.
  - cbn [stateAfter app] in *.
    (* The prefix is not empty. *)
    assert (prefixNonEmpty : prefixCharacter :: laterPrefix <> [])
      by discriminate.
    destruct (rejection start) as [startReason |] eqn:startRejection.
    + (* A rejected first state stays as it is on both texts. *)
      assert (startRejected : rejection start <> None)
        by (rewrite startRejection; discriminate).
      destruct (rejectionStays start _ startRejected prefixNonEmpty)
        as [prefixResult prefixReason].
      destruct (rejectionStays start
                  (prefixCharacter :: laterPrefix ++ moreCharacter
                     :: laterMore) startRejected ltac:(discriminate))
        as [wholeResult wholeReason].
      unfold stateShown. rewrite prefixResult, prefixReason, wholeResult,
        wholeReason.
      reflexivity.
    + destruct (readsInTurn start _ _ startRejection prefixNonEmpty
                  moreNonEmpty) as [resultSame rejectionSame].
      destruct (rejectionStays _ _ prefixRejected moreNonEmpty)
        as [stayResult stayReason].
      cbn [app] in resultSame, rejectionSame, stayResult, stayReason.
      unfold stateShown. rewrite <- resultSame, <- rejectionSame.
      rewrite stayResult, stayReason. reflexivity.
Qed.

(** With the state after the text not rejected, no prefix of the text
    has a rejected state. *)
Lemma firstRejected_none
    (readsInTurn : ReadsInTurn step result rejection)
    (rejectionStays : RejectionStays step result rejection)
    (start : State) (text : list Character) :
  rejection (stateAfter step start text) = None ->
  firstRejected step rejection start text = None.
Proof.
  intros textNotRejected.
  destruct (firstRejected step rejection start text) as [count |]
    eqn:foundIs; [exfalso | reflexivity].
  unfold firstRejected in foundIs.
  destruct (shortestAccepted_found _ _ _ foundIs) as [_ rejectedAt].
  unfold isRejected in rejectedAt.
  destruct (rejection (stateAfter step start (firstn count text)))
    as [reason |] eqn:prefixRejection; [| discriminate rejectedAt].
  pose proof (stateAfter_rejectedStays readsInTurn rejectionStays start
    (firstn count text) (skipn count text)
    ltac:(rewrite prefixRejection; discriminate)) as shownSame.
  rewrite firstn_skipn in shownSame. unfold stateShown in shownSame.
  injection shownSame as _ rejectionSame. congruence.
Qed.

(** A non-empty chunk read after a text whose state isn't rejected, to a
    rejected state: the shortest rejected prefix ends inside the chunk. *)
Lemma firstRejected_within
    (readsInTurn : ReadsInTurn step result rejection)
    (rejectionStays : RejectionStays step result rejection)
    (start : State) (textRead chunk : list Character) :
  rejection (stateAfter step start textRead) = None -> chunk <> [] ->
  rejection (stateAfter step start (textRead ++ chunk)) <> None ->
  exists count : nat,
    firstRejected step rejection start (textRead ++ chunk) = Some count
    /\ length textRead < count <= length textRead + length chunk.
Proof.
  intros textNotRejected nonEmpty wholeRejected.
  pose proof (firstRejected_none readsInTurn rejectionStays start textRead
    textNotRejected) as noneBefore.
  unfold firstRejected in *.
  rewrite (shortestAccepted_after_none _ _ _ noneBefore).
  destruct (find (fun count => isRejected rejection
                     (stateAfter step start (textRead ++ firstn count chunk)))
              (seq 1 (length chunk))) as [offset |] eqn:offsetIs.
  - exists (length textRead + offset). split; [reflexivity |].
    destruct (find_some _ _ offsetIs) as [inSeq _].
    apply in_seq in inSeq. lia.
  - exfalso.
    (* The whole chunk is among the offsets, and its state is rejected. *)
    assert (wholeIn : In (length chunk) (seq 1 (length chunk))).
    { apply in_seq. destruct chunk; [contradiction nonEmpty; reflexivity |].
      cbn [length]. lia. }
    pose proof (find_none _ _ offsetIs _ wholeIn) as notRejectedThere.
    cbv beta in notRejectedThere.
    rewrite firstn_all in notRejectedThere. unfold isRejected in *.
    destruct (rejection (stateAfter step start (textRead ++ chunk)));
      [discriminate notRejectedThere | contradiction wholeRejected;
                                       reflexivity].
Qed.

(** Once a prefix of the text is rejected, the same one is the shortest
    rejected prefix of any longer text. *)
Lemma firstRejected_extends (start : State) (text more : list Character)
    (count : nat) :
  firstRejected step rejection start text = Some count ->
  firstRejected step rejection start (text ++ more) = Some count
  /\ firstn count (text ++ more) = firstn count text.
Proof.
  intros foundIs. unfold firstRejected in *.
  destruct (shortestAccepted_found _ _ _ foundIs) as [countBound _].
  split; [apply shortestAccepted_extends; exact foundIs |].
  rewrite firstn_app. replace (count - length text) with 0 by lia.
  apply app_nil_r.
Qed.

(** The filling before a count is that of a prefix shorter than the
    count and no longer than the text. *)
Lemma fillingBefore_found (start : State) (count : nat)
    (text : list Character) (value : Filling) (endLength : nat) :
  fillingBefore step result start count text = Some (value, endLength) ->
  endLength < count /\ endLength <= length text
  /\ readingAfter step result start (firstn endLength text) = inr value.
Proof.
  destruct count as [| shorter]; [discriminate |].
  intros foundIs. cbn [fillingBefore] in foundIs.
  pose proof (proj1 (fillingsOf_in _ _ _ _)
    (pickedFilling_in _ _ _ _ _ foundIs)) as [endBound readingIs].
  rewrite firstn_firstn, length_firstn in *.
  replace (Nat.min endLength shorter) with endLength in readingIs by lia.
  split; [lia |]. split; [lia | exact readingIs].
Qed.

(** The filling before a count no longer than the text is the same in
    any longer text. *)
Lemma fillingBefore_extends (start : State) (count : nat)
    (text more : list Character) :
  count <= length text ->
  fillingBefore step result start count (text ++ more)
  = fillingBefore step result start count text.
Proof.
  intros countBound. destruct count as [| shorter]; [reflexivity |].
  cbn [fillingBefore]. rewrite firstn_app.
  replace (shorter - length text) with 0 by lia. rewrite app_nil_r.
  reflexivity.
Qed.

(** Once a prefix of the text is rejected, the fold shows the same after
    more text, but for the text it hands back, which gains the more
    text. *)
Lemma machineExpected_extends (start : State) (text more : list Character)
    (count : nat) :
  firstRejected step rejection start text = Some count ->
  machineExpected step result rejection start (text ++ more)
  = match machineExpected step result rejection start text with
    | (soFar, rejected, ended) =>
        (soFar, rejected,
         match ended with
         | Some (value, handedBack) => Some (value, handedBack ++ more)
         | None => None
         end)
    end.
Proof.
  intros foundIs.
  destruct (firstRejected_extends start text more count foundIs)
    as [wholeFound prefixSame].
  destruct (shortestAccepted_found _ _ _ foundIs) as [countBound _].
  unfold machineExpected. rewrite wholeFound, foundIs, prefixSame.
  rewrite (fillingBefore_extends start count text more countBound).
  destruct (fillingBefore step result start count text)
    as [[value endLength] |] eqn:fillingIs.
  - destruct (fillingBefore_found _ _ _ _ _ fillingIs)
      as (_ & endBound & _).
    rewrite skipn_app. replace (endLength - length text) with 0 by lia.
    reflexivity.
  - destruct (rejection (stateAfter step start (firstn count text)));
      reflexivity.
Qed.

(** What the fold of a machine shows is one of three things: a whole
    reading alone; rejected, with its reason as its whole reading; or
    ended, not rejected, with the filling of the prefix before what it
    hands back. *)
Lemma machineExpected_shapes (start : State) (text : list Character) :
  match machineExpected step result rejection start text with
  | (soFar, rejected, ended) =>
      (forall reason : list Character,
         rejected = Some reason -> soFar = inl reason)
      /\ (rejected = None \/ ended = None)
      /\ forall (value : Filling) (handedBack : list Character),
           ended = Some (value, handedBack) ->
           exists endLength : nat,
             handedBack = skipn endLength text
             /\ firstRejected step rejection start (firstn endLength text)
                = None
             /\ readingAfter step result start (firstn endLength text)
                = inr value
  end.
Proof.
  unfold machineExpected.
  destruct (firstRejected step rejection start text) as [count |]
    eqn:foundIs.
  - destruct (fillingBefore step result start count text)
      as [[value endLength] |] eqn:fillingIs.
    + split; [intros reason; discriminate |].
      split; [left; reflexivity |].
      intros endValue handedBack endedIs.
      injection endedIs as sameValue sameBack. subst endValue handedBack.
      destruct (fillingBefore_found _ _ _ _ _ fillingIs)
        as (endBefore & _ & readingIs).
      exists endLength. split; [reflexivity |].
      split; [| exact readingIs].
      unfold firstRejected in *.
      exact (shortestAccepted_before _ _ _ _ foundIs endBefore).
    + destruct (rejection (stateAfter step start (firstn count text)))
        as [reason |].
      * split; [intros sameReason rejectedIs;
                injection rejectedIs as sameIs; subst; reflexivity |].
        split; [right; reflexivity | intros; discriminate].
      * split; [intros; discriminate |].
        split; [left; reflexivity | intros; discriminate].
  - split; [intros; discriminate |].
    split; [left; reflexivity | intros; discriminate].
Qed.

(** What the fold of a machine shows keeps the last four fold laws, as
    functions of the text read, for every machine. *)
Theorem machineExpected_lawfulByTextRead (start : State) :
  LawfulByTextRead
    (fun text => fst (fst (machineExpected step result rejection start text)))
    (fun text => snd (fst (machineExpected step result rejection start text)))
    (fun text => snd (machineExpected step result rejection start text)).
Proof.
  intros text more.
  pose proof (machineExpected_shapes start text) as shapesNow.
  (* What the fold shows after the more text, from what it shows now. *)
  assert (afterMore :
    firstRejected step rejection start text <> None ->
    machineExpected step result rejection start (text ++ more)
    = match machineExpected step result rejection start text with
      | (soFar, rejected, ended) =>
          (soFar, rejected,
           match ended with
           | Some (value, handedBack) => Some (value, handedBack ++ more)
           | None => None
           end)
      end).
  { destruct (firstRejected step rejection start text) as [count |]
      eqn:foundIs; [| intros noneIs; contradiction noneIs; reflexivity].
    intros _. exact (machineExpected_extends start text more count foundIs). }
  (* With no rejected prefix, the fold is neither rejected nor ended. *)
  assert (readsOn :
    firstRejected step rejection start text = None ->
    snd (fst (machineExpected step result rejection start text)) = None
    /\ snd (machineExpected step result rejection start text) = None).
  { intros noneIs. unfold machineExpected. rewrite noneIs.
    split; reflexivity. }
  destruct (machineExpected step result rejection start text)
    as [[soFar rejected] ended] eqn:expectedIs.
  destruct shapesNow as (rejectedReason & neverBoth & endedAt).
  cbn [fst snd] in *.
  destruct (firstRejected step rejection start text) as [count |]
    eqn:foundIs.
  - rewrite (afterMore ltac:(discriminate)). cbn [fst snd].
    split.
    { intros rejectedNow.
      destruct rejected as [reason |]; [| contradiction rejectedNow;
                                         reflexivity].
      split; [exists reason; exact (rejectedReason reason eq_refl) |].
      exact rejectedNow. }
    split.
    { intros value handedBack endedIs. subst ended.
      destruct neverBoth as [notRejected | noEnd]; [| discriminate noEnd].
      split; [reflexivity | exact notRejected]. }
    split; [exact neverBoth |].
    intros value handedBack endedIs.
    destruct (endedAt value handedBack endedIs)
      as (endLength & backIs & noneBefore & readingIs).
    exists (firstn endLength text). split.
    { rewrite backIs. symmetry. apply firstn_skipn. }
    unfold machineExpected. rewrite noneBefore. exact readingIs.
  - destruct (readsOn eq_refl) as [noRejection noEnd].
    subst rejected ended.
    split; [intros notNone; contradiction notNone; reflexivity |].
    split; [intros; discriminate |].
    split; [left; reflexivity | intros; discriminate].
Qed.


(** A latest complete point, as the fold shows it: what its state makes,
    and the text read since it. *)
Definition completeShown (found : option (State * list (list Character)))
  : option ((list Character + Filling) * list Character) :=
  match found with
  | Some (endState, handedBack) =>
      Some (result endState, concatReversed handedBack)
  | None => None
  end.

(** A picked prefix of [text], as the fold shows it: its filling, and
    the rest of [text]. *)
Definition pickedShown (text : list Character)
    (picked : option (Filling * nat))
  : option ((list Character + Filling) * list Character) :=
  match picked with
  | Some (value, endLength) => Some (inr value, skipn endLength text)
  | None => None
  end.

(** One step of [latestWithin]: on two or more characters, it reads the
    first, and scans on from its state unless that state is rejected. *)
Lemma latestWithin_step (found : option (State * list (list Character)))
    (state : State) (character nextCharacter : Character)
    (laterCharacters : list Character) :
  latestWithin step result rejection found state
    (character :: nextCharacter :: laterCharacters)
  = match rejection (step state [character]) with
    | None =>
        latestWithin step result rejection
          match completeAt result (step state [character]) with
          | Some _ =>
              Some (step state [character],
                    [nextCharacter :: laterCharacters])
          | None => found
          end
          (step state [character]) (nextCharacter :: laterCharacters)
    | Some _ => found
    end.
Proof. reflexivity. Qed.

(** [latestWithin] from a point found so far gives the latest point it
    finds itself, or that point if it finds none. *)
Lemma latestWithin_orElse (found : option (State * list (list Character)))
    (state : State) (remaining : list Character) :
  latestWithin step result rejection found state remaining
  = match latestWithin step result rejection None state remaining with
    | Some latest => Some latest
    | None => found
    end.
Proof.
  revert found state.
  induction remaining as [| character laterRemaining laterOrElse];
    intros found state; [reflexivity |].
  destruct laterRemaining as [| nextCharacter laterCharacters];
    [reflexivity |].
  rewrite !latestWithin_step.
  destruct (rejection (step state [character])); [reflexivity |].
  destruct (completeAt result (step state [character])).
  - rewrite (laterOrElse (Some _)).
    destruct (latestWithin step result rejection None _ _); reflexivity.
  - rewrite laterOrElse. reflexivity.
Qed.

(** The latest complete point [latestWithin] finds, from a state
    observed as [textRead], is the longest prefix of the text read and
    [remaining] that makes a filling and comes before its first rejected
    prefix, or before its last character, when [found] is the longest
    prefix of [textRead] that makes a filling. *)
Lemma latestWithin_scan (readsInTurn : ReadsInTurn step result rejection)
    (rejectionStays : RejectionStays step result rejection)
    (start : State) (remaining : list Character) :
  forall (textRead : list Character) (state : State)
         (found : option (State * list (list Character))),
    ObservedAs start textRead state -> remaining <> [] ->
    completeShown found
    = pickedShown (textRead ++ remaining)
        (pickedFilling (readingAfter step result start) textRead (-1)) ->
    completeShown (latestWithin step result rejection found state remaining)
    = pickedShown (textRead ++ remaining)
        (pickedFilling (readingAfter step result start)
           (firstn
              match firstRejected step rejection start
                      (textRead ++ remaining) with
              | Some count => count - 1
              | None => length (textRead ++ remaining) - 1
              end
              (textRead ++ remaining))
           (-1)).
Proof.
  induction remaining as [| character laterRemaining laterScan];
    intros textRead state found observed nonEmpty foundShown;
    [contradiction nonEmpty; reflexivity |].
  pose proof observed as (notRejected & shownNow & shownAfter).
  (* No prefix of the text read is rejected. *)
  assert (noneBefore : firstRejected step rejection start textRead = None).
  { apply firstRejected_none; [exact readsInTurn | exact rejectionStays |].
    unfold stateShown in shownNow. injection shownNow as _ rejectionSame.
    congruence. }
  (* The text read is the first characters of any longer text. *)
  assert (textReadFirst : forall more : list Character,
            firstn (length textRead) (textRead ++ more) = textRead).
  { intros more. rewrite firstn_app, Nat.sub_diag, firstn_O, app_nil_r.
    apply firstn_all. }
  unfold firstRejected in noneBefore |- *.
  destruct laterRemaining as [| nextCharacter laterCharacters].
  - (* One character: nothing is scanned. *)
    rewrite (shortestAccepted_after_none _ _ _ noneBefore).
    cbn [latestWithin length seq find].
    replace (match option_map (Nat.add (length textRead))
                     (if isRejected rejection
                           (stateAfter step start
                              (textRead ++ firstn 1 [character]))
                      then Some 1 else None) with
             | Some count => count - 1
             | None => length (textRead ++ [character]) - 1
             end) with (length textRead).
    + rewrite textReadFirst. exact foundShown.
    + rewrite length_app. cbn [length].
      destruct (isRejected rejection _); cbn [option_map]; lia.
  - rewrite latestWithin_step.
    (* The state after the character shows what the state after the
       text read and the character shows. *)
    pose proof (shownAfter [character] ltac:(discriminate)) as shownChar.
    unfold stateShown in shownChar.
    injection shownChar as resultChar rejectionChar.
    destruct (rejection (step state [character])) as [reason |]
      eqn:charRejection.
    + (* The character's state is rejected: the scan stops there. *)
      rewrite (shortestAccepted_after_none _ _ _ noneBefore).
      cbn [length seq find firstn].
      unfold isRejected at 1. rewrite <- rejectionChar.
      cbn [option_map]. replace (length textRead + 1 - 1)
        with (length textRead) by lia.
      rewrite textReadFirst. exact foundShown.
    + (* The scan goes on from the character's state. *)
      pose proof (observedAs_step readsInTurn start textRead [character]
        state observed ltac:(discriminate) charRejection) as observedNext.
      (* The longer text read. *)
      replace (textRead ++ character :: nextCharacter :: laterCharacters)
        with ((textRead ++ [character]) ++ nextCharacter :: laterCharacters)
        by (rewrite <- app_assoc; reflexivity).
      apply laterScan; [exact observedNext | discriminate |].
      rewrite pickedFilling_snoc.
      unfold readingAfter at 1. rewrite <- resultChar.
      unfold completeAt.
      destruct (result (step state [character])) as [charReason | value]
        eqn:charResult.
      * rewrite <- app_assoc. exact foundShown.
      * cbn [completeShown pickedShown concatReversed rev concat].
        rewrite charResult, skipn_app, length_app. cbn [length].
        rewrite skipn_all2 by (rewrite length_app; cbn [length]; lia).
        replace (S (length textRead) - (length textRead + 1)) with 0
          by lia.
        cbn [app concat skipn]. rewrite app_nil_r. reflexivity.
Qed.

(** Extending the latest complete point of the text read by a chunk
    read past it: it is the longest prefix of the text read that makes a
    filling, now with the chunk in what it hands back. *)
Lemma extendedShown (start : State) (textRead chunk : list Character)
    (lastComplete : option (State * list (list Character))) :
  completeShown lastComplete
  = pickedShown textRead
      (pickedFilling (readingAfter step result start) textRead (-1)) ->
  completeShown
    match lastComplete with
    | Some (endState, handedBack) => Some (endState, chunk :: handedBack)
    | None => None
    end
  = pickedShown (textRead ++ chunk)
      (pickedFilling (readingAfter step result start) textRead (-1)).
Proof.
  intros lastShown.
  destruct lastComplete as [[endState handedBack] |];
    destruct (pickedFilling (readingAfter step result start) textRead (-1))
      as [[value endLength] |] eqn:pickedIs;
    cbn [completeShown pickedShown] in *; try discriminate lastShown;
    [| reflexivity].
  injection lastShown as resultIs backIs.
  pose proof (proj1 (fillingsOf_in _ _ _ _)
    (pickedFilling_in _ _ _ _ _ pickedIs)) as [endBound _].
  unfold concatReversed in *. cbn [rev]. rewrite concat_app, backIs.
  cbn [concat]. rewrite app_nil_r, resultIs, skipn_app.
  replace (endLength - length textRead) with 0 by lia. reflexivity.
Qed.

(** The fold at a state observed as [textRead], with the longest prefix
    of [textRead] that makes a filling as its last complete point, shows
    after any pieces what the fold of the machine shows for the text
    read and the pieces' text. *)
Lemma reading_reached (readsInTurn : ReadsInTurn step result rejection)
    (rejectionStays : RejectionStays step result rejection)
    (start : State) (pieces : list (list Character)) :
  forall (textRead : list Character) (state : State)
         (lastComplete : option (State * list (list Character))),
    ObservedAs start textRead state ->
    completeShown lastComplete
    = pickedShown textRead
        (pickedFilling (readingAfter step result start) textRead (-1)) ->
    foldOutputs
      (fold_left foldMore pieces
         (reading step result rejection state lastComplete))
    = machineExpected step result rejection start
        (textRead ++ concat pieces).
Proof.
  induction pieces as [| piece laterPieces laterReached];
    intros textRead state lastComplete observed lastShown.
  - pose proof observed as (notRejected & shownNow & _).
    unfold stateShown in shownNow.
    injection shownNow as resultSame rejectionSame.
    cbn [fold_left concat]. rewrite app_nil_r.
    unfold machineExpected.
    rewrite (firstRejected_none readsInTurn rejectionStays start textRead
               ltac:(congruence)).
    unfold foldOutputs. cbn. rewrite resultSame. reflexivity.
  - cbn [fold_left concat].
    destruct piece as [| character laterCharacters].
    + (* An empty piece changes nothing. *)
      change (foldMore (reading step result rejection state lastComplete) [])
        with (reading step result rejection state lastComplete).
      cbn [app]. apply laterReached; [exact observed | exact lastShown].
    + pose proof observed as (notRejected & shownNow & shownAfter).
      (* The chunk read is not empty. *)
      assert (nonEmpty : character :: laterCharacters <> [])
        by discriminate.
      pose proof (shownAfter _ nonEmpty) as shownNext.
      unfold stateShown in shownNext.
      injection shownNext as resultNext rejectionNext.
      (* The text read up to the end of the chunk. *)
      set (chunk := character :: laterCharacters) in *.
      (* The last complete point before the end of the chunk. *)
      pose proof (latestWithin_scan readsInTurn rejectionStays start chunk
        textRead state
        match lastComplete with
        | Some (endState, handedBack) => Some (endState, chunk :: handedBack)
        | None => None
        end observed nonEmpty
        (extendedShown start textRead chunk lastComplete lastShown))
        as sinceShown.
      change (foldMore (reading step result rejection state lastComplete)
                chunk)
        with (match rejection (step state chunk) with
              | None =>
                  reading step result rejection (step state chunk)
                    match completeAt result (step state chunk) with
                    | Some complete => Some complete
                    | None =>
                        match latestWithin step result rejection None state
                                chunk with
                        | Some found => Some found
                        | None =>
                            match lastComplete with
                            | Some (endState, handedBack) =>
                                Some (endState, chunk :: handedBack)
                            | None => None
                            end
                        end
                    end
              | Some reason =>
                  match match latestWithin step result rejection None state
                                chunk with
                        | Some found => Some found
                        | None =>
                            match lastComplete with
                            | Some (endState, handedBack) =>
                                Some (endState, chunk :: handedBack)
                            | None => None
                            end
                        end with
                  | Some (endState, handedBack) =>
                      match result endState with
                      | inr value =>
                          endedFold value (result (step state chunk))
                            handedBack
                      | inl _ => rejectedFold reason
                      end
                  | None => rejectedFold reason
                  end
              end).
      rewrite <- (latestWithin_orElse
                    match lastComplete with
                    | Some (endState, handedBack) =>
                        Some (endState, chunk :: handedBack)
                    | None => None
                    end state chunk).
      rewrite app_assoc.
      destruct (rejection (step state chunk)) as [reason |]
        eqn:nextRejection.
      * (* The chunk takes the fold to a rejected state. *)
        destruct (firstRejected_within readsInTurn rejectionStays start
                    textRead chunk
                    ltac:(unfold stateShown in shownNow;
                          injection shownNow as _ rejectionSame;
                          congruence)
                    nonEmpty
                    ltac:(rewrite <- rejectionNext; discriminate))
          as (count & foundIs & countBounds).
        rewrite foundIs in sinceShown.
        rewrite (machineExpected_extends start _ _ _ foundIs).
        unfold machineExpected. rewrite foundIs.
        destruct count as [| shorter]; [lia |].
        cbn [fillingBefore]. replace (S shorter - 1) with shorter
          in sinceShown by lia.
        (* The shortest rejected prefix shows what the whole text
           shows. *)
        pose proof (shortestAccepted_found _ _ _ foundIs)
          as [_ prefixRejected].
        unfold isRejected in prefixRejected.
        pose proof (stateAfter_rejectedStays readsInTurn rejectionStays
          start (firstn (S shorter) (textRead ++ chunk))
          (skipn (S shorter) (textRead ++ chunk))
          ltac:(destruct (rejection (stateAfter step start
                                        (firstn (S shorter)
                                           (textRead ++ chunk))));
                [discriminate | discriminate prefixRejected]))
          as shownPrefix.
        rewrite firstn_skipn in shownPrefix. unfold stateShown in shownPrefix.
        injection shownPrefix as resultPrefix rejectionPrefix.
        destruct (latestWithin step result rejection _ state chunk)
          as [[endState handedBack] |] eqn:sinceIs;
          destruct (pickedFilling (readingAfter step result start)
                      (firstn shorter (textRead ++ chunk)) (-1))
            as [[value endLength] |] eqn:pickedIs;
          cbn [completeShown pickedShown] in sinceShown;
          try discriminate sinceShown.
        -- injection sinceShown as resultEnd backIs.
           rewrite resultEnd, endedFold_reached.
           unfold foldOutputs. cbn.
           rewrite <- resultPrefix, resultNext.
           unfold concatReversed in *.
           rewrite rev_app_distr, rev_involutive, concat_app, backIs.
           reflexivity.
        -- unfold rejectedFold. rewrite rejectedWith_reached.
           (* The prefix's state as [rejectionPrefix] has it. *)
           cbn [firstn].
           rewrite <- rejectionPrefix, <- rejectionNext.
           reflexivity.
      * (* The chunk leaves the fold reading. *)
        pose proof (observedAs_step readsInTurn start textRead chunk state
          observed nonEmpty nextRejection) as observedNext.
        apply laterReached; [exact observedNext |].
        rewrite (firstRejected_none readsInTurn rejectionStays start
                   (textRead ++ chunk) ltac:(congruence)) in sinceShown.
        (* The text read is its first characters and its last one. *)
        destruct (exists_last (l := textRead ++ chunk)
                    ltac:(unfold chunk; destruct textRead; discriminate))
          as (firstCharacters & lastCharacter & wholeIs).
        rewrite wholeIs in sinceShown |- *.
        rewrite length_app in sinceShown. cbn [length] in sinceShown.
        replace (length firstCharacters + 1 - 1)
          with (length firstCharacters) in sinceShown by lia.
        rewrite firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all
          in sinceShown.
        rewrite pickedFilling_snoc.
        unfold readingAfter at 1. rewrite <- wholeIs, <- resultNext.
        unfold completeAt.
        destruct (result (step state chunk)) as [nextReason | value]
          eqn:nextResult.
        -- rewrite wholeIs. exact sinceShown.
        -- cbn [completeShown pickedShown concatReversed rev concat].
           rewrite nextResult, wholeIs.
           rewrite skipn_all2 by (rewrite length_app; cbn [length]; lia).
           reflexivity.
Qed.

(** When its step reads in turn and a rejected state stays as it is,
    the fold of the machine from [start] shows, after any pieces, what
    the fold of the machine shows for their text. *)
Theorem foldChunks_reached (readsInTurn : ReadsInTurn step result rejection)
    (rejectionStays : RejectionStays step result rejection)
    (start : State) (pieces : list (list Character)) :
  foldOutputs
    (fold_left foldMore pieces (foldChunks step result rejection start))
  = machineExpected step result rejection start (concat pieces).
Proof.
  unfold foldChunks.
  destruct (rejection start) as [reason |] eqn:startRejection.
  - (* The first state is rejected: so is the empty prefix. *)
    unfold rejectedFold. rewrite rejectedWith_reached.
    unfold machineExpected, firstRejected, shortestAccepted.
    cbn [seq find firstn stateAfter fillingBefore].
    unfold isRejected at 1. rewrite startRejection.
    cbn [firstn stateAfter]. rewrite startRejection. reflexivity.
  - apply (reading_reached readsInTurn rejectionStays start pieces []);
      [exact (observedAs_start start startRejection) |].
    unfold completeAt, pickedFilling, fillingsOf, readingAfter.
    cbn [length seq flat_map firstn stateAfter app].
    destruct (result start) as [startReason | startValue] eqn:startResult;
      cbn; rewrite ?startResult; reflexivity.
Qed.

(** When its step reads in turn and a rejected state stays as it is,
    the fold of the machine from [start] is lawful. *)
Theorem foldChunks_lawful (readsInTurn : ReadsInTurn step result rejection)
    (rejectionStays : RejectionStays step result rejection)
    (start : State) :
  Lawful (foldChunks step result rejection start).
Proof.
  apply (lawful_byOutputsAt _ (machineExpected step result rejection start)).
  - exact (foldChunks_reached readsInTurn rejectionStays start).
  - apply machineExpected_lawfulByTextRead.
Qed.

(** Read whole, a text shows what the fold of the machine shows. *)
Lemma foldChunks_after (readsInTurn : ReadsInTurn step result rejection)
    (rejectionStays : RejectionStays step result rejection)
    (start : State) (text : list Character) :
  foldOutputs (foldMore (foldChunks step result rejection start) text)
  = machineExpected step result rejection start text.
Proof.
  pose proof (foldChunks_reached readsInTurn rejectionStays start [text])
    as shown.
  cbn [fold_left concat] in shown. rewrite app_nil_r in shown.
  exact shown.
Qed.

(** The fold of the machine from [start] reads by [oracle] and
    [completable] when the state after each text makes the oracle's
    filling, or a reason where it gives none ([readingIs]); is rejected
    exactly when the text can't be completed ([rejectedIs]); and the oracle
    reads only texts that can be ([onlyCompletable]).
    The first two say what the oracle and the test are. Each of the others
    is needed. In each example, which keeps the other two, the state is
    the chunks read, and the fold, having read the text whole, ends at
    [a], short of the longest prefix the oracle reads:
    - [onlyCompletable]: a text of at most 1 character is its own filling,
      and a longer one makes the filling [x] but is rejected. At [ab], the
      oracle reads [ab], as [x].
    - [readsInTurn]: every text is its own filling, but one that starts
      with [abc] is rejected with a reason, and [ab] read as [a] and then
      [b] makes a reason. At [abc], the oracle reads [ab].
    - [rejectionStays]: every text is its own filling, but exactly [ab] and
      [abcd] are rejected, with a reason. At [abcd], the oracle reads
      [abc]. *)
Theorem foldChunks_readsBy
    (readsInTurn : ReadsInTurn step result rejection)
    (rejectionStays : RejectionStays step result rejection)
    (start : State) (oracle : list Character -> option Filling)
    (completable : list Character -> bool)
    (readingIs : forall (text : list Character) (value : Filling),
       readingAfter step result start text = inr value
       <-> oracle text = Some value)
    (rejectedIs : forall text : list Character,
       isRejected rejection (stateAfter step start text)
       = negb (completable text))
    (onlyCompletable : forall text : list Character,
       completable text = false -> oracle text = None) :
  ReadsBy (foldChunks step result rejection start) oracle completable.
Proof.
  intros text.
  pose proof (foldChunks_after readsInTurn rejectionStays start text)
    as shown.
  unfold runFold. unfold foldOutputs, machineExpected in shown.
  destruct (firstRejected step rejection start text) as [count |]
    eqn:firstIs.
  - (* Some prefix is rejected, the shortest with [count] characters. *)
    pose proof (shortestAccepted_found _ _ _ firstIs)
      as [countBound rejectedThere].
    cbv beta in rejectedThere. unfold isRejected in rejectedThere.
    destruct (rejection (stateAfter step start (firstn count text)))
      as [reason |] eqn:reasonIs; [| discriminate rejectedThere].
    (* No text from that prefix on can be completed. *)
    assert (notAfter : forall more : list Character,
      completable (firstn count text ++ more) = false).
    { intros more. apply negb_true_iff. rewrite <- rejectedIs.
      pose proof (f_equal snd (stateAfter_rejectedStays readsInTurn
        rejectionStays start (firstn count text) more
        ltac:(rewrite reasonIs; discriminate))) as sameRejection.
      cbn [snd stateShown] in sameRejection.
      unfold isRejected. rewrite sameRejection, reasonIs. reflexivity. }
    (* So the oracle reads no prefix that long or longer. *)
    assert (noneLater : forall longer : nat,
      count <= longer -> oracle (firstn longer text) = None).
    { intros longer longerBound. apply onlyCompletable.
      rewrite <- (firstn_skipn count (firstn longer text)), firstn_firstn,
        Nat.min_l by exact longerBound.
      apply notAfter. }
    (* A shorter prefix whose state makes no filling isn't read either. *)
    assert (noneBefore : forall prefixLength upTo : nat,
      prefixLength <= upTo ->
      isFilling (readingAfter step result start
                   (firstn prefixLength (firstn upTo text))) = false ->
      oracle (firstn prefixLength text) = None).
    { intros prefixLength upTo lengthBound noFilling.
      rewrite firstn_firstn, Nat.min_l in noFilling by exact lengthBound.
      destruct (oracle (firstn prefixLength text)) as [value |]
        eqn:valueRead; [| reflexivity].
      apply readingIs in valueRead. rewrite valueRead in noFilling.
      discriminate noFilling. }
    assert (textRejected : completable text = false)
      by (rewrite <- (firstn_skipn count text); apply notAfter).
    (* The rejected prefix's state makes a reason. *)
    assert (noReading : forall value : Filling,
      result (stateAfter step start (firstn count text)) <> inr value).
    { intros value isRead. apply readingIs in isRead.
      rewrite (noneLater count (le_n _)) in isRead. discriminate isRead. }
    rewrite (onlyCompletable _ textRejected), textRejected.
    destruct (fillingBefore step result start count text)
      as [[value endLength] |] eqn:beforeIs;
      injection shown as soFarIs rejectionShown endShown;
      rewrite soFarIs, rejectionShown, endShown.
    + (* It ends at the longest shorter prefix that makes a filling. *)
      split.
      { intros otherValue. split; [| discriminate].
        intros isRead. contradiction (noReading otherValue isRead). }
      split; [discriminate |]. intros _. left. exists value, endLength.
      destruct count as [| shorter]; [discriminate beforeIs |].
      apply pickedFilling_longest_iff in beforeIs
        as (endBound & readThere & noLonger).
      rewrite length_firstn in endBound, noLonger.
      rewrite firstn_firstn, Nat.min_l in readThere by lia.
      split; [lia |]. split; [apply readingIs; exact readThere |].
      split; [| split; reflexivity].
      intros longer longerAfter longerBound.
      destruct (Nat.le_gt_cases (S shorter) longer) as [past | before];
        [exact (noneLater longer past) |].
      apply (noneBefore longer shorter); [lia |]. apply noLonger; lia.
    + (* No prefix makes a filling, so it rejects. *)
      split; [intros otherValue; split; discriminate |].
      split; [discriminate |]. intros _. right.
      split; [| split; [discriminate | reflexivity]].
      intros prefixLength.
      destruct (Nat.le_gt_cases count prefixLength) as [past | before];
        [exact (noneLater _ past) |].
      destruct count as [| shorter]; [lia |].
      apply (noneBefore prefixLength shorter); [lia |].
      apply (proj1 (pickedFilling_none_iff _ _) beforeIs).
      rewrite length_firstn. lia.
  - (* No prefix is rejected, so the text can be completed. *)
    injection shown as soFarIs rejectionShown endShown.
    assert (textCompletable : completable text = true).
    { apply negb_false_iff. rewrite <- rejectedIs.
      pose proof (shortestAccepted_none _ _ (length text) firstIs (le_n _))
        as notRejected.
      cbv beta in notRejected. rewrite firstn_all in notRejected.
      exact notRejected. }
    rewrite soFarIs, rejectionShown, endShown, textCompletable.
    split; [exact (readingIs text) |].
    split; [split; reflexivity | discriminate].
Qed.

End ChunkFoldLaws.

(** ** The folds of machines that read a character at a time *)

Section CharacterMachines.
Context {Character Filling State : Type}.

(** The character step, which leaves a rejected state as it is: the
    library's [readUnlessRejected], inside [foldFilling]. *)
Definition readUnlessRejected (readCharacter : State -> Character -> State)
    (rejection : State -> option (list Character)) (state : State)
    (character : Character) : State :=
  match rejection state with
  | Some _ => state
  | None => readCharacter state character
  end.

(** The chunk step of [foldFilling]: the character step on each
    character in turn, the library's [DT.foldl' readUnlessRejected]. *)
Definition readByCharacters (readCharacter : State -> Character -> State)
    (rejection : State -> option (list Character)) (state : State)
    (chunk : list Character) : State :=
  fold_left (readUnlessRejected readCharacter rejection) chunk state.

(** The library's [foldFilling]: [foldChunks] with the step that reads a
    chunk a character at a time. *)
Definition foldFilling (readCharacter : State -> Character -> State)
    (result : State -> list Character + Filling)
    (rejection : State -> option (list Character)) (start : State)
  : FillingFold Character Filling :=
  foldChunks (readByCharacters readCharacter rejection) result rejection
    start.

(** The machine: its step on a character, the filling a state makes,
    and why a state is rejected. *)
Context (readCharacter : State -> Character -> State)
  (result : State -> list Character + Filling)
  (rejection : State -> option (list Character)).

(** A rejected state is a fixed point of the character step. *)
Lemma readUnlessRejected_rejected (state : State) (character : Character) :
  rejection state <> None ->
  readUnlessRejected readCharacter rejection state character = state.
Proof.
  intros rejected. unfold readUnlessRejected.
  destruct (rejection state); [reflexivity | contradiction rejected;
                                             reflexivity].
Qed.

(** A rejected state is a fixed point of the chunk step. *)
Lemma readByCharacters_rejected (state : State) (chunk : list Character) :
  rejection state <> None ->
  readByCharacters readCharacter rejection state chunk = state.
Proof.
  intros rejected. unfold readByCharacters.
  induction chunk as [| character laterCharacters laterSame] in state,
    rejected |- *; [reflexivity |].
  cbn [fold_left]. rewrite (readUnlessRejected_rejected state character
    rejected).
  exact (laterSame state rejected).
Qed.

(** The chunk step reads in turn: reading two chunks one after the other
    is reading them joined, from any state. *)
Lemma foldFilling_readsInTurn :
  ReadsInTurn (readByCharacters readCharacter rejection) result rejection.
Proof.
  intros state firstChunk secondChunk _ _ _.
  unfold readByCharacters. rewrite fold_left_app. split; reflexivity.
Qed.

(** A rejected state stays as it is. *)
Lemma foldFilling_rejectionStays :
  RejectionStays (readByCharacters readCharacter rejection) result rejection.
Proof.
  intros state chunk rejected _.
  rewrite (readByCharacters_rejected state chunk rejected).
  split; reflexivity.
Qed.

(** The fold of every machine is lawful. *)
Theorem foldFilling_lawful (start : State) :
  Lawful (foldFilling readCharacter result rejection start).
Proof.
  apply foldChunks_lawful;
    [exact foldFilling_readsInTurn | exact foldFilling_rejectionStays].
Qed.

(** The state after a text is the machine's state of the text: the
    character step on each character from the first state, a rejected
    state staying as it is. *)
Lemma stateAfter_machine (start : State) (text : list Character) :
  stateAfter (readByCharacters readCharacter rejection) start text
  = fold_left (readUnlessRejected readCharacter rejection) text start.
Proof. destruct text; reflexivity. Qed.

(** After any pieces, [foldFilling] shows what the fold of the machine
    shows for their text: [machineExpected], whose state after a text is
    the machine's state of the text ([stateAfter_machine]). *)
Theorem foldFilling_showsMachineFold (start : State)
    (pieces : list (list Character)) :
  foldOutputs
    (fold_left foldMore pieces (foldFilling readCharacter result rejection
                                  start))
  = machineExpected (readByCharacters readCharacter rejection) result
      rejection start (concat pieces).
Proof.
  apply foldChunks_reached;
    [exact foldFilling_readsInTurn | exact foldFilling_rejectionStays].
Qed.

(** Read whole, a text shows what the fold of the machine shows. *)
Lemma foldFilling_after (start : State) (text : list Character) :
  foldOutputs (foldMore (foldFilling readCharacter result rejection start)
                 text)
  = machineExpected (readByCharacters readCharacter rejection) result
      rejection start text.
Proof.
  apply foldChunks_after;
    [exact foldFilling_readsInTurn | exact foldFilling_rejectionStays].
Qed.

(** When every rejected state makes a reason, a text whose whole reading
    is a filling has no rejected prefix, and its state makes that
    filling. *)
Lemma machineFilling_unrejected
    (rejectedMakesReason : forall state : State,
       rejection state <> None -> isFilling (result state) = false)
    (start : State) (text : list Character) (value : Filling) :
  runFold (foldFilling readCharacter result rejection start) text
    = inr value ->
  firstRejected (readByCharacters readCharacter rejection) rejection start
    text = None
  /\ result (stateAfter (readByCharacters readCharacter rejection) start
               text) = inr value.
Proof.
  intros runIs. unfold runFold in runIs.
  pose proof (f_equal (fun outputs => fst (fst outputs))
    (foldFilling_after start text)) as soFarIs.
  cbn [fst foldOutputs] in soFarIs. rewrite runIs in soFarIs.
  unfold machineExpected in soFarIs.
  destruct (firstRejected (readByCharacters readCharacter rejection)
              rejection start text) as [count |] eqn:foundIs;
    [exfalso | split; [reflexivity | symmetry; exact soFarIs]].
  (* The shortest rejected prefix makes a reason, and so does the fold. *)
  unfold firstRejected in foundIs.
  destruct (shortestAccepted_found _ _ _ foundIs) as [_ rejectedThere].
  set (rejectedState := stateAfter (readByCharacters readCharacter
                          rejection) start (firstn count text)) in *.
  assert (stateRejected : rejection rejectedState <> None).
  { unfold isRejected in rejectedThere.
    destruct (rejection rejectedState); [discriminate | discriminate
                                         rejectedThere]. }
  pose proof (rejectedMakesReason rejectedState stateRejected)
    as reasonThere.
  destruct (fillingBefore (readByCharacters readCharacter rejection) result
              start count text) as [[endValue endLength] |].
  - cbn [fst] in soFarIs. rewrite <- soFarIs in reasonThere.
    discriminate reasonThere.
  - destruct (rejection rejectedState) as [reason |];
      [discriminate soFarIs | contradiction stateRejected; reflexivity].
Qed.

(** The fold of a machine keeps its fillings when every rejected state
    makes a reason. *)
Theorem foldFilling_keepsFillings
    (rejectedMakesReason : forall state : State,
       rejection state <> None -> isFilling (result state) = false)
    (start : State) :
  KeepsFillings (foldFilling readCharacter result rejection start).
Proof.
  intros text more [value runIs].
  destruct (machineFilling_unrejected rejectedMakesReason start text value
              runIs) as [noneBefore fillingThere].
  rewrite <- (app_nil_r (text ++ more)).
  pose proof (foldFilling_after start (text ++ more)) as shownIs.
  rewrite app_nil_r in *. unfold foldOutputs in shownIs.
  unfold machineExpected in shownIs.
  destruct (firstRejected (readByCharacters readCharacter rejection)
              rejection start (text ++ more)) as [count |] eqn:foundIs.
  2:{ injection shownIs as _ rejectedIs endedIs.
      split; [exact rejectedIs |].
      intros endValue handedBack endedThere. congruence. }
  (* The rejected prefix is longer than the text. *)
  unfold firstRejected in foundIs, noneBefore.
  rewrite (shortestAccepted_after_none _ _ _ noneBefore) in foundIs.
  destruct (find _ (seq 1 (length more))) as [offset |] eqn:offsetIs;
    [| discriminate foundIs].
  injection foundIs as countIs.
  destruct (find_some _ _ offsetIs) as [offsetIn _].
  apply in_seq in offsetIn.
  (* The text itself is a prefix with a filling, shorter than the
     rejected one: the fold ends at it or later. *)
  assert (textIn : In (value, length text)
                     (fillingsOf (readingAfter (readByCharacters
                        readCharacter rejection) result start)
                        (firstn (pred count) (text ++ more)))).
  { apply fillingsOf_in. rewrite length_firstn, length_app.
    split; [lia |].
    rewrite firstn_firstn. replace (Nat.min (length text) (pred count))
      with (length text) by lia.
    rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r.
    exact fillingThere. }
  destruct count as [| shorter]; [lia |]. cbn [pred] in textIn.
  unfold fillingBefore in shownIs.
  destruct (pickedFilling (readingAfter (readByCharacters readCharacter
              rejection) result start) (firstn shorter (text ++ more)) (-1))
    as [[endValue endLength] |] eqn:pickedIs.
  2:{ exfalso.
      assert (someFillings : fillingsOf (readingAfter (readByCharacters
                readCharacter rejection) result start)
                (firstn shorter (text ++ more)) <> [])
        by (intros noFillings; rewrite noFillings in textIn; exact textIn).
      exact (proj2 (pickedFilling_some_iff _ _ (-1)) someFillings
               pickedIs). }
  pose proof (pickedFilling_longest _ _ _ _ pickedIs _ _ textIn)
    as endLonger.
  injection shownIs as _ rejectedIs endedIs.
  split; [exact rejectedIs |].
  intros shownValue handedBack endedThere.
  rewrite endedIs in endedThere. injection endedThere as _ backIs.
  subst handedBack.
  exists (firstn (endLength - length text) more).
  rewrite skipn_app.
  replace (skipn endLength text) with (@nil Character)
    by (symmetry; apply skipn_all2; lia).
  cbn [app]. symmetry. apply firstn_skipn.
Qed.

(** From a state of a text that makes a filling, with no rejected prefix
    as far as more text, the state of the longer text makes a filling,
    when a state that makes a filling steps to one that makes a filling
    or is rejected. *)
Lemma machineState_holds
    (fillingSteps : forall (state : State) (character : Character),
       rejection state = None -> isFilling (result state) = true ->
       rejection (readCharacter state character) <> None
       \/ isFilling (result (readCharacter state character)) = true)
    (start : State) (more text : list Character) :
  isFilling (result (stateAfter (readByCharacters readCharacter rejection)
                       start text)) = true ->
  firstRejected (readByCharacters readCharacter rejection) rejection start
    (text ++ more) = None ->
  isFilling (result (stateAfter (readByCharacters readCharacter rejection)
                       start (text ++ more))) = true.
Proof.
  induction more as [| character laterMore laterHolds] in text |- *;
    intros fillingNow noneRejected; [rewrite app_nil_r; exact fillingNow |].
  replace (text ++ character :: laterMore)
    with ((text ++ [character]) ++ laterMore) in *
    by (rewrite <- app_assoc; reflexivity).
  apply laterHolds; [| exact noneRejected].
  (* Neither the text nor the text with the character is rejected. *)
  unfold firstRejected in noneRejected.
  assert (unrejectedAt : forall count : nat,
    count <= length text + 1 ->
    rejection (fold_left (readUnlessRejected readCharacter rejection)
                 (firstn count ((text ++ [character]) ++ laterMore)) start)
    = None).
  { intros count countBound.
    pose proof (shortestAccepted_none _ _ count noneRejected
      ltac:(rewrite !length_app; cbn [length]; lia)) as notRejected.
    unfold isRejected in notRejected. rewrite stateAfter_machine in
      notRejected.
    destruct (rejection _); [discriminate notRejected | reflexivity]. }
  pose proof (unrejectedAt (length text) ltac:(lia)) as textUnrejected.
  pose proof (unrejectedAt (length text + 1) ltac:(lia)) as nextUnrejected.
  rewrite <- app_assoc, firstn_app, firstn_all, Nat.sub_diag, firstn_O,
    app_nil_r in textUnrejected.
  rewrite firstn_app, firstn_all2, length_app in nextUnrejected
    by (rewrite length_app; cbn [length]; lia).
  cbn [length] in nextUnrejected.
  replace (length text + 1 - (length text + 1)) with 0 in nextUnrejected
    by lia.
  rewrite firstn_O, app_nil_r, fold_left_app in nextUnrejected.
  cbn [fold_left] in nextUnrejected.
  rewrite stateAfter_machine in *. rewrite fold_left_app. cbn [fold_left].
  unfold readUnlessRejected in *. rewrite textUnrejected in *.
  destruct (fillingSteps _ character textUnrejected fillingNow)
    as [stepRejected | stepFilling];
    [contradiction stepRejected | exact stepFilling].
Qed.

(** The fold of a machine holds its fillings when every rejected state
    makes a reason, and a state that makes a filling steps to one that
    makes a filling or is rejected. *)
Theorem foldFilling_holdsFillings
    (rejectedMakesReason : forall state : State,
       rejection state <> None -> isFilling (result state) = false)
    (fillingSteps : forall (state : State) (character : Character),
       rejection state = None -> isFilling (result state) = true ->
       rejection (readCharacter state character) <> None
       \/ isFilling (result (readCharacter state character)) = true)
    (start : State) :
  HoldsFillings (foldFilling readCharacter result rejection start).
Proof.
  split; [exact (foldFilling_keepsFillings rejectedMakesReason start) |].
  intros text more [value runIs].
  destruct (machineFilling_unrejected rejectedMakesReason start text value
              runIs) as [noneBefore fillingThere].
  pose proof (foldFilling_after start (text ++ more)) as shownIs.
  unfold foldOutputs in shownIs.
  destruct (firstRejected (readByCharacters readCharacter rejection)
              rejection start (text ++ more)) as [count |] eqn:foundIs.
  - (* A rejected prefix: the fold has ended, as it keeps the filling. *)
    left. intros notEnded.
    destruct (foldFilling_keepsFillings rejectedMakesReason start text more
                (ex_intro _ value runIs)) as [notRejected _].
    unfold machineExpected in shownIs. rewrite foundIs in shownIs.
    cbv zeta in shownIs.
    unfold firstRejected in foundIs.
    destruct (shortestAccepted_found _ _ _ foundIs) as [_ rejectedThere].
    unfold isRejected in rejectedThere.
    destruct (fillingBefore _ _ _ _ _) as [[endValue endLength] |].
    + injection shownIs as _ _ endedIs. congruence.
    + destruct (rejection _) as [reason |];
        [| discriminate rejectedThere].
      injection shownIs as _ rejectedIs _. congruence.
  - right. unfold runFold.
    unfold machineExpected in shownIs. rewrite foundIs in shownIs.
    injection shownIs as soFarIs _ _. rewrite soFarIs.
    pose proof (machineState_holds fillingSteps start more text
      ltac:(rewrite fillingThere; reflexivity) foundIs) as holdsThere.
    destruct (result (stateAfter (readByCharacters readCharacter rejection)
                        start (text ++ more))) as [reason | longerValue];
      [discriminate holdsThere | exists longerValue; reflexivity].
Qed.

End CharacterMachines.

(** ** Folds that keep their whole text *)

Section WholeFolds.
Context {Character Filling : Type}.

(** The library's [wholeFold]: keeps every chunk, and parses all the
    text read with [parser]. *)
Definition wholeFold (parser : list Character -> list Character + Filling)
  : FillingFold Character Filling :=
  foldChunks keepChunk (fun chunks => parser (concatReversed chunks))
    (fun _ => None) [].

(** The parser of a whole fold. *)
Context (parser : list Character -> list Character + Filling).

(** Its step reads in turn: two chunks kept join as one. *)
Lemma wholeFold_readsInTurn :
  ReadsInTurn keepChunk (fun chunks => parser (concatReversed chunks))
    (fun _ : list (list Character) => None).
Proof.
  intros chunks firstChunk secondChunk _ _ _.
  rewrite keepChunk_joined. split; reflexivity.
Qed.

(** No state is rejected, so a rejected one stays as it is. *)
Lemma wholeFold_rejectionStays :
  RejectionStays keepChunk (fun chunks => parser (concatReversed chunks))
    (fun _ : list (list Character) => None).
Proof. intros chunks chunk rejected. contradiction rejected. reflexivity.
Qed.

(** A whole fold is lawful, for every parser. *)
Theorem wholeFold_lawful : Lawful (wholeFold parser).
Proof.
  apply foldChunks_lawful;
    [exact wholeFold_readsInTurn | exact wholeFold_rejectionStays].
Qed.

(** After any pieces, a whole fold shows its parser's reading of their
    text, and has neither rejected nor ended. *)
Theorem wholeFold_shows (pieces : list (list Character)) :
  foldOutputs (fold_left foldMore pieces (wholeFold parser))
  = (parser (concat pieces), None, None).
Proof.
  unfold wholeFold.
  rewrite (foldChunks_reached _ _ _ wholeFold_readsInTurn
             wholeFold_rejectionStays).
  unfold machineExpected, firstRejected, shortestAccepted.
  (* No prefix is rejected. *)
  assert (noneFound : forall counts : list nat,
    find (fun count =>
            isRejected (fun _ : list (list Character) =>
                          @None (list Character))
              (stateAfter keepChunk [] (firstn count (concat pieces))))
      counts = None).
  { intros counts. induction counts as [| count laterCounts laterNone];
      [reflexivity | exact laterNone]. }
  rewrite noneFound.
  destruct (concat pieces) as [| character laterCharacters];
    [reflexivity |].
  unfold stateAfter, keepChunk, concatReversed. cbn [rev app concat].
  rewrite app_nil_r. reflexivity.
Qed.

End WholeFolds.

(** The library's [textFold]: every text is its own filling. *)
Definition textFold {Character : Type} : FillingFold Character (list Character)
  := wholeFold inr.

(** [textFold] is lawful. *)
Theorem textFold_lawful {Character : Type} :
  Lawful (@textFold Character).
Proof. apply wholeFold_lawful. Qed.

(** ** Folds that check their text and keep it *)

Section SpanFolds.
Context {Character : Type}.

(** Where a span filling has got to: its non-empty chunks so far, latest
    first, or why it is rejected. The library's [SpanReading]. *)
Inductive SpanReading : Type :=
  (** Every character so far passes the test. *)
  | SpanRead (chunks : list (list Character))
  (** A character failed the test, for this reason. *)
  | SpanRejected (reason : list Character).

(** The step on a chunk: keeps it when each of its characters passes
    [accepts], and rejects at the first that doesn't, with the reason
    [unexpected] gives for it. The library's [readChunk] in [spanFold],
    whose reason is [unexpectedCharacter character description]. *)
Definition spanStep (accepts : Character -> bool)
    (unexpected : Character -> list Character)
    (state : SpanReading) (chunk : list Character) : SpanReading :=
  match state with
  | SpanRead chunks =>
      match chunk with
      | [] => SpanRead chunks
      | _ :: _ =>
          match find (fun character => negb (accepts character)) chunk with
          | None => SpanRead (keepChunk chunks chunk)
          | Some character => SpanRejected (unexpected character)
          end
      end
  | SpanRejected reason => SpanRejected reason
  end.

(** The filling a span state makes: its text, or [missing], the reason
    for the empty text, or why it is rejected. The library's [result] in
    [spanFold], where [missing] is ["expecting " <> description]. *)
Definition spanResult (missing : list Character) (state : SpanReading)
  : list Character + list Character :=
  match state with
  | SpanRead [] => inl missing
  | SpanRead chunks => inr (concatReversed chunks)
  | SpanRejected reason => inl reason
  end.

(** Why a span state is rejected, if it is: the library's [rejection] in
    [spanFold]. *)
Definition spanRejection (state : SpanReading) : option (list Character) :=
  match state with
  | SpanRead _ => None
  | SpanRejected reason => Some reason
  end.

(** The library's [spanFold]: a non-empty text whose every character
    passes [accepts]. *)
Definition spanFold (missing : list Character)
    (accepts : Character -> bool)
    (unexpected : Character -> list Character)
  : FillingFold Character (list Character) :=
  foldChunks (spanStep accepts unexpected) (spanResult missing)
    spanRejection (SpanRead []).

(** The library's [nonEmptyFold]: any text but the empty one. No
    character fails its test, so [unexpected] is never asked. *)
Definition nonEmptyFold (missing : list Character)
    (unexpected : Character -> list Character)
  : FillingFold Character (list Character) :=
  spanFold missing (fun _ => true) unexpected.

(** The span step reads in turn: the first character that fails the test
    in two joined chunks is the first chunk's, or else the second's; and
    with none, two chunks kept join as one. *)
Lemma spanStep_readsInTurn (missing : list Character)
    (accepts : Character -> bool)
    (unexpected : Character -> list Character) :
  ReadsInTurn (spanStep accepts unexpected) (spanResult missing)
    spanRejection.
Proof.
  intros [chunks | reason] firstChunk secondChunk notRejected firstNonEmpty
    secondNonEmpty; [| discriminate notRejected].
  destruct firstChunk as [| firstCharacter firstLater];
    [contradiction firstNonEmpty; reflexivity |].
  destruct secondChunk as [| secondCharacter secondLater];
    [contradiction secondNonEmpty; reflexivity |].
  unfold spanStep. cbn [app]. rewrite app_comm_cons.
  destruct (find (fun character => negb (accepts character))
              (firstCharacter :: firstLater)) as [failing |] eqn:firstIs.
  - rewrite (find_app_found _ _ _ _ firstIs). split; reflexivity.
  - rewrite (find_app_none _ _ _ (find_none _ _ firstIs)).
    destruct (find (fun character => negb (accepts character))
                (secondCharacter :: secondLater)); [split; reflexivity |].
    split; [| reflexivity].
    exact (f_equal inr (keepChunk_joined chunks _ _)).
Qed.

(** A rejected span state stays as it is. *)
Lemma spanStep_rejectionStays (missing : list Character)
    (accepts : Character -> bool)
    (unexpected : Character -> list Character) :
  RejectionStays (spanStep accepts unexpected) (spanResult missing)
    spanRejection.
Proof.
  intros [chunks | reason] chunk rejected _;
    [contradiction rejected; reflexivity | split; reflexivity].
Qed.

(** [spanFold] is lawful, for every test and any reasons. *)
Theorem spanFold_lawful (missing : list Character)
    (accepts : Character -> bool)
    (unexpected : Character -> list Character) :
  Lawful (spanFold missing accepts unexpected).
Proof.
  apply foldChunks_lawful;
    [apply spanStep_readsInTurn | apply spanStep_rejectionStays].
Qed.

(** [nonEmptyFold] is lawful, for any reasons. *)
Theorem nonEmptyFold_lawful (missing : list Character)
    (unexpected : Character -> list Character) :
  Lawful (nonEmptyFold missing unexpected).
Proof. apply spanFold_lawful. Qed.

(** What a span fold with the test [accepts] reads: a non-empty text whose
    every character passes, as itself. The tests' [expectedSpan]. *)
Definition expectedSpan (accepts : Character -> bool)
    (text : list Character) : option (list Character) :=
  match text with
  | [] => None
  | _ :: _ => if forallb accepts text then Some text else None
  end.

(** What [nonEmptyFold] reads: any text but the empty one, as itself. The
    tests' [expectedNonEmpty]. *)
Definition expectedNonEmpty (text : list Character)
  : option (list Character) :=
  match text with
  | [] => None
  | _ :: _ => Some text
  end.

(** The state a span fold reaches on a text read whole: the text as its
    only chunk, or no chunk for the empty text, when every character
    passes the test; and rejected when one fails. *)
Lemma spanState_after (accepts : Character -> bool)
    (unexpected : Character -> list Character) (text : list Character) :
  match stateAfter (spanStep accepts unexpected) (SpanRead []) text with
  | SpanRead chunks =>
      forallb accepts text = true
      /\ chunks = match text with [] => [] | _ :: _ => [text] end
  | SpanRejected _ => forallb accepts text = false
  end.
Proof.
  destruct text as [| character laterCharacters]; [split; reflexivity |].
  unfold stateAfter, spanStep.
  destruct (find _ _) as [failing |] eqn:failingIs.
  - apply find_some in failingIs as [failingIn fails].
    apply negb_true_iff in fails.
    apply not_true_iff_false. intros allPass.
    rewrite (proj1 (forallb_forall _ _) allPass failing failingIn) in fails.
    discriminate fails.
  - split; [| reflexivity]. apply forallb_forall.
    intros passing passingIn. apply negb_false_iff.
    exact (find_none _ _ failingIs passing passingIn).
Qed.

(** [spanFold] reads what it should and stops at once, for every test and
    any reasons: it reads the non-empty texts whose every character passes,
    and a text can be completed while every character passes. *)
Theorem spanFold_readsBy (missing : list Character)
    (accepts : Character -> bool)
    (unexpected : Character -> list Character) :
  ReadsBy (spanFold missing accepts unexpected) (expectedSpan accepts)
    (forallb accepts).
Proof.
  apply foldChunks_readsBy;
    [apply spanStep_readsInTurn | apply spanStep_rejectionStays | | |].
  - intros text value. unfold readingAfter, expectedSpan.
    pose proof (spanState_after accepts unexpected text) as stateIs.
    destruct (stateAfter _ _ text) as [chunks | reason].
    + destruct stateIs as [allPass ->]. rewrite allPass.
      destruct text; [split; discriminate |].
      cbn [spanResult]. unfold concatReversed. cbn [rev app concat].
      rewrite app_nil_r.
      split; intros same; injection same as <-; reflexivity.
    + rewrite stateIs. destruct text; split; discriminate.
  - intros text.
    pose proof (spanState_after accepts unexpected text) as stateIs.
    unfold isRejected.
    destruct (stateAfter _ _ text) as [chunks | reason];
      cbn [spanRejection];
      [rewrite (proj1 stateIs) | rewrite stateIs]; reflexivity.
  - intros text someFails. unfold expectedSpan. rewrite someFails.
    destruct text; reflexivity.
Qed.

(** [nonEmptyFold] reads any text but the empty one, for any reasons, and
    never rejects or ends: every text can be completed. *)
Theorem nonEmptyFold_readsBy (missing : list Character)
    (unexpected : Character -> list Character) :
  ReadsBy (nonEmptyFold missing unexpected) expectedNonEmpty
    (fun _ => true).
Proof.
  intros text.
  destruct (spanFold_readsBy missing (fun _ => true) unexpected text)
    as (readingIs & readsOn & _).
  assert (allPass : forallb (fun _ : Character => true) text = true)
    by (apply forallb_forall; reflexivity).
  unfold expectedSpan in readingIs. rewrite allPass in readingIs, readsOn.
  split; [exact readingIs |]. split; [exact readsOn | discriminate].
Qed.

(** [spanFold] holds its fillings, so it keeps them too, for every test and
    any reasons: past a non-empty text, one whose every character passes is
    not empty either. *)
Theorem spanFold_holdsFillings (missing : list Character)
    (accepts : Character -> bool)
    (unexpected : Character -> list Character) :
  HoldsFillings (spanFold missing accepts unexpected).
Proof.
  apply (readsBy_holdsFillings _ _ _
           (spanFold_readsBy missing accepts unexpected)).
  intros [| first laterCharacters] more textRead canComplete;
    [contradiction textRead; reflexivity |].
  unfold expectedSpan. cbn [app] in *. rewrite canComplete. discriminate.
Qed.

(** [nonEmptyFold] holds its fillings, so it keeps them too, for any
    reasons. *)
Theorem nonEmptyFold_holdsFillings (missing : list Character)
    (unexpected : Character -> list Character) :
  HoldsFillings (nonEmptyFold missing unexpected).
Proof. apply spanFold_holdsFillings. Qed.

End SpanFolds.

(** ** The fold of one character *)

Section CharFolds.
Context {Character : Type}.

(** Where a one-character filling has got to: the library's
    [CharReading]. *)
Inductive CharReading : Type :=
  (** Nothing is read yet. *)
  | CharNone
  (** One character is read. *)
  | CharRead (character : Character)
  (** A second character was read, for this reason. *)
  | CharRejected (reason : list Character).

(** The step on a character: keeps the first, and rejects at the second,
    with the reason [unexpected] gives for it. The library's
    [readCharacter] in [charFold], whose reason is
    [unexpectedCharacter character "the end"]. *)
Definition charStep (unexpected : Character -> list Character)
    (state : CharReading) (character : Character) : CharReading :=
  match state with
  | CharNone => CharRead character
  | CharRead _ => CharRejected (unexpected character)
  | CharRejected reason => CharRejected reason
  end.

(** The filling a state makes: its character, or [missing], the reason
    for the empty text, or why it is rejected. The library's [result] in
    [charFold], where [missing] is ["expecting a character"]. *)
Definition charResult (missing : list Character) (state : CharReading)
  : list Character + Character :=
  match state with
  | CharNone => inl missing
  | CharRead character => inr character
  | CharRejected reason => inl reason
  end.

(** Why a state is rejected, if it is: the library's [rejection] in
    [charFold]. *)
Definition charRejection (state : CharReading) : option (list Character) :=
  match state with
  | CharRejected reason => Some reason
  | _ => None
  end.

(** The library's [charFold]: exactly one character. *)
Definition charFold (missing : list Character)
    (unexpected : Character -> list Character)
  : FillingFold Character Character :=
  foldFilling (charStep unexpected) (charResult missing) charRejection
    CharNone.

(** What [charFold] reads: a text of one character, as that character. The
    tests' [expectedChar]. *)
Definition expectedChar (text : list Character) : option Character :=
  match text with
  | [only] => Some only
  | _ => None
  end.

(** The state after a text: a second character rejects it, with the reason
    for that character, whatever follows. *)
Lemma charState_after (unexpected : Character -> list Character)
    (text : list Character) :
  stateAfter (readByCharacters (charStep unexpected) charRejection) CharNone
    text
  = match text with
    | [] => CharNone
    | [only] => CharRead only
    | _ :: second :: _ => CharRejected (unexpected second)
    end.
Proof.
  destruct text as [| first [| second laterCharacters]];
    [reflexivity | reflexivity |].
  exact (readByCharacters_rejected (charStep unexpected) charRejection
    (CharRejected (unexpected second)) laterCharacters ltac:(discriminate)).
Qed.

(** [charFold] reads what it should and stops at once, for any reasons: it
    reads the texts of one character, and a text can be completed while it
    has at most one. *)
Theorem charFold_readsBy (missing : list Character)
    (unexpected : Character -> list Character) :
  ReadsBy (charFold missing unexpected) expectedChar
    (fun text => length text <=? 1).
Proof.
  apply foldChunks_readsBy;
    [apply foldFilling_readsInTurn | apply foldFilling_rejectionStays | | |].
  - intros text value. unfold readingAfter. rewrite charState_after.
    destruct text as [| first [| second laterCharacters]]; cbn;
      split; intros same; try discriminate same;
      injection same as <-; reflexivity.
  - intros text. rewrite charState_after.
    destruct text as [| first [| second laterCharacters]]; reflexivity.
  - intros [| first [| second laterCharacters]] tooLong;
      [discriminate tooLong | discriminate tooLong | reflexivity].
Qed.

(** [charFold] holds its fillings, so it keeps them too, for any reasons:
    past a text of one character, only that text can be completed. *)
Theorem charFold_holdsFillings (missing : list Character)
    (unexpected : Character -> list Character) :
  HoldsFillings (charFold missing unexpected).
Proof.
  apply (readsBy_holdsFillings _ _ _ (charFold_readsBy missing unexpected)).
  intros [| only [| second laterCharacters]] more textRead canComplete;
    [contradiction textRead; reflexivity | | contradiction textRead;
                                             reflexivity].
  destruct more; [discriminate | discriminate canComplete].
Qed.

End CharFolds.

Section KeptTextFolds.
Context {Character Filling CharacterState : Type}.

(** The automaton's step on a character, what a state that isn't
    rejected makes of the text read, and why a state is rejected. *)
Context (readCharacter : CharacterState -> Character -> CharacterState)
  (convertOf : CharacterState -> list Character -> list Character + Filling)
  (rejectionOf : CharacterState -> option (list Character)).

(** The step on a chunk of a fold that keeps the text it reads beside
    the state of its automaton: the automaton reads the chunk a
    character at a time, and the chunk is kept. The library's
    [readChunk] in [realFloatFold], on its [FloatReading] as a pair. *)
Definition keptTextStep (state : CharacterState * list (list Character))
    (chunk : list Character) : CharacterState * list (list Character) :=
  (readByCharacters readCharacter rejectionOf (fst state) chunk,
   keepChunk (snd state) chunk).

(** The filling a state makes: a rejected state gives its reason, and any
    other converts the text read. The library's [result] in
    [realFloatFold]. *)
Definition keptTextResult (state : CharacterState * list (list Character))
  : list Character + Filling :=
  match rejectionOf (fst state) with
  | Some reason => inl reason
  | None => convertOf (fst state) (concatReversed (snd state))
  end.

(** Why a state is rejected, if it is: its automaton's reason. The
    library's [rejection] in [realFloatFold]. *)
Definition keptTextRejection (state : CharacterState * list (list Character))
  : option (list Character) :=
  rejectionOf (fst state).

(** The library's [realFloatFold], over any automaton and any
    conversion, from the automaton's first state. *)
Definition realFloatFold (start : CharacterState)
  : FillingFold Character Filling :=
  foldChunks keptTextStep keptTextResult keptTextRejection (start, []).

(** The step reads in turn: the automaton reads a character at a time,
    and two chunks kept join as one. *)
Lemma keptTextStep_readsInTurn :
  ReadsInTurn keptTextStep keptTextResult keptTextRejection.
Proof.
  intros state firstChunk secondChunk _ _ _.
  unfold keptTextResult, keptTextRejection, keptTextStep. cbn [fst snd].
  rewrite keepChunk_joined. unfold readByCharacters.
  rewrite fold_left_app. split; reflexivity.
Qed.

(** A rejected state keeps its automaton's state, and so its reason,
    whatever text is kept beside it. *)
Lemma keptTextStep_rejectionStays :
  RejectionStays keptTextStep keptTextResult keptTextRejection.
Proof.
  intros state chunk rejected _. unfold keptTextRejection in rejected.
  unfold keptTextResult, keptTextRejection, keptTextStep. cbn [fst snd].
  rewrite (readByCharacters_rejected _ _ _ chunk rejected).
  destruct (rejectionOf (fst state));
    [split; reflexivity | contradiction rejected; reflexivity].
Qed.

(** [realFloatFold] is lawful, for every automaton, every conversion and
    every first state. *)
Theorem realFloatFold_lawful (start : CharacterState) :
  Lawful (realFloatFold start).
Proof.
  apply foldChunks_lawful;
    [exact keptTextStep_readsInTurn | exact keptTextStep_rejectionStays].
Qed.

End KeptTextFolds.

(** ** Each hypothesis is needed

    Two machines over [ascii], each keeping one hypothesis of
    [foldChunks_lawful] and breaking the other, and so the first law.
    Their computations are also the worked examples of the translation:
    the experiment [machine-fold-examples] evaluates the same machines on
    the same pieces with the library's [foldChunks], with the same
    results. They end in both of [foldChunks]' ways: inside the chunk
    that rejects, found by [latestWithin], and at an earlier chunk, the
    last complete point. *)

Module MachineFoldExamples.
Import Ascii String.
Import FoldExamples.

(** A machine whose step looks at whole chunks: its state is the text
    read, or none once a chunk of more than three characters is read. *)
Definition chunkBoundaryStep (state : option (list ascii))
    (chunk : list ascii) : option (list ascii) :=
  match state with
  | Some textRead =>
      if Nat.ltb 3 (List.length chunk) then None
      else Some (textRead ++ chunk)
  | None => None
  end.

(** Each state's filling is its text; the rejected state makes the
    reason [long]. *)
Definition chunkBoundaryResult (state : option (list ascii))
  : list ascii + list ascii :=
  match state with
  | Some textRead => inr textRead
  | None => inl (textOf "long")
  end.

(** Only the state of none is rejected, with the reason [long]. *)
Definition chunkBoundaryRejection (state : option (list ascii))
  : option (list ascii) :=
  match state with
  | Some _ => None
  | None => Some (textOf "long")
  end.

(** The fold of the machine that looks at whole chunks. *)
Definition chunkBoundaryFold : FillingFold ascii (list ascii) :=
  foldChunks chunkBoundaryStep chunkBoundaryResult chunkBoundaryRejection
    (Some []).

(** Its rejected state stays as it is. *)
Lemma chunkBoundary_rejectionStays :
  RejectionStays chunkBoundaryStep chunkBoundaryResult
    chunkBoundaryRejection.
Proof.
  intros [textRead |] chunk rejected _;
    [contradiction rejected; reflexivity | split; reflexivity].
Qed.

(** Read whole, [abcd] is a chunk of four characters: the fold ends
    inside it at [abc], the latest prefix before the rejection, handing
    back [d]. Read as [ab] and [cd], no chunk is too long, and the fold
    reads on. *)
Example chunkBoundary_cut :
  (foldOutputs (foldMore chunkBoundaryFold (textOf "abcd")),
   foldOutputs (foldMore (foldMore chunkBoundaryFold (textOf "ab"))
                  (textOf "cd")))
  = ((inl (textOf "long"), None, Some (textOf "abc", textOf "d")),
     (inr (textOf "abcd"), None, None)).
Proof. reflexivity. Qed.

(** So a step that doesn't read in turn can break the first law, though
    its rejected state stays as it is. *)
Theorem readsInTurn_needed : ~ Lawful chunkBoundaryFold.
Proof.
  intros lawful.
  destruct (lawful [textOf "ab"] (textOf "cd")) as [chunking _].
  (* Both sides compute, as in the example above. *)
  vm_compute in chunking. discriminate chunking.
Qed.

(** Whether a text holds a z. *)
Definition holdsZ (text : list ascii) : bool :=
  existsb (fun character => if ascii_dec character "z"%char then true
                            else false) text.

(** The text read, kept as its chunks, is its filling, as in
    [textFold]. *)
Definition changingRejectedResult (chunks : list (list ascii))
  : list ascii + list ascii :=
  inr (concatReversed chunks).

(** A state is rejected, with the reason [z], once its text holds a
    z. *)
Definition changingRejectedRejection (chunks : list (list ascii))
  : option (list ascii) :=
  if holdsZ (concatReversed chunks) then Some (textOf "z") else None.

(** The fold of the machine whose rejected states change: each keeps
    reading the chunks, so its filling grows. *)
Definition changingRejectedFold : FillingFold ascii (list ascii) :=
  foldChunks keepChunk changingRejectedResult changingRejectedRejection [].

(** Its step reads in turn: the state is the text read. *)
Lemma changingRejected_readsInTurn :
  ReadsInTurn keepChunk changingRejectedResult changingRejectedRejection.
Proof.
  intros chunks firstChunk secondChunk _ _ _.
  unfold changingRejectedResult, changingRejectedRejection.
  rewrite keepChunk_joined. split; reflexivity.
Qed.

(** Read whole, [azb] ends at [a], with the whole reading [azb]. Read as
    [az] and [b], it ends at [a] inside the first chunk, whose state
    makes [az], and that stays its whole reading. Read as [a] and [zb],
    it ends at [a], the last complete point before the chunk that
    rejects, as it does read whole. *)
Example changingRejected_cut :
  (foldOutputs (foldMore changingRejectedFold (textOf "azb")),
   foldOutputs (foldMore (foldMore changingRejectedFold (textOf "az"))
                  (textOf "b")),
   foldOutputs (foldMore (foldMore changingRejectedFold (textOf "a"))
                  (textOf "zb")))
  = ((inr (textOf "azb"), None, Some (textOf "a", textOf "zb")),
     (inr (textOf "az"), None, Some (textOf "a", textOf "zb")),
     (inr (textOf "azb"), None, Some (textOf "a", textOf "zb"))).
Proof. reflexivity. Qed.

(** So a rejected state that changes can break the first law, though the
    step reads in turn. *)
Theorem rejectionStays_needed : ~ Lawful changingRejectedFold.
Proof.
  intros lawful.
  destruct (lawful [textOf "az"] (textOf "b")) as [chunking _].
  (* Both sides compute, as in the example above. *)
  vm_compute in chunking. discriminate chunking.
Qed.

End MachineFoldExamples.

(** ** A worked example of the span fold

    The experiment [validatefold-rejection] evaluates the library's
    [spanFold] with the same test and description on the same pieces,
    with the same results. *)

Module SpanFoldExamples.
Import Ascii String.
Import FoldExamples.

(** The library's message for a character that is not what
    [description] says. *)
Definition unexpectedCharacter (description : list ascii)
    (character : ascii) : list ascii :=
  (textOf "unexpected '" ++ [character] ++ textOf "', expecting "
     ++ description)%list.

(** The library's [spanFold] with the description [a or b], and the test
    for those letters. *)
Definition lettersAB : FillingFold ascii (list ascii) :=
  spanFold (textOf "expecting a or b") (memberOf (textOf "ab"))
    (unexpectedCharacter (textOf "a or b")).

(** A run of a's and b's ends before an x, and hands back the x, with
    what is read after it. *)
Example span_cut :
  (foldOutputs (foldMore lettersAB (textOf "ab")),
   foldOutputs (foldMore lettersAB (textOf "abx")),
   foldOutputs (foldMore (foldMore lettersAB (textOf "abx")) (textOf "yz")))
  = ((inr (textOf "ab"), None, None),
     (inl (textOf "unexpected 'x', expecting a or b"), None,
      Some (textOf "ab", textOf "x")),
     (inl (textOf "unexpected 'x', expecting a or b"), None,
      Some (textOf "ab", textOf "xyz"))).
Proof. reflexivity. Qed.

End SpanFoldExamples.

(** ** A worked example of the character fold

    The experiment [machine-fold-examples] evaluates the library's
    [charFold] on the same pieces, with the same results. *)

Module CharFoldExamples.
Import Ascii String.
Import FoldExamples SpanFoldExamples.

(** The library's [charFold], with its messages. *)
Definition oneCharacter : FillingFold ascii ascii :=
  charFold (textOf "expecting a character")
    (unexpectedCharacter (textOf "the end")).

(** One character reads on, as the filling; a second one ends the fold
    before it, and is handed back. *)
Example char_cut :
  (foldOutputs (foldMore oneCharacter (textOf "a")),
   foldOutputs (foldMore oneCharacter (textOf "ab")))
  = ((inr "a"%char, None, None),
     (inl (textOf "unexpected 'b', expecting the end"), None,
      Some ("a"%char, textOf "b"))).
Proof. reflexivity. Qed.

End CharFoldExamples.
