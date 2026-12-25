(** * Soundness of the normal form

    A normal form flattens to tokens: a separator for text that is not a
    unit and for a filled or plugged hole, one token for an empty hole,
    and one for an undefined hole. An expression is sound when its
    tokens hold no undefined hole and no two adjacent empty holes. This
    file proves that every expression the public API builds is sound,
    from [reachable_wellFormed] of [HoleyExp.PublicExpressions]. No law
    of the text type is needed: only [isUnit]. It also proves that no run
    of [normalize expression] holds two adjacent empty holes
    ([normalize_noAdjacentEmpty]).

    The names follow the test that checks the same claim in the library:
    [Tok], [tok] and [tokens], with [isUnit] where the test uses
    [Data.Text.null].

    Type parameters: [Text] is the type of the text between holes, and
    [Filling] the type of the fillings. *)

From Stdlib Require Import List Bool String NArith.
From HoleyExp Require Import HExp Reachable PublicExpressions Normalize.
Import ListNotations.

(** ** Tokens *)

(** A token of a flattened normal form. *)
Inductive Tok : Type :=
(** An empty hole. *)
| TEmpty
(** Text that is not a unit, or a filled or plugged hole. *)
| TSep
(** A hole the props don't define. *)
| TUndef.

(** The token of a normal hole. *)
Definition tok {Filling : Type} (hole : NHole Filling) : Tok :=
  match hole with
  | NEmpty _ => TEmpty
  | NFilled _ _ => TSep
  | NPlugged _ _ => TSep
  | NUndef _ => TUndef
  end.

(** No two consecutive tokens are both [TEmpty]. *)
Fixpoint NoAdjacentEmpty (tokenList : list Tok) : Prop :=
  match tokenList with
  | [] => True
  | TEmpty :: TEmpty :: _ => False
  | _ :: later => NoAdjacentEmpty later
  end.

(** A token followed by a list has no adjacent empty tokens when the
    list has none, and an empty token is not followed by another. *)
Lemma noAdjacentEmpty_cons (token : Tok) (later : list Tok) :
  NoAdjacentEmpty (token :: later)
  <-> NoAdjacentEmpty later
      /\ (token = TEmpty -> hd_error later <> Some TEmpty).
Proof.
  destruct token, later as [| [] laterRest]; cbn; intuition congruence.
Qed.

(** Two lists with no adjacent empty tokens join into one, when the
    second does not start with an empty token. *)
Lemma noAdjacentEmpty_app (first second : list Tok) :
  NoAdjacentEmpty first -> NoAdjacentEmpty second ->
  hd_error second <> Some TEmpty -> NoAdjacentEmpty (first ++ second).
Proof.
  induction first as [| token later laterJoins];
    intros firstOk secondOk secondHead; cbn [app].
  - exact secondOk.
  - apply noAdjacentEmpty_cons in firstOk as [laterOk tokenOk].
    apply noAdjacentEmpty_cons. split.
    + exact (laterJoins laterOk secondOk secondHead).
    + intros tokenEmpty.
      destruct later as [| next laterRest]; cbn [app].
      * exact secondHead.
      * exact (tokenOk tokenEmpty).
Qed.

(** ** Merging *)

Section Merging.
Context {Filling : Type}.

(** [mergeAfter], for either flag, leaves no adjacent empty holes, and
    after an empty hole it does not start with one. *)
Lemma mergeAfter_noAdjacentEmpty (afterEmpty : bool)
    (holes : list (NHole Filling)) :
  NoAdjacentEmpty (map tok (mergeAfter afterEmpty holes))
  /\ (afterEmpty = true ->
        hd_error (map tok (mergeAfter afterEmpty holes)) <> Some TEmpty).
Proof.
  revert afterEmpty.
  induction holes as [| hole later laterMerged]; intros afterEmpty.
  - split; [exact I | intros _ headIs; discriminate headIs].
  - destruct hole as [holeIndex | holeIndex filling | holeIndex filling
                     | holeIndex];
      [destruct afterEmpty |..]; cbn [mergeAfter map tok].
    1: exact (laterMerged true).
    1: { destruct (laterMerged true) as [laterOk laterHead].
         split; [| intros afterIsTrue; discriminate afterIsTrue].
         apply noAdjacentEmpty_cons.
         split; [exact laterOk | intros _; exact (laterHead eq_refl)]. }
    (* A filled, plugged or undefined hole is kept, and is not empty. *)
    all: destruct (laterMerged false) as [laterOk _];
      split; [| intros _ headIs; discriminate headIs];
      apply noAdjacentEmpty_cons;
      split; [exact laterOk | intros tokenEmpty; discriminate tokenEmpty].
Qed.

(** Every hole [mergeAfter] keeps is in its input. *)
Lemma mergeAfter_incl (afterEmpty : bool) (holes : list (NHole Filling))
    (hole : NHole Filling) :
  In hole (mergeAfter afterEmpty holes) -> In hole holes.
Proof.
  revert afterEmpty.
  induction holes as [| first later laterIncl]; intros afterEmpty.
  - intros inMerged. exact inMerged.
  - destruct first as [holeIndex | holeIndex filling | holeIndex filling
                      | holeIndex];
      [destruct afterEmpty |..]; cbn [mergeAfter In]; intros inMerged.
    1: right; exact (laterIncl true inMerged).
    1: destruct inMerged as [isFirst | inLater];
         [left; exact isFirst | right; exact (laterIncl true inLater)].
    (* A filled, plugged or undefined hole is kept in place. *)
    all: destruct inMerged as [isFirst | inLater];
      [left; exact isFirst | right; exact (laterIncl false inLater)].
Qed.

(** Merging leaves no two adjacent empty holes. *)
Lemma merge_noAdjacentEmpty (holes : list (NHole Filling)) :
  NoAdjacentEmpty (map tok (merge holes)).
Proof. exact (proj1 (mergeAfter_noAdjacentEmpty false holes)). Qed.

(** Merging keeps the head. *)
Lemma merge_head (holes : list (NHole Filling)) :
  hd_error (merge holes) = hd_error holes.
Proof. destruct holes as [| [] later]; reflexivity. Qed.

(** Merging adds no hole. *)
Lemma merge_incl (holes : list (NHole Filling)) (hole : NHole Filling) :
  In hole (merge holes) -> In hole holes.
Proof. exact (mergeAfter_incl false holes hole). Qed.

End Merging.

(** ** Soundness *)

Section SoundExpressions.
Context {Text : Type} `{TextMonoid Text} {Filling : Type}.

(** A separator, unless the text is a unit. *)
Definition textTokens (text : Text) : list Tok :=
  if isUnit text then [] else [TSep].

(** A normal form, flattened to tokens. *)
Fixpoint tokens (normal : NExp Text Filling) : list Tok :=
  match normal with
  | NChunk chunkText => textTokens chunkText
  | NCompose prefix holes rest =>
      textTokens prefix ++ map tok holes ++ tokens rest
  end.

(** No index is undefined, and no two empty holes are adjacent. *)
Definition Sound (expression : HExp Text Filling) : Prop :=
  ~ In TUndef (tokens (normalForm expression))
  /\ NoAdjacentEmpty (tokens (normalForm expression)).

(** The tokens of a text hold no undefined hole and no empty hole. *)
Lemma textTokens_noEmpty (text : Text) :
  ~ In TUndef (textTokens text) /\ ~ In TEmpty (textTokens text).
Proof.
  unfold textTokens. destruct (isUnit text); cbn; intuition discriminate.
Qed.

(** The tokens of a text, then a list with no adjacent empty tokens,
    have none either. *)
Lemma noAdjacentEmpty_textTokens (text : Text) (later : list Tok) :
  NoAdjacentEmpty later -> NoAdjacentEmpty (textTokens text ++ later).
Proof.
  unfold textTokens. destruct (isUnit text); intros laterOk; exact laterOk.
Qed.

(** The tokens of a text do not start with an empty hole. *)
Lemma textTokens_head (text : Text) (later : list Tok) :
  hd_error later <> Some TEmpty ->
  hd_error (textTokens text ++ later) <> Some TEmpty.
Proof.
  unfold textTokens. destruct (isUnit text); intros laterHead.
  - exact laterHead.
  - cbn. discriminate.
Qed.

Section Normalized.

(** The props whose kinds [kind] reads. *)
Variable hprops : HoleProps Filling.

(** The normal hole of an index. *)
Variable kind : HoleIndex -> NHole Filling.

(** The renaming of a normal hole. *)
Variable relabel : NHole Filling -> NHole Filling.

(** The normal form of a structure. *)
Variable structureNormalForm : IHExp Text -> NExp Text Filling.

(** [structureNormalForm] of a chunk, as [normalFormInline] does it. *)
Hypothesis structureNormalForm_chunk :
  forall chunkText : Text,
    structureNormalForm (IChunk chunkText) = NChunk chunkText.

(** [structureNormalForm] of a composition, as [normalFormInline] does
    it. *)
Hypothesis structureNormalForm_compose :
  forall (prefix : Text) (holeRun : NonEmpty HoleIndex) (rest : IHExp Text),
    structureNormalForm (ICompose prefix holeRun rest)
    = NCompose prefix
        (map relabel (merge (map kind (nonEmptyToList holeRun))))
        (structureNormalForm rest).

(** [relabel] keeps each constructor. *)
Hypothesis relabel_tok : forall hole : NHole Filling,
  tok (relabel hole) = tok hole.

(** [kind] gives no undefined hole for an index the props define. *)
Hypothesis kind_defined : forall holeIndex : HoleIndex,
  IsDefined holeIndex hprops -> tok (kind holeIndex) <> TUndef.

(** A structure with no unit prefix does not start with an empty
    hole. *)
Lemma normalized_head (subStructure : IHExp Text) :
  noUnitPrefixes subStructure ->
  hd_error (tokens (structureNormalForm subStructure)) <> Some TEmpty.
Proof.
  destruct subStructure as [chunkText | prefix holeRun rest];
    intros noUnit.
  - rewrite structureNormalForm_chunk. cbn [tokens].
    rewrite <- (app_nil_r (textTokens chunkText)).
    apply textTokens_head. discriminate.
  - rewrite structureNormalForm_compose. cbn [tokens].
    destruct noUnit as [prefixNotUnit _].
    unfold textTokens. rewrite prefixNotUnit. cbn. discriminate.
Qed.

(** The tokens of a structure with maximal runs, whose every index the
    props define, hold no undefined hole and no two adjacent empty
    holes. *)
Lemma normalized_sound (subStructure : IHExp Text) :
  RunsMaximal subStructure -> IndicesDefined subStructure hprops ->
  ~ In TUndef (tokens (structureNormalForm subStructure))
  /\ NoAdjacentEmpty (tokens (structureNormalForm subStructure)).
Proof.
  induction subStructure as [chunkText | prefix holeRun rest restSound];
    intros runsMaximal allDefined.
  - rewrite structureNormalForm_chunk. cbn [tokens]. split.
    + exact (proj1 (textTokens_noEmpty chunkText)).
    + rewrite <- (app_nil_r (textTokens chunkText)).
      apply noAdjacentEmpty_textTokens. exact I.
  - rewrite structureNormalForm_compose. cbn [tokens].
    rewrite map_map, (map_ext _ _ relabel_tok).
    (* The run's tokens: merged, so no adjacent empty holes, and from
       defined indices, so no undefined hole. *)
    pose proof (merge_noAdjacentEmpty (map kind (nonEmptyToList holeRun)))
      as runOk.
    assert (runDefined :
      ~ In TUndef (map tok (merge (map kind (nonEmptyToList holeRun))))).
    { intros inRun.
      apply in_map_iff in inRun as [hole [holeTok holeIn]].
      apply merge_incl, in_map_iff in holeIn
        as [holeIndex [kindIs indexIn]].
      subst hole.
      apply (kind_defined holeIndex); [| exact holeTok].
      apply allDefined. rewrite holeIndices_ICompose.
      apply in_or_app. left. exact indexIn. }
    (* The rest: maximal runs follow from no unit prefixes, which also
       keep an empty hole from its head. *)
    destruct (restSound (noUnitPrefixes_runsMaximal rest runsMaximal))
      as [restDefined restOk].
    { intros holeIndex inRest. apply allDefined.
      rewrite holeIndices_ICompose. apply in_or_app. right. exact inRest. }
    pose proof (normalized_head rest runsMaximal) as restHead.
    split.
    + rewrite !in_app_iff.
      pose proof (proj1 (textTokens_noEmpty prefix)). tauto.
    + apply noAdjacentEmpty_textTokens, noAdjacentEmpty_app;
        assumption.
Qed.

End Normalized.

(** Well-formed expressions are sound: only maximal runs, and props that
    define every index of the structure, are needed. Each of the two is
    needed ([soundness_needs_invariants]). *)
Lemma wellFormed_sound (expression : HExp Text Filling) :
  RunsMaximal (structure expression) ->
  IndicesDefined (structure expression) (props expression) ->
  Sound expression.
Proof.
  intros runsMaximal indicesDefined.
  unfold Sound. rewrite normalForm_inline. unfold normalFormInline.
  cbv zeta.
  (* normalFormInline's structure function is local, so it is taken from
     the goal; its two equations hold by computation. *)
  match goal with
  | |- context [tokens (?normalizeTerm (structure expression))] =>
      eapply (normalized_sound (props expression) _ _ normalizeTerm);
      [intros; reflexivity | intros; reflexivity | | | |]
  end.
  - intros hole. destruct hole; reflexivity.
  - intros holeIndex isDefined. cbv beta. unfold holeKind.
    destruct (caseHole_cases holeIndex (props expression)
                (NUndef holeIndex) (NEmpty holeIndex) _
                (NFilled holeIndex) (NPlugged holeIndex) eq_refl)
      as [[notDefined _]
         | [[_ chosenIs]
           | [[filling [_ [_ chosenIs]]]
             | [filling [_ [_ [_ chosenIs]]]]]]].
    + contradiction.
    + rewrite chosenIs. discriminate.
    + rewrite chosenIs. discriminate.
    + rewrite chosenIs. discriminate.
  - exact runsMaximal.
  - exact indicesDefined.
Qed.

(** Every expression the public API builds is sound. *)
Theorem reachable_sound (expression : HExp Text Filling) :
  Reachable Filling expression -> Sound expression.
Proof.
  intros reachable.
  destruct (reachable_wellFormed Filling expression reachable)
    as [runsMaximal [_ propsAgree]].
  exact (wellFormed_sound expression runsMaximal
           (propsAgree_indicesDefined _ _ propsAgree)).
Qed.

(** No two adjacent holes of a run of [normalize expression] are both
    empty, for every expression, public or not. *)
Theorem normalize_noAdjacentEmpty (expression : HExp Text Filling)
    (holeRun : NonEmpty HoleIndex) :
  In holeRun (holeRuns (structure (normalize expression))) ->
  NoAdjacentEmpty
    (map tok
       (map (holeKind (props (normalize expression)))
          (nonEmptyToList holeRun))).
Proof.
  intros inRuns.
  (* Each index of the run keeps its kind, since it occurs. *)
  rewrite (map_ext_in _ _ _ (fun holeIndex inRun =>
             normalize_kinds expression holeIndex
               (proj2 (in_flat_map _ _ _)
                  (ex_intro _ holeRun (conj inRuns inRun))))).
  (* The run is a run of the expression, merged. *)
  change (structure (normalize expression))
    with (mergeFrom (props expression) (structure expression)) in inRuns.
  rewrite holeRuns_mergeFrom in inRuns.
  apply in_map_iff in inRuns.
  destruct inRuns as [originalRun [mergedIs _]].
  rewrite <- mergedIs, mergeRun_kinds.
  apply merge_noAdjacentEmpty.
Qed.

End SoundExpressions.

(** ** The hypotheses are needed *)

Local Open Scope string_scope.
Local Open Scope N_scope.

(** [expSplitRuns] defines every index of its structure, but its runs
    are not maximal: its two empty holes are adjacent tokens.
    [expHoleOnlyInStructure] has maximal runs, but its hole is undefined.
    Neither is sound. *)
Example soundness_needs_invariants :
  IndicesDefined (structure (expSplitRuns : StringExp))
    (props (expSplitRuns : StringExp))
  /\ tokens (normalForm (expSplitRuns : StringExp))
     = [TSep; TEmpty; TEmpty; TSep]
  /\ ~ Sound (expSplitRuns : StringExp)
  /\ RunsMaximal (structure (expHoleOnlyInStructure : StringExp))
  /\ tokens (normalForm (expHoleOnlyInStructure : StringExp)) = [TUndef]
  /\ ~ Sound (expHoleOnlyInStructure : StringExp).
Proof.
  split; [| split; [| split; [| split; [| split]]]].
  - intros holeIndex inStructure. vm_compute in inStructure.
    destruct inStructure as [<- | [<- | []]]; reflexivity.
  - vm_compute. reflexivity.
  - intros [_ noAdjacentEmpty]. vm_compute in noAdjacentEmpty.
    exact noAdjacentEmpty.
  - vm_compute. exact I.
  - vm_compute. reflexivity.
  - intros [noUndefined _]. apply noUndefined. vm_compute. left.
    reflexivity.
Qed.
