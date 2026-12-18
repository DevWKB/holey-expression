(** * The expressions the public API builds

    [Reachable] holds every expression a user of the public API can
    build: the leaves, and whatever composition, the expression after the
    first run of a composition, mapping, the hole operations and the
    matcher's views make of such expressions. [reachable_wellFormed]
    proves each of them well formed, from the lemmas of
    [HoleyExp.Reachable] and [HoleyExp.MatcherInvariants].

    Type parameters: [Text] is the type of the text between holes,
    [Filling] the type of the fillings, and [Result] the type of the
    fillings after mapping. *)

From HoleyExp Require Import HExp Reachable Matcher MatcherInvariants.

(** ** Reachable expressions *)

Section Reachability.
Context {Text : Type} `{TextMonoid Text}.

(** The expressions the public API builds: the least set that holds the
    leaves and is closed under composition, the expression after the
    first run of a composition, mapping, the hole operations whenever they
    give an expression, and the views of a match. It is indexed by the
    filling type, since mapping changes it. *)
Inductive Reachable : forall Filling : Type, HExp Text Filling -> Prop :=
(** A chunk. *)
| R_chunk (Filling : Type) (chunkText : Text) :
    Reachable Filling (chunk chunkText)
(** An empty hole. *)
| R_empty (Filling : Type) (holeIndex : HoleIndex) :
    Reachable Filling (empty holeIndex)
(** A filled hole. *)
| R_filled (Filling : Type) (holeIndex : HoleIndex) (filling : Filling) :
    Reachable Filling (filled holeIndex filling)
(** A plugged hole. *)
| R_plugged (Filling : Type) (holeIndex : HoleIndex) (filling : Filling) :
    Reachable Filling (plugged holeIndex filling)
(** The composition of two reachable expressions. *)
| R_compose (Filling : Type) (left right : HExp Text Filling) :
    Reachable Filling left -> Reachable Filling right ->
    Reachable Filling (left +> right)
(** The expression after the first run of a reachable composition. *)
| R_expAfterFirstRun (Filling : Type)
    (expression expAfterFirstRun : HExp Text Filling)
    (prefix : Text) (holeRun : NonEmpty HoleIndex) :
    Reachable Filling expression ->
    decompose expression = Some (prefix, holeRun, expAfterFirstRun) ->
    Reachable Filling expAfterFirstRun
(** A mapping over the fillings of a reachable expression. *)
| R_fmap (Filling Result : Type) (change : Filling -> Result)
    (expression : HExp Text Filling) :
    Reachable Filling expression ->
    Reachable Result (fmap change expression)
(** What [update] gives from a reachable expression. *)
| R_update (Filling : Type) (expression result : HExp Text Filling)
    (holeIndex : HoleIndex) (maybeFilling : option Filling) :
    Reachable Filling expression ->
    update expression holeIndex maybeFilling = Some result ->
    Reachable Filling result
(** What [place] gives from a reachable expression. *)
| R_place (Filling : Type) (expression result : HExp Text Filling)
    (holeIndex : HoleIndex) (filling : Filling) :
    Reachable Filling expression ->
    place expression holeIndex filling = Some result ->
    Reachable Filling result
(** What [plug] gives from a reachable expression. *)
| R_plug (Filling : Type) (expression result : HExp Text Filling)
    (holeIndex : HoleIndex) (filling : Filling) :
    Reachable Filling expression ->
    plug expression holeIndex filling = Some result ->
    Reachable Filling result
(** What [commit] gives from a reachable expression. *)
| R_commit (Filling : Type) (expression result : HExp Text Filling)
    (holeIndex : HoleIndex) :
    Reachable Filling expression ->
    commit expression holeIndex = Some result ->
    Reachable Filling result
(** What [plugAll] gives from a reachable expression. *)
| R_plugAll (Filling : Type) (expression result : HExp Text Filling)
    (plugFunction : list HoleIndex -> HoleIndex -> option Filling) :
    Reachable Filling expression ->
    plugAll expression plugFunction = Some result ->
    Reachable Filling result
(** [plugSome] of a reachable expression. *)
| R_plugSome (Filling : Type) (expression : HExp Text Filling)
    (plugFunction : list HoleIndex -> HoleIndex -> option Filling) :
    Reachable Filling expression ->
    Reachable Filling (plugSome expression plugFunction)
(** [commitAll] of a reachable expression. *)
| R_commitAll (Filling : Type) (expression : HExp Text Filling) :
    Reachable Filling expression ->
    Reachable Filling (commitAll expression)
(** A view of a match on a reachable schema. *)
| R_matcherView (Filling : Type) (schemaExpression view : HExp Text Filling) :
    Reachable Filling schemaExpression ->
    MatcherView schemaExpression view -> Reachable Filling view.

(** Every expression the public API builds, the matcher's views
    included, is well formed. *)
Theorem reachable_wellFormed (Filling : Type)
    (expression : HExp Text Filling) :
  Reachable Filling expression -> WellFormed expression.
Proof.
  intros reachable.
  induction reachable.
  - apply wellFormed_chunk.
  - apply wellFormed_empty.
  - apply wellFormed_filled.
  - apply wellFormed_plugged.
  - apply wellFormed_compose; assumption.
  - eapply wellFormed_decompose; eassumption.
  - apply wellFormed_fmap; assumption.
  - eapply wellFormed_update; eassumption.
  - eapply wellFormed_place; eassumption.
  - eapply wellFormed_plug; eassumption.
  - eapply wellFormed_commit; eassumption.
  - eapply wellFormed_plugAll; eassumption.
  - apply wellFormed_plugSome; assumption.
  - apply wellFormed_commitAll; assumption.
  - eapply matcherView_wellFormed; eassumption.
Qed.

End Reachability.
