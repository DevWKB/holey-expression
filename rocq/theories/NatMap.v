(** * Finite maps from indices to values

    The model of the library's [Data.NatMap]: an association list whose
    keys strictly ascend. Sorted keys make the representation canonical,
    so two maps with the same lookups are equal ([extensionality]). The
    operations are the ones the library uses, under its names. They are
    written for easy proofs, not for speed, because the model is never
    run. *)

From Stdlib Require Import NArith List Sorted Bool Eqdep_dec Lia.
Import ListNotations.

(** ** Ascending keys *)

(** Whether every key is less than every later key. *)
Fixpoint ascendingKeys (keyList : list N) : bool :=
  match keyList with
  | [] => true
  | firstKey :: laterKeys =>
      forallb (fun laterKey => N.ltb firstKey laterKey) laterKeys
      && ascendingKeys laterKeys
  end.

Lemma ascendingKeys_stronglySorted (keyList : list N) :
  ascendingKeys keyList = true <-> StronglySorted N.lt keyList.
Proof.
  induction keyList as [| firstKey laterKeys laterAscend]; simpl.
  - split; [constructor | reflexivity].
  - rewrite andb_true_iff, forallb_forall, laterAscend.
    split.
    + intros [allGreater laterSorted].
      constructor; [exact laterSorted |].
      apply Forall_forall. intros laterKey laterIn.
      apply N.ltb_lt, allGreater, laterIn.
    + intros sortedKeys.
      apply StronglySorted_inv in sortedKeys as [laterSorted allGreater].
      split; [| exact laterSorted].
      intros laterKey laterIn. apply N.ltb_lt.
      rewrite Forall_forall in allGreater. apply allGreater, laterIn.
Qed.

(** ** Operations on association lists *)

Section Raw.
Context {Value : Type}.

Fixpoint rawLookup (key : N) (entryList : list (N * Value))
  : option Value :=
  match entryList with
  | [] => None
  | (entryKey, entryValue) :: laterEntries =>
      if N.eqb key entryKey then Some entryValue
      else rawLookup key laterEntries
  end.

(** Inserts before the first greater key, or replaces an equal one. *)
Fixpoint rawInsert (key : N) (value : Value) (entryList : list (N * Value))
  : list (N * Value) :=
  match entryList with
  | [] => [(key, value)]
  | (entryKey, entryValue) :: laterEntries =>
      match N.compare key entryKey with
      | Lt => (key, value) :: entryList
      | Eq => (key, value) :: laterEntries
      | Gt => (entryKey, entryValue) :: rawInsert key value laterEntries
      end
  end.

Definition rawFilterKeys (keep : N -> bool) (entryList : list (N * Value))
  : list (N * Value) :=
  List.filter (fun entry => keep (fst entry)) entryList.

(** Inserts the left entries into the right ones, so the left wins. *)
Definition rawUnion (leftEntries rightEntries : list (N * Value))
  : list (N * Value) :=
  fold_right (fun entry united => rawInsert (fst entry) (snd entry) united)
    rightEntries leftEntries.

Lemma rawLookup_rawInsert (key inserted : N) (value : Value)
    (entryList : list (N * Value)) :
  rawLookup key (rawInsert inserted value entryList)
  = if N.eqb key inserted then Some value else rawLookup key entryList.
Proof.
  induction entryList as [| [entryKey entryValue] laterEntries laterLookup];
    simpl; [reflexivity |].
  destruct (N.compare inserted entryKey) eqn:keyOrder; simpl.
  - apply N.compare_eq_iff in keyOrder. subst entryKey.
    destruct (N.eqb key inserted); reflexivity.
  - reflexivity.
  - apply N.compare_gt_iff in keyOrder. rewrite laterLookup.
    destruct (N.eqb_spec key entryKey) as [sameEntry | otherEntry];
      destruct (N.eqb_spec key inserted) as [sameInserted | otherInserted];
      try reflexivity; lia.
Qed.

Lemma rawLookup_rawFilterKeys (key : N) (keep : N -> bool)
    (entryList : list (N * Value)) :
  rawLookup key (rawFilterKeys keep entryList)
  = if keep key then rawLookup key entryList else None.
Proof.
  unfold rawFilterKeys.
  induction entryList as [| [entryKey entryValue] laterEntries laterLookup];
    simpl.
  - destruct (keep key); reflexivity.
  - destruct (N.eqb_spec key entryKey) as [sameKey | otherKey].
    + subst entryKey.
      destruct (keep key) eqn:keptKey; simpl.
      * rewrite N.eqb_refl. reflexivity.
      * exact laterLookup.
    + destruct (keep entryKey); simpl;
        [apply N.eqb_neq in otherKey; rewrite otherKey |];
        exact laterLookup.
Qed.

Lemma rawLookup_rawUnion (key : N)
    (leftEntries rightEntries : list (N * Value)) :
  rawLookup key (rawUnion leftEntries rightEntries)
  = match rawLookup key leftEntries with
    | Some value => Some value
    | None => rawLookup key rightEntries
    end.
Proof.
  induction leftEntries as [| [entryKey entryValue] laterEntries laterLookup];
    simpl; [reflexivity |].
  rewrite rawLookup_rawInsert, laterLookup.
  destruct (N.eqb key entryKey); reflexivity.
Qed.

Lemma rawLookup_in (key : N) (entryList : list (N * Value)) :
  In key (List.map fst entryList) <-> rawLookup key entryList <> None.
Proof.
  induction entryList as [| [entryKey entryValue] laterEntries laterIn];
    simpl.
  - split; [contradiction | intros noneIsNotNone; apply noneIsNotNone].
    reflexivity.
  - destruct (N.eqb_spec key entryKey) as [sameKey | otherKey].
    + split; [discriminate | intros _; left; symmetry; exact sameKey].
    + rewrite <- laterIn.
      split; [intros [firstIsKey | laterHasKey] | intros laterHasKey].
      * congruence.
      * exact laterHasKey.
      * right. exact laterHasKey.
Qed.

(** No key at or below [bound] is in a list whose keys all exceed it. *)
Lemma rawLookup_belowAll (key bound : N) (entryList : list (N * Value)) :
  Forall (N.lt bound) (List.map fst entryList) -> (key <= bound)%N ->
  rawLookup key entryList = None.
Proof.
  intros allGreater keyAtMostBound.
  destruct (rawLookup key entryList) as [found |] eqn:lookedUp;
    [| reflexivity].
  exfalso.
  assert (keyIn : In key (List.map fst entryList)).
  { apply rawLookup_in. rewrite lookedUp. discriminate. }
  rewrite Forall_forall in allGreater.
  specialize (allGreater key keyIn). lia.
Qed.

Lemma rawInsert_keys (someKey key : N) (value : Value)
    (entryList : list (N * Value)) :
  In someKey (List.map fst (rawInsert key value entryList)) ->
  someKey = key \/ In someKey (List.map fst entryList).
Proof.
  induction entryList as [| [entryKey entryValue] laterEntries laterKeys];
    simpl.
  - intros [isKey | inNothing]; [left; symmetry; exact isKey | contradiction].
  - destruct (N.compare key entryKey); simpl.
    + intros [isKey | inLater]; [left; symmetry; exact isKey |].
      right. right. exact inLater.
    + intros [isKey | inRest]; [left; symmetry; exact isKey |].
      right. exact inRest.
    + intros [isEntry | inLater].
      * right. left. exact isEntry.
      * destruct (laterKeys inLater) as [isKey | inRest];
          [left; exact isKey | right; right; exact inRest].
Qed.

(** Inserting a key that is not in the list adds one entry. *)
Lemma rawInsert_length_new (key : N) (value : Value)
    (entryList : list (N * Value)) :
  rawLookup key entryList = None ->
  length (rawInsert key value entryList) = S (length entryList).
Proof.
  induction entryList as [| [entryKey entryValue] laterEntries laterLength];
    simpl; [reflexivity |].
  destruct (N.eqb_spec key entryKey) as [sameKey | otherKey];
    [discriminate |].
  intros laterNone.
  destruct (N.compare key entryKey) eqn:keyOrder; simpl.
  - apply N.compare_eq_iff in keyOrder. contradiction.
  - reflexivity.
  - rewrite (laterLength laterNone). reflexivity.
Qed.

Lemma rawInsert_ascends (key : N) (value : Value)
    (entryList : list (N * Value)) :
  StronglySorted N.lt (List.map fst entryList) ->
  StronglySorted N.lt (List.map fst (rawInsert key value entryList)).
Proof.
  induction entryList as [| [entryKey entryValue] laterEntries laterAscend];
    simpl; intros sortedKeys.
  - constructor; constructor.
  - pose proof sortedKeys as wholeSorted.
    apply StronglySorted_inv in sortedKeys as [laterSorted allGreater].
    destruct (N.compare key entryKey) eqn:keyOrder; simpl.
    + apply N.compare_eq_iff in keyOrder. subst entryKey.
      constructor; assumption.
    + rewrite N.compare_lt_iff in keyOrder.
      constructor; [exact wholeSorted |].
      constructor; [exact keyOrder |].
      rewrite Forall_forall in allGreater |- *.
      intros laterKey laterIn. specialize (allGreater laterKey laterIn). lia.
    + apply N.compare_gt_iff in keyOrder.
      constructor; [exact (laterAscend laterSorted) |].
      apply Forall_forall. intros someKey someIn.
      rewrite Forall_forall in allGreater.
      destruct (rawInsert_keys someKey key value laterEntries someIn)
        as [isKey | inLater].
      * subst someKey. exact keyOrder.
      * exact (allGreater someKey inLater).
Qed.

Lemma rawFilterKeys_keys (someKey : N) (keep : N -> bool)
    (entryList : list (N * Value)) :
  In someKey (List.map fst (rawFilterKeys keep entryList)) ->
  In someKey (List.map fst entryList).
Proof.
  unfold rawFilterKeys. rewrite !in_map_iff.
  intros [entry [entryHasKey entryKept]].
  apply filter_In in entryKept as [entryIn _].
  exists entry. split; assumption.
Qed.

Lemma rawFilterKeys_ascends (keep : N -> bool)
    (entryList : list (N * Value)) :
  StronglySorted N.lt (List.map fst entryList) ->
  StronglySorted N.lt (List.map fst (rawFilterKeys keep entryList)).
Proof.
  induction entryList as [| [entryKey entryValue] laterEntries laterAscend];
    simpl; intros sortedKeys; [constructor |].
  apply StronglySorted_inv in sortedKeys as [laterSorted allGreater].
  unfold rawFilterKeys in *. simpl.
  destruct (keep entryKey); simpl; [| exact (laterAscend laterSorted)].
  constructor; [exact (laterAscend laterSorted) |].
  rewrite Forall_forall in allGreater |- *.
  intros someKey someIn.
  exact (allGreater someKey
    (rawFilterKeys_keys someKey keep laterEntries someIn)).
Qed.

Lemma rawUnion_ascends (leftEntries rightEntries : list (N * Value)) :
  StronglySorted N.lt (List.map fst rightEntries) ->
  StronglySorted N.lt (List.map fst (rawUnion leftEntries rightEntries)).
Proof.
  intros rightSorted.
  induction leftEntries as [| entry laterEntries laterAscend]; simpl;
    [exact rightSorted |].
  apply rawInsert_ascends, laterAscend.
Qed.

(** Two lists with ascending keys and the same lookups are equal. *)
Lemma rawLookup_extensionality (firstEntries secondEntries : list (N * Value)) :
  StronglySorted N.lt (List.map fst firstEntries) ->
  StronglySorted N.lt (List.map fst secondEntries) ->
  (forall key, rawLookup key firstEntries = rawLookup key secondEntries) ->
  firstEntries = secondEntries.
Proof.
  revert secondEntries.
  induction firstEntries as [| [firstKey firstValue] firstRest restEqual];
    intros [| [secondKey secondValue] secondRest] firstSorted secondSorted
      sameLookups; [reflexivity | | |].
  - specialize (sameLookups secondKey). simpl in sameLookups.
    rewrite N.eqb_refl in sameLookups. discriminate.
  - specialize (sameLookups firstKey). simpl in sameLookups.
    rewrite N.eqb_refl in sameLookups. discriminate.
  - simpl in firstSorted, secondSorted.
    apply StronglySorted_inv in firstSorted as [firstRestSorted firstGreater].
    apply StronglySorted_inv in secondSorted
      as [secondRestSorted secondGreater].
    destruct (N.lt_trichotomy firstKey secondKey)
      as [firstSmaller | [sameKey | secondSmaller]].
    + exfalso. specialize (sameLookups firstKey). simpl in sameLookups.
      rewrite N.eqb_refl in sameLookups.
      destruct (N.eqb_spec firstKey secondKey) as [sameKey | _]; [lia |].
      rewrite (rawLookup_belowAll firstKey secondKey secondRest secondGreater)
        in sameLookups; [discriminate | lia].
    + subst secondKey.
      assert (sameValue : firstValue = secondValue).
      { specialize (sameLookups firstKey). simpl in sameLookups.
        rewrite N.eqb_refl in sameLookups. congruence. }
      subst secondValue. f_equal.
      apply restEqual; [assumption | assumption |].
      intros key.
      destruct (N.eqb_spec key firstKey) as [isFirst | notFirst].
      * subst key.
        rewrite (rawLookup_belowAll firstKey firstKey firstRest firstGreater),
          (rawLookup_belowAll firstKey firstKey secondRest secondGreater);
          [reflexivity | lia | lia].
      * specialize (sameLookups key). simpl in sameLookups.
        apply N.eqb_neq in notFirst. rewrite notFirst in sameLookups.
        exact sameLookups.
    + exfalso. specialize (sameLookups secondKey). simpl in sameLookups.
      rewrite N.eqb_refl in sameLookups.
      destruct (N.eqb_spec secondKey firstKey) as [sameKey | _]; [lia |].
      rewrite (rawLookup_belowAll secondKey firstKey firstRest firstGreater)
        in sameLookups; [discriminate | lia].
Qed.

End Raw.

Section RawMap.
Context {Value Result : Type}.

Definition rawMap (change : Value -> Result) (entryList : list (N * Value))
  : list (N * Result) :=
  List.map (fun entry => (fst entry, change (snd entry))) entryList.

Lemma rawMap_keys (change : Value -> Result) (entryList : list (N * Value)) :
  List.map fst (rawMap change entryList) = List.map fst entryList.
Proof.
  induction entryList as [| entry laterEntries laterKeys]; simpl;
    [reflexivity | rewrite laterKeys; reflexivity].
Qed.

Lemma rawLookup_rawMap (key : N) (change : Value -> Result)
    (entryList : list (N * Value)) :
  rawLookup key (rawMap change entryList)
  = option_map change (rawLookup key entryList).
Proof.
  induction entryList as [| [entryKey entryValue] laterEntries laterLookup];
    simpl; [reflexivity |].
  destruct (N.eqb key entryKey); [reflexivity | exact laterLookup].
Qed.

End RawMap.

(** ** Maps *)

(** A map from indices to values of type [Value]: entries whose keys
    ascend. *)
Record NatMap (Value : Type) := MkNatMap {
  entries : list (N * Value);
  entriesAscend : ascendingKeys (List.map fst entries) = true
}.
Arguments MkNatMap {Value}.
Arguments entries {Value}.
Arguments entriesAscend {Value}.

Lemma entriesSorted {Value : Type} (natMap : NatMap Value) :
  StronglySorted N.lt (List.map fst (entries natMap)).
Proof. apply ascendingKeys_stronglySorted, entriesAscend. Qed.

(** Two maps with the same entries are equal: the proof that the keys
    ascend is a [bool] equation, and those have one proof each. *)
Lemma entries_injective {Value : Type} (first second : NatMap Value) :
  entries first = entries second -> first = second.
Proof.
  destruct first as [firstEntries firstAscend],
    second as [secondEntries secondAscend].
  simpl. intros sameEntries. subst secondEntries. f_equal.
  apply UIP_dec, bool_dec.
Qed.

Section Operations.
Context {Value : Type}.

Definition empty : NatMap Value := MkNatMap [] eq_refl.

Definition lookup (key : N) (natMap : NatMap Value) : option Value :=
  rawLookup key (entries natMap).

Definition member (key : N) (natMap : NatMap Value) : bool :=
  match lookup key natMap with
  | Some _ => true
  | None => false
  end.

Definition insert (key : N) (value : Value) (natMap : NatMap Value)
  : NatMap Value.
Proof.
  refine (MkNatMap (rawInsert key value (entries natMap)) _).
  apply ascendingKeys_stronglySorted, rawInsert_ascends, entriesSorted.
Defined.

Definition filterKeys (keep : N -> bool) (natMap : NatMap Value)
  : NatMap Value.
Proof.
  refine (MkNatMap (rawFilterKeys keep (entries natMap)) _).
  apply ascendingKeys_stronglySorted, rawFilterKeys_ascends, entriesSorted.
Defined.

Definition delete (key : N) (natMap : NatMap Value) : NatMap Value :=
  filterKeys (fun entryKey => negb (N.eqb entryKey key)) natMap.

(** The union in which the left map wins. *)
Definition union (left right : NatMap Value) : NatMap Value.
Proof.
  refine (MkNatMap (rawUnion (entries left) (entries right)) _).
  apply ascendingKeys_stronglySorted, rawUnion_ascends, entriesSorted.
Defined.

Definition keys (natMap : NatMap Value) : list N :=
  List.map fst (entries natMap).

Definition size (natMap : NatMap Value) : nat := length (entries natMap).

Definition null (natMap : NatMap Value) : bool :=
  match entries natMap with
  | [] => true
  | _ :: _ => false
  end.

(** A map from a list of keys and values. A key given more than once
    keeps its last value. *)
Definition fromList (entryList : list (N * Value)) : NatMap Value :=
  fold_left (fun natMap entry => insert (fst entry) (snd entry) natMap)
    entryList empty.

End Operations.

Definition map {Value Result : Type} (change : Value -> Result)
    (natMap : NatMap Value) : NatMap Result.
Proof.
  refine (MkNatMap (rawMap change (entries natMap)) _).
  rewrite rawMap_keys. apply entriesAscend.
Defined.

Notation "natMap !? key" := (lookup key natMap) (at level 50).

(** ** The specification: each operation, seen through [lookup] *)

Section Specification.
Context {Value : Type}.

Lemma lookup_empty (key : N) : lookup key (@empty Value) = None.
Proof. reflexivity. Qed.

Lemma lookup_insert (key inserted : N) (value : Value)
    (natMap : NatMap Value) :
  lookup key (insert inserted value natMap)
  = if N.eqb key inserted then Some value else lookup key natMap.
Proof. apply rawLookup_rawInsert. Qed.

Lemma lookup_filterKeys (key : N) (keep : N -> bool)
    (natMap : NatMap Value) :
  lookup key (filterKeys keep natMap)
  = if keep key then lookup key natMap else None.
Proof. apply rawLookup_rawFilterKeys. Qed.

Lemma lookup_delete (key deleted : N) (natMap : NatMap Value) :
  lookup key (delete deleted natMap)
  = if N.eqb key deleted then None else lookup key natMap.
Proof.
  unfold delete. rewrite lookup_filterKeys.
  destruct (N.eqb key deleted); reflexivity.
Qed.

Lemma member_lookup (key : N) (natMap : NatMap Value) :
  member key natMap
  = match lookup key natMap with Some _ => true | None => false end.
Proof. reflexivity. Qed.

Lemma lookup_union (key : N) (left right : NatMap Value) :
  lookup key (union left right)
  = match lookup key left with
    | Some value => Some value
    | None => lookup key right
    end.
Proof. apply rawLookup_rawUnion. Qed.

(** No key is in the empty map. *)
Lemma member_empty (key : N) : member key (@empty Value) = false.
Proof. reflexivity. Qed.

(** After an insertion, the inserted key is in the map, and every other
    key is in it as before. *)
Lemma member_insert (key inserted : N) (value : Value)
    (natMap : NatMap Value) :
  member key (insert inserted value natMap)
  = if N.eqb key inserted then true else member key natMap.
Proof.
  rewrite !member_lookup, lookup_insert.
  destruct (N.eqb key inserted); reflexivity.
Qed.

(** A key is in a union exactly when it is in either map. *)
Lemma member_union (key : N) (left right : NatMap Value) :
  member key (union left right) = member key left || member key right.
Proof.
  rewrite !member_lookup, lookup_union.
  destruct (lookup key left); reflexivity.
Qed.

(** A key is in a filtered map exactly when it is kept and in the map. *)
Lemma member_filterKeys (key : N) (keep : N -> bool)
    (natMap : NatMap Value) :
  member key (filterKeys keep natMap) = keep key && member key natMap.
Proof.
  rewrite !member_lookup, lookup_filterKeys.
  destruct (keep key); reflexivity.
Qed.

(** A deleted key is no longer in the map; other keys are unchanged. *)
Lemma member_delete (key deleted : N) (natMap : NatMap Value) :
  member key (delete deleted natMap)
  = if N.eqb key deleted then false else member key natMap.
Proof.
  rewrite !member_lookup, lookup_delete.
  destruct (N.eqb key deleted); reflexivity.
Qed.

Lemma keys_member (key : N) (natMap : NatMap Value) :
  In key (keys natMap) <-> member key natMap = true.
Proof.
  unfold keys, member, lookup. rewrite rawLookup_in.
  destruct (rawLookup key (entries natMap)); simpl.
  - split; [reflexivity | discriminate].
  - split; [intros noneIsNotNone; contradiction noneIsNotNone; reflexivity
           | discriminate].
Qed.

Lemma keys_ascend (natMap : NatMap Value) : Sorted N.lt (keys natMap).
Proof. apply StronglySorted_Sorted, entriesSorted. Qed.

(** The keys of a map have no repeats, since they strictly ascend. *)
Lemma keys_noDup (natMap : NatMap Value) : NoDup (keys natMap).
Proof.
  pose proof (entriesSorted natMap) as sortedKeys. unfold keys.
  induction sortedKeys as [| firstKey laterKeys _ laterNoDup laterAbove];
    constructor; [| exact laterNoDup].
  intros inLater. rewrite Forall_forall in laterAbove.
  apply (N.lt_irrefl firstKey), laterAbove, inLater.
Qed.

Lemma size_keys (natMap : NatMap Value) :
  size natMap = length (keys natMap).
Proof. unfold size, keys. rewrite length_map. reflexivity. Qed.

(** Inserting a key that is not there adds one entry. A key already there
    keeps the size: its value is replaced. *)
Lemma size_insert_new (key : N) (value : Value) (natMap : NatMap Value) :
  member key natMap = false ->
  size (insert key value natMap) = S (size natMap).
Proof.
  rewrite member_lookup. unfold size, lookup. cbn [entries insert].
  destruct (rawLookup key (entries natMap)) eqn:lookedUp;
    [discriminate |].
  intros _. exact (rawInsert_length_new key value _ lookedUp).
Qed.

Lemma null_empty (natMap : NatMap Value) :
  null natMap = true <-> natMap = empty.
Proof.
  split.
  - unfold null. intros isNull. apply entries_injective. simpl.
    destruct (entries natMap); [reflexivity | discriminate].
  - intros isEmpty. subst natMap. reflexivity.
Qed.

Theorem extensionality (first second : NatMap Value) :
  (forall key, lookup key first = lookup key second) -> first = second.
Proof.
  intros sameLookups. apply entries_injective.
  apply rawLookup_extensionality;
    [apply entriesSorted | apply entriesSorted | exact sameLookups].
Qed.

(** Putting back the value a key had, after deleting the key, gives back
    the map. *)
Lemma insert_delete (key : N) (value : Value) (natMap : NatMap Value) :
  lookup key natMap = Some value ->
  insert key value (delete key natMap) = natMap.
Proof.
  intros holdsValue. apply extensionality. intros someKey.
  rewrite lookup_insert, lookup_delete.
  destruct (N.eqb someKey key) eqn:sameKey; [| reflexivity].
  apply N.eqb_eq in sameKey. subst someKey. symmetry. exact holdsValue.
Qed.

(** Deleting a key just inserted into a map that lacked it gives back the
    map. *)
Lemma delete_insert (key : N) (value : Value) (natMap : NatMap Value) :
  lookup key natMap = None ->
  delete key (insert key value natMap) = natMap.
Proof.
  intros lacksKey. apply extensionality. intros someKey.
  rewrite lookup_delete, lookup_insert.
  destruct (N.eqb someKey key) eqn:sameKey; [| reflexivity].
  apply N.eqb_eq in sameKey. subst someKey. symmetry. exact lacksKey.
Qed.

(** Inserting the value a key already has, over any value inserted
    before, gives back the map. *)
Lemma insert_insert (key : N) (value otherValue : Value)
    (natMap : NatMap Value) :
  lookup key natMap = Some value ->
  insert key value (insert key otherValue natMap) = natMap.
Proof.
  intros holdsValue. apply extensionality. intros someKey.
  rewrite !lookup_insert.
  destruct (N.eqb someKey key) eqn:sameKey; [| reflexivity].
  apply N.eqb_eq in sameKey. subst someKey. symmetry. exact holdsValue.
Qed.

(** The empty list gives the empty map. *)
Lemma fromList_nil : fromList [] = @empty Value.
Proof. reflexivity. Qed.

(** A list's last entry decides its key. *)
Lemma lookup_fromList_snoc (key inserted : N) (value : Value)
    (entryList : list (N * Value)) :
  lookup key (fromList (entryList ++ [(inserted, value)]))
  = if N.eqb key inserted then Some value
    else lookup key (fromList entryList).
Proof. unfold fromList. rewrite fold_left_app. apply lookup_insert. Qed.

(** A key is in a map built from a list exactly when some entry has
    it. *)
Lemma member_fromList (key : N) (entryList : list (N * Value)) :
  member key (fromList entryList)
  = existsb (N.eqb key) (List.map fst entryList).
Proof.
  induction entryList as [| [inserted value] earlier earlierMember]
    using rev_ind.
  - reflexivity.
  - rewrite member_lookup, lookup_fromList_snoc, List.map_app,
      existsb_app.
    simpl. rewrite <- earlierMember, member_lookup.
    destruct (N.eqb key inserted).
    + rewrite orb_true_r. reflexivity.
    + rewrite orb_false_r. reflexivity.
Qed.

End Specification.

(** The example of the containers documentation: the last value wins. *)
Example fromList_keeps_the_last_value :
  entries (fromList [(5%N, 10); (3%N, 20); (5%N, 30)])
  = [(3%N, 20); (5%N, 30)].
Proof. reflexivity. Qed.

Lemma lookup_map {Value Result : Type} (key : N) (change : Value -> Result)
    (natMap : NatMap Value) :
  lookup key (map change natMap) = option_map change (lookup key natMap).
Proof. apply rawLookup_rawMap. Qed.

(** Mapping over the values keeps the keys. *)
Lemma member_map {Value Result : Type} (key : N) (change : Value -> Result)
    (natMap : NatMap Value) :
  member key (map change natMap) = member key natMap.
Proof.
  rewrite !member_lookup, lookup_map.
  destruct (lookup key natMap); reflexivity.
Qed.
