(** The assumptions of every proved specification lemma. make rocq
    checks that each one is closed under the global context. *)

From HoleyExp Require NatMap NatSet HExp.

Print Assumptions NatMap.lookup_empty.
Print Assumptions NatMap.lookup_insert.
Print Assumptions NatMap.lookup_filterKeys.
Print Assumptions NatMap.lookup_delete.
Print Assumptions NatMap.member_lookup.
Print Assumptions NatMap.lookup_union.
Print Assumptions NatMap.keys_member.
Print Assumptions NatMap.keys_ascend.
Print Assumptions NatMap.size_keys.
Print Assumptions NatMap.null_empty.
Print Assumptions NatMap.extensionality.
Print Assumptions NatMap.lookup_map.
Print Assumptions NatSet.member_empty.
Print Assumptions NatSet.member_insert.
Print Assumptions NatSet.member_delete.
Print Assumptions NatSet.member_union.
Print Assumptions NatSet.member_filter.
Print Assumptions NatSet.member_fromList.
Print Assumptions NatSet.toAscList_member.
Print Assumptions NatSet.toAscList_ascend.
Print Assumptions NatSet.size_toAscList.
Print Assumptions NatSet.null_empty.
Print Assumptions NatSet.extensionality.
Print Assumptions HExp.merge_nil.
Print Assumptions HExp.merge_emptyEmpty.
Print Assumptions HExp.merge_otherwise.
Print Assumptions HExp.runs_join_across_a_unit_prefix.
Print Assumptions HExp.empty_holes_merge.
Print Assumptions HExp.right_side_decides.
Print Assumptions HExp.decompose_keeps_rest_holes.
Print Assumptions HExp.relabel_by_first_occurrence.
