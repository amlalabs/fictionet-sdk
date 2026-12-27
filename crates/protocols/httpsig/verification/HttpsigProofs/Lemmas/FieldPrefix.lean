module

public import HttpsigProofs.Lemmas.RoundTrip

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

/-- The codec's semantics are unchanged by discarding unused arena slots. -/
theorem field_representation_congr (input : Slice U8) (used index : Usize)
    (arena usedNodes : Slice sf.Node) (value : StructuredFields.Field)
    (model : FieldRepresents input used arena index value)
    (reads : ∀ i, i < used.val → usedNodes.val[i]? = arena.val[i]?) :
    FieldRepresents input used usedNodes index value := by
  cases value with
  | item item =>
    obtain ⟨node, root, key, link, model⟩ := model
    have live := item_node_in_bounds model
    exact ⟨node, (reads _ live).trans root, key, link,
      item_node_congr _ _ _ _ _ _ _ _ model rfl rfl rfl (fun i _ => reads i)⟩
  | list values =>
    obtain ⟨live, chain, root, model⟩ := model
    exact ⟨live, chain, (reads _ live).trans root,
      arena_chain_congr model (Nat.le_refl _) (fun i _ => reads i)⟩
  | dictionary entries =>
    obtain ⟨live, chain, root, model⟩ := model
    exact ⟨live, chain, (reads _ live).trans root, dictionary_arena_congr model reads⟩

theorem used_field_prefix (input : Slice U8) (used index : Usize) (arena : Slice sf.Node)
    (value : StructuredFields.Field)
    (model : FieldRepresents input used arena index value) (bounded : used.val ≤ arena.val.length) :
    ∃ usedNodes, core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨used⟩ arena = .ok usedNodes ∧
      FieldRepresents input used usedNodes index value := by
  obtain ⟨usedNodes, read, selected, _⟩ := returns
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨used⟩ arena (by simpa))
  have prefixEq : usedNodes.val = arena.val.take used.val := by simpa using selected
  refine ⟨usedNodes, read, field_representation_congr input used index arena usedNodes value model ?_⟩
  intro i inside
  rw [prefixEq, List.getElem?_take_of_lt inside]

end HttpsigInterface
