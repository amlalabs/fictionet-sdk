module

public import JsonProofs.Lemmas.GrammarNames
public import JsonProofs.Lemmas.CanonicalRenderGrammar
public import JsonProofs.Lemmas.IndexedMeaning
import JsonProofs.Lemmas.ScalarRoundtrip

public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result fictionet_proto_json

private theorem ScalarMeaning.renderable_decimals {input : Slice U8} {node : Node}
    {limits : fictionet_proto_json.Limits} {mode : Spelling}
    (origin : OpeningOrigin input limits mode node) (meaning : ScalarMeaning input node value) :
    RenderableDecimals value := by
  cases value with
  | null => exact .null
  | boolean _ => exact .boolean
  | number _ => exact .number (decoded_number_readable origin meaning)
  | string _ => exact .string
  | array _ => cases meaning
  | object _ => cases meaning

private theorem Forall₂.renderable_decimals {capacity : Usize} {input : Slice U8}
    {index : parse.Index capacity} {slots : List Usize} {values : List Value}
    (reads : List.Forall₂ (IndexedValue input index) slots values)
    (renderable : ∀ slot ∈ slots, ∀ value, IndexedValue input index slot value → RenderableDecimals value) :
    ∀ value ∈ values, RenderableDecimals value := by
  induction reads with
  | nil => simp
  | @cons slot value slots values read _ ih =>
    intro child present
    rcases List.mem_cons.mp present with rfl | later
    · exact renderable slot (by simp) child read
    · exact ih (fun slot listed => renderable slot (List.mem_cons_of_mem _ listed)) child later

/-- Every decimal in a semantic tree backed by an occupied decoded row
survives rendering and reading it as a canonical number. -/
theorem IndexedValue.renderable_decimals {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling}
    {document : fictionet_proto_json.Document capacity} {slot : Usize} {value : Value}
    (decoded : decode_with capacity input limits mode = ok (.Ok document))
    (occupied : slot.val < document.index.len.val)
    (indexed : IndexedValue input document.index slot value) : RenderableDecimals value := by
  have origins := document_opening_origins decoded
  induction remaining : document.index.len.val - slot.val using Nat.strong_induction_on
      generalizing slot value with
  | h remaining ih =>
    subst remaining
    have descend (child : Usize) {childValue : Value}
        (owned : OwnedChild document.index slot child)
        (meaning : IndexedValue input document.index child childValue) :
        RenderableDecimals childValue := by
      obtain ⟨oi⟩ := owned.info
      exact ih _ (by have := oi.after_owner; have := oi.occupied; omega) oi.occupied meaning rfl
    cases indexed with
    | scalar read meaning =>
      exact meaning.renderable_decimals (origins _ _ occupied read).1
    | array _ _ _ owned reads =>
      exact .array (Forall₂.renderable_decimals reads
        (fun child listed _ meaning => descend child (owned child listed) meaning))
    | object _ _ _ owned _ reads =>
      refine .object (fun entry present => Forall₂.renderable_decimals reads ?_ entry.2 (List.mem_map_of_mem present))
      intro child listed _ meaning
      obtain ⟨childEntry, entryListed, rfl⟩ := List.mem_map.mp listed
      exact descend childEntry.1 (owned childEntry entryListed) meaning

/-- The complete value of a successfully decoded document has readable
canonical renderings for all its decimals. -/
theorem indexed_root_renderable_decimals {capacity : Usize} {input : Slice U8}
    {limits : fictionet_proto_json.Limits} {mode : Spelling}
    {document : fictionet_proto_json.Document capacity} {value : Value}
    (decoded : decode_with capacity input limits mode = ok (.Ok document))
    (indexed : IndexedValue input document.index 0#usize value) : RenderableDecimals value := by
  refine indexed.renderable_decimals decoded ?_
  have bound := (document_node_bound decoded).1
  change 0 < document.index.len.val
  omega

end JsonProtoSpec.Runtime
