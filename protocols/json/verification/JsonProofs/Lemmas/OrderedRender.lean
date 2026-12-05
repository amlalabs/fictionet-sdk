module

public import JsonProofs.Lemmas.GrammarNames
public import JsonProofs.Lemmas.Interface
public import JsonProofs.Lemmas.Render
import all JsonProofs.Lemmas.Interface
import all JsonProofs.Lemmas.Render

@[expose] public section

namespace JsonProtoSpec

def renderMember (entry : List Char × Value) : List Char :=
  renderString entry.1 ++ ':' :: renderValue entry.2

private theorem nameLe_of_before {left right : List Char} (before : NameBefore left right) :
    nameLe left right = true := by
  induction left generalizing right with
  | nil => rfl
  | cons first rest ih =>
    cases right with
    | nil => cases before
    | cons next after =>
      have order := (List.cons_lex_cons_iff (r := fun a b : Char => a.toNat < b.toNat)).mp before
      rcases order with earlier | ⟨rfl, names⟩
      · have different : first ≠ next := fun same => by rw [same] at earlier; omega
        simp [nameLe, different, earlier]
      · simp [nameLe, ih names]

private theorem render_items_map (items : List Value) : renderItems items = items.map renderValue := by
  induction items with
  | nil => rw [renderItems]; rfl
  | cons head tail ih => rw [renderItems]; simp [ih]

private theorem render_ordered_members {members : List (List Char × Value)}
    (ordered : (members.map Prod.fst).Pairwise NameBefore) :
    renderMembers members = members.map (fun entry => (entry.1, renderValue entry.2)) := by
  induction members with
  | nil => rw [renderMembers]; rfl
  | cons head tail ih =>
    obtain ⟨key, value⟩ := head
    simp only [List.map_cons, List.pairwise_cons] at ordered
    rw [renderMembers, ih ordered.2]
    cases tail with
    | nil => simp [insertMember]
    | cons next rest =>
      have earlier : NameBefore key next.1 := ordered.1 _ (by simp)
      simp [insertMember, nameLe_of_before earlier]

theorem render_array_ordered (items : List Value) :
    renderValue (.array items) = '[' :: List.intercalate [','] (items.map renderValue) ++ [']'] := by
  rw [renderValue, render_items_map]

/-- Rendering an object with the strict canonical name order keeps its
existing order at that object. The children are rendered recursively. -/
theorem render_object_ordered {members : List (List Char × Value)}
    (ordered : (members.map Prod.fst).Pairwise NameBefore) :
    renderValue (.object members) = '{' :: List.intercalate [','] (members.map renderMember) ++ ['}'] := by
  rw [renderValue, render_ordered_members ordered, List.map_map]
  rfl

end JsonProtoSpec
