/-! # Where an item stands among the ones `filterMap` keeps -/

set_option autoImplicit false

/-- What `f` makes of an item is, among all it makes of the list, at the rank of what it makes of the items before. -/
theorem List.filterMap_at_rank {α β : Type} {f : α → Option β} {items : List α} {index : Nat} {item : α} {made : β}
    (here : items[index]? = some item) (is : f item = some made) :
    (items.filterMap f)[((items.take index).filterMap f).length]? = some made := by
  induction items generalizing index with
  | nil => simp at here
  | cons first rest ih =>
    cases index with
    | zero =>
      cases Option.some.inj here
      simp [is]
    | succ index =>
      have read := ih (index := index) here
      simp only [List.take_succ_cons, List.filterMap_cons]
      cases f first <;> simp [read]
