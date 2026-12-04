module

public import Aeneas

@[expose] public section

namespace QueueProofs

variable {T : Type}

def consume (p : T → Bool) : List T → List T → Option T → List T × Option T
  | [], kept, selected => (kept, selected)
  | item :: rest, kept, selected =>
      if p item then
        consume p rest kept (if selected.isNone then some item else selected)
      else consume p rest (kept ++ [item]) selected

def first (p : T → Bool) (selected : Option T) (rest : List T) : Option T :=
  match selected with
  | some item => some item
  | none => rest.find? p

theorem consume_spec (p : T → Bool) : ∀ rest kept selected,
    (consume p rest kept selected).1 = kept ++ rest.filter (fun item => !p item) ∧
    (consume p rest kept selected).2 = first p selected rest := by
  intro rest
  induction rest with
  | nil =>
    intro kept selected
    cases selected <;> simp [consume, first]
  | cons item rest ih =>
    intro kept selected
    cases hit : p item with
    | true =>
      cases selected with
      | none =>
        simpa [consume, first, hit] using ih kept (some item)
      | some prior =>
        simpa [consume, first, hit] using ih kept (some prior)
    | false =>
      have step := ih (kept ++ [item]) selected
      simpa [consume, first, hit, List.append_assoc] using step

#print axioms consume_spec

end QueueProofs
