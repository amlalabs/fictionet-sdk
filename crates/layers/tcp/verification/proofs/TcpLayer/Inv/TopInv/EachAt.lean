/-! # A property of each entry of a log and of what came before it -/

set_option autoImplicit false

namespace TcpLayerTopInv

variable {α : Type} {P : List α → α → Prop} {l es : List α}

/-- `P` holds of each entry of `l` and what came before it. -/
def EachAt (P : List α → α → Prop) (l : List α) : Prop := ∀ done e later, l = done ++ e :: later → P done e

theorem EachAt.nil : EachAt P [] := fun _ _ _ split => (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _) split.symm).elim

theorem EachAt.append (before : EachAt P l) (added : EachAt (fun done => P (l ++ done)) es) : EachAt P (l ++ es) := by
  intro _ _ _ split
  obtain ⟨_, rfl, rest⟩ | ⟨more, rfl, rest⟩ := List.append_eq_append_iff.mp split
  · exact added _ _ _ rest
  · cases more with
    | nil => simpa using added [] _ _ rest.symm
    | cons e more =>
      obtain ⟨rfl, -⟩ := List.cons.inj rest
      exact before _ _ _ rfl

theorem EachAt.quiet (quiet : ∀ e ∈ l, ∀ done, P done e) : EachAt P l :=
  fun _ _ _ split => quiet _ (split ▸ List.mem_append_right _ List.mem_cons_self) _

theorem EachAt.one {e : α} (here : P l e) : EachAt (fun done => P (l ++ done)) [e] := by
  intro _ _ _ split
  obtain ⟨rfl, same⟩ | ⟨_, _, inside⟩ := List.cons_eq_append_iff.mp split
  · obtain ⟨rfl, -⟩ := List.cons.inj same
    rwa [List.append_nil]
  · cases (List.append_eq_nil_iff.mp inside.symm).2

/-- What holds of a log holds of what it was at any time. -/
theorem EachAt.before (all : EachAt P (l ++ es)) : EachAt P l :=
  fun _ _ _ split => all _ _ _ (by rw [split, List.append_assoc, List.cons_append])

end TcpLayerTopInv
