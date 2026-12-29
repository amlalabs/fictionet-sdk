import LinkLayer.Effect.Spaced
import LinkLayer.Inv.State.Memory

/-! # `Link::first_wanted`, the one place proofs read it

The first place whose address waits for its request (`Kept.Wanted`) and was
not asked for within the last second (`MayForget`; `first_wanted_spec`). It
reads the ARP table alone (`first_wanted_same`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

/-- The address of the row `n` waits for its request, and no request went for
it within the second before `now`. -/
def MayForget (n : Neighbour) (now : U64) : Prop :=
  n.kept = .Wanted ∧ spacedNow n.asked now = true

/-- It reads the ARP table alone. -/
theorem first_wanted_same {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    {s t : Link M A N O N6 R6 D6 Ow OU} (rows : t.neighbours = s.neighbours) (now : U64) :
    Link.first_wanted mem t now = Link.first_wanted mem s now := by
  unfold Link.first_wanted
  rw [rows]

end LinkEffect

namespace LinkLayerArp

variable {lm : _root_.Link.Calls.LinkMemory}

open LinkEffect LinkLayerState

/-- What `first_wanted_spec` gives about `r`. -/
structure FirstWantedPost (s : lm.State) (now : U64) (r : Usize) : Prop where
  run : Link.first_wanted lm.mem s now = ok r
  le : r.val ≤ s.neighbours.val.length
  found : r.val < s.neighbours.val.length → ∃ n, s.neighbours.val[r.val]? = some n ∧ MayForget n now
  none : r.val = s.neighbours.val.length → ∀ n ∈ s.neighbours.val, ¬ MayForget n now

private theorem wanted_from (rows : Slice Neighbour) (now : U64) :
    ∀ (left : Nat) (i : Usize), rows.length - i.val = left → i.val ≤ rows.length →
      ∃ r, Link.first_wanted_loop now rows i = ok r ∧ r.val ≤ rows.length ∧
        (r.val < rows.length → ∃ n, rows.val[r.val]? = some n ∧ MayForget n now) ∧
        (r.val = rows.length → ∀ j, i.val ≤ j → ∀ n, rows.val[j]? = some n → ¬ MayForget n now) := by
  intro left
  induction left with
  | zero =>
    intro i left within
    have past : ¬ i < Slice.len rows := fun more => by
      have : i.val < rows.length := more
      omega
    rw [Link.first_wanted_loop.eq_1, ite_eq_right past]
    refine ⟨_, rfl, le_refl _, fun less => absurd less (Nat.lt_irrefl _), fun _ j from_ n at_ => ?_⟩
    have : j < rows.length := (List.getElem?_eq_some_iff.mp at_).1
    omega
  | succ left ih =>
    intro i left within
    have inside : i.val < rows.length := by omega
    have more : i < Slice.len rows := inside
    obtain ⟨n, read, value⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec rows i inside)
    have here : rows.val[i.val]? = some n := by rw [List.getElem?_eq_getElem inside, value]
    obtain ⟨next, step, nextVal⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := i) (y := 1#usize) (by have := rows.property; scalar_tac))
    rw [Link.first_wanted_loop.eq_1, ite_eq_left more, read, Std.bind_ok, spaced_eq]
    by_cases may : MayForget n now
    · refine ⟨i, ?_, within, fun _ => ⟨n, here, may⟩, fun last => absurd last (by omega)⟩
      obtain ⟨kept, spaced⟩ := may
      simp [kept, spaced]
    · obtain ⟨r, run, le, found, none_⟩ := ih next (by scalar_tac) (by scalar_tac)
      refine ⟨r, ?_, le, found, fun last j from_ m at_ => ?_⟩
      · rw [← run]
        unfold MayForget at may
        cases kept : n.kept <;> simp_all
      · by_cases same : j = i.val
        · subst same
          cases here.symm.trans at_
          exact may
        · exact none_ last j (by scalar_tac) m at_

theorem first_wanted_spec (s : lm.State) (now : U64) : ∃ r, FirstWantedPost s now r := by
  have length : s.neighbours.to_slice.length = s.neighbours.val.length := by
    simp [Slice.length, nb_slice_val]
  obtain ⟨r, run, le, found, none_⟩ := wanted_from s.neighbours.to_slice now _ 0#usize rfl (Nat.zero_le _)
  rw [length] at le found none_
  rw [nb_slice_val] at found none_
  refine ⟨r, ?_, le, found, fun last n member => ?_⟩
  · unfold Link.first_wanted
    rw [mem_nb_ref, Std.bind_ok]
    exact run
  · obtain ⟨j, at_⟩ := List.mem_iff_getElem?.mp member
    exact none_ last j (Nat.zero_le _) n at_

end LinkLayerArp
