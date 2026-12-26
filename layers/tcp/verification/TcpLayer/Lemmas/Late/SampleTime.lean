import TcpLayer.Lemmas.Timers.IdleRestart.RestartAfterIdleFullFrame

/-! # A round-trip sample is part of what its acknowledgment set off -/

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopTimersIdleRestart (lastTrigger_reactions_after)

set_option autoImplicit false

namespace TcpLayerLate

variable {Message : Type} {a : Agreed} {tr : List (Entry Message)}

/-- What an entry set off is reactions alone. -/
theorem reaction_within {i j : Nat} {e : Entry Message} (at_ : tr[i]? = some e) (after : j < i) (within : i < reactionEnd tr j) :
    e.isReaction = true := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt after
  have low : n < ((tr.drop (j + 1)).takeWhile Entry.isReaction).length := by
    dsimp only [reactionEnd] at within; omega
  have here : ((tr.drop (j + 1)).takeWhile Entry.isReaction)[n]? = some e := by
    obtain ⟨rest, split⟩ := List.takeWhile_prefix (l := tr.drop (j + 1)) Entry.isReaction
    rw [← List.getElem?_append_left low, split, List.getElem?_drop, ← at_]
    congr 1; omega
  exact List.all_eq_true.mp List.all_takeWhile _ (List.mem_of_getElem? here)

/-- The sample `n` belongs to a segment that came and acknowledged new data. -/
theorem sample_within (samples : RttSamplesOk a tr) {n t r : Nat} (at_ : tr[n]? = some (.rtt t r)) :
    ∃ j x m, j < n ∧ tr[j]? = some (.received x m) ∧ acksNew a (proj (tr.take j)) x = true ∧ n < reactionEnd tr j := by
  obtain ⟨j, x, m, less, last, -, new, -⟩ := samples n t r at_
  have trigger := lastTrigger_getElem? last
  rw [List.getElem?_take_of_lt less] at trigger
  refine ⟨j, x, m, less, trigger, new, ?_⟩
  have all : ∀ e ∈ (tr.drop (j + 1)).take (n - j), e.isReaction = true := by
    intro e there
    obtain ⟨i, at_i⟩ := List.getElem?_of_mem there
    have low : i < n - j := by
      have := (List.getElem?_eq_some_iff.mp at_i).1
      rw [List.length_take] at this; omega
    rw [List.getElem?_take_of_lt low, List.getElem?_drop] at at_i
    by_cases here : j + 1 + i = n
    · rw [here, at_] at at_i; obtain rfl := Option.some.inj at_i; rfl
    · refine lastTrigger_reactions_after last e (List.mem_of_getElem? (i := i) ?_)
      rw [List.getElem?_drop, List.getElem?_take_of_lt (by omega), at_i]
  have inside := (List.getElem?_eq_some_iff.mp at_).1
  dsimp only [reactionEnd]
  rw [← List.take_append_drop (n - j) (tr.drop (j + 1)), List.takeWhile_append_of_pos all, List.length_append,
    List.length_take, List.length_drop]
  omega

end TcpLayerLate
