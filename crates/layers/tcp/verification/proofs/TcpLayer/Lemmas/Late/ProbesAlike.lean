import TcpLayer.Inv.TopInv.RowDefs.WindowWaitsQuiet
import TcpLayer.Lemmas.Late.Fronts

/-! # Every reading of a connection shows the same probes of a closed window

Two logs of one connection have one tail after two fronts. No window is probed in a front, and after every part of the
tail the same waits behind the same window, so the same probes went (`probes_alike`). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerLate

variable {Message : Type} {front front₁ front₂ tail : List (Entry Message)} {a a₁ a₂ : Agreed}

private theorem front_unprobed (is_ : Uniq.Front front) : probesOf a front = [] := by
  suffices along : ∀ n, probesOf a (front.take n) = [] by simpa using along front.length
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases inside : n < front.length
    · rw [List.take_succ_eq_append_getElem inside, probesOf_snoc, ih]
      cases front[n] <;> simp [isWindowProbe, (Unsent.of_front is_ n).noWait]
    · rwa [List.take_of_length_le (by omega), ← List.take_of_length_le (Nat.not_lt.mp inside)]

theorem probes_alike (one : Uniq.Front front₁) (two : Uniq.Front front₂)
    (along : ∀ n, SameProto a₁ a₂ (proj (front₁ ++ tail.take n)) (proj (front₂ ++ tail.take n)) ∧
      SameView a₁ a₂ (front₁ ++ tail.take n) (front₂ ++ tail.take n)) (n : Nat) :
    probesSince a₁ (front₁ ++ tail.take n) = probesSince a₂ (front₂ ++ tail.take n) ∧
      probesOf a₁ (front₁ ++ tail.take n) = probesOf a₂ (front₂ ++ tail.take n) := by
  induction n with
  | zero =>
    have quiet {a : Agreed} {front : List (Entry Message)} (is_ : Uniq.Front front) : windowWaits a front = false := by
      simpa using (Unsent.of_front is_ front.length).noWait
    simp only [List.take_zero, List.append_nil, probesSince_eq_nil (quiet one), probesSince_eq_nil (quiet two),
      front_unprobed one, front_unprobed two, and_self]
  | succ n ih =>
    by_cases inside : n < tail.length
    · have next := (along (n + 1)).2.waits
      rw [List.take_succ_eq_append_getElem inside, ← List.append_assoc, ← List.append_assoc] at next ⊢
      simp only [probesSince_snoc, probesOf_snoc, next, (along n).2.probe (along n).1, ih, and_self]
    · rwa [List.take_of_length_le (by omega), ← List.take_of_length_le (Nat.not_lt.mp inside)]

end TcpLayerLate
