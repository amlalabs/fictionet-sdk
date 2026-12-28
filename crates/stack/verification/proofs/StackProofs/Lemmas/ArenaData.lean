import FictionetStack.Groups.arena_data
import IpLayer.Lemmas.Reassemble.AllMarkedLoop
import IpLayer.Top.DataIn

/-! # The data octets of a datagram the stack's two arenas take

`arena_data R MB`: what a reassembly slot of the `R` octets holds, and no more than a message place of the
`MB` octets answers an Echo Request with (RFC 4443 section 4.2). -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackDifftest

/-- The data octets of a datagram arenas of `R` and `MB` octets take. -/
def arenaData (R MB : Usize) : Nat := min (IpEffect.dataIn R.val) (IpEffect.dataAnswered MB.val)

theorem arenaData_le (R MB : Usize) : arenaData R MB ≤ 65472 :=
  (Nat.min_le_left _ _).trans (IpEffect.dataIn_le _)

theorem arenaData_whole (R MB : Usize) : arenaData R MB % 8 = 0 := by
  have := IpEffect.dataIn_whole R.val
  have := IpEffect.dataAnswered_whole MB.val
  unfold arenaData
  omega

/-- `arena_data` always answers, and answers `arenaData`. -/
theorem arena_data_val (R MB : Usize) : ∃ data, arena_data R MB = ok data ∧ data.val = arenaData R MB := by
  obtain ⟨held, heldRun, heldVal⟩ := IpEffect.data_in_val R
  obtain ⟨answered, answeredRun, answeredVal⟩ := IpEffect.data_answered_val MB
  unfold arena_data arenaData
  rw [heldRun, Std.bind_ok, answeredRun, Std.bind_ok, ← heldVal, ← answeredVal]
  by_cases less : held < answered
  · have less' : held.val < answered.val := less
    exact ⟨held, by simp only [less, ↓reduceIte], by omega⟩
  · have less' : ¬ held.val < answered.val := less
    exact ⟨answered, by simp only [less, ↓reduceIte], by omega⟩

/-- The arenas hold four slots and four messages of that data, if there is any. -/
theorem arenaData_fits {R MB : Usize} (some : arenaData R MB ≠ 0) :
    4 * IpLayerReassemble.slotBytesNat (arenaData R MB) ≤ R.val ∧ 4 * (arenaData R MB + 40) ≤ MB.val := by
  unfold arenaData IpEffect.dataIn IpEffect.dataAnswered at *
  unfold IpLayerReassemble.slotBytesNat IpLayerReassemble.ceilDiv8
  omega

end StackDifftest
