import StackProofs.Top.Glue.PollUdpColdWildcardManyPullQuietOutcome

/-! # A row's queue after its first entry is dropped and the rest is checked again

- `ColdWildcardManyTxQueue.drop_head`: the wildcards behind the dropped entry are
  tracked one place earlier, and the ordinary entries left stand for the packets
  left.
- `coldWildcardAt_map`: a change that keeps rows and positions keeps every index. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

/-- A change that keeps each wildcard's row and position keeps which indexes are tracked. -/
theorem coldWildcardAt_map {f : ColdWildcardTracked → ColdWildcardTracked}
    (keeps : ∀ t, (f t).occ = t.occ ∧ (f t).pos = t.pos) (tracked : List ColdWildcardTracked)
    (i : Usize) (k : Nat) : coldWildcardAt (tracked.map f) i k = coldWildcardAt tracked i k := by
  unfold coldWildcardAt
  rw [List.any_map]
  congr 1; funext t
  simp [(keeps t).1, (keeps t).2]

theorem ColdWildcardTracked.settled_same (t : ColdWildcardTracked) :
    t.settled.occ = t.occ ∧ t.settled.pos = t.pos := ⟨rfl, rfl⟩

theorem ColdWildcardTracked.settled_check (t : ColdWildcardTracked) :
    t.settled.phase.queuedCheck = t.phase.queuedCheck := by
  unfold settled; cases t.phase <;> rfl

theorem ColdWildcardTracked.afterHead_occ (c : Cfg) (i : Usize) (t : ColdWildcardTracked) :
    (t.afterHead c i).occ = t.occ := by
  unfold afterHead; split <;> rfl

/-- A queued wildcard's native check is `.Unchecked` or `.Held`. -/
theorem ColdWildcardPhase.queuedCheck_cases {phase : ColdWildcardPhase} {check : SourceCheck}
    (h : phase.queuedCheck = some check) : check = .Unchecked ∨ check = .Held := by
  cases phase <;> simp_all [queuedCheck]

/-- What the wildcards `left` are to `tracked` when row `i`'s first entry goes:
the same list without the one that entry was. -/
structure ColdWildcardLeft (tracked left : List ColdWildcardTracked) (i : Usize) : Prop where
  sub : left.Sublist tracked
  cover : ∀ t ∈ tracked, t ∈ left ∨ (t.occ.slot = i ∧ t.pos = 0)
  behind : ∀ t ∈ left, t.occ.slot = i → 0 < t.pos

theorem ColdWildcardLeft.at {tracked left : List ColdWildcardTracked} {i : Usize}
    (w : ColdWildcardLeft tracked left i) (c : Cfg) (k : Nat) :
    coldWildcardAt (left.map (·.afterHead c i)) i k = coldWildcardAt tracked i (k + 1) := by
  rw [Bool.eq_iff_iff, coldWildcardAt_iff, coldWildcardAt_iff]
  constructor
  · rintro ⟨_, hMem, hSlot, hPos⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hMem
    rw [t.afterHead_occ] at hSlot
    have := w.behind t ht hSlot
    simp only [ColdWildcardTracked.afterHead, hSlot, ↓reduceIte] at hPos
    exact ⟨t, w.sub.subset ht, hSlot, by omega⟩
  · rintro ⟨t, ht, hSlot, hPos⟩
    rcases w.cover t ht with old | ⟨_, h0⟩
    · exact ⟨_, List.mem_map_of_mem old, by rw [t.afterHead_occ]; exact hSlot,
        by simp [ColdWildcardTracked.afterHead, hSlot, hPos]⟩
    · omega

end StackGlue.Poll
