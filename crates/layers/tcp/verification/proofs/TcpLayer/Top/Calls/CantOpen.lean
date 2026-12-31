import TcpLayer.Top.Calls.OpenWithoutMemory
import TcpLayer.Top.Calls.SameButReports
import TcpLayer.Top.Join.OwedGrows

/-! # A closed row that can't be opened

It has no memory, no name is left, or it owes a reset and the queue is full. An OPEN of it is refused and changes nothing
but the clock (`CantOpen.refused`), and it stays so while the row stays and the queue gets no shorter (`CantOpen.later`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopJoin TcpLayerStepClock
open fictionet_interface_streams.tcp (TcpBound TcpHostAnswer)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {s s' : Tcp M Bf Rn Rw Ow} {at_ : Usize}

def CantOpen (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) : Prop :=
  ∃ row, SlotSome mem s at_ row ∧ row.incarnation.state = .Closed ∧
    (Tcp.has_memory mem s at_ = ok false ∨ s.generation = core.num.U64.MAX ∨
      row.reset ≠ .None ∧ ((owedLaw laws).view s.owed).length ≤ s.owed_len.val)

theorem CantOpen.later (cant : CantOpen laws s at_) (same : SameButReports mem at_ s s') (grows : OwedGrows laws s s') :
    CantOpen laws s' at_ := by
  obtain ⟨row, slot, closed, why⟩ := cant
  obtain ⟨_, counted, _, read⟩ := id slot
  obtain ⟨_, reports, read', now⟩ := same.row counted
  cases Library.ok_inj (read.symm.trans read')
  have late := slotSome_of_read laws (same.count counted) now
  refine ⟨_, late, closed, why.imp (fun none_ => (no_memory_iff laws late).mpr ((no_memory_iff laws slot).mp none_))
    (.imp (fun last => ?_) fun ⟨owes, full⟩ => ⟨owes, grows.places.trans_le (full.trans grows.owed)⟩)⟩
  exact UScalar.eq_of_val_eq (Nat.le_antisymm (Nat.le_of_lt_succ s'.generation.hBounds) (last ▸ grows.names))

theorem CantOpen.refused (cant : CantOpen laws s at_) {now : U64} {port : U16} {bound : TcpBound} {answer : TcpHostAnswer}
    (run : Tcp.host_call mem s now (.OpenPassive at_ port bound) = ok (answer, s')) :
    (∃ e, answer = .Refused e) ∧ s' = { s with clock := effNow s now } := by
  rw [TcpEffect.Tcp.host_call_eq, step_clock_eq, bind_ok, uncurry_apply_pair, stepped_eq] at run
  obtain ⟨_, ⟨_, _, _, read⟩, -, why⟩ := cant
  have no (memory : Tcp.has_memory mem s at_ = ok true) (can : Tcp.row_reusable mem s at_ = ok true) : False := by
    obtain ⟨_, can', is⟩ := TcpLayerTopHandshakeSpecs.row_reusable_spec laws s at_
    obtain ⟨_, read', left, -, room⟩ := is.mp (Library.ok_inj (can'.symm.trans can))
    cases Library.ok_inj (read.symm.trans read')
    rcases why with none_ | last | ⟨owes, full⟩
    · cases Library.ok_inj (memory.symm.trans none_)
    · exact left last
    · exact Nat.not_lt.mpr full (room owes)
  cases (TcpLayerHostOpenPassive.host_open_passive_effect mem _ at_ port bound answer s').mp run with
  | unfilled | refused | busy => exact ⟨⟨_, rfl⟩, rfl⟩
  | gone memory _ _ can | opened memory _ _ can | failed memory _ _ can => exact (no memory can).elim

end TcpTop
