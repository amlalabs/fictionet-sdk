import UdpLayer.Effect.QueueClear
import UdpLayer.Lemmas.MemoryFits

/-! # Effect of `Udp::refit`

The only proof that unfolds `Udp.refit`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpQueue

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- `old` with the queues `queues`, both empty. -/
def refitted (old : Socket M P) (queues : memory.RowMemory M P) : Socket M P :=
  { old with waiting := 0#usize, rx := cleared queues.rx, tx := cleared queues.tx }

/-- What `Udp::refit` does with queues that read as `o`: whether the socket at `slot` has them, and the layer after. -/
inductive Refitted (s : Udp X M P R AD) (slot : Usize) (queues : memory.RowMemory M P) (o : QueueSlices) :
    Bool → Udp X M P R AD → Prop
  | unfit (unfit : ¬ o.Fit) : Refitted s slot queues o false s
  | absent (fit : o.Fit) (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows slot = ok none) :
      Refitted s slot queues o false s
  | busy {old back} (fit : o.Fit) (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows slot = ok (some old))
      (write : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows slot = ok (some old, back))
      (busy : old.port ≠ 0#u16 ∨ old.tx.len ≠ 0#usize) :
      Refitted s slot queues o false { s with rows := back (some old) }
  | done {old back} (fit : o.Fit) (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows slot = ok (some old))
      (write : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows slot = ok (some old, back))
      (port : old.port = 0#u16) (idle : old.tx.len = 0#usize) :
      Refitted s slot queues o true { s with rows := back (some (refitted old queues)) }

variable {mem}

/-- Queues that no socket can have are refused. -/
theorem refit_unfit (s : Udp X M P R AD) (slot : Usize) {queues : memory.RowMemory M P} {o : QueueSlices}
    (reads : ReadAs mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst queues.rx queues.tx o)
    (unfit : ¬ o.Fit) : Udp.refit mem s slot queues = ok (false, s) := by
  obtain ⟨fits, fit, is⟩ := memory_fits_read (mutM := mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (mutP := mem.coreconvertAsMutSelf_PayloadSliceU8Inst) reads
  obtain rfl : fits = false := by simpa using mt is.mp unfit
  rw [Udp.refit, fit, bind_ok]
  rfl

theorem refit_returns (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (s : Udp X M P R AD) (slot : Usize)
    {queues : memory.RowMemory M P} {o : QueueSlices}
    (reads : ReadAs mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst queues.rx queues.tx o) :
    ∃ done s', Udp.refit mem s slot queues = ok (done, s') ∧ Refitted mem s slot queues o done s' := by
  by_cases fit : o.Fit
  · obtain ⟨_, fits, is⟩ := memory_fits_read (mutM := mem.coreconvertAsMutSelf_MetaSliceMetaInst)
      (mutP := mem.coreconvertAsMutSelf_PayloadSliceU8Inst) reads
    rw [Udp.refit, fits, bind_ok, is.mpr fit]
    obtain ⟨_ | old, back, access⟩ := rows.law.agree s.rows slot
    · refine ⟨_, _, ?_, .absent fit access.row⟩
      simp [access.row_mut, rows.none_back _ _ _ access.row_mut]
    · by_cases busy : old.port ≠ 0#u16 ∨ old.tx.len ≠ 0#usize
      · refine ⟨_, _, ?_, .busy fit access.row access.row_mut busy⟩
        have held : old.port.val = 0 → old.tx.len.val ≠ 0 := by rcases busy with _ | _ <;> scalar_tac
        simp +contextual [access.row_mut, held]
      · obtain ⟨port, idle⟩ := not_or.mp busy
        rw [not_not] at port idle
        refine ⟨_, _, ?_, .done fit access.row access.row_mut port idle⟩
        simp [access.row_mut, port, idle, clear_eq, refitted]
  · exact ⟨_, _, refit_unfit s slot reads fit, .unfit fit⟩

end UdpLayerSim
