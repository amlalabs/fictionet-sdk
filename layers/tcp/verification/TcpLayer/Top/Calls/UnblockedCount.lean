import TcpLayer.Effect.Tcp.LayerUnblocked
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound

/-! # `unblocked` keeps the number of rows -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s s' : Tcp M Bf Rn Rw Ow}

/-- `Layer::unblocked` leaves the row table with the count it had. -/
theorem unblocked_keeps_count
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (run : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked mem s = ok s') :
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows := by
  rw [TcpEffect.Tcp.layer_unblocked_eq] at run
  split at run
  · obtain ⟨_, cleared, same, _⟩ := TcpLayerTopTimersDeferred.clear_deferred_spec mem rows s fun marked => by
      simp only [TcpEffect.Tcp.clear_deferred_eq, lift, Std.bind_ok] at run
      rw [ite_eq_left marked] at run
      obtain ⟨count, counted, _⟩ := Library.bind_ok_inv run
      exact ⟨count, counted⟩
    obtain rfl := Library.ok_inj (cleared.symm.trans run)
    exact same
  · obtain rfl := Library.ok_inj run
    rfl

#print axioms unblocked_keeps_count

end TcpTop
