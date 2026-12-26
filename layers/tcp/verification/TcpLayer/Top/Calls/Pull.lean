import TcpLayer.Lemmas.Close.Pull

/-! # Pulling a report when none is owed -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow) {s : Tcp M Bf Rn Rw Ow} {now : U64}

/-- With no report owed, a pull answers nothing and changes the clock at most. -/
theorem pull_nothing (quiet : s.reports_owed = false) :
    Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
      mem s now = ok (.Nothing, { s with clock := TcpLayerTopClosePull.quietClock s now }) := by
  rw [TcpLayerTopClosePull.takes_pull_spec, quiet]
  rfl

/-- With nothing put off either, or at a time that the clock has reached, the host is the same. -/
theorem pull_nothing_same (quiet : s.reports_owed = false)
    (still : s.deferred_mask = 0#u8 ∨ Machines.callTime now ≤ s.clock.val) :
    Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
      mem s now = ok (.Nothing, s) := by
  rw [pull_nothing mem quiet, TcpLayerTopClosePull.quietClock]
  rcases still with free | reached
  · rw [ite_eq_left free]
  · rw [TcpLayerStepClock.effNow_of_le s now reached, ite_self]

end TcpTop
