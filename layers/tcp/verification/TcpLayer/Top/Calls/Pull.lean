import TcpLayer.Effect.Tcp.TakesPull

/-! # Pulling a report when none is owed -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpTop

/-- With no report owed, a pull answers nothing and returns the same host. -/
theorem pull_nothing {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    {s : Tcp M Bf Rn Rw Ow} {now : U64} (quiet : s.reports_owed = false) :
    Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
      mem s now = ok (.Nothing, s) := by
  simp [TcpEffect.Tcp.takes_pull_eq, quiet]

end TcpTop
