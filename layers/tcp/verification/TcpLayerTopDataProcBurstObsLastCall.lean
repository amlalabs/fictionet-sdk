import TcpLayerTopDataRfcLossHost
import TcpLayerTopDataRfcTick
import TcpLayerTopDataProcSnd
import RttSpec
import TcpProtoSpec.Progress

/-! # TcpLayerTopDataProcBurstObs: lastCall after a snoc of an entry that is not a call -/

open TcpProtoSpec TcpProtoSpec.HostForm

open TcpLayerUser (prefixes_snoc)

open TcpLayerTopDataRfc TcpLayerTopDataRfcRx TcpLayerTopDataRfcReact

open TcpLayerTopDataRfcLoss TcpLayerTopDataRfcLossHost TcpLayerTopDataRfcTick

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataProcBurstObs

variable {Message : Type}

theorem lastCall_snoc_of_none {α : Type} (tr : List (Entry Message)) (e : Entry Message)
    (f : UserCall → Option α)
    (h : match e with | .user _ c => f c = none | _ => True) :
    lastCall (tr ++ [e]) f = lastCall tr f := by
  unfold lastCall
  rw [List.reverse_append]
  cases e with
  | user t c => simp at h; simp [h]
  | _ => simp

end TcpLayerTopDataProcBurstObs
