import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Rto.Specs

/-! # Phase 4 (`TcpLayerTopTimersTickRtoRmiCc`): what a timeout leaves of the congestion state

`congestion_timeout_spec` and `congestion_cubic_timeout_spec` give the fields
`congestion.timeout` and `congestion.cubic_timeout` set. These two specs give the rest:
the fields they leave as they were (`round_end`, `repair`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopTimersTickRow

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickRtoRmiCc

/-- `congestion.timeout` keeps `round_end` and `repair`. -/
theorem congestion_timeout_frame_spec (c c' : congestion.Congestion) (flight next : U64) (resent : Bool)
    (hmss : c.mss.val ≤ 65535)
    (h : congestion.timeout c flight next resent = ok c') :
    c'.round_end = c.round_end ∧ c'.repair = c.repair := by
  obtain ⟨out, run, _, _, _, _, _, _, frame⟩ :=
    TcpLayerTopTimersTickRto.congestion_timeout_spec c flight next resent hmss
  have eq := TcpLayerScoreboard.ok_inj (h.symm.trans run)
  rwa [eq]

/-- `congestion.cubic_timeout` keeps `round_end` and `repair`. -/
theorem congestion_cubic_timeout_frame_spec (c c' : congestion.Congestion) (cb cb' : congestion.Cubic)
    (flight next : U64) (resent : Bool) (hmss : c.mss.val ≤ 65535)
    (h : congestion.cubic_timeout c cb flight next resent = ok (c', cb')) :
    c'.round_end = c.round_end ∧ c'.repair = c.repair := by
  obtain ⟨out, outCubic, run, _, _, _, _, _, _, frame⟩ :=
    TcpLayerTopTimersTickRto.congestion_cubic_timeout_spec c cb flight next resent hmss
  have eq := (Prod.mk.inj (TcpLayerScoreboard.ok_inj (h.symm.trans run))).1
  rwa [eq]

#print axioms congestion_timeout_frame_spec
#print axioms congestion_cubic_timeout_frame_spec

end TcpLayerTopTimersTickRtoRmiCc
