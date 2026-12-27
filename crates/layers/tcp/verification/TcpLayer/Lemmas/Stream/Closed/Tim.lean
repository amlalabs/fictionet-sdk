import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.ProbeRto
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape

/-! # TcpLayerTopStreamClosedTim: the expiry closures `tim` and `cwndTim` at a send

`StreamClosed.tim` and `StreamClosed.cwndTim` say every retransmission-timer expiry in
ESTABLISHED with something outstanding that is not the lone zero-window probe is followed by its
congestion record (cwnd at most SMSS, ssthresh at most the loss threshold on a first timeout) and,
once ECT was sent, by `.cwndReduced`. The RTO step logs both in its own entries outside the
persist-probe case (`rtoEntries`, `StreamClosed.backoff`). At a send each record lies before the
send: these are `SentEndpointObl.congRec_new_tim` and `cwndRed_new_tim` (formerly
`EmitStreamOblResidual` fields), read off the log the send is appended to.

The RTO step's persist-probe case (`rtoProbe`) is the specification's lone zero-window probe
(`onlyZeroWindowProbeOutstanding`): the RTO corollary
(`TcpLayerTopStreamProbeRto.onlyZeroWindowProbe_of_rtoProbe`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopStreamClosedTim

section Send
variable {net : Network} {a : Agreed} {tr : List (Entry Msg)}

/-- `SentEndpointObl.congRec_new_tim`, read off `StreamClosed.tim`. -/
theorem StreamClosed.congRec_new_tim (h : StreamClosed deviceMtu (some net) a tr) :
    ∀ i t, i < tr.length → tr[i]? = some (.timerExpired t) →
      established a (proj (tr.take i)) = true →
      (congestionNow (tr.take i)).isSome = true →
      earliestOutstanding a (proj (tr.take i)) ≠ none →
      onlyZeroWindowProbeOutstanding a (proj (tr.take i)) = false →
      ∃ k t' c, i < k ∧ k < tr.length ∧ tr[k]? = some (.congestion t' c) ∧
        c.cwnd ≤ c.smss ∧
        (resentByTimer a (tr.take i) = false →
          c.ssthresh ≤ lossThresholdFor (cubicOn (tr.take i)) (flightSize a (proj (tr.take i))) c.smss) :=
  fun i t _ hi hest hcs heo hz => h.tim i t hi hest hcs heo hz

/-- `SentEndpointObl.cwndRed_new_tim`, read off `StreamClosed.cwndTim`. -/
theorem StreamClosed.cwndRed_new_tim (h : StreamClosed deviceMtu (some net) a tr) :
    ∀ i t, i < tr.length → tr[i]? = some (.timerExpired t) →
      established a (proj (tr.take i)) = true → ectEver (proj (tr.take i)) = true →
      earliestOutstanding a (proj (tr.take i)) ≠ none →
      onlyZeroWindowProbeOutstanding a (proj (tr.take i)) = false →
      ∃ k t', i < k ∧ k < tr.length ∧ tr[k]? = some (.wire (.cwndReduced t')) :=
  fun i t _ hi hest hect heo hz => h.cwndTim i t hi hest hect heo hz

end Send

section Rto
variable {Bf Rn : Type}
  {iR : core.convert.AsRef Bf (Slice U8)} {iM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
  {l : List (CallsEv Msg)} {nm : Nat}

/-- **A native persist-probe expiry is a lone zero-window probe** (the RTO
corollary, `TcpLayerTopStreamProbeRto.onlyZeroWindowProbe_of_rtoProbe`, same statement): a
synchronized row outside TIME-WAIT with something outstanding whose RTO step takes the probe
exemption (`rtoProbe`) has, in the specification, only the zero-window probe outstanding. -/
theorem onlyZeroWindowProbe_of_rtoProbe {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hntw : row.state ≠ .TimeWait) (hiss_le : row.send.iss.val ≤ row.send.una.val)
    (hflight : row.send.una.val < row.send.max.val)
    (hprobe : TcpLayerTopTimersTickRtoShape.rtoProbe row = true) :
    onlyZeroWindowProbeOutstanding inc.agreed inc.proto = true :=
  TcpLayerTopStreamProbeRto.onlyZeroWindowProbe_of_rtoProbe hm hft hntw hiss_le hflight hprobe

/-- An expiry the closures count (`onlyZeroWindowProbeOutstanding` false) takes no persist-probe
exemption in the RTO step. -/
theorem rtoProbe_false {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hntw : row.state ≠ .TimeWait) (hiss_le : row.send.iss.val ≤ row.send.una.val)
    (hflight : row.send.una.val < row.send.max.val)
    (hz : onlyZeroWindowProbeOutstanding inc.agreed (proj (entries inc.log)) = false) :
    TcpLayerTopTimersTickRtoShape.rtoProbe row = false := by
  cases hp : TcpLayerTopTimersTickRtoShape.rtoProbe row
  · rfl
  · have := onlyZeroWindowProbe_of_rtoProbe hm hft hntw hiss_le hflight hp
    change onlyZeroWindowProbeOutstanding inc.agreed inc.proto = false at hz
    rw [this] at hz
    cases hz

end Rto

end TcpLayerTopStreamClosedTim
