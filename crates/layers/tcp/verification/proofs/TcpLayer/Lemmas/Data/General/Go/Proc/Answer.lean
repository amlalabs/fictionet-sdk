import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.AckProbes
import TcpLayer.Lemmas.Data.General.Go.Proc.Alive
import TcpLayer.Lemmas.Data.General.Go.Proc.Probe.ZwpOfProbeSync
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

/-! # The probe answer of a processed ACK arrival (`TcpLayerTopDataGeneralGoProcAnswer`)

`proc_zwp`: `alive_sync_proc`'s `hzwp` for an arrival whose ACK check goes on and whose receive tail keeps the probe
answer and the send window, from the old row's probe record, what the ACK does to the probes
(`TcpEffect.open_ack_probes`) and the new row's window read against the log. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopDataGeneralGoProcAlive TcpLayerTopDataGeneralGoProcProbe

set_option autoImplicit false

namespace TcpLayerTopDataGeneralGoProcAnswer

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **`alive_sync_proc`'s `hzwp` of a processed ACK arrival**, from the old
row's probe record, the native ACK stage's answer (`TcpEffect.open_ack_probes`) and
the new row's window read against the log with the receive appended
(`hwnd`). -/
theorem proc_zwp
    {c c2 c' : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {inc : Inc Msg} {x : Rx}
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
              c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (hpa : c'.probe_answered = c2.probe_answered)
    (hwin : c'.send.window = c2.send.window)
    (acked : c2.send.iss.val < c2.send.una.val)
    (hold : ProbeSync c inc) (hft : HasFourTuple c.state)
    (hwnd : adoptedZero inc.agreed (inc.proto ++ [.received x]) = true ↔
      c'.send.window = 0#u64) :
    c'.state ≠ .TimeWait →
      ((c'.send.window = 0#u64 ∧ c'.probe_answered = .Yes) ↔
        (adoptedZero inc.agreed (inc.proto ++ [.received x]) &&
          effProbeSent inc.agreed inc.proto) = true) := by
  have probes := TcpEffect.open_ack_probes hstate hgo
  have live : c.state ≠ .TimeWait := by
    rcases hstate with s | s | s | s | s | s <;> rw [s] <;> exact conn.State.noConfusion
  exact zwp_of_probeSync hold hft live (fun yes => probes.answered (hpa ▸ yes))
    (fun shut seen => hpa.trans ((probes.shut acked (hwin ▸ shut)).answered seen)) hwnd

#print axioms proc_zwp

end TcpLayerTopDataGeneralGoProcAnswer
