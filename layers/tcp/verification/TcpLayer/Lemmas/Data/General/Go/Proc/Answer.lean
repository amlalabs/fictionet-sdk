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
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Data.General.Go.Proc.Alive
import TcpLayer.Lemmas.Data.General.Go.Proc.Probe.ZwpOfProbeSync
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

/-! # The probe answer of a processed ACK arrival (`TcpLayerTopDataGeneralGoProcAnswer`)

`TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_probe_answer_spec` reads the
native ACK stage's zero-window probe answer (RFC 9293 section 3.8.6.1): the
stage keeps `probe_answered` or sets it to `Yes` from `probe_seen`
(`zwp_acked`), and on a `Go` with the send window zero after it on a row that
had seen a probe, the probes are answered.

For a processed arrival whose ACK stage goes on (`arrive_ack_with = ok (.Go,
c2)`) and whose receive tail keeps the probe answer and the send window
(`c'.probe_answered = c2.probe_answered`, `c'.send.window = c2.send.window`,
as `TcpLayerTopDataGeneralGo.go_slice_keep`'s `c'.send = c2.send` and the
tail's frame give):

* `proc_probe_answer`: the premises `hans` and `hzero` of
  `TcpLayerTopDataGeneralGoProcProbe.zwp_of_probeSync` and `probeSync_proc`
  for the row `c'` the arrival leaves;
* `proc_zwp`: `alive_sync_proc`'s `hzwp` from the old row's probe record and
  the new row's effective window read against the log.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveSyncSpec TcpLayerTopCloseArriveAckSpec
open TcpLayerTopCloseArriveCcSpec TcpLayerTopCloseArriveUnaSpec
open TcpLayerTopDataGeneralGoProcAlive TcpLayerTopDataGeneralGoProcProbe

set_option autoImplicit false

namespace TcpLayerTopDataGeneralGoProcAnswer

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **`hans` and `hzero` of a processed ACK arrival.** `c` is the row before
the arrival (a non-`TimeWait` synchronized state with the bounds
`arrive_ack_with` needs), `c2` the row its ACK stage leaves with `Go`, `c'`
the row after the receive tail, which keeps the probe answer and the send
window. -/
theorem proc_probe_answer
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
              c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hflightWf : PlanningFlightWf lwE c)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (hpa : c'.probe_answered = c2.probe_answered)
    (hwin : c'.send.window = c2.send.window)
    (acked : c2.send.iss.val < c2.send.una.val) :
    (c'.probe_answered = c.probe_answered ∨
      (c'.probe_answered = .Yes ∧ c.retrans.probe_seen = true)) ∧
    (c'.send.window = 0#u64 → c.retrans.probe_seen = true → c'.probe_answered = .Yes) := by
  obtain ⟨hans, hzero, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_probe_answer_spec iR iM eR eM lwB lwE
      c seg sack sack_len hstate hcms hsend_buf hflightWf hsacked hiss_lo hiss_hi huna_ge huna_le_max
      hmax_lim huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize hgo
  rw [hpa, hwin]
  exact ⟨hans, hzero rfl acked⟩

#print axioms proc_probe_answer

/-- **`alive_sync_proc`'s `hzwp` of a processed ACK arrival**, from the old
row's probe record, the native ACK stage's answer (`proc_probe_answer`) and
the new row's window read against the log with the receive appended
(`hwnd`). -/
theorem proc_zwp
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {inc : Inc Msg} {x : Rx}
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
              c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hcms : ColdMaskSound c)
    (hsend_buf : RingWf lwB c.send_buffer)
    (hflightWf : PlanningFlightWf lwE c)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (huna_ge : c.send.iss.val ≤ c.send.una.val) (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hmax_lim : c.send.max.val ≤ seq.LIMIT.val) (huna_lim : c.send.una.val < seq.LIMIT.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val)
    (hsh : c.agreed.send_shift.val ≤ 14)
    (hwf : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight_usize : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits)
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
  obtain ⟨hans, hzero⟩ := proc_probe_answer lwB lwE hstate hcms hsend_buf hflightWf hsacked hiss_lo
    hiss_hi huna_ge huna_le_max hmax_lim huna_lim hrx_lim hsh hwf hvalid hbound hflight_usize
    hgo hpa hwin acked
  exact zwp_of_probeSync hold hft hans hzero hwnd

#print axioms proc_zwp

end TcpLayerTopDataGeneralGoProcAnswer
