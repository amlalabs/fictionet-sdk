import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Conn.RtoMs

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopCloseSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveUnaSpec

/-! # TcpLayerTopCloseArriveUnaSpec: advance_una_inner: total spec with timers and its timer, Karn and SYN corollaries -/

/-- The user timeout origin and the ordinary retransmission origin. -/
def ackClocks (limits : conn.RetransLimits) : U64 × U64 :=
  (limits.una_since, limits.retry_since)

section ConnUna
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The retransmission clocks after `advance_una_inner` moved SND.UNA to `ack`: SND.UNA's
time and the retry origin kept or set to now, the probe time kept or cleared, the outstanding time kept or set to
now, and the retransmission timer off, at least now plus the RTO after the ACK's sample, or,
on a full ACK without ECN-Echo while the RFC 3168 section 6.1.2 hold is on, kept as it was.
On a partial ACK (data still outstanding), both origins are now, the R1 advice is cleared,
and with idle on the outstanding time is now. The urgent flag is cleared once the ACK
reaches SND.UP (`advance_una_cold`; with the cold mask clear the flag is already off). -/
def AdvanceUnaTimers (c c' : conn.Conn B E) (ack : U64) (ece_block : Bool) : Prop :=
  (ackClocks c'.retrans = ackClocks c.retrans ∨ ackClocks c'.retrans = (c.now, c.now)) ∧
  (c'.incarnation.retrans.probe_since = c.incarnation.retrans.probe_since ∨ c'.incarnation.retrans.probe_since = seq.FAR) ∧
  (c'.incarnation.outstanding_since = c.incarnation.outstanding_since ∨ c'.incarnation.outstanding_since = c.now) ∧
  (c'.incarnation.timers.retransmit = seq.FAR ∨
    (core.num.U64.saturating_add c.now (TcpEffect.rtoMs c')).val ≤ c'.incarnation.timers.retransmit.val ∨
    (ack = c.incarnation.send.max ∧ ece_block = false ∧ c.incarnation.ecn.timer_hold = true ∧
      c'.incarnation.timers.retransmit = c.incarnation.timers.retransmit)) ∧
  (ack.val < c.incarnation.send.max.val → ackClocks c'.retrans = (c.now, c.now) ∧ c'.incarnation.retrans.r1_advised = false ∧
    (c.incarnation.idle = .On → c'.incarnation.outstanding_since = c.now)) ∧
  c'.incarnation.send_cold.urgent_active =
    (if c.incarnation.send_cold.urgent_active && (ack >= c.incarnation.send_cold.urgent) then false
     else c.incarnation.send_cold.urgent_active)

/-- The RTO after `begin_data` stays in a range `[1000, 60000]` ms the RTO was in (RFC 6298
section 5.7: 3 s once data begins after a timed-out SYN). -/
theorem begin_data_rto_range {t t' : fictionet_core.rtt.Tcp}
    (run : fictionet_core.rtt.Tcp.begin_data t = ok t')
    (floor : 1000 ≤ t.rto.val) (cap : t.rto.val ≤ 60000) :
    1000 ≤ t'.rto.val ∧ t'.rto.val ≤ 60000 := by
  unfold fictionet_core.rtt.Tcp.begin_data at run
  split at run
  · obtain rfl := TcpLayerArrive.ok_inj run.symm
    exact ⟨show 1000 ≤ (3000#u128 : U128).val by decide,
      show (3000#u128 : U128).val ≤ 60000 by decide⟩
  · obtain rfl := TcpLayerArrive.ok_inj run.symm
    exact ⟨floor, cap⟩

end ConnUna
end TcpLayerTopCloseArriveUnaSpec
