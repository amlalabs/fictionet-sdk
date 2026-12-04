import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Endpoint
import TcpProtoSpec.Cubic
import Pool
import RttProofs
import TcpProtoSpec.Lookup
import Sockets.Spec.Core
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.NewReno.CubicTimeoutNewrenoRfc

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerNewReno

open TcpLayerArrive (bind_ok_inv ok_inj)
open TcpLayerCongestion (add_ok_val min64_val sub0_val mul_ok_val covers_val)

local notation "nr⟦" c "⟧" =>
  ({ cwnd := (congestion.Congestion.cwnd c).val,
     ssthresh := (congestion.Congestion.ssthresh c).val,
     smss := (congestion.Congestion.mss c).val,
     recover := (congestion.Congestion.recover c).val,
     fastRecovery := match congestion.Congestion.recovery c with
       | .Fast => true
       | _ => false } : TcpProtoSpec.NewReno.State)

/-- Under the cwnd of `sack_window`, `n` more octets past the flight fit
only when the pipe plus `n` is within ssthresh. -/
theorem sack_window_room (c c' : congestion.Congestion) (flight pipe : U64) (n : Nat)
    (h : congestion.sack_window c flight pipe = ok c')
    (hpipe : pipe.val ≤ flight.val) (hfit : flight.val + n ≤ c'.cwnd.val) :
    pipe.val + n ≤ c.ssthresh.val := by
  have hw := (sack_window_rfc c c' flight pipe h).1
  omega

/-- RFC 6675 §5 step (C), "If cwnd - pipe >= 1 SMSS", with the cwnd of its
step (4.2), which is ssthresh: under the cwnd of `sack_window`, a segment
of `smss` octets past the flight fits only when
`TcpProtoSpec.SackRecovery.RoomOk` holds. -/
theorem sack_window_room_rfc (c c' : congestion.Congestion) (flight pipe : U64) (smss : Nat)
    (h : congestion.sack_window c flight pipe = ok c')
    (hpipe : pipe.val ≤ flight.val) (hfit : flight.val + smss ≤ c'.cwnd.val) :
    TcpProtoSpec.SackRecovery.RoomOk c.ssthresh.val pipe.val smss := by
  have hw := sack_window_room c c' flight pipe smss h hpipe hfit
  unfold TcpProtoSpec.SackRecovery.RoomOk
  omega

/-- `new_ack` in fast recovery with SACK, on a partial acknowledgment
(`recovery_ack_sack_rfc`). -/
theorem new_ack_sack_rfc (c c' : congestion.Congestion) (bytes una ack next : U64)
    (hfast : c.recovery = .Fast) (hrepair : c.repair = .Sack)
    (hpartial : ¬ c.recover.val < ack.val)
    (h : congestion.new_ack c bytes una ack next = ok c') :
    c'.cwnd.val = min (min (UScalar.max .U64) (c.cwnd.val + c.mss.val)) 1073725440 ∧
    c'.ssthresh = c.ssthresh ∧
    c'.recover = c.recover ∧ c'.mss = c.mss ∧ c'.repair = c.repair ∧
    c'.recovery = .Fast ∧ c'.duplicate_acks.val = 0 ∧ c'.round_end = c.round_end := by
  rw [new_ack_fast c bytes una ack next hfast] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    recovery_ack_sack_rfc c c' bytes ack hrepair hpartial h
  exact ⟨h1, h2, h3, h4, h5, h6.trans hfast, h7, h8⟩

section Conn

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- On the connection with SACK (`Repair::Sack`, RFC 6675): a partial
acknowledgment in fast recovery is `Conn::sack_recovery` applied to the
state after `congestion.recovery_ack` (`recovery_ack_sack_rfc`) and any
per-round segment-budget reset. -/
theorem conn_recovery_ack_sack_rfc (x d : conn.Conn B E) (acked ack : U64)
    (hfast : x.incarnation.congestion.recovery = .Fast) (hrepair : x.incarnation.congestion.repair = .Sack)
    (hpartial : ¬ x.incarnation.congestion.recover.val < ack.val)
    (h : arrive.Conn.recovery_ack iR iM eR eM x acked ack = ok d) :
    ∃ epSent c,
      arrive.Conn.ep_round_ack iR iM eR eM x ack =
        ok { x with incarnation.send_cold := { x.incarnation.send_cold with ep_seg_sent := epSent } } ∧
      congestion.recovery_ack x.incarnation.congestion acked ack = ok c ∧
      arrive.Conn.sack_recovery iR iM eR eM
        { x with incarnation.congestion := c, incarnation.send_cold := { x.incarnation.send_cold with ep_seg_sent := epSent } } = ok d := by
  obtain ⟨epSent, c, d1, epRun, hc, hd1, hnp, _⟩ := TcpLayerArrive.recovery_ack_steps iR iM eR eM x d acked ack h
  rw [hnp hpartial]
  obtain ⟨-, -, -, -, hrep, hrec, -⟩ :=
    recovery_ack_sack_rfc x.incarnation.congestion c acked ack hrepair hpartial hc
  obtain ⟨-, -, h3⟩ := TcpLayerArrive.recovery_acked_cases iR iM eR eM _ d1 hd1
  exact ⟨epSent, c, epRun, hc, h3 (hrec.trans hfast) (hrep.trans hrepair)⟩

end Conn

/-- CUBIC in fast recovery with SACK (`Repair::Sack`, RFC 6675), on a
partial acknowledgment: cwnd rises by SMSS, the duplicate ACK count is
zero, the CUBIC epoch ends, and nothing else in the congestion state
changes (`recovery_ack_sack_rfc`). -/
theorem cubic_new_ack_sack_newreno_rfc (c c' : congestion.Congestion)
    (cb cb' : congestion.Cubic) (acked ack rtt_ms now : U64) (app_limited : Bool)
    (hfast : c.recovery = .Fast) (hrepair : c.repair = .Sack)
    (hpartial : ¬ c.recover.val < ack.val)
    (h : congestion.cubic_new_ack c cb acked ack rtt_ms now app_limited = ok (c', cb')) :
    c'.cwnd.val = min (min (UScalar.max .U64) (c.cwnd.val + c.mss.val)) 1073725440 ∧
    c'.ssthresh = c.ssthresh ∧
    c'.recover = c.recover ∧ c'.mss = c.mss ∧ c'.repair = c.repair ∧
    c'.recovery = .Fast ∧ c'.duplicate_acks.val = 0 ∧ c'.round_end = c.round_end ∧
    cb' = { cb with epoch_active := false } := by
  obtain ⟨hc2, e⟩ := cubic_new_ack_fast c c' cb cb' acked ack rtt_ms now app_limited hfast h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    recovery_ack_sack_rfc c c' acked ack hrepair hpartial hc2
  exact ⟨h1, h2, h3, h4, h5, h6.trans hfast, h7, h8, e⟩

#print axioms sack_window_room
#print axioms sack_window_room_rfc
#print axioms new_ack_sack_rfc
#print axioms conn_recovery_ack_sack_rfc
#print axioms cubic_new_ack_sack_newreno_rfc
end TcpLayerNewReno
