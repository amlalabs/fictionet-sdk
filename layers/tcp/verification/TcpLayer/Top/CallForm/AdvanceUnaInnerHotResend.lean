import TcpLayer.Effect.Arrive.AdvanceUnaInner
import TcpLayer.Effect.Arrive.AdvanceUna
import TcpLayer.Effect.Arrive.LeftHandshakeEdge
import TcpLayer.Effect.Arrive.SampleFromAck
import TcpLayer.Effect.Conn.SetRetransmit
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Predicted.Rxw.Keeps

/-! # The advancing ACK clears the owed retransmission exactly at SND.MAX

On the hot path of `Conn::advance_una_inner` (layers/tcp/src/arrive.rs:
`COLD_RX | COLD_LIMITED` clear, no ECN block, recovery not Fast) only the
`ack >= self.incarnation.send.max` block writes `incarnation.resend`, to `No`:
the handshake edge writes the mask and RTT, `sample_from_ack` the RTT and
congestion, `open_ack` the congestion, and the timer tail the timers and
retransmission bookkeeping. None of them moves SND.MAX or counts a segment as sent.
Off the hot path too, an ACK of everything sent leaves no retransmission owed. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp TcpEffect

set_option autoImplicit false

namespace TcpLayerTop

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

private theorem sample_from_ack_kept {row sampled : conn.Conn B E} {ack : U64}
    {stamps : Option (U32 × U32)}
    (run : arrive.Conn.sample_from_ack iR iM eR eM row stamps ack = ok sampled) :
    sampled.incarnation.resend = row.incarnation.resend ∧
    sampled.incarnation.send.max = row.incarnation.send.max ∧
    sampled.incarnation.send_cold.iw_sent = row.incarnation.send_cold.iw_sent := by
  obtain ⟨_, _, _, e⟩ := sample_from_ack_changes iR iM eR eM row sampled stamps ack run
  rw [e]
  exact ⟨rfl, rfl, rfl⟩

private theorem set_retransmit_kept {row after : conn.Conn B E} {at_ : U64}
    (run : conn.Conn.set_retransmit iR iM eR eM row at_ = ok after) :
    after.incarnation.resend = row.incarnation.resend ∧
    after.incarnation.send.max = row.incarnation.send.max ∧
    after.incarnation.send_cold.iw_sent = row.incarnation.send_cold.iw_sent := by
  rw [conn.Conn.set_retransmit_eq] at run
  have result := run
  rw [← Library.ok_inj result]
  exact ⟨rfl, rfl, rfl⟩

private theorem edge_hot {row entered : conn.Conn B E} {issNext ack : U64} {buf : ring.Ring B}
    (run : AdvanceUnaHandshake iR iM eR eM row issNext ack buf entered) :
    entered.incarnation.resend = row.incarnation.resend ∧
    entered.incarnation.send.max = row.incarnation.send.max ∧
    entered.incarnation.send_cold.iw_sent = row.incarnation.send_cold.iw_sent ∧
    entered.incarnation.congestion = row.incarnation.congestion ∧
    (∀ bits : Nat, bits &&& conn.COLD_IW.val = 0 →
      entered.incarnation.cold_mask.val &&& bits = row.incarnation.cold_mask.val &&& bits) := by
  cases run with
  | past_edge => exact ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  | left_edge _ edge =>
    cases (left_handshake_edge_effect iR iM eR eM _ _ _ _).mp edge <;>
      exact ⟨rfl, rfl, rfl, rfl, fun bits disjoint =>
        leftHandshakeMask_other_bits row.incarnation.cold_mask _ bits disjoint⟩

private theorem congestion_hot_kept {row entered after : conn.Conn B E}
    {ack acked : U64} {stamps : Option (U32 × U32)}
    (run : AdvanceUnaCongestion iR iM eR eM row entered ack acked stamps false after)
    (mask : entered.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED) = 0#u8)
    (nonFast : entered.incarnation.congestion.recovery ≠ .Fast) :
    after.incarnation.resend = entered.incarnation.resend ∧
    after.incarnation.send.max = entered.incarnation.send.max ∧
    after.incarnation.send_cold.iw_sent = entered.incarnation.send_cold.iw_sent := by
  cases run with
  | cold guard _ =>
    rcases guard with cold | echo
    · exact absurd mask cold
    · cases echo
  | fast _ _ sample fast _ =>
    obtain ⟨pass, r, sampled⟩ := sample_from_ack_congestion iR iM eR eM _ _ _ _ sample
    rw [sampled, TcpLayerTopDataGeneralGoAdvCong.hyAcked_recovery] at fast
    exact absurd fast nonFast
  | @open_ack sampledRow _ _ _ sample _ _ =>
    change sampledRow.incarnation.resend = entered.incarnation.resend ∧
      sampledRow.incarnation.send.max = entered.incarnation.send.max ∧
      sampledRow.incarnation.send_cold.iw_sent = entered.incarnation.send_cold.iw_sent
    exact sample_from_ack_kept iR iM eR eM sample

/-- What the hot path has kept when it comes to the timer. -/
private theorem hot_kept {row entered after : conn.Conn B E} {issNext ack acked : U64} {buf : ring.Ring B}
    {flightResult : Bool × flight.Flight E} {stamps : Option (U32 × U32)}
    (edge : AdvanceUnaHandshake iR iM eR eM (advanceUnaFlight row flightResult) issNext ack buf entered)
    (cong : AdvanceUnaCongestion iR iM eR eM row entered ack acked stamps false after)
    (mask : row.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED) = 0#u8)
    (nonFast : row.incarnation.congestion.recovery ≠ .Fast) :
    after.incarnation.resend = row.incarnation.resend ∧
    after.incarnation.send.max = row.incarnation.send.max ∧
    after.incarnation.send_cold.iw_sent = row.incarnation.send_cold.iw_sent := by
  obtain ⟨resend, max, count, congestion, keeps⟩ := edge_hot iR iM eR eM edge
  have disjoint : (conn.COLD_RX ||| conn.COLD_LIMITED).val &&& conn.COLD_IW.val = 0 := by
    rw [conn.COLD_RX_eq, conn.COLD_LIMITED_eq, conn.COLD_IW_eq]
    decide
  have hot : entered.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED) = 0#u8 := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_and, keeps _ disjoint]
    exact congrArg UScalar.val mask
  obtain ⟨resend', max', count'⟩ := congestion_hot_kept iR iM eR eM cong hot (by rw [congestion]; exact nonFast)
  exact ⟨resend'.trans resend, max'.trans max, count'.trans count⟩

/-- The hot advancing ACK clears `incarnation.resend` when it acknowledges everything sent
(`ack` reaches SND.MAX) and leaves it as it was otherwise. -/
theorem advance_una_inner_hot_resend {row after : conn.Conn B E} {ack : U64}
    {stamps : Option (U32 × U32)}
    (run : arrive.Conn.advance_una_inner iR iM eR eM row ack stamps false = ok after)
    (mask : row.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED) = 0#u8)
    (nonFast : row.incarnation.congestion.recovery ≠ .Fast) :
    after.incarnation.resend =
      if row.send.max.val ≤ ack.val then .No else row.incarnation.resend := by
  cases (advance_una_inner_effect iR iM eR eM row ack stamps false after).mp run with
  | all_acked _ _ _ _ _ _ edge cong reached timer =>
    obtain ⟨-, max, -⟩ := hot_kept iR iM eR eM edge cong mask nonFast
    rw [ite_eq_left (show row.send.max.val ≤ ack.val from congrArg UScalar.val max ▸ reached)]
    cases timer with
    | set set => exact (set_retransmit_kept iR iM eR eM set).1
  | in_flight _ _ _ _ _ _ edge cong below _ timer idle =>
    obtain ⟨resend, max, -⟩ := hot_kept iR iM eR eM edge cong mask nonFast
    rw [ite_eq_right (show ¬ row.send.max.val ≤ ack.val from Nat.not_le.mpr (congrArg UScalar.val max ▸ below))]
    cases timer with
    | set set => cases idle <;> exact (set_retransmit_kept iR iM eR eM set).1.trans resend

/-- The hot advancing ACK counts no segment as sent in the initial window. -/
theorem advance_una_inner_hot_iw_sent {row after : conn.Conn B E} {ack : U64} {stamps : Option (U32 × U32)}
    (run : arrive.Conn.advance_una_inner iR iM eR eM row ack stamps false = ok after)
    (mask : row.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED) = 0#u8)
    (nonFast : row.incarnation.congestion.recovery ≠ .Fast) :
    after.incarnation.send_cold.iw_sent = row.incarnation.send_cold.iw_sent := by
  cases (advance_una_inner_effect iR iM eR eM row ack stamps false after).mp run with
  | all_acked _ _ _ _ _ _ edge cong _ timer =>
    cases timer with
    | set set => exact (set_retransmit_kept iR iM eR eM set).2.2.trans (hot_kept iR iM eR eM edge cong mask nonFast).2.2
  | in_flight _ _ _ _ _ _ edge cong _ _ timer idle =>
    cases timer with
    | set set =>
      cases idle <;>
        exact (set_retransmit_kept iR iM eR eM set).2.2.trans (hot_kept iR iM eR eM edge cong mask nonFast).2.2

/-- An ACK of everything sent leaves no retransmission owed, on every path. -/
theorem advance_una_inner_all_acked_resend {row after : conn.Conn B E} {ack : U64} {stamps : Option (U32 × U32)}
    {ece : Bool} (run : arrive.Conn.advance_una_inner iR iM eR eM row ack stamps ece = ok after)
    (all : row.send.max.val ≤ ack.val) : after.incarnation.resend = .No := by
  have max : after.send.max = row.send.max :=
    (TcpLayerTopDataGeneralPredictedRxw.advance_una_inner_full_keeps iR iM eR eM _ _ _ _ _ run).2.2.2.2.2.2.1
  cases (advance_una_inner_effect iR iM eR eM row ack stamps ece after).mp run with
  | all_acked _ _ _ _ _ _ _ _ _ timer =>
    cases timer with
    | set set => exact (set_retransmit_kept iR iM eR eM set).1
  | in_flight _ _ _ _ _ _ _ _ below _ timer idle =>
    cases timer with
    | set set =>
      have kept := (set_retransmit_kept iR iM eR eM set).2.1
      refine absurd all (Nat.not_le.mpr ?_)
      rw [← max]
      cases idle <;> exact congrArg UScalar.val kept ▸ below

end TcpLayerTop
