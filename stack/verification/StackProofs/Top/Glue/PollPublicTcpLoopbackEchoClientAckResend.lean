import TcpLayer.Effect.Arrive.AdvanceUnaInner
import TcpLayer.Effect.Arrive.AdvanceUna
import TcpLayer.Effect.Arrive.LeftHandshakeEdge
import TcpLayer.Effect.Arrive.SampleFromAck
import TcpLayer.Effect.Arrive.Sample
import TcpLayer.Effect.Arrive.SampleKarn
import TcpLayer.Effect.Conn.SetRetransmit
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst

/-! # The native hot advancing ACK keeps the owed retransmission

On the hot path of `Conn::advance_una_inner` (layers/tcp/src/arrive.rs
1807-1900: `COLD_RX | COLD_LIMITED` clear, no ECN block, recovery not Fast)
nothing writes `incarnation.resend`: the handshake edge writes the mask and
RTT, `sample_from_ack` the RTT and congestion, `open_ack` the congestion, and
the timer tail the timers and retransmission bookkeeping. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

private theorem sample_from_ack_resend {row sampled : conn.Conn B E} {ack : U64}
    {stamps : Option (U32 × U32)}
    (run : arrive.Conn.sample_from_ack iR iM eR eM row stamps ack = ok sampled) :
    sampled.incarnation.resend = row.incarnation.resend := by
  cases (sample_from_ack_effect iR iM eR eM row sampled stamps ack).mp run with
  | echoed _ _ _ sample =>
    obtain ⟨_, _, _, rfl⟩ := sample_changes iR iM eR eM _ _ _ sample
    rfl
  | unechoed => rfl
  | timed _ _ sample =>
    obtain ⟨_, _, _, rfl⟩ := sample_karn_changes iR iM eR eM _ _ sample
    rfl
  | untimed => rfl

private theorem set_retransmit_resend {row after : conn.Conn B E} {at_ : U64}
    (run : conn.Conn.set_retransmit iR iM eR eM row at_ = ok after) :
    after.incarnation.resend = row.incarnation.resend := by
  rw [conn.Conn.set_retransmit_eq] at run
  obtain ⟨_, _, result⟩ := Library.bind_ok_inv run
  rw [← Library.ok_inj result]

private theorem edge_hot {row entered : conn.Conn B E} {issNext ack : U64} {buf : ring.Ring B}
    (run : AdvanceUnaHandshake iR iM eR eM row issNext ack buf entered) :
    entered.incarnation.resend = row.incarnation.resend ∧
    entered.incarnation.congestion = row.incarnation.congestion ∧
    (∀ bits : Nat, bits &&& conn.COLD_IW.val = 0 →
      entered.incarnation.cold_mask.val &&& bits = row.incarnation.cold_mask.val &&& bits) := by
  cases run with
  | past_edge => exact ⟨rfl, rfl, fun _ _ => rfl⟩
  | left_edge _ edge =>
    cases (left_handshake_edge_effect iR iM eR eM _ _ _ _).mp edge <;>
      exact ⟨rfl, rfl, fun bits disjoint =>
        leftHandshakeMask_other_bits row.incarnation.cold_mask _ bits disjoint⟩

private theorem congestion_hot_resend {row entered after : conn.Conn B E}
    {ack acked : U64} {stamps : Option (U32 × U32)}
    (run : AdvanceUnaCongestion iR iM eR eM row entered ack acked stamps false after)
    (mask : entered.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED) = 0#u8)
    (nonFast : entered.incarnation.congestion.recovery ≠ .Fast) :
    after.incarnation.resend = entered.incarnation.resend := by
  cases run with
  | cold guard _ =>
    rcases guard with cold | echo
    · exact absurd mask cold
    · cases echo
  | fast _ _ sample fast _ =>
    obtain ⟨r, sampled⟩ := sample_from_ack_congestion iR iM eR eM _ _ _ _ sample
    rw [sampled, TcpLayerTopDataGeneralGoAdvCong.hyAcked_recovery] at fast
    exact absurd fast nonFast
  | @open_ack sampledRow _ _ _ sample _ _ =>
    change sampledRow.incarnation.resend = entered.incarnation.resend
    exact sample_from_ack_resend iR iM eR eM sample

/-- The hot advancing ACK leaves `incarnation.resend` as it was. -/
theorem advance_una_inner_hot_resend {row after : conn.Conn B E} {ack : U64}
    {stamps : Option (U32 × U32)}
    (run : arrive.Conn.advance_una_inner iR iM eR eM row ack stamps false = ok after)
    (mask : row.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED) = 0#u8)
    (nonFast : row.incarnation.congestion.recovery ≠ .Fast) :
    after.incarnation.resend = row.incarnation.resend := by
  have entry {entered : conn.Conn B E} {issNext : U64} {buf : ring.Ring B}
      {flightResult : Bool × flight.Flight E}
      (edge : AdvanceUnaHandshake iR iM eR eM (advanceUnaFlight row flightResult) issNext ack buf
        entered) :
      entered.incarnation.resend = row.incarnation.resend ∧
      entered.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED) = 0#u8 ∧
      entered.incarnation.congestion.recovery ≠ .Fast := by
    obtain ⟨resend, congestion, keeps⟩ := edge_hot iR iM eR eM edge
    refine ⟨resend, ?_, by rw [congestion]; exact nonFast⟩
    have disjoint : (conn.COLD_RX ||| conn.COLD_LIMITED).val &&& conn.COLD_IW.val = 0 := by
      rw [conn.COLD_RX_eq, conn.COLD_LIMITED_eq, conn.COLD_IW_eq]
      decide
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_and, keeps _ disjoint]
    exact congrArg UScalar.val mask
  have native := (advance_una_inner_effect iR iM eR eM row ack stamps false after).mp run
  cases native with
  | all_acked _ _ _ _ _ _ edge cong _ timer =>
    obtain ⟨r1, m1, f1⟩ := entry edge
    have r2 := congestion_hot_resend iR iM eR eM cong m1 f1
    cases timer with
    | disarm _ set | hold_rearm _ _ _ _ set =>
      exact (set_retransmit_resend iR iM eR eM set).trans (r2.trans r1)
    | hold_keep => exact r2.trans r1
  | in_flight _ _ _ _ _ _ edge cong _ _ timer idle =>
    obtain ⟨r1, m1, f1⟩ := entry edge
    have r2 := congestion_hot_resend iR iM eR eM cong m1 f1
    cases timer with
    | rearm _ set =>
      have r3 := set_retransmit_resend iR iM eR eM set
      cases idle <;> exact r3.trans (r2.trans r1)
    | hold_keep => cases idle <;> exact r2.trans r1

#print axioms advance_una_inner_hot_resend

end TcpEffect
