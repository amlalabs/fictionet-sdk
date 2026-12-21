import TcpLayer.Effect.Arrive.AdvanceUnaInner
import TcpLayer.Effect.Arrive.AdvanceUna
import TcpLayer.Effect.Arrive.LeftHandshakeEdge
import TcpLayer.Effect.Arrive.SampleFromAck
import TcpLayer.Effect.Conn.SetRetransmit
import TcpLayer.Effect.Conn.TimersSettle
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Stream.Closed.Rx

/-! # The native hot advancing ACK carries every cold-mask bit except COLD_IW -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

private theorem handshake_preserves_hot_inputs {row entered : conn.Conn B E}
    {issNext ack : U64} {buf : ring.Ring B}
    (run : AdvanceUnaHandshake iR iM eR eM row issNext ack buf entered) :
    (∀ bits : Nat, bits &&& conn.COLD_IW.val = 0 →
      entered.incarnation.cold_mask.val &&& bits = row.incarnation.cold_mask.val &&& bits) ∧
    entered.incarnation.congestion = row.incarnation.congestion := by
  cases run with
  | past_edge => exact ⟨fun _ _ => rfl, rfl⟩
  | left_edge _ edge =>
    cases (left_handshake_edge_effect iR iM eR eM _ _ _ _).mp edge <;>
      exact ⟨fun bits disjoint => leftHandshakeMask_other_bits row.incarnation.cold_mask _ bits disjoint, rfl⟩

private theorem sample_preserves_mask {row sampled : conn.Conn B E} {ack : U64} {stamps : Option (U32 × U32)}
    (run : arrive.Conn.sample_from_ack iR iM eR eM row stamps ack = ok sampled) :
    sampled.incarnation.cold_mask = row.incarnation.cold_mask := by
  cases (sample_from_ack_effect iR iM eR eM row sampled stamps ack).mp run with
  | echoed _ _ _ _ sample =>
    obtain ⟨_, _, _, rfl⟩ := sample_changes iR iM eR eM _ _ _ _ sample
    dsimp only [TcpEffect.sampled, TcpEffect.rounded]; split <;> rfl
  | unechoed _ _ _ _ => rfl
  | timed _ _ _ sample =>
    obtain ⟨_, _, _, rfl⟩ := sample_karn_changes iR iM eR eM _ _ _ sample
    dsimp only [TcpEffect.sampled, TcpEffect.rounded]; split <;> rfl
  | untimed _ _ _ => rfl

private theorem timer_preserves_hot_fields {row after : conn.Conn B E} {at_ : U64}
    (run : conn.Conn.set_retransmit iR iM eR eM row at_ = ok after) :
    after.incarnation.cold_mask = row.incarnation.cold_mask ∧
      after.incarnation.congestion = row.incarnation.congestion := by
  rw [conn.Conn.set_retransmit_eq] at run
  obtain ⟨_, _, result⟩ := Library.bind_ok_inv run
  rw [← Library.ok_inj result]
  exact ⟨rfl, rfl⟩

private theorem congestion_preserves_hot_mask {row entered after : conn.Conn B E}
    {ack acked : U64} {stamps : Option (U32 × U32)}
    (run : AdvanceUnaCongestion iR iM eR eM row entered ack acked stamps false after)
    (mask : entered.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED) = 0#u8)
    (nonFast : entered.incarnation.congestion.recovery ≠ .Fast) :
    after.incarnation.cold_mask = entered.incarnation.cold_mask ∧
    (entered.incarnation.congestion.cwnd.val ≤ 1073725440 →
      entered.incarnation.congestion.cwnd.val ≤ after.incarnation.congestion.cwnd.val) ∧
    after.incarnation.congestion.recovery = .None := by
  cases run with
  | cold guard _ =>
    rcases guard with cold | echo
    · exact absurd mask cold
    · cases echo
  | fast _ _ sample fast _ =>
    obtain ⟨pass, r, sampled⟩ := sample_from_ack_congestion iR iM eR eM _ _ _ _ sample
    rw [sampled, TcpLayerTopDataGeneralGoAdvCong.hyAcked_recovery] at fast
    exact absurd fast nonFast
  | @open_ack sampledRow newCong _ _ sample _ opened =>
    refine ⟨?_, ?_, ?_⟩
    · change sampledRow.incarnation.cold_mask = entered.incarnation.cold_mask
      exact sample_preserves_mask iR iM eR eM sample
    · change (_ ≤ 1073725440 → _ ≤ newCong.cwnd.val)
      intro bounded
      obtain ⟨pass, r, sampled⟩ := sample_from_ack_congestion iR iM eR eM _ _ _ _ sample
      have same : sampledRow.incarnation.congestion.cwnd = entered.incarnation.congestion.cwnd := (congrArg congestion.Congestion.cwnd sampled).trans
        (TcpLayerTopDataGeneralGoAdvCong.hyAcked_cwnd entered.incarnation.congestion ack entered.incarnation.send.max pass r)
      have boundedSample := bounded
      rw [← same] at boundedSample
      have grows := TcpLayerTopStreamClosedRx.open_ack_cwnd_ge opened boundedSample
      rwa [same] at grows
    · exact congrArg congestion.Congestion.recovery
        (TcpLayerTopDataGeneralGoAdvCong.open_ack_step opened).1

private theorem hot_fields_at_congestion {row entered after : conn.Conn B E}
    {issNext ack acked : U64} {buf : ring.Ring B} {flightResult : Bool × flight.Flight E}
    {stamps : Option (U32 × U32)}
    (edge : AdvanceUnaHandshake iR iM eR eM (advanceUnaFlight row flightResult) issNext ack buf entered)
    (cong : AdvanceUnaCongestion iR iM eR eM row entered ack acked stamps false after)
    (mask : row.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED) = 0#u8)
    (nonFast : row.incarnation.congestion.recovery ≠ .Fast) :
    (∀ bits : Nat, bits &&& conn.COLD_IW.val = 0 →
      after.incarnation.cold_mask.val &&& bits = row.incarnation.cold_mask.val &&& bits) ∧
    (row.incarnation.congestion.cwnd.val ≤ 1073725440 →
      row.incarnation.congestion.cwnd.val ≤ after.incarnation.congestion.cwnd.val) ∧
    after.incarnation.congestion.recovery = .None := by
  obtain ⟨edgeMask, edgeCongestion⟩ := handshake_preserves_hot_inputs iR iM eR eM edge
  have enteredMask : entered.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED) = 0#u8 := by
    have disjoint : (conn.COLD_RX ||| conn.COLD_LIMITED).val &&& conn.COLD_IW.val = 0 := by
      rw [conn.COLD_RX_eq, conn.COLD_LIMITED_eq, conn.COLD_IW_eq]
      decide
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_and, edgeMask _ disjoint]
    exact congrArg UScalar.val mask
  have eqCong : entered.incarnation.congestion = row.incarnation.congestion := edgeCongestion
  have ⟨postMask, grows, recovery⟩ := congestion_preserves_hot_mask iR iM eR eM cong enteredMask (by rwa [eqCong])
  refine ⟨fun bits disjoint => by rw [postMask]; exact edgeMask bits disjoint, ?_, recovery⟩
  intro bound
  exact (show entered.incarnation.congestion.cwnd.val = row.incarnation.congestion.cwnd.val by rw [eqCong]) ▸
    grows (by rwa [eqCong])

/-- The actual native non-ECN, non-fast-recovery advancing ACK preserves all
mask bits besides the initial-window bit. Both timer branches preserve this
result. When the original cwnd is within the native cap, it does not shrink. -/
theorem advance_una_inner_hot_fields_with_recovery {row after : conn.Conn B E} {ack : U64} {stamps : Option (U32 × U32)}
    (run : arrive.Conn.advance_una_inner iR iM eR eM row ack stamps false = ok after)
    (mask : row.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED) = 0#u8)
    (nonFast : row.incarnation.congestion.recovery ≠ .Fast) :
    (∀ bits : Nat, bits &&& conn.COLD_IW.val = 0 →
      after.incarnation.cold_mask.val &&& bits = row.incarnation.cold_mask.val &&& bits) ∧
    (row.incarnation.congestion.cwnd.val ≤ 1073725440 →
      row.incarnation.congestion.cwnd.val ≤ after.incarnation.congestion.cwnd.val) ∧
    after.incarnation.congestion.recovery = .None := by
  have native := (advance_una_inner_effect iR iM eR eM row ack stamps false after).mp run
  cases native with
  | all_acked _ _ _ _ _ _ edge cong _ timer =>
    obtain ⟨keeps, grows, recovery⟩ := hot_fields_at_congestion iR iM eR eM edge cong mask nonFast
    cases timer with
    | disarm _ set | hold_rearm _ _ _ _ set =>
      obtain ⟨newMask, newCong⟩ := timer_preserves_hot_fields iR iM eR eM set
      exact ⟨fun bits disjoint => by rw [newMask]; exact keeps bits disjoint,
        fun bound => by rw [newCong]; exact grows bound,
        by rw [newCong]; exact recovery⟩
    | hold_keep => exact ⟨keeps, grows, recovery⟩
  | in_flight _ _ _ _ _ _ edge cong _ _ timer idle =>
    obtain ⟨keeps, grows, recovery⟩ := hot_fields_at_congestion iR iM eR eM edge cong mask nonFast
    cases timer with
    | rearm _ set =>
      obtain ⟨newMask, newCong⟩ := timer_preserves_hot_fields iR iM eR eM set
      cases idle <;> exact ⟨fun bits disjoint => by rw [newMask]; exact keeps bits disjoint,
        fun bound => by rw [newCong]; exact grows bound,
        by rw [newCong]; exact recovery⟩
    | hold_keep => cases idle <;> exact ⟨keeps, grows, recovery⟩

/-- The original native hot-field readback. -/
theorem advance_una_inner_hot_fields {row after : conn.Conn B E} {ack : U64}
    {stamps : Option (U32 × U32)}
    (run : arrive.Conn.advance_una_inner iR iM eR eM row ack stamps false = ok after)
    (mask : row.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED) = 0#u8)
    (nonFast : row.incarnation.congestion.recovery ≠ .Fast) :
    (∀ bits : Nat, bits &&& conn.COLD_IW.val = 0 →
      after.incarnation.cold_mask.val &&& bits = row.incarnation.cold_mask.val &&& bits) ∧
    (row.incarnation.congestion.cwnd.val ≤ 1073725440 →
      row.incarnation.congestion.cwnd.val ≤ after.incarnation.congestion.cwnd.val) := by
  obtain ⟨bits, cwnd, _⟩ := advance_una_inner_hot_fields_with_recovery iR iM eR eM run mask nonFast
  exact ⟨bits, cwnd⟩

/-- A non-ECN advancing ACK on the native hot path exits with recovery None. -/
theorem advance_una_inner_hot_recovery_none {row after : conn.Conn B E} {ack : U64}
    {stamps : Option (U32 × U32)}
    (run : arrive.Conn.advance_una_inner iR iM eR eM row ack stamps false = ok after)
    (mask : row.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED) = 0#u8)
    (nonFast : row.incarnation.congestion.recovery ≠ .Fast) :
    after.incarnation.congestion.recovery = .None :=
  (advance_una_inner_hot_fields_with_recovery iR iM eR eM run mask nonFast).2.2

/-- TCP's native `advance_una` wrapper supplies the same hot ACK fields. -/
theorem advance_una_hot_fields {row after : conn.Conn B E} {ack : U64} {stamps : Option (U32 × U32)}
    (run : arrive.Conn.advance_una iR iM eR eM row ack stamps = ok after)
    (mask : row.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED) = 0#u8)
    (nonFast : row.incarnation.congestion.recovery ≠ .Fast) :
    (∀ bits : Nat, bits &&& conn.COLD_IW.val = 0 →
      after.incarnation.cold_mask.val &&& bits = row.incarnation.cold_mask.val &&& bits) ∧
    (row.incarnation.congestion.cwnd.val ≤ 1073725440 →
      row.incarnation.congestion.cwnd.val ≤ after.incarnation.congestion.cwnd.val) := by
  let ready : conn.Conn B E := { row with recovery_exit := none }
  have native : arrive.Conn.advance_una_inner iR iM eR eM ready ack stamps false = ok after :=
    (advance_una_eq iR iM eR eM row ack stamps).symm.trans run
  have clear : ready.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED) = 0#u8 := mask
  have notFast : ready.incarnation.congestion.recovery ≠ .Fast := nonFast
  exact advance_una_inner_hot_fields iR iM eR eM (row := ready) (after := after) (ack := ack) (stamps := stamps)
    native clear notFast

private theorem handshake_keeps_iw_clear {row entered : conn.Conn B E}
    {issNext ack : U64} {buf : ring.Ring B} {flightResult : Bool × flight.Flight E}
    (edge : AdvanceUnaHandshake iR iM eR eM (advanceUnaFlight row flightResult) issNext ack buf entered)
    (past : row.incarnation.send.iss.val + 1 < ack.val)
    (clear : row.incarnation.cold_mask.val &&& conn.COLD_IW.val = 0) :
    entered.incarnation.cold_mask.val &&& conn.COLD_IW.val = 0 := by
  have notFirst {next : U64} (add : row.incarnation.send.iss + 1#u64 = ok next) : ack ≠ next := by
    have room : row.incarnation.send.iss.val + (1#u64).val ≤ U64.max := by
      have bound := ack.hBounds
      rw [U64.max_eq]
      change ack.val < 2 ^ 64 at bound
      change row.incarnation.send.iss.val + 1 ≤ _
      omega
    obtain ⟨actual, run, value⟩ := Library.ok_of_spec
      (U64.add_spec (x := row.incarnation.send.iss) (y := 1#u64) room)
    have equal := Result.ok_injective (add.symm.trans run)
    intro same
    have v := congrArg UScalar.val (same.trans equal)
    rw [value] at v
    change ack.val = row.incarnation.send.iss.val + 1 at v
    omega
  cases edge with
  | past_edge _ => exact clear
  | left_edge _ run =>
    cases (left_handshake_edge_effect iR iM eR eM _ _ _ _).mp run with
    | begin_data _ _ _ add | keep_rtt _ add =>
      change (leftHandshakeMask row.incarnation.cold_mask _).val &&& conn.COLD_IW.val = 0
      rw [leftHandshakeMask_iw_bit]
      simp [notFirst add]

private theorem hot_iw_at_congestion {row entered after : conn.Conn B E}
    {issNext ack acked : U64} {buf : ring.Ring B} {flightResult : Bool × flight.Flight E}
    {stamps : Option (U32 × U32)}
    (edge : AdvanceUnaHandshake iR iM eR eM (advanceUnaFlight row flightResult) issNext ack buf entered)
    (cong : AdvanceUnaCongestion iR iM eR eM row entered ack acked stamps false after)
    (mask : row.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED) = 0#u8)
    (nonFast : row.incarnation.congestion.recovery ≠ .Fast)
    (past : row.incarnation.send.iss.val + 1 < ack.val)
    (clear : row.incarnation.cold_mask.val &&& conn.COLD_IW.val = 0) :
    after.incarnation.cold_mask.val &&& conn.COLD_IW.val = 0 := by
  obtain ⟨bits, recovery⟩ := handshake_preserves_hot_inputs iR iM eR eM edge
  have enteredMask : entered.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED) = 0#u8 := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_and, bits _ (by rw [conn.COLD_RX_eq, conn.COLD_LIMITED_eq, conn.COLD_IW_eq]; decide)]
    exact congrArg UScalar.val mask
  have kept := congestion_preserves_hot_mask iR iM eR eM cong enteredMask (by rwa [recovery])
  rw [kept.1]
  exact handshake_keeps_iw_clear iR iM eR eM edge past clear

/-- A hot ACK beyond ISS+1 cannot re-enable the initial-window bit after
native FIN close clears it. -/
theorem advance_una_inner_hot_iw_stays_clear {row after : conn.Conn B E} {ack : U64}
    {stamps : Option (U32 × U32)}
    (run : arrive.Conn.advance_una_inner iR iM eR eM row ack stamps false = ok after)
    (mask : row.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED) = 0#u8)
    (nonFast : row.incarnation.congestion.recovery ≠ .Fast)
    (past : row.incarnation.send.iss.val + 1 < ack.val)
    (clear : row.incarnation.cold_mask.val &&& conn.COLD_IW.val = 0) :
    after.incarnation.cold_mask.val &&& conn.COLD_IW.val = 0 := by
  cases (advance_una_inner_effect iR iM eR eM row ack stamps false after).mp run with
  | all_acked _ _ _ _ _ _ edge cong _ timer =>
    have kept := hot_iw_at_congestion iR iM eR eM edge cong mask nonFast past clear
    cases timer with
    | disarm _ set | hold_rearm _ _ _ _ set =>
      rw [(timer_preserves_hot_fields iR iM eR eM set).1]
      exact kept
    | hold_keep => exact kept
  | in_flight _ _ _ _ _ _ edge cong _ _ timer idle =>
    have kept := hot_iw_at_congestion iR iM eR eM edge cong mask nonFast past clear
    cases timer with
    | rearm _ set =>
      have next := (timer_preserves_hot_fields iR iM eR eM set).1
      cases idle <;> exact next ▸ kept
    | hold_keep => cases idle <;> exact kept

#print axioms advance_una_inner_hot_iw_stays_clear
#print axioms advance_una_inner_hot_fields_with_recovery
#print axioms advance_una_inner_hot_recovery_none
#print axioms advance_una_inner_hot_fields
#print axioms advance_una_hot_fields

end TcpEffect
