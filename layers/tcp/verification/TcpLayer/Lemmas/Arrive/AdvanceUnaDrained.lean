import TcpLayer.Lemmas.Arrive.AdvanceUnaHotFields
import TcpLayer.Effect.Ring.Clear
import TcpLayer.Effect.Ring.Consume
import Batteries.Tactic.OpenPrivate

/-! # What the native hot advancing ACK leaves once every octet sent is acknowledged

The emptied send ring starts at 0 again, and the first ACK of data clears the initial-window bit. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

open private handshake_preserves_hot_inputs congestion_preserves_hot_mask timer_preserves_hot_fields
  from TcpLayer.Lemmas.Arrive.AdvanceUnaHotFields

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

private theorem sample_keeps_ring {row sampled : conn.Conn B E} {ack : U64} {stamps : Option (U32 × U32)}
    (run : arrive.Conn.sample_from_ack iR iM eR eM row stamps ack = ok sampled) :
    sampled.send_buffer = row.send_buffer := by
  cases (sample_from_ack_effect iR iM eR eM row sampled stamps ack).mp run with
  | echoed _ _ _ _ sample =>
    obtain ⟨_, _, _, rfl⟩ := sample_changes iR iM eR eM _ _ _ _ sample
    dsimp only [TcpEffect.sampled, TcpEffect.rounded]; split <;> rfl
  | unechoed _ _ _ _ => rfl
  | timed _ _ _ sample =>
    obtain ⟨_, _, _, rfl⟩ := sample_karn_changes iR iM eR eM _ _ _ sample
    dsimp only [TcpEffect.sampled, TcpEffect.rounded]; split <;> rfl
  | untimed _ _ _ => rfl

private theorem timer_keeps_ring {row after : conn.Conn B E} {at_ : U64}
    (run : conn.Conn.set_retransmit iR iM eR eM row at_ = ok after) : after.send_buffer = row.send_buffer := by
  rw [conn.Conn.set_retransmit_eq] at run
  obtain ⟨_, _, result⟩ := Library.bind_ok_inv run
  rw [← Library.ok_inj result]

private theorem edge_gives_ring {row entered : conn.Conn B E} {issNext ack : U64} {buf : ring.Ring B}
    (run : AdvanceUnaHandshake iR iM eR eM row issNext ack buf entered) : entered.send_buffer = buf := by
  cases run with
  | past_edge => rfl
  | left_edge _ edge => cases (left_handshake_edge_effect iR iM eR eM _ _ _ _).mp edge <;> rfl

private theorem congestion_keeps_ring {row entered after : conn.Conn B E} {ack acked : U64} {stamps : Option (U32 × U32)}
    (run : AdvanceUnaCongestion iR iM eR eM row entered ack acked stamps false after)
    (mask : entered.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED) = 0#u8)
    (nonFast : entered.incarnation.congestion.recovery ≠ .Fast) : after.send_buffer = entered.send_buffer := by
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
    change sampledRow.send_buffer = _
    exact sample_keeps_ring iR iM eR eM sample

/-- The ring that the ACK wrote, before the congestion and timer steps that keep it. -/
private theorem ring_of_run {row after : conn.Conn B E} {ack : U64} {stamps : Option (U32 × U32)}
    (run : arrive.Conn.advance_una_inner iR iM eR eM row ack stamps false = ok after)
    (mask : row.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED) = 0#u8)
    (nonFast : row.incarnation.congestion.recovery ≠ .Fast) :
    ∃ acked, AdvanceUnaBuffer iR iM row acked after.send_buffer := by
  have kept {issNext acked : U64} {buf : ring.Ring B} {entered next : conn.Conn B E} {flightResult : Bool × flight.Flight E}
      (edge : AdvanceUnaHandshake iR iM eR eM (advanceUnaFlight row flightResult) issNext ack buf entered)
      (cong : AdvanceUnaCongestion iR iM eR eM row entered ack acked stamps false next) : next.send_buffer = buf := by
    obtain ⟨bits, recovery⟩ := handshake_preserves_hot_inputs iR iM eR eM edge
    have clear : entered.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED) = 0#u8 := by
      apply UScalar.eq_of_val_eq
      rw [UScalar.val_and, bits _ (by rw [conn.COLD_RX_eq, conn.COLD_LIMITED_eq, conn.COLD_IW_eq]; decide)]
      exact congrArg UScalar.val mask
    exact (congestion_keeps_ring iR iM eR eM cong clear (by rwa [recovery])).trans (edge_gives_ring iR iM eR eM edge)
  cases (advance_una_inner_effect iR iM eR eM row ack stamps false after).mp run with
  | all_acked _ _ _ _ buffer _ edge cong _ timer =>
    have same := kept edge cong
    cases timer with
    | disarm _ set | hold_rearm _ _ _ _ set =>
      exact ⟨_, Eq.mpr (congrArg (AdvanceUnaBuffer iR iM row _) ((timer_keeps_ring iR iM eR eM set).trans same)) buffer⟩
    | hold_keep => exact ⟨_, Eq.mpr (congrArg (AdvanceUnaBuffer iR iM row _) same) buffer⟩
  | in_flight _ _ _ _ buffer _ edge cong _ _ timer idle =>
    have same := kept edge cong
    cases timer with
    | rearm _ set =>
      have ring := (timer_keeps_ring iR iM eR eM set).trans same
      cases idle <;> exact ⟨_, Eq.mpr (congrArg (AdvanceUnaBuffer iR iM row _) ring) buffer⟩
    | hold_keep => cases idle <;> exact ⟨_, Eq.mpr (congrArg (AdvanceUnaBuffer iR iM row _) same) buffer⟩

/-- A hot ACK that empties the send ring puts its start back to 0. -/
theorem advance_una_inner_hot_drained_start {row after : conn.Conn B E} {ack : U64} {stamps : Option (U32 × U32)}
    (run : arrive.Conn.advance_una_inner iR iM eR eM row ack stamps false = ok after)
    (mask : row.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED) = 0#u8)
    (nonFast : row.incarnation.congestion.recovery ≠ .Fast) (empty : after.send_buffer.len = 0#usize) :
    after.send_buffer.start = 0#usize := by
  obtain ⟨acked, buffer⟩ := ring_of_run iR iM eR eM run mask nonFast
  generalize after.send_buffer = ring at buffer empty
  cases buffer with
  | clear _ clear =>
    rw [ring_clear_eq] at clear
    rw [← Library.ok_inj clear]
  | consume part consume =>
    exfalso
    have left := consume_len consume
    have zero := congrArg UScalar.val empty
    change _ < _ at part
    have strict : (UScalar.cast .Usize acked : Usize).val < row.send_buffer.len.val := part
    simp at zero
    omega

/-- The first hot ACK of data, from `SND.ISS + 1` or before it to beyond it, clears the
initial-window bit. -/
theorem advance_una_inner_hot_iw_cleared {row after : conn.Conn B E} {ack : U64} {stamps : Option (U32 × U32)}
    (run : arrive.Conn.advance_una_inner iR iM eR eM row ack stamps false = ok after)
    (mask : row.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED) = 0#u8)
    (nonFast : row.incarnation.congestion.recovery ≠ .Fast)
    (first : row.incarnation.send.una.val ≤ row.incarnation.send.iss.val + 1)
    (past : row.incarnation.send.iss.val + 1 < ack.val) :
    after.incarnation.cold_mask.val &&& conn.COLD_IW.val = 0 := by
  have value {next : U64} (add : row.incarnation.send.iss + 1#u64 = ok next) :
      next.val = row.incarnation.send.iss.val + 1 := by
    have room : row.incarnation.send.iss.val + (1#u64).val ≤ U64.max := by
      have bound := ack.hBounds
      rw [U64.max_eq]
      change ack.val < 2 ^ 64 at bound
      change row.incarnation.send.iss.val + 1 ≤ _
      omega
    obtain ⟨actual, native, sum⟩ := Library.ok_of_spec (U64.add_spec (x := row.incarnation.send.iss) (y := 1#u64) room)
    rw [Result.ok_injective (add.symm.trans native)]
    exact sum
  have cleared {issNext acked : U64} {buf : ring.Ring B} {entered next : conn.Conn B E}
      {flightResult : Bool × flight.Flight E} (iss : row.incarnation.send.iss + 1#u64 = ok issNext)
      (edge : AdvanceUnaHandshake iR iM eR eM (advanceUnaFlight row flightResult) issNext ack buf entered)
      (cong : AdvanceUnaCongestion iR iM eR eM row entered ack acked stamps false next) :
      next.incarnation.cold_mask.val &&& conn.COLD_IW.val = 0 := by
    obtain ⟨bits, recovery⟩ := handshake_preserves_hot_inputs iR iM eR eM edge
    have hot : entered.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED) = 0#u8 := by
      apply UScalar.eq_of_val_eq
      rw [UScalar.val_and, bits _ (by rw [conn.COLD_RX_eq, conn.COLD_LIMITED_eq, conn.COLD_IW_eq]; decide)]
      exact congrArg UScalar.val mask
    rw [(congestion_preserves_hot_mask iR iM eR eM cong hot (by rwa [recovery])).1]
    cases edge with
    | past_edge beyond =>
      exfalso
      have later : issNext.val < row.incarnation.send.una.val := beyond
      rw [value iss] at later
      omega
    | left_edge _ native =>
      cases (left_handshake_edge_effect iR iM eR eM _ _ _ _).mp native with
      | begin_data _ _ _ add | keep_rtt _ add =>
        have differs := value add
        change (leftHandshakeMask row.incarnation.cold_mask _).val &&& conn.COLD_IW.val = 0
        rw [leftHandshakeMask_iw_bit, ite_eq_right]
        rw [decide_eq_true_eq]
        intro same
        rw [same] at past
        omega
  cases (advance_una_inner_effect iR iM eR eM row ack stamps false after).mp run with
  | all_acked iss _ _ _ _ _ edge cong _ timer =>
    have clear := cleared iss edge cong
    cases timer with
    | disarm _ set | hold_rearm _ _ _ _ set =>
      rw [(timer_preserves_hot_fields iR iM eR eM set).1]
      exact clear
    | hold_keep => exact clear
  | in_flight iss _ _ _ _ _ edge cong _ _ timer idle =>
    have clear := cleared iss edge cong
    cases timer with
    | rearm _ set =>
      have next := (timer_preserves_hot_fields iR iM eR eM set).1
      cases idle <;> exact next ▸ clear
    | hold_keep => cases idle <;> exact clear

#print axioms advance_una_inner_hot_drained_start
#print axioms advance_una_inner_hot_iw_cleared

end TcpEffect
