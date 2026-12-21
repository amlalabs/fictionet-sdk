import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeFinalAckHotMask
import TcpLayer.Effect.Ring.Clear

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

private theorem advance_edge_preserves_iw_sent {row entered : LoopbackTcpRow}
    {issNext ack : U64} {buf : ring.Ring (alloc.vec.Vec U8)}
    (run : TcpEffect.AdvanceUnaHandshake bRef bMut eRef eMut row issNext ack buf entered) :
    entered.incarnation.send_cold.iw_sent = row.incarnation.send_cold.iw_sent := by
  cases run with
  | past_edge => rfl
  | left_edge _ edge =>
    cases (TcpEffect.left_handshake_edge_effect bRef bMut eRef eMut _ _ _ _).mp edge <;> rfl

private theorem advance_sample_keeps_iw_sent {row sampled : LoopbackTcpRow}
    {ack : U64} {stamps : Option (U32 × U32)}
    (run : arrive.Conn.sample_from_ack bRef bMut eRef eMut row stamps ack = ok sampled) :
    sampled.incarnation.send_cold.iw_sent = row.incarnation.send_cold.iw_sent := by
  cases (TcpEffect.sample_from_ack_effect bRef bMut eRef eMut row sampled stamps ack).mp run with
  | echoed _ _ _ _ sample =>
    obtain ⟨_, _, _, rfl⟩ := TcpEffect.sample_changes bRef bMut eRef eMut _ _ _ _ sample
    change (if _ then (_ : LoopbackTcpRow) else _).incarnation.send_cold.iw_sent = _
    split <;> rfl
  | unechoed _ _ _ _ => rfl
  | timed _ _ _ sample =>
    obtain ⟨_, _, _, rfl⟩ := TcpEffect.sample_karn_changes bRef bMut eRef eMut _ _ _ sample
    change (if _ then (_ : LoopbackTcpRow) else _).incarnation.send_cold.iw_sent = _
    split <;> rfl
  | untimed _ _ _ => rfl

private theorem advance_timer_keeps_iw_sent {row after : LoopbackTcpRow} {at_ : U64}
    (run : conn.Conn.set_retransmit bRef bMut eRef eMut row at_ = ok after) :
    after.incarnation.send_cold.iw_sent = row.incarnation.send_cold.iw_sent := by
  rw [conn.Conn.set_retransmit_eq] at run
  obtain ⟨_, _, result⟩ := Library.bind_ok_inv run
  rw [← Library.ok_inj result]

private theorem advance_congestion_preserves_iw_sent {row entered after : LoopbackTcpRow}
    {ack acked : U64} {stamps : Option (U32 × U32)}
    (run : TcpEffect.AdvanceUnaCongestion bRef bMut eRef eMut row entered ack acked stamps false after)
    (mask : entered.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED) = 0#u8)
    (nonFast : entered.incarnation.congestion.recovery ≠ .Fast) :
    after.incarnation.send_cold.iw_sent = entered.incarnation.send_cold.iw_sent := by
  match run with
  | .cold guard _ =>
    rcases guard with cold | echo
    · exact absurd mask cold
    · cases echo
  | .fast _ _ sample fast _ =>
    obtain ⟨pass, r, sampled⟩ := TcpEffect.sample_from_ack_congestion bRef bMut eRef eMut _ _ _ _ sample
    rw [sampled, TcpLayerTopDataGeneralGoAdvCong.hyAcked_recovery] at fast
    exact absurd fast nonFast
  | .open_ack (self3 := sampled) _ _ sample _ _ =>
    change sampled.incarnation.send_cold.iw_sent = _
    exact advance_sample_keeps_iw_sent sample

private theorem advance_hot_iw_at_congestion {row entered after : LoopbackTcpRow}
    {issNext ack acked : U64} {buf : ring.Ring (alloc.vec.Vec U8)}
    {flightResult : Bool × flight.Flight (alloc.vec.Vec assemble.Run)}
    {stamps : Option (U32 × U32)}
    (edge : TcpEffect.AdvanceUnaHandshake bRef bMut eRef eMut
      (TcpEffect.advanceUnaFlight row flightResult) issNext ack buf entered)
    (cong : TcpEffect.AdvanceUnaCongestion bRef bMut eRef eMut row entered ack acked stamps false after)
    (hot : row.incarnation.cold_mask.val &&& 19 = 0)
    (nonFast : row.incarnation.congestion.recovery ≠ .Fast) :
    after.incarnation.send_cold.iw_sent = row.incarnation.send_cold.iw_sent := by
  have edgeGuard : entered.incarnation.cold_mask.val &&& 18 = 0 := by
    have initial := loopback_hot_mask_projection hot 18 (by decide)
    cases edge with
    | past_edge => exact initial
    | left_edge _ native =>
      cases (TcpEffect.left_handshake_edge_effect bRef bMut eRef eMut _ _ _ _).mp native <;>
        exact (TcpEffect.leftHandshakeMask_other_bits row.incarnation.cold_mask _ 18
          (by rw [conn.COLD_IW_val]; decide)).trans initial
  have mask : entered.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED) = 0#u8 := by
    apply UScalar.eq_of_val_eq
    rwa [UScalar.val_and, UScalar.val_or, conn.COLD_RX_val, conn.COLD_LIMITED_val]
  have fast : entered.incarnation.congestion.recovery ≠ .Fast := by
    cases edge with
    | past_edge => exact nonFast
    | left_edge _ native =>
      cases (TcpEffect.left_handshake_edge_effect bRef bMut eRef eMut _ _ _ _).mp native <;>
        exact nonFast
  calc
    _ = entered.incarnation.send_cold.iw_sent := advance_congestion_preserves_iw_sent cong mask fast
    _ = (TcpEffect.advanceUnaFlight row flightResult).incarnation.send_cold.iw_sent :=
      advance_edge_preserves_iw_sent edge
    _ = row.incarnation.send_cold.iw_sent := by cases flightResult; rfl

/-- A native hot advancing ACK does not count any additional bytes as sent. -/
theorem loopback_advance_una_inner_keeps_iw_sent {row after : LoopbackTcpRow}
    {ack : U64} {stamps : Option (U32 × U32)}
    (run : arrive.Conn.advance_una_inner bRef bMut eRef eMut row ack stamps false = ok after)
    (hot : row.incarnation.cold_mask.val &&& 19 = 0)
    (nonFast : row.incarnation.congestion.recovery ≠ .Fast) :
    after.incarnation.send_cold.iw_sent = row.incarnation.send_cold.iw_sent := by
  cases (TcpEffect.advance_una_inner_effect bRef bMut eRef eMut row ack stamps false after).mp run with
  | all_acked _ _ _ _ _ _ edge cong _ timer =>
    have keeps := advance_hot_iw_at_congestion edge cong hot nonFast
    cases timer with
    | disarm _ set | hold_rearm _ _ _ _ set => exact (advance_timer_keeps_iw_sent set).trans keeps
    | hold_keep => exact keeps
  | in_flight _ _ _ _ _ _ edge cong _ _ timer idle =>
    have keeps := advance_hot_iw_at_congestion edge cong hot nonFast
    cases timer with
    | rearm _ set =>
      cases idle <;> exact (advance_timer_keeps_iw_sent set).trans keeps
    | hold_keep => cases idle <;> exact keeps

#print axioms loopback_advance_una_inner_keeps_iw_sent

end StackGlue.Poll
