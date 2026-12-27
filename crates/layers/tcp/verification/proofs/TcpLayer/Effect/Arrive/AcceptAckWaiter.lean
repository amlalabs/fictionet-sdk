import TcpLayer.Effect.Arrive.FrameKeeps
import TcpLayer.Effect.Arrive.AckWaiter
import TcpLayer.Effect.Arrive.AcceptAck
import TcpLayer.Effect.Arrive.EnterSackRecovery
import TcpLayer.Effect.Arrive.HandleEce
import TcpLayer.Effect.Arrive.IngestSackBlocks

/-! SACK, ECN and ACK processing keep the waiter on the same connection. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

private theorem ingest_sack_waiter {row next : conn.Conn B E}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {len : U8} {inspect learned : Bool}
    {newUna : U64}
    (run : arrive.Conn.ingest_sack_blocks iR iM eR eM row sack len inspect newUna = ok (learned, next)) :
    Keeps next row := by
  cases (ingest_sack_blocks_effect iR iM eR eM row sack len inspect newUna _).mp run with
  | @run blocks covered _ _ _ refresh =>
    have shaped : Keeps (ingestSackPreRefresh row blocks covered) row := by
      unfold ingestSackPreRefresh
      split
      · unfold epRoundCheck
        split <;> keeps_row
      · keeps_row
      · keeps_row
    exact (refresh_cold_mask_waiter refresh).trans shaped

private theorem handle_ece_waiter {row next : conn.Conn B E}
    (run : arrive.Conn.handle_ece iR iM eR eM row = ok next) : Keeps next row := by
  cases (handle_ece_effect iR iM eR eM row next).mp run with
  | guarded => keeps_row
  | minCwnd _ _ _ _ _ _ timer _ refresh =>
    have kept := refresh_cold_mask_waiter refresh
    cases timer with
    | keep => exact kept
    | rearm _ set =>
      have timerKept := Keeps.of_frame (TcpLayerArrive.set_retransmit_storage_frame iR iM eR eM true _ _ _ set)
      exact kept.trans timerKept
  | aboveMss _ _ _ _ _ _ _ refresh =>
    have kept := refresh_cold_mask_waiter refresh
    exact kept

private theorem enter_sack_dup_step_waiter {row next : conn.Conn B E}
    {eceBlock newSack : Bool} (h : EnterSackDupStep iR iM eR eM row eceBlock newSack next) : Keeps next row := by
  obtain ⟨_, _, _, rfl, _⟩ := h.exists_shape
  keeps_row

private theorem enter_sack_recovery_waiter {row next : conn.Conn B E}
    {eceBlock advancing newSack : Bool}
    (run : arrive.Conn.enter_sack_recovery iR iM eR eM row eceBlock advancing newSack = ok next) :
    Keeps next row := by
  cases (enter_sack_recovery_effect iR iM eR eM row eceBlock advancing newSack next).mp run with
  | noFlight => keeps_row
  | inRecovery _ dupStep | beforeRecover _ dupStep _ _ => exact enter_sack_dup_step_waiter dupStep
  | noLostEdge _ dupStep _ _ _ _ _ _ => exact enter_sack_dup_step_waiter dupStep
  | @entered _ _ _ _ _ _ _ row1 capped _ _ _ _ dupStep _ _ _ _ _ _ _ _ cap clear _ budget refresh =>
    have dupKeeps := enter_sack_dup_step_waiter dupStep
    have first := cap_successive_loss_keeps cap
    have second := Keeps.of_frame (TcpLayerArrive.clear_limited_storage_frame iR iM eR eM true _ _ clear)
    have third := init_recovery_budget_keeps budget
    have fourth := refresh_cold_mask_waiter refresh
    have capKeeps : Keeps (enterSackCapCwnd row1 capped eceBlock) capped := by
      unfold enterSackCapCwnd
      split <;> keeps_row
    exact fourth.trans (third.trans (second.trans (capKeeps.trans (first.trans dupKeeps))))

theorem accept_ack_waiter {row next : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {len : U8} {ack : U64} {out : arrive.Step}
    (run : arrive.Conn.accept_ack iR iM eR eM row seg sack len ack = ok (out, next)) :
    Keeps next row := by
  cases (accept_ack_effect iR iM eR eM row seg sack len ack _).mp run with
  | time_wait => keeps_row
  | @active _ _ _ sackRow eceRow ackRow recoveryRow windowRow zwpRow idleRow _ _ _
      sackStep eceStep ackStep recoveryStep windowStep zwpStep idleStep after =>
    have sackKept : Keeps sackRow row := by
      cases sackStep with
      | ingest _ _ ingest =>
        have kept := ingest_sack_waiter ingest
        exact kept
      | skip => keeps_row
    have eceKept : Keeps eceRow sackRow := by
      cases eceStep with
      | ece _ _ mark => exact handle_ece_waiter mark
      | plain => keeps_row
    have ackKept : Keeps ackRow eceRow := by
      cases ackStep with
      | advance _ _ advance =>
        have kept := advance_una_inner_keeps advance
        exact kept
      | duplicate _ _ _ _ duplicate => exact duplicate_keeps duplicate
      | keep => keeps_row
    have recoveryKept : Keeps recoveryRow ackRow := by
      cases recoveryStep with
      | enter _ _ _ _ enter => exact enter_sack_recovery_waiter enter
      | keep => keeps_row
    have windowKept : Keeps windowRow recoveryRow := by
      cases windowStep with
      | take _ _ _ take =>
        have kept := take_window_waiter take
        exact kept
      | keep => keeps_row
    have zwpKept : Keeps zwpRow windowRow := by
      cases zwpStep with
      | acked _ probe =>
        exact (zwp_acked_waiter probe).trans (show Keeps (resendIntoClosed windowRow) windowRow by keeps_row)
      | keep => keeps_row
    have idleKept : Keeps idleRow zwpRow := by
      cases idleStep with
      | on _ arm => exact arm_idle_waiter arm
      | off => keeps_row
    exact (after_ack_waiter after).trans
      (idleKept.trans (zwpKept.trans (windowKept.trans (recoveryKept.trans
        (ackKept.trans (eceKept.trans sackKept))))))

#print axioms accept_ack_waiter

end TcpEffect
