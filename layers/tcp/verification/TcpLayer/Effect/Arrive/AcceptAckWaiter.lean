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
    (run : arrive.Conn.ingest_sack_blocks iR iM eR eM row sack len inspect = ok (learned, next)) :
    waiter next = waiter row := by
  cases (ingest_sack_blocks_effect iR iM eR eM row sack len inspect _).mp run with
  | @run blocks covered _ _ _ refresh =>
    have shaped : waiter (ingestSackPreRefresh row blocks covered) = waiter row := by
      unfold ingestSackPreRefresh
      split
      · unfold epRoundCheck
        split <;> rfl
      · rfl
      · rfl
    exact (refresh_cold_mask_waiter refresh).trans shaped

private theorem handle_ece_waiter {row next : conn.Conn B E}
    (run : arrive.Conn.handle_ece iR iM eR eM row = ok next) : waiter next = waiter row := by
  cases (handle_ece_effect iR iM eR eM row next).mp run with
  | guarded => rfl
  | minCwnd _ _ _ _ _ _ timer _ refresh =>
    have kept := refresh_cold_mask_waiter refresh
    cases timer with
    | keep => exact kept
    | rearm _ set =>
      have timerKept := (TcpLayerArrive.set_retransmit_storage_frame iR iM eR eM true _ _ _ set).waiter
      exact kept.trans timerKept
  | aboveMss _ _ _ _ _ _ _ refresh =>
    have kept := refresh_cold_mask_waiter refresh
    exact kept

private theorem enter_sack_recovery_waiter {row next : conn.Conn B E}
    {eceBlock advancing : Bool}
    (run : arrive.Conn.enter_sack_recovery iR iM eR eM row eceBlock advancing = ok next) :
    waiter next = waiter row := by
  cases (enter_sack_recovery_effect iR iM eR eM row eceBlock advancing next).mp run with
  | inRecovery | beforeRecover | noFlight | noLostEdge => rfl
  | @entered _ _ _ _ _ _ _ capped _ _ _ _ _ _ _ _ _ _ _ _ cap clear _ budget refresh =>
    have first := (TcpLayerArrive.cap_successive_loss_ack_frame iR iM eR eM true _ _ _ _ _ cap).2.2.2.2
    have second := (TcpLayerArrive.clear_limited_storage_frame iR iM eR eM true _ _ clear).waiter
    have third := (TcpLayerArrive.init_recovery_budget_ack_frame iR iM eR eM true _ _ _ _ _ budget).2
    have fourth := refresh_cold_mask_waiter refresh
    have capKeeps : waiter (enterSackCapCwnd row capped eceBlock) = waiter capped := by
      unfold enterSackCapCwnd
      split <;> rfl
    exact fourth.trans (third.trans (second.trans (capKeeps.trans first)))

theorem accept_ack_waiter {row next : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {len : U8} {ack : U64} {out : arrive.Step}
    (run : arrive.Conn.accept_ack iR iM eR eM row seg sack len ack = ok (out, next)) :
    waiter next = waiter row := by
  cases (accept_ack_effect iR iM eR eM row seg sack len ack _).mp run with
  | time_wait => rfl
  | @active _ _ _ sackRow eceRow ackRow recoveryRow windowRow zwpRow idleRow _ _ _
      sackStep eceStep ackStep recoveryStep windowStep zwpStep idleStep after =>
    have sackKept : waiter sackRow = waiter row := by
      cases sackStep with
      | ingest _ _ ingest =>
        have kept := ingest_sack_waiter ingest
        exact kept
      | skip => rfl
    have eceKept : waiter eceRow = waiter sackRow := by
      cases eceStep with
      | ece _ _ mark => exact handle_ece_waiter mark
      | plain => rfl
    have ackKept : waiter ackRow = waiter eceRow := by
      cases ackStep with
      | advance _ _ advance => exact TcpLayerArrive.advance_una_inner_waiter iR iM eR eM _ _ _ _ _ advance
      | duplicate _ _ _ _ _ duplicate => exact TcpLayerArrive.duplicate_waiter iR iM eR eM _ _ _ _ _ duplicate
      | keep => rfl
    have recoveryKept : waiter recoveryRow = waiter ackRow := by
      cases recoveryStep with
      | enter _ _ _ _ enter => exact enter_sack_recovery_waiter enter
      | keep => rfl
    have windowKept : waiter windowRow = waiter recoveryRow := by
      cases windowStep with
      | take _ _ _ take =>
        have kept := take_window_waiter take
        exact kept
      | keep => rfl
    have zwpKept : waiter zwpRow = waiter windowRow := by
      cases zwpStep with
      | acked _ probe => exact zwp_acked_waiter probe
      | keep => rfl
    have idleKept : waiter idleRow = waiter zwpRow := by
      cases idleStep with
      | on _ arm => exact arm_idle_waiter arm
      | off => rfl
    exact (after_ack_waiter after).trans
      (idleKept.trans (zwpKept.trans (windowKept.trans (recoveryKept.trans
        (ackKept.trans (eceKept.trans sackKept))))))

#print axioms accept_ack_waiter

end TcpEffect
