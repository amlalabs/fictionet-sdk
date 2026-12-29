import TcpLayer.Effect.Arrive.HandleEce
import TcpLayer.Lemmas.AckStage.Retx
import TcpLayer.Lemmas.Arrive.AdvanceUnaSacked
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Frames
import TcpLayer.Lemmas.Data.General.Predicted.Rxw.Keeps
import TcpLayer.Lemmas.Row.Sack.Native.BoardHistory
import TcpLayer.Lemmas.Sack.SendCursor

/-! # Where the next segment starts after an acknowledgment (`SendCursor.after_ack`) -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect
open TcpProtoSpec.SackRecovery (sacked)

set_option autoImplicit false

namespace TcpLayerSackInv

variable {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {lw : PoolProofs.Lawful eR eM} {row next : conn.Conn B E}

/-- `SendCursor` while an acknowledgment is processed: at SND.UNA the scoreboard is not asked. -/
private structure AckCursor (lw : PoolProofs.Lawful eR eM) (row : conn.Conn B E) : Prop where
  mark : row.incarnation.send_cold.rxt.val ≤ row.incarnation.send.next.val
  start : row.incarnation.send.una.val ≤ row.incarnation.send.next.val
  free : row.incarnation.send.next.val < row.incarnation.send.max.val →
    row.incarnation.send.next = row.incarnation.send.una ∨
      sacked (boardOf (lw.view row.sacked.rows) row.sacked.len) row.incarnation.send.next.val = false

/-- The positions and the scoreboard stay; HighRxt stays or goes to SND.UNA. -/
private structure CursorKept (next row : conn.Conn B E) : Prop where
  una : next.incarnation.send.una = row.incarnation.send.una
  sndNext : next.incarnation.send.next = row.incarnation.send.next
  max : next.incarnation.send.max = row.incarnation.send.max
  board : next.sacked = row.sacked
  rxt : next.incarnation.send_cold.rxt = row.incarnation.send_cold.rxt ∨
    next.incarnation.send_cold.rxt = row.incarnation.send.una

private theorem AckCursor.kept (old : AckCursor lw row) (kept : CursorKept next row) : AckCursor lw next := by
  obtain ⟨una, sndNext, max, board, rxt⟩ := kept
  obtain ⟨mark, start, free⟩ := old
  refine ⟨?_, by rwa [una, sndNext], by rwa [una, sndNext, max, board]⟩
  rcases rxt with same | same <;> rw [same, sndNext] <;> assumption

private theorem ingest_cursor {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {len : U8}
    {inspect learned : Bool} {ack : U64}
    (run : arrive.Conn.ingest_sack_blocks iR iM eR eM row sack len inspect ack = ok (learned, next))
    (board : SackBoardInv lw row) (old : AckCursor lw row) : AckCursor lw next ∧ SackBoardInv lw next := by
  cases (ingest_sack_blocks_effect iR iM eR eM row sack len inspect ack _).mp run with
  | @run _ blocks covered _ _ _ prune fold skip refresh =>
    have grown := (ingest_sack_board prune fold board).1
    obtain ⟨_, rfl, first⟩ := skip_sacked_rfc grown skip
    obtain ⟨_, rfl⟩ := TcpLayerArrive.refresh_cold_mask_only_mask iR iM eR eM _ _ refresh
    obtain ⟨_, -, shape⟩ := ingestSackRound_shape row blocks covered
    rw [shape] at first grown ⊢
    exact ⟨⟨old.mark.trans first.from_, old.start.trans first.from_, fun inside => .inr (first.free inside)⟩, grown⟩

private theorem handle_ece_kept (run : arrive.Conn.handle_ece iR iM eR eM row = ok next) : CursorKept next row := by
  have refreshed {shown : conn.Conn B E} (kept : CursorKept shown row)
      (run : conn.Conn.refresh_cold_mask iR iM eR eM shown = ok next) : CursorKept next row := by
    obtain ⟨_, rfl⟩ := TcpLayerArrive.refresh_cold_mask_only_mask iR iM eR eM _ _ run
    exact ⟨kept.una, kept.sndNext, kept.max, kept.board, kept.rxt⟩
  cases (handle_ece_effect iR iM eR eM row next).mp run with
  | guarded => exact ⟨rfl, rfl, rfl, rfl, .inl rfl⟩
  | minCwnd _ _ _ _ _ _ timer _ refresh =>
    refine refreshed ?_ refresh
    cases timer with
    | keep => exact ⟨rfl, rfl, rfl, rfl, .inl rfl⟩
    | rearm _ set =>
      rw [conn.Conn.set_retransmit_eq] at set
      obtain rfl := Library.ok_inj set
      exact ⟨rfl, rfl, rfl, rfl, .inl rfl⟩
  | aboveMss _ _ _ _ _ _ _ refresh => exact refreshed (by exact ⟨rfl, rfl, rfl, rfl, .inl rfl⟩) refresh

private theorem enter_sack_recovery_kept {eceBlock advancing newSack : Bool}
    (run : arrive.Conn.enter_sack_recovery iR iM eR eM row eceBlock advancing newSack = ok next) :
    CursorKept next row := by
  have counted {out : conn.Conn B E} (step : EnterSackDupStep iR iM eR eM row newSack out) : CursorKept out row := by
    obtain ⟨_, _, rfl⟩ := step.exists_shape
    exact ⟨rfl, rfl, rfl, rfl, .inl rfl⟩
  cases (enter_sack_recovery_effect iR iM eR eM row eceBlock advancing newSack next).mp run with
  | inRecovery | noFlight => exact ⟨rfl, rfl, rfl, rfl, .inl rfl⟩
  | beforeRecover _ dup _ _ => exact counted dup
  | noLostEdge _ dup _ _ _ _ _ _ => exact counted dup
  | entered _ dup _ _ _ _ _ _ _ _ cap clear _ budget refresh =>
    obtain ⟨_, _, rfl⟩ := dup.exists_shape
    obtain ⟨_, _, rfl⟩ := cap_successive_loss_writes iR iM eR eM cap
    rw [conn.Conn.clear_limited_transmit_eq] at clear
    obtain rfl := Library.ok_inj clear
    rw [init_recovery_budget_eq] at budget
    obtain rfl := Library.ok_inj budget
    obtain ⟨_, rfl⟩ := TcpLayerArrive.refresh_cold_mask_only_mask iR iM eR eM _ _ refresh
    cases eceBlock <;> exact ⟨rfl, rfl, rfl, rfl, .inr rfl⟩

private theorem advance_cursor {ack : U64} {stamps : Option (U32 × U32)} {eceBlock : Bool}
    (run : arrive.Conn.advance_una_inner iR iM eR eM row ack stamps eceBlock = ok next)
    (board : SackBoardInv lw row) (old : AckCursor lw row) (new : row.incarnation.send.una.val < ack.val) :
    AckCursor lw next := by
  have una : next.incarnation.send.una = ack := (TcpLayerArrive.advance_una_inner_frame iR iM eR eM _ _ _ _ _ run).2.2
  have max : next.incarnation.send.max = row.incarnation.send.max :=
    (TcpLayerTopDataGeneralPredictedRxw.advance_una_inner_keeps _ _ _ _ _ _ _ _ _ run).2.2.2.2.2.2
  have sndNext : next.incarnation.send.next =
      if row.incarnation.send.next < ack then ack else row.incarnation.send.next :=
    (TcpLayerTopAckStageGate.advance_una_inner_gate iR iM eR eM _ _ _ _ _ run).1
  have rxt : next.incarnation.send_cold.rxt = row.incarnation.send_cold.rxt :=
    (TcpLayerTopAckStageRetx.advance_una_inner_retx iR iM eR eM _ _ _ _ _ run).1
  have mark := old.mark
  by_cases below : row.incarnation.send.next < ack
  · have atAck := sndNext.trans (ite_eq_left below)
    have below : row.incarnation.send.next.val < ack.val := below
    exact ⟨by rw [rxt, atAck]; omega, by rw [una, atAck], fun _ => .inl (by rw [una, atAck])⟩
  · have stays := sndNext.trans (ite_eq_right below)
    refine ⟨by rwa [rxt, stays], by rw [una, stays]; exact Nat.not_lt.mp below, fun inside => .inr ?_⟩
    rw [stays, max] at inside
    have free := (old.free inside).resolve_left fun same => below (by rw [same]; exact new)
    rw [stays]
    rcases TcpLayerArrive.advance_una_inner_sacked run with same | prune
    · rwa [same]
    · refine List.any_eq_false.mpr fun held member => List.any_eq_false.mp free held ?_
      exact (((TcpLayerTopRowSackNative.runs_prune_below_board lw board prune).2.1 held).mp member).1

/-- An acknowledgment leaves SND.NXT at or past HighRxt, on an octet that the peer did not report. -/
theorem SendCursor.after_ack {seg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {len : U8} {ack : U64} (old : SendCursor lw row) (board : SackBoardInv lw row)
    (start : row.incarnation.send.una.val ≤ row.incarnation.send.next.val)
    (run : arrive.Conn.accept_ack iR iM eR eM row seg sack len ack = ok (.Go, next)) (after : SackBoardInv lw next)
    (opened : ¬ Unanswered next) : SendCursor lw next := by
  suffices cursor : AckCursor lw next by
    refine ⟨.of_answered opened cursor.mark, fun inside => ?_⟩
    rcases cursor.free inside with atUna | free
    · exact atUna ▸ after.unsacked_at_una
    · exact free
  have first : AckCursor lw row := ⟨old.mark, start, .inr ∘ old.free⟩
  cases (accept_ack_effect iR iM eR eM row seg sack len ack _).mp run with
  | time_wait => exact first.kept ⟨rfl, rfl, rfl, rfl, .inl rfl⟩
  | @active _ _ _ sackRow eceRow ackRow recoveryRow _ _ tailRow _ _ _
      sackStep eceStep ackStep recoveryStep windowStep zwpStep idleStep finish =>
    have sackCursor : AckCursor lw sackRow ∧ SackBoardInv lw sackRow := by
      cases sackStep with
      | ingest _ _ run => exact ingest_cursor run board (first.kept ⟨rfl, rfl, rfl, rfl, .inl rfl⟩)
      | skip => exact ⟨first.kept ⟨rfl, rfl, rfl, rfl, .inl rfl⟩, board⟩
    have eceKept : CursorKept eceRow sackRow := by
      cases eceStep with
      | ece _ _ run => exact handle_ece_kept run
      | plain => exact ⟨rfl, rfl, rfl, rfl, .inl rfl⟩
    have eceCursor := sackCursor.1.kept eceKept
    have eceBoard : SackBoardInv lw eceRow := by
      unfold SackBoardInv
      rw [eceKept.board, eceKept.una, eceKept.max]
      exact sackCursor.2
    have ackCursor : AckCursor lw ackRow := by
      cases ackStep with
      | advance new _ run =>
        have moved := advance_cursor run eceBoard eceCursor new
        exact moved.kept ⟨rfl, rfl, rfl, rfl, .inl rfl⟩
      | duplicate _ _ _ _ run =>
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, rxt, -, rfl⟩ := duplicate_writes iR iM eR eM run
        exact eceCursor.kept ⟨rfl, rfl, rfl, rfl, rxt⟩
      | keep => exact eceCursor
    have recoveryKept : CursorKept recoveryRow ackRow := by
      cases recoveryStep with
      | enter _ _ _ _ run => exact enter_sack_recovery_kept run
      | keep => exact ⟨rfl, rfl, rfl, rfl, .inl rfl⟩
    have tailKept : CursorKept tailRow recoveryRow := by
      rw [(TailStep.of_steps windowStep zwpStep idleStep).1]
      exact ⟨rfl, rfl, rfl, rfl, .inl rfl⟩
    have last := TcpLayerTopAckStageGate.after_ack_go_gate iR iM eR eM _ _ finish
    have lastKept : CursorKept next tailRow :=
      ⟨congrArg (·.una) last.send, congrArg (·.next) last.send, congrArg (·.max) last.send,
        (TcpLayerTopCloseArriveAckSyncSpec.after_ack_congestion_frame iR iM eR eM _ finish).2.1,
        .inl (congrArg (·.rxt) last.send_cold)⟩
    exact ((ackCursor.kept recoveryKept).kept tailKept).kept lastKept

end TcpLayerSackInv
