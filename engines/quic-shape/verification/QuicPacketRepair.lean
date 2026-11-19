module

public import QuicPacketRecovery
public import QuicStreamRepair
import Table
import all Aeneas.Std.Scalar.SaturatingOps

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_engine_quic_shape fictionet_engine_quic_shape.recovery
open fictionet_engine_quic_shape.stream.send QuicStreamRepair

namespace QuicPacketRepair

def SameFreshPosition (previous next : Streams) : Prop :=
  next.send_next = previous.send_next ∧ next.send_high = previous.send_high ∧
    next.data_sent = previous.data_sent

private theorem lose_fin_keeps_fresh (s : Streams) (row : Usize) (within : row.val < 16) :
    s.lose_fin row ⦃ next => SameFreshPosition s next ⦄ := by
  unfold Streams.lose_fin
  step
  split
  · rw [WP.spec_ok]
    exact ⟨rfl, rfl, rfl⟩
  · step
    exact ⟨rfl, rfl, rfl⟩

/-- Declaring a tracked packet lost leaves the fresh stream offsets and
the consumed connection flow-control credit unchanged. -/
theorem loss_keeps_fresh (s : Streams) (space : PacketSpace) (row : Usize)
    (within : row.val < 128) :
    space.lose row s ⦃ next => SameFreshPosition s next.2 ⦄ := by
  unfold PacketSpace.lose
  step
  step
  step with QuicShapeProofs.release_spec
  step as ⟨stream, _⟩
  simp only [lift, bind_ok, STREAMS]
  have streams : UScalar.cast .U64 16#usize = 16#u64 := by
    apply UScalar.eq_of_val_eq
    rw [QuicStreamSend.usize_u64]
    rfl
  rw [streams]
  split
  · rename_i member
    step
    split
    · have rowBound : (UScalar.cast .Usize stream).val < 16 := by
        rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
        all_goals scalar_tac
      step with lose_fin_keeps_fresh s _ rowBound
      assumption
    · rw [WP.spec_ok]
      exact ⟨rfl, rfl, rfl⟩
  · rw [WP.spec_ok]
    exact ⟨rfl, rfl, rfl⟩

def lossWindow (loss : StreamRecovery) (cursor high : U64) (finPending : Bool) :
    Option RepairWindow :=
  match loss.verdict with
  | .Acknowledged => none
  | .Lost =>
    if loss.offset_bytes.val ≤ cursor.val ∧
        cursor.val ≤ loss.offset_bytes.val + loss.length_bytes.val ∧
        loss.offset_bytes.val + loss.length_bytes.val ≤ high.val then
      some ⟨loss.stream_row, cursor,
        core.num.U64.saturating_add loss.offset_bytes loss.length_bytes,
        if loss.fin && finPending && decide (loss.offset_bytes.val + loss.length_bytes.val = high.val)
        then .FinalOffset else .Data⟩
    else none

/-- Every cursor inside the lost bytes or at their end gives exactly that
window. An acknowledgement or an out-of-range cursor gives no window. -/
theorem window_spec (s : Streams) (loss : StreamRecovery) (cursor : U64)
    (row : loss.stream_row.val < 16)
    (high : (s.send_high.val[loss.stream_row.val]'(by simpa using row)).val < U64.max) :
    recovery.Streams.repair_window s loss cursor =
      ok (lossWindow loss cursor (s.send_high.val[loss.stream_row.val]'(by simpa using row))
        (s.send_fin_pending.val[loss.stream_row.val]'(by simpa using row))) := by
  unfold recovery.Streams.repair_window lossWindow
  cases loss.verdict <;> simp only [lift, bind_ok]
  obtain ⟨value, readHigh, highEq⟩ := TableProofs.ok_of_spec
    (Array.index_usize_spec s.send_high loss.stream_row (by simpa using row))
  rw [← highEq] at high ⊢
  rw [readHigh, bind_ok]
  have sum := core.num.U64.saturating_add_val_eq loss.offset_bytes loss.length_bytes
  rw [UScalar.max_UScalarTy_U64_eq] at sum
  split
  · rename_i outside
    have refuse : ¬ (loss.offset_bytes.val ≤ cursor.val ∧
        cursor.val ≤ loss.offset_bytes.val + loss.length_bytes.val ∧
        loss.offset_bytes.val + loss.length_bytes.val ≤ value.val) := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, UScalar.lt_equiv] at outside
      omega
    simp [refuse]
  · rename_i inside
    simp only [Bool.or_eq_true, decide_eq_true_eq, UScalar.lt_equiv, not_or] at inside
    have takeWindow : loss.offset_bytes.val ≤ cursor.val ∧
        cursor.val ≤ loss.offset_bytes.val + loss.length_bytes.val ∧
        loss.offset_bytes.val + loss.length_bytes.val ≤ value.val := by omega
    rw [ite_eq_left takeWindow]
    obtain ⟨pending, readPending, pendingEq⟩ := TableProofs.ok_of_spec
      (Array.index_usize_spec s.send_fin_pending loss.stream_row (by simpa using row))
    rw [readPending, bind_ok, ← pendingEq]
    have endEq :
        (core.num.U64.saturating_add loss.offset_bytes loss.length_bytes = value) ↔
        loss.offset_bytes.val + loss.length_bytes.val = value.val := by
      rw [UScalar.eq_equiv, sum]
      omega
    by_cases final : loss.offset_bytes.val + loss.length_bytes.val = value.val
    · simp [endEq, final]
      split <;> simp_all
    · simp [endEq, final]

def carriesFinAt (window : RepairWindow) (offset length : Nat) : Bool :=
  match window.terminal with
  | .Data => false
  | .FinalOffset => decide (offset + length = window.end_bytes.val)

def NoPending {B : Type} (owners : SendBuffer B) (window : RepairWindow) : Prop :=
  ∀ i, i < owners.live.val → ∀ pos, ¬ PendingAt owners i window.cursor_bytes.val
    window.end_bytes.val pos

def FrameSelected {B : Type} (view : B → Slice U8) (owners : SendBuffer B)
    (window : RepairWindow) (budget : Usize) (out : Option RepairFrame) : Prop :=
  match out with
  | none => window.terminal = .Data ∧ NoPending owners window
  | some frame =>
    frame.stream.row.val = window.row.val ∧
    frame.stream.length_bytes.val = frame.data.val.length ∧
    frame.stream.offset.val + frame.stream.length_bytes.val ≤ window.end_bytes.val ∧
    frame.stream.fin = carriesFinAt window frame.stream.offset.val frame.stream.length_bytes.val ∧
    if frame.data.val = [] then
      window.terminal = .FinalOffset ∧ frame.stream.offset = window.end_bytes ∧ NoPending owners window
    else
      (∃ i index slot entry, i < owners.live.val ∧ SlotAt owners i index slot ∧
        slot.entry = some entry ∧
        Pending slot entry window.cursor_bytes.val window.end_bytes.val frame.stream.offset.val ∧
        Repaired view slot entry frame.stream.offset.val window.end_bytes.val budget.val frame.data) ∧
      (∀ i earlier, i < owners.live.val → earlier < frame.stream.offset.val →
        ¬ PendingAt owners i window.cursor_bytes.val window.end_bytes.val earlier)

private theorem repaired_end {B : Type} (view : B → Slice U8) (slot : Slot B)
    (entry : Entry B) (start stop pos budget : Nat) (data : Slice U8)
    (pending : Pending slot entry start stop pos)
    (repaired : Repaired view slot entry pos stop budget data) :
    pos + data.val.length ≤ stop := by
  rcases pending with ⟨_, beforeStop, atOrAbove, beforeOwnerEnd, _⟩
  unfold endOffset at beforeOwnerEnd
  have inside : ¬ (pos < entry.offset.val ∨ entry.span.end.val - entry.span.start.val ≤
      pos - entry.offset.val ∨ stop ≤ pos) := by omega
  simp only [Repaired, ite_eq_right inside] at repaired
  obtain ⟨last, _, cap, _, _, selected⟩ := repaired
  rw [selected]
  simp only [List.slice, List.length_take, List.length_drop]
  omega

/-- With packet room, a repair sends the earliest pending run of the same
owner. Only a pending final offset can produce an empty frame, and the
absence of both bytes and a final offset is an exact refusal. -/
theorem frame_spec {B : Type} (inst : core.convert.AsRef B (Slice U8))
    (view : B → Slice U8) (law : OctetsProofs.BufferView inst view)
    (owners : SendBuffer B) (layout : SearchLayout owners) (disjoint : Disjoint owners)
    (valid : ∀ slot ∈ owners.slots.val, ∀ entry, slot.entry = some entry → ValidEntry view slot entry)
    (window : RepairWindow) (budget : Usize) (room : 0 < budget.val) :
    window.frame inst owners budget ⦃ out => FrameSelected view owners window budget out ⦄ := by
  unfold RepairWindow.frame
  step with repair_next_spec inst view law owners layout disjoint valid
    window.cursor_bytes window.end_bytes budget as ⟨out, selected⟩
  cases out with
  | none =>
    have absent : NoPending owners window := selected.resolve_left (by omega)
    cases terminal : window.terminal
    · simp [terminal, FrameSelected, absent]
    · have empty : (Std.Array.empty U8).val = [] := rfl
      simp [terminal, lift, bind_ok, FrameSelected, carriesFinAt, absent, empty]
  | some pair =>
    obtain ⟨pos, data⟩ := pair
    obtain ⟨⟨index, slot, entry, i, live, atSlot, present, pending, repaired⟩, first, nonempty⟩ :=
      selected
    let length := UScalar.cast .U64 (Slice.len data)
    have lengthVal : length.val = data.val.length :=
      (QuicStreamSend.usize_u64 _).trans (Slice.len_val data)
    have extent := repaired_end _ _ _ _ _ _ _ _ pending repaired
    have fits : pos.val + length.val ≤ U64.max := by rw [lengthVal]; scalar_tac
    simp only [lift, bind_ok]
    change (do
      let fin ← (match window.terminal with
        | .Data => ok false
        | .FinalOffset => do
          let last ← pos + length
          ok (decide (last = window.end_bytes)))
      ok (some (⟨⟨UScalar.cast .U64 window.row, pos, length, fin⟩, data⟩ : RepairFrame)))
      ⦃ out => FrameSelected view owners window budget out ⦄
    cases terminal : window.terminal
    · simp [terminal, FrameSelected, carriesFinAt, lengthVal, extent, nonempty]
      exact ⟨⟨i, live, index, slot, atSlot, entry, present, pending, repaired⟩, first⟩
    · step with U64.add_spec fits as ⟨last, lastVal⟩
      simp [FrameSelected, carriesFinAt, lengthVal, extent, nonempty, terminal, UScalar.eq_equiv,
        lastVal]
      exact ⟨⟨i, live, index, slot, atSlot, entry, present, pending, repaired⟩, first⟩

/-- If the loss window has no pending bytes or FIN, the public repair call
refuses before consulting protection or changing the packet or connection. -/
theorem settled_loss_refuses {A B : Type} (crypto : Aead A)
    (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    (law : OctetsProofs.BufferView inst view) (s : Connection A) (packet : Slice U8)
    (owners : SendBuffer B) (layout : SearchLayout owners) (disjoint : Disjoint owners)
    (valid : ∀ slot ∈ owners.slots.val, ∀ entry, slot.entry = some entry → ValidEntry view slot entry)
    (loss : StreamRecovery) (cursor : U64) (now : fictionet_core.Time)
    (plan : ShortPacket) (window : RepairWindow)
    (packetReady : Connection.short_packet crypto s loss.stream_row packet.len = ok (.Ok plan))
    (windowReady : recovery.Streams.repair_window s.streams loss cursor = ok (some window))
    (room : 0 < plan.stream_budget_bytes.val)
    (noFin : window.terminal = .Data) (settled : NoPending owners window) :
    recovery.Connection.send_stream_repair crypto inst s packet owners loss cursor now =
      ok (.Err .Blocked, s, packet) := by
  obtain ⟨out, run, selection⟩ := TableProofs.ok_of_spec
    (frame_spec inst view law owners layout disjoint valid window plan.stream_budget_bytes room)
  cases out with
  | none => simp [recovery.Connection.send_stream_repair, packetReady, windowReady, run]
  | some frame =>
    obtain ⟨_, _, _, _, description⟩ := selection
    by_cases empty : frame.data.val = []
    · rw [ite_eq_left empty, noFin] at description
      cases description.1
    · rw [ite_eq_right empty] at description
      obtain ⟨⟨i, index, slot, entry, live, atSlot, stored, pending, _⟩, _⟩ := description
      exact False.elim (settled i live frame.stream.offset.val
        ⟨index, slot, entry, atSlot, stored, pending⟩)

/-- A successful repair hands precisely the selected owned frame to the
packet writer and returns the first offset past the emitted bytes. -/
theorem repair_dispatch {A B : Type} (crypto : Aead A)
    (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    (law : OctetsProofs.BufferView inst view) (s : Connection A) (packet : Slice U8)
    (owners : SendBuffer B) (layout : SearchLayout owners) (disjoint : Disjoint owners)
    (valid : ∀ slot ∈ owners.slots.val, ∀ entry, slot.entry = some entry → ValidEntry view slot entry)
    (loss : StreamRecovery) (cursor : U64) (now : fictionet_core.Time)
    (plan : ShortPacket) (window : RepairWindow)
    (packetReady : Connection.short_packet crypto s loss.stream_row packet.len = ok (.Ok plan))
    (windowReady : recovery.Streams.repair_window s.streams loss cursor = ok (some window))
    (room : 0 < plan.stream_budget_bytes.val)
    (receipt : RepairSent) (next : Connection A) (wire : Slice U8)
    (run : recovery.Connection.send_stream_repair crypto inst s packet owners loss cursor now =
      ok (.Ok receipt, next, wire)) :
    ∃ frame, FrameSelected view owners window plan.stream_budget_bytes (some frame) ∧
      Connection.transmit_stream crypto s packet plan frame.stream frame.data now =
        ok (.Ok receipt.packet_bytes, next, wire) ∧
      receipt.next_offset_bytes.val = frame.stream.offset.val + frame.stream.length_bytes.val := by
  obtain ⟨out, select, selection⟩ := TableProofs.ok_of_spec
    (frame_spec inst view law owners layout disjoint valid window plan.stream_budget_bytes room)
  simp only [recovery.Connection.send_stream_repair, packetReady, windowReady, select, bind_ok] at run
  cases out with
  | none => simp at run
  | some frame =>
    dsimp only at run
    generalize writer : Connection.transmit_stream crypto s packet plan frame.stream frame.data now =
      written at run
    cases written <;> simp only [bind_vis, vis_not_ok, bind_div, div_not_ok, bind_ok] at run
    rename_i outcome
    obtain ⟨result, connection, packetOut⟩ := outcome
    cases result with
    | Err _ => simp at run
    | Ok count =>
      have bounded := selection.2.2.1
      have fits : frame.stream.offset.val + frame.stream.length_bytes.val ≤ U64.max := by
        scalar_tac
      obtain ⟨endByte, added, endVal⟩ :=
        TableProofs.ok_of_spec (U64.add_spec (x := frame.stream.offset) fits)
      simp only [added, bind_ok] at run
      have values : ((.Ok ⟨count, endByte⟩ : core.result.Result RepairSent SendRefusal),
          connection, packetOut) = (.Ok receipt, next, wire) := Result.ok_injective run
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at values
      obtain ⟨receiptEq, connectionEq, packetEq⟩ := values
      subst receipt next wire
      exact ⟨frame, selection, writer, endVal⟩

#print axioms loss_keeps_fresh
#print axioms window_spec
#print axioms frame_spec
#print axioms settled_loss_refuses
#print axioms repair_dispatch

end QuicPacketRepair
