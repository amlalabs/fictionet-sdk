import CoreProofs.Lemmas.RowsAgree
import TcpLayer.Effect.Tcp.LayerEmit
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.WriteChosen
import TcpLayer.Effect.Tcp.WriteResetFrame
import TcpLayer.Lemmas.Queue.TakeOwedRows

/-! TCP emits the same bytes from tables with the same visible rows. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

open Machines.Storage (RowsAgree)

namespace StackGlue.Poll

variable {M B G C O : Type} {tcp : memory.Memory M B G C O}

local notation "rowOps" => tcp.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "Host" => Tcp M B G C O

theorem tcp_take_owed_rows {s next : Host} {owed : Owed}
    (run : Tcp.take_owed tcp s = ok (owed, next)) (other : C) :
    Tcp.take_owed tcp { s with rows := other } = ok (owed, { next with rows := other }) := by
  rw [TcpEffect.Tcp.take_owed_eq] at run ⊢
  obtain ⟨_, places, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, lookup, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, advanced, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, shrank, run⟩ := Library.bind_ok_inv run
  simp only [places, lookup, advanced, shrank, Std.bind_ok, lift]
  simp only [Std.bind_ok, lift] at run
  split at run
  · rename_i nondeferred
    rw [ite_eq_left nondeferred]
    cases Library.ok_inj run
    rfl
  · rename_i deferred
    rw [ite_eq_right deferred]
    cases Library.ok_inj run
    rfl

private theorem write_reset_rows {s next : Host} {out bytes : Slice U8}
    (run : Tcp.write_reset tcp s out = ok (next, bytes)) (other : C) :
    Tcp.write_reset tcp { s with rows := other } out = ok ({ next with rows := other }, bytes) := by
  rw [TcpEffect.Tcp.write_reset_eq] at run ⊢
  obtain ⟨⟨owed, rest⟩, take, run⟩ := Library.bind_ok_inv run
  have takeOther := tcp_take_owed_rows take other
  rw [takeOther, Std.bind_ok, uncurry_apply_pair]
  obtain ⟨_, absent, run⟩ := Library.bind_ok_inv run
  rw [absent, Std.bind_ok]
  have sameOptions : ∀ (options : fictionet_proto_tcp.segment.Summary),
      (if owed.syn_mss != 0#u16 then ok { options with mss := some owed.syn_mss } else ok options) =
        ok (if owed.syn_mss != 0#u16 then { options with mss := some owed.syn_mss } else options) := by
    intro options
    split <;> rfl
  cases timestamps : owed.ts_present
  all_goals
    simp only [timestamps, Bool.false_eq_true, ↓reduceIte, sameOptions, Std.bind_ok,
      uncurry_apply_pair, lift] at run ⊢
    obtain ⟨_, size, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨written, packet⟩, write, run⟩ := Library.bind_ok_inv run
    rw [size, Std.bind_ok, write, Std.bind_ok, uncurry_apply_pair]
    cases written
    · simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at run ⊢
      cases Library.ok_inj run
      rfl
    · by_cases mss : (owed.syn_mss != 0#u16) = true
      · simp only [mss, ↓reduceIte] at run ⊢
        cases Library.ok_inj run
        rfl
      · simp only [mss, ↓reduceIte] at run ⊢
        cases Library.ok_inj run
        rfl

private theorem finish_emit_rows {s next : Host} {left right : C}
    {bytes wire : Slice U8} {index : Usize} (same : RowsAgree rowOps left right)
    (run : (do
      let cursor ← index + 1#usize
      let count ← (rowOps).count left
      if cursor < count then
        ok (({ s with rows := left, turn := cursor, prepared := .Nothing } : Host), wire)
      else ok ({ s with rows := left, turn := 0#usize, prepared := .Nothing }, wire)) = ok (next, bytes)) :
    (do
      let cursor ← index + 1#usize
      let count ← (rowOps).count right
      if cursor < count then
        ok (({ s with rows := right, turn := cursor, prepared := .Nothing } : Host), wire)
      else ok ({ s with rows := right, turn := 0#usize, prepared := .Nothing }, wire)) =
        ok (({ next with rows := right } : Host), bytes) ∧ RowsAgree rowOps next.rows right := by
  obtain ⟨cursor, advanced, run⟩ := Library.bind_ok_inv run
  obtain ⟨count, read, run⟩ := Library.bind_ok_inv run
  by_cases inRange : cursor < count
  · rw [ite_eq_left inRange] at run
    cases Library.ok_inj run
    exact ⟨by simp only [advanced, ← same.count, read, Std.bind_ok, inRange, ↓reduceIte], same⟩
  · rw [ite_eq_right inRange] at run
    cases Library.ok_inj run
    exact ⟨by simp only [advanced, ← same.count, read, Std.bind_ok, inRange, ↓reduceIte], same⟩

/-- The actual row writebacks may differ. The emitted TCP bytes and
every other field agree. -/
theorem tcp_emit_rows (law : Machines.Storage.RowsLawful rowOps)
    {s next : Host} {other : C} (same : RowsAgree rowOps s.rows other)
    {now : U64} {out bytes : Slice U8}
    (run : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit tcp s now out =
      ok (next, bytes)) :
    ∃ written,
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
        tcp { s with rows := other } now out = ok ({ next with rows := written }, bytes) ∧
      RowsAgree rowOps next.rows written := by
  have clockSame : TcpLayerStepClock.effNow ({ s with rows := other } : Host) now =
      TcpLayerStepClock.effNow s now := rfl
  simp only [TcpEffect.Tcp.layer_emit_eq, TcpEffect.Tcp.write_chosen_eq,
    TcpLayerStepClock.step_clock_eq, TcpLayerStepClock.stepped_eq, clockSame, Std.bind_ok,
    uncurry_apply_pair] at run ⊢
  cases prepared : s.prepared with
  | Nothing =>
    rw [prepared] at run
    dsimp only at run ⊢
    cases Library.ok_inj run
    exact ⟨other, rfl, same⟩
  | Reset =>
    rw [prepared] at run
    dsimp only at run ⊢
    obtain ⟨⟨reset, wire⟩, wrote, run⟩ := Library.bind_ok_inv run
    have realRows : reset.rows = s.rows := by
      obtain ⟨_, _, took, shape⟩ := TcpEffect.write_reset_frame wrote
      have unchanged := TcpLayerTopTimersBurst.take_owed_rows _ _ took
      rcases shape with rfl | rfl <;> exact unchanged
    cases Library.ok_inj run
    refine ⟨other, ?_, ?_⟩
    · have replay := write_reset_rows wrote other
      dsimp only at replay
      rw [replay, Std.bind_ok, uncurry_apply_pair]
    · exact realRows ▸ same
  | Row index =>
    rw [prepared] at run
    dsimp only at run ⊢
    obtain ⟨value, put, putOther, borrow, borrowOther, back⟩ := same.borrow law index
    have leftBorrow : (rowOps).row_mut s.rows index = ok (value, put) := borrow
    simp only [leftBorrow, Std.bind_ok, uncurry_apply_pair] at run
    simp only [borrowOther, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨⟨left, wire⟩, wrote, finish⟩ := Library.bind_ok_inv run
    cases value with
    | none =>
      cases Library.ok_inj wrote
      simp only [Std.bind_ok, uncurry_apply_pair]
      refine ⟨putOther none, ?_⟩
      exact finish_emit_rows (s := { s with clock := TcpLayerStepClock.effNow s now }) back finish
    | some conn =>
      dsimp only
      obtain ⟨⟨sent, wire⟩, write, wrote⟩ := Library.bind_ok_inv wrote
      rw [write, Std.bind_ok, uncurry_apply_pair]
      cases sent with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, uncurry_apply_pair] at wrote ⊢
        cases Library.ok_inj wrote
        refine ⟨putOther (some conn), ?_⟩
        exact finish_emit_rows (s := { s with clock := TcpLayerStepClock.effNow s now }) (back conn) finish
      | true =>
        simp only [↓reduceIte] at wrote ⊢
        obtain ⟨clock, readClock, wrote⟩ := Library.bind_ok_inv wrote
        obtain ⟨updated, sentConn, wrote⟩ := Library.bind_ok_inv wrote
        cases Library.ok_inj wrote
        simp only [readClock, Std.bind_ok, uncurry_apply_pair, sentConn]
        refine ⟨putOther (some updated), ?_⟩
        exact finish_emit_rows (s := { s with clock := TcpLayerStepClock.effNow s now }) (back updated) finish

#print axioms tcp_emit_rows

end StackGlue.Poll
