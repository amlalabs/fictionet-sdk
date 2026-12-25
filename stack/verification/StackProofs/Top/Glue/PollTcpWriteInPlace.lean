import StackProofs.Top.Glue.PollTcpRingWrites
import StackProofs.Top.Glue.PollTcpReadInPlaceCall
import StackProofs.Top.Glue.PollTcpHostRan
import TcpLayer.Effect.Output.TextUntimed
import TcpLayer.Effect.Stream.SendRoom
import FictionetLayerTcp.Groups.stream_Tcp_write_send_at
import FictionetLayerTcp.Groups.stream_Tcp_send_room

/-! # What `write_send_at` does, in every case, and the SEND of the host it is

It writes the caller's octets in a row's send buffer and commits them with one lookup. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_tcp
open Machines.Storage
open TcpLayerStepClock (effNow stepped_eq step_clock_eq)
open TcpLayerTopInv (RingWf)
open TcpLayerTopDataRing (ring_write_spec)
open TcpProtoSpec.HostCalls (writtenOver)

set_option autoImplicit false

namespace StackGlue.Poll

variable {M B G C O : Type} {mem : memory.Memory M B G C O}

local notation "rowOps" => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "bR" => mem.coreconvertAsRefSelf_BufferSliceU8Inst
local notation "bM" => mem.coreconvertAsMutSelf_BufferSliceU8Inst
local notation "eR" => mem.coreconvertAsRefSelf_RunsSliceRunInst
local notation "eM" => mem.coreconvertAsMutSelf_RunsSliceRunInst

variable (mem) in
/-- The outcomes of `write_send_at`: octets queued, or the rows left as they read. -/
inductive TcpWriteInPlace (host : Tcp M B G C O) (now : U64) (at_ : Usize) (data : Slice U8) :
    core.result.Result Usize fictionet_interface_streams.tcp.TcpError → Tcp M B G C O → Prop
  | wrote (row : conn.Conn B G) (back : Option (conn.Conn B G) → C) (buffer : ring.Ring B) (count : Usize)
      (place : layer.Rows.row_mut rowOps host.rows at_ = ok (some row, back))
      (open_ : user.Conn.send_refusal row = ok none) (within : user.Conn.send_past_limit bR bM eR eM row = ok false)
      (written : ring.Ring.write bR bM row.send_buffer data = ok (count, buffer)) (some_ : 0 < count.val) :
      TcpWriteInPlace host now at_ data (.Ok count)
        (writtenHost host now (back (some { row with owes := true, send_buffer := buffer }))
          { row with owes := true, send_buffer := buffer })
  | kept (rows : C) (answer) (same : RowsAgree rowOps rows host.rows)
      (none_ : ∀ count, answer = .Ok count → count = 0#usize) :
      TcpWriteInPlace host now at_ data answer { host with rows }

theorem tcp_write_send_at_outcome (law : RowsLawful rowOps) (buffers : PoolProofs.Lawful bR bM)
    (exact_ : BufferAsRefInjective bR) {host next : Tcp M B G C O} {now : U64} {at_ : Usize} {data : Slice U8} {answer}
    (wf : ∀ row, layer.Rows.row rowOps host.rows at_ = ok (some row) → RingWf buffers row.send_buffer)
    (run : stream.Tcp.write_send_at mem host now at_ data = ok (answer, next)) :
    TcpWriteInPlace mem host now at_ data answer next := by
  unfold stream.Tcp.write_send_at at run
  obtain ⟨⟨found, back⟩, place, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  have same : RowsAgree rowOps (back found) host.rows := rowsLawful_row_mut_unchanged law place
  have left : ∀ {said} (_ : ∀ count, said = .Ok count → count = 0#usize),
      ok (said, { host with rows := back found }) = ok (answer, next) →
      TcpWriteInPlace mem host now at_ data answer next := by
    intro said none_ same_
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj same_
    exact .kept _ _ same none_
  cases found with
  | none => exact left (by intro _ h; cases h) run
  | some row =>
    dsimp only at run
    split at run
    · exact left (by intro _ h; cases h) run
    obtain ⟨refusal, open_, run⟩ := Library.bind_ok_inv run
    cases refusal with
    | some _ =>
      dsimp only at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      exact left (by intro _ h; cases h) run
    | none =>
      dsimp only at run
      obtain ⟨past, within, run⟩ := Library.bind_ok_inv run
      split at run
      · exact left (by intro _ h; cases h) run
      · rename_i notPast
        obtain ⟨⟨count, buffer⟩, written, run⟩ := Library.bind_ok_inv run
        simp only [Std.uncurry_apply_pair] at run
        split at run
        · rename_i some_
          rw [TcpEffect.text_untimed_eq, Std.bind_ok, step_clock_eq, Std.bind_ok, Std.uncurry_apply_pair,
            stepped_eq] at run
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
          exact .wrote row back buffer count place open_ (by simpa [notPast] using within) written some_
        · rename_i none_
          have zero : count = 0#usize := UScalar.eq_of_val_eq (Nat.eq_zero_of_not_pos none_)
          subst zero
          obtain rfl := ring_write_zero_eq buffers exact_ (wf row (rowsLawful_row_of_row_mut law place)) written
          exact left (by rintro _ ⟨⟩; rfl) run

/-- What `write_send_at` queued, as the octets written in `send_room` and SEND at `now`.
The row's own clock is there already, so the call leaves it as it was. -/
theorem tcp_send_of_write (law : RowsLawful rowOps) (buffers : PoolProofs.Lawful bR bM)
    (exact_ : BufferAsRefInjective bR) {host : Tcp M B G C O} {now : U64} {at_ : Usize}
    {data : Slice U8} {row : conn.Conn B G}
    {back : Option (conn.Conn B G) → C} {buffer : ring.Ring B} {count : Usize}
    (place : layer.Rows.row_mut rowOps host.rows at_ = ok (some row, back)) (owned : row.orphaned = false)
    (open_ : user.Conn.send_refusal row = ok none) (within : user.Conn.send_past_limit bR bM eR eM row = ok false)
    (written : ring.Ring.write bR bM row.send_buffer data = ok (count, buffer)) (some_ : 0 < count.val)
    (wf : RingWf buffers row.send_buffer) (clock : (effNow host now).val ≤ row.now.val) :
    ∃ (payload : Slice U8) (rows : C), payload.val = data.val.take count.val ∧
      TcpProtoSpec.HostCalls.inPlaceCall mem host now
        (.SendWritten ⟨at_, row.generation⟩ count false, payload) =
        ok ((.Taken, []), writtenHost host now rows { row with owes := true, send_buffer := buffer }) ∧
      RowsAgree rowOps (back (some { row with owes := true, send_buffer := buffer })) rows := by
  obtain ⟨a, b, fback, free, mid, commit, size⟩ := ring_write_pos_eq_free_runs_commit buffers exact_ wf some_ written
  let payload : Slice U8 := Slice.from (data.val.take count.val) (by
    have hd := data.property; simp only [List.length_take]; omega)
  let rowMid : conn.Conn B G := { row with send_buffer := { row.send_buffer with storage := buffer.storage } }
  let rowFinal : conn.Conn B G := { row with owes := true, send_buffer := buffer }
  have named : conn.Conn.matches_name bR bM eR eM row row.generation = ok true := by
    rw [conn.Conn.matches_name_eq]; simp [owned]
  have namedMid : conn.Conn.matches_name bR bM eR eM rowMid row.generation = ok true := by
    rw [conn.Conn.matches_name_eq]; simp [rowMid, owned]
  obtain ⟨taken, buffer', again, _, cap, takes, _⟩ := ring_write_spec buffers row.send_buffer data wf
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (again.symm.trans written)
  have sameLen : Slice.len (buffers.view buffer'.storage) = Slice.len (buffers.view row.send_buffer.storage) :=
    UScalar.eq_of_val_eq (by rw [Slice.len_val, Slice.len_val]; exact cap)
  have withinMid : user.Conn.send_past_limit bR bM eR eM rowMid = ok false := by
    unfold user.Conn.send_past_limit ring.Ring.capacity at within ⊢
    rw [buffers.as_ref buffer'.storage, Std.bind_ok, sameLen]
    rw [buffers.as_ref row.send_buffer.storage, Std.bind_ok] at within
    exact within
  obtain ⟨room, roomRun, roomEnough⟩ : ∃ room, ring.Ring.room bR bM rowMid.send_buffer = ok room ∧ ¬ taken > room := by
    unfold ring.Ring.room
    rw [buffers.as_ref buffer'.storage, Std.bind_ok, sameLen]
    obtain ⟨room, run, value, _⟩ := Library.ok_of_spec
      (Usize.sub_spec (x := Slice.len (buffers.view row.send_buffer.storage)) (y := row.send_buffer.len)
        (by rw [Slice.len_val]; exact wf.2.1))
    refine ⟨room, run, fun over => ?_⟩
    have : room.val < taken.val := over
    rw [value, Slice.len_val] at this
    omega
  obtain ⟨_, placed⟩ := law.2.1 host.rows at_ row back place rowMid
  obtain ⟨found, back2, read2, place2⟩ := law.1 (back (some rowMid)) at_
  obtain rfl : found = some rowMid := Library.ok_inj (read2.symm.trans (by simpa using placed at_))
  have agree : RowsAgree rowOps (back (some rowFinal)) (back2 (some rowFinal)) := by
    obtain ⟨count1, rows1⟩ := law.2.1 host.rows at_ row back place rowFinal
    obtain ⟨count2, rows2⟩ := law.2.1 (back (some rowMid)) at_ rowMid back2 place2 rowFinal
    obtain ⟨countMid, _⟩ := law.2.1 host.rows at_ row back place rowMid
    refine ⟨count1.trans (countMid.symm.trans count2.symm), fun j => ?_⟩
    rw [rows1 j, rows2 j]
    by_cases here : j = at_
    · rw [ite_eq_left here, ite_eq_left here]
    · rw [ite_eq_right here, ite_eq_right here, placed j, ite_eq_right here]
  refine ⟨payload, back2 (some rowFinal), Slice.from_val _ _, ?_, agree⟩
  have live : row.incarnation.state ≠ .Closed := by
    intro closed
    unfold user.Conn.send_refusal at open_
    cases fin : row.incarnation.send.fin <;> simp [closed, fin] at open_
  have room1 : stream.Tcp.send_room mem host ⟨at_, row.generation⟩ =
      ok (some (a, b), fun o => { host with rows := back (some { row with send_buffer := fback o }) }) := by
    unfold stream.Tcp.send_room stream.Tcp.named_mut
    rw [place, Std.bind_ok, Std.uncurry_apply_pair]
    dsimp only
    cases state : row.incarnation.state
    case Closed => exact absurd state live
    all_goals
      simp only [Std.bind_ok]
      rw [named, Std.bind_ok, ite_eq_right (by decide), Std.bind_ok, Std.uncurry_apply_pair]
      dsimp only
      rw [free, Std.bind_ok, Std.uncurry_apply_pair]
  dsimp only [TcpProtoSpec.HostCalls.inPlaceCall]
  rw [room1, Std.bind_ok, Std.uncurry_apply_pair]
  dsimp only
  rw [mid, size, TcpEffect.Tcp.host_call_eq, step_clock_eq, stepped_eq, Std.bind_ok, Std.uncurry_apply_pair]
  dsimp only [Tcp.host_send]
  rw [place2, Std.bind_ok, Std.uncurry_apply_pair]
  dsimp only
  have later : ¬ effNow ({ host with rows := back (some rowMid) } : Tcp M B G C O) now > rowMid.now := fun less =>
    absurd (show row.now.val < (effNow host now).val from less) (by omega)
  rw [namedMid, Std.bind_ok, ite_eq_left rfl, ite_eq_right later, Std.bind_ok]
  have itself : ({ rowMid with now := rowMid.now } : conn.Conn B G) = rowMid := rfl
  have openMid : user.Conn.send_refusal rowMid = ok none := open_
  have commit' : ring.Ring.commit bR bM rowMid.send_buffer taken = ok buffer' := by
    dsimp only [rowMid]; rw [← mid]; exact commit
  rw [itself]
  unfold user.Conn.send_written_urgent
  rw [openMid, Std.bind_ok, withinMid, Std.bind_ok, ite_eq_right (by decide), roomRun, Std.bind_ok,
    ite_eq_right roomEnough, commit', Std.bind_ok, ite_eq_right (by decide), Std.bind_ok, Std.uncurry_apply_pair]
  have owes : (rowMid.owes || decide (taken > 0#usize)) = true := by
    simp [show taken > 0#usize from some_]
  simp only [owes, TcpEffect.text_untimed_eq, Std.bind_ok, Std.uncurry_apply_pair]
  rfl

#print axioms tcp_write_send_at_outcome
#print axioms tcp_send_of_write

end StackGlue.Poll
