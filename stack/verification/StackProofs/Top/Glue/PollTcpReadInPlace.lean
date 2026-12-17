import StackProofs.Top.Glue.PollCopyRuns
import StackProofs.Top.Glue.PollTcpRingWrites
import TcpLayer.Effect.Ring.Front
import TcpLayer.Lemmas.Data.Ring.RingFrontSpec

/-! # What `read_recv_at` does, in every case

It reads a row's unread octets into the caller's buffer and consumes them. It gives
exactly `min out.length unread` of them, the next ones in order, from a row in any
state, CLOSED included. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_tcp
open Machines.Storage fictionet_stack
open TcpLayerTopInv (RingWf)
open TcpLayerTopDataRing (ring_front_spec ringBytes ringSlice_length)

set_option autoImplicit false

namespace StackGlue.Poll

variable {M B G C O : Type} {mem : memory.Memory M B G C O}

local notation "rowOps" => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

variable (mem) in
/-- Why `read_recv_at` gave no octet, and what it answered. -/
inductive TcpReadNothing (host : Tcp M B G C O) (at_ : Usize) (out : Slice U8) :
    core.result.Result (Usize × Bool) fictionet_interface_streams.tcp.TcpError → Prop
  /-- No row there, or one its application gave up. -/
  | absent (gone : ∀ row, layer.Rows.row rowOps host.rows at_ = ok (some row) → row.orphaned = true) :
      TcpReadNothing host at_ out (.Err .ConnectionDoesNotExist)
  /-- Octets are unread and the caller has no room. -/
  | noRoom (row : conn.Conn B G) (place : layer.Rows.row rowOps host.rows at_ = ok (some row))
      (unread : 0 < row.recv_buffer.len.val) (none_ : out.length = 0) :
      TcpReadNothing host at_ out (.Ok (0#usize, false))
  /-- No octet is unread: zero while more may come, else the end. -/
  | empty (row : conn.Conn B G) (place : layer.Rows.row rowOps host.rows at_ = ok (some row))
      (none_ : row.recv_buffer.len = 0#usize) (refusal : Option fictionet_interface_streams.tcp.TcpError)
      (end_ : stream.read_empty_at mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok refusal) :
      TcpReadNothing host at_ out (refusal.elim (.Ok (0#usize, false)) .Err)

theorem TcpReadNothing.zero {host : Tcp M B G C O} {at_ : Usize} {out : Slice U8} {answer} {count owes}
    (nothing : TcpReadNothing mem host at_ out answer) (said : answer = .Ok (count, owes)) :
    count = 0#usize ∧ owes = false := by
  cases nothing with
  | absent _ => cases said
  | noRoom _ _ _ _ => cases said; exact ⟨rfl, rfl⟩
  | empty _ _ _ refusal _ => cases refusal <;> cases said; exact ⟨rfl, rfl⟩

variable (mem) in
/-- The outcomes of `read_recv_at`: octets taken, or the rows left as they read. -/
inductive TcpReadInPlace (host : Tcp M B G C O) (at_ : Usize) (out : Slice U8) :
    core.result.Result (Usize × Bool) fictionet_interface_streams.tcp.TcpError → Tcp M B G C O → Slice U8 → Prop
  | took (row row1 : conn.Conn B G) (back : Option (conn.Conn B G) → C) (first second written : Slice U8) (count : Usize)
      (place : layer.Rows.row_mut rowOps host.rows at_ = ok (some row, back)) (owned : row.orphaned = false)
      (ready : stream.ready_of mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok (first, second))
      (counted : count.val = min out.length row.recv_buffer.len.val) (some_ : 0 < count.val)
      (bytes : written.val = (first.val ++ second.val).take count.val ++ out.val.drop count.val)
      (consumed : user.Conn.consume mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row count = ok row1) :
      TcpReadInPlace host at_ out (.Ok (count, row1.owes)) { host with rows := back (some row1) } written
  | kept (rows : C) (answer) (same : RowsAgree rowOps rows host.rows)
      (nothing : TcpReadNothing mem host at_ out answer) :
      TcpReadInPlace host at_ out answer { host with rows } out

/-- The first run holds an octet if any is unread, and both hold them all. -/
private theorem ready_runs {E : Type} {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (law : PoolProofs.Lawful bR bM) {row : conn.Conn B E} {first second : Slice U8} (wf : RingWf law row.recv_buffer)
    (unread : 0 < row.recv_buffer.len.val) (ready : stream.ready_of bR bM eR eM row = ok (first, second)) :
    first.length + second.length = row.recv_buffer.len.val ∧ 0 < first.length := by
  have front : ring.Ring.front bR bM row.recv_buffer row.recv_buffer.len = ok (first, second) := ready
  have cap : 0 < (law.view row.recv_buffer.storage).length := by have := wf.2.1; omega
  obtain ⟨a, b, front', octets⟩ := ring_front_spec law row.recv_buffer wf
  obtain ⟨sameA, sameB⟩ := Library.ok_pair_inj (front'.symm.trans front)
  rw [sameA, sameB] at octets
  have total := congrArg List.length octets
  rw [List.length_append, ringBytes, ringSlice_length _ _ _ cap] at total
  refine ⟨total, ?_⟩
  change 0 < first.val.length
  cases (TcpEffect.front_effect _ _ _ _ _).mp front with
  | empty _ none_ =>
    have : row.recv_buffer.len.val = 0 := by rw [none_]; rfl
    omega
  | whole _ _ _ _ _ =>
    have : TcpEffect.emptyRun.val.length = 0 := rfl
    omega
  | split view _ _ _ toEnd _ _ =>
    obtain rfl := Library.ok_inj ((law.as_ref row.recv_buffer.storage).symm.trans view)
    have start := wf.2.2.1 cap
    obtain ⟨tail, cut, _, size⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
        ({ start := row.recv_buffer.start } : core.ops.range.RangeFrom Usize) (law.view row.recv_buffer.storage)
        (Nat.le_of_lt start))
    rw [Library.ok_inj ((show _ = ok _ from toEnd).symm.trans cut)]
    have : tail.val.length = (law.view row.recv_buffer.storage).length - row.recv_buffer.start.val := size
    omega

theorem tcp_read_recv_at_outcome (law : RowsLawful rowOps)
    (buffers : PoolProofs.Lawful mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    {host next : Tcp M B G C O} {at_ : Usize} {out written : Slice U8} {answer}
    (wf : ∀ row, layer.Rows.row rowOps host.rows at_ = ok (some row) → RingWf buffers row.recv_buffer)
    (run : stream.Tcp.read_recv_at mem host at_ out = ok (answer, next, written)) :
    TcpReadInPlace mem host at_ out answer next written := by
  unfold stream.Tcp.read_recv_at at run
  obtain ⟨⟨found, back⟩, place, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  have same : RowsAgree rowOps (back found) host.rows := rowsLawful_row_mut_unchanged law place
  have left : ∀ {said} (_ : TcpReadNothing mem host at_ out said),
      ok (said, { host with rows := back found }, out) = ok (answer, next, written) →
      TcpReadInPlace mem host at_ out answer next written := by
    intro said none_ same_
    obtain ⟨rfl, rest⟩ := Library.ok_pair_inj same_
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj rest
    exact .kept _ _ same none_
  have read := rowsLawful_row_of_row_mut law place
  cases found with
  | none => exact left (.absent fun _ there => by cases Library.ok_inj (there.symm.trans read)) run
  | some row =>
    dsimp only at run
    split at run
    · rename_i given
      exact left (.absent fun _ there => by obtain rfl := Option.some.inj (Library.ok_inj (there.symm.trans read)); exact given) run
    · rename_i held
      obtain ⟨none_, isEmpty, run⟩ := Library.bind_ok_inv run
      have outEmpty : none_ = decide (out.length = 0) := by
        unfold core.slice.Slice.is_empty at isEmpty
        exact (Library.ok_inj isEmpty).symm
      split at run
      · rename_i both
        simp only [outEmpty, Bool.and_eq_true, decide_eq_true_eq] at both
        have unread : 0 < row.recv_buffer.len.val := both.1
        obtain ⟨⟨first, second⟩, ready, run⟩ := Library.bind_ok_inv run
        simp only [Std.uncurry_apply_pair] at run
        obtain ⟨total, firstSome⟩ := ready_runs buffers (wf row (rowsLawful_row_of_row_mut law place)) unread ready
        obtain ⟨⟨taken, out1⟩, copy1, run⟩ := Library.bind_ok_inv run
        simp only [Std.uncurry_apply_pair] at run
        obtain ⟨secondNone, emptySecond, run⟩ := Library.bind_ok_inv run
        obtain ⟨⟨out2, count⟩, copied, run⟩ := Library.bind_ok_inv run
        simp only [Std.uncurry_apply_pair] at run
        obtain ⟨row1, consumed, run⟩ := Library.bind_ok_inv run
        obtain ⟨rfl, rest⟩ := Library.ok_pair_inj run
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj rest
        obtain ⟨count', out', runs, counted, bytes⟩ := observed_copy_runs first second out
        obtain ⟨rfl, rfl⟩ : count = count' ∧ out2 = out' := by
          obtain ⟨taken', out1', copy1', takenVal, _⟩ := observed_copy_prefix out first
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (copy1.symm.trans copy1')
          have out1Len : out1.length = out.length := by
            have := congrArg List.length ‹out1.val = _›
            rw [List.length_append, List.length_take, List.length_drop] at this
            change out1.length = _ at this
            have : first.val.length = first.length := rfl
            have : out.val.length = out.length := rfl
            omega
          have iLen : (Slice.len first).val = first.length := Slice.len_val first
          have i1Len : (Slice.len out1).val = out.length := (Slice.len_val out1).trans out1Len
          unfold sockets.tcp_calls.copy_runs at runs
          rw [show sockets.tcp_calls.copy_prefix out first = ok (taken, out1) from copy1, Std.bind_ok] at runs
          simp only [Std.uncurry_apply_pair] at runs
          rw [emptySecond, Std.bind_ok] at runs
          split at copied
          · rename_i more
            simp only [Bool.and_eq_true, decide_eq_true_eq] at more
            have less : taken.val < (Slice.len out1).val := more.1.2
            rw [ite_eq_right (by
              simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]
              exact ⟨fun over => absurd less (Nat.not_lt.mpr over), more.2⟩)] at runs
            obtain ⟨⟨window, back1⟩, cut, copied⟩ := Library.bind_ok_inv copied
            rw [cut, Std.bind_ok] at runs
            simp only [Std.uncurry_apply_pair] at copied runs
            obtain ⟨⟨more_, part⟩, copy2, copied⟩ := Library.bind_ok_inv copied
            rw [show sockets.tcp_calls.copy_prefix window second = ok (more_, part) from copy2, Std.bind_ok] at runs
            simp only [Std.uncurry_apply_pair] at copied runs
            obtain ⟨sum, added, copied⟩ := Library.bind_ok_inv copied
            rw [added, Std.bind_ok] at runs
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj copied
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj runs
            exact ⟨rfl, rfl⟩
          · rename_i done
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj copied
            rw [ite_eq_left (by
              by_contra going
              simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at going
              have less : taken.val < (Slice.len out1).val := Nat.lt_of_not_le going.1
              refine done ?_
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨UScalar.eq_of_val_eq (by omega), less⟩, going.2⟩)] at runs
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj runs
            exact ⟨rfl, rfl⟩
        have countPos : 0 < count.val := by omega
        rw [total] at counted
        exact .took row row1 back first second _ count place (by simpa using held) ready counted countPos bytes
          (user_conn_consume_eq_nonempty buffers countPos (by omega) consumed)
      · rename_i notBoth
        split at run
        · rename_i unread
          have none' : out.length = 0 := by
            by_contra room
            exact notBoth (by simp only [outEmpty, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨unread, by simp [room]⟩)
          exact left (.noRoom row read unread none') run
        · rename_i none'
          have zero : row.recv_buffer.len = 0#usize := UScalar.eq_of_val_eq (Nat.eq_zero_of_not_pos none')
          obtain ⟨refusal, end_, run⟩ := Library.bind_ok_inv run
          have nothing := TcpReadNothing.empty (out := out) row read zero refusal end_
          cases refusal <;> exact left nothing run

#print axioms tcp_read_recv_at_outcome

end StackGlue.Poll
