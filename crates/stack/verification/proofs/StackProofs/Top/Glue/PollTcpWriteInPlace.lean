import TcpLayer.Top.Calls.RingWrites
import StackProofs.Top.Glue.PollTcpReadInPlaceCall
import StackProofs.Top.Glue.PollTcpHostRan
import TcpLayer.Effect.Stream.WriteSendAt
import TcpLayer.Lemmas.Data.User.UserSendDataSpec

/-! # What `write_send_at` does, in every case

It writes the caller's octets in a row's send buffer and commits them with one lookup. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_tcp
open Machines.Storage
open TcpLayerTopInv (RingWf)
open TcpLayerTopDataRing (ring_write_spec)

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
        (writtenHost host now (back (some (TcpEffect.plainRow row count buffer)))
          (TcpEffect.plainRow row count buffer))
  | kept (rows : C) (answer) (same : RowsAgree rowOps rows host.rows)
      (none_ : ∀ count, answer = .Ok count → count = 0#usize) :
      TcpWriteInPlace host now at_ data answer { host with rows }

theorem tcp_write_send_at_outcome (law : RowsLawful rowOps) (buffers : PoolProofs.Lawful bR bM)
    (exact_ : TcpTop.BufferAsRefInjective bR) {host next : Tcp M B G C O} {now : U64} {at_ : Usize} {data : Slice U8} {answer}
    (wf : ∀ row, layer.Rows.row rowOps host.rows at_ = ok (some row) → row.orphaned = false →
      RingWf buffers row.send_buffer)
    (run : stream.Tcp.write_send_at mem host now at_ data = ok (answer, next)) :
    TcpWriteInPlace mem host now at_ data answer next := by
  obtain ⟨found, back, -, place⟩ := law.1 host.rows at_
  have left {said} (ran : stream.Tcp.write_send_at mem host now at_ data = ok (said, { host with rows := back found }))
      (none_ : ∀ count, said = .Ok count → count = 0#usize := by rintro _ ⟨⟩ <;> rfl) :
      TcpWriteInPlace mem host now at_ data answer next := by
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans run)
    exact .kept _ _ (rowsLawful_row_mut_unchanged law place) none_
  cases found with
  | none => exact left (TcpEffect.write_send_at_vacant mem host now at_ data place)
  | some row =>
    cases owned : row.orphaned with
    | true => exact left (TcpEffect.write_send_at_released mem host now at_ data place owned)
    | false =>
    cases accepts : TcpEffect.sendRefusal row with
    | some e =>
      obtain ⟨_, told⟩ : ∃ te, tcp_error_of e = ok te := by cases e <;> exact ⟨_, TcpEffect.tcp_error_of_eq _⟩
      exact left (TcpEffect.write_send_at_refused mem host now at_ data place owned accepts told)
    | none =>
      obtain ⟨past, within, -⟩ := TcpLayerTopDataUser.user_send_past_limit_spec eR eM row
      cases past with
      | true => exact left (TcpEffect.write_send_at_past mem host now at_ data place owned accepts within)
      | false =>
        have ring := wf row (rowsLawful_row_of_row_mut law place) owned
        obtain ⟨count, buffer, written, -⟩ := ring_write_spec buffers row.send_buffer data ring
        have ran := TcpEffect.write_send_at_taken mem host now at_ data place owned accepts within written
        by_cases none_ : count.val = 0
        · obtain rfl : count = 0#usize := UScalar.eq_of_val_eq none_
          obtain rfl := TcpTop.ring_write_zero_eq buffers exact_ ring written
          have same : TcpEffect.plainRow row 0#usize row.send_buffer = row := by
            simp only [TcpEffect.plainRow, TcpEffect.rearmedIf, TcpEffect.sendOwes, gt_iff_lt, lt_irrefl, decide_false,
              Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
          rw [same, ite_eq_left none_, ite_eq_left none_, TcpLayerStepClock.effNow_of_le host 0#u64 (Nat.zero_le _)] at ran
          exact left ran
        · rw [ite_eq_right none_, ite_eq_right none_] at ran
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans run)
          exact .wrote row back buffer count place ((TcpEffect.send_refusal_eq row).trans (congrArg ok accepts)) within
            written (Nat.pos_of_ne_zero none_)

#print axioms tcp_write_send_at_outcome

end StackGlue.Poll
