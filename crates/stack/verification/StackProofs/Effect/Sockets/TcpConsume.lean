import FictionetStack.Groups.sockets_tcp_data_TcpSockets_consume
import FictionetCore
import StackProofs.Effect.Sockets.TcpMarkInput
import StackProofs.Effect.Sockets.TcpShown

/-! `TcpSockets.consume` case by case, the one place proofs read it: any octets of the first run,
and past its end those `peek_slice` showed. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_tcp

set_option autoImplicit false

namespace StackEffect

variable {TM TE B G C O : Type} (tcp : sockets.TcpMemory TM TE B G C O)

local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst

/-- `count` octets were given to the program: the first run holds them, or `peek_slice` showed as
many of the two. -/
def TcpGiven (first second : Slice U8) (shown count : Usize) : Prop :=
  count.val ≤ first.length ∨ count.val ≤ shown.val ∧ count.val ≤ first.length + second.length

/-- What `consume` of `count` octets answers, and the table after it. -/
inductive TcpConsumeRun (table : TcpSocks) (handle : sockets.TcpHandle) (count : Usize) :
    core.result.Result Unit sockets.tcp.RecvError → TcpSocks → Prop
  | badHandle (row : sockets.tcp.TcpSockets.row_of tcp table handle = ok (.Err ())) :
      TcpConsumeRun table handle count (.Err .InvalidHandle) table
  | noConnection {slot : Usize} {error : sockets.tcp.RecvError}
      (row : sockets.tcp.TcpSockets.row_of tcp table handle = ok (.Ok slot))
      (named : sockets.tcp_data.TcpSockets.recv_name tcp table slot = ok (.Err error)) :
      TcpConsumeRun table handle count (.Err error) table
  | zero {slot : Usize} {nm : fictionet_interface_streams.tcp.TcpName}
      (row : sockets.tcp.TcpSockets.row_of tcp table handle = ok (.Ok slot))
      (named : sockets.tcp_data.TcpSockets.recv_name tcp table slot = ok (.Ok nm)) (none_ : count = 0#usize) :
      TcpConsumeRun table handle count (.Ok ()) table
  | tooMany {slot shown : Usize} {nm : fictionet_interface_streams.tcp.TcpName} {first second : Slice U8}
      (row : sockets.tcp.TcpSockets.row_of tcp table handle = ok (.Ok slot))
      (named : sockets.tcp_data.TcpSockets.recv_name tcp table slot = ok (.Ok nm))
      (runs : stream.Tcp.readable TcpMem table.host nm = ok (first, second))
      (small : first.length + second.length ≤ Usize.max)
      (showed : sockets.tcp_data.TcpSockets.shown_at tcp table slot = ok shown)
      (past : ¬ TcpGiven first second shown count) :
      TcpConsumeRun table handle count (.Err .InvalidCount) table
  | taken {slot shown : Usize} {nm : fictionet_interface_streams.tcp.TcpName} {first second : Slice U8}
      {answer : fictionet_interface_streams.tcp.TcpHostAnswer} {host : Tcp TM B G C O} {mid : TcpSocks}
      (row : sockets.tcp.TcpSockets.row_of tcp table handle = ok (.Ok slot))
      (named : sockets.tcp_data.TcpSockets.recv_name tcp table slot = ok (.Ok nm)) (some_ : count ≠ 0#usize)
      (runs : stream.Tcp.readable TcpMem table.host nm = ok (first, second))
      (small : first.length + second.length ≤ Usize.max)
      (showed : sockets.tcp_data.TcpSockets.shown_at tcp table slot = ok shown)
      (fits : TcpGiven first second shown count)
      (written : TcpShownWritten tcp slot (core.num.Usize.saturating_sub shown count) table mid)
      (called : Tcp.host_call TcpMem table.host table.now (.ReceiveRead nm count) = ok (answer, host)) :
      TcpConsumeRun table handle count (.Ok ())
        { mid with host := host, due_at := 0#u64, input := true, touched := true }

private theorem given_iff {first second : Slice U8} {shown count total : Usize}
    (value : total.val = first.length + second.length) :
    ((decide (count > Slice.len first) && (decide (count > shown) || decide (count > total))) = true) ↔
      ¬ TcpGiven first second shown count := by
  have left : (Slice.len first).val = first.length := Slice.len_val first
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, TcpGiven, gt_iff_lt, UScalar.lt_equiv, left, value]
  omega

variable {tcp}

theorem tcpSockets_consume_effect {table after : TcpSocks} {handle : sockets.TcpHandle} {count : Usize}
    {answer : core.result.Result Unit sockets.tcp.RecvError} :
    sockets.tcp_data.TcpSockets.consume tcp table handle count = ok (answer, after) ↔
      TcpConsumeRun tcp table handle count answer after := by
  constructor
  · intro run
    unfold sockets.tcp_data.TcpSockets.consume at run
    obtain ⟨found, row, run⟩ := Library.bind_ok_inv run
    cases found with
    | Err _ => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run; exact .badHandle row
    | Ok slot =>
      obtain ⟨said, named, run⟩ := Library.bind_ok_inv run
      cases said with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at run
        obtain ⟨rfl, rfl⟩ := run
        exact .noConnection row named
      | Ok nm =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at run
        split at run
        · rename_i none_
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run; exact .zero row named none_
        · rename_i some_
          obtain ⟨⟨first, second⟩, runs, run⟩ := Library.bind_ok_inv run
          simp only [uncurry_apply_pair] at run
          obtain ⟨shown, showed, run⟩ := Library.bind_ok_inv run
          obtain ⟨total, sum, run⟩ := Library.bind_ok_inv run
          have adds := UScalar.add_equiv (Slice.len first) (Slice.len second)
          rw [sum] at adds
          obtain ⟨_, value, _⟩ := adds
          rw [Slice.len_val, Slice.len_val] at value
          have small : total.val ≤ Usize.max := by scalar_tac
          split at run
          · rename_i past
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
            exact .tooMany row named runs (value ▸ small) showed ((given_iff value).mp past)
          · rename_i fits
            simp only [lift, Std.bind_ok] at run
            obtain ⟨mid, written, run⟩ := Library.bind_ok_inv run
            have written := tcpSockets_set_shown_effect.mp written
            rw [tcpSockets_mark_input_eq, Std.bind_ok] at run
            obtain ⟨⟨_, _⟩, called, run⟩ := Library.bind_ok_inv run
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
            have called : Tcp.host_call TcpMem mid.host mid.now (.ReceiveRead nm count) = _ := called
            rw [written.frame] at called
            exact .taken (mid := mid) row named some_ runs (value ▸ small) showed
              (Classical.not_not.mp fun past => fits ((given_iff value).mpr past)) written called
  · intro run
    unfold sockets.tcp_data.TcpSockets.consume
    have sum : ∀ {first second : Slice U8}, first.length + second.length ≤ Usize.max →
        ∃ total, Slice.len first + Slice.len second = ok total ∧ total.val = first.length + second.length := by
      intro first second small
      obtain ⟨total, adds, value⟩ := Library.ok_of_spec
        (Usize.add_spec (x := Slice.len first) (y := Slice.len second) (by rw [Slice.len_val, Slice.len_val]; exact small))
      exact ⟨total, adds, by rw [value, Slice.len_val, Slice.len_val]⟩
    cases run with
    | badHandle row => rw [row, Std.bind_ok]
    | noConnection row named =>
      simp [row, named, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
    | zero row named none_ =>
      simp only [row, named, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      rw [ite_eq_left none_]
    | tooMany row named runs small showed past =>
      obtain ⟨total, adds, value⟩ := sum small
      have some_ : count ≠ 0#usize := by rintro rfl; exact past (.inl (Nat.zero_le _))
      simp only [row, named, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      rw [ite_eq_right some_, runs, Std.bind_ok, uncurry_apply_pair, showed, Std.bind_ok]
      rw [adds, Std.bind_ok, ite_eq_left ((given_iff value).mpr past)]
    | taken row named some_ runs small showed fits written called =>
      obtain ⟨total, adds, value⟩ := sum small
      simp only [row, named, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      rw [ite_eq_right some_, runs, Std.bind_ok, uncurry_apply_pair, showed, Std.bind_ok]
      rw [adds, Std.bind_ok, ite_eq_right (fun past => (given_iff value).mp past fits)]
      simp only [lift, Std.bind_ok]
      rw [tcpSockets_set_shown_effect.mpr written, Std.bind_ok, tcpSockets_mark_input_eq, Std.bind_ok]
      dsimp only
      rw [written.frame]
      dsimp only
      rw [called, Std.bind_ok, uncurry_apply_pair]

#print axioms tcpSockets_consume_effect

end StackEffect
