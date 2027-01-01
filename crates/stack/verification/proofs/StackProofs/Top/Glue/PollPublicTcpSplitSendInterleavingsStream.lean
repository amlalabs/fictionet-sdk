import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsHost
import TcpLayer.Effect.Output.TextUntimed
import TcpLayer.Effect.Tcp.Settle
import TcpLayer.Effect.User.TextHeld
import TcpLayer.Top.Join.SettleWith

/-! # The row calls by place: which rows they leave alone -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_tcp
open TcpLayerTopInv (TcpStorageLaws)

set_option autoImplicit false

namespace StackGlue.Poll

variable {M B E C O : Type} {mem : memory.Memory M B E C O}
local notation "Host" => Tcp M B E C O
local notation "RowsOps" => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

theorem tcpCloseAt_other (laws : TcpStorageLaws mem) {slot at_ : Usize} {host next : Host} {now : U64} {answer}
    (other : slot ≠ at_) (run : stream.Tcp.close_at mem host now at_ = ok (answer, next)) :
    TcpRowSendKept mem slot host next := by
  unfold stream.Tcp.close_at at run
  obtain ⟨⟨_, stepped⟩, clock, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  refine TcpRowSendKept.trans (.of_rows (tcpStepClock_rows clock)) ?_
  obtain ⟨⟨held, _⟩, select, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases held with
  | none =>
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact .of_vacant laws select rfl
  | some row =>
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    split at run
    · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
      exact .of_write laws select rfl (fun here => (other here).elim)
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
        exact .of_write laws select rfl (fun here => (other here).elim)
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
        exact .of_write laws select rfl (fun here => (other here).elim)

theorem tcpAbortAt_other (laws : TcpStorageLaws mem) {slot at_ : Usize} {host next : Host} {now : U64} {answer}
    (other : slot ≠ at_) (run : stream.Tcp.abort_at mem host now at_ = ok (answer, next)) :
    TcpRowSendKept mem slot host next := by
  unfold stream.Tcp.abort_at at run
  obtain ⟨⟨_, stepped⟩, clock, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  refine TcpRowSendKept.trans (.of_rows (tcpStepClock_rows clock)) ?_
  obtain ⟨⟨held, _⟩, select, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases held with
  | none =>
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact .of_vacant laws select rfl
  | some row =>
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    split at run
    · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
      exact .of_write laws select rfl (fun here => (other here).elim)
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
      exact .of_write laws select rfl (fun here => (other here).elim)

theorem tcpWriteSendAt_other (laws : TcpStorageLaws mem) {slot at_ : Usize} {host next : Host} {now : U64}
    {data : Slice U8} {answer} (other : slot ≠ at_) (run : stream.Tcp.write_send_at mem host now at_ data = ok (answer, next)) :
    TcpRowSendKept mem slot host next := by
  unfold stream.Tcp.write_send_at at run
  obtain ⟨⟨held, _⟩, select, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases held with
  | none =>
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact .of_vacant laws select rfl
  | some row =>
    dsimp only at run
    split at run
    · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
      exact .of_write laws select rfl (fun here => (other here).elim)
    obtain ⟨refusal, _, run⟩ := Library.bind_ok_inv run
    cases refusal with
    | none =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
        exact .of_write laws select rfl (fun here => (other here).elim)
      · obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        simp only [TcpEffect.text_held_eq, TcpEffect.text_untimed_eq, TcpLayerStepClock.step_clock_eq,
          TcpLayerStepClock.stepped_eq, bind_ok, uncurry_apply_pair] at run
        split at run <;>
        · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
          exact .of_write laws select rfl (fun here => (other here).elim)
    | some _ =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
      exact .of_write laws select rfl (fun here => (other here).elim)

/-- RECEIVE by place leaves every row as it was to SEND, its own too. -/
theorem tcpReadRecvAt_kept (laws : TcpStorageLaws mem) (slot : Usize) {at_ : Usize} {host next : Host} {now : U64}
    {out out' : Slice U8} {answer} (run : stream.Tcp.read_recv_at mem host now at_ out = ok (answer, next, out')) :
    TcpRowSendKept mem slot host next := by
  unfold stream.Tcp.read_recv_at at run
  obtain ⟨⟨held, _⟩, select, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases held with
  | none =>
    obtain ⟨-, same⟩ := Library.ok_pair_inj run
    obtain ⟨rfl, -⟩ := Prod.mk.inj same
    exact .of_vacant laws select rfl
  | some row =>
    dsimp only at run
    split at run
    · obtain ⟨-, same⟩ := Library.ok_pair_inj run
      obtain ⟨rfl, -⟩ := Prod.mk.inj same
      exact .of_write laws select rfl (fun _ => rfl)
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        obtain ⟨_, consumed, run⟩ := Library.bind_ok_inv run
        simp only [TcpLayerStepClock.step_clock_eq, TcpLayerStepClock.stepped_eq, bind_ok, uncurry_apply_pair] at run
        obtain ⟨-, same⟩ := Library.ok_pair_inj run
        obtain ⟨rfl, -⟩ := Prod.mk.inj same
        exact .of_write laws select rfl (fun _ => (consume_nonempty_keeps_send consumed).trans rfl)
      · split at run
        · obtain ⟨-, same⟩ := Library.ok_pair_inj run
          obtain ⟨rfl, -⟩ := Prod.mk.inj same
          exact .of_write laws select rfl (fun _ => rfl)
        · obtain ⟨why, _, run⟩ := Library.bind_ok_inv run
          cases why <;>
          · obtain ⟨-, same⟩ := Library.ok_pair_inj run
            obtain ⟨rfl, -⟩ := Prod.mk.inj same
            exact .of_write laws select rfl (fun _ => rfl)

theorem tcpSettle_other (laws : TcpStorageLaws mem) {slot at_ : Usize} {host next : Host} {answer}
    (other : slot ≠ at_) (run : Tcp.settle mem host at_ = ok (answer, next)) :
    TcpRowSendKept mem slot host next := by
  rw [TcpEffect.Tcp.settle_eq] at run
  obtain ⟨held, _, run⟩ := Library.bind_ok_inv run
  cases held with
  | none => obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; exact .refl _ _
  | some row =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; exact .refl _ _
    · obtain ⟨quiet, _, run⟩ := Library.bind_ok_inv run
      cases quiet with
      | true =>
        simp only [↓reduceIte] at run
        obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨⟨held, _⟩, select, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        cases held with
        | none => obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; exact .of_vacant laws select rfl
        | some _ =>
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
          exact .of_write laws select rfl (fun here => (other here).elim)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        split at run
        · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; exact .refl _ _
        · obtain ⟨_, flush, run⟩ := Library.bind_ok_inv run
          refine (tcpFlushRowReset_other laws other flush).trans ?_
          obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
          simp only [uncurry_apply_pair] at run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨⟨held, _⟩, select, run⟩ := Library.bind_ok_inv run
          simp only [uncurry_apply_pair] at run
          cases held with
          | none => obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; exact .of_vacant laws select rfl
          | some _ =>
            obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
            obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
            exact .of_write laws select rfl (fun here => (other here).elim)

theorem tcpRefit_other (laws : TcpStorageLaws mem) {slot at_ : Usize} {host next : Host} {replacement} {answer}
    (other : slot ≠ at_) (run : Tcp.refit mem host at_ replacement = ok (answer, next)) :
    TcpRowSendKept mem slot host next := by
  obtain ⟨_, is, same⟩ := TcpLayerTopJoin.refit_elsewhere laws run
  exact (is.elim (· ▸ .refl _ _) (tcpSettle_other laws other)).trans fun row read =>
    ⟨row, (same slot other).trans read, .refl row⟩

theorem tcpSettleWith_other (laws : TcpStorageLaws mem) {slot at_ : Usize} {host next : Host} {memoryOf sizes} {answer}
    (other : slot ≠ at_) (run : TcpLayerTopJoin.settleWith mem memoryOf host at_ sizes = ok (answer, next)) :
    TcpRowSendKept mem slot host next := by
  unfold TcpLayerTopJoin.settleWith at run
  split at run
  · exact tcpSettle_other laws other run
  · split at run
    · exact tcpSettle_other laws other run
    · exact tcpRefit_other laws other run

end StackGlue.Poll
