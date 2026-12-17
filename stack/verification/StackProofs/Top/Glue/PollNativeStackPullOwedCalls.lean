import StackProofs.Top.Glue.PollNativeStackPullBook
import StackProofs.Top.Glue.PollNativeIpAdmissionArrive
import StackProofs.Top.Glue.PollNativeIpAdmissionOutCalls

/-! The exact list of Part C IP calls in a native Link notice drain. -/

open Aeneas Aeneas.Std Result fictionet_stack
open StackEffect (DrainLink DrainRun StackIp)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {U : Type}

/-- A notice contributes both native IP calls in the order they execute. -/
def NativeIpNotice.owedCallTimes (clock : U64) (notice : NativeIpNotice R MB) :
    List (IpCallAt R MB) :=
  [⟨.arrive notice.record .Done, clock, notice.before, notice.delivered⟩,
    ⟨.takeFailed6 notice.failure, clock, notice.delivered, notice.after⟩]

/-- The arrival supplies the book of the delivered IP. The actual failed-token
read preserves that same book, including its native recheck decisions. -/
def NativeIpNotice.KeepsBook (clock : U64) (notice : NativeIpNotice R MB)
    (book last : IpOwedBook) : Prop :=
  IpOwedCall ⟨.arrive notice.record .Done, clock, notice.before, notice.delivered⟩ book last ∧
    IpOwedCall ⟨.takeFailed6 notice.failure, clock, notice.delivered, notice.after⟩ last last

private theorem keep_notice_book {clock : U64} {notice : NativeIpNotice R MB}
    (calls : notice.Calls clock) {book : IpOwedBook} (here : book.At notice.before.host) :
    ∃ last, notice.KeepsBook clock book last ∧ last.At notice.after.host := by
  have arrive := IpCallKeeps.arrive_of (fun _ _ packet => by
    have impossible := calls.upNotice
    rw [packet] at impossible
    exact False.elim impossible) calls.arrive
  obtain ⟨last, first⟩ := arrive.call (.arrive calls.arrive) here
  have sameHost := ip_take_failed_v6_keeps_now calls.takeFailed6
  have there : last.At notice.after.host := sameHost.symm ▸ first.here
  have quiet : IpOwedRun ⟨.takeFailed6 notice.failure, clock, notice.delivered, notice.after⟩
      notice.delivered.host last notice.after.host last := by
    rw [sameHost]
    exact .refl _ _
  exact ⟨last, ⟨first, .mk (.takeFailed6 calls.takeFailed6) quiet there⟩, there⟩

theorem NativeNoticeBookRun.owedCalls {clock : U64} {records : List (NativeIpNotice R MB)}
    {before after : StackIp R MB} {book last : IpOwedBook}
    (replay : NativeNoticeBookRun clock (NativeIpNotice.KeepsBook clock) records before book after last) :
    IpOwedCalls (records.flatMap (NativeIpNotice.owedCallTimes clock)) before book after last := by
  induction replay with
  | done => exact .none _ _
  | notice _ move _ ih =>
    exact .call (call := ⟨_, clock, _, _⟩) move.1 (.call (call := ⟨_, clock, _, _⟩) move.2 ih)

/-- Compose Part C over the actual Link drain. Every emitted item is a
notice, so this IP arrival path needs no packet-completion premise. -/
theorem NativeDrainNotices.owed_calls {upperInst : Upper U} {clock : U64}
    {link : DrainLink} {ip : StackIp R MB} {upper : U} {out : DrainLink × StackIp R MB × U}
    {run : DrainRun upperInst clock link ip upper out} {records : List (NativeIpNotice R MB)}
    (ordered : NativeDrainNotices upperInst clock run records)
    {book : IpOwedBook} (here : book.At ip.host) :
    ∃ last, IpOwedCalls (records.flatMap (NativeIpNotice.owedCallTimes clock))
      ip book out.2.1 last ∧
      NativeNoticeBookRun clock (NativeIpNotice.KeepsBook clock) records ip book out.2.1 last ∧
      last.At out.2.1.host := by
  obtain ⟨last, replay, there⟩ := ordered.fold_book
    (At := fun (b : IpOwedBook) s => b.At s.host)
    (step := NativeIpNotice.KeepsBook clock) (fun calls reached => keep_notice_book calls reached) here
  exact ⟨last, replay.owedCalls, replay, there⟩

/-- Relate the same named calls to the returned lower side of Stack.pull. -/
theorem NativeStackPullLower.owed_calls {upperInst : Upper U} {before after : Stack R MB}
    {upper ready : U} {linked : Bool} {records : List (NativeIpNotice R MB)}
    (lower : NativeStackPullLower upperInst before upper linked after ready records)
    {book : IpOwedBook} (here : book.At before.ip.host) :
    ∃ last, IpOwedCalls (records.flatMap (NativeIpNotice.owedCallTimes before.last_now))
      before.ip book after.ip last ∧
      NativeNoticeBookRun before.last_now (NativeIpNotice.KeepsBook before.last_now) records
        before.ip book after.ip last ∧ last.At after.ip.host := by
  obtain ⟨last, replay, there⟩ := lower.fold_book
    (At := fun (b : IpOwedBook) s => b.At s.host)
    (step := NativeIpNotice.KeepsBook before.last_now) (fun calls reached => keep_notice_book calls reached) here
  exact ⟨last, replay.owedCalls, replay, there⟩

#print axioms NativeDrainNotices.owed_calls
#print axioms NativeStackPullLower.owed_calls

end StackGlue.Poll
