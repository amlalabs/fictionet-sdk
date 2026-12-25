import StackProofs.Effect.Stack.SyncLinkDue
import StackProofs.Top.Glue.PollNativeStackPullNotices
import StackProofs.Effect.Tx.LinkIpChain
import LinkLayer.Effect.Pull

/-! Carry a book through precisely the IP calls selected by a native Link drain. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackDriven.Prepare (ipTakes)
open StackEffect (DrainLink DrainRun StackIp linkPull takeResolutionFailure)
open StackEffect.Tx (linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {U Book : Type}

/-- The two actual IP calls made for one Link notice. -/
structure NativeIpNotice.Calls (clock : U64) (notice : NativeIpNotice R MB) : Prop where
  arrive : (ipTakes R MB).arrive notice.before clock notice.record = ok (.Done, notice.delivered)
  takeFailed6 : (ipTakes R MB).LayerInst.take_failed_v6 notice.delivered =
    ok (notice.failure, notice.after)
  upNotice : LinkEffect.UpNotice notice.record

private theorem native_notice_calls {clock : U64} {notice : NativeIpNotice R MB}
    {link next : DrainLink} (pulled : linkPull link clock = ok (.Up notice.record, next))
    (taken : deliver_link_up_notice notice.before clock notice.record = ok (true, notice.delivered))
    (read : takeResolutionFailure notice.delivered = ok (notice.failure, notice.after)) :
    notice.Calls clock := by
  unfold deliver_link_up_notice at taken
  obtain ⟨⟨answer, ip⟩, arrived, taken⟩ := Library.bind_ok_inv taken
  cases answer <;> simp only [uncurry_apply_pair] at taken
  · have same := (Library.ok_pair_inj taken).2
    cases same
    exact ⟨arrived, read, LinkEffect.pull_up_notice linkMem link clock pulled⟩
  all_goals exact False.elim (Bool.noConfusion (Library.ok_pair_inj taken).1)

/-- Read the exact two IP calls at a selected notice position. -/
theorem NativeDrainNotices.calls_at {upperInst : Upper U} {clock : U64}
    {link : DrainLink} {ip : StackIp R MB} {upper : U} {out : DrainLink × StackIp R MB × U}
    {run : DrainRun upperInst clock link ip upper out} {records : List (NativeIpNotice R MB)}
    (ordered : NativeDrainNotices upperInst clock run records)
    {i : Nat} {notice : NativeIpNotice R MB} (selected : records[i]? = some notice) :
    notice.Calls clock := by
  induction ordered generalizing i with
  | stop => simp at selected
  | taken _ _ _ ih => exact ih selected
  | up pulled taken read _ _ _ ih =>
    cases i with
    | zero =>
      have same := Option.some.inj selected
      cases same
      exact native_notice_calls pulled taken read
    | succ _ =>
      exact ih (by simpa only [List.getElem?_cons_succ] using selected)

/-- The book acquired after each notice is the input book of the next notice,
and both endpoints are indexed by their actual native IP states. -/
inductive NativeNoticeBookRun (clock : U64)
    (step : NativeIpNotice R MB → Book → Book → Prop) :
    List (NativeIpNotice R MB) → StackIp R MB → Book → StackIp R MB → Book → Prop
  | done (ip : StackIp R MB) (book : Book) : NativeNoticeBookRun clock step [] ip book ip book
  | notice {notice : NativeIpNotice R MB} {rest : List (NativeIpNotice R MB)}
      {ip : StackIp R MB} {book middle last : Book} (calls : notice.Calls clock)
      (moved : step notice book middle)
      (remainder : NativeNoticeBookRun clock step rest notice.after middle ip last) :
      NativeNoticeBookRun clock step (notice :: rest) notice.before book ip last

/-- Fold the exact notice list of the run. Link-only progress has no IP call
and leaves the book unchanged. -/
theorem NativeDrainNotices.fold_book {upperInst : Upper U} {clock : U64}
    {link : DrainLink} {ip : StackIp R MB} {upper : U} {out : DrainLink × StackIp R MB × U}
    {run : DrainRun upperInst clock link ip upper out} {records : List (NativeIpNotice R MB)}
    (ordered : NativeDrainNotices upperInst clock run records)
    {At : Book → StackIp R MB → Prop} {step : NativeIpNotice R MB → Book → Book → Prop}
    (advance : ∀ {notice book}, notice.Calls clock → At book notice.before →
      ∃ next, step notice book next ∧ At next notice.after)
    {book : Book} (here : At book ip) :
    ∃ last, NativeNoticeBookRun clock step records ip book out.2.1 last ∧ At last out.2.1 := by
  induction ordered generalizing book with
  | stop => exact ⟨book, .done _ _, here⟩
  | taken _ _ _ ih => exact ih here
  | up pulled took read _ _ _ ih =>
    have calls := native_notice_calls (notice := ⟨_, _, _, _, _⟩) pulled took read
    obtain ⟨next, moved, there⟩ := advance calls here
    obtain ⟨last, rest, reached⟩ := ih there
    exact ⟨last, .notice calls moved rest, reached⟩

/-- Carry the book to the IP in the returned stack, including the skip
branch and the deadline write performed after a drain. -/
theorem NativeStackPullLower.fold_book {upperInst : Upper U}
    {before after : Stack R MB} {upper ready : U} {linked : Bool}
    {records : List (NativeIpNotice R MB)}
    (lower : NativeStackPullLower upperInst before upper linked after ready records)
    {At : Book → StackIp R MB → Prop} {step : NativeIpNotice R MB → Book → Book → Prop}
    (advance : ∀ {notice book}, notice.Calls before.last_now → At book notice.before →
      ∃ next, step notice book next ∧ At next notice.after)
    {book : Book} (here : At book before.ip) :
    ∃ last, NativeNoticeBookRun before.last_now step records before.ip book after.ip last ∧
      At last after.ip := by
  cases lower with
  | skipped => exact ⟨book, .done _ _, here⟩
  | drained _ ordered sync =>
    have reached := ordered.fold_book advance here
    rw [StackEffect.sync_link_due_eq] at sync
    split at sync <;> cases Library.ok_inj sync <;> exact reached

#print axioms NativeDrainNotices.calls_at
#print axioms NativeDrainNotices.fold_book
#print axioms NativeStackPullLower.fold_book

end StackGlue.Poll
