import StackProofs.Acceptance.WholeStack
import StackProofs.Top.Glue.PollWakeInTime

/-! # `AllDone` of the whole-stack statement from a wake past the call's time: joins that wait

NOT a proved clause. `PollDoes.link`, `PollDoes.ip` and `PollDoes.tcp` ask `AllDone` of a poll that
sends. `allDone_of_wake` gives it for any layer from two facts about the call:

* `OnClock` for the call (the text's `CallShows.link`, `.ip`, `.tcp`): its events are at the call's
  time and miss no deadline at it;
* the layer's wake after the call comes before every deadline of the log (`WakeBefore`, each layer's
  own fact) and is later than the call's time.

Time may then pass to the next millisecond (`OnTimeAt.wait`). Nothing of a layer's rules is read.

`tcp_allDone_of_wake` says it of TCP at a reached state, where `WakeBefore` is
`PublicReached.tcp_wake_before`. Both of its premises about the poll are still owed: `OnClock` for the
TCP events of a poll, and that TCP's wake is past the poll's time when the poll ends. The second does
not hold of every poll: one whose last TCP call is a prepare that answered no segment, after a segment
went in the same turn, ends with `AllDone` by that prepare's own clause and not by the wake. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

/-- A call on the clock whose layer then wakes after the call's time, and before every deadline of
its log, left nothing due at that time. -/
theorem allDone_of_wake {E B U W D : Type} {rules : Machines.Rfc E B U W D} {log more : List E} {now : Nat}
    {wake : U64} (onClock : OnClock rules log more now) (before : WakeBefore rules (log ++ more) wake)
    (later : max now (rules.latest log) < wake.val) : AllDone rules log more now := by
  intro can
  have held : OnTimeAt rules log (max now (rules.latest log)) := ⟨Nat.le_max_right _ _, can⟩
  exact (OnTimeAt.wait before (held.step onClock.«at» onClock.onTime) (Nat.le_succ _) later).2

/-- A call on the clock left nothing due at its time when the next millisecond is no deadline of the log. -/
theorem allDone_of_no_deadline {E B U W D : Type} {rules : Machines.Rfc E B U W D} {log more : List E} {now : Nat}
    (onClock : OnClock rules log more now)
    (none_ : ¬ Deadline rules (log ++ more) (max now (rules.latest log) + 1)) : AllDone rules log more now := by
  intro can
  have held : OnTimeAt rules log (max now (rules.latest log)) := ⟨Nat.le_max_right _ _, can⟩
  obtain ⟨last, still⟩ := held.step onClock.«at» onClock.onTime
  by_contra missed
  exact none_ ⟨still.mono last, missed⟩

variable {p : PublicProfile}

/-- TCP after a call on the clock that left its wake past the call's time. -/
theorem tcp_allDone_of_wake (o : Offsets) {s : Settings} {state : p.State} {next : PublicModel p}
    (there : PublicReached p state next)
    (settings : tcpRules o s = TcpLayerTopJoin.openResolutionFormWithSettle next.base.tcpCfg next.base.mtu
      next.base.tcpKey next.base.cookieKey)
    {log more : List TcpLayerTopJoin.TcpSettleEv} (logs : log ++ more = next.tcpLog) {now : Nat}
    (onClock : OnClock (tcpRules o s) log more now)
    (later : ∀ wake, tcpHostWake p.tcp state.sockets = ok wake → max now ((tcpRules o s).latest log) < wake.val) :
    AllDone (tcpRules o s) log more now := by
  obtain ⟨wake, run, before⟩ := there.tcp_wake_before
  rw [← settings, ← logs] at before
  exact allDone_of_wake onClock before (later wake run)

#print axioms allDone_of_wake
#print axioms allDone_of_no_deadline
#print axioms tcp_allDone_of_wake

end StackAcceptJoin
