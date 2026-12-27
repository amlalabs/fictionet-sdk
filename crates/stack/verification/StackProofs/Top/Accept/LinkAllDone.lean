import LinkLayer.Top.TimersRest
import StackProofs.Top.Accept.AllDoneWake
import StackProofs.Top.Accept.LinkStand
import StackProofs.Top.Accept.WakesForLink

/-! # Link has nothing due after a call that left its timers at rest

`link_allDone`: `AllDone` of the whole-stack statement for Link, under a form the text asks, for a call on the clock
after which no timer of Link is due (`TimersRest`). The next millisecond is then no deadline of Link's log
(`link_not_due`), so it is none of the record. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls LinkLayerForm

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

variable {p : PublicProfile} {state : p.State} {m : PublicModel p}

/-- With no timer of Link due, nothing of the model's log is overdue at the next time. On an Ethernet with IPv6 the log's
last event is not later than the stack's clock. The other media have no deadline at all, so there `t` may be the time of a
later event. -/
theorem link_ahead (reached : PublicReached p state m) (none_ : NoAnycast m.linkLog)
    (rests : TimersRest state.ifaceState.stack.link state.ifaceState.stack.last_now) {t : Nat}
    (from_ : state.ifaceState.stack.last_now.val ≤ t)
    (until_ : t ≤ max state.ifaceState.stack.last_now.val (m.base.link.r₁.latest m.linkLog)) :
    Ahead m.base.linkCfg m.linkLog (t + 1) := by
  obtain ⟨linkDue, linkClock, ipClock⟩ := reached.lower.ready
  obtain ⟨now, staged⟩ := reached.lower.lower.staged ⟨linkDue, linkClock, ipClock⟩ reached.lower.maxTime
  have early := staged.targetTime
  rw [(callNow_eq_of_le_max_instant_ms reached.lower.maxTime).2] at early
  have behind := m.base.linkClock.clock_le staged.link
  have held := m.base.link_log_at staged.link
  rw [m.base.linkRfc] at until_
  generalize m.base.medium = medium at held
  unfold configuredLinkLogRelForMedium at held
  split at held
  · exact held.1.ahead
  · split at held
    · have last := linkConfigRuns_latest held.1.choose_spec.runs held.1.choose_spec.inv
      dsimp only at last
      obtain rfl : t = state.ifaceState.stack.last_now.val := by omega
      exact held.1.ahead_of_rests none_ behind early
        (rests.any_limit (limit := state.ifaceState.stack.link.receive_limit))
    · exact held.1.ahead

/-- So the next time is no deadline of it. -/
theorem link_not_due (reached : PublicReached p state m) (none_ : NoAnycast m.linkLog)
    (rests : TimersRest state.ifaceState.stack.link state.ifaceState.stack.last_now) {t : Nat}
    (from_ : state.ifaceState.stack.last_now.val ≤ t)
    (until_ : t ≤ max state.ifaceState.stack.last_now.val (m.base.link.r₁.latest m.linkLog)) :
    ¬ Deadline m.base.link.r₁ m.linkLog (t + 1) := by
  obtain ⟨linkDue, linkClock, ipClock⟩ := reached.lower.ready
  obtain ⟨now, staged⟩ := reached.lower.lower.staged ⟨linkDue, linkClock, ipClock⟩ reached.lower.maxTime
  have ahead := link_ahead reached none_ rests from_ until_
  rw [m.base.linkRfc]
  obtain ⟨_, runs, settled⟩ := configured_settled (m.base.link_log_at staged.link) (t := t + 1) (by
    have early := staged.targetTime
    rw [(callNow_eq_of_le_max_instant_ms reached.lower.maxTime).2] at early
    dsimp only; omega)
  exact fun due => due.2 (ahead.not_missed runs settled due.1)

/-- What was due at the time of a call on the clock is done, for either form the text asks of Link. -/
theorem link_allDone {n : Nat} {s : Settings} {W : Type}
    {duties : Machines.Rfc LinkEvent _root_.Link.Calls.Below _root_.Link.Calls.Up W _root_.Link.Calls.Down}
    (of_ : Duties s.link duties) (reached : PublicReached p state m) (none_ : NoAnycast m.linkLog)
    (rests : TimersRest state.ifaceState.stack.link state.ifaceState.stack.last_now)
    (settings : s.link = m.base.linkCfg) {log more : List LinkEvent}
    (logs : log ++ more = (m.linkLog.drop n).map linkEventOf) {now : Nat}
    (time : state.ifaceState.stack.last_now.val = now) (onClock : OnClock duties log more now)
    (same : ∀ t, Deadline duties (log ++ more) t → Deadline m.base.link.r₁ m.linkLog t) :
    AllDone duties log more now := by
  have within := link_latest_of_model reached settings logs of_
  rw [latest_append] at within
  exact allDone_of_no_deadline onClock fun due =>
    link_not_due reached none_ rests (by omega) (by omega) (same _ due)

#print axioms link_not_due
#print axioms link_allDone

end StackAcceptJoin
