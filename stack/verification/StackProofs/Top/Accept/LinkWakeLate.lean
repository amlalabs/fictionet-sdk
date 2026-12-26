import StackProofs.Top.Accept.LinkLate
import StackProofs.Top.Accept.NoAnycast
import StackProofs.Top.Accept.StartsWithTicks
import StackProofs.Top.Glue.PollWakeLinkLate

/-! # Link asks to be woken for what the text calls late

`link_wake_late`: when a timer of Neighbor Discovery is late at `t` by the records (`NdLate`, no frame refused), Link's
wake is at `t` or before. This is what `WakesFor.late` asks of Link. The records leave out the ticks Link's log starts
with. The theorem assumes Link was never told of a deferral. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Rfc LinkLayerForm

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

variable {p : PublicProfile} {n : Nat} {clock : U64}

/-- The records have Link's events since the start as `linkForm` reads them, and the rules allow them after its first
ticks. -/
theorem link_log_read {state : p.State} {m : PublicModel p} (reached : PublicReached p state m) :
    (m.linkLog.drop n).map linkEventOf = (m.linkLog.drop n).map .of ∧
      (linkConfigRfc m.base.linkCfg).Allowed (m.linkLog.take n ++ m.linkLog.drop n) := by
  obtain ⟨_, -, held⟩ := reached.link_log_held
  have kept := configured_kept held
  exact ⟨linkEventOf_eq fun e there =>
    bySetters_of_kept kept (noAddressCall_of_linked reached.crossed.lower.linked) e (List.mem_of_mem_drop there),
    (List.take_append_drop n m.linkLog).symm ▸ kept.allowed⟩

open Classical in
/-- What the records call late is overdue by the log of the model. -/
theorem link_late_not_ahead {state : p.State} {m : PublicModel p} (reached : PublicReached p state m)
    (starts : StartsWithTicks n clock m) {s : Settings} (settings : s.link = m.base.linkCfg)
    {log : List LinkEvent} (logs : log = (m.linkLog.drop n).map linkEventOf) {q : LinkHost}
    (runs : Runs (· = LinkHost.first s.link) (LinkStep s.link) log q) {noRoom : Prop} {t : Nat} (late : NdLate s noRoom q t)
    {read : (Nat → Option Bool) → Nat → Option Bool} (reads : ∀ off, read off = if noRoom then off else fun _ => none) :
    ¬ AheadBy read m.base.linkCfg m.linkLog (t + 1) := by
  intro ahead
  obtain ⟨same, allowed⟩ := link_log_read (n := n) reached
  rw [logs, same] at runs
  rw [← List.take_append_drop n m.linkLog, ← settings] at ahead
  rw [← settings] at allowed
  obtain ⟨_, ran, -⟩ := ticks_left_out starts.ticks (settings ▸ starts.late) allowed.choose_spec
  exact late.not_ahead reads ⟨_, ran⟩ runs (ahead.left_out starts.ticks (settings ▸ starts.late) allowed)

theorem link_wake_late {state : p.State} {m : PublicModel p} (reached : PublicReached p state m)
    (starts : StartsWithTicks n clock m) (sets : ∀ e ∈ m.linkLog, SetsNoAnycast e)
    (never : state.ifaceState.stack.link.deferred = .Never) {s : Settings} (settings : s.link = m.base.linkCfg)
    {log : List LinkEvent} (logs : log = (m.linkLog.drop n).map linkEventOf) :
    ∃ w, StackHeadlineJoin.linkTakes.LayerInst.wake state.ifaceState.stack.link = ok w ∧
      ∀ q, Runs (· = LinkHost.first s.link) (LinkStep s.link) log q → ∀ t, NdLate s False q t →
        w.val ≠ U64.max ∧ w.val ≤ t := by
  obtain ⟨w, run, wakes⟩ := reached.link_wake_late (no_anycast_of_reached reached sets) (by rw [never]; rfl)
  exact ⟨w, run, fun q runs t late => wakes t fun ahead =>
    link_late_not_ahead reached starts settings logs runs late (fun _ => (ite_eq_right id).symm) (ahead _)⟩

#print axioms link_wake_late

end StackAcceptJoin
