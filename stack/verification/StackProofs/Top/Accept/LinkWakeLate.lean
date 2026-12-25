import StackProofs.Acceptance.LinkLate
import StackProofs.Top.Accept.NoAnycast
import StackProofs.Top.Accept.StartsWithTicks
import StackProofs.Top.Glue.PollWakeLinkLate

/-! # Link asks to be woken for what the text calls late

`link_wake_late`: when a timer of Neighbor Discovery is late at `t` by the records (`NdLate`, no frame refused), Link's
wake is at `t` or before. This is what `WakesFor.late` asks of Link. The records leave out the ticks Link's log starts
with. That Link was never told of a deferral is `PublicTrace.never_deferred`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Rfc LinkLayerForm

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

variable {p : PublicProfile} {n : Nat} {clock : U64}

theorem link_wake_late {state : p.State} {m : PublicModel p} (reached : PublicReached p state m)
    (starts : StartsWithTicks n clock m) (sets : ∀ e ∈ m.linkLog, SetsNoAnycast e)
    (never : state.ifaceState.stack.link.deferred = .Never) {s : Settings} (settings : s.link = m.base.linkCfg)
    {log : List LinkEvent} (logs : log = (m.linkLog.drop n).map linkEventOf) :
    ∃ w, StackHeadlineJoin.linkTakes.LayerInst.wake state.ifaceState.stack.link = ok w ∧
      ∀ q, Runs (· = LinkHost.first s.link) (LinkStep s.link) log q → ∀ t, NdLate s False q t →
        w.val ≠ U64.max ∧ w.val ≤ t := by
  obtain ⟨w, run, wakes⟩ := reached.link_wake_late (no_anycast_of_reached reached sets) (by rw [never]; rfl)
  refine ⟨w, run, fun q runs t late => wakes t fun ahead => ?_⟩
  obtain ⟨_, -, held⟩ := reached.link_log_held
  have kept := configured_kept held
  have setters : BySetters (m.linkLog.drop n) := fun e there =>
    bySetters_of_kept kept (noAddressCall_of_linked reached.crossed.lower.linked) e (List.mem_of_mem_drop there)
  rw [logs, linkEventOf_eq setters] at runs
  rw [← List.take_append_drop n m.linkLog, ← settings] at ahead kept
  obtain ⟨_, ran, -⟩ := ticks_left_out starts.ticks (settings ▸ starts.late) kept.allowed.choose_spec
  exact late.not_ahead ⟨_, ran⟩ runs (ahead.left_out starts.ticks (settings ▸ starts.late) kept.allowed)

#print axioms link_wake_late

end StackAcceptJoin
