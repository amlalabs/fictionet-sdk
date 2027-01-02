import StackProofs.Top.Glue.PollPublicPollJoinLaws
import StackProofs.Top.Glue.PollReturnsCopied
import StackProofs.Top.Glue.PollReturnsPulled

/-! # What begins every poll returns

The clock step and the configuration an interface owes, then the pull. `RoutesReturn` is the configure an interface owes; it is
proved beside `configure`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {m : PublicModel p}

/-- The configure an interface owes returns from every reached state. -/
def RoutesReturn (p : PublicProfile) : Prop := ∀ {state : p.State} {m : PublicModel p},
  PublicReached p state m → ∃ next, iface.InterfaceOf.routes_due p.link.mem p.ip.mem state.ifaceState = ok next

/-- Both steps before the first pull of a poll, and the state they leave is reached. The clock
step moves the interface's clock and the TCP table's. -/
theorem PublicReached.poll_enters (reached : PublicReached p before m) (routes : RoutesReturn p)
    (timestamp : fictionet_core.Time) : ∃ eff timed ready next,
      iface.InterfaceOf.advance_time p.link.mem p.ip.mem before.ifaceState timestamp = ok (eff, timed) ∧
      (if timed.changed then iface.InterfaceOf.routes_due p.link.mem p.ip.mem timed else ok timed) = ok ready ∧
      PublicReached p ((before.withIface ready).withSockets (clockedSockets before.sockets timed.stack.last_now timed.clockMicros)) next ∧ next.base = m.base := by
  obtain ⟨eff, timed, clock, _⟩ := advance_time_related before.ifaceState timestamp
    before.sockets (control := ⟨.First, .First, .First, .Nothing, .Nothing⟩) rfl
  obtain ⟨_, _, follows, _, _, _, _, _, _, _, _, there, _⟩ := public_clock_law p clock _ reached
  by_cases changed : timed.changed = true
  · obtain ⟨ready, run⟩ := routes there
    obtain ⟨_, _, after, _, _, _, _, _, _, _, _, last, _⟩ := public_routes_law p
      (before := (before.withIface timed).withSockets
          (clockedSockets before.sockets timed.stack.last_now timed.clockMicros))
      changed run _ there
    exact ⟨eff, timed, ready, _, clock, by rw [ite_eq_left changed]; exact run, last, after.base.trans follows.base⟩
  · exact ⟨eff, timed, timed, _, clock, by rw [ite_eq_right changed], there, follows.base⟩

/-- The pull of every layer and the copy of IP's addresses after it. `pulls` is the upper layer's own pull. -/
theorem PublicReached.maintenance_now_returns (reached : PublicReached p before m) {U : Type} {upper : Upper U}
    {K : U → Prop} (above : UpperTold upper K) (pulls : ∀ {u} (now : U64), K u → ∃ u', upper.pull u now = ok u' ∧ K u')
    {u : U} (told : K u) : ∃ changed after u',
      Stack.poll_maintenance_now p.link.mem p.ip.mem upper before.ifaceState.stack u = ok (changed, after, u') ∧ K u' := by
  obtain ⟨drained, u₁, drains, keep₁⟩ : ∃ drained u₁, (if (before.ifaceState.stack.link.owed_up_len > 0#usize) ||
      (before.ifaceState.stack.last_now >= before.ifaceState.stack.link_due) then
        Stack.drain_link_up p.link.mem p.ip.mem upper before.ifaceState.stack u else ok (before.ifaceState.stack, u)) = ok (drained, u₁) ∧
      K u₁ := by
    split
    · exact PublicPollAt.notices_return reached above told
    · exact ⟨_, _, rfl, told⟩
  obtain ⟨u₂, pull, keep₂⟩ := pulls drained.last_now keep₁
  obtain ⟨changed, after, sync⟩ := stack_sync6_returns drained
  refine ⟨changed, after, u₂, ?_, keep₂⟩
  unfold Stack.poll_maintenance_now Stack.pull
  simp only [drains, pull, sync, Std.bind_ok, uncurry_apply_pair]

#print axioms PublicReached.poll_enters

end StackGlue.Poll
