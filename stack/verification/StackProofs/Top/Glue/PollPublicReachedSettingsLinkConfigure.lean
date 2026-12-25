import StackProofs.Top.Glue.PollConfigureLinkReplay
import StackProofs.Top.Glue.PollEntryNativeConfigureStages
import StackProofs.Top.Glue.PollRankLowerIp
import FictionetStack
import LinkLayer.Top.Constants
import StackProofs.Effect.SetLoopback
import StackProofs.Effect.Stack.New

/-! # A new interface, a configuration and the clock are sequences of link calls -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open LinkLayerState LinkLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

variable {R MB : Usize}

/-- `Stack.configure`, accepted or refused. -/
private theorem stack_configure_keeps {before after : Stack R MB} {addrs4 n4 addrs6 n6 routing applied}
    (ran : Stack.configure before addrs4 n4 addrs6 n6 routing = ok (applied, after))
    (ready : LinkCalled 4#usize False before.link) : LinkCalled 4#usize False after.link := by
  cases applied with
  | false => rw [(stack_configure_native_refused ran).1]; exact ready
  | true => exact stack_configure_linkCalled ran ready

theorem iface_configure_linkCalled {before after : iface.InterfaceOf R MB} {addressing applied}
    (ran : iface.InterfaceOf.configure before addressing = ok (applied, after))
    (ready : LinkCalled 4#usize False before.stack.link) : LinkCalled 4#usize False after.stack.link := by
  unfold iface.InterfaceOf.configure at ran
  obtain ⟨⟨done, _⟩, configured, ran⟩ := Library.bind_ok_inv ran
  have kept := stack_configure_keeps configured ready
  cases done <;> (cases (Library.ok_pair_inj ran).2; exact kept)

/-- The route changes a poll applies first. -/
theorem routes_due_linkCalled {before after : iface.InterfaceOf R MB}
    (ran : (if before.changed then iface.InterfaceOf.routes_due before else ok before) = ok after)
    (ready : LinkCalled 4#usize False before.stack.link) : LinkCalled 4#usize False after.stack.link := by
  split at ran
  · unfold iface.InterfaceOf.routes_due at ran
    obtain ⟨⟨_, _⟩, configured, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    exact stack_configure_keeps configured ready
  · cases Library.ok_inj ran; exact ready

/-- The stack's clock moves and nothing of the link does. -/
theorem advance_time_link {before after : iface.InterfaceOf R MB} {timestamp now}
    (ran : iface.InterfaceOf.advance_time before timestamp = ok (now, after)) :
    after.stack.link = before.stack.link := by
  unfold iface.InterfaceOf.advance_time at ran
  pop ran; pop ran
  split at ran
  · cases (Library.ok_pair_inj ran).2; rfl
  · pop ran; pop ran
    obtain ⟨_, clock, ran⟩ := Library.bind_ok_inv ran
    pop ran
    cases (Library.ok_pair_inj ran).2
    split at clock
    · obtain ⟨⟨_, _⟩, advanced, clock⟩ := Library.bind_ok_inv clock
      cases Library.ok_inj clock
      unfold Stack.advance_clock at advanced
      pop advanced
      cases (Library.ok_pair_inj advanced).2
      rfl
    · cases Library.ok_inj clock; rfl

/-- Calls lead to the link of a new interface. -/
theorem iface_new_linkCalled {D : Type} {driver : device.Device D} {address sources ports ipv4Ids}
    {dev dev' : D} {now : time.Instant} {made : iface.InterfaceOf R MB}
    (ran : iface.InterfaceOf.new R MB driver address sources ports ipv4Ids dev now = ok (some made, dev')) :
    LinkCalled 4#usize False made.stack.link := by
  unfold iface.InterfaceOf.new at ran
  pop ran
  obtain ⟨⟨_, _, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  pop ran; pop ran; pop ran
  obtain ⟨o, stacked, ran⟩ := Library.bind_ok_inv ran
  cases o with
  | none => cases (Library.ok_pair_inj ran).1
  | some stack =>
    obtain ⟨looped, loopback, ran⟩ := Library.bind_ok_inv ran
    pop ran; pop ran
    cases (Library.ok_pair_inj ran).1
    rw [StackEffect.set_loopback_eq, ok.injEq] at loopback
    subst loopback
    change LinkCalled 4#usize False stack.link
    rw [StackEffect.new_eq] at stacked
    pop stacked; pop stacked
    split at stacked
    · cases Library.ok_inj stacked
    · pop stacked
      obtain ⟨o, linked, stacked⟩ := Library.bind_ok_inv stacked
      cases o with
      | none => cases Library.ok_inj stacked
      | some link =>
        obtain ⟨o, _, stacked⟩ := Library.bind_ok_inv stacked
        cases o with
        | none => cases Library.ok_inj stacked
        | some _ =>
          obtain ⟨link1, advanced, stacked⟩ := Library.bind_ok_inv stacked
          obtain ⟨⟨_, _⟩, configured, stacked⟩ := Library.bind_ok_inv stacked
          cases Library.ok_inj stacked
          refine stack_configure_keeps configured ?_
          change LinkCalled 4#usize False link1
          unfold link_layer at linked
          pop linked
          exact (LinkCalled.new linked LinkConstants.default_addresses).advance advanced

#print axioms iface_configure_linkCalled
#print axioms advance_time_link
#print axioms iface_new_linkCalled

end StackGlue.Poll
