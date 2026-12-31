import StackProofs.Effect.Iface.New
import StackProofs.Top.Glue.PollConfigureLinkReplay
import StackProofs.Top.Glue.PollLinkKeeps
import StackProofs.Top.Glue.PollEntryNativeConfigureStages
import StackProofs.Top.Glue.PollRankLowerIp
import FictionetStack
import StackProofs.Effect.SetLoopback
import StackProofs.Effect.Stack.LinkLayer
import StackProofs.Effect.Stack.New
import StackProofs.Effect.Iface.RoutesDue

/-! # A new interface, a configuration and the clock are sequences of link calls -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open _root_.Ip.Calls (IpMemory)
open LinkLayerState LinkLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

variable {im : IpMemory} {ipArenas : im.Arenas} {packetBytes : Usize} {P : lm.State → Prop}

/-- `Stack.configure`, accepted or refused. -/
private theorem stack_configure_keeps (K : LinkKeepsAll P) {before after : stackOn! lm im} {addrs4 n4 addrs6 n6 routing applied}
    (ran : Stack.configure lm.mem im.mem before addrs4 n4 addrs6 n6 routing = ok (applied, after))
    (ready : P before.link) : P after.link := by
  cases applied with
  | false => rw [(stack_configure_native_refused ran).1]; exact ready
  | true => exact K.stack_configure ran ready

theorem iface_configure_keeps_link (K : LinkKeepsAll P) {before after : ifaceOn! lm im} {addressing applied}
    (ran : iface.InterfaceOf.configure lm.mem im.mem before addressing = ok (applied, after))
    (ready : P before.stack.link) : P after.stack.link := by
  unfold iface.InterfaceOf.configure at ran
  obtain ⟨⟨done, _⟩, configured, ran⟩ := Library.bind_ok_inv ran
  have kept := stack_configure_keeps K configured ready
  cases done <;> (cases (Library.ok_pair_inj ran).2; exact kept)

/-- The route changes a poll applies first. -/
theorem routes_due_keeps_link (K : LinkKeepsAll P) {before after : ifaceOn! lm im}
    (ran : (if before.changed then iface.InterfaceOf.routes_due lm.mem im.mem before else ok before) = ok after)
    (ready : P before.stack.link) : P after.stack.link := by
  split at ran
  · rw [StackEffect.routes_due_eq] at ran
    obtain ⟨⟨_, _⟩, configured, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    exact stack_configure_keeps K configured ready
  · cases Library.ok_inj ran; exact ready

/-- The stack's clock moves and nothing of the link does. -/
theorem advance_time_link {before after : ifaceOn! lm im} {timestamp now}
    (ran : iface.InterfaceOf.advance_time lm.mem im.mem before timestamp = ok (now, after)) :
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

/-- What every new link has and the settings keep, the link of a new interface has. -/
theorem iface_new_keeps_link (K : LinkKeepsAll P)
    (new : ∀ {neighbours neighbours6 medium address sources deviceMtu s}, Link.new lm.mem { memory.Config.DEFAULT with neighbours, neighbours6 }
      arenas medium address sources deviceMtu = ok (some s) → P s) {D : Type} {driver : device.Device D} {address sources ports ipv4Ids}
    {dev dev' : D} {now : time.Instant} {made : ifaceOn! lm im}
    (ran : iface.InterfaceOf.new lm.mem im.mem driver arenas ipArenas address sources ports ipv4Ids packetBytes dev now = ok (some made, dev')) :
    P made.stack.link := by
  obtain ⟨_, _, _, _, _, _, stack, _, _, _, _, _, _, stacked, loopback, _, rfl, _⟩ :=
    StackEffect.iface_new_some_iff.mp ran
  rw [StackEffect.set_loopback_eq, ok.injEq] at loopback
  subst loopback
  change P stack.link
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
        obtain ⟨⟨_, _⟩, configured, stacked⟩ := Library.bind_ok_inv stacked
        obtain ⟨_, advanced, stacked⟩ := Library.bind_ok_inv stacked
        cases Library.ok_inj stacked
        rw [StackEffect.link_layer_eq] at linked
        exact K.advance (stack_configure_keeps K configured (new linked)) advanced

#print axioms iface_configure_keeps_link
#print axioms advance_time_link
#print axioms iface_new_keeps_link

end StackGlue.Poll
