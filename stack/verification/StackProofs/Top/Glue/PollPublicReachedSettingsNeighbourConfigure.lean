import StackProofs.Effect.Stack.LinkLayer
import StackProofs.Top.Glue.PollPublicReachedSettingsNeighbourKeep
import StackProofs.Top.Glue.PollEntryNativeConfigureStages
import StackProofs.Top.Glue.PollRankLowerIp
import FictionetStack
import StackProofs.Effect.SetLoopback

/-! # A configuration and the clock keep the ARP table ready

A configuration changes the link's own addresses, which leaves the table, and
its broadcast addresses, which empties the rows under them. A new interface has
no row in use. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open LinkLayerState LinkLayerArp LinkEffect

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

variable {R MB : Usize}

private theorem clear_keeps : ∀ (link : ArrayLink) t, Stack.configure_loop0 link = ok t →
    ArpCacheUnchanged link (unpackConfigureClearV4 t) := by
  apply Stack.configure_loop0.fixpoint_induct
    (motive := fun loop => ∀ (link : ArrayLink) t, loop link = ok t →
      ArpCacheUnchanged link (unpackConfigureClearV4 t))
  · exact Loop.answers_admissible1 _
  · intro loop ih link t run
    dsimp only at run
    split at run
    · pop run
      obtain ⟨_, withdrawn, run⟩ := Library.bind_ok_inv run
      exact (address4_arp_unchanged withdrawn).trans (ih _ _ run)
    · cases Library.ok_inj run; exact .refl _

private theorem install4_keeps (addrs : Std.Array fictionet_layer_ip.Cidr4 8#usize) (count : Usize) :
    ∀ host (link : ArrayLink) broadcasts n i t,
      Stack.configure_loop1 (R := R) (MB := MB) addrs count host link broadcasts n i = ok t →
      ArpCacheUnchanged link t.2.1 := by
  apply Stack.configure_loop1.fixpoint_induct (R := R) (MB := MB) addrs count
    (motive := fun loop => ∀ host (link : ArrayLink) broadcasts n i t, loop host link broadcasts n i = ok t →
      ArpCacheUnchanged link t.2.1)
  · exact Loop.answers_admissible5 _
  · intro loop ih host link broadcasts n i t run
    dsimp only at run
    split at run
    · pop run
      obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      obtain ⟨⟨_, _, _, _⟩, _, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      obtain ⟨_, installed, run⟩ := Library.bind_ok_inv run
      pop run
      exact (address4_arp_unchanged installed).trans (ih _ _ _ _ _ _ run)
    · cases Library.ok_inj run; exact .refl _

private theorem withdraw6_keeps (addrs : Std.Array fictionet_layer_ip.Cidr6 8#usize) (now : U64) (count : Usize) :
    ∀ (link : ArrayLink) at_ t, Stack.configure_loop2 addrs now count link at_ = ok t →
      ArpCacheUnchanged link (unpackConfigureWithdrawals t) := by
  apply Stack.configure_loop2.fixpoint_induct addrs now count
    (motive := fun loop => ∀ (link : ArrayLink) at_ t, loop link at_ = ok t →
      ArpCacheUnchanged link (unpackConfigureWithdrawals t))
  · exact Loop.answers_admissible2 _
  · intro loop ih link at_ t run
    dsimp only at run
    split at run
    · pop run; pop run
      split at run
      · pop run; exact ih _ _ _ run
      · obtain ⟨_, withdrawn, run⟩ := Library.bind_ok_inv run
        exact (request_arp_unchanged withdrawn).trans (ih _ _ _ run)
    · cases Library.ok_inj run; exact .refl _

private theorem install6_keeps (addrs : Std.Array fictionet_layer_ip.Cidr6 8#usize) (now : U64) (count : Usize) :
    ∀ (link : ArrayLink) j out, Stack.configure_loop3 addrs now count link j = ok out →
      ArpCacheUnchanged link out := by
  apply Stack.configure_loop3.fixpoint_induct addrs now count
    (motive := fun loop => ∀ (link : ArrayLink) j out, loop link j = ok out → ArpCacheUnchanged link out)
  · exact Loop.answers_admissible2 _
  · intro loop ih link j out run
    dsimp only at run
    split at run
    · pop run; pop run
      obtain ⟨_, installed, run⟩ := Library.bind_ok_inv run
      pop run
      split at installed
      · exact (request_arp_unchanged installed).trans (ih _ _ _ run)
      · cases Library.ok_inj installed; exact ih _ _ _ run
    · cases Library.ok_inj run; exact .refl _

/-- `Stack.configure`, accepted or refused. -/
theorem stack_configure_neighbour {before after : Stack R MB} {addrs4 n4 addrs6 n6 routing applied}
    (ran : Stack.configure before addrs4 n4 addrs6 n6 routing = ok (applied, after))
    (ready : NeighbourTableReady before.link) : NeighbourTableReady after.link := by
  cases applied with
  | false => rw [stack_configure_native_refused ran]; exact ready
  | true =>
    obtain ⟨stages⟩ := Stack_configure_native_stages ran
    rw [stages.returned_layers.1]
    obtain ⟨_, cleared, clearedEq⟩ := stages.clearV4
    obtain ⟨_, withdrawn, withdrawnEq⟩ := stages.withdraw6
    have first : NeighbourTableReady stages.linkCleared := by
      rw [clearedEq]; exact ready.unchanged (clear_keeps _ _ cleared)
    have second := first.unchanged (install4_keeps _ _ _ _ _ _ _ _ stages.address4)
    have third := NeighbourTableReady.set_ipv4_broadcasts second stages.setBroadcasts
    have fourth : NeighbourTableReady stages.linkWithdrawn := by
      rw [withdrawnEq]; exact third.unchanged (withdraw6_keeps _ _ _ _ _ _ withdrawn)
    exact fourth.unchanged (install6_keeps _ _ _ _ _ _ stages.install6)

theorem iface_configure_neighbour {before after : iface.InterfaceOf R MB} {addressing applied}
    (ran : iface.InterfaceOf.configure before addressing = ok (applied, after))
    (ready : NeighbourTableReady before.stack.link) : NeighbourTableReady after.stack.link := by
  unfold iface.InterfaceOf.configure at ran
  obtain ⟨⟨done, _⟩, configured, ran⟩ := Library.bind_ok_inv ran
  have kept := stack_configure_neighbour configured ready
  cases done <;> (cases (Library.ok_pair_inj ran).2; exact kept)

/-- The route changes a poll applies first. -/
theorem routes_due_neighbour {before after : iface.InterfaceOf R MB}
    (ran : (if before.changed then iface.InterfaceOf.routes_due before else ok before) = ok after)
    (ready : NeighbourTableReady before.stack.link) : NeighbourTableReady after.stack.link := by
  split at ran
  · unfold iface.InterfaceOf.routes_due at ran
    obtain ⟨⟨_, _⟩, configured, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    exact stack_configure_neighbour configured ready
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

/-- A new interface has no neighbour. -/
theorem iface_new_neighbour {D : Type} {driver : device.Device D} {address sources ports}
    {dev dev' : D} {now : time.Instant} {made : iface.InterfaceOf R MB}
    (ran : iface.InterfaceOf.new R MB driver address sources ports dev now = ok (some made, dev')) :
    NeighbourTableReady made.stack.link := by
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
    change NeighbourTableReady stack.link
    unfold Stack.new at stacked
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
          refine stack_configure_neighbour configured ?_
          change NeighbourTableReady link1
          obtain ⟨_, _, linked⟩ := StackEffect.link_layer_new linked
          exact (NeighbourTableReady.of_new linked).unchanged (advance_arp_unchanged advanced)

#print axioms iface_configure_neighbour
#print axioms advance_time_link
#print axioms iface_new_neighbour

end StackGlue.Poll
