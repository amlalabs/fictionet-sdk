import StackProofs.Top.Glue.PollEntryNativeConfigureStages
import StackProofs.Top.Glue.PollNativeSetGateway4Stages
import StackProofs.Top.Glue.PollNativeSixFitOps
import StackProofs.Lemmas.IpLimits
import StackProofs.Effect.SetLoopback
import IpLayer.Top.Layout

/-! # A configuration leaves IP's limits on addresses and its groups, and the constructor sets both limits to 4

Each stage of `Stack.configure` is read once. `InterfaceOf.new` has no argument
for the limits: they are the sizes of its two address tables. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

variable {R MB : Usize}

/-- What no stage of a configuration writes: the limits on addresses and the tables of the groups joined. -/
private def limitsAndGroups (host : StackIpHost R MB) := (host.address_limits, groupTables host)

private theorem add4_kept {host host' : StackIpHost R MB} {cidr : Cidr4} {added : Bool}
    (ran : Host.add4 (ipMem R MB) host cidr = ok (added, host')) : limitsAndGroups host' = limitsAndGroups host := by
  unfold Host.add4 at ran
  obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  unfold limitsAndGroups
  rcases held : host.address_limits with ⟨_, _⟩
  simp only [held, Std.uncurry_apply_pair] at ran
  split at ran
  · cases (Library.ok_pair_inj ran).2; rfl
  · iterate 6 pop ran
    split at ran
    · cases (Library.ok_pair_inj ran).2; rfl
    · pop ran; cases (Library.ok_pair_inj ran).2; rfl

private theorem add_route4_kept {host host' : StackIpHost R MB} {route : routes.Route4} {added : Bool}
    (ran : Host.add_route4 (ipMem R MB) host route = ok (added, host')) :
    limitsAndGroups host' = limitsAndGroups host := by
  unfold Host.add_route4 at ran
  obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  rcases held : host.route_limits with ⟨_, _⟩
  simp only [held, Std.uncurry_apply_pair] at ran
  split at ran
  · cases (Library.ok_pair_inj ran).2; rfl
  · pop ran; pop ran; cases (Library.ok_pair_inj ran).2; rfl

private theorem add_route6_kept {host host' : StackIpHost R MB} {route : routes.Route6} {added : Bool}
    (ran : Host.add_route6 (ipMem R MB) host route = ok (added, host')) :
    limitsAndGroups host' = limitsAndGroups host := by
  unfold Host.add_route6 at ran
  obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  rcases held : host.route_limits with ⟨_, _⟩
  simp only [held, Std.uncurry_apply_pair] at ran
  split at ran
  · cases (Library.ok_pair_inj ran).2; rfl
  · pop ran; pop ran; cases (Library.ok_pair_inj ran).2; rfl

private theorem install4_kept (addrs : Std.Array Cidr4 8#usize) (count : Usize) :
    ∀ (host : StackIpHost R MB) link broadcasts n i t,
      Stack.configure_loop1 addrs count host link broadcasts n i = ok t →
      limitsAndGroups t.1 = limitsAndGroups host := by
  apply Stack.configure_loop1.fixpoint_induct (R := R) (MB := MB) addrs count
    (motive := fun loop => ∀ (host : StackIpHost R MB) link broadcasts n i t,
      loop host link broadcasts n i = ok t → limitsAndGroups t.1 = limitsAndGroups host)
  · exact Loop.answers_admissible5 _
  · intro loop ih host link broadcasts n i t ran
    dsimp only at ran
    split at ran
    · pop ran
      obtain ⟨⟨added, host1⟩, add, ran⟩ := Library.bind_ok_inv ran
      have first := add4_kept add
      simp only [Std.uncurry_apply_pair] at ran
      obtain ⟨⟨host2, _, _, _⟩, inner, ran⟩ := Library.bind_ok_inv ran
      have same : host2 = host1 := by
        cases added with
        | false => exact (Prod.mk.inj (Library.ok_inj inner)).1.symm
        | true =>
          simp only [↓reduceIte] at inner
          obtain ⟨⟨h0, _, _⟩, sub, inner⟩ := Library.bind_ok_inv inner
          have h0Eq : h0 = host1 := by
            split at sub
            · pop sub
              obtain ⟨⟨_, _⟩, _, sub⟩ := Library.bind_ok_inv sub
              exact (Prod.mk.inj (Library.ok_inj sub)).1.symm
            · exact (Prod.mk.inj (Library.ok_inj sub)).1.symm
          exact (Prod.mk.inj (Library.ok_inj inner)).1.symm.trans h0Eq
      simp only [Std.uncurry_apply_pair] at ran
      pop ran; pop ran
      exact (ih _ _ _ _ _ _ ran).trans ((congrArg limitsAndGroups same).trans first)
    · cases Library.ok_inj ran; rfl

private theorem routes4_kept (routing : fictionet_layer_ip.given.Routing) :
    ∀ (host : StackIpHost R MB) i t, install_routes_loop0 host routing i = ok t →
      limitsAndGroups t.1 = limitsAndGroups host := by
  apply install_routes_loop0.fixpoint_induct (R := R) (MB := MB) routing
    (motive := fun loop => ∀ (host : StackIpHost R MB) i t, loop host i = ok t →
      limitsAndGroups t.1 = limitsAndGroups host)
  · exact Loop.answers_admissible2 _
  · intro loop ih host i t ran
    dsimp only at ran
    split at ran
    · pop ran
      obtain ⟨⟨_, _⟩, add, ran⟩ := Library.bind_ok_inv ran
      pop ran
      exact (ih _ _ _ ran).trans (add_route4_kept add)
    · cases Library.ok_inj ran; rfl

private theorem routes6_kept (incoming : Std.Array routes.Route6 8#usize) (count : Usize) :
    ∀ (host : StackIpHost R MB) i out, install_routes_loop1 host incoming count i = ok out →
      limitsAndGroups out = limitsAndGroups host := by
  apply install_routes_loop1.fixpoint_induct (R := R) (MB := MB) incoming count
    (motive := fun loop => ∀ (host : StackIpHost R MB) i out, loop host i = ok out →
      limitsAndGroups out = limitsAndGroups host)
  · exact Loop.answers_admissible2 _
  · intro loop ih host i out ran
    dsimp only at ran
    split at ran
    · pop ran
      obtain ⟨⟨_, _⟩, add, ran⟩ := Library.bind_ok_inv ran
      pop ran
      exact (ih _ _ _ ran).trans (add_route6_kept add)
    · cases Library.ok_inj ran; rfl

private theorem install_routes_kept {host host' : StackIpHost R MB} {routing : fictionet_layer_ip.given.Routing}
    (ran : install_routes host routing = ok host') : limitsAndGroups host' = limitsAndGroups host := by
  unfold install_routes at ran
  obtain ⟨_, cleared, ran⟩ := Library.bind_ok_inv ran
  unfold Host.clear_routes4 at cleared
  cases Library.ok_inj cleared
  obtain ⟨⟨_, _, _⟩, four, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨_, cleared, ran⟩ := Library.bind_ok_inv ran
  unfold Host.clear_routes6 at cleared
  cases Library.ok_inj cleared
  exact (routes6_kept _ _ _ _ _ ran).trans (routes4_kept _ _ _ _ four)

/-- `Stack.configure`, accepted or refused, leaves both. -/
private theorem stack_configure_keeps {before after : Stack R MB} {addrs4 n4 addrs6 n6 routing applied}
    (ran : Stack.configure before addrs4 n4 addrs6 n6 routing = ok (applied, after)) :
    limitsAndGroups after.ip.host = limitsAndGroups before.ip.host := by
  cases applied with
  | false => rw [stack_configure_native_refused ran]
  | true =>
    obtain ⟨stages⟩ := Stack_configure_native_stages ran
    rw [stages.returned_layers.2.1]
    have taken : limitsAndGroups stages.hostTaken = limitsAndGroups before.ip.host := by
      rcases native_configure_take_redirect4_readback
        (after := { before with ip := { before.ip with host := stages.hostTaken } }) stages.takeRedirect
        with ⟨_, _, same⟩ | ⟨_, same, _⟩ <;>
        (have kept := congrArg limitsAndGroups same; exact kept)
    obtain ⟨gw⟩ := set_gateway4_stages stages.setGateway
    have gateway : limitsAndGroups stages.gatewaySet.host = limitsAndGroups stages.configured.host := by
      have kept := congrArg limitsAndGroups gw.host_frame
      exact kept
    have configured : limitsAndGroups stages.configured.host = limitsAndGroups stages.routed := by
      obtain ⟨_, _, same⟩ := native_configured_readback
        (before := { before with ip := { before.ip with host := stages.routed } })
        (after := { before with ip := stages.configured }) stages.configureIp
      exact congrArg (fun ip : StackEffect.StackIp R MB => limitsAndGroups ip.host) same
    have six : limitsAndGroups stages.configuredV6.host = limitsAndGroups stages.gatewaySet.host := by
      have ran := stages.configure6
      unfold Ip.configure6 at ran
      obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
      have same := ip_apply6_keeps_six_fit ran
      exact congrArg₂ Prod.mk same.2.1 same.2.2.2
    exact six.trans (gateway.trans (configured.trans
      ((install_routes_kept stages.routes).trans ((install4_kept _ _ _ _ _ _ _ _ stages.address4).trans taken))))

/-- `Stack.configure`, accepted or refused, leaves both limits. -/
theorem stack_configure_keeps_address_limits {before after : Stack R MB} {addrs4 n4 addrs6 n6 routing applied}
    (ran : Stack.configure before addrs4 n4 addrs6 n6 routing = ok (applied, after)) :
    after.ip.host.address_limits = before.ip.host.address_limits :=
  congrArg Prod.fst (stack_configure_keeps ran)

/-- `Stack.configure`, accepted or refused, leaves the groups the host joined. -/
theorem stack_configure_keeps_groups {before after : Stack R MB} {addrs4 n4 addrs6 n6 routing applied}
    (ran : Stack.configure before addrs4 n4 addrs6 n6 routing = ok (applied, after)) :
    groupTables after.ip.host = groupTables before.ip.host :=
  congrArg Prod.snd (stack_configure_keeps ran)

/-- A new interface has room for four addresses of each family. -/
theorem iface_new_address_limits {D : Type} {driver : device.Device D} {address sources ports}
    {dev dev' : D} {now : time.Instant} {made : iface.InterfaceOf R MB}
    (ran : iface.InterfaceOf.new R MB driver address sources ports dev now = ok (some made, dev')) :
    made.stack.ip.host.address_limits = (4#usize, 4#usize) := by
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
    change stack.ip.host.address_limits = _
    unfold Stack.new at stacked
    pop stacked; pop stacked
    split at stacked
    · cases Library.ok_inj stacked
    · pop stacked
      obtain ⟨o, _, stacked⟩ := Library.bind_ok_inv stacked
      cases o with
      | none => cases Library.ok_inj stacked
      | some link =>
        obtain ⟨o, made, stacked⟩ := Library.bind_ok_inv stacked
        cases o with
        | none => cases Library.ok_inj stacked
        | some ip =>
          pop stacked
          obtain ⟨⟨_, _⟩, configured, stacked⟩ := Library.bind_ok_inv stacked
          cases Library.ok_inj stacked
          refine (stack_configure_keeps_address_limits configured).trans ?_
          change ip.host.address_limits = _
          obtain ⟨limits, _, layout, asked, _, laid, _, held, _⟩ := StackDifftest.configuredIpLayout_of_ip_layer made
          unfold StackDifftest.configuredIpLimits at asked
          pop asked; pop asked
          unfold memory.Limits.new at asked
          cases Library.ok_inj asked
          rw [held, (IpLayerTop.layout_of laid).addresses4, (IpLayerTop.layout_of laid).addresses6]
          unfold ADDRESSES
          rfl

#print axioms stack_configure_keeps_address_limits
#print axioms iface_new_address_limits

end StackGlue.Poll
