import StackProofs.Effect.Stack.ConfigureLoops
import StackProofs.Top.Glue.PollEntryNativeConfigureStages
import StackProofs.Top.Glue.PollNativeSetGateway4Stages
import StackProofs.Top.Glue.IpSameReading
import StackProofs.Top.Glue.PollEntryIpArriveClockLeaves
import StackProofs.Top.Glue.PollEntryIpConfigClockLeaves
import StackProofs.Top.Glue.PollNativeRetainedConfigureReadback
import StackProofs.Lemmas.IpLimits
import StackProofs.Effect.SetLoopback
import IpLayer.Top.Layout

/-! # What `configure` and `set_any_ip` leave of IP, and the limits the constructor sets

Each stage of `Stack.configure` is read once. `InterfaceOf.new` has no argument
for the limits: they are the sizes of its tables of addresses and routes. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

variable {R MB : Usize}

/-- What no stage of a configuration writes: the limits of the tables, what the program set of IP, and the
count of IPv4 errors. -/
private def limitsAndSet (host : StackIpHost R MB) := (tableLimits host, programSet host, host.limit4)

private theorem add4_kept {host host' : StackIpHost R MB} {cidr : Cidr4} {added : Bool}
    (ran : Host.add4 (ipMem R MB) host cidr = ok (added, host')) : limitsAndSet host' = limitsAndSet host := by
  unfold Host.add4 at ran
  obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  unfold limitsAndSet tableLimits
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
    limitsAndSet host' = limitsAndSet host := by
  unfold Host.add_route4 at ran
  obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  unfold limitsAndSet tableLimits
  rcases held : host.route_limits with ⟨_, _⟩
  simp only [held, Std.uncurry_apply_pair] at ran
  split at ran
  · cases (Library.ok_pair_inj ran).2; rfl
  · pop ran; pop ran; cases (Library.ok_pair_inj ran).2; rfl

private theorem add_route6_kept {host host' : StackIpHost R MB} {route : routes.Route6} {added : Bool}
    (ran : Host.add_route6 (ipMem R MB) host route = ok (added, host')) :
    limitsAndSet host' = limitsAndSet host := by
  unfold Host.add_route6 at ran
  obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  unfold limitsAndSet tableLimits
  rcases held : host.route_limits with ⟨_, _⟩
  simp only [held, Std.uncurry_apply_pair] at ran
  split at ran
  · cases (Library.ok_pair_inj ran).2; rfl
  · pop ran; pop ran; cases (Library.ok_pair_inj ran).2; rfl

private theorem install4_kept {addrs : Std.Array Cidr4 8#usize} {len kept count count' i : Usize}
    {host host' : StackIpHost R MB} {link link'} {broadcasts broadcasts' : Std.Array U32 4#usize}
    (ran : Stack.configure_loop1 addrs len host link kept broadcasts count i = ok (host', link', broadcasts', count')) :
    limitsAndSet host' = limitsAndSet host := by
  replace ran := StackEffect.configure_loop1_rounds.mp ran
  induction ran with
  | done _ => rfl
  | round _ _ _ _ add _ _ _ _ _ _ ih => exact ih.trans (add4_kept add)

private theorem routes4_kept (routing : fictionet_layer_ip.given.Routing) :
    ∀ (host : StackIpHost R MB) i t, install_routes_loop0 host routing i = ok t →
      limitsAndSet t.1 = limitsAndSet host := by
  apply install_routes_loop0.fixpoint_induct (R := R) (MB := MB) routing
    (motive := fun loop => ∀ (host : StackIpHost R MB) i t, loop host i = ok t →
      limitsAndSet t.1 = limitsAndSet host)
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
      limitsAndSet out = limitsAndSet host := by
  apply install_routes_loop1.fixpoint_induct (R := R) (MB := MB) incoming count
    (motive := fun loop => ∀ (host : StackIpHost R MB) i out, loop host i = ok out →
      limitsAndSet out = limitsAndSet host)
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
    (ran : install_routes host routing = ok host') : limitsAndSet host' = limitsAndSet host := by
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

/-- `Stack.configure`, accepted or refused, leaves them. -/
private theorem stack_configure_keeps {before after : Stack R MB} {addrs4 n4 addrs6 n6 routing applied}
    (ran : Stack.configure before addrs4 n4 addrs6 n6 routing = ok (applied, after)) :
    limitsAndSet after.ip.host = limitsAndSet before.ip.host := by
  cases applied with
  | false => rw [(stack_configure_native_refused ran).1]
  | true =>
    obtain ⟨stages⟩ := Stack_configure_native_stages ran
    rw [stages.returned_layers.2.1]
    have taken : limitsAndSet stages.hostTaken = limitsAndSet before.ip.host := by
      rcases native_configure_take_redirect4_readback
        (after := { before with ip := { before.ip with host := stages.hostTaken } }) stages.takeRedirect
        with ⟨_, _, same⟩ | ⟨_, same, _⟩ <;>
        (have kept := congrArg limitsAndSet same; exact kept)
    obtain ⟨gw⟩ := set_gateway4_stages stages.setGateway
    have gateway : limitsAndSet stages.gatewaySet.host = limitsAndSet stages.configured.host := by
      have kept := congrArg limitsAndSet gw.host_frame
      exact kept
    have configured : limitsAndSet stages.configured.host = limitsAndSet stages.routed := by
      obtain ⟨_, _, same⟩ := native_configured_readback
        (before := { before with ip := { before.ip with host := stages.routed } })
        (after := { before with ip := stages.configured }) stages.configureIp
      exact congrArg (fun ip : StackEffect.StackIp R MB => limitsAndSet ip.host) same
    have six : limitsAndSet stages.configuredV6.host = limitsAndSet stages.gatewaySet.host := by
      have ran := stages.configure6
      unfold Ip.configure6 at ran
      obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
      have same := (SameFitted.of (IpLayerTop.apply6_reads StackDriven.ipMem_laws ran))
      exact congrArg₂ Prod.mk same.settled.limits (congrArg₂ Prod.mk same.settled.programSet_eq same.limit4_eq)
    exact six.trans (gateway.trans (configured.trans
      ((install_routes_kept stages.routes).trans ((install4_kept stages.address4).trans taken))))

/-- `Stack.configure`, accepted or refused, leaves the limits of IP's tables. -/
theorem stack_configure_keeps_table_limits {before after : Stack R MB} {addrs4 n4 addrs6 n6 routing applied}
    (ran : Stack.configure before addrs4 n4 addrs6 n6 routing = ok (applied, after)) :
    tableLimits after.ip.host = tableLimits before.ip.host :=
  congrArg Prod.fst (stack_configure_keeps ran)

/-- `Stack.configure`, accepted or refused, leaves what the program set of IP. -/
theorem stack_configure_keeps_program_set {before after : Stack R MB} {addrs4 n4 addrs6 n6 routing applied}
    (ran : Stack.configure before addrs4 n4 addrs6 n6 routing = ok (applied, after)) :
    programSet after.ip.host = programSet before.ip.host :=
  congrArg (·.2.1) (stack_configure_keeps ran)

/-- `Stack.configure`, accepted or refused, leaves the count of IPv4 errors. -/
theorem stack_configure_keeps_limit4 {before after : Stack R MB} {addrs4 n4 addrs6 n6 routing applied}
    (ran : Stack.configure before addrs4 n4 addrs6 n6 routing = ok (applied, after)) :
    after.ip.host.limit4 = before.ip.host.limit4 :=
  congrArg (·.2.2) (stack_configure_keeps ran)

/-- `set_any_ip` writes the setting, and else leaves what `SameFitted` compares. -/
theorem stack_set_any_ip_six_fit {before after : Stack R MB} {any_ip : Bool}
    (ran : Stack.set_any_ip before any_ip = ok after) :
    SameFitted { before.ip with host := { before.ip.host with config := { before.ip.host.config with any_ip } } }
      after.ip := by
  unfold Stack.set_any_ip fictionet_layer_ip.Ip.set_any_ip at ran
  obtain ⟨_, passes, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨host, four, passes⟩ := Library.bind_ok_inv passes
  obtain ⟨host1, six, passes⟩ := Library.bind_ok_inv passes
  obtain rfl := Library.ok_inj passes
  have first := SameFitted.of (IpLayerTop.revalidate_owed_reads StackDriven.ipMem_laws
    (ip := { before.ip with host := { before.ip.host with config := { before.ip.host.config with any_ip } } }) four)
  have second := SameFitted.of
    (IpLayerTop.revalidate_owed_reads StackDriven.ipMem_laws (ip := { before.ip with host }) six)
  unfold Stack.copied at ran
  iterate 8 pop ran
  cases Library.ok_inj ran
  exact first.trans second

/-- IP of a new interface has places for four addresses and eight routes of each family. -/
theorem iface_new_table_limits {D : Type} {driver : device.Device D} {address sources ports ipv4Ids}
    {dev dev' : D} {now : time.Instant} {made : iface.InterfaceOf R MB}
    (ran : iface.InterfaceOf.new R MB driver address sources ports ipv4Ids dev now = ok (some made, dev')) :
    tableLimits made.stack.ip.host = ((4#usize, 4#usize), (8#usize, 8#usize)) := by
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
    change tableLimits stack.ip.host = _
    rw [StackEffect.new_eq] at stacked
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
          refine (stack_configure_keeps_table_limits configured).trans ?_
          change tableLimits ip.host = _
          obtain ⟨limits, _, layout, asked, _, laid, _, addressesEq, routesEq, _⟩ := StackDifftest.configuredIpLayout_of_ip_layer made
          unfold StackDifftest.configuredIpLimits at asked
          pop asked; pop asked
          unfold memory.Limits.new at asked
          cases Library.ok_inj asked
          have sized := IpLayerTop.layout_of laid
          rw [tableLimits, addressesEq, routesEq, sized.addresses4, sized.addresses6, sized.routes4, sized.routes6]
          unfold ADDRESSES routes.ROUTES
          rfl

#print axioms stack_configure_keeps_table_limits
#print axioms iface_new_table_limits

end StackGlue.Poll
