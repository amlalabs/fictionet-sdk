import StackProofs.Acceptance.OnMemory
import StackProofs.Effect.Iface.New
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

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}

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

private theorem install4_kept {addrs : Std.Array Cidr4 8#usize} {len kept count count' i : Usize}
    {host host' : StackIpHost R MB} {link link'} {broadcasts broadcasts' : Std.Array U32 4#usize}
    (ran : Stack.configure_loop1 lm.mem addrs len host link kept broadcasts count i = ok (host', link', broadcasts', count')) :
    limitsAndSet host' = limitsAndSet host := by
  replace ran := StackEffect.configure_loop1_rounds.mp ran
  induction ran with
  | done _ => rfl
  | round _ _ _ _ add _ _ _ _ _ _ ih => exact ih.trans (add4_kept add)

private theorem install_routes_kept {host host' : StackIpHost R MB} {now : U64}
    {routing : fictionet_layer_ip.given.Routing}
    (ran : install_routes host now routing = ok host') : limitsAndSet host' = limitsAndSet host := by
  obtain ⟨_, _, _, _, _, installed, _⟩ := StackEffect.install_routes_readback host now routing
  obtain rfl := Library.ok_inj (installed.symm.trans ran)
  rfl

/-- `Stack.configure`, accepted or refused, leaves them. -/
private theorem stack_configure_keeps {before after : stackOn! lm R MB} {addrs4 n4 addrs6 n6 routing applied}
    (ran : Stack.configure lm.mem before addrs4 n4 addrs6 n6 routing = ok (applied, after)) :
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
      obtain ⟨_, _, same⟩ := native_configured_readback stages.configureIp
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
theorem stack_configure_keeps_table_limits {before after : stackOn! lm R MB} {addrs4 n4 addrs6 n6 routing applied}
    (ran : Stack.configure lm.mem before addrs4 n4 addrs6 n6 routing = ok (applied, after)) :
    tableLimits after.ip.host = tableLimits before.ip.host :=
  congrArg Prod.fst (stack_configure_keeps ran)

/-- `Stack.configure`, accepted or refused, leaves what the program set of IP. -/
theorem stack_configure_keeps_program_set {before after : stackOn! lm R MB} {addrs4 n4 addrs6 n6 routing applied}
    (ran : Stack.configure lm.mem before addrs4 n4 addrs6 n6 routing = ok (applied, after)) :
    programSet after.ip.host = programSet before.ip.host :=
  congrArg (·.2.1) (stack_configure_keeps ran)

/-- `Stack.configure`, accepted or refused, leaves the count of IPv4 errors. -/
theorem stack_configure_keeps_limit4 {before after : stackOn! lm R MB} {addrs4 n4 addrs6 n6 routing applied}
    (ran : Stack.configure lm.mem before addrs4 n4 addrs6 n6 routing = ok (applied, after)) :
    after.ip.host.limit4 = before.ip.host.limit4 :=
  congrArg (·.2.2) (stack_configure_keeps ran)

/-- `set_any_ip` writes the setting, and else leaves what `SameFitted` compares. -/
theorem stack_set_any_ip_six_fit {before after : stackOn! lm R MB} {any_ip : Bool}
    (ran : Stack.set_any_ip lm.mem before any_ip = ok after) :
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
    {dev dev' : D} {now : time.Instant} {made : ifaceOn! lm R MB}
    (ran : iface.InterfaceOf.new R MB lm.mem driver arenas address sources ports ipv4Ids dev now = ok (some made, dev')) :
    tableLimits made.stack.ip.host = ((4#usize, 4#usize), (8#usize, 8#usize)) := by
  obtain ⟨_, _, _, _, _, _, _, stack, _, _, _, _, _, _, _, stacked, loopback, _, rfl, _⟩ :=
    StackEffect.iface_new_some_iff.mp ran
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
        obtain ⟨⟨_, _⟩, configured, stacked⟩ := Library.bind_ok_inv stacked
        pop stacked
        cases Library.ok_inj stacked
        refine (stack_configure_keeps_table_limits configured).trans ?_
        change tableLimits ip.host = _
        obtain ⟨limits, _, layout, asked, _, laid, _, addressesEq, routesEq, _⟩ := StackDifftest.configuredIpLayout_of_ip_layer made
        unfold StackDifftest.configuredIpLimits at asked
        pop asked
        unfold memory.Limits.new at asked
        cases Library.ok_inj asked
        have sized := IpLayerTop.layout_of laid
        rw [tableLimits, addressesEq, routesEq, sized.addresses4, sized.addresses6, sized.routes4, sized.routes6]
        unfold ADDRESSES routes.ROUTES
        rfl

#print axioms stack_configure_keeps_table_limits
#print axioms iface_new_table_limits

end StackGlue.Poll
