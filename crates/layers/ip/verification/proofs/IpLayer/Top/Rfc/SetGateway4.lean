import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import IpLayer.Top.Rfc.AcquisitionCompletion
import IpLayer.Top.Rfc.Hosts
import IpLayer.Step.SetGateway4

/-! # The IPv4 default gateway call on the IP relation

`Ip::set_gateway4` appends one command to the layer history and one event to the IP host log
(`Whole.Ev.setGateway4`, `Whole.GatewaySet4`). The relation holds after it for the configuration
with the new gateway, which `GatewayOf` allows (`ipRelHosts_set_gateway4`); at the total call
boundary the call completes with unit (`ipRelWithCompletion_set_gateway4`). -/

open Aeneas Aeneas.Std Result fictionet_layer_ip
open Machines Machines.Calls FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerHost RfcFormIpReading
open IpLayerSetters

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The owed messages the formal host keeps when the gateway changes go from addresses it held. -/
theorem revalidated4_owedSource {cfg cfg' : HostConfig} {st : HostPaths} {begun : Bool}
    {fs fs' : List StackBoundary.Frame} (kept : Whole.Revalidated4 cfg' st begun fs fs') :
    (∀ f ∈ fs, IpLayerOwedSource.OwedSourceHeld cfg f) →
      ∀ f ∈ fs', IpLayerOwedSource.OwedSourceHeld cfg f := by
  induction kept with
  | nil => intro _ f member; cases member
  | keep6 _ _ ih =>
    intro held f member
    rcases List.mem_cons.mp member with rfl | later
    · exact held _ List.mem_cons_self
    · exact ih (fun x m => held x (List.mem_cons_of_mem _ m)) f later
  | @keep4 f₀ _ _ _ _ _ _ _ ih =>
    intro held f member
    rcases List.mem_cons.mp member with rfl | later
    · exact held f₀ List.mem_cons_self
    · exact ih (fun x m => held x (List.mem_cons_of_mem _ m)) f later
  | drop4 _ _ _ ih =>
    intro held f member
    exact ih (fun x m => held x (List.mem_cons_of_mem _ m)) f member

/-- The configuration with a new IPv4 default gateway is still `c₀`'s with its own. -/
theorem gatewayOf_gateway4 {c₀ c : Config} (hc : GatewayOf c₀ c) (g : U32) :
    GatewayOf c₀ { c with gateway4 := g } := by
  unfold GatewayOf at hc ⊢
  rw [hc]

/-- The native IPv4 default gateway setter appends one command to the layer history and one
event to the IP host log. The clock stays and it emits no answer. -/
theorem ipRelHosts_set_gateway4
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {hosts : Whole.Hosts}
    {c₀ : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop} {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {log : List Whole.Ev} {calls : List IpEv}
    (configured : HostsOf hosts c₀ e4 g4 g6)
    (live : IpRelHosts mem hosts c₀ e4 g4 g6 ct ip log calls) (now : U64) (g : U32)
    (learned : Option Redirect4) :
    ∃ written, Ip.set_gateway4 mem ip now g learned = ok written ∧
      IpRelHosts mem hosts c₀ e4 g4 g6 ct written
        (log ++ [.setGateway4 (ipGateway4 g) ((learned.map redirect4Fields).map ipTakenRedirect)])
        (calls ++ [.above (.call (.gateway4 g (learned.map redirect4Fields)))]) := by
  obtain ⟨c, e6, gw, q, live⟩ := live
  obtain ⟨written, q', post⟩ := IpLayerSend.set_gateway4_spec mem c e4 e6 g4 g6 ip q configured gw
    live.inv live.host.owed now g learned
  have gw' := gatewayOf_gateway4 gw g
  obtain ⟨routes, owed', _, revalidated, next⟩ := post.step
  have runs : DrawsRun hosts ct (IpLayerId4.counterOf c) (IpLayerId4.hostIds written.host)
      (log ++ [.setGateway4 (ipGateway4 g) ((learned.map redirect4Fields).map ipTakenRedirect)]) q' :=
    live.runs.snoc (Whole.hostStepAnyIds4_of_hostStep post.step) (IpLayerId4.IdsStep.kept rfl post.ident4_eq post.clock)
  have host : HostIs mem hosts q' (hostOf { c with gateway4 := g } e4 e6 g4 g6) :=
    ⟨hostsOf_now configured gw' post.inv.six post.inv.gateway4 post.inv.loopback post.inv.timeout4, live.host.grows,
      by rw [next]; exact eachOwed_all revalidated revalidated4_owedSource live.host.owed⟩
  have kept := kept_step
    (xs := [.above (.call (.gateway4 g (learned.map redirect4Fields)))])
    (runs.runs) live.kept
    (by simp [tookBelow, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
    (by simp [tookAbove, ipReading, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
    (by simp [ups, Ev.asUp, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
    (by simp [downs, Ev.asDown, Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
  refine ⟨written, post.set_eq, { c with gateway4 := g }, e6, gw', q',
    ⟨⟨runs, host, post.inv, ?_, kept, ?_⟩, ?_⟩⟩
  · rw [next]
    exact live.v6_entries
  · rw [post.clock, live.now_eq, latest_append, latest_singleton_none _ _ rfl, Nat.max_zero]
  · rw [next, post.clock]
    exact live.aged

/-- One native IPv4 default gateway call returns unit and preserves the extended reading. -/
theorem ipRelWithCompletion_set_gateway4
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {hosts : Whole.Hosts}
    {c₀ : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop} {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {log : List Whole.Ev} {calls : List IpEvWithCompletion}
    (configured : HostsOf hosts c₀ e4 g4 g6)
    (live : IpRelWithCompletion mem hosts c₀ e4 g4 g6 ct ip log calls)
    (now : U64) (g : U32) (learned : Option (U32 × U32 × U8 × U32 × U32)) :
    ∃ written, (ipTotalApi mem).call ip now (.gateway4 g learned) = ok (.inr (), written) ∧
      IpRelWithCompletion mem hosts c₀ e4 g4 g6 ct written
        (log ++ [.setGateway4 (ipGateway4 g) (learned.map ipTakenRedirect)])
        (calls ++ [.above (.call (.gateway4 g learned)), .up (.answer (.inr ()))]) ∧
      let clock := (ipRfcWithCompletion (Whole.wholeAnyIds4 hosts ipChoices)).clock log now
      (ipRfcWithCompletion (Whole.wholeAnyIds4 hosts ipChoices)).At clock
          [.setGateway4 (ipGateway4 g) (learned.map ipTakenRedirect)] ∧
        OnTime (ipRfcWithCompletion (Whole.wholeAnyIds4 hosts ipChoices)) log
          [.setGateway4 (ipGateway4 g) (learned.map ipTakenRedirect)] clock clock := by
  have roundTrip : (learned.map redirect4OfFields).map redirect4Fields = learned := by
    cases learned with
    | none => rfl
    | some f => simp only [Option.map_some, redirect4Fields_ofFields]
  obtain ⟨written, run, projected⟩ :=
    ipRelHosts_set_gateway4 configured live.1 now g (learned.map redirect4OfFields)
  rw [roundTrip] at projected
  have outer : IpRelHosts mem hosts c₀ e4 g4 g6 ct written
      (log ++ [.setGateway4 (ipGateway4 g) (learned.map ipTakenRedirect)])
      (List.filterMap forgetIpUnitEvent
        (calls ++ [.above (.call (.gateway4 g learned)), .up (.answer (.inr ()))])) := by
    simpa only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      forgetIpUnitEvent, forgetIpUnitCompletion, Option.map_none] using projected
  obtain ⟨_, _, _, oldState, prior⟩ := live.1
  obtain ⟨c, e6, _, newState, readback⟩ := projected
  have atTime : (Whole.wholeAnyIds4 hosts ipChoices).At ((Whole.wholeAnyIds4 hosts ipChoices).clock log now)
      [.setGateway4 (ipGateway4 g) (learned.map ipTakenRedirect)] := by
    intro event member _ time
    obtain rfl := List.mem_singleton.mp member
    cases time
  have clockEq : (ipRfcWithCompletion (Whole.wholeAnyIds4 hosts ipChoices)).clock log now =
      (Whole.wholeAnyIds4 hosts ipChoices).clock log now := by
    simp only [Rfc.clock, ipRfcWithCompletion_latest]
  have fields : (learned.map fun (s, d, t, g, r) => (⟨s, d, t, g, r⟩ : Redirect4)) =
      learned.map redirect4OfFields := by
    rcases learned with _ | ⟨_, _, _, _, _⟩ <;> rfl
  refine ⟨written, by simp [ipTotalApi, fields, run], ⟨outer, ?_⟩, ?_, ?_⟩
  · have retained := live.2
    refine ⟨readback.kept.allowed, ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_append, retained.below, tookBelow_append, List.nil_append]
      simp [ipRfcWithCompletion, ipReadingWithCompletion, Whole.wholeAnyIds4, Whole.whole, Rfc.ofSteps, tookBelow]
    · rw [List.flatMap_append, retained.above, tookAbove_append, List.nil_append]
      simp [ipRfcWithCompletion, ipReadingWithCompletion, ipReading, Whole.wholeAnyIds4, Whole.whole, Rfc.ofSteps,
        tookAbove]
    · rw [ups_append, Rfc.madeUp, List.flatMap_append]
      exact forall₂_append retained.up (.cons trivial .nil)
    · rw [downs_append, Rfc.madeDown, List.flatMap_append]
      exact forall₂_append retained.down .nil
  · rw [clockEq]
    exact atTime
  · rw [clockEq]
    exact IpLayerSend.onTime_of_runs mem hosts c e4 e6 g4 g6 ip written log _ oldState newState
      prior.runsInit prior.inv readback.host.now readback.runsInit readback.inv _ atTime

end IpLayerTop
