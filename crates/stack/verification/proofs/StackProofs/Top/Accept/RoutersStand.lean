import IpLayer.Top.Given.Routers6
import IpLayer.Top.Runs.Routers6
import LinkLayer.Top.RouterTold
import StackProofs.Top.Accept.BelowCrossed
import StackProofs.Top.Accept.CommitsAsked
import StackProofs.Top.Accept.GivenHeld
import StackProofs.Top.Accept.IpHeld
import StackProofs.Top.Accept.MadeAsAsked
import StackProofs.Top.Glue.PollPublicAddressesHeld

/-! # Each IPv6 router that IP is told of is neither `::` nor `::1`

IP learns a router from a configuration, whose routers are those of the routes the program gave, and `set_routes` refuses a
route by such a router; or from the parameters that Link hands up, whose router has a link-local address
(`linkConfigRuns_router`). So no IPv6 next hop is `::` or `::1` (`RoutersStand.hop6`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop IpLayerWire StackGlue.Poll StackAccept TcpProtoSpec
open FictionetSpec.Ip (natBytes)

set_option autoImplicit false

namespace StackAcceptJoin

variable {p : PublicProfile} {before after : p.State} {m next : PublicModel p} {seen : List (PublicObservation p)}

/-- Each router that an event on IP's log names is neither `::` nor `::1`. -/
structure RoutersStand (m : PublicModel p) : Prop where
  /-- Link takes a Router Advertisement only from a link-local source: with a configured MTU its rules have one way to take
  it. -/
  bound : m.base.linkCfg.configuredMtuBound = true
  named : ∀ e ∈ m.ipLog, NamesRouters m.base.ipCfg Station6 e

/-- A new network: the log is empty. -/
theorem RoutersStand.start {start : PublicNetStart p before} (made : p.InitialModel start m) : RoutersStand m where
  bound := by rw [(link_as_made start made).1, linkSettings.eq_def]
  named := by rw [made.ipLog]; exact List.forall_mem_nil _

/-- The router in the parameters that IP takes in a call is link-local. -/
private theorem told_router (stand : RoutersStand m) (reached : PublicReached p before m) (there : PublicReached p after next)
    (follows : m.Follows seen next) {l : StackBoundary.LinkParameters}
    (took : .linkParameters l ∈ (PublicObservation.ipSteps seen).flatMap (ipNativeRoutedBelow m.base.ipCfg))
    {router : List UInt8} (named : l.router = some router) : Station6 router := by
  obtain ⟨x, _, is, up, handed, reads⟩ := below_crossed reached there follows took
  rcases x with ((_ | _ | _) | _ | _ | l') | _ <;> try cases is
  subst reads
  obtain ⟨_, runs⟩ := (m.base.linkRfc ▸ follows.base ▸ there.crossed.lower.lower).allowed
  rw [follows.linkLog] at runs
  by_cases zero : l'.router = 0#u128
  · simp [RfcFormIpReading.ipLinkParametersOf, zero] at named
  simp only [RfcFormIpReading.ipLinkParametersOf, zero, ↓reduceIte, Option.some.injEq] at named
  obtain ⟨a, octets, linkLocal⟩ := LinkLayerForm.linkConfigRuns_router stand.bound runs
    (List.flatMap_append ▸ List.mem_append_right _ handed) (ite_eq_right zero)
  rw [← named, station6_iff]
  have not_one : l'.router.val ≠ 1 := fun one => by
    have first : a.toList[0]? = some 0 := by rw [octets, _root_.Link.Calls.linkBytes16, one]; decide +kernel
    replace first : a[0] = 0 := by simpa using first
    simp [_root_.Link.Nd.isLinkLocal, first] at linkLocal
  have : l'.router.val ≠ 0 := fun is => zero (UScalar.eq_of_val_eq is)
  omega

/-- **Every public call keeps it.** -/
theorem RoutersStand.step {call : PublicCall p before after} {step : Step} (stand : RoutersStand m)
    (reached : PublicReached p before m) (there : PublicReached p after next) (follows : m.Follows seen next)
    (saw : call.Saw m next seen) (shown : StepOf call step) (held : AddressesHeld before.ifaceState.cx)
    (permitted : ∀ r ∈ before.ifaceState.cx.given_routes.list, ¬ NotForRouters r.via_router) : RoutersStand next where
  bound := follows.base ▸ stand.bound
  named e here := by
    rw [follows.base]
    rw [follows.ipLog] at here
    refine (List.mem_append.mp here).elim (stand.named e) fun here => ?_
    have table := IpGiven.routing_routers6 (P := fun router => 1 < router.val)
      after.ifaceState.cx.given_addrs.list after.ifaceState.cx.given_routes.list _ fun r inside via is => by
        have := PublicCall.keeps_routers call permitted r inside
        rw [is] at this
        exact Nat.lt_of_not_le fun small => this (.inl small)
    rw [← Library.ok_inj ((held.step call).routed.symm.trans (IpGiven.given_routes_routing_spec _ _)),
      Library.ok_inj shown.addressing] at table
    constructor
    · rintro change rfl router is
      rw [(commits_asked reached saw shown change here).gateway6, IpLayerSend.routerOf] at is
      split at is
      · cases is
      · cases is; exact station6_iff.2 (table.1.resolve_left ‹_›)
    · rintro change rfl row inside
      rw [(commits_asked reached saw shown change here).routes6] at inside
      exact station6_iff.2 (table.2 row inside)
    · exact fun l took router => told_router stand reached there follows (List.mem_flatMap.mpr ⟨e, here, took⟩)

/-- **The next hop of an IPv6 segment that Link refused is neither `::` nor `::1`.** -/
theorem RoutersStand.hop6 (stand : RoutersStand m) (reached : PublicReached p before m) {why : StackBoundary.SendRefusal}
    {pair : Lookup.Pair HostForm.Address} {hop : List UInt8} (refused : IpRefused m.base.ipCfg m.ipLog why pair hop)
    {a : BitVec 128} (v6 : pair.remoteSocket.address = .v6 a) : Station6 hop := by
  obtain ⟨e, here, asked, _, _, above, -, -, remote, down, -⟩ := refused
  obtain ⟨_, runs, -⟩ := reached_rules reached
  obtain ⟨past, later, split⟩ := List.append_of_mem here
  have named := stand.named
  rw [split] at runs named
  obtain ⟨_, whole, -⟩ := LinkLayerProgress.runs_split_append (List.append_cons .. ▸ runs)
  obtain ⟨_, ran, step⟩ := ipNativeRoutedRuns_snoc_inv whole
  obtain ⟨_, begun, more⟩ := LinkLayerProgress.runs_split_append (l₁ := []) ran
  have known := (Routers6.start (ipNativeRoutedRuns_nil_inv begun) rfl rfl).runs
    (fun e there => named e (List.mem_append_left _ there)) more
  have six : (RfcFormIpReading.ipRequestOf asked).ipv6 = true := by
    unfold RfcFormIpReading.ipRequestOf
    cases is : asked.destination with
    | V6 => rfl
    | V4 => rw [is, v6] at remote; cases remote
  exact (known.asked step above down six).elim (·.2) id

#print axioms RoutersStand.start
#print axioms RoutersStand.step
#print axioms RoutersStand.hop6

end StackAcceptJoin
