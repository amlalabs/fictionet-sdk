import StackProofs.Top.Control.Quiet4
import StackProofs.Top.Glue.PollInitialIfaceReadback
import IpLayer.Top.Runs.TakenState
import IpLayer.Lemmas.SpecFields.Deliver4

/-! # A Redirect the host follows

The host 192.0.2.2/24 sends by the router 192.0.2.1. That router names 192.0.2.9 for 198.51.100.1, and
the path gets a route to it. The step has all three of `redirect4_explained`; the same step with a
message is refused. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop StackAccept
open IpLayerBuild (initialWholeState)
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll.Redirect4Witness

private def built : Config := initStackIpConfig 1500#usize false (Array.repeat 32#usize 0#u8)
private def host : IpEvolvedState := {
  anyIp := false, groups4 := [], groups6 := [], due := [], timeout4 := 30000#u64, gateway4 := 0xc0000201#u32
  addrs4 := [⟨0xc0000202#u32, 24#u8⟩], routes4 := [], default4 := 0, routes6 := [], default6 := 0, places6 := 0
  q := { initialWholeState 4 4 with gateway4 := some [192, 0, 2, 1] } }
private def cfg : HostConfig := host.hostConfig built

/-- The start of a datagram the host sent to 198.51.100.1. -/
private def quote : List UInt8 :=
  withChecksum [0x45, 0, 0, 28, 0, 1, 0, 0, 64, 17, 0, 0, 192, 0, 2, 2, 198, 51, 100, 1] 10 ++ [0, 7, 0, 9, 0, 8, 0, 0]
private def message : List UInt8 := withChecksum ([5, 1, 0, 0, 192, 0, 2, 9] ++ quote) 2
private def redirect : List UInt8 :=
  withChecksum [0x45, 0, 0, 56, 0, 62, 0, 0, 64, 1, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2] 10 ++ message

/-- The path of that datagram, and its new route, in the place of the default router's. -/
private def path : PathKey := ⟨false, [192, 0, 2, 2], [198, 51, 100, 1], 0⟩
private def route : RouteEntry := ⟨path, [192, 0, 2, 9], some [192, 0, 2, 1]⟩
private def after : IpEvolvedState :=
  { host with q := { host.q with paths := { host.q.paths with routes := [route] } } }

private def action : Icmp4Action := .updateRoute 0xc6336401#32 0xc0000209#32 true
private def event : IpNativeRoutedEv := .routedRedirect4 10 none redirect .unicast action none

private theorem acceptable : RedirectAcceptable4 cfg host.q.paths [192, 0, 2, 1] path [192, 0, 2, 9] := by
  have remote : direct cfg false path.source path.destination = false := by decide +kernel
  refine ⟨rfl, by decide +kernel, remote, ?_, by unfold LinkBroadcastLegal; decide +kernel, by decide, by decide,
    by decide +kernel, by decide +kernel, by decide⟩
  exact .byDefault [192, 0, 2, 1] remote (fun _ found => nomatch found) (List.mem_singleton.mpr rfl)
    (fun no => nomatch no.2.1) (by unfold LinkBroadcastLegal; decide +kernel)

private theorem accepted : Accepted4 cfg redirect .unicast ipChoices.timestampOption := by
  unfold Accepted4 WellFormed4 Whole4 Addressed4 Clean4 optionsFault4 routeOpen4 ChecksumVerifies
  decide +kernel

private theorem icmp_accepted : IcmpAccepted4 cfg redirect .unicast ipChoices.timestampOption := by
  refine ⟨accepted, by decide +kernel, fun _ => ?_⟩
  have sum : ChecksumVerifies (payload4 redirect) := by unfold ChecksumVerifies; decide +kernel
  have long : 8 ≤ (payload4 redirect).length := by decide +kernel
  have kind : icmpError4 (byteAt (payload4 redirect) 0) = true ∧ byteAt (payload4 redirect) 0 ≠ 4 := by decide +kernel
  exact ⟨sum, long, .inl kind⟩

private theorem own_specific : SpecDest cfg false (destination4 redirect) (some [192, 0, 2, 2]) := by
  have to_ : destination4 redirect = [192, 0, 2, 2] := by decide +kernel
  have plain : (broadcastTo4 cfg [192, 0, 2, 2] || multicast4 [192, 0, 2, 2]) = false := by decide +kernel
  rw [to_]
  unfold SpecDest
  simp only [Bool.false_eq_true, ↓reduceIte, plain]

/-- The host's answer: the route changes, and no message goes out. -/
private theorem answer : Answer4 cfg ipChoices 10 host.q.paths host.q.pmtu4 (emtu4Of cfg host.q.reassembly_data4 - 20) redirect .unicast action [] after.q.paths := by
  refine ⟨fun _ => ?_, fun no => absurd icmp_accepted no⟩
  cases reads : ipv4Meaning redirect false ipChoices.timestampOption with
  | none => exfalso; revert reads; decide +kernel
  | some d =>
  have fields : d.header.dst = 0xc0000202#32 ∧ d.payload = message := by
    have both : (ipv4Meaning redirect false ipChoices.timestampOption).map
        (fun d => (d.header.dst == 0xc0000202#32, d.payload == message)) = some (true, true) := by decide +kernel
    rw [reads] at both
    simpa only [Option.map_some, Option.some.injEq, Prod.mk.injEq, beq_iff_eq] using both
  have sound : ∀ e, ¬ Icmp4HasError d.payload e := by
    rw [fields.2]
    intro e; cases e <;> (unfold Icmp4HasError ChecksumVerifies; decide +kernel)
  have meaning : icmp4Meaning d.payload = some (.redirect 1#8 0xc0000209#32 quote) := by
    rw [fields.2]; decide +kernel
  refine ⟨d, rfl, fun _ => ⟨.redirect 1#8 0xc0000209#32 quote, some [192, 0, 2, 2], meaning, own_specific,
    none, none, 0, 0, ⟨?_, ?_, meaning, .inl ⟨by decide, by decide +kernel, ?_⟩⟩, rfl, ?_⟩,
    fun ⟨e, wrong⟩ => absurd wrong (sound e)⟩
  · intro _; unfold hostAddresses; decide +kernel
  · intro _; rw [fields.1]; decide +kernel
  · have to_ : BitVec.ofNat 32 (v4Dst quote) = 0xc6336401#32 := by decide +kernel
    rw [to_]; rfl
  · have quoted : (⟨false, source4 quote, natBytes 4 (0xc6336401#32 : BitVec 32).toNat, v4Tos quote⟩ : PathKey) = path := by
      decide +kernel
    have from_ : source4 redirect = [192, 0, 2, 1] := by decide +kernel
    have gateway : natBytes 4 (0xc0000209#32 : BitVec 32).toNat = [192, 0, 2, 9] := by decide +kernel
    show RedirectKept4 cfg ipChoices host.q.paths (source4 redirect)
      ⟨false, source4 quote, natBytes 4 (0xc6336401#32 : BitVec 32).toNat, v4Tos quote⟩
      (natBytes 4 (0xc0000209#32 : BitVec 32).toNat) _
    rw [quoted, from_, gateway]
    have set : after.q.paths.route path = some route := by decide +kernel
    exact redirect_followed acceptable
      (RedirectedFields.spec {
        marked := .inr ⟨fun ⟨_, _, found, _⟩ => (by cases found), rfl⟩
        route_set := set
        routes_from := fun _ inside => .inr (List.mem_singleton.mp inside)
        failed_eq := rfl, paths_eq := rfl, positive_kept := .inl rfl })
      fun _ inside _ => List.mem_singleton.mp inside ▸ set

private theorem step : IpNativeRoutedStep built host event after := by
  have config : hostConfigTaking (hostConfigWithStatic cfg none none) {} = cfg := by
    rw [hostConfigTaking_none]; rfl
  have quiet : RecvIcmp4 cfg redirect .unicast .none ipChoices.timestampOption := by
    rintro ⟨_, _, _, quoted, _⟩
    have none_ : errorQuote4 (icmp4Message (payload4 redirect)) = none := by decide +kernel
    rw [none_] at quoted; cases quoted
  refine ⟨by decide +kernel, config.symm ▸ accepted, by unfold SourceRouteAllowed4; decide +kernel, config.symm ▸ quiet,
    (fun _ is_ => nomatch is_), after.q.paths, [], ⟨⟨.inl rfl, 10#u64, rfl, ?_, ?_, ?_, ?_⟩, ?_⟩, ⟨[], rfl, .nil⟩, ?_, rfl⟩
  · decide +kernel
  · unfold IpEvolvedState.takenQuote4
    dsimp only
    split <;> rfl
  · rfl
  · rfl
  · have same : redirectHost (hostConfigWithStatic cfg none none) {} = cfg := by
      unfold redirectHost
      simp only [hostConfigTaking_none]
      rfl
    show Answer4 (redirectHost (hostConfigWithStatic cfg none none) {}) _ _ _ _ _ _ _ _ _ _
    rw [same]
    exact answer
  · intro e inside six
    cases List.mem_singleton.mp inside
    cases six

/-- The Redirect is followed: the path had no route and has one, and the step has all three. -/
theorem redirect4_followed : IpNativeRoutedStep built host event after ∧
    host.q.paths.route path = none ∧ after.q.paths.route path = some route ∧
    Explained built [] host event ∧ RoutedOwn built host after event ∧ Arrived built host event := by
  have all := redirect4_explained [] step
  exact ⟨step, by decide +kernel, by decide +kernel, all.1, all.2.1, all.2.2.1⟩

/-- The rules refuse the same step with a message. -/
theorem redirect4_followed_with_message (f : StackBoundary.Frame) :
    ¬ IpNativeRoutedStep built host event { after with q := { after.q with owed := [f] } } :=
  fun wrong => nomatch (redirect4_explained [] wrong).2.2.2 [f] rfl

end StackGlue.Poll.Redirect4Witness
