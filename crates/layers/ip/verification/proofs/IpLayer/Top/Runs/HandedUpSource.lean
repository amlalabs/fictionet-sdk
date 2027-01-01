import IpLayer.Lemmas.Wire
import IpLayer.Top.Form.MarkedAddresses
import IpLayer.Top.Form.Rfc
import IpLayer.Top.Runs.Addresses
import IpLayer.Top.Runs.TakenStep

/-! # A datagram that IP hands to a transport came from a host outside

Not from 127.0.0.0/8 or ::1: such an address "MUST NOT appear outside a host" (RFC 1122 3.2.1.3 (g)). Nor, over IPv6, from
a group (`ipNativeRoutedRuns_source`). Only UDP is given datagrams of a host that has no address yet, which the rules judge
apart; they are left out here. -/

open FictionetSpec.Ip FictionetSpec.Ip.Host Machines

set_option autoImplicit false

namespace IpLayerTop

/-- The source of `d` is not a loopback address. Over IPv6 it is no group either. -/
def FromOutside (d : Received) : Prop :=
  (d.source.length = 4 → loopback4 d.source = false) ∧
    (d.source.length = 16 → loopback6 d.source = false ∧ multicast6 d.source = false)

section Host

variable {H host : Whole.Hosts} {ch : Whole.Choices} {cfg wide : HostConfig} {q q' : Whole.State} {e : Whole.Ev}
  {protocol : Nat} {d : Received}

private theorem step_source (step : Whole.Step cfg ch q e q')
    (up : .upward (.transport protocol d) ∈ (Whole.whole H ch).up e) (other : protocol ≠ 17) :
    FromOutside d := by
  have whole {p link timestamps} (took : Recv4 cfg p link (.transport protocol d) timestamps) :
      FromOutside d := by
    obtain ⟨⟨_, _, ⟨_, valid, _⟩, _⟩, _, _, _, _, _, _, _, rfl⟩ := took
    simp only [validSource4InProfile, validSource4, Bool.and_eq_true, Bool.not_eq_true'] at valid
    refine ⟨fun _ => valid.1.2, fun six => ?_⟩
    simp only [received4, source4, slice, List.length_take] at six
    omega
  have six {p group} (took : Recv6 cfg p group (.transport protocol d)) : FromOutside d := by
    obtain ⟨_, ⟨⟨long, _⟩, ⟨_, _, group, loop, _⟩, _⟩, _, _, _, _, _, _, _, _, rfl⟩ := took
    refine ⟨fun four => ?_, fun _ => ⟨loop, group⟩⟩
    simp only [received6, source6, slice, List.length_take, List.length_drop] at four
    omega
  cases e with
  | recv4 _ _ out =>
    cases out <;> obtain _ | ⟨_, ⟨⟩⟩ := up
    obtain ⟨⟨_, took | ⟨_, udp, _⟩, _⟩ | ⟨_, none_⟩, _⟩ := step
    · exact whole took
    · exact (other udp).elim
    · cases none_
  | completeReasm4 _ _ _ out =>
    cases out <;> obtain _ | ⟨_, ⟨⟩⟩ := up
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, took, _⟩ := step
    exact whole took
  | recv6 _ _ out =>
    cases out <;> obtain _ | ⟨_, ⟨⟩⟩ := up
    obtain ⟨⟨took, _⟩ | ⟨_, none_, _⟩, _⟩ := step
    · exact six took
    · cases none_
  | completeReasm6 _ _ _ out =>
    cases out <;> obtain _ | ⟨_, ⟨⟩⟩ := up
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, took, _⟩ := step
    exact six took
  | icmp4 _ _ _ out =>
    cases out <;> obtain _ | ⟨_, ⟨⟩⟩ := up
    exact step.2.2.1.elim
  | completeReasmIcmp4 _ _ _ _ out =>
    cases out <;> obtain _ | ⟨_, ⟨⟩⟩ := up
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, took, _⟩ := step
    exact took.elim
  | icmp6 _ _ _ out act =>
    cases out <;> obtain _ | ⟨_, ⟨⟩⟩ := up
    cases act <;> first | exact step.1.elim | cases step.1
  | completeReasmIcmp6 _ _ _ _ out act =>
    cases out <;> obtain _ | ⟨_, ⟨⟩⟩ := up
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, took, _⟩ := step
    cases act <;> first | exact took.elim | cases took
  | send4 _ _ _ _ _ result | send6 _ _ _ result => cases result <;> obtain _ | ⟨_, ⟨⟩⟩ := up
  | setReassemblyTimeout _ ok => cases ok <;> obtain _ | ⟨_, ⟨⟩⟩ := up
  | _ => obtain _ | ⟨_, ⟨⟩⟩ := up

private theorem hostStep_source (step : Whole.HostStep host ch q e q')
    (up : .upward (.transport protocol d) ∈ (Whole.whole H ch).up e) (other : protocol ≠ 17) :
    FromOutside d := by
  by_cases anew : e.Reconfig
  · cases e <;> first | exact anew.elim | cases up
  · exact step_source ((Whole.hostStep_iff anew).1 step) up other

private theorem takenStep_source (step : TakenStep wide cfg ch q e q')
    (up : .upward (.transport protocol d) ∈ (Whole.whole H ch).up e) (other : protocol ≠ 17) :
    FromOutside d := by
  cases plain : sendsError6 e with
  | false => exact step_source (takenStep_plain plain step) up other
  | true => cases e <;> cases plain <;> cases up

end Host

variable {c₀ : fictionet_layer_ip.Config} {st st' : IpEvolvedState} {protocol : Nat} {d : Received}

private theorem ipNativeRoutedStep_source {e : IpNativeRoutedEv} (step : IpNativeRoutedStep c₀ st e st')
    (up : .upward (.transport protocol d) ∈ ipNativeRoutedUp c₀ e) (other : protocol ≠ 17) :
    FromOutside d := by
  cases e with
  | evolved e =>
    replace step := step.1
    cases e with
    | normal =>
      obtain ⟨⟨_, _, ⟨_, step, rfl⟩, rfl⟩, -⟩ := step
      exact hostStep_source step up other
    | routed =>
      obtain ⟨_, _, _, _, _, _, ⟨_, step, rfl⟩, rfl⟩ := step
      exact step_source step up other
    | taken =>
      obtain ⟨_, _, _, _, _, _, _, ⟨_, step, rfl⟩, rfl⟩ := step
      exact takenStep_source step up other
    | routedWrap4 => obtain ⟨_, _, _, _, _, _, _, rfl, -⟩ := step; cases up
    | routedWrap6 => obtain ⟨_, _, _, _, rfl, -⟩ := step; cases up
    | setting change =>
      cases change with
      | timeout _ ok => cases ok <;> obtain _ | ⟨_, ⟨⟩⟩ := up
      | _ => cases up
    | _ => cases up
  | inHost => obtain ⟨_, _, move, -⟩ := step.inside; exact takenStep_source move.step up other
  | _ => cases up

/-- In every run, a datagram that IP hands to a transport other than UDP came from outside. -/
theorem ipNativeRoutedRuns_source {e4₀ : List fictionet_layer_ip.Cidr4} {g4 : List Aeneas.Std.U32}
    {g6 : List Aeneas.Std.U128} {six₀ : StartSix} {log : List IpNativeRoutedEv}
    (runs : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log st)
    (up : .upward (.transport protocol d) ∈ log.flatMap (ipNativeRoutedUp c₀)) (other : protocol ≠ 17) :
    FromOutside d := by
  induction runs with
  | nil => cases up
  | snoc _ step ih =>
    rw [List.flatMap_append, List.flatMap_singleton] at up
    exact (List.mem_append.mp up).elim ih (ipNativeRoutedStep_source step · other)

section ZeroDestination

variable {H host : Whole.Hosts} {ch : Whole.Choices} {cfg wide : HostConfig} {q q' : Whole.State} {e : Whole.Ev}

private theorem step_zero_destination_broadcast (step : Whole.Step cfg ch q e q')
    (up : .upward (.transport protocol d) ∈ (Whole.whole H ch).up e) (other : protocol ≠ 17)
    (zero : d.destination = [0, 0, 0, 0]) : d.directedBroadcast = true := by
  have whole {p link timestamps} (took : Recv4 cfg p link (.transport protocol d) timestamps) :
      d.directedBroadcast = true := by
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := took
    simp only [received4] at zero ⊢
    rw [zero]
    simp [zero4]
  have six {p group} (took : Recv6 cfg p group (.transport protocol d)) : d.directedBroadcast = true := by
    obtain ⟨_, ⟨⟨long, _⟩, _, _⟩, _, _, _, _, _, _, _, _, rfl⟩ := took
    have len : (received6 cfg p _ group _ _).destination.length = 4 := congrArg List.length zero
    simp only [received6, destination6, slice, List.length_take, List.length_drop] at len
    omega
  cases e with
  | recv4 _ _ out =>
    cases out <;> obtain _ | ⟨_, ⟨⟩⟩ := up
    obtain ⟨⟨_, took | ⟨_, udp, _⟩, _⟩ | ⟨_, none_⟩, _⟩ := step
    · exact whole took
    · exact (other udp).elim
    · cases none_
  | completeReasm4 _ _ _ out =>
    cases out <;> obtain _ | ⟨_, ⟨⟩⟩ := up
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, took, _⟩ := step
    exact whole took
  | recv6 _ _ out =>
    cases out <;> obtain _ | ⟨_, ⟨⟩⟩ := up
    obtain ⟨⟨took, _⟩ | ⟨_, none_, _⟩, _⟩ := step
    · exact six took
    · cases none_
  | completeReasm6 _ _ _ out =>
    cases out <;> obtain _ | ⟨_, ⟨⟩⟩ := up
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, took, _⟩ := step
    exact six took
  | icmp4 _ _ _ out =>
    cases out <;> obtain _ | ⟨_, ⟨⟩⟩ := up
    exact step.2.2.1.elim
  | completeReasmIcmp4 _ _ _ _ out =>
    cases out <;> obtain _ | ⟨_, ⟨⟩⟩ := up
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, took, _⟩ := step
    exact took.elim
  | icmp6 _ _ _ out act =>
    cases out <;> obtain _ | ⟨_, ⟨⟩⟩ := up
    cases act <;> first | exact step.1.elim | cases step.1
  | completeReasmIcmp6 _ _ _ _ out act =>
    cases out <;> obtain _ | ⟨_, ⟨⟩⟩ := up
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, took, _⟩ := step
    cases act <;> first | exact took.elim | cases took
  | send4 _ _ _ _ _ result | send6 _ _ _ result => cases result <;> obtain _ | ⟨_, ⟨⟩⟩ := up
  | setReassemblyTimeout _ ok => cases ok <;> obtain _ | ⟨_, ⟨⟩⟩ := up
  | _ => obtain _ | ⟨_, ⟨⟩⟩ := up

private theorem hostStep_zero_destination_broadcast (step : Whole.HostStep host ch q e q')
    (up : .upward (.transport protocol d) ∈ (Whole.whole H ch).up e) (other : protocol ≠ 17)
    (zero : d.destination = [0, 0, 0, 0]) : d.directedBroadcast = true := by
  by_cases anew : e.Reconfig
  · cases e <;> first | exact anew.elim | cases up
  · exact step_zero_destination_broadcast ((Whole.hostStep_iff anew).1 step) up other zero

private theorem takenStep_zero_destination_broadcast (step : TakenStep wide cfg ch q e q')
    (up : .upward (.transport protocol d) ∈ (Whole.whole H ch).up e) (other : protocol ≠ 17)
    (zero : d.destination = [0, 0, 0, 0]) : d.directedBroadcast = true := by
  cases plain : sendsError6 e with
  | false => exact step_zero_destination_broadcast (takenStep_plain plain step) up other zero
  | true => cases e <;> cases plain <;> cases up

private theorem step_zero_destination6 (step : Whole.Step cfg ch q e q')
    (up : .upward (.transport protocol d) ∈ (Whole.whole H ch).up e) (other : protocol ≠ 17)
    (zero : d.destination = FictionetSpec.Ip.natBytes 16 0) : cfg.own6 (FictionetSpec.Ip.natBytes 16 0) = true := by
  have whole {p link timestamps} (took : Recv4 cfg p link (.transport protocol d) timestamps) :
      cfg.own6 (FictionetSpec.Ip.natBytes 16 0) = true := by
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := took
    have len : (received4 cfg p link _ _).destination.length = 16 := congrArg List.length zero
    simp only [received4, destination4, slice, List.length_take, List.length_drop] at len
    omega
  have six {p group} (took : Recv6 cfg p group (.transport protocol d)) :
      cfg.own6 (FictionetSpec.Ip.natBytes 16 0) = true := by
    obtain ⟨_, ⟨_, ⟨_, ownOrMc, _⟩, _⟩, _, _, _, _, _, _, _, _, rfl⟩ := took
    simp only [received6] at zero
    rw [zero] at ownOrMc
    have notMc : multicast6 (FictionetSpec.Ip.natBytes 16 0) = false := by decide
    simpa only [notMc, Bool.false_and, Bool.or_false] using ownOrMc
  cases e with
  | recv4 _ _ out =>
    cases out <;> obtain _ | ⟨_, ⟨⟩⟩ := up
    obtain ⟨⟨_, took | ⟨_, udp, _⟩, _⟩ | ⟨_, none_⟩, _⟩ := step
    · exact whole took
    · exact (other udp).elim
    · cases none_
  | completeReasm4 _ _ _ out =>
    cases out <;> obtain _ | ⟨_, ⟨⟩⟩ := up
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, took, _⟩ := step
    exact whole took
  | recv6 _ _ out =>
    cases out <;> obtain _ | ⟨_, ⟨⟩⟩ := up
    obtain ⟨⟨took, _⟩ | ⟨_, none_, _⟩, _⟩ := step
    · exact six took
    · cases none_
  | completeReasm6 _ _ _ out =>
    cases out <;> obtain _ | ⟨_, ⟨⟩⟩ := up
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, took, _⟩ := step
    exact six took
  | icmp4 _ _ _ out =>
    cases out <;> obtain _ | ⟨_, ⟨⟩⟩ := up
    exact step.2.2.1.elim
  | completeReasmIcmp4 _ _ _ _ out =>
    cases out <;> obtain _ | ⟨_, ⟨⟩⟩ := up
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, took, _⟩ := step
    exact took.elim
  | icmp6 _ _ _ out act =>
    cases out <;> obtain _ | ⟨_, ⟨⟩⟩ := up
    cases act <;> first | exact step.1.elim | cases step.1
  | completeReasmIcmp6 _ _ _ _ out act =>
    cases out <;> obtain _ | ⟨_, ⟨⟩⟩ := up
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, took, _⟩ := step
    cases act <;> first | exact took.elim | cases took
  | send4 _ _ _ _ _ result | send6 _ _ _ result => cases result <;> obtain _ | ⟨_, ⟨⟩⟩ := up
  | setReassemblyTimeout _ ok => cases ok <;> obtain _ | ⟨_, ⟨⟩⟩ := up
  | _ => obtain _ | ⟨_, ⟨⟩⟩ := up

private theorem hostStep_zero_destination6 (step : Whole.HostStep host ch q e q')
    (up : .upward (.transport protocol d) ∈ (Whole.whole H ch).up e) (other : protocol ≠ 17)
    (zero : d.destination = FictionetSpec.Ip.natBytes 16 0) : (host.now q).own6 (FictionetSpec.Ip.natBytes 16 0) = true := by
  by_cases anew : e.Reconfig
  · cases e <;> first | exact anew.elim | cases up
  · exact step_zero_destination6 ((Whole.hostStep_iff anew).1 step) up other zero

private theorem takenStep_zero_destination6 (step : TakenStep wide cfg ch q e q')
    (up : .upward (.transport protocol d) ∈ (Whole.whole H ch).up e) (other : protocol ≠ 17)
    (zero : d.destination = FictionetSpec.Ip.natBytes 16 0) : wide.own6 (FictionetSpec.Ip.natBytes 16 0) = true := by
  cases plain : sendsError6 e with
  | false => exact step_zero_destination6 (takenStep_plain plain step) up other zero
  | true => cases e <;> cases plain <;> cases up

end ZeroDestination

private theorem ipNativeRoutedStep_zero_destination_broadcast {e : IpNativeRoutedEv}
    (step : IpNativeRoutedStep c₀ st e st')
    (up : .upward (.transport protocol d) ∈ ipNativeRoutedUp c₀ e) (other : protocol ≠ 17)
    (zero : d.destination = [0, 0, 0, 0]) : d.directedBroadcast = true := by
  cases e with
  | evolved e =>
    replace step := step.1
    cases e with
    | normal =>
      obtain ⟨⟨_, _, ⟨_, step, rfl⟩, rfl⟩, -⟩ := step
      exact hostStep_zero_destination_broadcast step up other zero
    | routed =>
      obtain ⟨_, _, _, _, _, _, ⟨_, step, rfl⟩, rfl⟩ := step
      exact step_zero_destination_broadcast step up other zero
    | taken =>
      obtain ⟨_, _, _, _, _, _, _, ⟨_, step, rfl⟩, rfl⟩ := step
      exact takenStep_zero_destination_broadcast step up other zero
    | routedWrap4 => obtain ⟨_, _, _, _, _, _, _, rfl, -⟩ := step; cases up
    | routedWrap6 => obtain ⟨_, _, _, _, rfl, -⟩ := step; cases up
    | setting change =>
      cases change with
      | timeout _ ok => cases ok <;> obtain _ | ⟨_, ⟨⟩⟩ := up
      | _ => cases up
    | _ => cases up
  | inHost => obtain ⟨_, _, move, -⟩ := step.inside; exact takenStep_zero_destination_broadcast move.step up other zero
  | _ => cases up

/-- In every run, an IPv4 datagram IP hands to a transport other than UDP whose destination is
0.0.0.0 is marked as a directed broadcast (RFC 1122 3.2.1.3 and 3.3.6). -/
theorem ipNativeRoutedRuns_zero_destination_broadcast
    {c₀ : fictionet_layer_ip.Config} {e4₀ : List fictionet_layer_ip.Cidr4}
    {g4 : List Aeneas.Std.U32} {g6 : List Aeneas.Std.U128} {six₀ : StartSix}
    {log : List IpNativeRoutedEv} {st : IpEvolvedState}
    {protocol : Nat} {d : FictionetSpec.Ip.Host.Received}
    (runs : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log st)
    (up : .upward (.transport protocol d) ∈ log.flatMap (ipNativeRoutedUp c₀))
    (other : protocol ≠ 17)
    (zero : d.destination = [0, 0, 0, 0]) :
    d.directedBroadcast = true := by
  induction runs with
  | nil => cases up
  | snoc _ step ih =>
    rw [List.flatMap_append, List.flatMap_singleton] at up
    exact (List.mem_append.mp up).elim ih (ipNativeRoutedStep_zero_destination_broadcast step · other zero)

/-- The unspecified address is none that a host takes in. -/
private theorem taking_unspecified6 {address : TakenAddress} {at_ : Aeneas.Std.U64} {p : Option (List UInt8)}
    (taking : st.Taking c₀ at_ address p)
    (own : (hostConfigTaking (st.hostConfig c₀) address).own6 (FictionetSpec.Ip.natBytes 16 0) = true) :
    (st.hostConfig c₀).own6 (FictionetSpec.Ip.natBytes 16 0) = true := by
  simp only [hostConfigTaking, Bool.or_eq_true] at own
  refine own.resolve_right fun named => ?_
  obtain ⟨ownAddr, isSome, eqBytes⟩ := (Option.any_eq_true _ _).mp named
  have takes := (taking.v6 ownAddr isSome).1
  simp only [IpEvolvedState.takes6, unicastSource6, Bool.and_eq_true, bne_iff_ne] at takes
  obtain ⟨⟨⟨_, ⟨nz, _⟩, _⟩, _⟩, _⟩ := takes
  exact nz (IpLayerWire.natBytes16_inj ownAddr.val 0 ownAddr.hBounds (Nat.two_pow_pos 128) (beq_iff_eq.mp eqBytes).symm)

private theorem ipNativeRoutedStep_zero_destination6 {e : IpNativeRoutedEv}
    (step : IpNativeRoutedStep c₀ st e st')
    (up : .upward (.transport protocol d) ∈ ipNativeRoutedUp c₀ e) (other : protocol ≠ 17)
    (zero : d.destination = FictionetSpec.Ip.natBytes 16 0) :
    (st.hostConfig c₀).own6 (FictionetSpec.Ip.natBytes 16 0) = true := by
  cases e with
  | evolved e =>
    replace step := step.1
    cases e with
    | normal =>
      obtain ⟨⟨_, _, ⟨_, step, rfl⟩, rfl⟩, -⟩ := step
      simpa [IpEvolvedState.hostConfig, Whole.Hosts.now] using hostStep_zero_destination6 step up other zero
    | routed =>
      obtain ⟨_, _, _, _, _, _, ⟨_, step, rfl⟩, rfl⟩ := step
      simpa [hostConfigWithStatic] using step_zero_destination6 step up other zero
    | taken =>
      obtain ⟨_, _, _, taking, _, _, _, ⟨_, step, rfl⟩, rfl⟩ := step
      exact taking_unspecified6 taking (takenStep_zero_destination6 step up other zero :)
    | routedWrap4 => obtain ⟨_, _, _, _, _, _, _, rfl, -⟩ := step; cases up
    | routedWrap6 => obtain ⟨_, _, _, _, rfl, -⟩ := step; cases up
    | setting change =>
      cases change with
      | timeout _ ok => cases ok <;> obtain _ | ⟨_, ⟨⟩⟩ := up
      | _ => cases up
    | _ => cases up
  | inHost =>
    obtain ⟨_, _, move, -⟩ := step.inside
    have ⟨_, taking⟩ := move.taking
    have own := takenStep_zero_destination6 move.step up other zero
    exact taking_unspecified6 taking (by unfold sizesInside at own; split at own <;> exact own)
  | _ => cases up

private theorem configured_from_commit {e4₀ : List fictionet_layer_ip.Cidr4} {g4 : List Aeneas.Std.U32}
    {g6 : List Aeneas.Std.U128} {six₀ : StartSix} {log : List IpNativeRoutedEv} {st : IpEvolvedState}
    {a : List UInt8} (runs : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log st)
    (none_ : six₀.table.configured = [])
    (mem : ∃ entry ∈ st.q.six.configured, entry.cidr.1 = a) :
    ∃ change, .evolved (.commit change) ∈ log ∧ ∃ entry ∈ change.six.configured, entry.cidr.1 = a := by
  induction runs with
  | nil init =>
    obtain ⟨entry, inCfg, _⟩ := mem
    obtain ⟨-, -, -, -, -, -, -, ⟨six, -⟩, -⟩ := init
    simp only [hostsOfConfig] at six
    rw [six, none_] at inCfg
    cases inCfg
  | snoc _ step ih =>
    rcases ipNativeRoutedStep_addresses step with ⟨change, rfl, -, sixEq⟩ | ⟨-, cfgEq, -⟩
    · exact ⟨change, List.mem_append_right _ List.mem_cons_self, sixEq ▸ mem⟩
    · obtain ⟨entry, inCfg, eqA⟩ := mem
      have inMap := cfgEq ▸ List.mem_map_of_mem (f := Whole.SixEntry.cidr) inCfg
      obtain ⟨entry', inBefore, eqCidr⟩ := List.mem_map.mp inMap
      obtain ⟨change, inLog, found⟩ := ih ⟨entry', inBefore, (congrArg Prod.fst eqCidr).trans eqA⟩
      exact ⟨change, List.mem_append_left _ inLog, found⟩

private theorem own6_mem_held {st : IpEvolvedState} {a : List UInt8}
    (own : (st.hostConfig c₀).own6 a = true) : ∃ cidr ∈ st.q.six.held, a = cidr.1 := by
  change st.q.six.held.any (fun e => a == e.1) = true at own
  obtain ⟨cidr, inHeld, eq⟩ := List.any_eq_true.mp own
  exact ⟨cidr, inHeld, beq_iff_eq.mp eq⟩

/-- In every run starting with no IPv6 addresses, an IPv6 datagram IP hands to a transport other
than UDP has `::` as its destination only if some configuration on the log configured `::`. -/
theorem ipNativeRoutedRuns_zero_destination6
    {c₀ : fictionet_layer_ip.Config} {e4₀ : List fictionet_layer_ip.Cidr4}
    {g4 : List Aeneas.Std.U32} {g6 : List Aeneas.Std.U128} {six₀ : StartSix}
    {log : List IpNativeRoutedEv} {st : IpEvolvedState}
    {protocol : Nat} {d : FictionetSpec.Ip.Host.Received}
    (runs : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log st)
    (none_ : six₀.table.held = [] ∧ six₀.table.configured = [])
    (up : .upward (.transport protocol d) ∈ log.flatMap (ipNativeRoutedUp c₀))
    (other : protocol ≠ 17)
    (zero : d.destination = FictionetSpec.Ip.natBytes 16 0) :
    ∃ change, .evolved (.commit change) ∈ log ∧
      ∃ entry ∈ change.six.configured, entry.cidr.1 = FictionetSpec.Ip.natBytes 16 0 := by
  induction runs with
  | nil => cases up
  | snoc before step ih =>
    rw [List.flatMap_append, List.flatMap_singleton] at up
    rcases List.mem_append.mp up with old | new
    · obtain ⟨change, inLog, found⟩ := ih old
      exact ⟨change, List.mem_append_left _ inLog, found⟩
    · obtain ⟨cidr, inHeld, eqBytes⟩ := own6_mem_held (ipNativeRoutedStep_zero_destination6 step new other zero)
      obtain ⟨entry, inCfg, eqCidr, -⟩ := held_marked before none_.1 cidr inHeld
      obtain ⟨change, inLog, found⟩ :=
        configured_from_commit before none_.2 ⟨entry, inCfg, eqCidr.trans eqBytes.symm⟩
      exact ⟨change, List.mem_append_left _ inLog, found⟩

end IpLayerTop
