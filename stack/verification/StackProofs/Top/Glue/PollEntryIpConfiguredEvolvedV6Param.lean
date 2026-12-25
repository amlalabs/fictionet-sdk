import IpLayer.Top.Routed.Parameter6
import StackProofs.Top.Glue.PollEntryIpNativeRouted
import StackProofs.Top.Glue.PollNativeOwedHop6

/-! # The Parameter Problem about an IPv6 packet, on the stack's own invariant

IP proves what `v6.parameter` leaves (`v6_parameter_routed`). The stack names the static router of the message, and
keeps its invariant. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}

/-- What `v6.parameter` leaves of `s` for the error `err` of the packet `p`, which the host `wide` accepts: the host
`host'` and the message `owe`, if any, by the static router `sg6`, if there is one. It goes from an address held,
whatever more `wide` counts as its own. -/
structure NativeParameter6 (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (r4 : List routes.Route4)
    (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128) (wide : HostConfig) (s : StackDriven.IpState R MB)
    (q : Whole.State) (now : U64) (cast : fictionet_interface_packets.LinkCast) (p : Slice U8) (problem : v6.Problem)
    (err : Ipv6Error) (host' : StackHost R MB) (owe : Option StackBoundary.Frame) (sg6 : Option U128)
    (q' : Whole.State) : Prop where
  run : v6.parameter (ipMem R MB) s.host now cast p problem = ok host'
  wrote : host' = withOwed s.host (hostOwed host')
  core : HostSameCore s.host host'
  route : ∀ gw, sg6 = some gw → ∃ dst, LongestPrefixRoute6 (r6.map toSpecRoute6) dst now.val (some gw.bv)
  step : TakenStep (hostConfigWithStatic wide none sg6) (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none sg6) ipChoices q
    (.reject6 now.val (wire p.val) (castOf cast != .unicast) err owe) q'
  left : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := host' } q'
  frames : ∀ redirect f, owe = some f → RoutedFrame6 c e4 e6 r6 g4 g6 redirect now.val sg6 f
  quiet : owe = none → QuietError6 (hostOf c e4 e6 g4 g6) r4 r6 q now.val (wire p.val) (castOf cast != .unicast)

/-- The Parameter Problem goes, or has a reason not to, or the ring of owed messages is full and nothing changes. -/
theorem native_v6_parameter {s : StackDriven.IpState R MB} {q : Whole.State}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (now : U64) (clock : now.val = s.host.now.val)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8) (problem : v6.Problem) (err : Ipv6Error)
    (long : 40 ≤ p.length) (version : v6Version (wire p.val) = 6)
    {wide : HostConfig} (addressed : Addressed6 wide (wire p.val))
    (wrong : Ipv6HasError (protocolConfig6 (hostOf c e4 e6 g4 g6)) (wire p.val) err)
    (code : problem.code.val ≤ 3) (report : err.report = .parameterProblem problem.code.val problem.pointer.val)
    (group : problem.group = true ↔ ∃ pos, err = .optionUnrecognized pos 2) :
    (∃ host' owe sg6 q', NativeParameter6 c e4 e6 r4 r6 g4 g6 wide s q now cast p problem err host' owe sg6 q') ∨
      (v6.parameter (ipMem R MB) s.host now cast p problem = ok s.host ∧
        s.host.icmp.len.val = s.host.icmp.count.val) := by
  classical
  refine (v6_parameter_routed _ c e4 e6 r4 r6 g4 g6 s q now cast p problem err inv.routed clock long version addressed
    wrong code report group).imp_left ?_
  rintro ⟨host', owe, made⟩
  have same : (cast != .Unicast) = (castOf cast != .unicast) := by cases cast <;> simp [castOf, bne, BEq.beq]
  have step := made.step
  have quiet := made.quiet
  rw [same] at step quiet
  have left : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := host' } _ :=
    .of_routed (made.left inv.routed (UScalar.eq_of_val_eq clock.symm))
      (by dsimp only; rw [made.core.address_limits]; exact inv.six.held_assigned)
  cases owe with
  | none =>
    exact ⟨host', none, none, _, { run := made.run, wrote := made.wrote, core := made.core, route := nofun, step, left
                                   frames := nofun, quiet }⟩
  | some f =>
    obtain ⟨-, fits, dst, goes⟩ := made.sent f rfl
    have longest := inv.routed.longest6 dst now
    refine ⟨host', some f, selectRoute6 r6 dst now, _, {
      run := made.run, wrote := made.wrote, core := made.core, left, quiet
      route := fun gw chosen => ⟨dst.bv, by rw [chosen] at longest; exact longest⟩
      step := ⟨.inl (step.1.resolve_right fun no => nomatch no.1), rfl⟩
      frames := fun redirect _ sent => ?_ }⟩
    cases sent
    exact {
      long := goes.length_ge, version := goes.version
      owed := Goes6.owed_ok (c := { c with gateway6 := router6 c r6 dst now }) goes e4 g4 g6 redirect fits
      router := fun _ chosen => selectRoute6_nonzero r6 dst now chosen
      longest := by rw [destination6_eq f.bytes goes.length_ge, goes.destination, addr6_natBytes]; exact longest }

#print axioms native_v6_parameter

end StackGlue.Poll
