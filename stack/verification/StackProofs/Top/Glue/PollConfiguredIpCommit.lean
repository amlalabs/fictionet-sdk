import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedRfc
import StackProofs.Top.Glue.PollReceivePrep

/-! Exact IP history and stack fields after native route configuration. -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_layer_ip IpLayerSend
open FictionetSpec.Ip.Host IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- A related native IP clock lies below the time sentinel. -/
theorem IpEvolvedRel.now_below_max
    {c : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six : Whole.Six} {ctor : Whole.State → Prop}
    {ip : StackDriven.IpState R MB} {log : List IpEvolvedEv} {h : List IpEv}
    (related : IpEvolvedRel c e4 g4 g6 six ctor ip log h) :
    ip.host.now.val < U64.max := by
  obtain ⟨_, _, _, _, _, _, atIp⟩ := related
  exact atIp.inv.nowBelowMax

/-- Replay either returned configuration result on the evolved IP relation. A
commit records the exact visible configuration in one event. Rejection returns
the original stack and adds no IP events. -/
theorem IpEvolvedRel.configure_result
    {c : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six : Whole.Six} {ctor : Whole.State → Prop}
    {before out : Stack R MB} {applied : Bool}
    {addrs4 : Std.Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Std.Array Cidr6 8#usize} {addrs6Len : Usize} {routing : Routing}
    {log : List IpEvolvedEv} {h : List IpEv}
    (returned : Stack.configure before addrs4 addrs4Len addrs6 addrs6Len routing = ok (applied, out))
    (related : IpEvolvedRel c e4 g4 g6 six ctor before.ip log h) :
    let six' : Whole.Six :=
      ⟨configuredOf out.ip.host.six, [], routerOf out.ip.host.six.gateway,
        routerOf out.ip.host.six.router⟩
    let event := IpEvolvedEv.commit routing.gateway4 (liveGateway6 out.ip)
      (liveAddrs4 out.ip) (liveRoutes4 out.ip) (liveRoutes6 out.ip) six'
    (applied = false → out = before) ∧
    (applied = true → IpConfiguredPostCommit before addrs6 addrs6Len routing out) ∧
    out.last_now = before.last_now ∧ out.turn = before.turn ∧
    IpEvolvedRel c e4 g4 g6 six ctor out.ip (log ++ if applied then [event] else []) h := by
  intro six' event
  have fields := stack_configure_return_fields returned
  cases applied with
  | false =>
    have same := fields.1 rfl
    subst out
    refine ⟨fun _ => rfl, ?_, rfl, rfl, ?_⟩
    · intro rejected
      cases rejected
    · simpa using related
  | true =>
    obtain ⟨c', e4', e6', routes4, routes6, state, atIp⟩ := related
    obtain ⟨next, post, after⟩ := atIp.commit_step returned
    have frame := fields.2 rfl
    refine ⟨?_, fun _ => post, frame.2.1, frame.1, ?_⟩
    · intro rejected
      cases rejected
    · exact ⟨_, _, _, _, _, next, after⟩

#print axioms stack_configure_return_fields
#print axioms IpEvolvedRel.now_below_max
#print axioms IpEvolvedRel.configure_result

end StackGlue.Poll
