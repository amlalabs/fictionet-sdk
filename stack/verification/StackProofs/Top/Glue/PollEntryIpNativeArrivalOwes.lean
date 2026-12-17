import StackProofs.Top.Glue.PollEntryIpNativePrepareStages
import StackProofs.Top.Glue.PollEntryIpNativeArrivalEchoEntry

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV4 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- A response surviving the actual settle check is ready to prepare, possibly
after unblocking the previous lower-layer deferral. -/
theorem ipNativeEvolvedAt_owes_of_fits
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64)
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (clean : IpNativeStaticRoutes4Clean e4 r4 s st.q.paths)
    (monotone : s.host.now.val ≤ callTime now)
    (left : LeftOwed (ipMem R MB) s.host (callNow now))
    (plain4 : c.any_ip = false ∨ r4 = []) :
    OwesPrepare (ipTakes R MB) s now ∨ HeldBack (ipTakes R MB) s now := by
  obtain ⟨out, after, _, _, _, post⟩ :=
    ipNativeEvolvedCleanRel_prepare_stages (plain4 := plain4) now atSt clean monotone
  cases out with
  | some head => exact Or.inl ⟨head, after, post.prep_ok⟩
  | none =>
    let cleared := { s with deferred_at := core.num.U64.MAX, retry := none }
    have unblocked : (ipTakes R MB).LayerInst.unblocked s = ok cleared :=
      IpEffect.ip_unblocked_effect (ipMem R MB) s
    have atCleared : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 cleared l h st :=
      { atSt with inv := atSt.inv.with_retry core.num.U64.MAX none }
    have cleanCleared : IpNativeStaticRoutes4Clean e4 r4 cleared st.q.paths :=
      clean.of_same_redir_routes rfl rfl
    obtain ⟨out, after, st1, st2, _, clearPost⟩ :=
      ipNativeEvolvedCleanRel_prepare_stages (plain4 := plain4) now atCleared cleanCleared monotone
    have survives : st1.q.owed ≠ [] := clearPost.owed_of_left left
    have remains : st2.q.owed ≠ [] := by
      obtain ⟨extra, shape, _⟩ := clearPost.owed_extra
      rw [shape]
      exact fun empty => survives (List.append_eq_nil_iff.mp empty).1
    have someOut := clearPost.some_of_owed rfl rfl remains
    cases out with
    | none => cases someOut
    | some head => exact Or.inr ⟨cleared, unblocked, head, after, clearPost.prep_ok⟩

/-- Local IPv4 Echo arrival on the monotone empty-route path has no caller
prepare premise. The native settle check supplies it when a response remains. -/
theorem ipNativeEvolvedAt_arrive_v4_echo_of_lt_576_empty_routes
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 [] [] s l h st)
    (monotone : s.host.now.val ≤ callTime now) (low : c₀.mtu.val < 576)
    (addressed : Addressed4 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) (castOf link))
    (localDest : ∃ e ∈ e4, e.address.val = v4Dst (wire p.val)) (unicast : link ≠ .Broadcast)
    (whole : Whole4 (wire p.val)) (icmp : v4Protocol (wire p.val) = 1)
    (valid : ChecksumVerifies (payload4 (wire p.val))) (length : 8 ≤ (payload4 (wire p.val)).length)
    (echo : byteAt (payload4 (wire p.val)) 0 = 8) (code : byteAt (payload4 (wire p.val)) 1 = 0) :
    IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv4 p link)) :=
  ipNativeEvolvedAt_arrive_v4_echo_of_lt_576 (plain4 := (.inr rfl)) now p link atSt low (Or.inl rfl) addressed localDest unicast
    whole icmp valid length echo code
    (ipNativeEvolvedAt_owes_of_fits (plain4 := (.inr rfl)) now atSt (IpNativeStaticRoutes4Clean.of_empty e4 s st.q.paths) monotone)

#print axioms ipNativeEvolvedAt_owes_of_fits
#print axioms ipNativeEvolvedAt_arrive_v4_echo_of_lt_576_empty_routes

end StackGlue.Poll
