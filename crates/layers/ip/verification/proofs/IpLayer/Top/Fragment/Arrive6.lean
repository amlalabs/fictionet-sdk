import IpLayer.Top.Fragment.Gather6

/-! # An IPv6 fragment arrives

`arrive_fragment6`: what `arrive` answers and leaves for a packet whose headers the decoder reads to a Fragment
header, in the steps of the rules (`Whole.Step`), with static routes and without. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV6 IpLayerAcceptance.Runs IpLayerId4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines

set_option autoImplicit false
open scoped Classical

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- **An IPv6 fragment arrives.** The call answers, and what it answers and leaves is `Fragment6`: steps of the rules,
each with its reason. Only what an arrival may change has changed: the routes the rules hold, the IPv6 table and the Redirect
stay, and the clock is that of the call, or as before when no step has a time. -/
theorem arrive_fragment6 {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c₀ : Config} {h : Hosted}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState} (at_ : RoutedAt mem c₀ h s st)
    (now : U64) (forward : s.host.now.val ≤ (callNow now).val) (p : Slice U8) (group : Bool)
    {header : fictionet_proto_ip.ipv6.Packet} {offset : Usize}
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header))
    (fragment : header.tail = .Fragment offset) :
    ∃ a s' es st', (ipCompletionNativeLayer mem).arrive s now (.Packet (.Ipv6 p group)) = ok (a, s') ∧
      Fragment6 mem c₀ h (callNow now) (wire p.val) group st (hostIds s.host) a s' es st' ∧
      st' = { st with q := st'.q } ∧ st'.q.paths.routes = st.q.paths.routes ∧ st'.q.six = st.q.six ∧
      redirOf s'.host = redirOf s.host ∧
      ((s'.host.now = s.host.now ∧ ∀ e ∈ es, ipNativeRoutedTime c₀ e = none) ∨ s'.host.now = callNow now) := by
  obtain ⟨whole, -, -, from_, to_, -, -⟩ := decode6_readback p header decode
  have there : destination6 (wire p.val) = natBytes 16 header.destination.val := by rw [destination6_eq _ whole.1, to_]
  have again : callNow (callNow now) = callNow now := UScalar.eq_of_val_eq (by rw [callNow_val, callNow_val]; omega)
  obtain ⟨s1, at1, clock, reached, redirect, idle, -, called⟩ := at_.arrive6 forward p group
  obtain ⟨good, ours, source, mine, meant⟩ := at1.inv.ends6 whole.1 from_ to_
  rw [← at1.taken6 (clock.imp_left And.left) there] at meant
  have grouped : ((if group then .Multicast else .Unicast : fictionet_interface_packets.LinkCast) != .Unicast) = group := by
    cases group <;> simp
  by_cases both : good = true ∧ ours = true
  · obtain ⟨rfl, rfl⟩ := both
    have delivers := v6_arrive_delivers (now := callNow now) (link := if group then .Multicast else .Unicast) decode source
      mine (by rw [fragment]; nofun)
    rw [fragment] at delivers
    obtain ⟨a, s', es, st', run, post, same, routes, six, redirect', late⟩ :=
      at1.gather6 (cast := if group then .Multicast else .Unicast) (clock.imp_left And.left) reached again decode fragment
        (meant.mpr ⟨rfl, rfl⟩)
    rw [grouped] at post
    exact ⟨a, s', es, st', called.trans (delivers.trans run),
      post.after (before := []) (.idle .nil idle) (List.forall_mem_nil _) rfl, same, routes, six, redirect'.trans redirect,
      late.elim (fun stays => clock.imp (fun first => ⟨by rw [stays.1, first.2], stays.2⟩) fun at_now => stays.1.trans at_now)
        .inr⟩
  · have foreign := mt meant.mp both
    obtain ⟨before, st0, first, quiet, still, drop, left, same, routes, six, -⟩ :=
      at1.recv6 (clock.imp_left And.left) group there
        (fun _ _ => recv6_silent (fun _ _ accepted => foreign accepted.2.1) fun _ input => (foreign input.2.1).elim)
        fun _ _ => .inl (.inl (.inr (.inr (.inl (.inl foreign)))))
    refine ⟨.Done, s1, _, st0, called.trans (v6_arrive_not_ours decode source fun sends => ?_),
      .dropped (first.after idle) quiet rfl drop left, same, routes, six, redirect, ?_⟩
    · rw [mine, Bool.eq_false_iff.mpr fun is => both ⟨sends, is⟩]
    · rcases clock with ⟨-, same⟩ | at_now
      · refine still.imp (fun none_ => ⟨same, fun e inside => ?_⟩) id
        obtain ⟨rfl, -⟩ := none_
        rw [List.mem_singleton.mp inside, (routedEv_shows _ _ _ _).2.2.2.2]
        rfl
      · exact .inr at_now

end IpLayerTop
