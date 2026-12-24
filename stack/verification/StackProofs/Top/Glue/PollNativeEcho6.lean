import StackProofs.Top.Glue.PollNativeEchoAnswer6
import StackProofs.Top.Glue.PollNativeIcmpMessage6

/-! # An Echo Request

The host answers it, or has a reason for not doing so: the asker has no address to answer to, or no first
hop, or the reply is longer than its path takes, or the request is to a group and the host has no address to
answer from. The reply goes to a first hop of its own path. So the event of the arrival is accounted for. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerTop IpLayerV6 IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32}
  {g6 : List U128} {r4 : List routes.Route4} {r6 : List routes.Route6}

/-- **The answer to an Echo Request, or its absence, is accounted for.**
`clean`: with static routes to IPv6 networks the host has no IPv6 route from elsewhere. -/
theorem echo6_accounted {s : StackDriven.IpState R MB} {q : Whole.State} {st st' : IpEvolvedState}
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q) {now : U64} {link : fictionet_interface_packets.LinkCast}
    {p : Slice U8} {address : Option U128} {mc : Bool} {t : U64} (past : List Nat)
    (post : RoutedIcmpV6Post c e4 e6 r4 r6 g4 g6 s q now link p (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := address }))
    (host : ({ st with q := q } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (routes4 : st.routes4 = r4) (routes6 : st.routes6 = r6) (aged : q.aged = s.host.now.val)
    (clean : IpNativeStaticRoutes6Clean r6 q.paths) (fits : ({ v6 := address } : TakenAddress).Fits6 e6)
    (echo : EchoRequest6 (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := address }) (wire p.val))
    (step : IpNativeRoutedStep c₀ { st with q := q }
      (arrivalEv6 (.icmp6 now.val (wire p.val) mc post.out post.action post.owe) t address post.sg6) st') :
    Accounted c₀ past { st with q := q }
      (arrivalEv6 (.icmp6 now.val (wire p.val) mc post.out post.action post.owe) t address post.sg6) st' := by
  subst routes4 routes6
  obtain ⟨event, taken⟩ := arrivalEv6_reading (.icmp6 now.val (wire p.val) mc post.out post.action post.owe) t address post.sg6
  obtain ⟨at_, _, _, facts⟩ := step_icmp6_facts (arrivalEv6_own_step step (by simp [Whole.Ev.Reconfig]))
  rw [host] at facts
  have accepted : Accepted6 (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := address }) (wire p.val) 58 at_ :=
    ⟨facts.accepted.1, facts.accepted.2.1, by
      rw [← facts.accepted.2.2, walkFrom_same (cfg := hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := address })
        (other := hostConfigWithStatic (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := address }) none post.sg6) rfl rfl]⟩
  have owes : st'.q.owed = q.owed ++ post.owe := by rw [facts.state_eq]
  obtain ⟨went, absent⟩ := echo6_answer (q := q) (r4 := st.routes4) inv.paths clean fits accepted facts.answer rfl echo
    (fun none_ => post.silent at_ none_ accepted)
    (fun out made => by rw [aged]; exact post.reply out at_ made accepted) fun some_ => by
      have counted := post.inv.owed.frames_len
      have most := post.inv.owed.len_le
      have ring := post.inv.ringFrozen
      have more := List.length_pos_iff.mpr some_
      simp only [List.length_append] at counted
      dsimp only at counted most ring
      omega
  refine ⟨?_, fun _ more added f member => ⟨q.aged, .inl rfl, ?_⟩, ?_⟩
  · simp only [StackAccept.Explained, event]
  · obtain rfl : more = post.owe := List.append_cancel_left (added.symm.trans owes)
    rw [ite_eq_left (show StackAccept.version f.bytes = 6 from (went f member).1), taken, host]
    exact (went f member).2
  · simp only [StackAccept.Arrived, event, taken, Told6]
    rw [host]
    exact ⟨not_dropped6 accepted.1 accepted.2.1 (.inl ⟨_, _, accepted.2.2⟩)
      inv.loopback post.short, fun _ => absent⟩

#print axioms echo6_accounted

end StackGlue.Poll
