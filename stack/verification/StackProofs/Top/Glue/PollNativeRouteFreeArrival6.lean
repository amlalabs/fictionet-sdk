import IpLayer.Top.Fragment.Arrive6
import IpLayer.Top.Routed.Echo6
import IpLayer.Top.Routed.Icmp6
import IpLayer.Top.Routed.Transport6
import IpLayer.Top.Routed.Wrong6
import StackProofs.Top.Glue.PollNativeRouteFreeHeld

/-! # Any IPv6 packet arrives, on a host with no static route

On a link of any MTU, by IP's own theorem on each kind of packet. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV6 IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
  {six₀ : StartSix} {ctor : Whole.State → Prop} {s : StackDriven.IpState R MB} {l : List IpEvolvedEv}
  {h : List IpEv} {st : IpEvolvedState} {now : U64} {p : Slice U8}
  {header : fictionet_proto_ip.ipv6.Packet} {offset : Usize}

/-- A fragment arrives. -/
theorem IpNativeEvolvedAt.arrive_fragment (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 [] [] s l h st)
    (admitted : s.host.now.val ≤ callTime now) (group : Bool)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header)) (fragment : header.tail = .Fragment offset) :
    IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv6 p group)) := by
  obtain ⟨a, s', es, _, actual, post, keeps, _, table, _, clock⟩ :=
    arrive_fragment6 atSt.routedAt now ((callNow_val now).symm ▸ admitted) p group decode fragment
  obtain ⟨q', rfl⟩ : ∃ q', _ = { st with q := q' } := ⟨_, keeps⟩
  have shown := post.shows
  have run := runs_step_mem post.run fun _ _ _ _ one => one.1
  have tells : Tells c₀ h [.below (.Packet (.Ipv6 p group))] es :=
    ⟨shown.below.trans (by simp [tookBelow, RfcFormIpReading.ipReading, ipWire_eq_ev]),
      List.flatMap_eq_nil_iff.mpr shown.above, List.flatMap_eq_nil_iff.mpr shown.up ▸ .nil,
      List.flatMap_eq_nil_iff.mpr shown.down ▸ .nil⟩
  rcases post.arrival with ⟨rfl, left⟩ | ⟨rfl, holds, e, inside, stamped⟩
  · obtain ⟨fs, _, here, at_, onTime, -⟩ := atSt.close_arrival admitted actual post.events run tells left table
      shown.timed (clock.imp_left fun ⟨same, untimed⟩ => ⟨same, congrArg (·.q) (post.still untimed), untimed⟩)
    exact ⟨.Done, s', actual, trivial, .inl ⟨fs, fun _ => ⟨_, _, _, _, _, _, here⟩, at_, onTime, nofun, nofun⟩⟩
  · obtain ⟨fs, at_, onTime, held⟩ := atSt.held_arrival admitted actual post.events run tells
      (takenFor6_free atSt.routes6Eq (callNow now) ▸ holds) table shown.timed
      (clock.resolve_left fun ⟨_, untimed⟩ => by cases (untimed e inside).symm.trans stamped)
    exact ⟨.Held, s', actual, trivial, .inl ⟨fs, fun no => absurd rfl no, at_, onTime, fun _ => held, nofun⟩⟩

/-- A packet with an error in its headers arrives, or one with IPsec. -/
theorem IpNativeEvolvedAt.arrive_wrong (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 [] [] s l h st)
    (admitted : s.host.now.val ≤ callTime now) (group : Bool)
    {decoded : core.result.Result fictionet_proto_ip.ipv6.Packet fictionet_proto_ip.ipv6.Error}
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok decoded) (ipsec : ∀ header, decoded = .Ok header → ∃ protocol at_, header.tail = .Ipsec protocol at_) :
    IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv6 p group)) := by
  obtain ⟨s', actual, ⟨_, _, _, answered, kind⟩ | waits⟩ :=
    arrive_wrong6 atSt.routedAt now ((callNow_val now).symm ▸ admitted) p group decode ipsec
  · refine atSt.arrives_answered admitted actual answered ?_ (.inl ⟨rfl, ?_⟩) <;>
      rcases kind with rfl | ⟨_, _, _, rfl⟩
    exacts [.inl ⟨_, rfl⟩, .inr (.inr ⟨_, _, rfl⟩), rfl, rfl]
  · obtain ⟨e, error, _⟩ := waits.asks
    rw [atSt.hostConfig_eq, atSt.takes_none] at error
    exact atSt.arrives_unanswered admitted actual waits (.inr ⟨e, error⟩)

/-- An ICMPv6 message arrives. -/
theorem IpNativeEvolvedAt.arrive_icmp (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 [] [] s l h st)
    (admitted : s.host.now.val ≤ callTime now) (group : Bool)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header)) (upper : header.tail = .Upper 58#u8 offset) :
    IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv6 p group)) := by
  by_cases request : byteAt (wire p.val) offset.val = 128
  · obtain ⟨s', actual, ⟨_, _, _, _, answered, kind⟩ | waits⟩ :=
      arrive_echo6 atSt.routedAt now ((callNow_val now).symm ▸ admitted) p group decode upper request
    · refine atSt.arrives_answered admitted actual answered ?_ (.inl ⟨rfl, ?_⟩) <;> rcases kind with rfl | ⟨_, _, rfl⟩
      exacts [.inl ⟨_, rfl⟩, .inr (.inl ⟨_, _, _, rfl⟩), rfl, rfl]
    · obtain ⟨addressed, position, walk, whole, -⟩ := waits.asks
      rw [atSt.hostConfig_eq, atSt.takes_none] at addressed walk
      exact atSt.arrives_unanswered admitted actual waits (.inl ⟨position, whole, addressed, walk⟩)
  · obtain ⟨a, s', _, _, _, _, actual, answered, -, ⟨rfl, kind⟩ | ⟨protocol, e, out, act, rfl, reads, rfl⟩⟩ :=
      arrive_icmp6 atSt.routedAt now ((callNow_val now).symm ▸ admitted) p group decode upper request
    · refine atSt.arrives_answered admitted actual answered ?_ (.inl ⟨rfl, ?_⟩) <;> rcases kind with rfl | ⟨_, rfl⟩
      exacts [.inl ⟨_, rfl⟩, .inr (.inl ⟨_, _, _, rfl⟩), rfl, rfl]
    · refine atSt.arrives_answered admitted actual answered (.inr (.inl ⟨_, _, _, rfl⟩)) (.inr ⟨_, _, rfl, reads, ?_,
        ⟨⟨_, rfl⟩, nofun⟩, fun _ _ _ => nofun⟩)
      cases out with
      | error => rfl
      | none | transport => exact reads.elim

/-- **Any IPv6 packet arrives.** -/
theorem IpNativeEvolvedAt.arrive_v6 (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 [] [] s l h st)
    (now : U64) (p : Slice U8) (group : Bool) (admitted : s.host.now.val ≤ callTime now) :
    IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv6 p group)) := by
  obtain ⟨decoded, decode, _⟩ := ok_of_spec (Ipv6Walk.ipv6_packet_decode p)
  have transport {header : fictionet_proto_ip.ipv6.Packet} (is_ : decoded = .Ok header)
      (tail : (∃ offset, header.tail = .NoNext offset) ∨
        ∃ protocol offset, header.tail = .Upper protocol offset ∧ protocol ≠ 58#u8) :
      IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv6 p group)) := by
    obtain ⟨a, s', _, _, actual, answered, told⟩ :=
      arrive_transport6 atSt.routedAt now ((callNow_val now).symm ▸ admitted) p group (is_ ▸ decode) tail
    refine atSt.arrives_answered admitted actual answered (.inl ⟨_, rfl⟩) ?_
    rcases told with ⟨rfl, rfl⟩ | ⟨protocol, d, record, rfl, rfl, reads, -, -, ⟨position, accepted⟩, short⟩
    · exact .inl ⟨rfl, rfl⟩
    · rw [show Hosted.host _ = hostOf c e4 e6 st.groups4 st.groups6 from rfl, atSt.takes_none] at accepted
      exact .inr ⟨_, _, rfl, reads, rfl,
        ⟨⟨_, rfl⟩, fun _ _ same => by cases same; exact ⟨⟨_, _, accepted⟩, short⟩⟩, nofun⟩
  cases decoded with
  | Err => exact atSt.arrive_wrong admitted group decode nofun
  | Ok header =>
    cases tail : header.tail with
    | Fragment => exact atSt.arrive_fragment admitted group decode tail
    | Ipsec => exact atSt.arrive_wrong admitted group decode fun _ same => by cases same; exact ⟨_, _, tail⟩
    | NoNext => exact transport rfl (.inl ⟨_, tail⟩)
    | Upper protocol =>
      by_cases control : protocol = 58#u8
      · exact atSt.arrive_icmp admitted group decode (control ▸ tail)
      · exact transport rfl (.inr ⟨_, _, tail, control⟩)

#print axioms IpNativeEvolvedAt.arrive_fragment
#print axioms IpNativeEvolvedAt.arrive_wrong
#print axioms IpNativeEvolvedAt.arrive_icmp
#print axioms IpNativeEvolvedAt.arrive_v6

end StackGlue.Poll
