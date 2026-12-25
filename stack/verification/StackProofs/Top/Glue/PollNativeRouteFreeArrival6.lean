import IpLayer.Top.Fragment.Arrive6
import StackProofs.Top.Glue.PollNativeRouteFreeHeld

/-! # Any IPv6 packet arrives, on a host with no static route

On a link of any MTU, by IP's own theorems. -/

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
  · obtain ⟨fs, _, here, at_, onTime, -⟩ := atSt.close_call admitted (ip_arrive_keeps_six_fit actual).2.1 post.events
      run tells left table
      shown.timed (clock.imp_left fun ⟨same, untimed⟩ => ⟨same, congrArg (·.q) (post.still untimed), untimed⟩)
    exact ⟨.Done, s', actual, trivial, .inl ⟨fs, fun _ => ⟨_, _, _, _, _, _, here⟩, at_, onTime, (nomatch ·),
      by rintro _ ⟨⟩⟩⟩
  · obtain ⟨fs, at_, onTime, held⟩ := atSt.held_arrival admitted actual post.events run tells
      (takenFor6_free atSt.routes6Eq (callNow now) ▸ holds) table shown.timed
      (clock.resolve_left fun ⟨_, untimed⟩ => by cases (untimed e inside).symm.trans stamped)
    exact ⟨.Held, s', actual, trivial, .inl ⟨fs, fun no => absurd rfl no, at_, onTime, fun _ => held, by rintro _ ⟨⟩⟩⟩

/-- **Any IPv6 packet arrives.** -/
theorem IpNativeEvolvedAt.arrive_v6 (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 [] [] s l h st)
    (now : U64) (p : Slice U8) (group : Bool) (admitted : s.host.now.val ≤ callTime now) :
    IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv6 p group)) := by
  obtain ⟨decoded, decode, _⟩ := ok_of_spec (Ipv6Walk.ipv6_packet_decode p)
  by_cases fragment : ∃ header offset, decoded = .Ok header ∧ header.tail = .Fragment offset
  · obtain ⟨header, offset, rfl, tail⟩ := fragment
    exact atSt.arrive_fragment admitted group decode tail
  obtain ⟨a, s', actual, ⟨es, st', took⟩ | ⟨rfl, waits⟩⟩ := atSt.routedAt.arrive_whole6 admitted p group h decode
    fun header offset is_ tail => fragment ⟨header, offset, is_, tail⟩
  · exact atSt.arrives_took admitted actual took
  · exact atSt.arrives_unanswered admitted actual waits

#print axioms IpNativeEvolvedAt.arrive_fragment
#print axioms IpNativeEvolvedAt.arrive_v6

end StackGlue.Poll
