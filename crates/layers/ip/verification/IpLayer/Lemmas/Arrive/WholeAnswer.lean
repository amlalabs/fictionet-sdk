import FictionetLayerIp.Groups.v4_arrive
import FictionetLayerIp.Groups.v6_arrive
import IpLayer.Lemmas.Arrive.Answers

/-! # What an arrival answers for a packet that is no fragment

`WholeAnswer`: IP answers nothing, or hands up a datagram that the packet begins with, or an ICMP error. A fragment of
IPv4 may be answered in another way (`v4_arrive_answers`), and one of IPv6 by `gather` (`v6_arrive_answers`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open fictionet_interface_datagrams (Datagram Errored)
set_option autoImplicit false

namespace IpLayerMoves

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- What IP answers about a packet `p` that is no fragment: nothing, a datagram that `p` begins with, or an error. -/
inductive WholeAnswer (p : List U8) : fictionet_core.layer.Arrival
    (fictionet_interface_datagrams.Up (Datagram (Slice U8)) (Errored (Slice U8))) fictionet_interface_packets.Taken → Prop
  | done : WholeAnswer p .Done
  | datagram {protocol : U8} {d : Datagram (Slice U8)} (begins : d.packet.val <+: p) :
      WholeAnswer p (.Up (.Upward (.Transport protocol d)))
  | error {protocol : U8} {e : Errored (Slice U8)} : WholeAnswer p (.Up (.Upward (.Error protocol e)))

private theorem slice_to_prefix {d s : Slice U8} {n : Usize}
    (run : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) d { «end» := n } = ok s) :
    s.val <+: d.val := by
  by_cases inside : n.val ≤ d.length
  · obtain ⟨_, ran, value, _⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := n } d inside)
    cases Library.ok_inj (run.symm.trans ran)
    rw [value]; exact List.take_prefix ..
  · simp [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index, inside] at run

theorem v4_datagram_packet {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {h : fictionet_proto_ip.ipv4.Header}
    {cast : v4.Cast4} {link : fictionet_interface_packets.LinkCast} {s : Slice U8} {d : Datagram (Slice U8)}
    (ran : v4.datagram mem host h cast link s = ok d) : d.packet = s := by
  walk ran d
  unfold v4.datagram
  answer_steps
  all_goals rfl

theorem v4_quoted_error {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {h : fictionet_proto_ip.ipv4.Header}
    {arrived : v4.Arrived} {d : Slice U8} {out}
    (ran : v4.quoted mem host h arrived d = ok out) :
    out = none ∨ ∃ protocol e, out = some (.Upward (.Error protocol e)) := by
  walk ran out
  unfold v4.quoted
  answer_steps
  all_goals first | exact .inl rfl | exact .inr ⟨_, _, rfl⟩

theorem v6_quoted_error {h : fictionet_proto_ip.ipv6.Packet} {at_ : Usize} {fragments : Bool} {d : Slice U8} {out}
    (ran : v6.quoted h at_ fragments d = ok out) :
    out = none ∨ ∃ protocol e, out = some (.Upward (.Error protocol e)) := by
  walk ran out
  unfold v6.quoted
  answer_steps
  all_goals first | exact .inl rfl | exact .inr ⟨_, _, rfl⟩

theorem v4_deliver_answers {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    {hd : fictionet_proto_ip.ipv4.Header} {arrived : v4.Arrived} {d : Slice U8} {out}
    (ran : v4.deliver mem h now hd arrived d = ok out) : WholeAnswer d.val out.1 := by
  walk ran out
  unfold v4.deliver v4.icmp
  answer_steps
  all_goals first
    | exact .done
    | exact .datagram (by rw [v4_datagram_packet (by assumption)]; exact slice_to_prefix (by assumption))
    | (obtain none_ | ⟨_, _, some_⟩ := v4_quoted_error (by assumption)
       · cases none_
       · cases some_; exact .error)

theorem v6_transport_answers {hd : fictionet_proto_ip.ipv6.Packet} {protocol : U8} {at_ : Usize}
    {link : fictionet_interface_packets.LinkCast} {d : Slice U8} {out}
    (ran : v6.transport hd protocol at_ link d = ok out) : WholeAnswer d.val (.Up out) := by
  walk ran out
  unfold v6.transport
  answer_steps
  all_goals exact .datagram (slice_to_prefix (by assumption))

theorem v6_deliver_answers {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    {hd : fictionet_proto_ip.ipv6.Packet} {link : fictionet_interface_packets.LinkCast} {fragments : Bool} {d : Slice U8} {out}
    (ran : v6.deliver mem h now hd link fragments d = ok out) : WholeAnswer d.val out.1 := by
  walk ran out
  unfold v6.deliver v6.icmp
  answer_steps
  all_goals first
    | exact .done
    | exact v6_transport_answers (by assumption)
    | (obtain none_ | ⟨_, _, some_⟩ := v6_quoted_error (by assumption)
       · cases none_
       · cases some_; exact .error)

theorem v4_acquired_answers {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {link : fictionet_interface_packets.LinkCast} {p : Slice U8} {out} (ran : v4.acquired mem h link p = ok out) :
    WholeAnswer p.val out := by
  walk ran out
  unfold v4.acquired
  answer_steps
  all_goals first
    | exact .done
    | exact .datagram (by rw [v4_datagram_packet (by assumption)]; exact slice_to_prefix (by assumption))

theorem v4_arrive_answers {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    {link : fictionet_interface_packets.LinkCast} {p : Slice U8} {out} (ran : v4.arrive mem ip now link p = ok out) :
    WholeAnswer p.val out.1 ∨ ∃ h, v4.taken_ingress p = ok (some h) ∧ v4.is_fragment h = ok true := by
  walk ran out
  unfold v4.arrive
  answer_steps
  all_goals first
    | exact .inl .done
    | exact .inl (v4_acquired_answers (by assumption))
    | exact .inl (v4_deliver_answers (by assumption))
    | exact fun _ _ => .inr ⟨_, by assumption, by simp_all⟩

/-- What an arrival of an IPv6 packet answers when its last header is reached whole; `gather` answers for a fragment. -/
theorem v6_arrive_answers {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    {link : fictionet_interface_packets.LinkCast} {p : Slice U8} {out} (ran : v6.arrive mem ip now link p = ok out) :
    WholeAnswer p.val out.1 ∨ ∃ hd at_, v6.gather mem ip now link p hd at_ = ok out := by
  walk ran out
  unfold v6.arrive
  answer_steps
  all_goals first
    | exact .inl .done
    | exact .inl (v6_deliver_answers (by assumption))
    | exact fun _ ran => .inr ⟨_, _, ran⟩

end IpLayerMoves
