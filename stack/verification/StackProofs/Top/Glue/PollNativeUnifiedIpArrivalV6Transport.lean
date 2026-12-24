import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalV6Done
import StackProofs.Top.Glue.PollNativeUnifiedIpRefusedV6
import StackProofs.Top.Glue.PollAnyIpV6ArrivalTransport
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV6Drop
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV6Core
import StackProofs.Top.Glue.PollNativeIpv6DecodeReadback

/-! Exact native IPv6 upper delivery on the unified routed relation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- A datagram whose octets are the accepted packet up to its limit is accepted as the packet was. -/
theorem addressed6_take {cfg : HostConfig} {p : Bytes} {n : Nat} (long : 40 ≤ n)
    (accepted : Addressed6 cfg p) : Addressed6 cfg (p.take n) := by
  have part (start : Nat) (inside : start + 16 ≤ n) : slice (p.take n) start 16 = slice p start 16 := by
    unfold slice
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have source : source6 (p.take n) = source6 p := part 8 (by omega)
  have destination : destination6 (p.take n) = destination6 p := part 24 (by omega)
  unfold Addressed6
  rw [source, destination]; exact accepted

/-- Quiet-tail whole IPv6 transport read: also returns `∀ e ∈ es, IpEvQuiet e`. -/
theorem IpNativeUnifiedAt.arrive_v6_transport_read_quiet
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (now : U64) (p : Slice U8) (mc : Bool)
    (monotone : r6 = [] ∨ s.host.now.val ≤ (callNow now).val)
    (header : fictionet_proto_ip.ipv6.Packet) (pr : U8) (offset : Usize)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header))
    (tail : header.tail = .Upper pr offset) (bound : header.end.val ≤ U32.max)
    (transport : pr.val ≠ 58) :
    let link : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ u s' es q',
      (u = none ∨ ∃ native record, u = some native ∧
        Addressed6 (hostTaking6 c e4 e6 st.groups4 st.groups6 s'.host (wire p.val)) (wire p.val) ∧
        V6TransportPost { c with mtu := 1280#usize, any_ip := false } e4
          (withTaken6 e6 (takenFor6 s'.host (wire p.val))) st.groups4 st.groups6 header pr offset link p
          native record) ∧
      (s'.host.routes6_len ≠ 0#usize → s'.host.now.val = callTime now) ∧
      (ipTakes R MB).arrive s now (.Packet (.Ipv6 p mc)) = ok (u.elim .Done .Up, s') ∧
      s'.host.six = s.host.six ∧ s'.host.address_limits = s.host.address_limits ∧
      IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s' (l ++ es)
        (h ++ .below (.Packet (.Ipv6 p mc)) :: answer (u.elim .Done .Up)) { st with q := q' } ∧
      (∀ e ∈ es, IpEvQuiet e) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  intro link r
  obtain ⟨u, out, s', es, q', read, moved, arrived, six, limits, reached, hq, timed, onTime⟩ :=
    atSt.arrive_v6_observed_quiet now p mc monotone
      (fun host u _ => u = none ∨ ∃ native record, u = some native ∧
        Addressed6 (hostTaking6 c e4 e6 st.groups4 st.groups6 host (wire p.val)) (wire p.val) ∧
        V6TransportPost { c with mtu := 1280#usize, any_ip := false } e4
          (withTaken6 e6 (takenFor6 host (wire p.val))) st.groups4 st.groups6 header pr offset link p
          native record) (by
        intro s1 q1 inv
        by_cases accepted :
            Addressed6 (hostTaking6 c e4 e6 st.groups4 st.groups6 s1.host (wire p.val)) (wire p.val)
        · obtain ⟨u, record, actual, delivery, step⟩ :=
            native_v6_arrive_handed_up inv (callNow now) p mc header pr offset decode tail bound accepted transport
          exact ⟨some u, .transport pr.val record, .inr ⟨u, record, rfl, accepted, delivery⟩, actual, step,
            .cons (readUp6_to_reading u _ delivery.read_up) .nil⟩
        · exact ⟨none, .none, .inl rfl, (native_v6_arrive_not_accepted inv (callNow now) p mc accepted).1,
            recv6_nothing fun _ _ taken => absurd taken.2.1 accepted, .nil⟩)
  exact ⟨u, s', es, q', read, moved, arrived, six, limits, reached, hq, timed, onTime⟩

/-- A whole IPv6 datagram for an upper layer other than ICMPv6 goes up, if the host accepts it at the
clock of the arrival, or is dropped. Its event names the address taken in, if there is one. -/
theorem IpNativeUnifiedAt.arrive_v6_transport_read
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (now : U64) (p : Slice U8) (mc : Bool)
    (monotone : r6 = [] ∨ s.host.now.val ≤ (callNow now).val)
    (header : fictionet_proto_ip.ipv6.Packet) (pr : U8) (offset : Usize)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header))
    (tail : header.tail = .Upper pr offset) (bound : header.end.val ≤ U32.max)
    (transport : pr.val ≠ 58) :
    let link : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ u s' es q',
      (u = none ∨ ∃ native record, u = some native ∧
        Addressed6 (hostTaking6 c e4 e6 st.groups4 st.groups6 s'.host (wire p.val)) (wire p.val) ∧
        V6TransportPost { c with mtu := 1280#usize, any_ip := false } e4
          (withTaken6 e6 (takenFor6 s'.host (wire p.val))) st.groups4 st.groups6 header pr offset link p
          native record) ∧
      (s'.host.routes6_len ≠ 0#usize → s'.host.now.val = callTime now) ∧
      (ipTakes R MB).arrive s now (.Packet (.Ipv6 p mc)) = ok (u.elim .Done .Up, s') ∧
      s'.host.six = s.host.six ∧ s'.host.address_limits = s.host.address_limits ∧
      IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s' (l ++ es)
        (h ++ .below (.Packet (.Ipv6 p mc)) :: answer (u.elim .Done .Up)) { st with q := q' } ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) :=
  let ⟨u, s', es, q', h1, h2, h3, h4, h5, h6, _, h7, h8⟩ :=
    atSt.arrive_v6_transport_read_quiet now p mc monotone header pr offset decode tail bound transport
  ⟨u, s', es, q', h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- Quiet-tail whole IPv6 transport arrival and upper refusals. -/
theorem IpNativeUnifiedAt.arrive_v6_transport_quiet
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop} {l₀ : List IpNativeRoutedEv}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (mc : Bool)
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (htail : EventTailFrom IpEvQuiet l₀ l)
    (hMono : r6 = [] ∨ s.host.now.val ≤ (callNow now).val)
    (header : fictionet_proto_ip.ipv6.Packet) (pr : U8) (offset : Usize)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header))
    (tail : header.tail = .Upper pr offset) (bound : header.end.val ≤ U32.max)
    (transport : pr.val ≠ 58) :
    IpNativeUnifiedArrivesQuiet c₀ e4₀ g4 g6 six₀ ctor l₀ s l h now (.Packet (.Ipv6 p mc)) := by
  obtain ⟨u, s1, es, q1, read, moved, run, _, _, reached, hq, atTime, onTime⟩ :=
    atSt.arrive_v6_transport_read_quiet now p mc hMono header pr offset decode tail bound transport
  have htail' : EventTailFrom IpEvQuiet l₀ (l ++ es) := htail.append hq
  rcases read with rfl | ⟨native, record, rfl, acceptedPacket, delivery⟩
  · exact ⟨.Done, s1, run, trivial, Or.inl ⟨es, fun _ => ⟨⟨c, e4, e6, r4, r6, _, reached⟩, htail'⟩,
      atTime, onTime, (fun impossible => by cases impossible), (fun _ impossible => by cases impossible)⟩⟩
  have refusing : ∀ proto dg why which,
      native = .Upward (.Transport proto dg) →
      refusal_of why = ok (some (dg, which)) →
      tookAbove RfcFormIpReading.ipReading
          (h ++ .below (.Packet (.Ipv6 p mc)) :: answer (.Up native)) [.above (.refusal why)] =
        [.handBack (wire dg.packet.val) (castOf dg.link) (match which with | .Protocol => .noTransport | .Port => .noPort)] →
      ∃ so ns, (ipTakes R MB).refused s1 now why = ok so ∧
        IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ so (l ++ es ++ ns)
          ((h ++ .below (.Packet (.Ipv6 p mc)) :: answer (.Up native)) ++ [.above (.refusal why)]) ∧
        (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At ((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).clock (l ++ es) now) ns ∧
        OnTime (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) (l ++ es) ns
          ((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).clock (l ++ es) now)
          ((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).clock (l ++ es) now) := by
    intro proto dg why which actual nativeRefusal observed
    have datagram := delivery.delivered proto dg actual
    have takenHere (x : Bytes) : TakenAt6 { st with q := q1 } (hostOf c e4 e6 st.groups4 st.groups6) e6
        s1.host.now (takenFor6 s1.host x).v6 :=
      (takenAt6_packet (st := { st with q := q1 }) reached.inv.shadowRouted (by rw [atSt.cfgBase])
        atSt.routes6Eq x).of_same rfl rfl reached.shadow_held.symm
    obtain ⟨s', es', actual, _, _, related, timed, onTime⟩ :=
      IpNativeUnifiedAt.refused_v6_datagram_quiet now dg which why reached htail'
        (takenHere (wire p.val)) (fun some_ => (moved (takenFor6_routes some_)).ge)
        (by have := datagram.len_ge_40; omega) datagram.version_6
        ⟨proto.val, offset.val,
          (accepted6_withTaken6 (by
            rw [datagram.packet_eq]
            exact addressed6_take (by unfold limit6; omega) acceptedPacket) (by rfl)).1 datagram.accepted⟩
        datagram.limit_le nativeRefusal (by cases which <;> exact observed)
    exact ⟨s', es', actual, related, timed, onTime⟩
  refine ⟨.Up native, s1, run, trivial, Or.inl ⟨es, fun _ => ⟨⟨c, e4, e6, r4, r6, _, reached⟩, htail'⟩,
    atTime, onTime, (fun impossible => by cases impossible), ?_⟩⟩
  intro u arrival why back
  have eq : native = u := layer.Arrival.Up.inj arrival
  subst u
  rcases back with rfl | ⟨proto, dg, selected, rfl⟩
  · cases native with
    | ProbeDue _ _ => exact False.elim delivery.read_up
    | Upward upper =>
      cases upper with
      | Error _ _ => exact False.elim delivery.read_up
      | Transport proto dg =>
        exact refusing proto dg _ .Protocol rfl rfl
          (by simp [tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])
  · exact refusing proto dg _ .Port selected rfl
      (by simp [tookAbove, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])

/-- The actual ordinary whole IPv6 transport arrival and both possible
upper transport refusals satisfy the unified routed arrival clause, whether the
host accepts the packet or not. -/
theorem IpNativeUnifiedAt.arrive_v6_transport
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (mc : Bool)
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hMono : r6 = [] ∨ s.host.now.val ≤ (callNow now).val)
    (header : fictionet_proto_ip.ipv6.Packet) (pr : U8) (offset : Usize)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header))
    (tail : header.tail = .Upper pr offset) (bound : header.end.val ≤ U32.max)
    (transport : pr.val ≠ 58) :
    IpNativeUnifiedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv6 p mc)) :=
  (atSt.arrive_v6_transport_quiet (l₀ := l) now p mc (.refl) hMono header pr offset decode tail bound transport).imp (·.1)

end StackGlue.Poll
