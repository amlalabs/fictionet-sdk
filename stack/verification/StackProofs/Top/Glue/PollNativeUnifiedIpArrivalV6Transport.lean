import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalV6Done
import StackProofs.Top.Glue.PollNativeUnifiedIpRefusedV6
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV6Transport

/-! Exact native IPv6 upper delivery on the unified routed relation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Read back the actual delivered IPv6 datagram, and append the native
receive and optional route-clock history at the real IPv6 capacity. -/
theorem IpNativeUnifiedAt.arrive_v6_transport_up
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (now : U64) (p : Slice U8) (mc : Bool)
    (monotone : r6 = [] ∨ s.host.now.val ≤ (callNow now).val)
    (header : fictionet_proto_ip.ipv6.Packet) (pr : U8) (offset : Usize)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header))
    (tail : header.tail = .Upper pr offset) (bound : header.end.val ≤ U32.max)
    (addressed : Addressed6 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val))
    (transport : pr.val ≠ 58) :
    let link : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ u record s' es q',
      (ipTakes R MB).arrive s now (.Packet (.Ipv6 p mc)) = ok (.Up u, s') ∧
      s'.host.six = s.host.six ∧ s'.host.address_limits = s.host.address_limits ∧
      V6TransportPost { c with mtu := 1280#usize } e4 e6 st.groups4 st.groups6 header pr offset link p u record ∧
      IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s' (l ++ es)
        (h ++ .below (.Packet (.Ipv6 p mc)) :: answer (.Up u)) { st with q := q' } ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  intro link r
  obtain ⟨u, out, s', es, q', ⟨native, record, actual, _, delivery⟩, arrived, six, limits, reached, timed, onTime⟩ :=
    atSt.arrive_v6_observed now p mc monotone
      (fun u out => ∃ native record, u = some native ∧ out = .transport pr.val record ∧
        V6TransportPost { c with mtu := 1280#usize } e4 e6 st.groups4 st.groups6 header pr offset link p native record) (by
        intro s1 q1 inv
        obtain ⟨u, record, actual, delivery, step⟩ :=
          native_v6_arrive_transport_routed inv (callNow now) p mc header pr offset decode tail bound addressed transport
        exact ⟨some u, .transport pr.val record, ⟨u, record, rfl, rfl, delivery⟩, actual, step,
          .cons (readUp6_to_reading u _ delivery.read_up) .nil⟩)
  subst u
  exact ⟨native, record, s', es, q', arrived, six, limits, delivery, reached, timed, onTime⟩

/-- The actual ordinary whole IPv6 transport arrival and both possible
upper transport refusals satisfy the unified routed arrival clause. -/
theorem IpNativeUnifiedAt.arrive_v6_transport
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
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
    (addressed : Addressed6 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val))
    (transport : pr.val ≠ 58) :
    IpNativeUnifiedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv6 p mc)) := by
  obtain ⟨native, record, s1, es, q1, run, _, _, delivery, reached, atTime, onTime⟩ :=
    atSt.arrive_v6_transport_up now p mc hMono header pr offset decode tail bound addressed transport
  have refusing : ∀ proto dg why which,
      native = .Upward (.Transport proto dg) →
      refusal_of why = ok (some (dg, which)) →
      tookAbove RfcFormIpReading.ipReading
          (h ++ .below (.Packet (.Ipv6 p mc)) :: answer (.Up native)) [.above (.refusal why)] =
        [.handBack (wire dg.packet.val) (castOf dg.link) (match which with | .Protocol => .noTransport | .Port => .noPort)] →
      ∃ so ns, (ipTakes R MB).refused s1 now why = ok so ∧
        IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor so (l ++ es ++ ns)
          ((h ++ .below (.Packet (.Ipv6 p mc)) :: answer (.Up native)) ++ [.above (.refusal why)]) ∧
        (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At ((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).clock (l ++ es) now) ns ∧
        OnTime (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) (l ++ es) ns
          ((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).clock (l ++ es) now)
          ((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).clock (l ++ es) now) := by
    intro proto dg why which actual nativeRefusal observed
    have datagram := delivery.delivered proto dg actual
    obtain ⟨s', es', actual, _, _, related, timed, onTime⟩ :=
      IpNativeUnifiedAt.refused_v6_datagram now dg which why reached
        (by have := datagram.len_ge_40; omega) datagram.version_6
        ⟨proto.val, offset.val,
          (accepted6_with_mtu_iff c 1280#usize e4 e6 st.groups4 st.groups6 (wire dg.packet.val) _ _).mp datagram.accepted⟩
        datagram.limit_le nativeRefusal (by cases which <;> exact observed)
    exact ⟨s', es', actual, related, timed, onTime⟩
  refine ⟨.Up native, s1, run, trivial, Or.inl ⟨es, fun _ => ⟨c, e4, e6, r4, r6, _, reached⟩,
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

end StackGlue.Poll
