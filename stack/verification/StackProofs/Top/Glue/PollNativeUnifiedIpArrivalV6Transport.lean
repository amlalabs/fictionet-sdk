import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalV6Done
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV6Transport

/-! Exact native IPv6 upper delivery on the unified routed relation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV6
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
    (addressed : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val))
    (transport : pr.val ≠ 58) :
    let link : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ u record s' es q',
      (ipTakes R MB).arrive s now (.Packet (.Ipv6 p mc)) = ok (.Up u, s') ∧
      s'.host.six = s.host.six ∧ s'.host.address_limits = s.host.address_limits ∧
      V6TransportPost { c with mtu := 1280#usize } e4 e6 g4 g6 header pr offset link p u record ∧
      IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s' (l ++ es)
        (h ++ .below (.Packet (.Ipv6 p mc)) :: answer (.Up u)) { st with q := q' } ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  intro link r
  obtain ⟨u, out, s', es, q', ⟨native, record, actual, _, delivery⟩, arrived, six, limits, reached, timed, onTime⟩ :=
    atSt.arrive_v6_observed now p mc monotone
      (fun u out => ∃ native record, u = some native ∧ out = .transport pr.val record ∧
        V6TransportPost { c with mtu := 1280#usize } e4 e6 g4 g6 header pr offset link p native record) (by
        intro s1 q1 inv
        obtain ⟨u, record, actual, delivery, step⟩ :=
          native_v6_arrive_transport_routed inv (callNow now) p mc header pr offset decode tail bound addressed transport
        exact ⟨some u, .transport pr.val record, ⟨u, record, rfl, rfl, delivery⟩, actual, step,
          .cons (readUp6_to_reading u _ delivery.read_up) .nil⟩)
  subst u
  exact ⟨native, record, s', es, q', arrived, six, limits, delivery, reached, timed, onTime⟩

end StackGlue.Poll
