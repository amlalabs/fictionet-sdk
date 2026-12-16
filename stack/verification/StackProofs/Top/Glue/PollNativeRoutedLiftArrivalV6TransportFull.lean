import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV6Transport
import StackProofs.Top.Glue.PollNativeRoutedLiftRefusedV6

/-! Ordinary whole IPv6 transport with its exact native upper refusal branches. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerV6 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The actual ordinary whole IPv6 transport arrival and both possible
upper transport refusals satisfy the routed arrival clause. -/
theorem ipNativeRoutedAt_arrive_v6_transport
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (mc : Bool)
    (atSt : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hMono : r6 = [] ∨ s.host.now.val ≤ (callNow now).val)
    (header : fictionet_proto_ip.ipv6.Packet) (pr : U8) (offset : Usize)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header))
    (tail : header.tail = .Upper pr offset) (bound : header.end.val ≤ U32.max)
    (addressed : Addressed6 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val))
    (transport : pr.val ≠ 58) :
    IpNativeRoutedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv6 p mc)) := by
  obtain ⟨native, record, s1, q1, es, run, delivery, reached, atTime, onTime⟩ :=
    ipNativeRoutedAt_arrive_v6_transport_up now p mc atSt hMono header pr offset decode tail bound addressed transport
  have refusing : ∀ proto dg why which,
      native = .Upward (.Transport proto dg) →
      refusal_of why = ok (some (dg, which)) →
      tookAbove RfcFormIpReading.ipReading
          (h ++ .below (.Packet (.Ipv6 p mc)) :: answer (.Up native)) [.above (.refusal why)] =
        [.handBack (wire dg.packet.val) (castOf dg.link) (match which with | .Protocol => .noTransport | .Port => .noPort)] →
      ∃ so ns, (ipTakes R MB).refused s1 now why = ok so ∧
        IpNativeRoutedRel c₀ e4₀ g4 g6 six₀ ctor so (l ++ es ++ ns)
          ((h ++ .below (.Packet (.Ipv6 p mc)) :: answer (.Up native)) ++ [.above (.refusal why)]) ∧
        (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At ((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).clock (l ++ es) now) ns ∧
        OnTime (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) (l ++ es) ns
          ((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).clock (l ++ es) now)
          ((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).clock (l ++ es) now) := by
    intro proto dg why which actual nativeRefusal observed
    have datagram := delivery.delivered proto dg actual
    exact ipNativeRoutedAt_refused_v6_datagram now dg which why reached (by have := datagram.len_ge_40; omega)
      datagram.version_6
      ⟨proto.val, offset.val, (accepted6_with_mtu_iff c 1280#usize e4 e6 st.groups4 st.groups6 (wire dg.packet.val) _ _).mp datagram.accepted⟩
      datagram.limit_le nativeRefusal (by cases which <;> exact observed)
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
