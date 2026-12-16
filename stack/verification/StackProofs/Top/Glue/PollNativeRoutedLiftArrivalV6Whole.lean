import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV6DecodeErrorFull
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV6IcmpFull
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV6Terminal
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV6TransportFull

/-! Whole IPv6 native receipt, including exact decoder failures. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerTop IpLayerV4 IpLayerV6 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Routed arrival covers any IPv6 input whose decoded addressed packet
has a whole terminal, including failures, unaddressed drops, upper transport
and ICMP. -/
theorem ipNativeRoutedAt_arrive_v6_whole
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (mc : Bool)
    (atSt : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths)
    (admitted : s.host.now.val ≤ callTime now)
    (whole : ∀ (header : fictionet_proto_ip.ipv6.Packet) (offset : Usize),
      fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
        ok (.Ok header) → header.tail = .Fragment offset →
        ¬ Addressed6 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val)) :
    IpNativeRoutedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv6 p mc)) := by
  classical
  have monotone : r6 = [] ∨ s.host.now.val ≤ (callNow now).val :=
    Or.inr (by simpa only [callNow_val, callTime] using admitted)
  by_cases addressed : Addressed6 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val)
  · obtain ⟨parsed, decode, _⟩ := ok_of_spec (Ipv6Walk.ipv6_packet_decode p)
    cases parsed with
    | Err refusal => exact ipNativeRoutedAt_arrive_v6_decode_error now p mc atSt noStale admitted refusal decode
    | Ok header =>
      cases terminal : header.tail with
      | Fragment offset => exact False.elim (whole header offset decode terminal addressed)
      | NoNext offset =>
        exact ipNativeRoutedAt_arrive_v6_terminal now p mc atSt monotone header decode addressed (Or.inl ⟨offset, terminal⟩)
      | Ipsec pr offset =>
        exact ipNativeRoutedAt_arrive_v6_terminal now p mc atSt monotone header decode addressed (Or.inr (Or.inl ⟨pr, offset, terminal⟩))
      | Upper pr offset =>
        by_cases size : header.end.val ≤ U32.max
        · by_cases control : pr.val = 58
          · have proto : pr = 58#u8 := UScalar.eq_of_val_eq control
            subst pr
            exact ipNativeRoutedAt_arrive_v6_icmp now p mc atSt noStale admitted header offset decode terminal size addressed
          · exact ipNativeRoutedAt_arrive_v6_transport now p mc atSt monotone header pr offset decode terminal size addressed control
        · exact ipNativeRoutedAt_arrive_v6_terminal now p mc atSt monotone header decode addressed
            (Or.inr (Or.inr ⟨pr, offset, terminal, Nat.lt_of_not_ge size⟩))
  · exact ipNativeRoutedAt_arrive_v6_unaddressed now p mc atSt monotone addressed

end StackGlue.Poll
