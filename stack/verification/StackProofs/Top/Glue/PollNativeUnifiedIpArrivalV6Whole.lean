import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalV6DecodeError
import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalV6Icmp
import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalV6Transport

/-! Actual native IPv6 arrival dispatch on the capacity-aware relation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

theorem IpNativeUnifiedV6Done.arrives
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpLayerTop.IpEv}
    {now : U64} {p : Slice U8} {mc : Bool}
    (done : IpNativeUnifiedV6Done (c₀ := c₀) (e4₀ := e4₀) (g4 := g4) (g6 := g6) (six₀ := six₀)
      (ctor := ctor) s l h now p mc) :
    IpNativeUnifiedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv6 p mc)) := by
  obtain ⟨s', es, actual, _, _, reached, timed, onTime⟩ := done
  exact ⟨.Done, s', actual, trivial, Or.inl ⟨es, fun _ => reached, timed, onTime,
    (fun impossible => by cases impossible), (fun _ impossible => by cases impossible)⟩⟩

/-- Every IPv6 packet, whatever it decodes to and whoever it is for. Whether the host accepts it is
decided after the arrival has made its clock step, by each kind of packet. Only a fragment is left to
the reassembly proof. -/
theorem IpNativeUnifiedAt.arrive_v6_of_fragment
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (now : U64) (p : Slice U8) (mc : Bool)
    (admitted : s.host.now.val ≤ callTime now)
    (fragment : ∀ (header : fictionet_proto_ip.ipv6.Packet) (offset : Usize),
      fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
        ok (.Ok header) → header.tail = .Fragment offset →
      IpNativeUnifiedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv6 p mc))) :
    IpNativeUnifiedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv6 p mc)) := by
  have monotone : r6 = [] ∨ s.host.now.val ≤ (callNow now).val :=
    Or.inr (by simpa only [callNow_val, callTime] using admitted)
  obtain ⟨parsed, decode, _⟩ := ok_of_spec (Ipv6Walk.ipv6_packet_decode p)
  cases parsed with
  | Err refusal => exact atSt.arrive_v6_decode_error now p mc admitted refusal decode
  | Ok header =>
    cases terminal : header.tail with
    | Fragment offset => exact fragment header offset decode terminal
    | NoNext offset =>
      exact (atSt.arrive_v6_terminal now p mc monotone header decode (Or.inl ⟨offset, terminal⟩)).arrives
    | Ipsec pr offset =>
      exact (atSt.arrive_v6_terminal now p mc monotone header decode
        (Or.inr (Or.inl ⟨pr, offset, terminal⟩))).arrives
    | Upper pr offset =>
      by_cases size : header.end.val ≤ U32.max
      · by_cases control : pr.val = 58
        · have proto : pr = 58#u8 := UScalar.eq_of_val_eq control
          subst pr
          exact atSt.arrive_v6_icmp now p mc admitted header offset decode terminal size
        · exact atSt.arrive_v6_transport now p mc monotone header pr offset decode terminal size control
      · exact (atSt.arrive_v6_terminal now p mc monotone header decode
          (Or.inr (Or.inr ⟨pr, offset, terminal, Nat.lt_of_not_ge size⟩))).arrives

#print axioms IpNativeUnifiedAt.arrive_v6_of_fragment

end StackGlue.Poll
