import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalV6DecodeError
import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalV6Icmp
import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalV6Transport

/-! Actual native IPv6 arrival dispatch on the capacity-aware relation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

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

/-- Dispatch every actual IPv6 decoder outcome, delegating only a
successfully decoded addressed fragment to the reassembly proof. -/
theorem IpNativeUnifiedAt.arrive_v6_of_fragment
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (now : U64) (p : Slice U8) (mc : Bool)
    (admitted : s.host.now.val ≤ callTime now)
    (fragment : ∀ (header : fictionet_proto_ip.ipv6.Packet) (offset : Usize),
      fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
        ok (.Ok header) → header.tail = .Fragment offset →
      Addressed6 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) →
      IpNativeUnifiedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv6 p mc))) :
    IpNativeUnifiedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv6 p mc)) := by
  classical
  have monotone : r6 = [] ∨ s.host.now.val ≤ (callNow now).val :=
    Or.inr (by simpa only [callNow_val, callTime] using admitted)
  by_cases addressed : Addressed6 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val)
  · obtain ⟨parsed, decode, _⟩ := ok_of_spec (Ipv6Walk.ipv6_packet_decode p)
    cases parsed with
    | Err refusal => exact atSt.arrive_v6_decode_error now p mc admitted refusal decode
    | Ok header =>
      cases terminal : header.tail with
      | Fragment offset => exact fragment header offset decode terminal addressed
      | NoNext offset =>
        exact (atSt.arrive_v6_terminal now p mc monotone header decode addressed (Or.inl ⟨offset, terminal⟩)).arrives
      | Ipsec pr offset =>
        exact (atSt.arrive_v6_terminal now p mc monotone header decode addressed
          (Or.inr (Or.inl ⟨pr, offset, terminal⟩))).arrives
      | Upper pr offset =>
        by_cases size : header.end.val ≤ U32.max
        · by_cases control : pr.val = 58
          · have proto : pr = 58#u8 := UScalar.eq_of_val_eq control
            subst pr
            exact atSt.arrive_v6_icmp now p mc admitted header offset decode terminal size addressed
          · exact atSt.arrive_v6_transport now p mc monotone header pr offset decode terminal size addressed control
        · exact (atSt.arrive_v6_terminal now p mc monotone header decode addressed
            (Or.inr (Or.inr ⟨pr, offset, terminal, Nat.lt_of_not_ge size⟩))).arrives
  · exact (atSt.arrive_v6_unaddressed now p mc monotone addressed).arrives

/-- Whole IPv6 packets and actual decode failures satisfy native unified
arrival independently of the capacity of the reached IPv6 address table. -/
theorem IpNativeUnifiedAt.arrive_v6_whole
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (now : U64) (p : Slice U8) (mc : Bool)
    (admitted : s.host.now.val ≤ callTime now)
    (whole : ∀ (header : fictionet_proto_ip.ipv6.Packet) (offset : Usize),
      fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
        ok (.Ok header) → header.tail = .Fragment offset →
      ¬ Addressed6 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val)) :
    IpNativeUnifiedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv6 p mc)) :=
  atSt.arrive_v6_of_fragment now p mc admitted
    (fun header offset decode tail addressed => False.elim (whole header offset decode tail addressed))

end StackGlue.Poll
