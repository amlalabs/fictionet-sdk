import IpLayer.Top.Inside.Answered
import IpLayer.Top.Inside.WrittenInside

/-! # What a transport sent to the host itself comes back up -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_interface_datagrams fictionet_interface_packets fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerId4 IpLayerSend IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {st : IpEvolvedState} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {rq : IpSend U32 Unit} {now : U64}

/-- **What a transport sent to the host itself comes back up to it**, whole, when it is not ICMP. -/
theorem RoutedAt.arrives_plain (at_ : RoutedAt mem c₀ h s st) (within : Machines.callNow now = now)
    (forward : s.host.now.val ≤ now.val)
    {f : StackBoundary.Frame} {p : Slice U8} (is : f.bytes = wire p.val) (plain : PlainFor rq f.bytes) (not4 : rq.protocol.val ≠ 1)
    (not6 : rq.protocol.val ≠ 58) (self : st.ToSelf c₀ now.val (addrOf rq.destination))
    (back : st.ToSelf c₀ now.val (addrOf rq.source)) :
    ∃ a host ev address, Host.arrive_local mem s.host now p = ok (a, host) ∧
      CameInside mem c₀ h s st now
        (if (frameKey f).ipv6 then .input (.ipv6 f.bytes false) else .input (.ipv4 f.bytes .unicast)) a host ev address ∧
      (∃ d, a = .Up (.Upward (.Transport rq.protocol d))) ∧
      (∀ {protocol d}, a = .Up (.Upward (.Transport protocol d)) → wire d.packet.val = f.bytes) ∧
      ((frameKey f).ipv6 = true → 1280 ≤ h.config.mtu.val) := by
  rw [is] at plain ⊢
  rw [← within] at forward self back
  rcases plain with ⟨plain, protocol, source, destination⟩ | ⟨plain, source, destination⟩
  · have four : (frameKey f).ipv6 = false := by
      have version := plain.formed.2.1
      unfold frameKey
      rw [is, ite_eq_right (by simp only [decide_eq_true_eq]; omega)]; rfl
    rw [← destination] at self
    rw [← source] at back
    rw [← protocol] at not4
    obtain ⟨a, host, ev, address, run, came, up⟩ := at_.arrive_simple4 forward plain not4 self back
    obtain ⟨_, d, goes, is_⟩ := came.brings_transport4 plain self back not4
    obtain rfl := UScalar.eq_of_val_eq (is_.trans protocol)
    exact ⟨a, host, ev, address, run, by rw [four]; exact within ▸ came, ⟨d, goes⟩, up, by simp [four]⟩
  · have six : (frameKey f).ipv6 = true := by
      unfold frameKey
      rw [is, ite_eq_left (by simpa using And.intro plain.formed.1 plain.formed.2.1)]; rfl
    rw [← destination] at self
    rw [← source] at back
    obtain ⟨a, host, ev, address, run, came, up⟩ := at_.arrive_simple6 forward plain not6 self back
    obtain ⟨_, d, goes, is_⟩ := came.brings_transport6 plain self back not6
    obtain rfl := UScalar.eq_of_val_eq is_
    refine ⟨a, host, ev, address, run, by rw [six]; exact within ▸ came, ⟨d, goes⟩, up, fun _ => ?_⟩
    rw [destination] at self
    cases to_ : rq.destination with
    | V4 da =>
      have long := congrArg List.length destination
      rw [to_] at long
      have := plain.formed.1
      simp only [destination6, slice, addrOf, wire_length, List.length_take, List.length_drop] at long this
      have := da.property
      simp at long
      omega
    | V6 da => exact at_.self6_mtu (d := core.num.U128.from_be_bytes da) (by rwa [u128_from_be_bytes_wire, ← addrOf, ← to_])

end IpLayerTop
