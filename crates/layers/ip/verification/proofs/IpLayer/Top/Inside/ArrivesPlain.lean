import IpLayer.Top.Inside.Answered
import IpLayer.Top.Inside.WrittenInside
import IpLayer.Top.Settings.CallsAt

/-! # What a transport sent to the host itself comes back up -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_interface_datagrams fictionet_interface_packets fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerId4 IpLayerSend IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {limits : memory.Limits} {h : Hosted} {k : Carried} {st : IpEvolvedState}
  {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {rq : IpSend U32 Unit} {now : U64}

/-- **What a transport sent to the host itself comes back up to it**, whole, when it is not ICMP. `current`: it arrives
at the time at which it was sent. -/
theorem CallsAt.arrives_plain (here : CallsAt mem c₀ limits h k s st) (current : st.q.aged = (Machines.callNow now).val)
    {f : StackBoundary.Frame} {p : Slice U8} (is : f.bytes = wire p.val) (plain : PlainFor rq f.bytes) (not4 : rq.protocol.val ≠ 1)
    (not6 : rq.protocol.val ≠ 58) (self : st.ToSelf c₀ (Machines.callNow now).val (addrOf rq.destination))
    (back : st.ToSelf c₀ (Machines.callNow now).val (addrOf rq.source)) :
    ∃ a host ev address i, Host.arrive_local mem s.host now p = ok (a, host) ∧
      CameInside mem c₀ h s st (Machines.callNow now)
        (if (frameKey f).ipv6 then .input (.ipv6 f.bytes false) else .input (.ipv4 f.bytes .unicast)) a host ev address ∧
      RoutedIds c₀ st k.ids (.inHost (Machines.callNow now).val ev address) st i ∧
      CallsAt mem c₀ limits h { k with ids := i, offered := none } { s with host } st ∧
      (∃ d, a = .Up (.Upward (.Transport rq.protocol d))) ∧
      (∀ {protocol d}, a = .Up (.Upward (.Transport protocol d)) → wire d.packet.val = f.bytes) ∧
      ((frameKey f).ipv6 = true → 1280 ≤ h.config.mtu.val) := by
  rw [is] at plain ⊢
  have at_ := here.at_
  have clock : s.host.now.val = (Machines.callNow now).val := here.aged.symm.trans current
  have after {a host came ev address} (run : Host.arrive_local mem s.host now p = ok (a, host))
      (inside : CameInsideAt mem c₀ h s st (Machines.callNow now) came a host ev address) :
      RoutedIds c₀ st k.ids (.inHost (Machines.callNow now).val ev address) st (hostIds host) ∧
        CallsAt mem c₀ limits h { k with ids := hostIds host, offered := none } { s with host } st := by
    obtain ⟨kept, limit4⟩ := arrive_local_rests run
    have read := kept.settled.groupsRead
    have fit : IpEffect.SameFit s.host host :=
      Prod.ext kept.settled (Prod.ext limit4 (congrArg (·.2.2.1.1) inside.routing))
    refine ⟨here.ids ▸ inside.ids, here.wait ▸ here.moved (q := st.q) (due := st.due) inside.left
      (by rw [show host.reports = s.host.reports from congrArg (·.2.2.2.2.2) read]; exact fit) (here.reports.kept read) rfl
      (by
        have low := kept.clock
        have high := kept.late
        have below : host.now.val < U64.max := inside.left.inv.nowBelowMax
        rw [Machines.callNow_val] at clock
        have same : s.host.now.val = host.now.val := by omega
        exact here.aged.trans same) le_rfl
      ((redirOf_of_routing inside.routing).trans here.redirect)⟩
  rcases plain with ⟨plain, protocol, source, destination⟩ | ⟨plain, source, destination⟩
  · have four : (frameKey f).ipv6 = false := by
      have version := plain.formed.2.1
      unfold frameKey
      rw [is, ite_eq_right (by simp only [decide_eq_true_eq]; omega)]; rfl
    rw [← destination] at self
    rw [← source] at back
    rw [← protocol] at not4
    obtain ⟨a, host, ev, address, run, came, up⟩ := at_.arrive_simple4 clock.le plain not4 self back
    obtain ⟨_, d, goes, is_⟩ := came.brings_transport4 plain self back not4
    obtain rfl := UScalar.eq_of_val_eq (is_.trans protocol)
    exact ⟨a, host, ev, address, _, run, by rw [four]; exact came.toCameInside, (after run came).1,
      (after run came).2, ⟨d, goes⟩, up, by simp [four]⟩
  · have six : (frameKey f).ipv6 = true := by
      unfold frameKey
      rw [is, ite_eq_left (by simpa using And.intro plain.formed.1 plain.formed.2.1)]; rfl
    rw [← destination] at self
    rw [← source] at back
    obtain ⟨a, host, ev, address, run, came, up⟩ := at_.arrive_simple6 clock.le plain not6 self back
    obtain ⟨_, d, goes, is_⟩ := came.brings_transport6 plain self back not6
    obtain rfl := UScalar.eq_of_val_eq is_
    refine ⟨a, host, ev, address, _, run, by rw [six]; exact came.toCameInside, (after run came).1,
      (after run came).2, ⟨d, goes⟩, up, fun _ => ?_⟩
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
