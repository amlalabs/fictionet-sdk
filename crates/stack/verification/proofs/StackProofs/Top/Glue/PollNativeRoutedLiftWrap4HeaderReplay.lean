import IpLayer.Effect.Host.HeaderFor
import IpLayer.Top.HeaderHop4
import StackProofs.Top.Glue.PollAnyIpSender4Native

/-! The source of an IPv4 send whose arguments the host does not refuse. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory}

/-- An IPv4 source that `Host::holds4` knows is among the host's addresses. -/
theorem IpNativeEvolvedInv.held4 {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
    {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {s : StackDriven.IpState im} {q : Whole.State} {src : U32}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (holds : Host.holds4 (ipMem im) s.host src = ok true) :
    e4.any (fun e => e.address == src) = true := by
  obtain ⟨addrs, read, bound, entries⟩ := inv.addr4
  obtain ⟨answer, ran, same⟩ := ok_of_spec (holds4_spec (ipMem im) s.host addrs read bound src)
  rw [Library.ok_inj (ran.symm.trans holds), entries] at same
  exact (List.any_congr rfl fun e => by by_cases h : e.address = src <;> simp [h]).trans same.symm

/-- An IPv4 send that is not refused for its arguments: its hop limit is not zero, and its source is that of an initializing host,
or one that the host holds, or one that the any-IP rule may allow. -/
theorem IpNativeEvolvedInv.header4_source
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {q : Whole.State}
    {rq : IpSend U32 fictionet_interface_datagrams.Leading} {da : Array U8 4#usize} {answer}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (destination : rq.destination = .V4 da)
    (run : Host.header_for (ipMem im) s.host rq = ok answer)
    (legal : answer ≠ .Never .Arguments := by nofun) :
    ∃ sa top, rq.source = .V4 sa ∧ (rq.hop_limit.getD c.hop_limit).val ≠ 0 ∧
      let src := core.num.U32.from_be_bytes sa
      let dst := core.num.U32.from_be_bytes da
      top.val = src.val / 2 ^ 24 ∧
      (top = 0#u32 ∧ SendSource4 c e4 r4 s.host.now rq src dst ∧ IpEffect.Route4 (ipMem im) s.host rq top src dst answer ∨
        top ≠ 0#u32 ∧ (Host.holds4 (ipMem im) s.host src = ok true ∧ IpEffect.Route4 (ipMem im) s.host rq top src dst answer ∨
          Host.holds4 (ipMem im) s.host src = ok false ∧ v4.Host.any_ip_ours4 (ipMem im) s.host src = ok true ∧
            Host.header_any_ip4 (ipMem im) s.host rq src dst = ok answer)) := by
  have ttl (nonzero : IpEffect.ttl4 s.host rq ≠ 0#u8) : (rq.hop_limit.getD c.hop_limit).val ≠ 0 := by
    intro zero
    apply nonzero
    unfold IpEffect.ttl4
    rw [inv.cfgEq]
    exact UScalar.eq_of_val_eq (by rw [zero]; rfl)
  cases (IpEffect.header_for_effect ..).mp run with
  | unspecified dest source nonzero shifted zero initial route =>
    cases addresses.Address.V4.inj (dest.symm.trans destination)
    rw [IpEffect.initialization4_eq] at initial
    have boot : (rq.initializing && decide (rq.protocol = UDP) && decide (_ = 0#u32) && decide (_ = core.num.U32.MAX)) = true :=
      Library.ok_inj initial
    simp only [Bool.and_eq_true, decide_eq_true_eq] at boot
    obtain ⟨⟨⟨initializing, protocol⟩, srcZero⟩, dstMax⟩ := boot
    exact ⟨_, _, source, ttl nonzero, top_octet4 shifted, .inl ⟨zero, .inl ⟨by rw [← top_octet4 shifted, zero]; rfl,
      initializing, by rw [protocol]; unfold UDP; rfl, by rw [srcZero]; rfl, by rw [dstMax]; rfl⟩, route⟩⟩
  | held dest source nonzero shifted assigned holds route =>
    cases addresses.Address.V4.inj (dest.symm.trans destination)
    exact ⟨_, _, source, ttl nonzero, top_octet4 shifted, .inr ⟨assigned, .inl ⟨holds, route⟩⟩⟩
  | anyIp dest source nonzero shifted assigned holds ours answer =>
    cases addresses.Address.V4.inj (dest.symm.trans destination)
    exact ⟨_, _, source, ttl nonzero, top_octet4 shifted, .inr ⟨assigned, .inr ⟨holds, ours, answer⟩⟩⟩
  | v6 dest | v6Refused dest => rw [destination] at dest; cases dest
  | mixed | zeroTtl | unspecifiedRefused | unowned => exact absurd rfl legal

end StackGlue.Poll
