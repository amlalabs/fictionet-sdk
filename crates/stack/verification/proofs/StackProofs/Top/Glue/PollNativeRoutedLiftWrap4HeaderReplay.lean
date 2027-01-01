import IpLayer.Top.HeaderHop4
import StackProofs.Top.Glue.PollEntryIpConfigNative
import StackProofs.Top.Glue.PollEntryIpNativePrepareV4Send
import StackProofs.Top.Glue.PollNativeIpAdmissionStack
import StackProofs.Top.Glue.PollNativeReasmSweep
import StackProofs.Top.Glue.PollNativeRoutedLiftHeaderInv
import StackProofs.Top.Glue.PollAnyIpSender4Native
import StackProofs.Top.Glue.PollNativeRoutedRedirectInv
import StackProofs.Top.Glue.PollAnyIpSender4Selected
import StackProofs.Top.Glue.PollTcpSentIpWrapFields

/-! Native readback of an IPv4 header answer and of the IPv4 wrap that follows it, on
the routed IP invariant with any installed static routes. -/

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

/-- The route row and next hop behind a native IPv4 header answer: the earliest
longest-prefix row at the header clock, and the hop the answer names. -/
def NativeWrap4Selected (c : Config) (e4 : List Cidr4) (r4 : List routes.Route4)
    (router : U32) (redir : Option (U32 × U32 × U8 × U32)) (rq : IpSend U32 fictionet_interface_datagrams.Leading)
    (hd : layer.Header (Frame U32)) (clock : U64) (selected : Option U32) : Prop :=
  ∃ (sa da : Array U8 4#usize) (hop : U32),
    rq.source = .V4 sa ∧ rq.destination = .V4 da ∧
    OrderedRoute4Match r4 (core.num.U32.from_be_bytes da).bv clock.val selected ∧
    senderHop4 c e4 r4 router redir clock selected (core.num.U32.from_be_bytes sa)
      (core.num.U32.from_be_bytes da) rq.tos = some hop ∧
    hd.requested.next_hop = .V4 (core.num.U32.to_be_bytes hop)

theorem header4_now_readback
    {s : StackDriven.IpState im} {rq : IpSend U32 fictionet_interface_datagrams.Leading} {dst : U32}
    {address : Option addresses.Address} {hd : layer.Header (Frame U32)}
    (header : Host.header4 (ipMem im) s.host rq dst address = ok (.Now hd)) :
    (∃ most, Host.payload_max4 (ipMem im) s.host dst = ok most ∧ rq.payload.val ≤ most.val) ∧
      address = some hd.requested.next_hop := by
  obtain ⟨most, limit, answered⟩ := IpEffect.header4_run (ipMem im) header
  cases (IpEffect.header_to_effect rq v4.HEADER most address (.Now hd)).mp answered with
  | now within _ _ => exact ⟨⟨most, limit, by scalar_tac⟩, rfl⟩

/-- A first octet that is neither 0 nor 127, read of the address. -/
theorem top4_ne {x top : U32} (shifted : x >>> 24#i32 = ok top) (notZero : top ≠ 0#u32) (notLoopback : top ≠ 127#u32) :
    x.val / 2 ^ 24 ≠ 0 ∧ x.val / 2 ^ 24 ≠ 127 := by
  rw [← top_octet4 shifted]
  exact ⟨fun h => notZero (UScalar.eq_of_val_eq h), fun h => notLoopback (UScalar.eq_of_val_eq h)⟩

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

/-- Everything `Ip.wrap` needs from the actual IPv4 header answer: legal arguments, a
payload within the path limit, and the
selected route row with the answered next hop. -/
theorem ipNativeRouted_header4_now
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {q : Whole.State}
    {rq : IpSend U32 fictionet_interface_datagrams.Leading} {sa da : Array U8 4#usize} {hd : layer.Header (Frame U32)}
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (source : rq.source = .V4 sa) (destination : rq.destination = .V4 da)
    (header : Host.header_for (ipMem im) s.host rq = ok (.Now hd)) :
    let src := core.num.U32.from_be_bytes sa
    let dst := core.num.U32.from_be_bytes da
    (rq.hop_limit.getD c.hop_limit).val ≠ 0 ∧
    (SendSource4 c e4 r4 s.host.now rq src dst) ∧
    dst.val / 2 ^ 24 ≠ 0 ∧ dst.val / 2 ^ 24 ≠ 127 ∧
    (∃ most, Host.payload_max4 (ipMem im) s.host dst = ok most ∧ rq.payload.val ≤ most.val) ∧
    ∃ selected, NativeWrap4Selected c e4 r4 s.host.redirect4_router (redirOf s.host) rq hd s.host.now selected := by
  intro src dst
  obtain ⟨sa', s24, source', ttl, hs24v, sourced⟩ :=
    inv.header4_source destination header
  cases addresses.Address.V4.inj (source'.symm.trans source)
  have routed (sourceOk : s24 ≠ 0#u32 → e4.any (fun e => e.address == src) = true ∨
        takenSender4 c e4 r4 s.host.now src = true)
      (run : IpEffect.Route4 (ipMem im) s.host rq s24 src dst (.Now hd)) :
      dst.val / 2 ^ 24 ≠ 0 ∧ dst.val / 2 ^ 24 ≠ 127 ∧
      (∃ most, Host.payload_max4 (ipMem im) s.host dst = ok most ∧ rq.payload.val ≤ most.val) ∧
      ∃ selected, NativeWrap4Selected c e4 r4 s.host.redirect4_router (redirOf s.host) rq hd s.host.now selected := by
    cases run with
    | routed first notZero notLoopback found made headerRun =>
      obtain ⟨most, address⟩ := header4_now_readback headerRun
      rw [address] at made
      cases made with
      | @some hop _ address =>
        have nextHop : hd.requested.next_hop = .V4 (core.num.U32.to_be_bytes hop) :=
          Library.ok_inj (address.symm.trans (addrOf_v4 hop).1)
        obtain ⟨selected, ordered, native⟩ := ipNativeRouted_hop4_selected inv hs24v sourceOk found
        obtain ⟨above, below⟩ := top4_ne first notZero notLoopback
        exact ⟨above, below, most, selected, sa, da, hop, source, destination, ordered, native, nextHop⟩
  rcases sourced with ⟨zero, ok_, route⟩ | ⟨assigned, sourced⟩
  · exact ⟨ttl, ok_, routed (absurd zero ·) route⟩
  have top : src.val / 2 ^ 24 ≠ 0 := fun h => assigned (UScalar.eq_of_val_eq (by rw [hs24v, h]; rfl))
  rcases sourced with ⟨holds, route⟩ | ⟨holds, ours, answer⟩
  · exact ⟨ttl, .inr ⟨top, .inl (inv.held4 holds)⟩, routed (fun _ => .inl (inv.held4 holds)) route⟩
  · obtain ⟨is, route⟩ := inv.taken_of_anyIp (top := s24) holds ours answer (by simp)
    exact ⟨ttl, .inr ⟨top, .inr is⟩, routed (fun _ => .inr is) route⟩

end StackGlue.Poll
