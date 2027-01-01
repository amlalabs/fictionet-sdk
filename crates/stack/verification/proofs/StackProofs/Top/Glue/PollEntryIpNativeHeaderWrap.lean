import StackProofs.Top.Glue.PollAnyIpSender4
import StackProofs.Top.Glue.PollAnyIpSender4Built
import StackProofs.Top.Glue.PollEntryIpConfiguredSendInv
import IpLayer.Top.Routed.SettleOwed
import IpLayer.Top.SetNow
import StackProofs.Top.Glue.PollEntryIpNativeRouted

/-! Exact native IPv4 and IPv6 `Ip.wrap` writebacks on `IpNativeEvolvedInv`
across the entire `68..65535` device MTU range with arbitrary live static routes
`r4`/`r6`, preserving `IpConfiguredRouteCache` and refreshing `last6`/`last6_until`
with `Last6Fresh r6` via `Host.set_now` at `callNow now`. -/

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

section NativeHeaderWraps

variable {im : IpMemory}

/-- `Ip.wrap` of an IPv4 packet writes the clock, the last IPv4 next hop and the counters of
Identifications, and nothing else. The MTU of the link is any of `68..65535`, the static routes
and the time of the call are arbitrary. -/
theorem ipNativeEvolvedInv_wrap4_exact
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {q : Whole.State}
    {rq : IpSend U32 fictionet_interface_datagrams.Leading} {sa da : Array U8 4#usize} {now : U64} {out out' : Slice U8}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (entries : Slice PathMtu4) (cache : IpLayerPmtu.Pmtu4View (ipMem im) s.host entries)
    (floorHeld : Bool)
    (hfloor : floorHeld = IpLayerPmtu.floorHeld4 entries s.host.path_mtu_entries.1.val
      (core.num.U32.from_be_bytes da) (if callNow now > s.host.now then callNow now else s.host.now)
      s.host.config.path_mtu_expiry_ms.1)
    (hsrc_eq : rq.source = .V4 sa) (hdst_eq : rq.destination = .V4 da)
    (hsrc_ok : SendSource4 c e4 r4 s.host.now rq (core.num.U32.from_be_bytes sa) (core.num.U32.from_be_bytes da))
    (id : U16) (after : id4.Identifications)
    (hAllocation :
      let eff := if callNow now > s.host.now then callNow now else s.host.now
      let tuple : id4.Tuple := ⟨core.num.U32.from_be_bytes sa, core.num.U32.from_be_bytes da, rq.protocol⟩
      if (sendOf rq []).df4 floorHeld then id = 0#u16 ∧ after = s.host.ident4
      else ∃ lifetime : U64,
        Host.identification_lifetime (ipMem im) s.host = ok lifetime ∧
        lifetime.val = max 120000 (max 1 c.reassembly_timeout_ms.val) ∧
        id4.Identifications.take s.host.ident4 tuple eff lifetime (s.host.icmp.len > 0#usize) = ok (id, after) ∧
        IpLayerId4.Issue s.host.ident4 after tuple eff lifetime (s.host.icmp.len > 0#usize) id)
    (hw : IpLayerTop.Ipv4Written rq.options (if callNow now > s.host.now then callNow now else s.host.now)
        { tos := rq.tos, identification := id,
          dont_fragment := (sendOf rq []).df4 floorHeld, ttl := rq.hop_limit.getD c.hop_limit,
          protocol := rq.protocol, source := core.num.U32.from_be_bytes sa,
          destination := core.num.U32.from_be_bytes da } out out') :
    let eff := if callNow now > s.host.now then callNow now else s.host.now
    ∃ last until_,
      let host := { s.host with now := eff, last4 := last, last4_until := until_, ident4 := after }
      (ipLayer im).wrap s now rq out = ok ({ s with host }, out') ∧
      ((sendOf rq []).df4 floorHeld = true ∧ after = s.host.ident4 ∨
        (sendOf rq []).df4 floorHeld = false ∧ ∃ lifetime : U64,
          lifetime.val = max 120000 (max 1 c.reassembly_timeout_ms.val) ∧
          IpLayerId4.Issue s.host.ident4 after
            ⟨core.num.U32.from_be_bytes sa, core.num.U32.from_be_bytes da, rq.protocol⟩
            eff lifetime (s.host.icmp.len > 0#usize) id) ∧
      (∀ d nh, last = (d, some nh) →
        s.host.redirect4_set = false ∧
        ∀ src tos, src.val / 2 ^ 24 ≠ 0 → e4.any (fun e => decide (e.address = src)) = true →
          hop4For c e4 none src d tos = some nh) ∧
      IpConfiguredRouteCache c e6 r4 r6 { s with host } ∧
      (s.host.redirect4_set = true → last = (0#u32, none)) := by
  obtain rfl := hinv.cfgEq
  obtain ⟨last, until_, run, hops, identification⟩ := wrap4_writes hinv.memLaws hinv.addr4 cache hfloor hsrc_eq hdst_eq
    (fun one => by
      obtain rfl := hinv.routes4_empty_iff.mp one.noRoute
      simpa [takenSender4_nil] using (hsrc_ok.resolve_left fun zero => one.assigned zero.1).2) hAllocation hw
  have clock := ipEff_val now s.host.now
  refine ⟨last, until_, run, identification, fun d nh same => ?_,
    ⟨fun routed => ?_, fun src dst nh same => ?_⟩, fun redirect => ?_⟩
  · rcases hops with rfl | rfl | ⟨_, _, rfl, noRedirect, _, hop⟩
    · exact hinv.last4 d nh same
    · cases same
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      exact ⟨noRedirect, fun src tos _ own => hop src tos own⟩
  · rcases hops with rfl | rfl | ⟨_, _, _, _, noRoute, _⟩
    · exact hinv.routeCache.last4_empty routed
    · rfl
    · exact absurd (hinv.routes4_empty_iff.mp noRoute) routed
  · obtain ⟨own, asked, before, rest⟩ := hinv.routeCache.last6_valid src dst nh same
    exact ⟨own, asked, before.trans (clock ▸ le_max_right _ _), rest⟩
  · rcases hops with rfl | rfl | ⟨_, _, _, noRedirect, _⟩
    · exact hinv.last4Redir redirect
    · rfl
    · cases redirect.symm.trans noRedirect

end NativeHeaderWraps

#print axioms ipNativeEvolvedInv_wrap4_exact

end StackGlue.Poll
