import StackProofs.Top.Glue.PollEntryIpNativeHeaderV6
import StackProofs.Top.Glue.PollAnyIpSend6Arguments
import StackProofs.Top.Glue.PollNativeStaticRoute6WrapReplay

/-! Native IPv6 `Now`-header wrap replay across initialization and all native
route branches (on-link, static override, and default fallback). Derives
`Host.route6_for`, `Ipv6BuiltOfWrite`, and unfragmented wire evidence directly
from the actual `Host.header_for = ok (.Now hd)` result without requiring caller
write, hop, or fragmentation premises. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams
open IpLayerWire IpLayerHost IpLayerSend IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host Machines
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

section NativeNowWrapV6

variable {R MB : Usize}

/-- Derive the actual `Host.route6_for` lookup and IPv6 argument validity
witnesses directly from a native IPv6 `Now` header (`Host.header_for = ok (.Now hd)`),
covering initialization as well as held and cached sources. -/
theorem ipNative_header6_now_route_and_arguments
    {s : Stack R MB} {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {q : Whole.State} {rq : IpSend U32 Unit} {da : Array U8 16#usize}
    {hd : layer.Header (fictionet_interface_packets.Frame U32)}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s.ip q)
    (ready : IpLast6FreshAtPollClock s)
    (destination : rq.destination = .V6 da)
    (header : Host.header_for (ipMem R MB) s.ip.host rq = ok (.Now hd)) :
    let dst := core.num.U128.from_be_bytes da
    ∃ (sa : Array U8 16#usize) (hop : U128),
      Host.route6_for (ipMem R MB) s.ip.host rq dst =
        ok (.Ok (some (.V6 (core.num.U128.to_be_bytes hop)))) ∧
      SendArguments6 c e6 r6 s.ip.host.now rq sa da := by
  dsimp only
  set dst := core.num.U128.from_be_bytes da
  have hrun := (IpEffect.header_for_effect (ipMem R MB) s.ip.host rq (.Now hd)).mp header
  have hroute0 : ∃ nextHop, Host.route6_for (ipMem R MB) s.ip.host rq dst = ok (.Ok (some nextHop)) := by
    cases hrun with
    | unspecified hde _ _ _ _ _ _ | held hde _ _ _ _ _ _ | anyIp hde _ _ _ _ _ _ _ =>
      rw [destination] at hde; cases hde
    | v6 hde hfound hht =>
      obtain rfl := addresses.Address.V6.inj (destination.symm.trans hde)
      have hhop := (IpEffect.hop6_for_effect (ipMem R MB) s.ip.host rq dst _).mp hfound
      cases hhop with
      | noHop _ _ =>
        have htr := (IpEffect.header_to_effect rq v6.HEADER s.ip.host.payload_max.2 none _).mp hht
        cases htr
      | fits hrt _ _ => exact ⟨_, hrt⟩
    | v6Refused hde hfound =>
      obtain rfl := addresses.Address.V6.inj (destination.symm.trans hde)
      have hhop := (IpEffect.hop6_for_effect (ipMem R MB) s.ip.host rq dst _).mp hfound
      cases hhop with
      | refused hrt =>
        have hrtRun := (IpEffect.route6_for_effect (ipMem R MB) s.ip.host rq dst _).mp hrt
        cases hrtRun with
        | checked _ _ _ _ _ _ _ hpick =>
          cases hpick with
          | lookup _ _ hlu => cases hlu
  obtain ⟨nextHop, hrt0⟩ := hroute0
  obtain ⟨hop, _, hopEq, _, _, _, _, _, _, _⟩ :=
    ipNative_header6_now_at_poll_clock inv ready destination header
  have hclockHop := ipNative_route6_for_at_poll_clock inv ready hrt0
  rw [hopEq] at hclockHop
  have hnextEq : nextHop = .V6 (core.num.U128.to_be_bytes hop) := Option.some.inj hclockHop
  subst hnextEq
  obtain ⟨sa, args⟩ := inv.sendArguments6 destination hrt0
  exact ⟨sa, hop, hrt0, args⟩

/-- The actual IPv6 `Now` header supplies the next hop, write, unfragmented wire
evidence, and poll-clock route for provisional singleton send replay with exact
wrapped bytes, max native clock, `Last6Fresh`, persistent `sent6` history, and
preserved IPv4 route-clean evidence. -/
theorem ipNative_route6_wrap_of_header
    {s : Stack R MB} {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {q : Whole.State} {rq : IpSend U32 Unit} {da : Array U8 16#usize}
    {hd : layer.Header (fictionet_interface_packets.Frame U32)}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s.ip q)
    (ready : IpLast6FreshAtPollClock s) (aged : q.aged = s.ip.host.now.val)
    (destination : rq.destination = .V6 da)
    (header : Host.header_for (ipMem R MB) s.ip.host rq = ok (.Now hd))
    (out : Slice U8) (size : out.length = hd.requested.bytes.val) :
    let dst := core.num.U128.from_be_bytes da
    let selected := selectRoute6 r6 dst (callNow s.last_now)
    let cfg := hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none selected)
      (senderOf c e4 e6 r4 r6 s.ip.host.now rq)
    let req := sendOf rq (wire (out.val.drop hd.len.val))
    let now := max (callTime s.last_now) s.ip.host.now.val
    ∃ s' out',
      let frame : StackBoundary.Frame :=
        ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩
      let after := { q with sent6 := q.sent6 ++ [(source6 frame.bytes, destination6 frame.bytes)] }
      (ipLayer R MB).wrap s.ip s.last_now rq out = ok (s', out') ∧
      out'.length = out.length ∧
      (wire out'.val).length = hd.requested.bytes.val ∧
      out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
      s'.host.now.val = now ∧
      Last6Fresh r6 s' ∧
      LongestPrefixRoute6 (r6.map toSpecRoute6) (addr6 (destination6 frame.bytes)) now
        (selected.map UScalar.bv) ∧
      StaticRouteSendReplay cfg q (redirOf s.ip.host) true (.send6 now req [frame] .sent) after ∧
      IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s' after ∧
      redirOf s'.host = redirOf s.ip.host ∧
      (IpNativeStaticRoutes4Clean e4 r4 s.ip q.paths → IpNativeStaticRoutes4Clean e4 r4 s' after.paths) := by
  dsimp only
  have fresh : Last6Fresh r6 s.ip := by
    intro nonempty stored
    have live : liveRoutes6 s.ip ≠ [] := by rwa [inv.routes6Take]
    exact (ready.2 live).resolve_left stored
  obtain ⟨_, post⟩ := ipNativeEvolvedInv_header_v6 inv fresh aged destination
  have same := Library.ok_inj (post.header_eq.symm.trans header)
  obtain ⟨_, _, _, bytes, _, _, _, _⟩ := post.now hd same
  obtain ⟨_, _, _, _, _, _, fitsLink, lenEq, _, _⟩ :=
    ipNative_header6_now_at_poll_clock inv ready destination header
  have length : hd.len.val = 40 := by
    rw [lenEq]
    unfold v6.HEADER fictionet_proto_ip.ipv6.HEADER
    rfl
  have outSize : out.length = 40 + rq.payload.val := by
    rw [size, bytes, length]
  have payloadMax : rq.payload.val ≤ 65535 := by
    have hle : rq.payload.val ≤ s.ip.host.payload_max.2.val := by scalar_tac
    rw [inv.pmax.payload6] at hle
    omega
  obtain ⟨sa, hop, lookup, args⟩ :=
    ipNative_header6_now_route_and_arguments inv ready destination header
  obtain ⟨out', written⟩ := args.write e4 g4 g6 r4 hop out (by omega) (by omega)
  have unfragmented : chainHasFragment (v6NextHeader (wire out'.val)) (v6Payload (wire out'.val)) = false := by
    rw [written.next_header_eq]
    exact chainHasFragment_nonext _ _ args.p0 args.p43 args.p44 args.p51 args.p60
  obtain ⟨s', wrapped, outLen, drop, clock, fresh', longest, replay, inv', redir, clean⟩ :=
    ipNative_route6_wrap_replay inv ready aged args.source destination header lookup
      outSize written unfragmented
  refine ⟨s', out', wrapped, outLen, ?_, ?_, clock, fresh', longest, ?_, inv', redir, clean⟩
  · rw [wire_length]
    exact outLen.trans size
  · rw [length]
    exact drop
  · simpa only [length] using replay

end NativeNowWrapV6

#print axioms ipNative_header6_now_route_and_arguments
#print axioms ipNative_route6_wrap_of_header

end StackGlue.Poll
