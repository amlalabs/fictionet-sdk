import StackProofs.Top.Glue.PollNativeRoute6OperativeWrap
import StackProofs.Top.Glue.PollNativeRoutedLiftHeaderInv

/-! Native IPv6 wrapping with an independently retained IPv4 Redirect. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll


variable {im : IpMemory}

theorem firstHop6_provisional_of_routed
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {q : Whole.State} {selected : Option U128}
    {src : List UInt8} {dst hop : U128} {tos : Nat}
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (native : hop6Of (selected.getD c.gateway6) e6 dst = some hop) :
    FirstHop (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none selected)
      (staticRoutePathView q.paths (redirOf s.host) true) ⟨true, src, natBytes 16 dst.val, tos⟩
      (natBytes 16 hop.val) := by
  have noRoutes : RoutedPaths c none s.host.redirect4_router { q.paths with routes := [] } := inv.toEvolvedCleared.paths
  have first := ipv6_provisionalFirstHop_of_hop6Of (e4 := e4) (g4 := g4) (g6 := g6)
    (src := src) (tos := tos) noRoutes native
  generalize natBytes 16 hop.val = bytes at first ⊢
  cases first with
  | onLink localRoute => exact .onLink localRoute
  | cached entry _ found _ _ => simp [staticRoutePathView, HostPaths.route] at found
  | byDefault _ remote _ listed usable legal =>
    refine .byDefault _ remote (fun entry found => ?_) listed usable legal
    have miss := staticRoutePathView_lookup_miss (st := q.paths) (redir := redirOf s.host)
      (k := ⟨true, src, natBytes 16 dst.val, tos⟩) (by
        intro kept redirect same
        cases slot : redirOf s.host with
        | none => simp [activeRedirect, slot] at redirect
        | some value =>
          obtain ⟨a, b, t, g⟩ := value
          simp only [activeRedirect, slot, Option.map_some, Option.some.injEq] at redirect
          have family : kept.1.ipv6 = false := (congrArg (·.1.ipv6) redirect).symm
          rw [same] at family
          cases family)
    rw [miss] at found
    cases found

/-- What `Ip.wrap` wrote for the IPv6 send `rq`, with IP at `host` after it: a whole packet, the octets `out'`. Of the first hop
it says nothing. -/
structure Wrote6 (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128) (s : StackDriven.IpState im) (q : Whole.State) (rq : IpSend U32 Unit) (now : U64)
    (out out' : Slice U8) (host : StackDifftest.StackHost im) : Prop where
  length : out'.length = out.length
  payload : out'.val.drop 40 = out.val.drop 40
  clock : host.now.val = max (callTime now) s.host.now.val
  built : ∀ hop, Whole.Sends6 (sendHost c e4 e6 g4 g6 r4 r6 s.host.now rq) (sendOf rq (wire (out.val.drop 40)))
    ⟨hop, wire out'.val, rq.tos.val⟩
  honored : ∀ hop, Ipv6DontFragmentHonored (sendOf rq (wire (out.val.drop 40))) [⟨hop, wire out'.val, rq.tos.val⟩] .sent
  neighbor : ∀ hop, Ipv6NdNoFragment (sendOf rq (wire (out.val.drop 40))) [⟨hop, wire out'.val, rq.tos.val⟩]
  key : Whole.key6 (wire out'.val) = sendKey (sendOf rq (wire (out.val.drop 40)))
  next : v6NextHeader (wire out'.val) = rq.protocol.val
  fits : (wire out'.val).length ≤ min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
    (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) (Whole.key6 (wire out'.val)))
  tos : rq.tos.val = trafficClass6 (wire out'.val)
  redirect : redirOf host = redirOf s.host
  ident4 : host.ident4 = s.host.ident4
  fresh : Last6Fresh r6 { s with host }
  inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host }
    { q with sent6 := q.sent6 ++ [(source6 (wire out'.val), destination6 (wire out'.val))] }

/-- **An IPv6 send whose arguments and size are allowed is written**, whatever its first hop. -/
theorem ipNativeRoutedInv_wrap6_written {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {q : Whole.State} {rq : IpSend U32 Unit} {sa da : Array U8 16#usize}
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q) (args : SendArguments6 c e6 r6 s.host.now rq sa da)
    (fits : 40 + rq.payload.val ≤ min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
      (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6))
        ⟨true, wire sa.val, natBytes 16 (core.num.U128.from_be_bytes da).val, rq.tos.val⟩))
    (short : rq.payload.val ≤ 65535) (now : U64) (admitted : s.host.now.val ≤ callTime now) (out : Slice U8)
    (length : out.length = 40 + rq.payload.val) :
    ∃ host out', (ipLayer im).wrap s now rq out = ok ({ s with host }, out') ∧
      Wrote6 c e4 e6 r4 r6 g4 g6 s q rq now out out' host := by
  obtain ⟨out', wrote⟩ := args.write e4 g4 g6 r4 0#u128 out (by omega) (by omega)
  obtain ⟨host, run, clock, _, redirect, ident4, fresh, left⟩ :=
    ipNativeEvolvedInv_wrap6_exact_with_redirect inv (fun _ => admitted) args.source args.destination wrote.write_eq
  have whole : chainHasFragment (v6NextHeader (wire out'.val)) (v6Payload (wire out'.val)) = false := by
    rw [wrote.next_header_eq]
    exact chainHasFragment_nonext _ _ args.p0 args.p43 args.p44 args.p51 args.p60
  have key : Whole.key6 (wire out'.val) = sendKey (sendOf rq (wire (out.val.drop 40))) := by
    rw [args.key]
    simp only [Whole.key6, wrote.source_eq, wrote.destination_eq, wrote.traffic_class_eq, u128_from_be_bytes_wire]
  exact ⟨host, out', run, {
    length := wrote.length_eq
    payload := wrote.drop_eq
    clock
    built := fun _ => wrote.built
    honored := fun _ _ _ => .inl ⟨rfl, by simp, fun _ inside => by cases List.mem_singleton.mp inside; exact whole⟩
    neighbor := fun _ _ _ _ inside => by cases List.mem_singleton.mp inside; exact whole
    key
    next := wrote.next_header_eq
    fits := by rw [key, args.key, wire_length]; exact (wrote.length_eq.trans length).le.trans fits
    tos := wrote.traffic_class_eq.symm
    redirect, ident4, fresh
    inv := { left with pmax := left.pmax.frame rfl rfl rfl } }⟩

/-- The actual IPv6 wrap gives the typed selected-route event with unchanged
persistent routes, an exact wire slice and the refreshed native readbacks. -/
theorem ipNativeRoutedInv_wrap6_of_header
    {c₀ c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 16#usize} {hd : layer.Header (Frame U32)}
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s st.q)
    (aged : st.q.aged = s.host.now.val)
    (view : SendView c₀ c e4 e6 r4 r6 g4 g6 st)
    (destination : rq.destination = .V6 da)
    (header : Host.header_for (ipMem im) s.host rq = ok (.Now hd))
    (now : U64) (hMono : s.host.now.val ≤ callTime now) (out : Slice U8)
    (outSize : out.length = hd.requested.bytes.val) :
    ∃ (selected : Option U128) (s' : StackDriven.IpState im) (out' : Slice U8),
      let frame : StackBoundary.Frame := ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩
      let after : Whole.State := { st.q with sent6 := st.q.sent6 ++ [(source6 frame.bytes, destination6 frame.bytes)] }
      let ev : IpNativeRoutedEv := .evolved
        (.routedWrap6 (.send6 s'.host.now.val (sendOf rq (wire (out.val.drop hd.len.val))) [frame] .sent)
          st.q.aged (senderOf c e4 e6 r4 r6 s.host.now rq) selected)
      (ipLayer im).wrap s now rq out = ok (s', out') ∧
      out'.length = out.length ∧ out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
      s'.host.now.val = max (callTime now) s.host.now.val ∧
      Last6Fresh r6 s' ∧ redirOf s'.host = redirOf s.host ∧ s'.host.ident4 = s.host.ident4 ∧
      IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s' after ∧
      IpNativeRoutedStep c₀ st ev { st with q := after } := by
  set dst := core.num.U128.from_be_bytes da
  obtain ⟨sa, nh, args, size, bytes, tos, nextHop, ⟨selected, longest, chosen⟩, fits, short⟩ :=
    ipNative_header6_now_arguments_of_fresh inv.toEvolvedV6Only aged destination
      ((header_for_v6_eq_cleared s rq da destination).trans header)
  obtain ⟨host, out', run, wrote⟩ :=
    ipNativeRoutedInv_wrap6_written inv args fits short now hMono out (outSize.trans bytes)
  have forty : hd.len.val = 40 := by rw [size]; rfl
  have key := wrote.key.trans (args.key _)
  have hop : addrOf hd.requested.next_hop = natBytes 16 nh.val := by rw [nextHop, (addrOf_v6 nh).2]
  let cfg := hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none selected) (senderOf c e4 e6 r4 r6 s.host.now rq)
  let frame : StackBoundary.Frame := ⟨natBytes 16 nh.val, wire out'.val, rq.tos.val⟩
  have first : FirstHop (st.q.cfg6 cfg) (staticRoutePathView st.q.paths (redirOf s.host) true) (Whole.key6 frame.bytes)
      frame.nextHop := by
    rw [key, Whole.firstHop_cfg6]
    exact (firstHop6_taking rfl).mpr (firstHop6_provisional_of_routed inv chosen.symm)
  have within := Nat.le_min.mp wrote.fits
  have replay := (staticRouteSendReplay_send6_routed (cfg := cfg) (frame := frame) (now := host.now.val) inv.paths (args.family _)
    (wrote.built _) (wrote.honored _) (wrote.neighbor _) first (.inl within.2) within.1 wrote.tos).1
  refine ⟨selected, { s with host }, out', run, wrote.length, by rw [forty]; exact wrote.payload, wrote.clock, wrote.fresh,
    wrote.redirect, wrote.ident4, wrote.inv, ?_⟩
  rw [forty, hop, tos]
  refine ⟨ipEvolvedStep_routedWrap6_of_replay (redir := redirOf s.host) ⟨s.host.now, aged.symm, view.taking _⟩ ?_
    (by simpa only [view.host] using replay), IpEvolvedEv.noEnd4 rfl⟩
  refine longest6_set (first := st.default6) ?_
  rw [show triedOrder _ st.default6 st.routes6 = r6 from view.rows6, show (sendOf rq (wire (out.val.drop 40))).destination =
      natBytes 16 dst.val by
    simp [RfcFormIpReading.ipSendOf, destination, RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire, dst,
      u128_from_be_bytes_wire], addr6_natBytes, aged]
  exact longest

#print axioms ipNativeRoutedInv_wrap6_written
#print axioms ipNativeRoutedInv_wrap6_of_header

end StackGlue.Poll
