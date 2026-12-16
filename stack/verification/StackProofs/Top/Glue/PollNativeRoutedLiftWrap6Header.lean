import StackProofs.Top.Glue.PollNativeRoute6OperativeWrap
import StackProofs.Top.Glue.PollNativeRoutedLiftHeaderInv

/-! Native IPv6 wrapping with an independently retained IPv4 Redirect. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll


variable {R MB : Usize}

private theorem firstHop6_provisional_of_routed
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} {selected : Option U128}
    {src : List UInt8} {dst hop : U128} {tos : Nat}
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (native : hop6Of (selected.getD c.gateway6) e6 dst = some hop) :
    FirstHop (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none selected)
      (staticRoutePathView q.paths (redirOf s.host) true) ⟨true, src, natBytes 16 dst.val, tos⟩
      (natBytes 16 hop.val) := by
  have noRoutes : PathsInv c none { q.paths with routes := [] } := inv.toEvolvedCleared.paths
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
          have family : kept.key.ipv6 = false := by rw [← redirect]; rfl
          rw [same] at family
          cases family)
    rw [miss] at found
    cases found

/-- The actual IPv6 wrap gives the typed selected-route event with unchanged
persistent routes, an exact wire slice and the refreshed native readbacks. -/
theorem ipNativeRoutedInv_wrap6_of_header
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 16#usize} {hd : layer.Header (Frame U32)}
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s st.q)
    (aged : st.q.aged = s.host.now.val)
    (host : st.hostConfig c₀ g4 g6 = hostOf c e4 e6 g4 g6)
    (routes : st.routes6 = r6)
    (hFresh : Last6Fresh r6 s)
    (destination : rq.destination = .V6 da)
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Now hd))
    (now : U64) (hMono : s.host.now.val ≤ callTime now) (out : Slice U8)
    (outSize : out.length = hd.requested.bytes.val) :
    ∃ (selected : Option U128) (s' : StackDriven.IpState R MB) (out' : Slice U8),
      let frame : StackBoundary.Frame := ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩
      let after : Whole.State := { st.q with sent6 := st.q.sent6 ++ [(source6 frame.bytes, destination6 frame.bytes)] }
      let ev : IpNativeRoutedEv := .evolved
        (.routedWrap6 (.send6 s'.host.now.val (sendOf rq (wire (out.val.drop hd.len.val))) [frame] .sent)
          st.q.aged selected)
      (ipLayer R MB).wrap s now rq out = ok (s', out') ∧
      out'.length = out.length ∧ out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
      s'.host.now.val = max (callTime now) s.host.now.val ∧
      Last6Fresh r6 s' ∧ redirOf s'.host = redirOf s.host ∧
      IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s' after ∧
      IpNativeRoutedStep c₀ g4 g6 st ev { st with q := after } := by
  set dst := core.num.U128.from_be_bytes da
  obtain ⟨sa, nh, hSrcEq, hLenEq, hBytes40, hTos, hNextHop, hConf, hFit, hPay65,
      hp0, hp43, hp44, hp46, hp50, hp51, hp59, hp60, hd0, hd1, hdmc, hs1, hsmc, hs_ok⟩ :=
    ipNative_header6_now_arguments_of_fresh inv.toEvolvedV6Only hFresh aged destination
      ((header_for_v6_eq_cleared s rq da destination).trans header)
  obtain ⟨selected, hLongest, hHopEq⟩ := hConf
  have houtLen40 : out.length = 40 + rq.payload.val := outSize.trans hBytes40
  obtain ⟨out', hwb⟩ := ipv6_built_of_write c e4 e6 g4 g6 rq sa da nh out hSrcEq destination
    (by omega) (by omega) hp0 hp43 hp44 hp46 hp50 hp51 hp59 hp60 hd0 hd1 hdmc hs1 hsmc hs_ok
  obtain ⟨host', hWrap, hNow', _, hRedir, hFresh', hInv'⟩ :=
    ipNativeRoutedInv_wrap6_exact_with_redirect inv (fun _ => hMono) hSrcEq destination hwb.write_eq
  let s' : StackDriven.IpState R MB := { s with host := host' }
  let frame : StackBoundary.Frame :=
    ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩
  let after : Whole.State :=
    { st.q with sent6 := st.q.sent6 ++ [(source6 frame.bytes, destination6 frame.bytes)] }
  have hInvAfter : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s' after :=
    { hInv' with pmax := hInv'.pmax.frame rfl rfl rfl }
  have hFrameEq : frame = ⟨natBytes 16 nh.val, wire out'.val, rq.tos.val⟩ := by
    simp only [frame, hNextHop, hTos, (addrOf_v6 nh).2]
  have hDstBytes : destination6 frame.bytes = wire da.val := hwb.destination_eq
  have hKeyEq : Whole.key6 frame.bytes = ⟨true, wire sa.val, natBytes 16 dst.val, rq.tos.val⟩ := by
    simp only [Whole.key6, frame, hwb.source_eq, hwb.destination_eq, hwb.traffic_class_eq,
      dst, u128_from_be_bytes_wire]
  have hFrameLen : frame.bytes.length = 40 + rq.payload.val := by
    change (wire out'.val).length = _
    rw [wire_length]
    exact hwb.length_eq.trans houtLen40
  have hNoFrag : chainHasFragment (v6NextHeader frame.bytes) (v6Payload frame.bytes) = false := by
    simp only [frame, hwb.next_header_eq]
    exact chainHasFragment_nonext _ _ hp0 hp43 hp44 hp51 hp60
  let req := sendOf rq (wire (out.val.drop 40))
  have hFamily : req.ipv6 = true := by simp [req, RfcFormIpReading.ipSendOf, destination]
  have hDf : Ipv6DontFragmentHonored req [frame] .sent :=
    fun _ _ => Or.inl ⟨rfl, by simp, fun f mem => (List.mem_singleton.mp mem).symm ▸ hNoFrag⟩
  have hNd : Ipv6NdNoFragment req [frame] :=
    fun _ _ f mem => (List.mem_singleton.mp mem).symm ▸ hNoFrag
  have hLongestReq : LongestPrefixRoute6 (st.routes6.map toSpecRoute6) (addr6 req.destination)
      st.q.aged (selected.map UScalar.bv) := by
    have hReqDst : req.destination = natBytes 16 dst.val := by
      simp [req, RfcFormIpReading.ipSendOf, destination, RfcFormIpReading.ipAddrOf,
        IpLayerSend.ipWire_eq_wire, dst, u128_from_be_bytes_wire]
    rw [routes, hReqDst, addr6_natBytes, aged]
    exact hLongest
  let cfg := hostConfigWithStatic (hostOf c e4 e6 g4 g6) none selected
  have hSent6 : Whole.Sends6 cfg req frame := by rw [hFrameEq]; exact hwb.built
  have hWithin : frame.bytes.length ≤ min (st.q.cfg6 cfg).mtu6
      (st.q.paths.sendLimit (st.q.cfg6 cfg) (Whole.key6 frame.bytes)) := by
    rw [hKeyEq, hFrameLen]
    exact hFit
  have hTosFrame : frame.tos = trafficClass6 frame.bytes := by
    simp only [frame, hTos, hwb.traffic_class_eq]
  have hHostCfg : st.hostConfig c₀ g4 g6 = hostOf c e4 e6 g4 g6 := host
  have hLenVal : hd.len.val = 40 := by rw [hLenEq]; rfl
  have first : FirstHop (st.q.cfg6 cfg)
      (staticRoutePathView st.q.paths (redirOf s.host) true) (Whole.key6 frame.bytes) frame.nextHop := by
    rw [hKeyEq, hFrameEq, Whole.firstHop_cfg6]
    exact firstHop6_provisional_of_routed inv hHopEq.symm
  have replay := (staticRouteSendReplay_send6_routed (now := s'.host.now.val) inv.paths hFamily
    hSent6 hDf hNd first (Or.inl (Nat.le_min.mp hWithin).2) (Nat.le_min.mp hWithin).1 hTosFrame).1
  have step : IpNativeEvolvedStep c₀ g4 g6 st
      (.routedWrap6 (.send6 s'.host.now.val req [frame] .sent) st.q.aged selected)
      { st with q := after } := by
    apply ipNativeEvolvedStep_routedWrap6_of_replay (redir := redirOf s.host) hLongestReq
    simpa only [hHostCfg] using replay
  refine ⟨selected, s', out', hWrap, hwb.length_eq, by simpa only [hLenVal] using hwb.drop_eq,
    hNow', hFresh', hRedir, hInvAfter, ?_⟩
  rw [hLenVal]
  exact step

#print axioms ipNativeRoutedInv_wrap6_of_header

end StackGlue.Poll
