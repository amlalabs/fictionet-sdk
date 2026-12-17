import StackProofs.Top.Glue.PollNativeTransportRouteHistory

/-! The route event of the native wrap, tied to its actual header, packet
and reached history prefix on either device medium. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerHost IpLayerSend IpLayerTop IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

private theorem transport_route_shadow_config
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    ({ st with q := withShadowQSix st.q s.host.six e6 } : IpEvolvedState).hostConfig c₀ =
      hostOf c e4 e6 st.groups4 st.groups6 := by
  unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
  rw [atSt.addrs4Eq]
  exact hostsOfConfig_now atSt.cfgBase atSt.inv.shadowRouted.six

private theorem transport_route_shadow_header {s : StackDriven.IpState R MB} {e6 : List Cidr6}
    {rq : IpSend U32 Unit} {hd : layer.Header (Frame U32)}
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Now hd)) :
    Host.header_for (ipMem R MB) (withShadowSix s e6).host rq = ok (.Now hd) := by
  change Host.header_for (ipMem R MB) (withSixLimHost s.host _ _) rq = _
  rwa [host_header_for_sixLim]

private theorem transport_route_restore_six
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    {event : IpNativeRoutedEv} {q' : Whole.State}
    (preserves : event.PreservesSix)
    (step : IpNativeRoutedStep c₀ { st with q := withShadowQSix st.q s.host.six e6 }
      event { st with q := q' }) :
    IpNativeRoutedStep c₀ st event { st with q := { q' with six := st.q.six } } := by
  have defaultEq : st.q.six.defaultRouter = (shadowQSixOf e6 s.host.six).defaultRouter := by
    unfold Whole.Six.defaultRouter
    rw [atSt.inv.six.gateway, atSt.inv.six.router]
    rfl
  obtain ⟨_, restored⟩ := ipNativeRoutedStep_lift_six preserves atSt.inv.six.held defaultEq step
  simpa only [withShadowQSix] using restored

/-- Read the exact IPv4 transport route on the request and frame of the
native wrap. The wrap may advance the time, while the selected route was
looked up against the clock at which the native header answered. -/
theorem IpNativeUnifiedRel.transport_wrap_v4
    {c₀ e4₀ g4 g6 six₀ ctor s l h}
    (live : IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h)
    {rq : IpSend U32 Unit} {da : Array U8 4#usize} {hd : layer.Header (Frame U32)}
    (destination : rq.destination = .V4 da)
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Now hd))
    {now : U64} {out out' : Slice U8} {s' : StackDriven.IpState R MB}
    (size : out.length = hd.requested.bytes.val)
    (actual : (ipLayer R MB).wrap s now rq out = ok (s', out')) :
    let req := sendOf rq (wire (out.val.drop hd.len.val))
    let frame : StackBoundary.Frame := ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩
    ∃ c e4 e6 r4 r6 st after address selected dg evicted,
      IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st ∧
      NativeWrap4Selected c e4 r4 (redirOf s.host) rq hd s.host.now selected ∧
      NativeTransportRoute4 st s.host.now.val req selected ∧
      IpNativeRoutedStep c₀ st
        (.evolved (.routedWrap4
          (.send4 s'.host.now.val 0 req (.sent frame.nextHop [dg]) [frame] .sent)
          s.host.now.val address selected (redirOf s.host) evicted)) after := by
  intro req frame
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := live
  obtain ⟨selected, shadow', bytes, dg, evicted, wrap, _, _, _, chosen, longest, _, _, _, _, _, _, _, _, _, step⟩ :=
    ipNativeRoutedInv_wrap4_of_header (st := { st with q := withShadowQSix st.q s.host.six e6 })
      atSt.inv.shadowRouted atSt.aged (transport_route_shadow_config atSt)
      (by rw [atSt.cfgBase]) atSt.addrs4Eq atSt.routes4Eq atSt.noStale4 destination (transport_route_shadow_header header) now out size
  obtain ⟨reached, run, _, _, sameShadow⟩ := sixLim_transport_swap
    (f := fun ip => (ipLayer R MB).wrap ip now rq out)
    (fun ip configured cap => ip_layer_wrap_sixLim (ipMem R MB) ip now rq out configured cap) wrap
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (run.symm.trans actual))
  have finalClock : shadow'.host.now = reached.host.now := (congrArg (·.host.now) sameShadow).symm
  have restored := transport_route_restore_six atSt (step := step) (by trivial)
  have stepAt : IpNativeRoutedStep c₀ st
      (.evolved (.routedWrap4 (.send4 shadow'.host.now.val 0 req
        (.sent (addrOf hd.requested.next_hop) [dg])
        [⟨addrOf hd.requested.next_hop, wire bytes.val, hd.requested.tos.val⟩] .sent)
        st.q.aged (senderOf c e4 e6 r4 r6 s.host.now rq) selected (redirOf s.host) evicted)) _ := restored
  rw [finalClock, atSt.aged] at stepAt
  refine ⟨c, e4, e6, r4, r6, st, _, _, selected, dg, evicted, atSt, chosen, ⟨atSt.aged.symm, ?_⟩, stepAt⟩
  rw [← atSt.aged, atSt.routes4Eq]
  exact longest

/-- The exact IPv6 counterpart. IPv6's native direct/link-local/multicast
choice takes precedence over its operative longest-prefix or default hop. -/
theorem IpNativeUnifiedRel.transport_wrap_v6
    {c₀ e4₀ g4 g6 six₀ ctor s l h}
    (live : IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h)
    {rq : IpSend U32 Unit} {da : Array U8 16#usize} {hd : layer.Header (Frame U32)}
    (fresh : Last6Fresh (liveRoutes6 s) s)
    (destination : rq.destination = .V6 da)
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Now hd))
    {now : U64} {out out' : Slice U8} {s' : StackDriven.IpState R MB}
    (admitted : s.host.now.val ≤ callTime now)
    (size : out.length = hd.requested.bytes.val)
    (actual : (ipLayer R MB).wrap s now rq out = ok (s', out')) :
    let req := sendOf rq (wire (out.val.drop hd.len.val))
    let frame : StackBoundary.Frame := ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩
    ∃ c e4 e6 r4 r6 st after selected hop,
      IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st ∧
      hd.requested.next_hop = .V6 (core.num.U128.to_be_bytes hop) ∧
      ConfiguredHop6 c e6 r6 s.host.now (core.num.U128.from_be_bytes da) (some hop) ∧
      NativeTransportRoute6 st s.host.now.val req selected ∧
      IpNativeRoutedStep c₀ st
        (.evolved (.routedWrap6 (.send6 s'.host.now.val req [frame] .sent)
          s.host.now.val (senderOf c e4 e6 r4 r6 s.host.now rq) selected)) after := by
  intro req frame
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := live
  have fresh' : Last6Fresh r6 (withShadowSix s e6) := by
    change Last6Fresh r6 s
    have routeTable : liveRoutes6 s = r6 := atSt.inv.shadowRouted.routes6Take
    rwa [← routeTable]
  have shadowHeader := transport_route_shadow_header (e6 := e6) header
  obtain ⟨_, hop, _, _, _, _, nextHop, chosen, _⟩ :=
    ipNative_header6_now_arguments_of_fresh atSt.inv.shadowRouted.toEvolvedV6Only fresh'
      atSt.aged destination ((header_for_v6_eq_cleared (withShadowSix s e6) rq da destination).trans shadowHeader)
  obtain ⟨selected, shadow', bytes, wrap, _, _, _, _, _, _, step⟩ :=
    ipNativeRoutedInv_wrap6_of_header (st := { st with q := withShadowQSix st.q s.host.six e6 })
      atSt.inv.shadowRouted atSt.aged atSt.shadowSendView fresh'
      destination shadowHeader now admitted out size
  obtain ⟨reached, run, _, _, sameShadow⟩ := sixLim_transport_swap
    (f := fun ip => (ipLayer R MB).wrap ip now rq out)
    (fun ip configured cap => ip_layer_wrap_sixLim (ipMem R MB) ip now rq out configured cap) wrap
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (run.symm.trans actual))
  have finalClock : shadow'.host.now = reached.host.now := (congrArg (·.host.now) sameShadow).symm
  have restored := transport_route_restore_six atSt (step := step) (by trivial)
  have stepAt : IpNativeRoutedStep c₀ st
      (.evolved (.routedWrap6 (.send6 shadow'.host.now.val req
        [⟨addrOf hd.requested.next_hop, wire bytes.val, hd.requested.tos.val⟩] .sent)
        st.q.aged (senderOf c e4 e6 r4 r6 s.host.now rq) selected)) _ := restored
  rw [finalClock, atSt.aged] at stepAt
  exact ⟨c, e4, e6, r4, r6, st, _, selected, hop, atSt, nextHop, chosen, stepAt.transport_route, stepAt⟩

/-- The native IPv4 hop is the on-link destination, a full-key Redirect,
the selected static gateway, or the configured default after an exact miss. -/
theorem NativeWrap4Selected.transport_next_hop
    {c : Config} {e4 : List Cidr4} {r4 : List routes.Route4}
    {redir : Option (U32 × U32 × U8 × U32)} {rq : IpSend U32 Unit}
    {hd : layer.Header (Frame U32)} {lookup : U64} {selected : Option U32}
    (chosen : NativeWrap4Selected c e4 r4 redir rq hd lookup selected) :
    ∃ (sa da : Array U8 4#usize) (hop : U32),
      let src := core.num.U32.from_be_bytes sa
      let dst := core.num.U32.from_be_bytes da
      rq.source = .V4 sa ∧ rq.destination = .V4 da ∧
      hd.requested.next_hop = .V4 (core.num.U32.to_be_bytes hop) ∧
      (((direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) = true ∨
          (takenSender4 c e4 r4 lookup src && takenDirect4 e4 src dst) = true) ∧ hop = dst) ∨
        (∃ gw, redir = some (src, dst, rq.tos, gw) ∧ gatewayHop4 e4 gw = some hop) ∨
        (∃ gw, selected = some gw ∧ gatewayHop4 e4 gw = some hop) ∨
        (selected = none ∧
          (∀ row ∈ r4.map toSpecRoute4, ¬ routeMatches4 lookup.val dst.bv row) ∧
          c.gateway4 ≠ 0#u32 ∧ gatewayHop4 e4 c.gateway4 = some hop)) := by
  obtain ⟨sa, da, hop, srcEq, dstEq, ordered, native, wrote⟩ := chosen
  let src := core.num.U32.from_be_bytes sa
  let dst := core.num.U32.from_be_bytes da
  refine ⟨sa, da, hop, srcEq, dstEq, wrote, ?_⟩
  have fallback (run : (match selected with
      | none => if c.gateway4 = 0#u32 then none else gatewayHop4 e4 c.gateway4
      | some gw => gatewayHop4 e4 gw) = some hop) :
      (∃ gw, selected = some gw ∧ gatewayHop4 e4 gw = some hop) ∨
      (selected = none ∧
        (∀ row ∈ r4.map toSpecRoute4, ¬ routeMatches4 lookup.val dst.bv row) ∧
        c.gateway4 ≠ 0#u32 ∧ gatewayHop4 e4 c.gateway4 = some hop) := by
    cases selected with
    | some gateway => exact .inl ⟨gateway, rfl, run⟩
    | none =>
      have absent := ordered.toLongestPrefixRoute4
      have gateway : c.gateway4 ≠ 0#u32 := by
        intro zero
        simp [zero] at run
      exact .inr ⟨rfl, absent, gateway, by simpa [gateway] using run⟩
  unfold senderHop4 at native
  split at native
  · rename_i near
    exact .inl ⟨.inr near, (Option.some.inj native).symm⟩
  unfold hop4WithStatic at native
  split at native
  · rename_i localHop
    exact .inl ⟨.inl localHop, (Option.some.inj native).symm⟩
  · cases redirectEq : redir with
    | none =>
      apply Or.inr
      apply Or.inr
      apply fallback
      rw [redirectEq] at native
      cases selected <;> exact native
    | some value =>
      obtain ⟨rs, rd, rt, rg⟩ := value
      by_cases matched : rs = src ∧ rd = dst ∧ rt = rq.tos
      · obtain ⟨rfl, rfl, rfl⟩ := matched
        refine .inr (.inl ⟨rg, rfl, ?_⟩)
        simpa [src, dst, redirectEq] using native
      · refine .inr (.inr (fallback ?_))
        simp only [redirectEq, ite_eq_right (show ¬ (rs = core.num.U32.from_be_bytes sa ∧
          rd = core.num.U32.from_be_bytes da ∧ rt = rq.tos) from matched)] at native
        cases selected <;> exact native

/-- Native IPv6 uses the on-link destination, the longest-prefix gateway, or
its configured default only after the actual lookup for this destination
has no live match. -/
theorem configuredHop6_transport_next_hop
    {c : Config} {e6 : List Cidr6} {r6 : List routes.Route6} {lookup : U64} {dst hop : U128}
    (chosen : ConfiguredHop6 c e6 r6 lookup dst (some hop)) :
    ((dst.val / 2 ^ 120 = 255 ∨ dst.val / 2 ^ 118 = 1018 ∨
        e6.any (fun a => (a.address.bv &&& mask6Of a.«prefix».val) ==
          (dst.bv &&& mask6Of a.«prefix».val))) ∧ hop = dst) ∨
    (∃ gateway, LongestPrefixRoute6 (staticRoutes6Of r6) dst.bv lookup.val (some gateway.bv) ∧ hop = gateway) ∨
    ((∀ row ∈ staticRoutes6Of r6, ¬ routeMatches6 lookup.val dst.bv row) ∧
      c.gateway6 ≠ 0#u128 ∧ hop = c.gateway6) := by
  obtain ⟨selected, longest, hopEq⟩ := chosen
  unfold hop6Of at hopEq
  split at hopEq
  · rename_i localHop
    exact .inl ⟨localHop, Option.some.inj hopEq⟩
  · have nonzero : selected.getD c.gateway6 ≠ 0#u128 := by
      intro zero
      rw [zero, ite_eq_left rfl] at hopEq
      cases hopEq
    rw [ite_eq_right nonzero] at hopEq
    have follows := Option.some.inj hopEq
    cases selected with
    | none => exact .inr (.inr ⟨longest, nonzero, follows⟩)
    | some gateway => exact .inr (.inl ⟨gateway, longest, follows⟩)

/-- A transport-wrap event for the precise request and serialized frame.
The separate control-packet output constructor cannot inhabit this predicate. -/
inductive NativeTransportFrameEvent (now lookup : Nat) (req : Send) (frame : StackBoundary.Frame) :
    IpNativeRoutedEv → Prop where
  | v4 (address : TakenAddress) (selected : Option U32) (dg : Ipv4Datagram) (redirect : Option (U32 × U32 × U8 × U32))
      (evicted : Bool) :
      NativeTransportFrameEvent now lookup req frame
        (.evolved (.routedWrap4 (.send4 now 0 req (.sent frame.nextHop [dg]) [frame] .sent)
          lookup address selected redirect evicted))
  | v6 (address : TakenAddress) (selected : Option U128) :
      NativeTransportFrameEvent now lookup req frame
        (.evolved (.routedWrap6 (.send6 now req [frame] .sent) lookup address selected))

/-- A successful native transport wrap on either medium has a specific
send event extending the reached prefix. Both route families use the
literal native request, header, wrapped frame and the pre-wrap clock. -/
theorem IpNativeUnifiedRel.transport_wrap_route
    {c₀ e4₀ g4 g6 six₀ ctor s l h}
    (live : IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h)
    {rq : IpSend U32 Unit} {hd : layer.Header (Frame U32)}
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Now hd))
    {now : U64} {out out' : Slice U8} {s' : StackDriven.IpState R MB}
    (v6Ready : ∀ da, rq.destination = .V6 da →
      Last6Fresh (liveRoutes6 s) s ∧ s.host.now.val ≤ callTime now)
    (size : out.length = hd.requested.bytes.val)
    (actual : (ipLayer R MB).wrap s now rq out = ok (s', out')) :
    let req := sendOf rq (wire (out.val.drop hd.len.val))
    let frame : StackBoundary.Frame := ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩
    ∃ before after event,
      Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀) l before ∧
      IpNativeRoutedStep c₀ before event after ∧
      NativeTransportFrameEvent s'.host.now.val s.host.now.val req frame event ∧
      NativeTransportRouteAt before event := by
  intro req frame
  cases destination : rq.destination with
  | V4 da =>
    obtain ⟨_, _, _, _, _, st, after, address, selected, dg, evicted, atSt, _, route, step⟩ :=
      live.transport_wrap_v4 destination header size actual
    exact ⟨st, after, _, atSt.runs, step, .v4 address selected dg (redirOf s.host) evicted, route⟩
  | V6 da =>
    obtain ⟨fresh, admitted⟩ := v6Ready da destination
    obtain ⟨_, _, _, _, _, st, after, selected, _, atSt, _, _, route, step⟩ :=
      live.transport_wrap_v6 fresh destination header admitted size actual
    exact ⟨st, after, _, atSt.runs, step, .v6 _ selected, route⟩

#print axioms IpNativeUnifiedRel.transport_wrap_v4
#print axioms IpNativeUnifiedRel.transport_wrap_v6
#print axioms IpNativeUnifiedRel.transport_wrap_route
#print axioms NativeWrap4Selected.transport_next_hop
#print axioms configuredHop6_transport_next_hop

end StackGlue.Poll
