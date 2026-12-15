import StackProofs.Top.Glue.PollNativeRoute6AtHeader
import StackProofs.Top.Glue.PollStaticRouteSendReplay

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip fictionet_interface_datagrams
open IpLayerHost Machines FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The actual ordered poll-clock lookup is a longest-prefix choice for
the same native destination and installed rows. -/
theorem ipNative_selectedRoute6_at_poll_clock
    {s : Stack R MB} {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {q : Whole.State} (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s.ip q) (dst : U128) :
    LongestPrefixRoute6 (r6.map toSpecRoute6) dst.bv (callNow s.last_now).val
      ((selectRoute6 r6 dst (callNow s.last_now)).map UScalar.bv) := by
  have selected := selectRoute6_longest_prefix s.ip.host.routes6.to_slice
    s.ip.host.routes6_len dst (callNow s.last_now)
  rw [Array.val_to_slice] at selected
  change LongestPrefixRoute6 ((liveRoutes6 s.ip).map toSpecRoute6) dst.bv (callNow s.last_now).val
    ((selectRoute6 (liveRoutes6 s.ip) dst (callNow s.last_now)).map UScalar.bv) at selected
  rwa [inv.routes6Take] at selected

/-- An off-link native lookup with a selected static IPv6 route returns that
gateway's bytes and supplies the provisional RFC first hop for the frame. -/
theorem ipNative_static_route6_firstHop
    {s : Stack R MB} {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {q : Whole.State} {request : IpSend U32 Unit} {dst gateway : U128} {next : Array U8 16#usize}
    {frame : StackBoundary.Frame}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s.ip q) (ready : IpLast6FreshAtPollClock s)
    (chosen : selectRoute6 r6 dst (callNow s.last_now) = some gateway)
    (lookup : Host.route6_for (ipMem R MB) s.ip.host request dst = ok (.Ok (some (.V6 next))))
    (destination : destination6 frame.bytes = natBytes 16 dst.val)
    (remote : direct6 (hostOf c e4 e6 g4 g6) (destination6 frame.bytes) = false)
    (nextHop : frame.nextHop = IpLayerWire.wire next.val) :
    let cfg := hostConfigWithStatic (hostOf c e4 e6 g4 g6) none (some gateway)
    LongestPrefixRoute6 (r6.map toSpecRoute6) dst.bv (callNow s.last_now).val (some gateway.bv) ∧
      frame.nextHop = natBytes 16 gateway.val ∧
      FirstHop (q.cfg6 cfg) (staticRoutePathView q.paths (redirOf s.ip.host) true)
        (Whole.key6 frame.bytes) frame.nextHop := by
  dsimp only
  have selected := ipNative_selectedRoute6_at_poll_clock inv dst
  rw [chosen] at selected
  have nativeOff : ¬ (dst.val / 2 ^ 120 = 255 ∨ dst.val / 2 ^ 118 = 1018 ∨
      e6.any (fun cidr => (cidr.address.bv &&& mask6Of cidr.«prefix».val) ==
        (dst.bv &&& mask6Of cidr.«prefix».val)) = true) := by
    intro isDirect
    have directEq := (direct6_iff c e4 e6 g4 g6 dst).mpr isDirect
    rw [← destination, remote] at directEq
    cases directEq
  have native := ipNative_route6_for_at_poll_clock inv ready lookup
  rw [chosen] at native
  change some (addresses.Address.V6 next) = (hop6Of gateway e6 dst).map _ at native
  unfold hop6Of at native
  simp only [nativeOff, ↓reduceIte] at native
  have gatewayPresent : gateway ≠ 0#u128 := by
    intro absent
    simp [absent] at native
  simp only [gatewayPresent, ↓reduceIte] at native
  have bytes := addresses.Address.V6.inj (Option.some.inj native)
  have actualHop : frame.nextHop = natBytes 16 gateway.val := by
    rw [nextHop, bytes, IpLayerWire.u128_to_be_bytes_wire]
  refine ⟨selected, actualHop, ?_⟩
  let cfg := q.cfg6 (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none (some gateway))
  have cfgRemote : direct cfg true (source6 frame.bytes) (destination6 frame.bytes) = false := remote
  apply (staticRoutePathView_firstHop_iff inv.paths (cfg := cfg) (k := Whole.key6 frame.bytes)
    (router := natBytes 16 gateway.val) ?_ cfgRemote rfl).mpr
  · exact ⟨actualHop, rfl⟩
  · intro entry redirect same
    cases state : redirOf s.ip.host with
    | none => simp [activeRedirect, state] at redirect
    | some fields =>
        obtain ⟨rs, rd, rt, rg⟩ := fields
        simp only [activeRedirect, state, Option.map_some, Option.some.injEq] at redirect
        have ipv4 : entry.key.ipv6 = false := by
          rw [← redirect]
          rfl
        rw [same] at ipv4
        cases ipv4

/-- The exact successful IPv6 lookup supplies the provisional first hop.
On-link delivery takes priority over a static match, and a table miss uses
the ordinary route rule. -/
theorem ipNative_route6_firstHop
    {s : Stack R MB} {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {q : Whole.State} {request : IpSend U32 Unit} {dst : U128} {next : Array U8 16#usize}
    {frame : StackBoundary.Frame}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s.ip q) (ready : IpLast6FreshAtPollClock s)
    (lookup : Host.route6_for (ipMem R MB) s.ip.host request dst = ok (.Ok (some (.V6 next))))
    (destination : destination6 frame.bytes = natBytes 16 dst.val)
    (nextHop : frame.nextHop = IpLayerWire.wire next.val) :
    let selected := selectRoute6 r6 dst (callNow s.last_now)
    let cfg := hostConfigWithStatic (hostOf c e4 e6 g4 g6) none selected
    LongestPrefixRoute6 (r6.map toSpecRoute6) dst.bv (callNow s.last_now).val (selected.map UScalar.bv) ∧
      FirstHop (q.cfg6 cfg) (staticRoutePathView q.paths (redirOf s.ip.host) true)
        (Whole.key6 frame.bytes) frame.nextHop := by
  dsimp only
  have selected := ipNative_selectedRoute6_at_poll_clock inv dst
  have native := ipNative_route6_for_at_poll_clock inv ready lookup
  cases choice : selectRoute6 r6 dst (callNow s.last_now) with
  | none =>
      rw [choice] at native selected
      cases result : hop6Of c.gateway6 e6 dst with
      | none =>
          change some (addresses.Address.V6 next) = (hop6Of c.gateway6 e6 dst).map _ at native
          simp [result] at native
      | some hop =>
          change some (addresses.Address.V6 next) = (hop6Of c.gateway6 e6 dst).map _ at native
          rw [result] at native
          have bytes := addresses.Address.V6.inj (Option.some.inj native)
          have first := firstHop6_of_hop6 c e4 e6 g4 g6 (redirOf s.ip.host)
            (staticRoutePathView q.paths (redirOf s.ip.host) true)
            (staticRoutePathView_pathsInv true inv.paths) (source6 frame.bytes) dst (trafficClass6 frame.bytes)
          rw [result] at first
          rw [nextHop, bytes, IpLayerWire.u128_to_be_bytes_wire, Whole.firstHop_cfg6]
          exact ⟨selected, by simpa only [Whole.key6, destination, hostConfigWithStatic] using first.1⟩
  | some gateway =>
      rw [choice] at selected
      cases directResult : direct6 (hostOf c e4 e6 g4 g6) (destination6 frame.bytes) with
      | false =>
          obtain ⟨_, _, first⟩ := ipNative_static_route6_firstHop inv ready choice lookup
            destination directResult nextHop
          exact ⟨selected, first⟩
      | true =>
          have directNative := (direct6_iff c e4 e6 g4 g6 dst).mp (destination ▸ directResult)
          rw [choice] at native
          change some (addresses.Address.V6 next) = (hop6Of gateway e6 dst).map _ at native
          simp only [hop6Of, directNative, ↓reduceIte, Option.map_some] at native
          have bytes := addresses.Address.V6.inj (Option.some.inj native)
          have first : frame.nextHop = destination6 frame.bytes := by
            rw [nextHop, bytes, IpLayerWire.u128_to_be_bytes_wire, destination]
          refine ⟨selected, ?_⟩
          rw [first]
          exact .onLink directResult

/-- The actual native route lookup supplies the missing hop, route witness
and poll-clock event for a single-frame provisional IPv6 send. -/
theorem ipNative_static_route6_sendReplay
    {s : Stack R MB} {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {st : IpEvolvedState} {request : IpSend U32 Unit} {dst gateway : U128} {next : Array U8 16#usize}
    {req : Send} {frame : StackBoundary.Frame}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s.ip st.q) (ready : IpLast6FreshAtPollClock s)
    (cfgEq : st.hostConfig c₀ g4 g6 = hostOf c e4 e6 g4 g6) (routesEq : st.routes6 = r6)
    (chosen : selectRoute6 r6 dst (callNow s.last_now) = some gateway)
    (lookup : Host.route6_for (ipMem R MB) s.ip.host request dst = ok (.Ok (some (.V6 next))))
    (destination : destination6 frame.bytes = natBytes 16 dst.val)
    (remote : direct6 (hostOf c e4 e6 g4 g6) (destination6 frame.bytes) = false)
    (nextHop : frame.nextHop = IpLayerWire.wire next.val)
    (family : req.ipv6 = true)
    (sent : Whole.Sends6 (hostOf c e4 e6 g4 g6) req frame)
    (df : Ipv6DontFragmentHonored req [frame] .sent)
    (nd : Ipv6NdNoFragment req [frame])
    (size : Ipv6PacketSizeAllowed (st.q.cfg6 (hostOf c e4 e6 g4 g6)) st.q.paths
      (callNow s.last_now).val (Whole.key6 frame.bytes) frame.bytes.length)
    (linkSize : frame.bytes.length ≤ (st.q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6)
    (tos : frame.tos = trafficClass6 frame.bytes) :
    let now := (callNow s.last_now).val
    let cfg := hostConfigWithStatic (st.hostConfig c₀ g4 g6) none (some gateway)
    let ev := Whole.Ev.send6 now req [frame] .sent
    let after := { st.q with sent6 := st.q.sent6 ++ [(source6 frame.bytes, destination6 frame.bytes)] }
    LongestPrefixRoute6 (st.routes6.map toSpecRoute6) (addr6 (destination6 frame.bytes)) now (some gateway.bv) ∧
      ipEvolvedTime c₀ (.routed ev now none (some gateway)) = some now ∧
      StaticRouteSendReplay cfg st.q (redirOf s.ip.host) true ev after ∧
      PathsInv c (redirOf s.ip.host) after.paths := by
  obtain ⟨longest, _, first⟩ :=
    ipNative_static_route6_firstHop inv ready chosen lookup destination remote nextHop
  dsimp only
  rw [routesEq, cfgEq]
  have packetDst : addr6 (destination6 frame.bytes) = dst.bv := by
    rw [destination, IpLayerWire.addr6_natBytes]
  rw [packetDst]
  have replay := staticRouteSendReplay_send6
    (cfg := hostConfigWithStatic (hostOf c e4 e6 g4 g6) none (some gateway))
    inv.paths family sent df nd first size linkSize tos
  exact ⟨longest, rfl, replay⟩

#print axioms ipNative_selectedRoute6_at_poll_clock
#print axioms ipNative_static_route6_firstHop
#print axioms ipNative_route6_firstHop
#print axioms ipNative_static_route6_sendReplay

end StackGlue.Poll
