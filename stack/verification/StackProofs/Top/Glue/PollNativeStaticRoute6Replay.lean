import StackProofs.Top.Glue.PollEntryIpConfiguredFirstHop
import StackProofs.Top.Glue.PollNativeRoute6AtHeader
import StackProofs.Top.Glue.PollStaticRouteSendReplay

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip fictionet_interface_datagrams
open IpLayerHost Machines FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)
open IpLayerTop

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

/-- Native IPv6 hop selection gives the RFC first hop on the provisional
path key, including on-link priority and configured default fallback. -/
theorem ipv6_provisionalFirstHop_of_hop6Of
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {g4 : List U32} {g6 : List U128} {paths : HostPaths}
    {redir : Option (U32 × U32 × U8 × U32)} {selected : Option U128}
    {src : List UInt8} {dst hop : U128} {tos : Nat}
    (valid : ConfiguredPaths c redir paths)
    (native : hop6Of (selected.getD c.gateway6) e6 dst = some hop) :
    FirstHop (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none selected)
      (staticRoutePathView paths redir true) ⟨true, src, natBytes 16 dst.val, tos⟩ (natBytes 16 hop.val) := by
  cases selected with
  | none =>
      have first := ConfiguredPaths.firstHop6_of c e4 e6 g4 g6 redir
        (staticRoutePathView paths redir true) (staticRoutePathView_pathsInv true valid) src dst tos
      change hop6Of c.gateway6 e6 dst = some hop at native
      rw [native] at first
      simpa only [hostConfigWithStatic] using first.1
  | some gateway =>
      let cfg := hostConfigWithStatic (hostOf c e4 e6 g4 g6) none (some gateway)
      let key : PathKey := ⟨true, src, natBytes 16 dst.val, tos⟩
      change hop6Of gateway e6 dst = some hop at native
      have directMeaning := direct6_iff c e4 e6 g4 g6 dst
      cases directResult : direct6 (hostOf c e4 e6 g4 g6) key.destination with
      | true =>
          have same : dst = hop := by
            simpa only [hop6Of, directMeaning.mp directResult, ↓reduceIte, Option.some.injEq] using native
          exact same ▸ FirstHop.onLink (cfg := cfg) (k := key) directResult
      | false =>
          have off : ¬ (dst.val / 2 ^ 120 = 255 ∨ dst.val / 2 ^ 118 = 1018 ∨
              e6.any (fun row => (row.address.bv &&& mask6Of row.«prefix».val) ==
                (dst.bv &&& mask6Of row.«prefix».val)) = true) := by
            intro directNative
            have same := directMeaning.mpr directNative
            rw [show natBytes 16 dst.val = key.destination from rfl, directResult] at same
            cases same
          unfold hop6Of at native
          simp only [off, ↓reduceIte] at native
          have present : gateway ≠ 0#u128 := by
            intro absent
            simp [absent] at native
          have same : gateway = hop := by simpa [present] using native
          have noRedirect : ∀ entry, activeRedirect redir = some entry → entry.key ≠ key := by
            intro entry active addr
            cases redir with
            | none => simp [activeRedirect] at active
            | some fields =>
                obtain ⟨rs, rd, rt, rg⟩ := fields
                simp only [activeRedirect, Option.map_some, Option.some.injEq] at active
                have family : entry.key.ipv6 = false := by rw [← active]; rfl
                rw [addr] at family
                cases family
          exact (staticRoutePathView_firstHop_iff valid (cfg := cfg) (k := key)
            (router := natBytes 16 gateway.val) noRedirect directResult rfl).mpr
            ⟨congrArg (fun addr : U128 => natBytes 16 addr.val) same.symm, rfl⟩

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
  have native := ipNative_route6_for_at_poll_clock inv ready lookup
  let selected := selectRoute6 r6 dst (callNow s.last_now)
  change some (addresses.Address.V6 next) = (hop6Of (selected.getD c.gateway6) e6 dst).map _ at native
  cases result : hop6Of (selected.getD c.gateway6) e6 dst with
  | none => simp [result] at native
  | some hop =>
      rw [result] at native
      have bytes := addresses.Address.V6.inj (Option.some.inj native)
      rw [nextHop, bytes, IpLayerWire.u128_to_be_bytes_wire, Whole.firstHop_cfg6]
      exact ⟨ipNative_selectedRoute6_at_poll_clock inv dst,
        by simpa only [Whole.key6, destination] using
          (ipv6_provisionalFirstHop_of_hop6Of (e4 := e4) (g4 := g4) (g6 := g6)
            (src := source6 frame.bytes) (tos := trafficClass6 frame.bytes) inv.paths result)⟩

/-- The actual native route lookup supplies the missing hop, route witness
and poll-clock event for a single-frame provisional IPv6 send. -/
theorem ipNative_static_route6_sendReplay
    {s : Stack R MB} {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {st : IpEvolvedState} {request : IpSend U32 Unit} {dst gateway : U128} {next : Array U8 16#usize}
    {req : Send} {frame : StackBoundary.Frame}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s.ip st.q) (ready : IpLast6FreshAtPollClock s)
    (cfgEq : st.hostConfig c₀ = hostOf c e4 e6 g4 g6) (routesEq : st.routes6 = r6)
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
    let cfg := hostConfigWithStatic (st.hostConfig c₀) none (some gateway)
    let ev := Whole.Ev.send6 now req [frame] .sent
    let after := { st.q with sent6 := st.q.sent6 ++ [(source6 frame.bytes, destination6 frame.bytes)] }
    LongestPrefixRoute6 (st.routes6.map toSpecRoute6) (addr6 (destination6 frame.bytes)) now (some gateway.bv) ∧
      ipEvolvedTime c₀ (.routed ev now none (some gateway)) = some now ∧
      StaticRouteSendReplay cfg st.q (redirOf s.ip.host) true ev after ∧
      ConfiguredPaths c (redirOf s.ip.host) after.paths := by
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
#print axioms ipv6_provisionalFirstHop_of_hop6Of
#print axioms ipNative_route6_firstHop
#print axioms ipNative_static_route6_sendReplay

end StackGlue.Poll
