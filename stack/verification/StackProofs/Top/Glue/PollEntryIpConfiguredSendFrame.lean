import StackProofs.Top.Glue.PollEntryIpConfiguredSendInv

/-! The frame of a send for `IpConfiguredSendInv`: what a header written by the IP host
leaves as it was, and the clauses a step that changes only the rest has to give. -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The fields of the IP host a send does not write. It may write the clock, the route
caches, whether a Redirect is in force, and the identifications. -/
structure SendHostKept (a b : StackDifftest.StackHost R MB) : Prop where
  config : b.config = a.config
  v4 : b.v4 = a.v4
  v4_len : b.v4_len = a.v4_len
  v6 : b.v6 = a.v6
  v6_len : b.v6_len = a.v6_len
  routes4 : b.routes4 = a.routes4
  routes4_len : b.routes4_len = a.routes4_len
  routes6 : b.routes6 = a.routes6
  routes6_len : b.routes6_len = a.routes6_len
  groups4 : b.groups4 = a.groups4
  groups4_len : b.groups4_len = a.groups4_len
  groups6 : b.groups6 = a.groups6
  groups6_len : b.groups6_len = a.groups6_len
  icmp : b.icmp = a.icmp
  payload_max : b.payload_max = a.payload_max
  limit : b.limit = a.limit
  limit4 : b.limit4 = a.limit4
  pmtu4 : b.pmtu4 = a.pmtu4
  pmtu6 : b.pmtu6 = a.pmtu6
  path_mtu_entries : b.path_mtu_entries = a.path_mtu_entries
  has_pmtu4 : b.has_pmtu4 = a.has_pmtu4
  has_pmtu6 : b.has_pmtu6 = a.has_pmtu6
  link_mtu6 : b.link_mtu6 = a.link_mtu6
  ident4_wake : b.ident4_wake = a.ident4_wake
  six : b.six = a.six
  acquiring4 : b.acquiring4 = a.acquiring4
  address_limits : b.address_limits = a.address_limits

/-- `IpConfiguredSendInv` after a send, from the clauses on what a send writes: the clock,
the route caches, the Redirect, the cached paths and the identifications. -/
theorem IpConfiguredSendInv.after_send
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} (h : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s q)
    {host : StackDifftest.StackHost R MB} {paths : HostPaths} {sent4 : List (Nat × Ipv4Datagram)}
    (kept : SendHostKept s.host host)
    (later : s.host.now.val ≤ host.now.val) (nowBelowMax : host.now.val < U64.max)
    (cache : IpSendRouteCache c e4 e6 r4 r6 { s with host := host })
    (last4Redir : host.redirect4_set = true → host.last4 = (0#u32, none))
    (redirGateway : host.redirect4_set = true → bcastHop4 e4 host.redirect4_gw = false)
    (owedOk6 : r6 = [] → ∀ f ∈ q.owed, f.nextHop.length ≠ 4 →
      OwedFrameOk c e4 e6 g4 g6 (redirOf host) f)
    (pathsOk : ConfiguredPaths c (redirOf host) paths) (learned : paths.paths = q.paths.paths)
    (ident4Valid : IpLayerId4.Valid host.ident4)
    (ident4Clock : IpLayerId4.TableAt host.ident4 host.now.val (hostOf c e4 e6 g4 g6).mdl)
    (sent4Ids : Ipv4IdHistory (hostOf c e4 e6 g4 g6).mdl host.now.val
      (IpLayerId4.windows host.ident4) sent4) :
    IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 { s with host := host }
      { q with paths := paths, sent4 := sent4 } := {
  memLaws := h.memLaws, cfgEq := kept.config.trans h.cfgEq, cfgOk := h.cfgOk
  pmax := h.pmax.frame kept.payload_max
    (by simp only [IpLayerPmtu.hostMtu6, kept.link_mtu6, kept.config]) rfl
  addr4 := by rw [kept.v4, kept.v4_len]; exact h.addr4
  addr6 := by rw [kept.v6, kept.v6_len]; exact h.addr6
  groups4Len := by rw [kept.groups4_len]; exact h.groups4Len
  groups4Take := by rw [kept.groups4, kept.groups4_len]; exact h.groups4Take
  groups6Len := by rw [kept.groups6_len]; exact h.groups6Len
  groups6Take := by rw [kept.groups6, kept.groups6_len]; exact h.groups6Take
  cache := cache, last4Redir := last4Redir, redirGateway := redirGateway
  reasm := h.reasm
  owed := by rw [kept.icmp]; exact h.owed
  icmpCountHalf := by rw [kept.icmp]; exact h.icmpCountHalf
  icmpSizeMtu := by rw [kept.icmp]; exact h.icmpSizeMtu
  icmpSizeMax := by rw [kept.icmp]; exact h.icmpSizeMax
  owedWire := h.owedWire, owedOk6 := owedOk6
  limit := by rw [kept.limit]; exact h.limit
  limit4 := by rw [kept.limit4]; exact h.limit4
  limitLeNow := by rw [kept.limit]; exact h.limitLeNow.trans later
  nowBelowMax := nowBelowMax, paths := pathsOk
  ident4Valid := ident4Valid, ident4Clock := ident4Clock
  ident4Deadline := by
    rw [kept.ident4_wake]; exact h.ident4Deadline.trans (Nat.add_le_add_right later _)
  sent4Ids := sent4Ids, heldNone := h.heldNone, anyIpOff := h.anyIpOff
  routes4Len := by rw [kept.routes4_len]; exact h.routes4Len
  routes4Take := by simp only [liveRoutes4, kept.routes4, kept.routes4_len]; exact h.routes4Take
  routes6Len := by rw [kept.routes6_len]; exact h.routes6Len
  routes6Take := by simp only [liveRoutes6, kept.routes6, kept.routes6_len]; exact h.routes6Take
  expiry6Min := h.expiry6Min, expiry4Min := h.expiry4Min
  agedLe := h.agedLe.trans later
  slotsFrozen := h.slotsFrozen
  ringFrozen := by rw [kept.icmp]; exact h.ringFrozen
  dataRoom := h.dataRoom, reassemblyData4 := h.reassemblyData4
  sound := h.sound, v4Live := h.v4Live
  pmtu := by
    show Pmtu6Related (ipMem R MB) host q.pmtu6Slots c.mtu.val q.aged paths.paths
    rw [learned]
    simpa only [Pmtu6Related, IpLayerPmtu.Pmtu6View, kept.pmtu6, kept.path_mtu_entries, kept.has_pmtu6,
      kept.config] using h.pmtu
  pmtu4 := by
    show Pmtu4Related (ipMem R MB) host q.aged q.pmtu4
    simpa only [Pmtu4Related, IpLayerPmtu.Pmtu4View, kept.pmtu4, kept.path_mtu_entries, kept.has_pmtu4,
      kept.config] using h.pmtu4
  acquiring4 := by rw [kept.acquiring4]; exact h.acquiring4
  sixLen := by rw [kept.six]; exact h.sixLen
  six := by rw [kept.six, kept.address_limits]; exact h.six
  sixValid := by rw [kept.six]; exact h.sixValid
  holdNone := h.holdNone }

#print axioms IpConfiguredSendInv.after_send

end StackGlue.Poll
