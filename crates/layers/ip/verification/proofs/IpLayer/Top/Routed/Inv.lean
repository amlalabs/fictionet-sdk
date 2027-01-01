import IpLayer.Inv.IpInv
import IpLayer.Top.Routed.Config
import IpLayer.Top.Form.SelectRoute
import IpLayer.Top.Routes.Tried

/-! # What holds of IP's state after every call, with static routes and any MTU

`RoutedInv` is `IpInv` for a host with static routes `r4` and `r6` and an MTU from 68 octets on.
A host without routes, as `IpInv` has it, is one (`RoutedInv.of_ipInv`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The routes and path MTUs the rules hold: an IPv4 entry is the Redirect in force or the default router, an
IPv6 one the default router, and the Redirect in force, which stands in the place of `router`, is the first entry of
its path. -/
structure RoutedPaths (c : Config) (redirect : Option (U32 × U32 × U8 × U32)) (router : U32) (paths : HostPaths) :
    Prop where
  failed : paths.failed = []
  learned : IpLayerPmtu.PmtuShape c.mtu.val paths.paths
  entries6 : ∀ e ∈ paths.routes, e.key.ipv6 = true →
    c.gateway6 ≠ 0#u128 ∧ e.gateway = natBytes 16 c.gateway6.val ∧ e.insteadOf = none
  entries4 : ∀ e ∈ paths.routes, e.key.ipv6 = false →
    (∃ rs rd rt rg, redirect = some (rs, rd, rt, rg) ∧
      e.key = ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩ ∧ e.gateway = natBytes 4 rg.val ∧
      e.insteadOf = some (natBytes 4 router.val)) ∨
    (c.gateway4 ≠ 0#u32 ∧ e.gateway = natBytes 4 c.gateway4.val ∧ e.insteadOf = none)
  inForce : ∀ rs rd rt rg, redirect = some (rs, rd, rt, rg) →
    paths.route ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩ =
      some ⟨⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩, natBytes 4 rg.val, some (natBytes 4 router.val)⟩

theorem RoutedPaths.of_pathsInv {c : Config} {redirect : Option (U32 × U32 × U8 × U32)} {router : U32}
    {paths : HostPaths} (h : PathsInv c redirect paths) (own : redirect = none ∨ router = c.gateway4) :
    RoutedPaths c redirect router paths := by
  refine ⟨h.1, h.2.1, fun e he => (h.2.2.1 e he).1, fun e he v4 => ?_, fun rs rd rt rg held => ?_⟩
  · rcases own with rfl | rfl
    · exact .inr (((h.2.2.1 e he).2 v4).resolve_left fun ⟨_, _, _, _, no, _⟩ => nomatch no)
    · exact (h.2.2.1 e he).2 v4
  · rcases own with rfl | rfl
    · cases held
    · exact (h.2.2.2 rs rd rt rg held).2

/-- The Redirect that IP holds: its path is off the link, whether the host holds its source or only takes it in,
neither its gateway nor the router in whose place it stands is a broadcast address, and without static routes that
router is the default one. -/
structure RoutedRedirect (c : Config) (e4 : List Cidr4) (r4 : List routes.Route4) (src dst gateway router : U32) :
    Prop where
  remote : direct4 (hostOf c e4 ⟨[], [], []⟩ [] []) (natBytes 4 src.val) (natBytes 4 dst.val) = false
  far : takenDirect4 e4 src dst = false
  default : r4 = [] → staticOrDefault4 c e4 none = some router
  gateway : bcastHop4 e4 gateway = false
  router : bcastHop4 e4 router = false

/-- Without static routes a Redirect that IP holds counts. -/
theorem RoutedRedirect.routed {c : Config} {e4 : List Cidr4} {r4 : List routes.Route4}
    {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (held : h.redirect4_set = true →
      RoutedRedirect c e4 r4 h.redirect4_src h.redirect4_dst h.redirect4_gw h.redirect4_router)
    (empty : r4 = []) : redirOf h = none ∨ staticOrDefault4 c e4 none = some h.redirect4_router :=
  redirOf_none_or fun set => (held set).default empty

/-- The IPv6 addresses and the router of the rules are those of IP's table, and the ones in use are those IP
holds. -/
structure RoutedSix (six : Configured6) (e6 : Addresses6) (gateway6 : U128) (v : Whole.Six) : Prop where
  configured : v.configured = configuredOf six
  networks : e6.configured = configuredCidrs six
  duplicates : e6.duplicates = duplicateCidrs six
  held : v.held = e6.held.map cidr6Of
  gateway : v.gateway = routerOf six.gateway
  router : v.router = routerOf six.router
  default : gateway6 = if six.gateway = 0#u128 then six.router else six.gateway

/-- The next hops IP remembers: none over IPv4 with IPv4 routes, and over IPv6 the one its routes gave at an
earlier time, before which no route it had then expires. -/
structure RoutedCache (c : Config) (e6 : Addresses6) (r4 : List routes.Route4) (r6 : List routes.Route6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  last4_empty : r4 ≠ [] → h.last4.2 = none
  last6_valid : ∀ src dst nh, h.last6 = (src, dst, some nh) →
    e6.held.any (fun e => decide (e.address = src)) = true ∧
    ∃ t₀ : U64, t₀.val ≤ h.now.val ∧
      hop6Of ((selectRoute6 r6 dst t₀).getD c.gateway6) e6 dst = some nh ∧
      (r6 ≠ [] → t₀.val < h.last6_until.val ∧
        ∀ r ∈ r6, t₀.val < r.expires_at.val → h.last6_until.val ≤ r.expires_at.val)

/-- The state `s` of IP on the memory `mem` and the state `q` of the rules, for the settings `c`, the addresses
`e4` and `e6`, the routes `r4` and `r6` and the groups `g4` and `g6`. No finished datagram is held. -/
structure RoutedInv (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) : Prop where
  memLaws : MemLaws mem
  cfgEq : s.host.config = c
  loopback : q.loopback = c.loopback
  gateway4 : q.gateway4 = RfcFormIpReading.ipGateway4 c.gateway4
  timeout4 : q.timeout4 = c.reassembly_timeout_ms.val
  timeoutHalf : c.reassembly_timeout_ms.val ≤ U64.max / 2
  cfgOk : RoutedConfigOk c e4 e6 g4 g6
  pmax : PayloadMax c e4 e6 g4 g6 s q
  addr4 : ∃ s4, mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref s.host.v4 = ok s4 ∧
    s.host.v4_len.val ≤ s4.length ∧ s4.val.take s.host.v4_len.val = e4
  addr6 : ∃ s6, mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref s.host.v6 = ok s6 ∧
    s.host.v6_len.val ≤ s6.length ∧ s6.val.take s.host.v6_len.val = e6.held
  groups4Len : s.host.groups4_len.val ≤ 8
  groups4Take : s.host.groups4.val.take s.host.groups4_len.val = g4
  groups6Len : s.host.groups6_len.val ≤ 8
  groups6Take : s.host.groups6.val.take s.host.groups6_len.val = g6
  last4 : ∀ d nh, s.host.last4 = (d, some nh) →
    s.host.redirect4_set = false ∧
    ∀ src tos, src.val / 2 ^ 24 ≠ 0 → e4.any (fun e => decide (e.address = src)) = true →
      hop4For c e4 none src d tos = some nh
  last4Redir : s.host.redirect4_set = true → s.host.last4 = (0#u32, none)
  redirGateway : s.host.redirect4_set = true →
    RoutedRedirect c e4 r4 s.host.redirect4_src s.host.redirect4_dst s.host.redirect4_gw s.host.redirect4_router
  routeCache : RoutedCache c e6 r4 r6 s.host
  reasm : ∃ cfg : HostConfig, ReasmInv mem cfg s.reasm q.reasm
  owed : Owes mem s.host.icmp q.owed
  icmpCountHalf : s.host.icmp.count.val + s.host.icmp.count.val ≤ Usize.max
  icmpSizeData : s.host.icmp.size.val = s.reasm.data_max.val + 40
  owedWire : ∀ f ∈ q.owed, f.bytes.length ≤ c.mtu.val ∧ f.tos = 0 ∧ OwedHeader f.bytes
  limit : LimitInv s.host.limit q.errors6
  limit4 : s.host.limit4.tokens.val ≤ 10
  limitLeNow : s.host.limit.last.val ≤ s.host.now.val
  nowBelowMax : s.host.now.val < U64.max
  paths : RoutedPaths c (redirOf s.host) s.host.redirect4_router q.paths
  ident4Key : s.host.ident4.key = EndpointsProofs.foldKey c.ipv4_id_key
  counts6 : IpLayerId6.Counts6 s.host.ident6 q.sent6Frag
  heldNone : q.held = none
  routes4Take : ∃ rows, mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref s.host.routes4 = ok rows ∧
    s.host.routes4_len.val ≤ rows.length ∧
    triedOrder (·.prefix_len) s.host.default4.val (rows.val.take s.host.routes4_len.val) = r4
  routes6Take : ∃ rows, mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref s.host.routes6 = ok rows ∧
    s.host.routes6_len.val ≤ rows.length ∧
    triedOrder (·.prefix_len) s.host.default6.val (rows.val.take s.host.routes6_len.val) = r6
  expiry6Min : 300000 ≤ c.path_mtu_expiry_ms.2.val
  expiry4Min : 600000 ≤ c.path_mtu_expiry_ms.1.val
  agedLe : q.aged ≤ s.host.now.val
  slotsFrozen : q.slots = s.reasm.count.val
  ringFrozen : q.ring = s.host.icmp.most.val
  placesFrozen : s.host.icmp.count.val = q.ring + q.slots
  /-- The ring has a place, so a full one owes a message. -/
  ringPos : 0 < q.ring
  waits : q.taken ≤ q.slots
  dataRoom : FictionetSpec.Ip.Host.limit4 (hostOf c e4 e6 g4 g6) ≤ s.reasm.data_max.val + 20 ∧
    (1280 ≤ c.mtu.val → 1460 ≤ s.reasm.data_max.val)
  reassemblyData4 : q.reassembly_data4 = some s.reasm.data_max.val
  sound : ∀ k r, (k, r) ∈ q.reasm → IpLayerRuns.Sound r
  v4Live : ∀ src dst proto id r, (Key.v4 src dst proto id, r) ∈ q.reasm → r.abandoned = false
  pmtu : Pmtu6Related mem s.host q.pmtu6Slots c.mtu.val q.aged q.paths.paths
  pmtu4 : Pmtu4Related mem s.host q.aged q.pmtu4
  acquiring4 : q.acquiring4 = (match s.host.acquiring4 with | .No => false | .OnLink => true)
  sixLen : s.host.six.len.val ≤ 8
  six : RoutedSix s.host.six e6 c.gateway6 q.six
  sixValid : ∀ e ∈ s.host.six.addresses.val.take s.host.six.len.val,
    e.«prefix».val ≤ 128 ∧ e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1
  holdNone : s.reasm.holding = s.reasm.count

/-- A ring slot holds a frame of the link MTU. -/
theorem RoutedInv.icmpSizeMtu {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4}
    {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) :
    c.mtu.val ≤ s.host.icmp.size.val :=
  mtu_le_place inv.cfgOk.mtu_le inv.dataRoom.1 inv.icmpSizeData

/-- The ring counts messages. -/
theorem RoutedInv.messages {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4}
    {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) :
    q.messages = s.host.icmp.len.val :=
  inv.owed.messages

/-- A reply has a place while fewer messages wait than the ring holds. -/
theorem RoutedInv.room_iff {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4}
    {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) :
    q.messages < q.ring ↔ s.host.icmp.len < s.host.icmp.most := by
  rw [inv.messages, inv.ringFrozen]; rfl

/-- The ring for replies is a part of the places. -/
theorem RoutedInv.most_le {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4}
    {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) :
    s.host.icmp.most.val ≤ s.host.icmp.count.val := by
  rw [inv.placesFrozen, inv.ringFrozen]; exact Nat.le_add_right _ _

/-- `IpInv` gives every field, for a host without routes. -/
theorem RoutedInv.of_ipInv {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} (inv : IpInv mem c e4 e6 g4 g6 s q) :
    RoutedInv mem c e4 e6 [] [] g4 g6 s q := by
  obtain ⟨rows4, _, table4, _⟩ := inv.memLaws.lawR4 s.host.routes4
  obtain ⟨rows6, _, table6, _⟩ := inv.memLaws.lawR6 s.host.routes6
  exact { inv with
    cfgOk := inv.cfgOk.routed
    redirGateway := fun set =>
      have stands := inv.redirStands set
      ⟨stands.remote, stands.far, fun _ => inv.redirect_routed set, (inv.redirGateway set).2,
        stands.router ▸ (inv.redirGateway set).1⟩
    routeCache := ⟨fun no => absurd rfl no, fun src dst nh same => by
      obtain ⟨own, hop⟩ := inv.last6 src dst nh same
      exact ⟨own, s.host.now, le_rfl, by simpa [selectRoute6] using hop, fun no => absurd rfl no⟩⟩
    reasm := ⟨_, inv.reasm⟩
    owedWire := fun f member => let ok := inv.owedOk.wire f member; ⟨ok.fits, ok.tos, ok.header⟩
    paths := .of_pathsInv inv.paths (redirOf_none_or fun set => (inv.redirStands set).router)
    routes4Take := ⟨rows4, table4, by rw [inv.routes4Empty]; exact Nat.zero_le _, by simp [inv.routes4Empty, triedOrder_nil]⟩
    routes6Take := ⟨rows6, table6, by rw [inv.routes6Empty]; exact Nat.zero_le _, by simp [inv.routes6Empty, triedOrder_nil]⟩
    six := { inv.six with }
    sixValid := inv.sixFit.valid }

end IpLayerTop
