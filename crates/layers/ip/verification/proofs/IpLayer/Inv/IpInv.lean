import Ip.Facts.Machines
import IpLayer.Effect.Identification4
import IpLayer.Lemmas.Id4.HostIds
import IpLayer.Inv.Owes
import IpLayer.Inv.Limit
import IpLayer.Inv.Reasm
import IpLayer.Lemmas.Reassemble.ReasmUnitMut
import IpLayer.Lemmas.Runs
import IpLayer.Lemmas.Pmtu
import IpLayer.Lemmas.PmtuHeld
import IpLayer.Lemmas.Host.IsDirect4
import IpLayer.Lemmas.Host.NoRoutes
import IpLayer.Lemmas.Host.RedirStands
import IpLayer.Inv.Six
import IpLayer.Inv.Counts6

/-! # `IpInv0` and `IpInv`: what holds of IP's state after every call

`IpInv0` links a translated `Ip` state `s` to the RFC host state `q`
(`RfcFormIpHost.Whole.State`) on memory `mem` and host configuration
`(c, e4, e6, g4, g6)`, one fact per field. `IpInv` adds that no reassembly
slot is held. `OwedFrameOk` (an owed ICMP frame is ready to go) and
`PayloadMax` (the host's payload limits) are facts the invariant states.

The frame lemmas are in `Inv/IpInv/Frame.lean`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerSend

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The header of an ICMPv4 message that the host owes has no options: its first octet is 0x45. A fragment that is not the
last holds no fewer than the 48 octets of data that every path takes (RFC 791 3.2). -/
def OwedHeader4 (b : List UInt8) : Prop :=
  v4Protocol b = 1 → byteAt b 0 = 69 ∧ (v4MF b = true → 48 ≤ (payload4 b).length)

/-- An owed ICMP frame `f` is ready for `Whole.Step.out`: within the host's
link MTU `c.mtu` (an IPv6 one must also fit its path when it goes, `out`, or is
dropped, `outTooBig`), with TOS 0,
carrying an IPv4 datagram, whole or a fragment of one, with no wrong option
(`Clean4`) and an `OwedHeader4` when IPv4,
and its next hop is a valid `FirstHop` with `CacheAfterSend` preserving
`PathsInv c redir` from any `PathsInv c redir` state. -/
def OwedFrameOk (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128) (redir : Option (U32 × U32 × U8 × U32))
    (f : StackBoundary.Frame) : Prop :=
  let is6 := decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6)
  let k := if is6 then Whole.key6 f.bytes else Whole.key4 f.bytes
  f.bytes.length ≤ c.mtu.val ∧ f.tos = 0 ∧
  (is6 = false → (∃ d, ipv4Meaning f.bytes false true = some d) ∧
    byteAt f.bytes 0 / 16 = 4 ∧ Clean4 f.bytes ∧ OwedHeader4 f.bytes) ∧
  ∀ st, PathsInv c redir st → FirstHop (hostOf c e4 e6 g4 g6) st k f.nextHop ∧
    ∃ st', CacheAfterSend (hostOf c e4 e6 g4 g6) st k f.nextHop st' ∧ PathsInv c redir st'

/-- An owed frame the RFC host may add when it comes to rest without the code: it draws no Identification. -/
def RestFrameOk (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (redir : Option (U32 × U32 × U8 × U32)) (f : StackBoundary.Frame) : Prop :=
  OwedFrameOk c e4 e6 g4 g6 redir f ∧ ∀ d, Whole.owedDatagram4 ipChoices f = some d → Ipv4Atomic d

theorem OwedFrameOk.header4 {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {redir : Option (U32 × U32 × U8 × U32)} {f : StackBoundary.Frame} (ok : OwedFrameOk c e4 e6 g4 g6 redir f)
    (version : byteAt f.bytes 0 / 16 = 4) : OwedHeader4 f.bytes :=
  (ok.2.2.1 (decide_eq_false fun six => by omega)).2.2.2

/-- The host's payload limits and its IPv6 link MTU: the IPv4 payload limit is the link MTU less
the 20-octet header; the IPv6 one is the records' IPv6 MTU less the 40-octet header, at most
65,535; that MTU is the host's, between `min mtu 1280` and the link MTU. -/
structure PayloadMax (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) : Prop where
  payload4 : s.host.payload_max.1.val = c.mtu.val - 20
  payload6 : s.host.payload_max.2.val = min ((q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 - 40) 65535
  mtu6_eq : (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 = IpLayerPmtu.hostMtu6 s.host
  mtu6_floor : min c.mtu.val 1280 ≤ (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
  mtu6_le : (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 ≤ c.mtu.val

/-- `PayloadMax` reads the host only through its payload limits and its IPv6 link MTU, and the
records only through their IPv6 MTU: a step that keeps those keeps it. -/
theorem PayloadMax.frame {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32}
    {g6 : List U128} {s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q q' : Whole.State}
    (h : PayloadMax c e4 e6 g4 g6 s q)
    (payload : s'.host.payload_max = s.host.payload_max)
    (hostMtu6 : IpLayerPmtu.hostMtu6 s'.host = IpLayerPmtu.hostMtu6 s.host)
    (mtu6 : (q'.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 = (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6) :
    PayloadMax c e4 e6 g4 g6 s' q' :=
  { payload4 := by rw [payload]; exact h.payload4
    payload6 := by rw [payload, mtu6]; exact h.payload6
    mtu6_eq := by rw [hostMtu6, mtu6]; exact h.mtu6_eq
    mtu6_floor := by rw [mtu6]; exact h.mtu6_floor
    mtu6_le := by rw [mtu6]; exact h.mtu6_le }

/-- The native IPv4 cache represents the abstract buckets as they hold at time `aged`
(a bucket expired by then is forgotten), has no estimate above the link MTU or below 552 octets and that MTU, and
outlasts each held bucket's last Datagram Too Big by at least five minutes (`Times4`). -/
abbrev Pmtu4Related (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (aged : Nat) (cache : Whole.Pmtu4Cache) : Prop :=
  ∃ entries, IpLayerPmtu.Pmtu4View mem h entries ∧
    IpLayerPmtu.estimates4 cache = IpLayerPmtu.ipv4CacheAtN entries h.path_mtu_entries.1.val aged
      h.config.path_mtu_expiry_ms.1 ∧
    (∀ row ∈ entries.val, row.mtu ≠ 0#u16 → min 552 h.config.mtu.val ≤ row.mtu.val ∧ row.mtu.val ≤ h.config.mtu.val) ∧
    IpLayerPmtu.Times4 entries h.path_mtu_entries.1.val aged h.config.path_mtu_expiry_ms.1 cache

/-- The native IPv6 buckets represent the learned RFC path estimates that hold at time `aged`
(a bucket expired by then is forgotten). -/
abbrev Pmtu6Related (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (count link aged : Nat)
    (paths : List PathEntry) : Prop :=
  ∃ entries, IpLayerPmtu.Pmtu6View mem h entries ∧ count = h.path_mtu_entries.2.val ∧
    paths = IpLayerPmtu.pmtuPaths
      (IpLayerPmtu.held6 aged h.config.path_mtu_expiry_ms.2 (entries.val.take count)) ∧
    IpLayerPmtu.TableOk link (entries.val.take count)

theorem Pmtu6Related.withPaths
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {count link aged : Nat}
    {before after : List PathEntry} (cache : Pmtu6Related mem h count link aged before)
    (same : after = before) : Pmtu6Related mem h count link aged after :=
  same.symm ▸ cache

/-- Core invariant linking an `Ip` state `s` to `RfcFormIpHost.Whole.State` `q`
on memory `mem` and host configuration `(c, e4, e6, g4, g6)`. -/
structure IpInv0
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) : Prop where
  memLaws : MemLaws mem
  cfgEq : s.host.config = c
  cfgOk : ConfigOk c e4 e6 g4 g6
  pmax : PayloadMax c e4 e6 g4 g6 s q
  addr4 : ∃ s4, mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref s.host.v4 = ok s4 ∧
    s.host.v4_len.val ≤ s4.length ∧ s4.val.take s.host.v4_len.val = e4
  addr6 : ∃ s6, mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref s.host.v6 = ok s6 ∧
    s.host.v6_len.val ≤ s6.length ∧ s6.val.take s.host.v6_len.val = e6.held
  /-- At most 8 IPv4 groups are joined. -/
  groups4Len : s.host.groups4_len.val ≤ 8
  /-- The joined IPv4 groups are `g4`. -/
  groups4Take : s.host.groups4.val.take s.host.groups4_len.val = g4
  /-- At most 8 IPv6 groups are joined. -/
  groups6Len : s.host.groups6_len.val ≤ 8
  /-- The joined IPv6 groups are `g6`. -/
  groups6Take : s.host.groups6.val.take s.host.groups6_len.val = g6
  last4 : ∀ d nh, s.host.last4 = (d, some nh) →
    s.host.redirect4_set = false ∧
    ∀ src tos, src.val / 2 ^ 24 ≠ 0 → e4.any (fun e => decide (e.address = src)) = true →
      hop4For c e4 none src d tos = some nh
  last4Redir : s.host.redirect4_set = true → s.host.last4 = (0#u32, none)
  /-- A Redirect is held only while neither the default gateway nor the gateway it names
  is a broadcast address of the host: `handle_redirect` drops a Redirect naming one, and
  takes a Redirect only from a current first hop, which no broadcast gateway is for a
  remote path (RFC 1122 3.3.6). -/
  redirGateway : s.host.redirect4_set = true →
    bcastHop4 e4 c.gateway4 = false ∧ bcastHop4 e4 s.host.redirect4_gw = false
  /-- A held Redirect stands. -/
  redirStands : s.host.redirect4_set = true →
    RedirStands c e4 e6 g4 g6 s.host.redirect4_gw s.host.redirect4_router s.host.redirect4_src s.host.redirect4_dst
  last6 : ∀ src dst nh, s.host.last6 = (src, dst, some nh) →
    e6.held.any (fun e => decide (e.address = src)) = true ∧ hop6Of c.gateway6 e6 dst = some nh
  reasm : ReasmInv mem (hostOf c e4 e6 g4 g6) s.reasm q.reasm
  reasmV4Ok : ∀ k r, (k, r) ∈ q.reasm → (∃ s d p i, k = .v4 s d p i) →
    ∀ redir st, PathsInv c redir st → RedirUsable e4 c redir →
      V4ExpirableWith (hostOf c e4 e6 g4 g6) st (RestFrameOk c e4 e6 g4 g6 redir) r
  owed : Owes mem s.host.icmp q.owed
  icmpCountHalf : s.host.icmp.count.val + s.host.icmp.count.val ≤ Usize.max
  /-- A ring slot holds the reply to every request that reassembly puts together. -/
  icmpSizeData : s.host.icmp.size.val = s.reasm.data_max.val + 40
  /-- A ring slot is at most 65,535 octets. -/
  icmpSizeMax : s.host.icmp.size.val ≤ 65535
  owedOk : ∀ f ∈ q.owed, OwedFrameOk c e4 e6 g4 g6 (redirOf s.host) f
  limit : LimitInv s.host.limit q.errors6
  limit4 : s.host.limit4.tokens.val ≤ 10
  /-- The ICMP limiter's last time is no later than the host clock (every call reads its time
  through `call_time`). -/
  limitLeNow : s.host.limit.last.val ≤ s.host.now.val
  /-- The host clock is below `u64::MAX`. -/
  nowBelowMax : s.host.now.val < U64.max
  paths : PathsInv c (redirOf s.host) q.paths
  /-- The counters' key is the configured one, folded as `Host::new` folds it. -/
  ident4Key : s.host.ident4.key = EndpointsProofs.foldKey c.ipv4_id_key
  /-- The IPv6 counter gave the packets sent in fragments their Identifications. -/
  counts6 : IpLayerId6.Counts6 s.host.ident6 q.sent6Frag
  heldNone : q.held = none
  /-- The RFC state's `any_ip` setting is the configuration's. -/
  anyIp : q.anyIp = c.any_ip
  /-- No IPv4 route is installed. -/
  routes4Empty : s.host.routes4_len = 0#usize
  /-- No IPv6 route is installed. -/
  routes6Empty : s.host.routes6_len = 0#usize
  /-- A learned IPv6 path MTU is kept at least five minutes (`Ip::build` refuses a shorter
  expiry), the least RFC 8201 4 allows before a path's estimate may increase. -/
  expiry6Min : 300000 ≤ c.path_mtu_expiry_ms.2.val
  /-- A learned IPv4 path MTU is kept at least ten minutes (`Ip::build` refuses a shorter
  expiry), twice the least RFC 1191 3 allows after a Datagram Too Big. -/
  expiry4Min : 600000 ≤ c.path_mtu_expiry_ms.1.val
  /-- The learned estimates were last aged no later than the host clock: the ones expired
  since are forgotten by the next `age` event. -/
  agedLe : q.aged ≤ s.host.now.val
  /-- `Ip::build` fixes it and no call changes it: the spec's reassembly slot count is the Rust's. -/
  slotsFrozen : q.slots = s.reasm.count.val
  /-- `Ip::build` fixes it and no call changes it: the spec's reply ring is the Rust's. -/
  ringFrozen : q.ring = s.host.icmp.count.val
  /-- A slot holds a datagram of `EMTU_R` octets and, where IPv6 runs, a packet of 1500 octets
  (RFC 8200 5), as `Ip::build` checks. -/
  dataRoom : FictionetSpec.Ip.Host.limit4 (hostOf c e4 e6 g4 g6) ≤ s.reasm.data_max.val + 20 ∧
    (1280 ≤ c.mtu.val → 1460 ≤ s.reasm.data_max.val)
  /-- The formal reassembly capacity is backed by the native arena. -/
  reassemblyData4 : q.reassembly_data4 = some s.reasm.data_max.val
  /-- No reassembly in the table can leave without a timed event: none is finished or defective
  (`IpLayerRuns.Sound`). -/
  sound : ∀ k r, (k, r) ∈ q.reasm → IpLayerRuns.Sound r
  /-- Only IPv6 reassemblies are abandoned: `Reasm::abandon` is called only by `v6::gather`, so an IPv4 slot
  found by key is always gathering. -/
  v4Live : ∀ s d p i r, (Key.v4 s d p i, r) ∈ q.reasm → r.abandoned = false
  /-- The configured IPv6 cache represents the abstract path estimates. -/
  pmtu : Pmtu6Related mem s.host q.pmtu6Slots c.mtu.val q.aged q.paths.paths
  /-- The configured IPv4 cache represents the tagged estimates. -/
  pmtu4 : Pmtu4Related mem s.host q.aged q.pmtu4
  /-- The native and formal hosts admit acquisition datagrams in the same mode. -/
  acquiring4 : q.acquiring4 = (match s.host.acquiring4 with | .No => false | .OnLink => true)
  /-- The RFC state's loopback setting is the configuration's. -/
  loopback : q.loopback = c.loopback
  /-- The RFC state's IPv4 default gateway is the configuration's. -/
  gateway4 : q.gateway4 = RfcFormIpReading.ipGateway4 c.gateway4
  /-- The RFC state's IPv4 reassembly timeout is the configuration's. -/
  timeout4 : q.timeout4 = c.reassembly_timeout_ms.val
  /-- The IPv4 reassembly timeout is at most half the clock range (`Ip::build` and `Ip::set_reassembly_timeout_ms` refuse more). -/
  timeoutHalf : c.reassembly_timeout_ms.val ≤ U64.max / 2
  /-- At most `CONFIGURED6` (eight) IPv6 addresses are configured: `Ip::address6` and
  `Ip::apply6` walk the eight places up to `six.len`. -/
  sixLen : s.host.six.len.val ≤ 8
  /-- The RFC state's IPv6 addresses and router are those of the native table. -/
  six : SixRel s.host.six e6 c.gateway6 q.six
  /-- The configured IPv6 addresses fit IP's address table. -/
  sixFit : SixFit mem s.host

/-- The queue has one place for each message owed, in however many frames it leaves. -/
theorem IpInv0.messages
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (h : IpInv0 mem c e4 e6 g4 g6 s q) : q.messages = s.host.icmp.len.val := h.owed.messages

/-- With no static route `any_ip` takes no IPv4 address, on or off. -/
theorem IpInv0.none_taken4
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (h : IpInv0 mem c e4 e6 g4 g6 s q) (a : U32) : v4.Host.any_ip_ours4 mem s.host a = ok false :=
  IpLayerNoRoutes.any_ip_ours4_noRoutes h.memLaws h.routes4Empty a

/-- The reply to a request of the link MTU fits what `Ip::build` asks a place to hold. -/
theorem mtu_le_place {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {data place : Nat}
    (whole : c.mtu.val ≤ 65535) (room : FictionetSpec.Ip.Host.limit4 (hostOf c e4 e6 g4 g6) ≤ data + 20)
    (size : place = data + 40) : c.mtu.val ≤ place := by
  have : FictionetSpec.Ip.Host.limit4 (hostOf c e4 e6 g4 g6) = min (max 576 c.mtu.val) 65535 := rfl
  omega

/-- A ring slot holds a frame of the link MTU. -/
theorem IpInv0.icmpSizeMtu
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (h : IpInv0 mem c e4 e6 g4 g6 s q) : c.mtu.val ≤ s.host.icmp.size.val :=
  mtu_le_place h.cfgOk.mtu_le h.dataRoom.1 h.icmpSizeData

/-- With no static route `any_ip` takes no IPv6 address, on or off. -/
theorem IpInv0.none_taken6
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (h : IpInv0 mem c e4 e6 g4 g6 s q) (a : U128) : v6.Host.any_ip_ours6 mem s.host a = ok false :=
  IpLayerNoRoutes.any_ip_ours6_noRoutes h.memLaws h.routes6Empty a

/-- With no static route no address is only taken in. -/
theorem IpInv0.own_source4
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (h : IpInv0 mem c e4 e6 g4 g6 s q) (src : U32) : OwnSource4 mem s.host src :=
  IpLayerNoRoutes.ownSource4_noRoutes h.memLaws h.routes4Empty src

/-- A held Redirect names no broadcast gateway, and the default gateway is none
(`IpInv0.redirGateway`), read off `redirOf`. -/
theorem IpInv0.redir_usable
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (h : IpInv0 mem c e4 e6 g4 g6 s q) : RedirUsable e4 c (redirOf s.host) := by
  unfold RedirUsable
  intro rs rd rt rg hr
  unfold redirOf at hr
  cases hset : s.host.redirect4_set with
  | false => simp [hset] at hr
  | true =>
    simp only [hset, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨-, -, -, rfl⟩ := hr
    exact h.redirGateway hset

/-- The routes give the router in whose place a held Redirect stands. -/
theorem IpInv0.redirect_routed
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (h : IpInv0 mem c e4 e6 g4 g6 s q) (set : s.host.redirect4_set = true) :
    staticOrDefault4 c e4 none = some s.host.redirect4_router :=
  (h.redirStands set).routed (h.paths.2.2.2 _ _ _ _ (by unfold redirOf; exact ite_eq_left set)).1 (h.redirGateway set).1

/-- `IpInv0` and no slot of the reassembly table is held (the held slot of an arrival that completed a datagram
is the one case where `IpInv0` holds and this does not). -/
structure IpInv
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) : Prop
    extends IpInv0 mem c e4 e6 g4 g6 s q where
  holdNone : s.reasm.holding = s.reasm.count

/-- **At most eight IPv6 addresses are configured** (`CONFIGURED6`) in every state IP's
invariant holds of: `Ip::address6` and `Ip::apply6` index the eight places up to `six.len`. -/
theorem IpInv.six_len
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (h : IpInv mem c e4 e6 g4 g6 s q) : s.host.six.len.val ≤ 8 :=
  h.sixLen

/-- Of a list of configured entries, the preferred unique ones and the deprecated unique ones
are no more than the list. -/
theorem assigned_length_le : ∀ L : List Whole.SixEntry,
    (L.filter (fun e => e.assigned && !e.deprecated)).length +
      (L.filter (fun e => e.assigned && e.deprecated)).length ≤ L.length
  | [] => le_refl _
  | e :: L => by
    have ih := assigned_length_le L
    rcases e with ⟨c, a, d⟩
    cases a <;> cases d <;> simp_all <;> omega

/-- **IP holds no IPv6 address it does not configure**: the addresses it holds are the
configured ones the link reported unique (`SixRel.held_assigned`), so there are at most eight
(`CONFIGURED6`) of them, and no ninth held address exists in any state IP's invariant holds of. -/
theorem IpInv.held_le_eight
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (h : IpInv mem c e4 e6 g4 g6 s q) : e6.held.length ≤ 8 := by
  have hheld := h.six.held
  rw [h.six.held_assigned] at hheld
  have hlen := congrArg List.length hheld
  simp only [List.length_map] at hlen
  have hle : q.six.assigned.length ≤ q.six.configured.length := by
    unfold Whole.Six.assigned
    rw [List.length_map, List.length_append]
    exact assigned_length_le _
  have hconf : q.six.configured.length ≤ 8 := by
    rw [h.six.configured]
    unfold configuredOf placesOf
    simp only [List.length_map, List.length_zip, List.length_take]
    have := h.sixLen
    omega
  omega

end IpLayerSend
