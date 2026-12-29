import LinkLayer.Lemmas.BareIp.Def
import PartFrame
import LinkLayer.Record.Link
import LinkLayer.Record.Spec

/-! # Frame lemma for `BareIpInv`

`BareFld` names every field of `LinkLayerBareIp.BareIpInv`, with `holds` (the
field's statement, word for word), `reads` and `specReads` (the native and
RFC-state parts it reads), and `frame`. `inv_iff` checks in both directions
that the fields' `holds` are exactly `BareIpInv`.

`inv_frame`: a step names the native `Part`s and RFC-state `SpecPart`s it
changes and proves only the fields that read one of them; every other field
is carried from the old state. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState
open LinkLayerBareIp LinkRecord

set_option autoImplicit false
open PartFrame

namespace LinkBareIpFrame

variable {lm : _root_.Link.Calls.LinkMemory}

variable {ahead : Prop}

/-- One field of `BareIpInv`. -/
inductive BareFld where
  | bareIpTrue | transmitsZero | maxAddrs4Eq | maxAddrs6Eq | maxOwedUpEq | enoughPlaces | supportsLifetimesEq
  | medium | deviceMtuEq | deviceMtuLe | stationBroadcasts | clock | arpTableNil | arpOwedNil | arpAskedNil | addrs4Len | addrs4Nodup
  | addrs4Perm | nbIdle | arpDueMax | deferredNever | keepMsPos | ndCacheNone | ndRoutersNone
  | ndDestNone | ndOwedNaNil | ndOwedNsNil | ndEnabledNone | ndRsNil | ndIpv6Disabled
  | ndNotMissed | dupsNil | varsMtu | varsHop | sMtu | sHop | sRetransPos | sReachablePos | ownLenLe | ownNodup
  | ownAssigned | ownEq | cacheEmpty | routersEmpty | routerNextZero | enabledNo | solicitAtMax
  | solicitationsZero | dueMax | owedStartLt | owedLenZero | owedUpStartLt | owedUpLenLe
  | owedUpEq
  deriving DecidableEq, Repr

/-- The `Part`s of the native record that each field reads. -/
def BareFld.reads : BareFld → List Part
  | .bareIpTrue => []
  | .transmitsZero => []
  | .maxAddrs4Eq => []
  | .maxAddrs6Eq => []
  | .maxOwedUpEq => [.upwardNotices]
  | .enoughPlaces => [.neighbours, .ndCache, .owedUp, .upwardNotices]
  | .supportsLifetimesEq => []
  | .medium => [.medium]
  | .deviceMtuEq => [.deviceMtu]
  | .deviceMtuLe => [.deviceMtu]
  | .stationBroadcasts => [.ipv4Broadcasts, .broadcastsLen]
  | .clock => [.now]
  | .arpTableNil => []
  | .arpOwedNil => []
  | .arpAskedNil => []
  | .addrs4Len => [.addressesLen]
  | .addrs4Nodup => [.addresses, .addressesLen]
  | .addrs4Perm => [.addresses, .addressesLen]
  | .nbIdle => [.neighbours]
  | .arpDueMax => [.arpDue]
  | .deferredNever => [.deferred]
  | .keepMsPos => [.keepMs]
  | .ndCacheNone => []
  | .ndRoutersNone => []
  | .ndDestNone => []
  | .ndOwedNaNil => []
  | .ndOwedNsNil => []
  | .ndEnabledNone => []
  | .ndRsNil => []
  | .ndIpv6Disabled => [.deviceMtu]
  | .ndNotMissed => []
  | .dupsNil => []
  | .varsMtu => [.deviceMtu]
  | .varsHop => []
  | .sMtu => [.ndLinkMtu, .deviceMtu]
  | .sHop => [.ndCurHopLimit]
  | .sRetransPos => [.ndRetransMs]
  | .sReachablePos => [.ndReachableMs]
  | .ownLenLe => [.ndOwnLen]
  | .ownNodup => [.ndOwn, .ndOwnLen]
  | .ownAssigned => [.ndOwnLen, .ndOwn]
  | .ownEq => [.ndOwn, .ndOwnLen]
  | .cacheEmpty => [.ndCache]
  | .routersEmpty => [.ndRouters]
  | .routerNextZero => [.ndRouterNext]
  | .enabledNo => [.ndEnabled]
  | .solicitAtMax => [.ndSolicitAt]
  | .solicitationsZero => [.ndSolicitations]
  | .dueMax => [.due]
  | .owedStartLt => [.owedStart]
  | .owedLenZero => [.owedLen]
  | .owedUpStartLt => [.owedUpStart, .owedUp]
  | .owedUpLenLe => [.owedUpLen, .upwardNotices]
  | .owedUpEq => [.owedUp, .owedUpStart, .owedUpLen]

/-- The `SpecPart`s of the RFC state that each field reads. -/
def BareFld.specReads : BareFld → List SpecPart
  | .bareIpTrue => []
  | .transmitsZero => []
  | .maxAddrs4Eq => []
  | .maxAddrs6Eq => []
  | .maxOwedUpEq => []
  | .enoughPlaces => []
  | .supportsLifetimesEq => []
  | .medium => []
  | .deviceMtuEq => []
  | .deviceMtuLe => []
  | .stationBroadcasts => []
  | .clock => [.arpClock]
  | .arpTableNil => [.arpTable]
  | .arpOwedNil => [.arpOwed]
  | .arpAskedNil => [.arpAsked]
  | .addrs4Len => []
  | .addrs4Nodup => []
  | .addrs4Perm => [.addrs4]
  | .nbIdle => []
  | .arpDueMax => []
  | .deferredNever => []
  | .keepMsPos => []
  | .ndCacheNone => [.ndCache]
  | .ndRoutersNone => [.ndRouters]
  | .ndDestNone => [.ndDest]
  | .ndOwedNaNil => [.ndOwedNa]
  | .ndOwedNsNil => [.ndOwedNs]
  | .ndEnabledNone => [.ndEnabled]
  | .ndRsNil => [.ndRs]
  | .ndIpv6Disabled => [.ndIpv6Disabled]
  | .ndNotMissed => [.ndMissedDeadline]
  | .dupsNil => [.dups]
  | .varsMtu => [.ndVars]
  | .varsHop => [.ndVars]
  | .sMtu => []
  | .sHop => []
  | .sRetransPos => []
  | .sReachablePos => []
  | .ownLenLe => []
  | .ownNodup => []
  | .ownAssigned => []
  | .ownEq => [.ndOwn]
  | .cacheEmpty => []
  | .routersEmpty => []
  | .routerNextZero => []
  | .enabledNo => []
  | .solicitAtMax => []
  | .solicitationsZero => []
  | .dueMax => []
  | .owedStartLt => []
  | .owedLenZero => []
  | .owedUpStartLt => []
  | .owedUpLenLe => []
  | .owedUpEq => [.ndOwedUp]

/-- Whether `f` reads a part in `changed` or `specChanged`. -/
def BareFld.Touched (f : BareFld) (changed : List Part) (specChanged : List SpecPart) : Bool :=
  touched f.reads f.specReads changed specChanged

/-- Each field's exact statement in `BareIpInv`. -/
def BareFld.holds (f : BareFld) (ahead : Prop) (c : _root_.Link.Calls.Config) (s : lm.State)
    (q : _root_.Link.Calls.State) : Prop :=
  match f with
  | .bareIpTrue => c.bareIp = true
  | .transmitsZero => c.transmits = 0
  | .maxAddrs4Eq => c.maxAddrs4 = some 4
  | .maxAddrs6Eq => c.maxAddrs6 = some 4
  | .maxOwedUpEq => c.maxOwedUp = some s.upward_notices.val
  | .enoughPlaces => EnoughPlaces s
  | .supportsLifetimesEq => c.supportsLifetimes = false
  | .medium => s.medium = .Ip
  | .deviceMtuEq => c.deviceMtu = s.device_mtu.val ∧ c.station.deviceMtu = s.device_mtu.val
  | .deviceMtuLe => s.device_mtu.val ≤ 65535
  | .stationBroadcasts => ArpBroadcastsAgree s c.station
  | .clock => s.now.val ≤ q.arp.clock ∧ (ahead ∨ q.arp.clock = s.now.val)
  | .arpTableNil => q.arp.table = []
  | .arpOwedNil => q.arp.owed = []
  | .arpAskedNil => q.arp.asked = []
  | .addrs4Len => s.addresses_len.val ≤ 4
  | .addrs4Nodup => (s.addresses.val.take s.addresses_len.val).Nodup
  | .addrs4Perm => q.addrs4.Perm ((s.addresses.val.take s.addresses_len.val).map
        fun a => (_root_.Link.Eth.etherTypeIPv4, bytes4 a))
  | .nbIdle => ∀ n ∈ s.neighbours.val, ¬ LinkEffect.isPending n.kept ∧ n.want = .No ∧ n.asked = .Never
  | .arpDueMax => s.arp_due = core.num.U64.MAX
  | .deferredNever => s.deferred = .Never
  | .keepMsPos => 0 < s.keep_ms.val
  | .ndCacheNone => ∀ a, q.nd.cache a = none
  | .ndRoutersNone => ∀ a, q.nd.routers a = none
  | .ndDestNone => ∀ a, q.nd.dest a = none
  | .ndOwedNaNil => q.nd.owedNa = []
  | .ndOwedNsNil => q.nd.owedNs = []
  | .ndEnabledNone => q.nd.enabled = none
  | .ndRsNil => q.nd.rs = []
  | .ndIpv6Disabled => q.nd.ipv6Disabled = decide (s.device_mtu.val < 1280)
  | .ndNotMissed => q.nd.missedDeadline = false
  | .dupsNil => q.dups = []
  | .varsMtu => q.nd.vars.linkMtu = s.device_mtu.val
  | .varsHop => q.nd.vars.curHopLimit = 0
  | .sMtu => s.nd.link_mtu = s.device_mtu
  | .sHop => s.nd.cur_hop_limit = 0#u8
  | .sRetransPos => 0 < s.nd.retrans_ms.val
  | .sReachablePos => 0 < s.nd.reachable_ms.val
  | .ownLenLe => s.nd.own_len.val ≤ 4
  | .ownNodup => ((s.nd.own.val.take s.nd.own_len.val).map (·.address)).Nodup
  | .ownAssigned => ∀ i < s.nd.own_len.val, ∀ o, s.nd.own.val[i]? = some o → OwnAssignedFacts o
  | .ownEq => q.nd.own = (s.nd.own.val.take s.nd.own_len.val).map fun o =>
        ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩
  | .cacheEmpty => ∀ n ∈ s.nd.cache.val, n.address = 0#u128
  | .routersEmpty => ∀ r ∈ s.nd.routers.val, r.address = 0#u128
  | .routerNextZero => s.nd.router_next = 0#usize
  | .enabledNo => s.nd.enabled = .No
  | .solicitAtMax => s.nd.solicit_at = core.num.U64.MAX
  | .solicitationsZero => s.nd.solicitations = 0#u8
  | .dueMax => s.due = core.num.U64.MAX
  | .owedStartLt => s.owed_start.val < 8
  | .owedLenZero => s.owed_len = 0#usize
  | .owedUpStartLt => s.owed_up_start.val < s.owed_up.val.length
  | .owedUpLenLe => s.owed_up_len.val ≤ s.upward_notices.val
  | .owedUpEq => q.nd.owedUp = (ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val s.owed_up.val.length).map readOwedUp

/-- Every field holds of a state satisfying `BareIpInv`. -/
theorem BareFld.ofInv {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (h : BareIpInv (ahead := ahead) c s q) :
    ∀ f : BareFld, f.holds ahead c s q := by
  intro f
  cases f with
  | bareIpTrue => exact h.bareIp_true
  | transmitsZero => exact h.transmits_zero
  | maxAddrs4Eq => exact h.maxAddrs4_eq
  | maxAddrs6Eq => exact h.maxAddrs6_eq
  | maxOwedUpEq => exact h.maxOwedUp_eq
  | enoughPlaces => exact h.enough_places
  | supportsLifetimesEq => exact h.supportsLifetimes_eq
  | medium => exact h.medium
  | deviceMtuEq => exact h.device_mtu_eq
  | deviceMtuLe => exact h.device_mtu_le
  | stationBroadcasts => exact h.station_broadcasts
  | clock => exact h.clock
  | arpTableNil => exact h.arp_table_nil
  | arpOwedNil => exact h.arp_owed_nil
  | arpAskedNil => exact h.arp_asked_nil
  | addrs4Len => exact h.addrs4_len
  | addrs4Nodup => exact h.addrs4_nodup
  | addrs4Perm => exact h.addrs4_perm
  | nbIdle => exact h.nb_idle
  | arpDueMax => exact h.arp_due_max
  | deferredNever => exact h.deferred_never
  | keepMsPos => exact h.keep_ms_pos
  | ndCacheNone => exact h.nd_cache_none
  | ndRoutersNone => exact h.nd_routers_none
  | ndDestNone => exact h.nd_dest_none
  | ndOwedNaNil => exact h.nd_owedNa_nil
  | ndOwedNsNil => exact h.nd_owedNs_nil
  | ndEnabledNone => exact h.nd_enabled_none
  | ndRsNil => exact h.nd_rs_nil
  | ndIpv6Disabled => exact h.nd_ipv6_disabled
  | ndNotMissed => exact h.nd_not_missed
  | dupsNil => exact h.dups_nil
  | varsMtu => exact h.vars_mtu
  | varsHop => exact h.vars_hop
  | sMtu => exact h.s_mtu
  | sHop => exact h.s_hop
  | sRetransPos => exact h.s_retrans_pos
  | sReachablePos => exact h.s_reachable_pos
  | ownLenLe => exact h.own_len_le
  | ownNodup => exact h.own_nodup
  | ownAssigned => exact h.own_assigned
  | ownEq => exact h.own_eq
  | cacheEmpty => exact h.cache_empty
  | routersEmpty => exact h.routers_empty
  | routerNextZero => exact h.router_next_zero
  | enabledNo => exact h.enabled_no
  | solicitAtMax => exact h.solicit_at_max
  | solicitationsZero => exact h.solicitations_zero
  | dueMax => exact h.due_max
  | owedStartLt => exact h.owed_start_lt
  | owedLenZero => exact h.owed_len_zero
  | owedUpStartLt => exact h.owed_up_start_lt
  | owedUpLenLe => exact h.owed_up_len_le
  | owedUpEq => exact h.owed_up_eq

/-- A field holds after a step that keeps every part it reads. -/
theorem BareFld.frame (f : BareFld) {c : _root_.Link.Calls.Config} {s s' : lm.State}
    {q q' : _root_.Link.Calls.State}
    (ha : LinkAgree f.reads s s') (hq : SpecAgree f.specReads q q')
    (h : f.holds ahead c s q) : f.holds ahead c s' q' := by
  cases f with
  | bareIpTrue =>
    simp only [BareFld.holds] at h ⊢
    exact h
  | transmitsZero =>
    simp only [BareFld.holds] at h ⊢
    exact h
  | maxAddrs4Eq =>
    simp only [BareFld.holds] at h ⊢
    exact h
  | maxAddrs6Eq =>
    simp only [BareFld.holds] at h ⊢
    exact h
  | maxOwedUpEq =>
    have e0 : s'.upward_notices = s.upward_notices := ha .upwardNotices (by decide)
    simp only [BareFld.holds] at h ⊢
    simp only [e0]
    exact h
  | enoughPlaces =>
    have e0 : s'.neighbours = s.neighbours := ha .neighbours (by decide)
    have e1 : s'.nd.cache = s.nd.cache := ha .ndCache (by decide)
    have e2 : s'.owed_up = s.owed_up := ha .owedUp (by decide)
    exact h.same (by simp only [tablePlaces, e0, e1, e2]) (ha .upwardNotices (by decide))
  | supportsLifetimesEq =>
    simp only [BareFld.holds] at h ⊢
    exact h
  | medium =>
    have e0 : s'.medium = s.medium := ha .medium (by decide)
    simp only [BareFld.holds] at h ⊢
    simp only [e0]
    exact h
  | deviceMtuEq =>
    have e0 : s'.device_mtu = s.device_mtu := ha .deviceMtu (by decide)
    simp only [BareFld.holds] at h ⊢
    simp only [e0]
    exact h
  | deviceMtuLe =>
    have e0 : s'.device_mtu = s.device_mtu := ha .deviceMtu (by decide)
    simp only [BareFld.holds] at h ⊢
    simp only [e0]
    exact h
  | stationBroadcasts =>
    have e0 : s'.ipv4_broadcasts = s.ipv4_broadcasts := ha .ipv4Broadcasts (by decide)
    have e1 : s'.broadcasts_len = s.broadcasts_len := ha .broadcastsLen (by decide)
    simp only [BareFld.holds, ArpBroadcastsAgree, readArpBroadcasts] at h ⊢
    simp only [e0, e1]
    exact h
  | clock =>
    have e0 : s'.now = s.now := ha .now (by decide)
    have g0 : q'.arp.clock = q.arp.clock := hq .arpClock (by decide)
    simp only [BareFld.holds] at h ⊢
    simp only [e0, g0]
    exact h
  | arpTableNil =>
    have g0 : q'.arp.table = q.arp.table := hq .arpTable (by decide)
    simp only [BareFld.holds] at h ⊢
    simp only [g0]
    exact h
  | arpOwedNil =>
    have g0 : q'.arp.owed = q.arp.owed := hq .arpOwed (by decide)
    simp only [BareFld.holds] at h ⊢
    simp only [g0]
    exact h
  | arpAskedNil =>
    have g0 : q'.arp.asked = q.arp.asked := hq .arpAsked (by decide)
    simp only [BareFld.holds] at h ⊢
    simp only [g0]
    exact h
  | addrs4Len =>
    have e0 : s'.addresses_len = s.addresses_len := ha .addressesLen (by decide)
    simp only [BareFld.holds] at h ⊢
    simp only [e0]
    exact h
  | addrs4Nodup =>
    have e0 : s'.addresses = s.addresses := ha .addresses (by decide)
    have e1 : s'.addresses_len = s.addresses_len := ha .addressesLen (by decide)
    simp only [BareFld.holds] at h ⊢
    simp only [e0, e1]
    exact h
  | addrs4Perm =>
    have e0 : s'.addresses = s.addresses := ha .addresses (by decide)
    have e1 : s'.addresses_len = s.addresses_len := ha .addressesLen (by decide)
    have g0 : q'.addrs4 = q.addrs4 := hq .addrs4 (by decide)
    simp only [BareFld.holds] at h ⊢
    simp only [e0, e1, g0]
    exact h
  | nbIdle =>
    have e0 : s'.neighbours = s.neighbours := ha .neighbours (by decide)
    simp only [BareFld.holds] at h ⊢
    simp only [e0]
    exact h
  | arpDueMax =>
    have e0 : s'.arp_due = s.arp_due := ha .arpDue (by decide)
    simp only [BareFld.holds] at h ⊢
    simp only [e0]
    exact h
  | deferredNever =>
    have e0 : s'.deferred = s.deferred := ha .deferred (by decide)
    simp only [BareFld.holds] at h ⊢
    simp only [e0]
    exact h
  | keepMsPos =>
    have e0 : s'.keep_ms = s.keep_ms := ha .keepMs (by decide)
    simp only [BareFld.holds] at h ⊢
    simp only [e0]
    exact h
  | ndCacheNone =>
    have g0 : q'.nd.cache = q.nd.cache := hq .ndCache (by decide)
    simp only [BareFld.holds] at h ⊢
    simp only [g0]
    exact h
  | ndRoutersNone =>
    have g0 : q'.nd.routers = q.nd.routers := hq .ndRouters (by decide)
    simp only [BareFld.holds] at h ⊢
    simp only [g0]
    exact h
  | ndDestNone =>
    have g0 : q'.nd.dest = q.nd.dest := hq .ndDest (by decide)
    simp only [BareFld.holds] at h ⊢
    simp only [g0]
    exact h
  | ndOwedNaNil =>
    have g0 : q'.nd.owedNa = q.nd.owedNa := hq .ndOwedNa (by decide)
    simp only [BareFld.holds] at h ⊢
    simp only [g0]
    exact h
  | ndOwedNsNil =>
    have g0 : q'.nd.owedNs = q.nd.owedNs := hq .ndOwedNs (by decide)
    simp only [BareFld.holds] at h ⊢
    simp only [g0]
    exact h
  | ndEnabledNone =>
    have g0 : q'.nd.enabled = q.nd.enabled := hq .ndEnabled (by decide)
    simp only [BareFld.holds] at h ⊢
    simp only [g0]
    exact h
  | ndRsNil =>
    have g0 : q'.nd.rs = q.nd.rs := hq .ndRs (by decide)
    simp only [BareFld.holds] at h ⊢
    simp only [g0]
    exact h
  | ndIpv6Disabled =>
    have e0 : s'.device_mtu = s.device_mtu := ha .deviceMtu (by decide)
    have g0 : q'.nd.ipv6Disabled = q.nd.ipv6Disabled := hq .ndIpv6Disabled (by decide)
    simp only [BareFld.holds] at h ⊢
    simp only [e0, g0]
    exact h
  | ndNotMissed =>
    have g0 : q'.nd.missedDeadline = q.nd.missedDeadline := hq .ndMissedDeadline (by decide)
    simp only [BareFld.holds] at h ⊢
    simp only [g0]
    exact h
  | dupsNil =>
    have g0 : q'.dups = q.dups := hq .dups (by decide)
    simp only [BareFld.holds] at h ⊢
    simp only [g0]
    exact h
  | varsMtu =>
    have e0 : s'.device_mtu = s.device_mtu := ha .deviceMtu (by decide)
    have g0 : q'.nd.vars = q.nd.vars := hq .ndVars (by decide)
    simp only [BareFld.holds] at h ⊢
    simp only [e0, g0]
    exact h
  | varsHop =>
    have g0 : q'.nd.vars = q.nd.vars := hq .ndVars (by decide)
    simp only [BareFld.holds] at h ⊢
    simp only [g0]
    exact h
  | sMtu =>
    have e0 : s'.nd.link_mtu = s.nd.link_mtu := ha .ndLinkMtu (by decide)
    have e1 : s'.device_mtu = s.device_mtu := ha .deviceMtu (by decide)
    simp only [BareFld.holds] at h ⊢
    simp only [e0, e1]
    exact h
  | sHop =>
    have e0 : s'.nd.cur_hop_limit = s.nd.cur_hop_limit := ha .ndCurHopLimit (by decide)
    simp only [BareFld.holds] at h ⊢
    simp only [e0]
    exact h
  | sRetransPos =>
    have e0 : s'.nd.retrans_ms = s.nd.retrans_ms := ha .ndRetransMs (by decide)
    simp only [BareFld.holds] at h ⊢
    simp only [e0]
    exact h
  | sReachablePos =>
    have e0 : s'.nd.reachable_ms = s.nd.reachable_ms := ha .ndReachableMs (by decide)
    simp only [BareFld.holds] at h ⊢
    simp only [e0]
    exact h
  | ownLenLe =>
    have e0 : s'.nd.own_len = s.nd.own_len := ha .ndOwnLen (by decide)
    simp only [BareFld.holds] at h ⊢
    simp only [e0]
    exact h
  | ownNodup =>
    have e0 : s'.nd.own = s.nd.own := ha .ndOwn (by decide)
    have e1 : s'.nd.own_len = s.nd.own_len := ha .ndOwnLen (by decide)
    simp only [BareFld.holds] at h ⊢
    simp only [e0, e1]
    exact h
  | ownAssigned =>
    have e0 : s'.nd.own_len = s.nd.own_len := ha .ndOwnLen (by decide)
    have e1 : s'.nd.own = s.nd.own := ha .ndOwn (by decide)
    simp only [BareFld.holds] at h ⊢
    simp only [e0, e1]
    exact h
  | ownEq =>
    have e0 : s'.nd.own = s.nd.own := ha .ndOwn (by decide)
    have e1 : s'.nd.own_len = s.nd.own_len := ha .ndOwnLen (by decide)
    have g0 : q'.nd.own = q.nd.own := hq .ndOwn (by decide)
    simp only [BareFld.holds] at h ⊢
    simp only [e0, e1, g0]
    exact h
  | cacheEmpty =>
    have e0 : s'.nd.cache = s.nd.cache := ha .ndCache (by decide)
    simp only [BareFld.holds] at h ⊢
    simp only [e0]
    exact h
  | routersEmpty =>
    have e0 : s'.nd.routers = s.nd.routers := ha .ndRouters (by decide)
    simp only [BareFld.holds] at h ⊢
    simp only [e0]
    exact h
  | routerNextZero =>
    have e0 : s'.nd.router_next = s.nd.router_next := ha .ndRouterNext (by decide)
    simp only [BareFld.holds] at h ⊢
    simp only [e0]
    exact h
  | enabledNo =>
    have e0 : s'.nd.enabled = s.nd.enabled := ha .ndEnabled (by decide)
    simp only [BareFld.holds] at h ⊢
    simp only [e0]
    exact h
  | solicitAtMax =>
    have e0 : s'.nd.solicit_at = s.nd.solicit_at := ha .ndSolicitAt (by decide)
    simp only [BareFld.holds] at h ⊢
    simp only [e0]
    exact h
  | solicitationsZero =>
    have e0 : s'.nd.solicitations = s.nd.solicitations := ha .ndSolicitations (by decide)
    simp only [BareFld.holds] at h ⊢
    simp only [e0]
    exact h
  | dueMax =>
    have e0 : s'.due = s.due := ha .due (by decide)
    simp only [BareFld.holds] at h ⊢
    simp only [e0]
    exact h
  | owedStartLt =>
    have e0 : s'.owed_start = s.owed_start := ha .owedStart (by decide)
    simp only [BareFld.holds] at h ⊢
    simp only [e0]
    exact h
  | owedLenZero =>
    have e0 : s'.owed_len = s.owed_len := ha .owedLen (by decide)
    simp only [BareFld.holds] at h ⊢
    simp only [e0]
    exact h
  | owedUpStartLt =>
    have e0 : s'.owed_up_start = s.owed_up_start := ha .owedUpStart (by decide)
    have e1 : s'.owed_up = s.owed_up := ha .owedUp (by decide)
    simp only [BareFld.holds] at h ⊢
    simp only [e0, e1]
    exact h
  | owedUpLenLe =>
    have e0 : s'.owed_up_len = s.owed_up_len := ha .owedUpLen (by decide)
    have e1 : s'.upward_notices = s.upward_notices := ha .upwardNotices (by decide)
    simp only [BareFld.holds] at h ⊢
    simp only [e0, e1]
    exact h
  | owedUpEq =>
    have e0 : s'.owed_up = s.owed_up := ha .owedUp (by decide)
    have e1 : s'.owed_up_start = s.owed_up_start := ha .owedUpStart (by decide)
    have e2 : s'.owed_up_len = s.owed_up_len := ha .owedUpLen (by decide)
    have g0 : q'.nd.owedUp = q.nd.owedUp := hq .ndOwedUp (by decide)
    simp only [BareFld.holds] at h ⊢
    simp only [e0, e1, e2, g0]
    exact h

theorem inv_iff (c : _root_.Link.Calls.Config) (s : lm.State) (q : _root_.Link.Calls.State) :
    BareIpInv (ahead := ahead) c s q ↔ ∀ f : BareFld, f.holds ahead c s q := by
  constructor
  · exact BareFld.ofInv
  · intro h
    exact
      { bareIp_true := h .bareIpTrue
        transmits_zero := h .transmitsZero
        maxAddrs4_eq := h .maxAddrs4Eq
        maxAddrs6_eq := h .maxAddrs6Eq
        maxOwedUp_eq := h .maxOwedUpEq
        enough_places := h .enoughPlaces
        supportsLifetimes_eq := h .supportsLifetimesEq
        medium := h .medium
        device_mtu_eq := h .deviceMtuEq
        device_mtu_le := h .deviceMtuLe
        station_broadcasts := h .stationBroadcasts
        clock := h .clock
        arp_table_nil := h .arpTableNil
        arp_owed_nil := h .arpOwedNil
        arp_asked_nil := h .arpAskedNil
        addrs4_len := h .addrs4Len
        addrs4_nodup := h .addrs4Nodup
        addrs4_perm := h .addrs4Perm
        nb_idle := h .nbIdle
        arp_due_max := h .arpDueMax
        deferred_never := h .deferredNever
        keep_ms_pos := h .keepMsPos
        nd_cache_none := h .ndCacheNone
        nd_routers_none := h .ndRoutersNone
        nd_dest_none := h .ndDestNone
        nd_owedNa_nil := h .ndOwedNaNil
        nd_owedNs_nil := h .ndOwedNsNil
        nd_enabled_none := h .ndEnabledNone
        nd_rs_nil := h .ndRsNil
        nd_ipv6_disabled := h .ndIpv6Disabled
        nd_not_missed := h .ndNotMissed
        dups_nil := h .dupsNil
        vars_mtu := h .varsMtu
        vars_hop := h .varsHop
        s_mtu := h .sMtu
        s_hop := h .sHop
        s_retrans_pos := h .sRetransPos
        s_reachable_pos := h .sReachablePos
        own_len_le := h .ownLenLe
        own_nodup := h .ownNodup
        own_assigned := h .ownAssigned
        own_eq := h .ownEq
        cache_empty := h .cacheEmpty
        routers_empty := h .routersEmpty
        router_next_zero := h .routerNextZero
        enabled_no := h .enabledNo
        solicit_at_max := h .solicitAtMax
        solicitations_zero := h .solicitationsZero
        due_max := h .dueMax
        owed_start_lt := h .owedStartLt
        owed_len_zero := h .owedLenZero
        owed_up_start_lt := h .owedUpStartLt
        owed_up_len_le := h .owedUpLenLe
        owed_up_eq := h .owedUpEq }

/-- Frame theorem for `BareIpInv`: a step that changes only the native parts
`changed` and the RFC-state parts `specChanged` keeps every field that reads
none of them. -/
theorem inv_frame {c : _root_.Link.Calls.Config} {s s' : lm.State}
    {q q' : _root_.Link.Calls.State}
    (h : BareIpInv (ahead := ahead) c s q) (changed : List Part) (specChanged : List SpecPart)
    (same : ∀ p, p ∉ changed → p.Same s s')
    (specSame : ∀ p, p ∉ specChanged → p.Same q q')
    (rest : ∀ f : BareFld, f.Touched changed specChanged = true → f.holds ahead c s' q') :
    BareIpInv (ahead := ahead) c s' q' := by
  refine (inv_iff c s' q').2 fun f => ?_
  cases ht : f.Touched changed specChanged with
  | true => exact rest f ht
  | false =>
    exact f.frame (c := c) (fun p hp => same p (untouched_parts ht p hp))
      (fun p hp => specSame p (untouched_spec ht p hp)) ((inv_iff c s q).1 h f)

end LinkBareIpFrame
