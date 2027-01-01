import LinkLayer.Inv.State.Invariant.ArpCounted
import LinkLayer.Inv.State.Invariant.LookupsTold
import LinkLayer.Inv.State.Late
import LinkLayer.Inv.State.Unheld
import RfcFormLinkCalls.Taught

open Aeneas Aeneas.Std Result fictionet_layer_link
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerState

variable {lm : _root_.Link.Calls.LinkMemory}

/-- What `StateInv` says of one live Neighbor Cache row `n`, by name. It
takes only the values it reads (the clock `now`, the row's expected
`deadline`, and the RFC record's `since` and `sent` at its address), so a
step that keeps those keeps it. -/
structure CacheFields (now deadline since sent : Nat) (n : nd.Neighbour6) : Prop where
  since_eq : n.failed = false → n.want_ns = .Nothing → n.since.val = since
  /-- While a solicitation is owed, the record's time may be a later one: that of
  a call made while the solicitation waited for an address test. -/
  since_owed : n.failed = false → n.since.val ≤ since ∧ since ≤ now
  since_le : n.since.val ≤ now
  sent_eq : n.failed = false → n.sent.val = sent
  sent_le : n.sent.val ≤ 3
  unicast_resolved : n.want_ns = .Unicast → n.entry.reach ≠ .Incomplete
  multicast_incomplete : n.want_ns = .Multicast → n.entry.reach = .Incomplete
  want_ns_sent : n.want_ns ≠ .Nothing → n.sent.val < 3 ∧ (n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe)
  not_loopback : (n.entry.reach = .Incomplete ∨ n.entry.reach = .Delay ∨ n.entry.reach = .Probe) → n.address ≠ 1#u128
  deadline_eq : n.failed = false → n.deadline.val = deadline
  spaced_le : ∀ t : U64, n.ns_spaced_from = .At t → t.val ≤ now

/-- The record's time of a row that solicits no neighbor is the row's. -/
theorem CacheFields.settled_since {now deadline since sent : Nat} {n : nd.Neighbour6}
    (fields : CacheFields now deadline since sent n) (live : n.failed = false)
    (rests : ¬ (n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe)) : n.since.val = since :=
  fields.since_eq live (by_contra fun wants => rests (fields.want_ns_sent wants).2)

/-- Correspondence between native `Neighbour6` timing fields and the RFC state's
`unsendableBase` (`entered`, `sent`, `nsTimes`) on a live Neighbor Cache row. -/
structure CacheUnsendable (entered : Nat) (lastNs : Option Nat) (n : nd.Neighbour6) : Prop where
  sent_pos_spaced : 0 < n.sent.val → ∃ t, n.ns_spaced_from = .At t ∧ lastNs = some t.val
  unsent_entered : n.sent.val = 0 → n.want_ns ≠ .Nothing → n.since.val = entered
  idle_since_eq : (n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) → n.want_ns = .Nothing →
    0 < n.sent.val ∧ n.ns_spaced_from = .At n.since

/-- What `StateInv` says of the Duplicate Address Detection of one
tentative own address `o`, by name. It takes only the values it reads (the
clock `now`, `RetransTimer` `retrans`, and the RFC record's `started` and
`dadTimes` at the address). -/
structure OwnDadFacts (now : Nat) (retrans : U64) (started : Nat) (times : List Nat) (o : nd.Own) : Prop where
  unicast : o.anycast = false
  sent_le : o.dad.sent.val ≤ 1
  started_le : started ≤ now
  unsent : o.dad.sent.val = 0 → times = [] ∧
    o.deadline.val = activeAt (max started (ownRetryAt o retrans))
  sent_once : o.dad.sent.val = 1 →
    times = [o.last.val] ∧
    o.last.val ≤ now ∧
    o.deadline.val = activeAt (o.last.val + retrans.val)

/-- What `StateInv` says of a held ARP row `n`: its pair is in RFC 826's
table `table` with the row's own times `t`, and the row's timeout is the
time of its last merge plus the keep time `keep` (saturated). -/
structure HeldEntry (keep : U64) (table : List (_root_.Link.Arp.Entry × _root_.Link.Arp.Times)) (n : Neighbour)
    (t : _root_.Link.Arp.Times) : Prop where
  mem : (⟨0x0800, bytes4 n.address, n.link.val.map _root_.Link.ofWire⟩, t) ∈ table
  until_eq : n.until.val = min U64.max (t.merged + keep.val)
  times_eq : _root_.Link.Calls.timesOf n = t

theorem HeldEntry.changed_eq {keep : U64} {table : List (_root_.Link.Arp.Entry × _root_.Link.Arp.Times)} {n : Neighbour}
    {t : _root_.Link.Arp.Times} (held : HeldEntry keep table n t) : n.changed.val = t.changed :=
  congrArg (·.changed) held.times_eq

/-- `Moved` reads only the deferrals: simp unfolds it, so a state written
out field by field and the state it was built from read the same. -/
@[simp] theorem moved_iff (n : _root_.Link.Calls.NdState) (t due : Nat) (src : Bool → Prop) :
    n.Moved t due src ↔ ∃ s, n.deferrals (t - 1) = some s ∧ due ≤ t - 1 ∧ src s :=
  Iff.rfl

theorem setEntry_deferrals (n : _root_.Link.Calls.NdState) (t : Nat) (a : _root_.Link.Nd.Ip6)
    (e : Option _root_.Link.Nd.Host.Entry) (cf : Bool) : (n.setEntry t a e cf).deferrals = n.deferrals := rfl

theorem setObservedEntry_deferrals (n : _root_.Link.Calls.NdState) (t : Nat)
    (a : _root_.Link.Nd.Ip6) (e : Option _root_.Link.Nd.Host.Entry) (cf : Bool) :
    (n.setObservedEntry t a e cf).deferrals = n.deferrals := rfl

theorem observe_deferrals (n : _root_.Link.Calls.NdState) (t : Nat) (a : _root_.Link.Nd.Ip6)
    (e : Option _root_.Link.Nd.Host.Entry) (d : Bool) : (n.observe t a e d).deferrals = n.deferrals := by
  cases d <;> rfl

theorem act_deferrals (n : _root_.Link.Calls.NdState) (a : _root_.Link.Nd.Ip6)
    (acts : List _root_.Link.Nd.Host.Action) (cap : Option Nat) :
    (n.act a acts cap).deferrals = n.deferrals := rfl

theorem setTest_deferrals (n : _root_.Link.Calls.NdState) (a : _root_.Link.Nd.Ip6)
    (d : _root_.Link.Nd.Host.Dad) : (n.setTest a d).deferrals = n.deferrals := rfl

/-- Two states with the same deferrals move the same frames. -/
theorem moved_congr {n n' : _root_.Link.Calls.NdState} (h : n'.deferrals = n.deferrals)
    (t due : Nat) (src : Bool → Prop) : n'.Moved t due src = n.Moved t due src := by
  simp only [_root_.Link.Calls.NdState.Moved, h]

/-- Nothing is overdue at time `0`: every deadline is a time and the slack. -/
theorem not_overdue_zero (c : _root_.Link.Calls.Config) (n : _root_.Link.Calls.NdState) :
    ¬ Late c n 0 := by
  rintro ⟨-, ⟨_, _, _, ⟨-, h, -⟩ | ⟨-, h⟩⟩ | ⟨_, _, _, ⟨-, h⟩ | ⟨-, -, -, h⟩⟩ |
    ⟨_, _, _, ⟨h, -⟩ | ⟨h, -⟩⟩ | ⟨_, _, -, -, h, -⟩ | ⟨_, _, _, h⟩⟩ <;> omega

/-- What is late or overdue at `t` reads the deferrals only at `t - 1`. -/
theorem with_deferrals (c : _root_.Link.Calls.Config) (n : _root_.Link.Calls.NdState)
    (d : Nat → Option Bool) (m : Bool) (t : Nat) (hd : d (t - 1) = n.deferrals (t - 1)) :
    (Late c { n with deferrals := d, missedDeadline := m } t ↔ Late c n t) ∧
      (_root_.Link.Calls.NdState.Overdue c { n with deferrals := d, missedDeadline := m } t ↔ n.Overdue c t) := by
  unfold Late _root_.Link.Calls.NdState.Overdue _root_.Link.Calls.NdState.Moved
    _root_.Link.Calls.NdState.test _root_.Link.Calls.NdState.dadRetryAt
  dsimp only
  rw [hd]
  exact ⟨.rfl, .rfl⟩

/-- The deferral step at `t` makes nothing late at `t`. -/
theorem late_withDeferral (c : _root_.Link.Calls.Config) (n : _root_.Link.Calls.NdState) (t : Nat) (src m : Bool) :
    Late c { n.withDeferral t src with missedDeadline := m } t ↔ Late c n t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact iff_of_false (not_overdue_zero c _) (not_overdue_zero c _)
  · exact (with_deferrals c n (n.withDeferral t src).deferrals m t
      (by simp [_root_.Link.Calls.NdState.withDeferral, show t - 1 ≠ t by omega])).1

/-- The deferral step at `t` makes nothing overdue at `t`. -/
theorem overdue_withDeferral (c : _root_.Link.Calls.Config) (n : _root_.Link.Calls.NdState) (t : Nat) (src m : Bool) :
    _root_.Link.Calls.NdState.Overdue c { n.withDeferral t src with missedDeadline := m } t ↔ n.Overdue c t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact iff_of_false (not_overdue_zero c _ ∘ .of_overdue) (not_overdue_zero c _ ∘ .of_overdue)
  · exact (with_deferrals c n (n.withDeferral t src).deferrals m t
      (by simp [_root_.Link.Calls.NdState.withDeferral, show t - 1 ≠ t by omega])).2

/-- What the "later"s on record, `deferrals`, say of the anycast advertisements owed. The link gives one up when its window
is over and it knows of no "later" at the time before, so a "later" that the link was not told of may move none. -/
def DeferredNowFresh (deferrals : Nat → Option Bool) (s : lm.State) : Prop :=
  /- After the layer below answered "later" at the link's time, every one is inside its window or was moved by a "later"
  at the time before: `prepare` expired the rest before it offered the frame the layer below deferred, and one owed since
  is newer. -/
  (s.last_deferral = .At s.now →
    ∀ out ∈ owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8),
      ∀ t0 : U64, out.anycast_at = .At t0 →
        s.now.val < t0.val + 1001 ∨ LinkEffect.deferredBefore s s.now = true) ∧
  /- A "later" that the link was not told of came before the window of each was over. -/
  ∀ t : Nat, s.now.val ≤ t + 1 → (deferrals t).isSome →
    (LinkEffect.whenAt s.last_deferral t || LinkEffect.whenAt s.prior_deferral t) = false →
    t ≤ s.now.val ∧ ∀ out ∈ owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8),
      ∀ t0 : U64, out.anycast_at = .At t0 → t < t0.val + 1000

/-- Complete state invariant relating `s : lm.State` and `q : Link.Calls.State`. -/
structure StateInv (c : _root_.Link.Calls.Config) (s : lm.State) (q : _root_.Link.Calls.State) : Prop where
  -- 1. Static configuration
  medium : s.medium = .Ethernet
  device_mtu_eq : c.deviceMtu = s.device_mtu.val
  station_device_mtu_eq : c.station.deviceMtu = s.device_mtu.val
  device_mtu_bounds : 1280 ≤ s.device_mtu.val ∧ s.device_mtu.val ≤ 65535
  configured_mtu_bound : c.configuredMtuBound = true
  station_hrd : c.station.st.hrd = 1
  station_hw : c.station.st.hw = s.address.val.map _root_.Link.ofWire
  station_mac : c.station.recog.station = macOf s.address
  station_active : c.station.recog.active = _root_.Link.Eth.isGroup
  station_promisc : c.station.recog.promiscuous = false
  station_timeout : c.station.timeout = s.keep_ms.val
  station_broadcasts : ArpBroadcastsAgree s c.station
  keep_ms_eq : s.keep_ms = KEEP_MS
  /-- The spec's failed-neighbour hold is the link's configured `unreachable_ms`. -/
  unreachable_eq : c.unreachableMs = s.unreachable_ms.val
  /-- The configured failed-neighbour hold is positive (`Link::new` refuses zero). -/
  unreachable_pos : 0 < s.unreachable_ms.val
  transmits_eq : c.transmits = s.nd.dad_transmits.val
  dad_one : s.nd.dad_transmits = 1#u8
  enhancedDad_c : c.enhancedDad = true
  timerSlack_eq : c.timerSlack = 1000
  bareIp_false : c.bareIp = false
  maxAddrs4_eq : c.maxAddrs4 = some 4
  maxAddrs6_eq : c.maxAddrs6 = some 4
  maxRouters_eq : c.maxRouters = some 2
  maxOwedUp_eq : c.maxOwedUp = some s.upward_notices.val
  notice_places : NoticePlaces c s
  supportsLifetimes_eq : c.supportsLifetimes = false
  answerOnlyKnownNs_eq : c.answerOnlyKnownNs = true
  allowClaimEviction_eq : c.allowClaimEviction = true
  -- 2. Clock
  clock_eq : q.arp.clock = s.now.val
  -- 3. IPv4 addresses
  addrs4_len : s.addresses_len.val ≤ 4
  addrs4_nodup : (s.addresses.val.take s.addresses_len.val).Nodup
  /-- The same addresses. The native ones have an order of their own: the first is the sender of ARP requests. -/
  addrs4_perm : q.addrs4.Perm
    ((s.addresses.val.take s.addresses_len.val).map (fun a => (0x0800, bytes4 a)))
  -- 4. ARP cache & spacing
  nb_nodup : ∀ i j, i < s.neighbours.val.length → j < s.neighbours.val.length → i ≠ j →
    ∀ n1 n2, s.neighbours.val[i]? = some n1 → s.neighbours.val[j]? = some n2 →
      n1.kept ≠ .Empty → n2.kept ≠ .Empty → n1.address ≠ n2.address
  /-- No failure is in force for the address of a row in use. -/
  nb_unfailed : ∀ n ∈ s.neighbours.val, n.kept ≠ .Empty →
    ∀ expiry, (bytes4 n.address, expiry) ∈ q.failed4 → expiry ≤ s.now.val
  nb_resolved_in_table : ∀ n ∈ s.neighbours.val, n.kept = .Resolved → s.now.val < n.until.val →
    ∃ t, HeldEntry s.keep_ms q.arp.table n t
  table_pro : ∀ ea ∈ q.arp.table, ea.1.pro = 0x0800 ∧ ea.1.spa.length = 4 ∧ ea.1.sha.length = 6 ∧
    ea.2.merged ≤ s.now.val
  table_nodup : (q.arp.table.map (fun ea => ea.1.spa)).Nodup
  asked_bound : ∀ p ∈ q.arp.asked,
    (∃ n ∈ s.neighbours.val, n.kept ≠ .Empty ∧ bytes4 n.address = p.1 ∧
      ∃ a : U64, n.asked = .At a ∧ p.2 ≤ a.val) ∨
    p.2 + 1000 ≤ s.now.val
  asked_spacing : ∀ target, _root_.Link.Arp.RequestSpacing ((q.arp.asked.filter (·.1 = target)).map (·.2))
  nb_asked_le : ∀ n ∈ s.neighbours.val, ∀ a : U64, n.asked = .At a → a.val ≤ s.now.val
  /-- An empty row names no request and no time. A row is emptied only once the last request for its
  address is a second old, so writing the row again never lets a request go early. -/
  nb_empty_cleared : ∀ n ∈ s.neighbours.val, n.kept = .Empty → n.asked = .Never ∧ n.until = 0#u64
  arp_due_bound : s.addresses_len.val > 0 →
    ∀ n ∈ s.neighbours.val, LinkEffect.isPending n.kept → n.want = .Yes →
      s.arp_due.val ≤ activeAt (arpRetryAt n)
  nb_want_unicast : ∀ n ∈ s.neighbours.val, LinkEffect.isPending n.kept → n.want = .Yes →
    n.address ≠ core.num.U32.MAX ∧ n.address.val / 2 ^ 28 ≠ 14
  nb_arp_unresolved_wanted : ∀ row ∈ s.neighbours.val, LinkEffect.isPending row.kept → row.want = .Yes
  nb_told : LookupsTold s.neighbours.val q.nd.owedUp
  nb_arp_attempts : ∀ row ∈ s.neighbours.val, LinkEffect.isPending row.kept →
    row.sent.val ≤ 3 ∧ (0 < row.sent.val → row.want = .Yes ∧ ArpFailureAttemptHistory q row)
  nb_arp_counted : ArpCounted s.neighbours.val q.arp.unanswered q.failed4
  nb_hold_ends : ∀ row ∈ s.neighbours.val, HoldEnds s.now.val s.unreachable_ms.val row
  nb_arp_waiting : ∀ row ∈ s.neighbours.val, LinkEffect.isPending row.kept →
    0 < row.sent.val → ∀ entry ∈ q.arp.table, entry.1.spa = bytes4 row.address →
      entry.2.merged + s.keep_ms.val ≤ s.now.val
  nb_arp_cooldown : ∀ (address : U32) (expiry : Nat), s.now.val < expiry →
    ((bytes4 address, expiry) ∈ q.failed4 ↔
      ∃ row ∈ s.neighbours.val, row.failed.address = address ∧ row.failed.until.val = expiry)
  nb_used_bound : s.neighbours_used.val ≤ s.neighbours.val.length ∧
    ∀ j, s.neighbours_used.val ≤ j → j < s.neighbours.val.length → ∀ n, s.neighbours.val[j]? = some n →
      n.kept = .Empty ∧ n.failed.until = 0#u64
  nb_hint_valid : s.neighbour_hint.until ≠ 0#u64 →
    s.neighbour_hint.at.val < s.neighbours_used.val ∧
    ∃ n, s.neighbours.val[s.neighbour_hint.at.val]? = some n ∧
      n.kept = .Resolved ∧ n.address = s.neighbour_hint.address ∧
      n.link = s.neighbour_hint.link ∧ n.until = s.neighbour_hint.until
  -- 5. Owed frames ring
  owed_start_lt : s.owed_start.val < 8
  owed_len_le : s.owed_len.val ≤ 8
  /-- A deferral mark is at a time the link has reached. -/
  deferred_le : ∀ t : U64, s.deferred = .At t → t.val ≤ s.now.val
  /-- The deferral mark is at the last "later": both are set together, and the
  mark is only cleared after. -/
  deferred_last : ∀ t : U64, s.deferred = .At t → s.last_deferral = .At t
  /-- The last "later" is at a time the link has reached. -/
  last_deferral_le : ∀ u : U64, s.last_deferral = .At u → u.val ≤ s.now.val
  /-- The "later" before the last one is at an earlier time. -/
  prior_deferral_lt : ∀ u : U64, s.prior_deferral = .At u →
    ∃ v : U64, s.last_deferral = .At v ∧ u.val < v.val
  /-- From the time before the link's on, the last two "later"s the link keeps are on record. The record may have one
  the link was not told of (`DeferredNowFresh`). -/
  deferrals_rel : ∀ t : Nat, s.now.val ≤ t + 1 →
    (LinkEffect.whenAt s.last_deferral t || LinkEffect.whenAt s.prior_deferral t) = true → (q.nd.deferrals t).isSome
  deferred_now_fresh : DeferredNowFresh q.nd.deferrals s
  owed_arp_rel : List.Forall₂ (ArpOwedRel (s.address.val.map _root_.Link.ofWire))
    (owedArps (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) q.arp.owed
  owed_nd_rel : ∃ dropped live,
    q.nd.owedNa.Perm (dropped ++ live) ∧
    (∀ x ∈ dropped, (q.nd.assigned x.target = true ∧
        (q.nd.own.any fun o => o.address == x.target && o.anycast) = true) ∧
      (q.nd.missedDeadline = true ∨
        (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
          (q.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
        x.received + 1000 < s.now.val ∧
          ∀ t, s.now.val ≤ t + 1 → q.nd.deferrals t = none)) ∧
    List.Forall₂ (NdNaRel c q s.address)
      (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) live
  -- 6. Owed-up ring
  owed_up_start_lt : s.owed_up_start.val < s.owed_up.val.length
  owed_up_len_le : s.owed_up_len.val ≤ s.owed_up.val.length
  owed_up_eq : q.nd.owedUp =
    (ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val s.owed_up.val.length).map readOwedUp
  -- 7. ND own addresses & DAD
  ipv6_enabled : q.nd.ipv6Disabled = false
  own_len_le : s.nd.own_len.val ≤ 4
  own_nonzero : ∀ i < s.nd.own_len.val, ∀ o, s.nd.own.val[i]? = some o →
    o.address ≠ 0#u128 ∧ o.address ≠ 1#u128 ∧ o.address.val / 2 ^ 120 ≠ 0xff
  own_nodup : ((s.nd.own.val.take s.nd.own_len.val).map nd.Own.address).Nodup
  own_eq : q.nd.own =
    (s.nd.own.val.take s.nd.own_len.val).filterMap fun o =>
      match o.state with
      | .Tentative => some ⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, 0⟩, none, none⟩
      | .Assigned => some ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩
      | .Duplicate => none
  dups_mem : ∀ a : _root_.Link.Nd.Ip6, (∃ d, (a, d) ∈ q.dups) ↔
    ∃ o ∈ s.nd.own.val.take s.nd.own_len.val, o.state = .Duplicate ∧ ip6Of o.address = a
  dups_false : ∀ p ∈ q.dups, p.2 = false
  own_dad_inv : ∀ i < s.nd.own_len.val, ∀ o, s.nd.own.val[i]? = some o → o.state = .Tentative →
    OwnDadFacts s.now.val s.nd.retrans_ms (q.nd.started (ip6Of o.address)) (q.nd.dadTimes (ip6Of o.address)) o
  own_refused_inv : ∀ i < s.nd.own_len.val, ∀ o, s.nd.own.val[i]? = some o →
    o.state = .Tentative →
    q.nd.dadRefused (ip6Of o.address) =
      (match o.refused with | .Never => none | .At t => some t.val) ∧
    (∀ t : U64, o.refused = .At t →
      o.dad.sent.val = 0 ∧ q.nd.started (ip6Of o.address) ≤ t.val ∧ t.val ≤ s.now.val)
  own_nonce_inv : ∀ i < s.nd.own_len.val, ∀ o, s.nd.own.val[i]? = some o →
    o.state = .Tentative →
    o.nonce.val < 2 ^ 48 ∧
    q.nd.dadNonce (ip6Of o.address) = (if o.nonce = 0#u64 then none else some o.nonce.val)
  -- 8. ND Neighbor Cache & NsSpacing
  cache_nodup : ∀ i j, i < s.nd.cache.val.length → j < s.nd.cache.val.length → i ≠ j →
    ∀ n1 n2, s.nd.cache.val[i]? = some n1 → s.nd.cache.val[j]? = some n2 →
      n1.address ≠ 0#u128 → n2.address ≠ 0#u128 → n1.address ≠ n2.address
  cache_nonmcast : ∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 → n.address.val / 2 ^ 120 ≠ 0xff
  cache_eq : ∀ a : _root_.Link.Nd.Ip6,
    q.nd.cache a =
      (s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a))).bind
        (fun n => if n.failed then none else some (readEntry n.entry))
  cache_fields : ∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 →
    CacheFields s.now.val (cacheDeadline s.nd n) (q.nd.since (ip6Of n.address)) (q.nd.sent (ip6Of n.address)) n
  cache_unsendable : ∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 → n.failed = false →
    CacheUnsendable (q.nd.entered (ip6Of n.address)) (q.nd.nsTimes (ip6Of n.address)).getLast? n
  /-- A row whose address resolution failed (hidden from the cache view while
  its cooldown runs) was INCOMPLETE with no solicitation owed. -/
  cache_failed : ∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 → n.failed = true →
    n.entry.reach = .Incomplete ∧ n.want_ns = .Nothing ∧ n.deadline.val < U64.max
  nd_cooldown : NdCooldownInv s.nd.cache.val s.now.val q.nd
  owedNs_perm : q.nd.owedNs.Perm
    (s.nd.cache.val.filterMap fun n =>
      if n.address == 0#u128 then none
      else (readSolicit n.want_ns).map (ip6Of n.address, ·))
  /-- Every solicitation to `a` went no later than the time `a`'s next one is
  spaced from: its entry's `ns_spaced_from` while it has one, else what
  `ns_unheld` has for it (where a new entry for `a` starts). -/
  nsTimes_bound : ∀ a t, t ∈ q.nd.nsTimes a →
    (∃ n ∈ s.nd.cache.val, n.address ≠ 0#u128 ∧ ip6Of n.address = a ∧
      ∃ l : U64, n.ns_spaced_from = .At l ∧ t ≤ l.val) ∨
    ((∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 → ip6Of n.address ≠ a) ∧
      ∃ u : U64, lastAsked s.nd.ns_unheld a = .At u ∧ t ≤ u.val)
  ns_unheld_le : NotAfter s.nd.ns_unheld s.now.val
  ns_sourced : NsSourced s.nd.ns_unheld s.nd.cache.val q.nd.cache q.nd.nsTimes q.nd.lost
  /-- An entry's solicitations are spaced from a time no later than its
  timer's start, so each one is due within RetransTimer of `since`. -/
  cache_spaced_le_since : ∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 →
    ∀ l : U64, n.ns_spaced_from = .At l → l.val ≤ n.since.val
  retransChangedAt_le : q.nd.retransChangedAt ≤ s.now.val
  -- 9. ND Default Router List
  routers_nodup : ∀ i j, i < 2 → j < 2 → i ≠ j →
    ∀ r1 r2, s.nd.routers.val[i]? = some r1 → s.nd.routers.val[j]? = some r2 →
      r1.address ≠ 0#u128 → r2.address ≠ 0#u128 → r1.address ≠ r2.address
  routers_eq : ∀ a : _root_.Link.Nd.Ip6,
    q.nd.routers a =
      (s.nd.routers.val.find? (fun r => r.address != 0#u128 && decide (ip6Of r.address = a))).map
        (fun r => r.since.val + r.lifetime_ms.val)
  routers_fields : ∀ r ∈ s.nd.routers.val, r.address ≠ 0#u128 →
    r.since.val ≤ s.now.val ∧ r.until.val = activeAt (r.since.val + r.lifetime_ms.val)
  /-- The default router IP was last told of. -/
  router_told : q.nd.routerTold = routerOf s.nd.router_told
  /-- The Default Router List in its order: each native place, its router
  or `none` when empty. -/
  router_places : q.nd.routerPlaces = s.nd.routers.val.map (fun r => routerOf r.address)
  /-- Where selection in turn starts, a place of the list. -/
  router_next : q.nd.routerNext = s.nd.router_next.val ∧ s.nd.router_next.val < 2
  -- 10. ND Destination Cache
  dests_nodup : ∀ i j, i < 8 → j < 8 → i ≠ j →
    ∀ d1 d2, s.nd.dests.val[i]? = some d1 → s.nd.dests.val[j]? = some d2 →
      d1.destination ≠ 0#u128 → d2.destination ≠ 0#u128 → d1.destination ≠ d2.destination
  dests_nonmcast : ∀ d ∈ s.nd.dests.val, d.destination ≠ 0#u128 →
    d.destination.val / 2 ^ 120 ≠ 0xff ∧ d.hop ≠ 0#u128 ∧ d.hop.val / 2 ^ 120 ≠ 0xff
  dest_next_lt : s.nd.dest_next.val < 8
  dests_eq : ∀ a : _root_.Link.Nd.Ip6,
    q.nd.dest a =
      (s.nd.dests.val.find? (fun d => d.destination != 0#u128 && decide (ip6Of d.destination = a))).map
        (fun d => ip6Of d.hop)
  -- 11. ND Variables
  vars_eq : q.nd.vars =
    ⟨s.nd.link_mtu.val, s.nd.cur_hop_limit.val, s.nd.base_reachable_ms.val,
     s.nd.reachable_ms.val, s.nd.retrans_ms.val⟩
  mtu_bounds : 1280 ≤ s.nd.link_mtu.val ∧ s.nd.link_mtu.val ≤ s.device_mtu.val
  retrans_bounds : 0 < s.nd.retrans_ms.val ∧ s.nd.retrans_ms.val ≤ U32.max
  reachable_bounds : 0 < s.nd.reachable_ms.val ∧ s.nd.base_reachable_ms.val ≤ U32.max ∧
    _root_.Link.Nd.Host.ReachableTimeOk s.nd.base_reachable_ms.val s.nd.reachable_ms.val
  -- 12. ND Enabled & RS
  enabled_eq : q.nd.enabled = match s.nd.enabled with | .No => none | .Yes => some s.nd.enabled_at.val
  enabled_inv : (s.nd.enabled = .No → s.nd.solicitations = 0#u8) ∧
    (s.nd.enabled = .Yes → s.nd.enabled_at.val ≤ s.now.val ∧ 1 ≤ s.nd.rs_delay.val ∧ s.nd.rs_delay.val ≤ 1000)
  rs_len : q.nd.rs.length = s.nd.solicitations.val ∧ s.nd.solicitations.val ≤ 3 ∧
    (∀ a ∈ q.nd.ras, a ≤ s.now.val)
  /-- Before the first solicitation `last_rs` holds an advertisement's time. -/
  rs_last : (s.nd.solicitations = 0#u8 → ∀ a ∈ q.nd.ras,
      s.nd.enabled_at.val + s.nd.rs_delay.val ≤ a →
      ∃ m : U64, s.nd.last_rs = .At m ∧ a ≤ m.val ∧ m.val ≤ s.now.val) ∧
    (s.nd.solicitations ≠ 0#u8 → ∃ l : U64, s.nd.last_rs = .At l ∧ l.val ≤ s.now.val ∧
      ∀ t ∈ q.nd.rs, t ≤ l.val)
  rs_solicit_at : s.nd.solicit_at ≠ core.num.U64.MAX →
    s.nd.enabled = .Yes ∧
    _root_.Link.Nd.Host.RsTimes s.nd.enabled_at.val q.nd.rs q.nd.ras ∧
    (∀ a ∈ q.nd.ras, ∀ t ∈ q.nd.rs, ¬ t ≤ a)
  /-- Until the first solicitation goes it is planned, whatever a router advertises. -/
  rs_asked : s.nd.enabled = .Yes → s.nd.solicitations = 0#u8 →
    s.nd.solicit_at ≠ core.num.U64.MAX
  -- 13. Due lower bound
  due_bound : dueBound s
  -- 14. Neighbor Discovery's random and DAD nonce streams are well-formed ChaCha20 streams
  random : LinkEffect.Nd.StreamOk s.nd.random
  nonces : LinkEffect.Nd.StreamOk s.nd.nonces

/-- The raw cache and RFC state agree about a live IPv6 failure cooldown. -/
theorem StateInv.nd_coolingDown_iff {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (address : U128) (nonzero : address ≠ 0#u128) :
    q.nd.CoolingDown (ip6Of address) s.now.val ↔
      ∃ row ∈ s.nd.cache.val, row.address = address ∧ row.failed = true ∧ s.now.val < row.deadline.val := by
  constructor
  · rintro ⟨expiry, recorded, live⟩
    obtain ⟨row, member, same, failed, time⟩ := (inv.nd_cooldown address nonzero expiry live).mp recorded
    exact ⟨row, member, same, failed, by rwa [time]⟩
  · rintro ⟨row, member, same, failed, live⟩
    exact ⟨row.deadline.val, (inv.nd_cooldown address nonzero _ live).mpr ⟨row, member, same, failed, rfl⟩, live⟩

/-- The native neighbor table and RFC record agree about the live cooldown on an IPv4 next hop. -/
theorem StateInv.arp_coolingDown_iff {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (address : U32) :
    q.ArpCoolingDown (bytes4 address) ↔ ∃ row ∈ s.neighbours.val,
      row.failed.address = address ∧ s.now.val < row.failed.until.val := by
  constructor
  · rintro ⟨expiry, prior, active⟩
    rw [inv.clock_eq] at active
    obtain ⟨row, member, same, time⟩ := (inv.nb_arp_cooldown address expiry active).mp prior
    exact ⟨row, member, same, by rwa [time]⟩
  · rintro ⟨row, member, same, active⟩
    exact ⟨row.failed.until.val, (inv.nb_arp_cooldown address _ active).mpr ⟨row, member, same, rfl⟩,
      by simpa only [inv.clock_eq] using active⟩

theorem StateInv.owed_cache_agree {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) {out : ndwire.NdOut}
    (queued : Owed.Nd out ∈ ringElems s.owed.val s.owed_start.val s.owed_len.val 8) :
    _root_.Link.Nd.isMulticast (ip6Of out.destination) = false →
    ∀ en link, q.nd.cache (ip6Of out.destination) = some en → en.reach ≠ .incomplete →
      en.linkAddr = some link → macOf out.to = link := by
  obtain ⟨_, _, _, _, rows⟩ := inv.owed_nd_rel
  have mem : out ∈ owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) :=
    List.mem_filterMap.mpr ⟨.Nd out, queued, rfl⟩
  obtain ⟨index, left, found⟩ := List.getElem_of_mem mem
  have right : index < _ := rows.length_eq ▸ left
  simpa only [List.get_eq_getElem, found] using (rows.get left right).cache_agree

/-- Rewriting a row that keeps the failure its place remembers preserves the failure lookup. -/
theorem StateInv.arp_cooldown_set {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) {index : Nat} {row replacement : Neighbour}
    (read : s.neighbours.val[index]? = some row) (kept : replacement.failed = row.failed)
    (address : U32) (expiry : Nat) (active : s.now.val < expiry) :
    (bytes4 address, expiry) ∈ q.failed4 ↔
      ∃ n ∈ s.neighbours.val.set index replacement,
        n.failed.address = address ∧ n.failed.until.val = expiry := by
  rw [inv.nb_arp_cooldown address expiry active]
  constructor
  · rintro ⟨n, member, same⟩
    obtain ⟨j, inside, found⟩ := List.getElem_of_mem member
    by_cases here : j = index
    · subst here
      cases (List.getElem?_eq_some_iff.mpr ⟨inside, found⟩).symm.trans read
      exact ⟨replacement, List.mem_of_getElem? (List.getElem?_set_self inside), kept ▸ same⟩
    · refine ⟨n, List.mem_of_getElem? (i := j) ?_, same⟩
      rw [List.getElem?_set_ne (Ne.symm here)]
      exact List.getElem?_eq_some_iff.mpr ⟨inside, found⟩
  · rintro ⟨n, member, same⟩
    rcases List.mem_or_eq_of_mem_set member with old | rfl
    · exact ⟨n, old, same⟩
    · exact ⟨row, List.mem_of_getElem? read, kept ▸ same⟩

/-- No place remembers a failure still in force for the address of a row in use. -/
theorem StateInv.no_failed_of_used {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) {used row : Neighbour}
    (member : used ∈ s.neighbours.val) (nonempty : used.kept ≠ .Empty)
    (inside : row ∈ s.neighbours.val) (same : row.failed.address = used.address) : row.failed.until.val ≤ s.now.val := by
  by_contra! live
  have found := (inv.nb_arp_cooldown used.address _ live).mpr ⟨row, inside, same, rfl⟩
  exact absurd (inv.nb_unfailed used member nonempty _ found) (Nat.not_le.mpr live)

/-- An address has one row in use. -/
theorem StateInv.row_unique {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) {row other : Neighbour} (member : row ∈ s.neighbours.val) (there : other ∈ s.neighbours.val)
    (used : row.kept ≠ .Empty) (busy : other.kept ≠ .Empty) (same : row.address = other.address) : row = other := by
  obtain ⟨i, insideI, rfl⟩ := List.getElem_of_mem member
  obtain ⟨j, insideJ, rfl⟩ := List.getElem_of_mem there
  by_contra differ
  exact inv.nb_nodup i j (by simpa using insideI) (by simpa using insideJ) (fun equal => differ (by subst equal; rfl)) _ _
    (List.getElem?_eq_getElem insideI) (List.getElem?_eq_getElem insideJ) used busy same

/-- The row in use for an address counts all the requests for it since its last failure on record. -/
theorem StateInv.row_counts {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) {row : Neighbour} (member : row ∈ s.neighbours.val) (used : row.kept ≠ .Empty) :
    arpAttempts q.arp.unanswered q.failed4 (bytes4 row.address) = [] ∨
      RowCounts row row.address (arpAttempts q.arp.unanswered q.failed4 (bytes4 row.address)) := by
  refine (inv.nb_arp_counted row.address).imp_right fun ⟨other, there, counts⟩ => ?_
  obtain rfl := inv.row_unique there member (by rw [counts.unresolved]; nofun) used counts.named
  exact counts

/-- Taking away the failures of an address of which none is in force changes no hold. -/
theorem StateInv.arp_cooldown_filter {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (sender : U32)
    (none : ∀ row ∈ s.neighbours.val, row.failed.address = sender → row.failed.until.val ≤ s.now.val)
    (address : U32) (expiry : Nat) (active : s.now.val < expiry) :
    (bytes4 address, expiry) ∈ q.failed4.filter (fun row => row.1 != bytes4 sender) ↔
      ∃ row ∈ s.neighbours.val, row.failed.address = address ∧ row.failed.until.val = expiry := by
  rw [← inv.nb_arp_cooldown address expiry active, List.mem_filter]
  refine ⟨And.left, fun found => ⟨found, bne_iff_ne.mpr fun same => ?_⟩⟩
  obtain ⟨row, member, named, time⟩ := (inv.nb_arp_cooldown address expiry active).mp found
  have expired := none row member (named.trans (bytes4_inj same))
  omega

/-- Two different places of the interface's addresses hold different
addresses. -/
theorem StateInv.own_addr_ne {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) {i j : Nat}
    (hi : i < s.nd.own_len.val) (hj : j < s.nd.own_len.val) (hij : i ≠ j) {x y : nd.Own}
    (hx : s.nd.own.val[i]? = some x) (hy : s.nd.own.val[j]? = some y) : x.address ≠ y.address := by
  intro e
  have h4 : s.nd.own.val.length = 4 := s.nd.own.property
  have hle := inv.own_len_le
  have hx' : s.nd.own.val[i]'(by omega) = x := by
    rw [List.getElem?_eq_getElem (by omega)] at hx; exact Option.some.inj hx
  have hy' : s.nd.own.val[j]'(by omega) = y := by
    rw [List.getElem?_eq_getElem (by omega)] at hy; exact Option.some.inj hy
  have hlen : ((s.nd.own.val.take s.nd.own_len.val).map nd.Own.address).length =
      s.nd.own_len.val := by simp; omega
  apply hij
  exact (List.Nodup.getElem_inj_iff inv.own_nodup (i := i) (j := j) (hi := by omega)
    (hj := by omega)).mp (by simp only [List.getElem_map, List.getElem_take, hx', hy', e])

/-- A tentative address's deadline is the one `discovery.dad_deadline` gives
it with the current `RetransTimer`. -/
theorem StateInv.own_deadline {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) {i : Nat} (hi : i < s.nd.own_len.val)
    {o : nd.Own} (ho : s.nd.own.val[i]? = some o) (ht : o.state = .Tentative) :
    o.deadline.val = dadDeadlineVal o s.nd.retrans_ms := by
  have hd := inv.own_dad_inv i hi o ho ht
  have hr := inv.own_refused_inv i hi o ho ht
  have hle1 : o.dad.sent.val ≤ 1 := hd.sent_le
  unfold dadDeadlineVal
  cases href : o.refused with
  | At t =>
    obtain ⟨h0, hst, -⟩ := hr.2 t href
    rw [(hd.unsent h0).2]
    simp only [ownRetryAt, href]
    congr 1
    exact Nat.max_eq_right (by omega)
  | Never =>
    by_cases h0 : o.dad.sent.val = 0
    · simp only [h0, ↓reduceIte]
    · have h1 : o.dad.sent.val = 1 := by omega
      simp only [h0, ↓reduceIte]
      exact (hd.sent_once h1).2.2

/-- What the reading's retry time of a tentative address is in the Rust
state. -/
theorem StateInv.dadRetryAt_eq {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) {i : Nat} (hi : i < s.nd.own_len.val)
    {o : nd.Own} (ho : s.nd.own.val[i]? = some o) (ht : o.state = .Tentative) :
    q.nd.dadRetryAt (ip6Of o.address) = ownRetryAt o s.nd.retrans_ms := by
  have hr := (inv.own_refused_inv i hi o ho ht).1
  have hrt : q.nd.vars.retransTimer = s.nd.retrans_ms.val := by rw [inv.vars_eq]
  unfold _root_.Link.Calls.NdState.dadRetryAt ownRetryAt
  rw [hr]
  cases o.refused <;> simp [hrt]

/-- The layer relation `Rel` for `MeetsRfc`. -/
def LinkRel (c : _root_.Link.Calls.Config) (s : lm.State) (l : List _root_.Link.Calls.Ev)
    (h : List (Machines.Calls.Ev (fictionet_interface_frames.Wire (Slice U8))
      (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32)
      fictionet_interface_packets.Taken
      fictionet_interface_frames.Device
      fictionet_interface_frames.Device
      fictionet_interface_packets.LinkCall
      fictionet_interface_packets.LinkAnswer
      fictionet_interface_datagrams.SendRefusal)) : Prop :=
  ∃ q : _root_.Link.Calls.State,
    Machines.Rfc.Runs (fun q₀ => q₀ = _root_.Link.Calls.State.initial c)
      (_root_.Link.Calls.Step c) l q ∧
    Machines.Calls.Kept (_root_.Link.Calls.rfc c) linkReading l h ∧
    StateInv c s q

/-! ## Clones and `Link.new` -/

theorem own_clone_eq (v : nd.Own) : nd.Own.Insts.CoreCloneClone.clone v ⦃ fun v' => v' = v ⦄ := by
  simp [nd.Own.Insts.CoreCloneClone.clone]

theorem nb6_clone_eq (v : nd.Neighbour6) :
    nd.Neighbour6.Insts.CoreCloneClone.clone v ⦃ fun v' => v' = v ⦄ := by
  simp [nd.Neighbour6.Insts.CoreCloneClone.clone]

theorem router6_clone_eq (v : nd.Router6) :
    nd.Router6.Insts.CoreCloneClone.clone v ⦃ fun v' => v' = v ⦄ := by
  simp [nd.Router6.Insts.CoreCloneClone.clone]

theorem dest6_clone_eq (v : nd.Dest6) :
    nd.Dest6.Insts.CoreCloneClone.clone v ⦃ fun v' => v' = v ⦄ := by
  simp [nd.Dest6.Insts.CoreCloneClone.clone]

theorem nb_clone_eq (v : Neighbour) :
    Neighbour.Insts.CoreCloneClone.clone v ⦃ fun v' => v' = v ⦄ := by
  simp [Neighbour.Insts.CoreCloneClone.clone]

theorem up_clone_eq (v : OwedUp) :
    OwedUp.Insts.CoreCloneClone.clone v ⦃ fun v' => v' = v ⦄ := by
  simp [OwedUp.Insts.CoreCloneClone.clone]

/-- Each solicitation on record went at the link's time or before. -/
theorem StateInv.nsTimes_le {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) {a : _root_.Link.Nd.Ip6} {t : Nat} (went : t ∈ q.nd.nsTimes a) : t ≤ s.now.val := by
  rcases inv.nsTimes_bound a t went with ⟨n, member, live, -, l, spaced, le⟩ | ⟨-, u, asked, le⟩
  · exact le.trans ((inv.cache_fields n member live).spaced_le l spaced)
  · exact le.trans (inv.ns_unheld_le.lastAsked asked)

/-- On a live Neighbor Cache row that owes a solicitation, the native three-`RetransTimer`
base and wait agree with the RFC record and bound its spacing deadline. -/
theorem StateInv.unsendable_facts {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    {n : nd.Neighbour6} (hn : n ∈ s.nd.cache.val) (hnz : n.address ≠ 0#u128)
    (hlive : n.failed = false) (hwn : n.want_ns ≠ .Nothing) :
    unsendableWaitVal s.nd.retrans_ms.val = 3 * s.nd.retrans_ms.val ∧
    unsendableBaseVal n = q.nd.unsendableBase (ip6Of n.address) ∧
    whenReady n.ns_spaced_from s.nd.retrans_ms.val ≤ unsendableBaseVal n + 3 * s.nd.retrans_ms.val := by
  have hcf := inv.cache_fields n hn hnz
  have hcu := inv.cache_unsendable n hn hnz hlive
  refine ⟨?_, ?_, ?_⟩
  · have hrb := inv.retrans_bounds.2
    have hu32 : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]
    have hu64 : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
    unfold unsendableWaitVal; omega
  · unfold unsendableBaseVal _root_.Link.Calls.NdState.unsendableBase
    rw [← hcf.sent_eq hlive]
    by_cases hpos : 0 < n.sent.val
    · obtain ⟨t0, hsp, hlast⟩ := hcu.sent_pos_spaced hpos
      simp [hpos, hsp, hlast]
    · have h0 : n.sent.val = 0 := by omega
      simp [hpos, hcu.unsent_entered h0 hwn]
  · cases hsp : n.ns_spaced_from with
    | Never => simp [whenReady]
    | At t0 =>
      simp only [whenReady]
      by_cases hpos : 0 < n.sent.val
      · obtain ⟨t1, hsp1, -⟩ := hcu.sent_pos_spaced hpos
        rw [hsp] at hsp1; obtain rfl := When.At.inj hsp1
        simp [unsendableBaseVal, hpos, hsp]; omega
      · have hle := inv.cache_spaced_le_since n hn hnz t0 hsp
        simp [unsendableBaseVal, hpos]; omega

/-- Helper: when the Ethernet MAC check in `Link.new` passes (`(address[0] &&& 1#u8) = 0#u8`),
`macOf address` is an individual MAC (`isGroup = false`). -/
theorem individual_of_and_one_zero (address : Std.Array U8 6#usize)
    (h0 : (address.val.getD 0 0#u8 &&& 1#u8) = 0#u8) :
    _root_.Link.Eth.isGroup (macOf address) = false := by
  unfold _root_.Link.Eth.isGroup macOf
  have hv : (address.val.getD 0 0#u8 &&& 1#u8).val = 0 := by rw [h0]; rfl
  have hand : (address.val.getD 0 0#u8 &&& 1#u8).val = (address.val.getD 0 0#u8).val &&& 1 := rfl
  have hmod : (address.val.getD 0 0#u8).val % 2 = 0 := by
    rw [← Nat.and_one_is_mod, ← hand]; exact hv
  have hget : (Vector.ofFn fun i : Fin 6 => _root_.Link.ofWire (address.val.getD i.val 0#u8))[0] =
      _root_.Link.ofWire (address.val.getD 0 0#u8) := by simp
  rw [hget]
  have hto : (_root_.Link.ofWire (address.val.getD 0 0#u8)).toNat = (address.val.getD 0 0#u8).val := by
    simp [_root_.Link.ofWire]
  rw [hto, hmod]; decide

end LinkLayerState
