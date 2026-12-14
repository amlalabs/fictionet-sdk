import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.StationSend
import LinkLayer.Effect.Nd.DrawFrom
import LinkLayer.Effect.DeferredBefore

/-! # Link layer verification: state invariant, readings, and low-level helpers

This file: `readReach`, `readEntry`, `readSolicit`, `activeAt`, `ArpOwedRel`, `NdNaRel`, and more. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerState

/-! ## Helper views on `nd` types -/

/-- `nd.Reach` to `Link.Nd.Host.Reach`. -/
def readReach : nd.Reach → _root_.Link.Nd.Host.Reach
  | .Incomplete => .incomplete
  | .Reachable => .reachable
  | .Stale => .stale
  | .Delay => .delay
  | .Probe => .probe

/-- `nd.Entry` to `Link.Nd.Host.Entry`. -/
def readEntry (en : nd.Entry) : _root_.Link.Nd.Host.Entry where
  reach := readReach en.reach
  linkAddr := match en.reach with | .Incomplete => none | _ => some (macOf en.link)
  isRouter := match en.router with | .No => false | .Yes => true

/-- `nd.Solicit` (non-Nothing) to `Link.Nd.Host.Action`. -/
def readSolicit : nd.Solicit → Option _root_.Link.Nd.Host.Action
  | .Nothing => none
  | .Multicast => some .multicastNs
  | .Unicast => some .unicastNs

/-- Active deadline saturating below `U64.max`. -/
def activeAt (n : Nat) : Nat := min n (U64.max - 1)

/-- Whether an `Owed` entry is an ARP reply matching `o : Station.Owed`. -/
structure ArpOwedRel (mac : _root_.Link.Bytes) (a : ArpOut) (o : _root_.Link.Station.Owed) : Prop where
  operation : a.operation = 2#u16
  st_hrd : o.st.hrd = 1
  st_hw : o.st.hw = mac
  reply_to_hw : o.reply.toHw = a.target_link.val.map _root_.Link.ofWire
  reply_packet : o.reply.packet =
    { hrd := 1, pro := 0x0800, op := 2, sha := mac, spa := bytes4 a.sender,
      tha := a.target_link.val.map _root_.Link.ofWire, tpa := bytes4 a.target }
  request_wf : _root_.Link.Arp.WellFormed o.request
  receive_eq : _root_.Link.Arp.receive o.st o.chk o.before o.request = (o.after, some o.reply)

/-- Whether the target of a solicited NA is an anycast address in `own`. -/
abbrev ndNaAnycastOf (own : List _root_.Link.Nd.Host.OwnAddress) (sol : _root_.Link.Calls.Solicited) : Bool :=
  own.any fun o => o.address == sol.target && o.anycast

/-- The RFC 4861 NA reply for `sol` from `mac` given `own`. -/
abbrev ndNaReplyOf (own : List _root_.Link.Nd.Host.OwnAddress) (mac : Std.Array U8 6#usize)
    (sol : _root_.Link.Calls.Solicited) : _root_.Link.Nd.Host.Reply :=
  _root_.Link.Nd.Host.naReply false (macOf mac) sol.ip.src sol.ip.dst sol.target
    (ndNaAnycastOf own sol) false true

/-- Whether the target of a solicited NA is an anycast address in `q`. -/
abbrev ndNaAnycast (q : _root_.Link.Calls.State) (sol : _root_.Link.Calls.Solicited) : Bool :=
  ndNaAnycastOf q.nd.own sol

/-- The RFC 4861 NA reply for `sol` from `mac` in state `q`. -/
abbrev ndNaReply (q : _root_.Link.Calls.State) (mac : Std.Array U8 6#usize)
    (sol : _root_.Link.Calls.Solicited) : _root_.Link.Nd.Host.Reply :=
  ndNaReplyOf q.nd.own mac sol

/-- Fields of `NdNaRel`, parameterized only by the state components it reads so
updates to unrelated fields of `q` preserve it definitionally. -/
structure NdNaRelFields (clock : Nat) (own : List _root_.Link.Nd.Host.OwnAddress)
    (cache : _root_.Link.Nd.Ip6 → Option _root_.Link.Nd.Host.Entry)
    (mac : Std.Array U8 6#usize) (out : ndwire.NdOut) (sol : _root_.Link.Calls.Solicited) : Prop where
  received_le : sol.received ≤ clock
  header_source : ∃ target : U128, ip6Of target = sol.target ∧
    out.header = .NeighborAdvertisement (ndNaReplyOf own mac sol).router
      (ndNaReplyOf own mac sol).solicited (ndNaReplyOf own mac sol).override target ∧
    out.source = target
  destination_eq : ip6Of out.destination = (ndNaReplyOf own mac sol).destination
  option_eq : out.option = if (ndNaReplyOf own mac sol).tlla.isSome then .Target else .Nothing
  reply_link_ok :
    if _root_.Link.Nd.isMulticast (ndNaReplyOf own mac sol).destination then
      macOf out.to = _root_.Link.Nd.multicastMac (ndNaReplyOf own mac sol).destination ∧
      sol.replyMac = none
    else
      sol.replyMac = some (macOf out.to)
  cache_agree :
    _root_.Link.Nd.isMulticast (ip6Of out.destination) = false →
    ∀ en link, cache (ip6Of out.destination) = some en → en.reach ≠ .incomplete →
      en.linkAddr = some link → macOf out.to = link
  anycast_at_ok : if ndNaAnycastOf own sol then ∃ t : U64, out.anycast_at = .At t ∧ t.val = sol.received
    else out.anycast_at = .Never
  target_assigned : (own.any fun o => o.address == sol.target && match o.status with
    | .assigned _ => true
    | .tentative _ => false) = true
  target_nonmcast : _root_.Link.Nd.isMulticast sol.target = false
  target_nonzero : _root_.Link.Nd.isUnspecified sol.target = false
  src_nonloopback : _root_.Link.Nd.isLoopback sol.ip.src = false
  src_nonmcast : _root_.Link.Nd.isMulticast sol.ip.src = false
  icmp_type : _root_.Link.byteAt sol.icmp 0 = _root_.Link.Nd.Kind.neighborSolicitation.type
  icmp_valid : _root_.Link.Nd.commonBroken .neighborSolicitation sol.ip sol.icmp = []
  icmp_target : _root_.Link.Nd.ip6At sol.icmp 8 = sol.target

/-- Whether an `Owed` entry is an ND NA matching `sol : Link.Calls.Solicited`. -/
abbrev NdNaRel (_c : _root_.Link.Calls.Config) (q : _root_.Link.Calls.State) (mac : Std.Array U8 6#usize)
    (out : ndwire.NdOut) (sol : _root_.Link.Calls.Solicited) : Prop :=
  NdNaRelFields q.arp.clock q.nd.own q.nd.cache mac out sol

/-- During a cache update, the queued advertisements for its destination may
still carry the previous link address. -/
abbrev NdNaRelPending (q : _root_.Link.Calls.State) (destination : _root_.Link.Nd.Ip6)
    (mac : Std.Array U8 6#usize) (out : ndwire.NdOut) (sol : _root_.Link.Calls.Solicited) : Prop :=
  NdNaRelFields q.arp.clock q.nd.own (fun a => if a = destination then none else q.nd.cache a) mac out sol

theorem NdNaRelFields.with_frame {clock clock' : Nat} {own own' : List _root_.Link.Nd.Host.OwnAddress}
    {cache cache' : _root_.Link.Nd.Ip6 → Option _root_.Link.Nd.Host.Entry}
    {mac : Std.Array U8 6#usize} {out : ndwire.NdOut} {sol : _root_.Link.Calls.Solicited}
    (h : NdNaRelFields clock own cache mac out sol)
    (time : clock' = clock) (addresses : own' = own) (neighbors : cache' = cache) :
    NdNaRelFields clock' own' cache' mac out sol := by
  subst clock' own' cache'
  exact h

theorem NdNaRelFields.with_cache {clock : Nat} {own : List _root_.Link.Nd.Host.OwnAddress}
    {before after : _root_.Link.Nd.Ip6 → Option _root_.Link.Nd.Host.Entry}
    {mac : Std.Array U8 6#usize} {out : ndwire.NdOut} {sol : _root_.Link.Calls.Solicited}
    (h : NdNaRelFields clock own before mac out sol)
    (keep : ∀ en link, after (ip6Of out.destination) = some en → en.reach ≠ .incomplete →
      en.linkAddr = some link →
      ∃ old, before (ip6Of out.destination) = some old ∧ old.reach ≠ .incomplete ∧ old.linkAddr = some link) :
    NdNaRelFields clock own after mac out sol := by
  refine { h with cache_agree := ?_ }
  intro unicast en link found reach macEq
  obtain ⟨old, previous, resolved, oldMac⟩ := keep en link found reach macEq
  exact h.cache_agree unicast old link previous resolved oldMac

theorem NdNaRelFields.repaired {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State}
    {mac : Std.Array U8 6#usize} {out : ndwire.NdOut} {sol : _root_.Link.Calls.Solicited}
    {destination : _root_.Link.Nd.Ip6}
    (h : NdNaRelPending q destination mac out sol)
    (repair : ip6Of out.destination = destination →
      _root_.Link.Nd.isMulticast (ip6Of out.destination) = false →
      ∀ en link, q.nd.cache destination = some en → en.reach ≠ .incomplete →
        en.linkAddr = some link → macOf out.to = link) :
    NdNaRel c q mac out sol := by
  refine { h with cache_agree := ?_ }
  intro unicast en link found reach macEq
  by_cases same : ip6Of out.destination = destination
  · exact repair same unicast en link (same ▸ found) reach macEq
  · exact h.cache_agree unicast en link (by simpa [same] using found) reach macEq

/-- Silent event predicate at time `t` (no below/above/up/down I/O). -/
structure LinkSilentAt (c : _root_.Link.Calls.Config) (t : Nat) (e : _root_.Link.Calls.Ev) : Prop where
  below_nil : (_root_.Link.Calls.rfc c).below e = []
  above_nil : (_root_.Link.Calls.rfc c).above e = []
  up_nil : (_root_.Link.Calls.rfc c).up e = []
  down_nil : (_root_.Link.Calls.rfc c).down e = []
  time_eq : (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some t

/-- A silent event at time `t` that is stamped `t`. -/
structure LinkSilentStamped (c : _root_.Link.Calls.Config) (t : Nat) (e : _root_.Link.Calls.Ev) : Prop where
  below_nil : (_root_.Link.Calls.rfc c).below e = []
  above_nil : (_root_.Link.Calls.rfc c).above e = []
  up_nil : (_root_.Link.Calls.rfc c).up e = []
  down_nil : (_root_.Link.Calls.rfc c).down e = []
  time_eq : (_root_.Link.Calls.rfc c).time e = some t

/-- A silent event with no time stamp. -/
structure LinkSilentUntimed (c : _root_.Link.Calls.Config) (e : _root_.Link.Calls.Ev) : Prop where
  below_nil : (_root_.Link.Calls.rfc c).below e = []
  above_nil : (_root_.Link.Calls.rfc c).above e = []
  up_nil : (_root_.Link.Calls.rfc c).up e = []
  down_nil : (_root_.Link.Calls.rfc c).down e = []
  time_eq : (_root_.Link.Calls.rfc c).time e = none

theorem LinkSilentStamped.silentAt {c : _root_.Link.Calls.Config} {t : Nat} {e : _root_.Link.Calls.Ev}
    (h : LinkSilentStamped c t e) : LinkSilentAt c t e :=
  { h with time_eq := Or.inr h.time_eq }

theorem LinkSilentUntimed.silentAt {c : _root_.Link.Calls.Config} {e : _root_.Link.Calls.Ev}
    (h : LinkSilentUntimed c e) (t : Nat) : LinkSilentAt c t e :=
  { h with time_eq := Or.inl h.time_eq }

/-- Fields of `RsFieldsKept`, parameterized only by the five RS fields it reads
so unrelated updates to `ArrayLink` preserve it definitionally. -/
structure RsFieldsKeptFields (sols : U8) (enAt rsDelay : U64) (lastRs : When) (solAt : U64)
    (sols' : U8) (enAt' rsDelay' : U64) (lastRs' : When) (solAt' : U64) : Prop where
  solicitations : sols' = sols
  enabled_at : enAt' = enAt
  rs_delay : rsDelay' = rsDelay
  last_rs : lastRs' = lastRs
  solicit_at : solAt' = solAt ∨ solAt' = core.num.U64.MAX

/-- Preservation of the five Router Solicitation fields needed by `SolicitAtInv`. -/
abbrev RsFieldsKept (s s' : ArrayLink) : Prop :=
  RsFieldsKeptFields s.nd.solicitations s.nd.enabled_at s.nd.rs_delay s.nd.last_rs s.nd.solicit_at
    s'.nd.solicitations s'.nd.enabled_at s'.nd.rs_delay s'.nd.last_rs s'.nd.solicit_at

/-- Number of active (`Incomplete`, `Delay`, or `Probe`) Neighbor Cache entries. -/
def activeCount (cache : List nd.Neighbour6) : Nat :=
  cache.countP fun n => n.address != 0#u128 && !n.failed && match n.entry.reach with
    | .Incomplete | .Delay | .Probe => true
    | _ => false

/-- What the `send6` step is taken from (`q1`), seen from the state `q` before `sending6`'s
pre-events, for the next hop `hop` at time `t`: the host variables and `ipv6Disabled`
are those of `q`; a cached next hop stays cached with its link address, and is
`INCOMPLETE` only if it was; and no `REACHABLE` next hop is older than ReachableTime (RFC 4861
section 7.3.3: its timer has run first). -/
def Sending6Pre (q q1 : _root_.Link.Calls.State) (hop : _root_.Link.Nd.Ip6) (t : Nat) : Prop :=
  q1.nd.vars = q.nd.vars ∧ q1.nd.ipv6Disabled = q.nd.ipv6Disabled ∧
  (∀ e, q.nd.cache hop = some e → ∃ e', q1.nd.cache hop = some e' ∧ e'.linkAddr = e.linkAddr ∧
    (e'.reach = .incomplete ↔ e.reach = .incomplete)) ∧
  (∀ e', q1.nd.cache hop = some e' → e'.reach = .reachable →
    t < q1.nd.since hop + q1.nd.vars.reachableTime)

/-- Extract ARP items from `owed` ring. -/
def owedArps (l : List Owed) : List ArpOut :=
  l.filterMap fun | .Arp a => some a | .Nd _ => none

/-- Extract ND items from `owed` ring. -/
def owedNds (l : List Owed) : List ndwire.NdOut :=
  l.filterMap fun | .Arp _ => none | .Nd m => some m

/-- Expected deadline for a Neighbor Cache entry. -/
def cacheDeadline (ndState : ArrayNd) (n : nd.Neighbour6) : Nat :=
  match n.entry.reach with
  | .Reachable => activeAt (n.since.val + ndState.reachable_ms.val)
  | .Delay => activeAt (n.since.val + 5000)
  | .Incomplete | .Probe =>
      match n.want_ns with
      | .Nothing => activeAt (n.since.val + ndState.retrans_ms.val)
      | _ => U64.max
  | .Stale => U64.max

/-- `RetransTimer` `retrans` after the last refused solicitation of `o` (zero
when none). -/
def ownRetryAt (o : nd.Own) (retrans : U64) : Nat :=
  match o.refused with
  | .Never => 0
  | .At t => t.val + retrans.val

/-- The deadline `discovery.dad_deadline` gives a tentative address. -/
def dadDeadlineVal (o : nd.Own) (retrans_ms : U64) : Nat :=
  match o.refused with
  | .At t => activeAt (t.val + retrans_ms.val)
  | .Never => if o.dad.sent.val = 0 then o.deadline.val else activeAt (o.last.val + retrans_ms.val)

/-- The later of two `When`s. -/
def whenMax : When → When → When
  | .Never, y => y
  | x, .Never => x
  | .At x, .At y => if x.val ≥ y.val then .At x else .At y

/-- A neighbor no cache place holds stays so after one place is set to an
entry that is not for it. -/
theorem uncached_set {c : List nd.Neighbour6} {a : _root_.Link.Nd.Ip6} {i : Nat}
    {n' : nd.Neighbour6} (h : ∀ n ∈ c, n.address ≠ 0#u128 → ip6Of n.address ≠ a)
    (hn' : n'.address ≠ 0#u128 → ip6Of n'.address ≠ a) :
    ∀ n ∈ c.set i n', n.address ≠ 0#u128 → ip6Of n.address ≠ a := by
  intro n hn hnz
  rcases List.mem_or_eq_of_mem_set hn with hm | rfl
  · exact h n hm hnz
  · exact hn' hnz

/-- An element of a list with place `i` set to `x` is `x` or an element of the
list with place `i` set to anything else. -/
theorem mem_set_swap {α : Type _} {c : List α} {i : Nat} {x y n : α} (h : n ∈ c.set i x) :
    n = x ∨ n ∈ c.set i y := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
  by_cases hij : i = j
  · subst hij; left; exact List.getElem_set_self ..
  · right
    have hj' : j < (c.set i y).length := by simpa using hj
    have e1 : (c.set i x)[j]'hj = c[j]'(by simpa using hj) := List.getElem_set_ne hij _
    have e2 : (c.set i y)[j]'hj' = c[j]'(by simpa using hj) := List.getElem_set_ne hij _
    rw [e1, ← e2]; exact List.getElem_mem hj'

theorem cacheTokens_set (rows : List nd.Neighbour6) (i : Nat) (written : nd.Neighbour6)
    (prior : ∀ row ∈ rows, row.address ≠ 0#u128 → row.failed = false →
      row.entry.reach = .Incomplete → row.resolution ≠ 0#u64)
    (kept : written.address ≠ 0#u128 → written.failed = false →
      written.entry.reach = .Incomplete → written.resolution ≠ 0#u64) :
    ∀ row ∈ rows.set i written, row.address ≠ 0#u128 → row.failed = false →
      row.entry.reach = .Incomplete → row.resolution ≠ 0#u64 := by
  intro row member
  rcases List.mem_or_eq_of_mem_set member with unchanged | rfl
  · exact prior row unchanged
  · exact kept

/-- In a cache whose places hold distinct neighbors, the neighbor of place `p`
is held by no place once `p` is set to an entry that is not for it. -/
theorem uncached_of_replaced {c : List nd.Neighbour6} {p : Nat} {nb0 n' : nd.Neighbour6}
    (hlen : c.length = 8) (hget : c[p]? = some nb0) (hnz0 : nb0.address ≠ 0#u128)
    (hnodup : ∀ i j, i < 8 → j < 8 → i ≠ j → ∀ n1 n2, c[i]? = some n1 → c[j]? = some n2 →
      n1.address ≠ 0#u128 → n2.address ≠ 0#u128 → n1.address ≠ n2.address)
    (hn' : n'.address ≠ 0#u128 → ip6Of n'.address ≠ ip6Of nb0.address) :
    ∀ n ∈ c.set p n', n.address ≠ 0#u128 → ip6Of n.address ≠ ip6Of nb0.address := by
  intro n hn hnz
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
  have hj8 : j < 8 := by rw [List.length_set, hlen] at hj; exact hj
  obtain ⟨hp, -⟩ := List.getElem?_eq_some_iff.mp hget
  by_cases hjp : j = p
  · subst hjp; rw [List.getElem_set_self] at hnz ⊢; exact hn' hnz
  · rw [List.getElem_set_ne (Ne.symm hjp)] at hnz ⊢
    intro e
    exact hnodup j p hj8 (hlen ▸ hp) hjp _ _ (List.getElem?_eq_getElem (by rw [hlen]; exact hj8)) hget hnz hnz0
      (ip6Of_inj e)

/-- Expected earliest ND due time for `s`. -/
def dueBound (s : ArrayLink) : Prop :=
  s.due.val ≤ s.nd.solicit_at.val ∧
  (∀ i < s.nd.own_len.val, ∀ o, s.nd.own.val[i]? = some o → o.state = .Tentative →
    s.due.val ≤ o.deadline.val) ∧
  (∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 →
    s.due.val ≤ n.deadline.val ∧
    (n.want_ns ≠ .Nothing →
      s.due.val ≤ activeAt (whenReady n.ns_spaced_from s.nd.retrans_ms.val))) ∧
  (∀ r ∈ s.nd.routers.val, r.address ≠ 0#u128 → s.due.val ≤ r.until.val)

/-! ## The full state invariant `StateInv` -/

/-- Facts about the latest current-round ARP failure attempt for `row`,
parameterized only by the fields it reads so unrelated updates keep it
definitionally equal. -/
structure ArpFailureAttemptBody (askedLog : List (_root_.Link.Bytes × Nat))
    (failed4 : List (_root_.Link.Bytes × Nat)) (address : U32) (rowAsked : When) (sent : U8)
    (last : U64) : Prop where
  asked : rowAsked = .At last
  last_attempt : ((askedLog.filter fun (entry : _root_.Link.Bytes × Nat) =>
    decide (entry.1 = bytes4 address ∧
      ((failed4.find? fun e => e.1 == bytes4 address).map Prod.snd).getD 0 ≤ entry.2)).map Prod.snd).getLast? =
    some last.val
  sent_le : sent.val ≤ ((askedLog.filter fun (entry : _root_.Link.Bytes × Nat) =>
    decide (entry.1 = bytes4 address ∧
      ((failed4.find? fun e => e.1 == bytes4 address).map Prod.snd).getD 0 ≤ entry.2)).map Prod.snd).length
  expiry_le : ∀ expiry, (bytes4 address, expiry) ∈ failed4 → expiry ≤ last.val

/-- The recorded current-round attempts cover the native counter and end at
the time stored in the row. An observed previous cooldown predates that attempt. -/
def ArpFailureAttemptHistory (q : _root_.Link.Calls.State) (row : Neighbour) : Prop :=
  ∃ last : U64, ArpFailureAttemptBody q.arp.unanswered q.failed4 row.address row.asked row.sent last

/-- The model records each cache row's failure deadline while it is live.
Elapsed deadlines need no physical row once the native timer removes it. -/
def NdCooldownInv (cache : List nd.Neighbour6) (clock : Nat) (model : _root_.Link.Calls.NdState) : Prop :=
  ∀ (address : U128), address ≠ 0#u128 → ∀ deadline : Nat, clock < deadline →
    (model.failedUntil (ip6Of address) = some deadline ↔
      ∃ row ∈ cache, row.address = address ∧ row.failed = true ∧ row.deadline.val = deadline)

theorem NdCooldownInv.later {cache : List nd.Neighbour6} {before after : Nat}
    {model : _root_.Link.Calls.NdState} (h : NdCooldownInv cache before model)
    (hle : before ≤ after) : NdCooldownInv cache after model :=
  fun address valid deadline fresh => h address valid deadline (Nat.lt_of_le_of_lt hle fresh)

/-- Updating one native row changes the logical deadline only for the selected
address. A cache victim with a different address has no live failure to lose. -/
theorem NdCooldownInv.update {cache : List nd.Neighbour6} {clock : Nat}
    {model before : _root_.Link.Calls.NdState} {slot : Nat} {old next : nd.Neighbour6}
    {key : U128} {expiry : Option Nat} (inv : NdCooldownInv cache clock before)
    (hslot : cache[slot]? = some old)
    (hselect : ∀ i row, cache[i]? = some row → row.address = key → i = slot)
    (hkeepOld : old.address ≠ 0#u128 → old.address ≠ key → old.failed = true → old.deadline.val ≤ clock)
    (hkeepNew : next.address ≠ 0#u128 → next.address ≠ key → next.failed = true → next.deadline.val ≤ clock)
    (hmodel : ∀ a : U128, model.failedUntil (ip6Of a) =
      if a = key then expiry else before.failedUntil (ip6Of a))
    (hkey : ∀ d, clock < d →
      (expiry = some d ↔ next.address = key ∧ next.failed = true ∧ next.deadline.val = d)) :
    NdCooldownInv (cache.set slot next) clock model := by
  obtain ⟨hbound, hold⟩ := List.getElem?_eq_some_iff.mp hslot
  intro address valid deadline hclock
  rw [hmodel]
  by_cases haddress : address = key
  · subst address
    rw [ite_eq_left rfl, hkey deadline hclock]
    constructor
    · exact fun h => ⟨next, List.mem_set hbound next, h⟩
    · rintro ⟨row, hrow, hrAddress, hrFailed, hrDeadline⟩
      obtain ⟨i, hi, hread⟩ := List.getElem_of_mem hrow
      by_cases hsame : i = slot
      · subst i
        rw [List.getElem_set_self] at hread
        subst row
        exact ⟨hrAddress, hrFailed, hrDeadline⟩
      · have hiOld : i < cache.length := by simpa using hi
        rw [List.getElem_set_ne (Ne.symm hsame)] at hread
        exact (hsame (hselect i row (List.getElem?_eq_some_iff.mpr ⟨hiOld, hread⟩) hrAddress)).elim
  · rw [ite_eq_right haddress, inv address valid deadline hclock]
    constructor
    · rintro ⟨row, hrow, hrAddress, hrFailed, hrDeadline⟩
      obtain ⟨i, hi, hread⟩ := List.getElem_of_mem hrow
      have hne : i ≠ slot := by
        intro hiSlot
        subst i
        rw [hold] at hread
        subst row
        have hle := hkeepOld (hrAddress ▸ valid) (fun heq => haddress (hrAddress.symm.trans heq)) hrFailed
        omega
      have hiNew : i < (cache.set slot next).length := by simpa using hi
      have hmem := List.getElem_mem (l := cache.set slot next) (n := i) hiNew
      rw [List.getElem_set_ne (Ne.symm hne), hread] at hmem
      exact ⟨row, hmem, hrAddress, hrFailed, hrDeadline⟩
    · rintro ⟨row, hrow, hrAddress, hrFailed, hrDeadline⟩
      obtain ⟨i, hi, hread⟩ := List.getElem_of_mem hrow
      by_cases hsame : i = slot
      · subst i
        rw [List.getElem_set_self] at hread
        subst row
        have hle := hkeepNew (hrAddress ▸ valid) (fun heq => haddress (hrAddress.symm.trans heq)) hrFailed
        omega
      · have hiOld : i < cache.length := by simpa using hi
        have hmem := List.getElem_mem (l := cache) (n := i) hiOld
        rw [List.getElem_set_ne (Ne.symm hsame)] at hread
        rw [hread] at hmem
        exact ⟨row, hmem, hrAddress, hrFailed, hrDeadline⟩

/-- A physical write preserves the deadline view when neither the old nor
new row has a live failure. This includes removal at the expiry time. -/
theorem NdCooldownInv.writeWithoutFailure {cache : List nd.Neighbour6} {clock : Nat}
    {model before : _root_.Link.Calls.NdState} {slot : Nat} {old next : nd.Neighbour6}
    (inv : NdCooldownInv cache clock before) (hslot : cache[slot]? = some old)
    (hOld : old.address ≠ 0#u128 → old.failed = true → old.deadline.val ≤ clock)
    (hNew : next.address ≠ 0#u128 → next.failed = true → next.deadline.val ≤ clock)
    (hmodel : model.failedUntil = before.failedUntil) :
    NdCooldownInv (cache.set slot next) clock model := by
  obtain ⟨_, hold⟩ := List.getElem?_eq_some_iff.mp hslot
  intro address valid deadline hclock
  rw [hmodel, inv address valid deadline hclock]
  constructor
  · rintro ⟨row, hrow, ha, hf, hd⟩
    obtain ⟨i, hi, hread⟩ := List.getElem_of_mem hrow
    have hne : i ≠ slot := by
      intro eq
      subst i
      rw [hold] at hread
      subst row
      have := hOld (ha ▸ valid) hf
      omega
    have hiNew : i < (cache.set slot next).length := by simpa using hi
    have member := List.getElem_mem (l := cache.set slot next) (n := i) hiNew
    rw [List.getElem_set_ne (Ne.symm hne), hread] at member
    exact ⟨row, member, ha, hf, hd⟩
  · rintro ⟨row, member, ha, hf, hd⟩
    rcases List.mem_or_eq_of_mem_set member with hOldMember | heq
    · exact ⟨row, hOldMember, ha, hf, hd⟩
    · subst row
      have := hNew (ha ▸ valid) hf
      omega

/-- A receive can clear a previously recorded deadline even if the native
cache had already removed that row. -/
theorem NdCooldownInv.clearWithoutFailure {cache : List nd.Neighbour6} {clock : Nat}
    {model before : _root_.Link.Calls.NdState} {key : U128}
    (inv : NdCooldownInv cache clock before)
    (hAbsent : ∀ row ∈ cache, row.address ≠ 0#u128 → row.address = key → row.failed = true → row.deadline.val ≤ clock)
    (hmodel : ∀ a : U128, model.failedUntil (ip6Of a) =
      if a = key then none else before.failedUntil (ip6Of a)) :
    NdCooldownInv cache clock model := by
  intro address valid deadline hclock
  rw [hmodel]
  by_cases hs : address = key
  · subst address
    rw [ite_eq_left rfl]
    constructor
    · intro impossible; cases impossible
    · rintro ⟨row, member, address, failed, time⟩
      have := hAbsent row member (address ▸ valid) address failed
      omega
  · rw [ite_eq_right hs]
    exact inv address valid deadline hclock

/-- What `StateInv` says of one live Neighbor Cache row `n`, by name. It
takes only the values it reads (the clock `now`, the row's expected
`deadline`, and the RFC record's `since` and `sent` at its address), so a
step that keeps those keeps it. -/
structure CacheFields (now deadline since sent : Nat) (n : nd.Neighbour6) : Prop where
  since_eq : n.failed = false → n.since.val = since
  since_le : n.since.val ≤ now
  sent_eq : n.failed = false → n.sent.val = sent
  sent_le : n.sent.val ≤ 3
  unicast_resolved : n.want_ns = .Unicast → n.entry.reach ≠ .Incomplete
  multicast_incomplete : n.want_ns = .Multicast → n.entry.reach = .Incomplete
  want_ns_sent : n.want_ns ≠ .Nothing → n.sent.val < 3 ∧ (n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe)
  not_loopback : (n.entry.reach = .Incomplete ∨ n.entry.reach = .Delay ∨ n.entry.reach = .Probe) → n.address ≠ 1#u128
  deadline_eq : n.failed = false → n.deadline.val = deadline
  spaced_le : ∀ t : U64, n.ns_spaced_from = .At t → t.val ≤ now

/-- What `StateInv` says of the Duplicate Address Detection of one
tentative own address `o`, by name. It takes only the values it reads (the
clock `now`, `RetransTimer` `retrans`, and the RFC record's `started` and
`dadTimes` at the address). -/
structure OwnDadFacts (now : Nat) (retrans : U64) (started : Nat) (times : List Nat) (o : nd.Own) : Prop where
  sent_le : o.dad.sent.val ≤ 1
  started_le : started ≤ now
  unsent : o.dad.sent.val = 0 → times = [] ∧
    o.deadline.val = activeAt (max started (ownRetryAt o retrans))
  sent_once : o.dad.sent.val = 1 →
    times = [o.last.val] ∧
    o.last.val ≤ now ∧
    o.deadline.val = activeAt (o.last.val + retrans.val)

/-- What `StateInv` says of a held ARP row `n`: its pair is in RFC 826's
table `table`, merged or added at `t`; the row's timeout is `t` plus the keep
time `keep` (saturated), and its update time, where the one-second lock
starts (call 7), is `t`. -/
structure HeldEntry (keep : U64) (table : List (_root_.Link.Arp.Entry × Nat)) (n : Neighbour)
    (t : Nat) : Prop where
  mem : (⟨0x0800, bytes4 n.address, n.link.val.map _root_.Link.ofWire⟩, t) ∈ table
  until_eq : n.until.val = min U64.max (t + keep.val)
  updated_eq : n.updated.val = t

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
    ¬ n.Overdue c 0 := by
  rintro ⟨-, ⟨_, _, _, ⟨-, h, -⟩ | ⟨-, h⟩⟩ | ⟨_, _, _, ⟨-, h⟩ | ⟨-, -, -, h⟩⟩ |
    ⟨_, _, _, h, -⟩ | ⟨_, _, -, -, h, -⟩ | ⟨_, _, _, h⟩⟩ <;> omega

/-- `Overdue` at `t` reads the deferrals only at `t - 1`: a state whose
deferrals and missed flag changed, and whose deferral at `t - 1` did not,
has the same deadlines overdue at `t`. -/
theorem overdue_with_deferrals (c : _root_.Link.Calls.Config) (n : _root_.Link.Calls.NdState)
    (d : Nat → Option Bool) (m : Bool) (t : Nat) (hd : d (t - 1) = n.deferrals (t - 1)) :
    ({ n with deferrals := d, missedDeadline := m } : _root_.Link.Calls.NdState).Overdue c t ↔
      n.Overdue c t := by
  unfold _root_.Link.Calls.NdState.Overdue _root_.Link.Calls.NdState.Moved
    _root_.Link.Calls.NdState.test _root_.Link.Calls.NdState.dadRetryAt
  dsimp only
  rw [hd]

/-- The deferral step at `t` changes no deadline overdue at `t`. -/
theorem overdue_withDeferral (c : _root_.Link.Calls.Config) (n : _root_.Link.Calls.NdState)
    (t : Nat) (src m : Bool) :
    ({ n.withDeferral t src with missedDeadline := m } : _root_.Link.Calls.NdState).Overdue c t ↔
      n.Overdue c t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact ⟨fun h => absurd h (not_overdue_zero c _), fun h => absurd h (not_overdue_zero c _)⟩
  · exact overdue_with_deferrals c n _ m t
      (by simp [_root_.Link.Calls.NdState.withDeferral, show t - 1 ≠ t by omega])

/-- Complete state invariant relating `s : ArrayLink` and `q : Link.Calls.State`. -/
structure StateInv (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) : Prop where
  -- 1. Static configuration
  medium : s.medium = .Ethernet
  receive_limit_eq : s.receive_limit = core.num.Usize.MAX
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
  upward_notices_le : s.upward_notices.val ≤ 16
  maxResolutionOwedUp_eq : c.resolutionOwedUp = some 32
  supportsLifetimes_eq : c.supportsLifetimes = false
  answerOnlyKnownNs_eq : c.answerOnlyKnownNs = true
  allowClaimEviction_eq : c.allowClaimEviction = true
  -- 2. Clock
  clock_eq : q.arp.clock = s.now.val
  -- 3. IPv4 addresses
  addrs4_len : s.addresses_len.val ≤ 4
  addrs4_nodup : (s.addresses.val.take s.addresses_len.val).Nodup
  addrs4_eq : q.addrs4 =
    (s.addresses.val.take s.addresses_len.val).map (fun a => (0x0800, bytes4 a))
  -- 4. ARP cache & spacing
  nb_nodup : ∀ i j, i < 8 → j < 8 → i ≠ j →
    ∀ n1 n2, s.neighbours.val[i]? = some n1 → s.neighbours.val[j]? = some n2 →
      n1.kept ≠ .Empty → n2.kept ≠ .Empty → n1.address ≠ n2.address
  nb_resolved_in_table : ∀ n ∈ s.neighbours.val, n.kept = .Resolved → s.now.val < n.until.val →
    ∃ t, HeldEntry s.keep_ms q.arp.table n t
  table_pro : ∀ ea ∈ q.arp.table, ea.1.pro = 0x0800 ∧ ea.1.spa.length = 4 ∧ ea.1.sha.length = 6 ∧
    ea.2 ≤ s.now.val
  table_nodup : (q.arp.table.map (fun ea => ea.1.spa)).Nodup
  asked_bound : ∀ p ∈ q.arp.asked,
    (∃ n ∈ s.neighbours.val, n.kept ≠ .Empty ∧ bytes4 n.address = p.1 ∧
      ∃ a : U64, n.asked = .At a ∧ p.2 ≤ a.val) ∨
    p.2 + 1000 ≤ s.now.val
  asked_spacing : ∀ target, _root_.Link.Arp.RequestSpacing ((q.arp.asked.filter (·.1 = target)).map (·.2))
  nb_asked_le : ∀ n ∈ s.neighbours.val, ∀ a : U64, n.asked = .At a → a.val ≤ s.now.val
  arp_due_bound : s.addresses_len.val > 0 →
    ∀ n ∈ s.neighbours.val, n.kept = .Unresolved → n.want = .Yes →
      s.arp_due.val ≤ activeAt (whenReady n.asked 1000)
  nb_want_unicast : ∀ n ∈ s.neighbours.val, n.kept = .Unresolved → n.want = .Yes →
    n.address ≠ core.num.U32.MAX ∧ n.address.val / 2 ^ 28 ≠ 14
  nb_arp_unresolved_wanted : ∀ row ∈ s.neighbours.val, row.kept = .Unresolved → row.want = .Yes
  nb_arp_attempts : ∀ row ∈ s.neighbours.val, row.kept = .Unresolved →
    row.sent.val ≤ 3 ∧ (0 < row.sent.val → row.want = .Yes ∧ ArpFailureAttemptHistory q row)
  nb_arp_waiting : ∀ row ∈ s.neighbours.val, row.kept = .Unresolved →
    (∀ expiry, (bytes4 row.address, expiry) ∈ q.failed4 → expiry ≤ s.now.val) ∧
    (0 < row.sent.val → ∀ entry ∈ q.arp.table, entry.1.spa = bytes4 row.address →
      entry.2 + s.keep_ms.val ≤ s.now.val)
  nb_arp_cooldown : ∀ (address : U32) (expiry : Nat), s.now.val < expiry →
    ((bytes4 address, expiry) ∈ q.failed4 ↔
      ∃ row ∈ s.neighbours.val, row.kept = .Empty ∧ row.address = address ∧ row.until.val = expiry)
  nb_used_bound : s.neighbours_used.val ≤ 8 ∧
    ∀ j, s.neighbours_used.val ≤ j → j < 8 → ∀ n, s.neighbours.val[j]? = some n →
      n.kept = .Empty ∧ n.until = 0#u64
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
  /-- From the time before the link's on, the RFC state's "later"s are at
  the times of the last two the link keeps. -/
  deferrals_rel : ∀ t : Nat, s.now.val ≤ t + 1 →
    ((q.nd.deferrals t).isSome =
      (LinkEffect.whenAt s.last_deferral t || LinkEffect.whenAt s.prior_deferral t))
  /-- After the layer below answered "later" at the link's time, every
  anycast advertisement owed is inside its window or was moved by a "later"
  at the time before: `prepare` expired the rest before it offered the frame
  the layer below deferred, and one owed since is newer. -/
  deferred_now_fresh : s.last_deferral = .At s.now →
    ∀ out ∈ owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8),
      ∀ t0 : U64, out.anycast_at = .At t0 →
        s.now.val < t0.val + 1001 ∨ LinkEffect.deferredBefore s s.now = true
  owed_arp_rel : List.Forall₂ (ArpOwedRel (s.address.val.map _root_.Link.ofWire))
    (owedArps (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) q.arp.owed
  owed_nd_rel : ∃ dropped live,
    q.nd.owedNa.Perm (dropped ++ live) ∧
    (∀ x ∈ dropped, q.nd.missedDeadline = true ∨
      ((q.nd.own.any fun o => o.address == x.target && o.anycast) = true ∧
        (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
          (q.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
        x.received + 1000 < s.now.val ∧
          ∀ t, s.now.val ≤ t + 1 → q.nd.deferrals t = none)) ∧
    List.Forall₂ (NdNaRel c q s.address)
      (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) live
  -- 6. Owed-up ring
  owed_up_start_lt : s.owed_up_start.val < 32
  owed_up_len_le : s.owed_up_len.val ≤ 32
  owed_up_eq : q.nd.owedUp =
    (ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val 32).map readOwedUp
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
  resolution_serial_eq : q.nd.resolutionSerial = s.resolution_serial.val
  resolution_serial_nonzero : s.resolution_serial ≠ 0#u64
  cache_tokens : ∀ row ∈ s.nd.cache.val, row.address ≠ 0#u128 → row.failed = false →
    row.entry.reach = .Incomplete → row.resolution ≠ 0#u64
  active_count_le : activeCount s.nd.cache.val ≤ 8
  cache_nodup : ∀ i j, i < 8 → j < 8 → i ≠ j →
    ∀ n1 n2, s.nd.cache.val[i]? = some n1 → s.nd.cache.val[j]? = some n2 →
      n1.address ≠ 0#u128 → n2.address ≠ 0#u128 → n1.address ≠ n2.address
  cache_nonmcast : ∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 → n.address.val / 2 ^ 120 ≠ 0xff
  cache_eq : ∀ a : _root_.Link.Nd.Ip6,
    q.nd.cache a =
      (s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a))).bind
        (fun n => if n.failed then none else some (readEntry n.entry))
  cache_fields : ∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 →
    CacheFields s.now.val (cacheDeadline s.nd n) (q.nd.since (ip6Of n.address)) (q.nd.sent (ip6Of n.address)) n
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
  spaced from: its entry's `ns_spaced_from` while it has one, else `ns_unheld`
  (where a new entry for `a` starts). -/
  nsTimes_bound : ∀ a t, t ∈ q.nd.nsTimes a →
    (∃ n ∈ s.nd.cache.val, n.address ≠ 0#u128 ∧ ip6Of n.address = a ∧
      ∃ l : U64, n.ns_spaced_from = .At l ∧ t ≤ l.val) ∨
    ((∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 → ip6Of n.address ≠ a) ∧
      ∃ u : U64, s.nd.ns_unheld = .At u ∧ t ≤ u.val)
  ns_unheld_le : ∀ u : U64, s.nd.ns_unheld = .At u → u.val ≤ s.now.val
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
  rs_last : (s.nd.solicitations = 0#u8 → s.nd.last_rs = .Never) ∧
    (s.nd.solicitations ≠ 0#u8 → ∃ l : U64, s.nd.last_rs = .At l ∧ l.val ≤ s.now.val ∧
      ∀ t ∈ q.nd.rs, t ≤ l.val)
  rs_solicit_at : s.nd.solicit_at ≠ core.num.U64.MAX →
    s.nd.enabled = .Yes ∧
    _root_.Link.Nd.Host.RsTimes s.nd.enabled_at.val q.nd.rs q.nd.ras ∧
    (∀ a ∈ q.nd.ras, a < s.nd.enabled_at.val + s.nd.rs_delay.val) ∧
    (∀ a ∈ q.nd.ras, ∀ t ∈ q.nd.rs, ¬ t ≤ a)
  -- 13. Due lower bound
  due_bound : dueBound s
  -- 14. Neighbor Discovery's random and DAD nonce streams are well-formed ChaCha20 streams
  random : LinkEffect.Nd.StreamOk s.nd.random
  nonces : LinkEffect.Nd.StreamOk s.nd.nonces

/-- The raw cache and RFC state agree about a live IPv6 failure cooldown. -/
theorem StateInv.nd_coolingDown_iff {c : _root_.Link.Calls.Config} {s : ArrayLink}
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
theorem StateInv.arp_coolingDown_iff {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (address : U32) :
    q.ArpCoolingDown (bytes4 address) ↔ ∃ row ∈ s.neighbours.val,
      row.kept = .Empty ∧ row.address = address ∧ s.now.val < row.until.val := by
  constructor
  · rintro ⟨expiry, prior, active⟩
    rw [inv.clock_eq] at active
    obtain ⟨row, member, empty, same, time⟩ := (inv.nb_arp_cooldown address expiry active).mp prior
    exact ⟨row, member, empty, same, by rwa [time]⟩
  · rintro ⟨row, member, empty, same, active⟩
    exact ⟨row.until.val, (inv.nb_arp_cooldown address _ active).mpr ⟨row, member, empty, same, rfl⟩,
      by simpa only [inv.clock_eq] using active⟩

theorem StateInv.owed_cache_agree {c : _root_.Link.Calls.Config} {s : ArrayLink}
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

/-- Replacing a row that carries no live cooldown preserves the failure lookup
when the replacement itself carries no live cooldown. -/
theorem StateInv.arp_cooldown_set {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (index : Nat) (replacement : Neighbour)
    (oldNoCooldown : ∀ row, s.neighbours.val[index]? = some row → row.kept = .Empty →
      row.until.val ≤ s.now.val)
    (newNoCooldown : replacement.kept = .Empty → replacement.until.val ≤ s.now.val)
    (address : U32) (expiry : Nat) (active : s.now.val < expiry) :
    (bytes4 address, expiry) ∈ q.failed4 ↔
      ∃ row ∈ s.neighbours.val.set index replacement,
        row.kept = .Empty ∧ row.address = address ∧ row.until.val = expiry := by
  constructor
  · intro recorded
    obtain ⟨row, member, empty, same, date⟩ := (inv.nb_arp_cooldown address expiry active).mp recorded
    obtain ⟨j, inside, found⟩ := List.getElem_of_mem member
    have read : s.neighbours.val[j]? = some row := List.getElem?_eq_some_iff.mpr ⟨inside, found⟩
    have other : j ≠ index := by
      intro sameIndex
      subst j
      have stale := oldNoCooldown row read empty
      omega
    have stillThere : (s.neighbours.val.set index replacement)[j]? = some row := by
      rwa [List.getElem?_set_ne (Ne.symm other)]
    exact ⟨row, List.mem_of_getElem? stillThere, empty, same, date⟩
  · rintro ⟨row, member, empty, same, date⟩
    rcases List.mem_or_eq_of_mem_set member with old | rfl
    · exact (inv.nb_arp_cooldown address expiry active).mpr ⟨row, old, empty, same, date⟩
    · have stale := newNoCooldown empty
      omega

/-- Two different places of the interface's addresses hold different
addresses. -/
theorem StateInv.own_addr_ne {c : _root_.Link.Calls.Config} {s : ArrayLink}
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
theorem StateInv.own_deadline {c : _root_.Link.Calls.Config} {s : ArrayLink}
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
theorem StateInv.dadRetryAt_eq {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) {i : Nat} (hi : i < s.nd.own_len.val)
    {o : nd.Own} (ho : s.nd.own.val[i]? = some o) (ht : o.state = .Tentative) :
    q.nd.dadRetryAt (ip6Of o.address) = ownRetryAt o s.nd.retrans_ms := by
  have hr := (inv.own_refused_inv i hi o ho ht).1
  have hrt : q.nd.vars.retransTimer = s.nd.retrans_ms.val := by rw [inv.vars_eq]
  unfold _root_.Link.Calls.NdState.dadRetryAt ownRetryAt
  rw [hr]
  cases o.refused <;> simp [hrt]

/-- The layer relation `Rel` for `MeetsRfc`. -/
def LinkRel (c : _root_.Link.Calls.Config) (s : ArrayLink) (l : List _root_.Link.Calls.Ev)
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
