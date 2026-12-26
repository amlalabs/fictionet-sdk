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

theorem activeAt_le (n : Nat) : activeAt n ≤ n := Nat.min_le_left _ _

theorem activeAt_mono {a b : Nat} (le : a ≤ b) : activeAt a ≤ activeAt b := by
  unfold activeAt
  omega

/-- When the lookup of the row `n` next has something to do: a second after its last request, and once
its three requests are sent not before the failure its place remembers is over. -/
def arpRetryAt (n : Neighbour) : Nat :=
  if n.sent.val = 3 then max (whenReady n.asked 1000) n.failed.until.val else whenReady n.asked 1000

theorem whenReady_le_arpRetryAt (n : Neighbour) : whenReady n.asked 1000 ≤ arpRetryAt n := by
  unfold arpRetryAt
  split <;> omega

theorem arpRetryAt_of_unspent {n : Neighbour} (unspent : n.sent.val ≠ 3) : arpRetryAt n = whenReady n.asked 1000 :=
  ite_eq_right unspent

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

/-- An own address the host may send from. -/
def isAssigned (o : nd.Own) : Bool :=
  match o.state with
  | .Assigned => true
  | _ => false

/-- What `Nd::assigned_source` answers of the own addresses `owned`: the first
assigned one, or zero when none is. -/
def sourceIn (owned : List nd.Own) : U128 :=
  ((owned.find? isAssigned).map nd.Own.address).getD 0#u128

/-- The host has no source for a solicitation yet, and an own address is under
test: a solicitation waits for the test. -/
def awaitsTest (n : ArrayNd) : Prop :=
  sourceIn (n.own.val.take n.own_len.val) = 0#u128 ∧ ∃ o ∈ n.own.val.take n.own_len.val, o.state = .Tentative

open Classical in
/-- The timer of a solicitation spaced from `spaced`: none while it waits for
the test of an own address. -/
noncomputable def nsDueAt (n : ArrayNd) (spaced : When) : Nat :=
  if awaitsTest n then U64.max else activeAt (whenReady spaced n.retrans_ms.val)

/-- The timer reads the own addresses and `RetransTimer` alone. -/
theorem nsDueAt_congr {n n' : ArrayNd} (own : n'.own = n.own) (len : n'.own_len = n.own_len)
    (retrans : n'.retrans_ms = n.retrans_ms) (spaced : When) : nsDueAt n' spaced = nsDueAt n spaced := by
  unfold nsDueAt awaitsTest
  rw [own, len, retrans]

/-- A solicitation that waits for no test has the timer of its spacing. -/
theorem nsDueAt_sends {n : ArrayNd} (sends : ¬ awaitsTest n) (spaced : When) :
    nsDueAt n spaced = activeAt (whenReady spaced n.retrans_ms.val) := ite_eq_right sends

theorem activeAt_le_nsDueAt (n : ArrayNd) (spaced : When) :
    activeAt (whenReady spaced n.retrans_ms.val) ≤ nsDueAt n spaced := by
  unfold nsDueAt activeAt
  split <;> omega

/-- Expected earliest ND due time for `s`. -/
def dueBound (s : ArrayLink) : Prop :=
  s.due.val ≤ s.nd.solicit_at.val ∧
  (∀ i < s.nd.own_len.val, ∀ o, s.nd.own.val[i]? = some o → o.state = .Tentative →
    s.due.val ≤ o.deadline.val) ∧
  (∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 →
    s.due.val ≤ n.deadline.val ∧
    (n.want_ns ≠ .Nothing →
      s.due.val ≤ nsDueAt s.nd n.ns_spaced_from)) ∧
  (∀ r ∈ s.nd.routers.val, r.address ≠ 0#u128 → s.due.val ≤ r.until.val)

/-! ## The full state invariant `StateInv` -/

/-- The requests for `hop` since its last failure on record. -/
def arpAttempts (unanswered failed4 : List (_root_.Link.Bytes × Nat)) (hop : _root_.Link.Bytes) :
    List (_root_.Link.Bytes × Nat) :=
  unanswered.filter fun x => decide (x.1 = hop ∧
    ((failed4.find? fun e => e.1 == hop).map Prod.snd).getD 0 ≤ x.2)

/-- Facts about the latest current-round ARP failure attempt for `row`,
parameterized only by the fields it reads so unrelated updates keep it
definitionally equal. -/
structure ArpFailureAttemptBody (askedLog : List (_root_.Link.Bytes × Nat))
    (failed4 : List (_root_.Link.Bytes × Nat)) (address : U32) (rowAsked : When) (sent : U8)
    (last : U64) : Prop where
  asked : rowAsked = .At last
  last_attempt : ((arpAttempts askedLog failed4 (bytes4 address)).map Prod.snd).getLast? = some last.val
  sent_le : sent.val ≤ ((arpAttempts askedLog failed4 (bytes4 address)).map Prod.snd).length
  expiry_le : ∀ expiry, (bytes4 address, expiry) ∈ failed4 → expiry ≤ last.val

/-- The last request is on record. -/
theorem ArpFailureAttemptBody.on_record {askedLog failed4 : List (_root_.Link.Bytes × Nat)} {address : U32} {rowAsked : When}
    {sent : U8} {last : U64} (attempt : ArpFailureAttemptBody askedLog failed4 address rowAsked sent last) :
    (bytes4 address, last.val) ∈ askedLog := by
  obtain ⟨entry, found, time⟩ := List.mem_map.mp (List.mem_of_getLast? attempt.last_attempt)
  obtain ⟨held, counted⟩ := List.mem_filter.mp found
  rw [← time, ← (of_decide_eq_true counted).1]
  exact held

/-- The recorded current-round attempts cover the native counter and end at
the time stored in the row. An observed previous cooldown predates that attempt. -/
def ArpFailureAttemptHistory (q : _root_.Link.Calls.State) (row : Neighbour) : Prop :=
  ∃ last : U64, ArpFailureAttemptBody q.arp.unanswered q.failed4 row.address row.asked row.sent last

/-- The entries of `hop`. -/
def ofHop (entries : List (_root_.Link.Bytes × Nat)) (hop : _root_.Link.Bytes) : List (_root_.Link.Bytes × Nat) :=
  entries.filter fun e => decide (e.1 = hop)

variable {unanswered failed4 unanswered' failed4' : List (_root_.Link.Bytes × Nat)} {hop : _root_.Link.Bytes}

/-- What a filter that keeps the entries of `hop` leaves of them. -/
theorem ofHop_filter {entries : List (_root_.Link.Bytes × Nat)} (p : _root_.Link.Bytes × Nat → Bool)
    (keeps : ∀ e ∈ entries, e.1 = hop → p e = true) : ofHop (entries.filter p) hop = ofHop entries hop := by
  unfold ofHop
  rw [List.filter_filter]
  refine List.filter_congr fun e member => ?_
  by_cases named : e.1 = hop
  · simp [keeps e member named]
  · simp [named]

/-- The requests that count for `hop` read only the entries of `hop`. -/
theorem arpAttempts_congr (asks : ofHop unanswered' hop = ofHop unanswered hop)
    (fails : ofHop failed4' hop = ofHop failed4 hop) :
    arpAttempts unanswered' failed4' hop = arpAttempts unanswered failed4 hop := by
  have read (asked failed : List (_root_.Link.Bytes × Nat)) : arpAttempts asked failed hop =
      (ofHop asked hop).filter fun x => decide ((((ofHop failed hop).head?).map Prod.snd).getD 0 ≤ x.2) := by
    simp only [arpAttempts, ofHop, List.head?_filter, List.filter_filter, beq_eq_decide, Bool.decide_and, Bool.and_comm]
  rw [read, read, asks, fails]

/-- The requests that count start no later than a time that all failures of `hop` end by. -/
theorem lastFailure_le {t : Nat} (past : ∀ expiry, (hop, expiry) ∈ failed4 → expiry ≤ t) :
    ((failed4.find? fun e => e.1 == hop).map Prod.snd).getD 0 ≤ t := by
  cases failure : failed4.find? (fun e => e.1 == hop) with
  | none => exact Nat.zero_le _
  | some old =>
    have named : old.1 = hop :=
      beq_iff_eq.mp (List.find?_some (p := fun e : _root_.Link.Bytes × Nat => e.1 == hop) failure)
    exact past old.2 (named ▸ List.mem_of_find?_eq_some failure)

/-- What happens to the entries of other addresses leaves this row's current request round as it is. -/
theorem ArpFailureAttemptHistory.congr {q q' : _root_.Link.Calls.State} {row : Neighbour}
    (history : ArpFailureAttemptHistory q row)
    (asks : ofHop q'.arp.unanswered (bytes4 row.address) = ofHop q.arp.unanswered (bytes4 row.address))
    (fails : ofHop q'.failed4 (bytes4 row.address) = ofHop q.failed4 (bytes4 row.address)) :
    ArpFailureAttemptHistory q' row := by
  obtain ⟨last, asked, latest, count, expiry⟩ := history
  have same := arpAttempts_congr asks fails
  refine ⟨last, asked, same ▸ latest, same ▸ count, fun t member => expiry t ?_⟩
  have found : (bytes4 row.address, t) ∈ ofHop q'.failed4 (bytes4 row.address) :=
    List.mem_filter.mpr ⟨member, decide_eq_true rfl⟩
  exact (List.mem_filter.mp (fails ▸ found)).1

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

end LinkLayerState
