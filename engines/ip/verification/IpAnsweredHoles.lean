import IpAnswered

/-!
# Requests the spec leaves without a step

Spec-only. `IpSpec.Answered` (`IpAnswered.lean`) does not hold on the spec as
it is. Each theorem here is one hole: a condition on the state and a request
for which no step is admitted, and, where the condition is about the caches,
stays unadmitted after every run of the neighbors' own work (`Served`) from a
state with no ICMP work and no reassembly (`Calm`), because such a run leaves
the Path MTU estimates, the route cache and the failed marks as they are
(`served_calm`).

* `portUnreachable4_unfit`, `portUnreachable6_unfit`: a Port Unreachable
  whose packet is not well formed and addressed for the link the transport
  names has no step in any state.
* `advise_marks_full`, `advise_marks_full_served`: negative advice about a
  gateway with no mark, when the table of failed marks is full.
* `advise_notices_full`, `advise_notices_full_served`: negative advice that
  moves more route cache entries than the upper queue has rows, even with
  the upper queue empty.
* `send_cache_full`, `send_cache_full_served`: with the route cache full, a
  send to a remote destination with no entry has no admitted step that
  sends; the only step it can have is the refusal of a request that cannot
  be sent at all (`send_cache_full_unsendable`).
* `setTtl_cached_full`, `setTtl_cached_full_served`: when the caches hold
  the whole budget, an invalid TTL setting cannot even be refused.
* `probe_oversize`: a probe whose request is larger than the whole budget has
  no step in any state: its packet does not fit and its refusal carries its
  octets.

The IPv4 ICMP message too large to go whole and not marked to fragment is
no longer a hole: it goes back up refused (`Transition.emitIcmpTooLarge`,
`IpRust.admitted_emit4_big`).
-/

namespace IpSpec

/-! ## Runs from a state with no ICMP work -/

/-- No ICMP message waits and nothing is in reassembly. -/
structure Calm (s : Machine) : Prop where
  icmp : s.icmpTransmitted = []
  slots : s.slots = []
  controls : s.controls = []
  errors : s.errors = []

theorem icmpDrain_calm {cfg : Config} {s after : Machine} (drain : IcmpDrain cfg s after)
    (controls : s.controls = []) (errors : s.errors = []) : after = s := by
  cases drain with
  | done => rfl
  | control _ _ _ _ _ head =>
    rw [controls] at head
    cases head
  | error _ _ _ _ _ head =>
    rw [errors] at head
    cases head

theorem emitIcmp_head {cfg : Config} {s after : Machine} (tr : Transition cfg s .emitIcmp after) :
    s.icmpTransmitted ≠ [] := by
  intro none
  cases tr <;> simp_all

/-- One step of the neighbors' work from a calm state leaves it calm and
leaves the three caches as they are. -/
theorem servedStep_calm {cfg : Config} {s s' : Machine} {m : Message}
    (step : ServedStep cfg s m s') (calm : Calm s) :
    Calm s' ∧ s'.routes = s.routes ∧ s'.failed = s.failed ∧ s'.pathMtu = s.pathMtu := by
  cases step with
  | mk served adm =>
    have tr : Transition cfg s m s' := by
      cases adm with
      | accept tr _ => exact tr
      | congested lower _ _ =>
        cases m <;> first
          | exact False.elim lower
          | exact False.elim served
    cases m with
    | takeReceived =>
      cases tr with
      | receive _ _ _ => exact ⟨⟨calm.icmp, calm.slots, calm.controls, calm.errors⟩, rfl, rfl, rfl⟩
    | takeTransmitted =>
      cases tr with
      | transmitted _ _ _ =>
        exact ⟨⟨calm.icmp, calm.slots, calm.controls, calm.errors⟩, rfl, rfl, rfl⟩
    | releaseDelivery d =>
      cases tr with
      | releaseDelivery _ _ _ =>
        exact ⟨⟨calm.icmp, calm.slots, calm.controls, calm.errors⟩, rfl, rfl, rfl⟩
    | emitIcmp => exact absurd calm.icmp (emitIcmp_head tr)
    | tick now =>
      have noSlots : s.slots.filter (fun e => !due cfg now e) = [] := by
        rw [calm.slots]
        rfl
      cases tr with
      | tick _ _ _ handled =>
        have errors : (s.tick cfg now).errors = [] := by
          show s.errors ++ (s.slots.filter (due cfg now)).filterMap expiryReport = []
          rw [calm.errors, calm.slots]
          rfl
        have same := icmpDrain_calm handled calm.controls errors
        subst same
        exact ⟨⟨calm.icmp, noSlots, calm.controls, errors⟩, rfl, rfl, rfl⟩
      | tickFull _ _ _ =>
        exact ⟨⟨calm.icmp, noSlots, calm.controls, calm.errors⟩, rfl, rfl, rfl⟩
    | _ => exact False.elim served

/-- A run of the neighbors' work from a calm state leaves it calm and leaves
the three caches as they are: nothing a neighbor or the clock does releases
a Path MTU estimate, a route cache entry or a failed mark. -/
theorem served_calm {cfg : Config} {s s' : Machine} (run : Served cfg s s') (calm : Calm s) :
    Calm s' ∧ s'.routes = s.routes ∧ s'.failed = s.failed ∧ s'.pathMtu = s.pathMtu := by
  induction run with
  | refl => exact ⟨calm, rfl, rfl, rfl⟩
  | step a _ next ih =>
    obtain ⟨c, r, f, p⟩ := ih
    obtain ⟨c', r', f', p'⟩ := servedStep_calm next c
    exact ⟨c', r'.trans r, f'.trans f, p'.trans p⟩

/-! ## Hole 2: a Port Unreachable that does not fit its link metadata -/

/-- The transport names a packet that is not well formed and addressed for
the link it gives (a link-layer broadcast for a unicast destination, for
one): no step, in any state, so the delivery it holds is never released by
this request. -/
theorem portUnreachable4_unfit {cfg : Config} {s : Machine} {p : List UInt8} {b : LinkCast}
    (unfit : ¬ (WellFormed4 p ∧ Addressed4 cfg p b)) :
    ¬ ∃ after, Admitted cfg s (.portUnreachable4 p b) after := by
  rintro ⟨after, h⟩
  cases h with
  | congested lower _ _ => exact False.elim lower
  | accept tr _ =>
    cases tr with
    | portUnreachable4 _ _ _ _ _ valid => exact unfit valid

theorem portUnreachable6_unfit {cfg : Config} {s : Machine} {p : List UInt8} {lm : Bool}
    (unfit : ¬ (WellFormed6 p ∧ Addressed6 cfg p)) :
    ¬ ∃ after, Admitted cfg s (.portUnreachable6 p lm) after := by
  rintro ⟨after, h⟩
  cases h with
  | congested lower _ _ => exact False.elim lower
  | accept tr _ =>
    cases tr with
    | portUnreachable6 _ _ _ _ _ valid => exact unfit valid

/-! ## Hole 3: negative advice against a full table of failed marks -/

/-- Negative advice about gateway `g` adds a mark for it. With the table
full of other marks no step is admitted (RFC 1122 3.3.1.4 makes detecting
the failure a MUST). -/
theorem advise_marks_full {cfg : Config} {s : Machine} {v : Bool} {l r : List UInt8} {t : Nat}
    {g : List UInt8} (found : s.route v r t = some g)
    (full : cfg.failedRows ≤ (s.failed.filter (· != (v, g))).length) :
    ¬ ∃ after, Admitted cfg s (.advise v false l r t) after := by
  rintro ⟨after, h⟩
  obtain ⟨routes, _, rfl, fits⟩ := (adviseNegative_admitted cfg s v l r t g found after).1 h
  unfold Machine.Fits at fits
  obtain ⟨_, _, _, _, _, _, _, _, _, rows⟩ := fits
  change (s.failed.filter (· != (v, g)) ++ [(v, g)]).length ≤ cfg.failedRows at rows
  rw [List.length_append, List.length_singleton] at rows
  omega

/-- It stays so whatever the neighbors do. -/
theorem advise_marks_full_served {cfg : Config} {s s' : Machine} {v : Bool} {l r : List UInt8}
    {t : Nat} {g : List UInt8} (calm : Calm s) (found : s.route v r t = some g)
    (full : cfg.failedRows ≤ (s.failed.filter (· != (v, g))).length)
    (run : Served cfg s s') : ¬ ∃ after, Admitted cfg s' (.advise v false l r t) after := by
  obtain ⟨_, routes, failed, _⟩ := served_calm run calm
  refine advise_marks_full (g := g) ?_ ?_
  · unfold Machine.route
    rw [routes]
    exact found
  · rw [failed]
    exact full

/-! ## Hole 5: more change notices than the upper queue has rows -/

/-- The default gateways of a family are as long as the gateway of a route
cache entry of that family. -/
theorem gateways_route_length {cfg : Config} (valid : cfg.Valid) {s : Machine} (good : Good cfg s)
    {v : Bool} {r : List UInt8} {t : Nat} {g : List UInt8} (found : s.route v r t = some g) :
    ∀ g' ∈ gateways cfg v, g'.length = g.length := by
  intro g' mem
  rw [route_length good found]
  exact gateways_length valid mem

/-- Negative advice queues one notice for each entry that moves. When more
entries move than the upper queue has rows left, no step is admitted; with
more than the queue's whole size, none is admitted even after the transport
has taken everything (`advise_notices_full_served`). -/
theorem advise_notices_full {cfg : Config} (valid : cfg.Valid) {s : Machine} (good : Good cfg s)
    {v : Bool} {l r : List UInt8} {t : Nat} {g : List UInt8} (found : s.route v r t = some g)
    (many : cfg.receivedRows < s.received.length + (s.routes.filter (moves cfg v g)).length) :
    ¬ ∃ after, Admitted cfg s (.advise v false l r t) after := by
  rintro ⟨after, h⟩
  obtain ⟨routes, moved, rfl, fits⟩ := (adviseNegative_admitted cfg s v l r t g found after).1 h
  obtain ⟨c1, _⟩ := failedOver_cost cfg s v g (gateways_route_length valid good found) routes moved
  unfold Machine.Fits at fits
  obtain ⟨_, rows, _⟩ := fits
  omega

theorem advise_notices_full_served {cfg : Config} (valid : cfg.Valid) {s s' : Machine}
    (good : Good cfg s) (kept : Kept cfg s) (calm : Calm s) {v : Bool} {l r : List UInt8}
    {t : Nat} {g : List UInt8} (found : s.route v r t = some g)
    (many : cfg.receivedRows < (s.routes.filter (moves cfg v g)).length)
    (run : Served cfg s s') : ¬ ∃ after, Admitted cfg s' (.advise v false l r t) after := by
  obtain ⟨_, routes, _, _⟩ := served_calm run calm
  have found' : s'.route v r t = some g := by
    unfold Machine.route
    rw [routes]
    exact found
  refine advise_notices_full valid (Served.good_kept valid run good kept).1 found' ?_
  rw [routes]
  omega

/-! ## Hole 4: a full route cache -/

/-- A next hop for a remote destination with no entry adds a row
(`NextHop.default` is the only way), so with the cache full it passes the
table. -/
theorem nextHop_full {cfg : Config} {s : Machine} {v : Bool} {src dst hop : List UInt8} {t : Nat}
    {routes : List Route} (full : cfg.routeRows ≤ s.routes.length)
    (remote : direct cfg v src dst = false) (absent : s.route v dst t = none)
    (route : NextHop cfg s v src dst t hop routes) : cfg.routeRows < routes.length := by
  cases route with
  | direct here =>
    rw [remote] at here
    cases here
  | cached g _ found =>
    rw [absent] at found
    cases found
  | default g _ _ _ =>
    rw [List.length_append, List.length_singleton]
    omega

/-- With the route cache full, a send to a remote destination that has no
entry is never sent: the only admitted step it can have is the refusal of a
request that could not be sent anyway. A request that can be sent
(`Sendable4`, `Sendable6`, or in fragments) has no step. -/
theorem send_cache_full {cfg : Config} {s after : Machine} {req : Send}
    (h : Admitted cfg s (.send req) after) (full : cfg.routeRows ≤ s.routes.length)
    (remote : direct cfg req.ipv6 req.source req.destination = false)
    (absent : s.route req.ipv6 req.destination req.tos = none) :
    after = s.emit (.refused req) := by
  cases h with
  | congested lower _ _ => exact False.elim lower
  | accept tr fits =>
    unfold Machine.Fits at fits
    obtain ⟨_, _, _, _, _, _, _, _, rows, _⟩ := fits
    cases tr with
    | send4 _ _ _ _ ok _ _ route =>
      obtain ⟨family, _⟩ := ok
      rw [family] at remote absent
      exact absurd rows (Nat.not_le.mpr (nextHop_full full remote absent route))
    | send6 _ _ _ _ ok _ route =>
      obtain ⟨family, _⟩ := ok
      rw [family] at remote absent
      exact absurd rows (Nat.not_le.mpr (nextHop_full full remote absent route))
    | sendFragments4 _ _ _ _ _ family _ _ _ _ route =>
      rw [family] at remote absent
      exact absurd rows (Nat.not_le.mpr (nextHop_full full remote absent route))
    | sendFragments6 _ _ _ _ _ family _ _ _ _ _ _ route =>
      rw [family] at remote absent
      exact absurd rows (Nat.not_le.mpr (nextHop_full full remote absent route))
    | refuse _ _ _ _ => rfl

/-- It stays so whatever the neighbors do: nothing they do removes a route
cache entry. -/
theorem send_cache_full_served {cfg : Config} {s s' after : Machine} {req : Send}
    (calm : Calm s) (full : cfg.routeRows ≤ s.routes.length)
    (remote : direct cfg req.ipv6 req.source req.destination = false)
    (absent : s.route req.ipv6 req.destination req.tos = none) (run : Served cfg s s')
    (h : Admitted cfg s' (.send req) after) : after = s'.emit (.refused req) := by
  obtain ⟨_, routes, _, _⟩ := served_calm run calm
  refine send_cache_full h ?_ remote ?_
  · rw [routes]
    exact full
  · unfold Machine.route
    rw [routes]
    exact absent

/-! ## Hole 6: the caches hold the whole budget -/

theorem cached_le_storage (s : Machine) : s.cached ≤ s.storage := by
  unfold Machine.cached Machine.storage
  omega

/-- With the budget held by the caches, an invalid TTL setting has no step:
its one-row refusal does not fit. -/
theorem setTtl_cached_full {cfg : Config} {s : Machine} {v : Nat} (bad : ¬ (0 < v ∧ v ≤ 255))
    (full : cfg.stateBudget ≤ s.cached) : ¬ ∃ after, Admitted cfg s (.setTtl v) after := by
  rintro ⟨after, h⟩
  cases h with
  | congested lower _ _ => exact False.elim lower
  | accept tr fits =>
    cases tr with
    | setTtl _ ok => exact bad ok
    | setTtlRefused _ _ =>
      unfold Machine.Fits at fits
      obtain ⟨budget, _⟩ := fits
      have st := emit_storage s (.refusedSetting v)
      have zero : (Output.refusedSetting v).storage = 0 := rfl
      have cached := cached_le_storage s
      omega

/-- It stays so whatever the neighbors do: nothing they do releases cache
storage. -/
theorem setTtl_cached_full_served {cfg : Config} {s s' : Machine} {v : Nat} (calm : Calm s)
    (bad : ¬ (0 < v ∧ v ≤ 255)) (full : cfg.stateBudget ≤ s.cached) (run : Served cfg s s') :
    ¬ ∃ after, Admitted cfg s' (.setTtl v) after := by
  obtain ⟨_, routes, failed, paths⟩ := served_calm run calm
  refine setTtl_cached_full bad ?_
  unfold Machine.cached
  rw [routes, failed, paths]
  exact full

/-! ## Hole 1: a request larger than the whole budget -/

theorem storage_transmitted_le (m : Machine) :
    storageList (fun f : Frame => f.nextHop.length + f.bytes.length) m.transmitted ≤
      m.storage := by
  unfold Machine.storage
  omega

/-- A probe whose request is larger than the whole budget has no step in any
state: its packet holds the request's octets and so does its refusal
(`Output.refused`). -/
theorem probe_oversize {cfg : Config} {s : Machine} {req : Send} {mtu : Nat}
    (large : cfg.stateBudget < 1 + req.storage) :
    ¬ ∃ after, Admitted cfg s (.probe req mtu) after := by
  rintro ⟨after, h⟩
  unfold Send.storage at large
  cases h with
  | congested lower _ _ => exact False.elim lower
  | accept tr fits =>
    unfold Machine.Fits at fits
    obtain ⟨budget, _⟩ := fits
    cases tr with
    | probe4 _ _ bytes hop routes family allowed emits _ _ =>
      obtain ⟨_, _, _, rest⟩ := allowed
      rw [family] at rest
      simp only [Bool.false_eq_true, ↓reduceIte] at rest
      obtain ⟨sendable, _, _⟩ := rest
      obtain ⟨_, ls, ld, _⟩ := sendable
      obtain ⟨len, _⟩ := emits
      have t := Nat.le_trans (storage_transmitted_le _) budget
      simp only [storageList_append, storageList_cons, storageList_nil, Frame.nextHop,
        Frame.bytes] at t
      omega
    | probe6 _ _ bytes hop routes family allowed emits _ =>
      obtain ⟨_, _, _, rest⟩ := allowed
      rw [family] at rest
      simp only [↓reduceIte] at rest
      obtain ⟨sendable, _⟩ := rest
      obtain ⟨_, ls, ld, _, _, _, _, _, _, _, _, _, opts, _⟩ := sendable
      obtain ⟨len, _⟩ := emits
      have pay : req.payload.length ≤ sendPayloadLength6 req := by
        unfold sendPayloadLength6
        omega
      have none : req.options.length = 0 := by rw [opts]; rfl
      have t := Nat.le_trans (storage_transmitted_le _) budget
      simp only [storageList_append, storageList_cons, storageList_nil, Frame.nextHop,
        Frame.bytes] at t
      omega
    | probeRefused _ _ _ =>
      have st := emit_storage s (.refused req)
      have octets : (Output.refused req).storage =
          req.source.length + req.destination.length + req.options.length +
            req.payload.length := rfl
      omega

/-- With the route cache full, the only request to a remote destination with
no entry that has a step is one that cannot be sent at all: a request that
is `Sendable4` or `Sendable6` has none. -/
theorem send_cache_full_unsendable {cfg : Config} {s after : Machine} {req : Send}
    (h : Admitted cfg s (.send req) after) (full : cfg.routeRows ≤ s.routes.length)
    (remote : direct cfg req.ipv6 req.source req.destination = false)
    (absent : s.route req.ipv6 req.destination req.tos = none) :
    ¬ Sendable4 cfg s req ∧ ¬ Sendable6 cfg s req := by
  cases h with
  | congested lower _ _ => exact False.elim lower
  | accept tr fits =>
    unfold Machine.Fits at fits
    obtain ⟨_, _, _, _, _, _, _, _, rows, _⟩ := fits
    cases tr with
    | send4 _ _ _ _ ok _ _ route =>
      obtain ⟨family, _⟩ := ok
      rw [family] at remote absent
      exact absurd rows (Nat.not_le.mpr (nextHop_full full remote absent route))
    | send6 _ _ _ _ ok _ route =>
      obtain ⟨family, _⟩ := ok
      rw [family] at remote absent
      exact absurd rows (Nat.not_le.mpr (nextHop_full full remote absent route))
    | sendFragments4 _ _ _ _ _ family _ _ _ _ route =>
      rw [family] at remote absent
      exact absurd rows (Nat.not_le.mpr (nextHop_full full remote absent route))
    | sendFragments6 _ _ _ _ _ family _ _ _ _ _ _ route =>
      rw [family] at remote absent
      exact absurd rows (Nat.not_le.mpr (nextHop_full full remote absent route))
    | refuse _ bad _ _ => exact bad

end IpSpec

#print axioms IpSpec.served_calm
#print axioms IpSpec.portUnreachable4_unfit
#print axioms IpSpec.portUnreachable6_unfit
#print axioms IpSpec.advise_marks_full_served
#print axioms IpSpec.advise_notices_full_served
#print axioms IpSpec.send_cache_full_served
#print axioms IpSpec.setTtl_cached_full_served
#print axioms IpSpec.probe_oversize
#print axioms IpSpec.send_cache_full_unsendable
