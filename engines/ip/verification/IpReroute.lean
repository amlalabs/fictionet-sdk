import IpEngineSpec

/-! # A failed gateway costs the same whichever replacement is chosen

Spec-only. When gateway `g` fails (`Transition.adviseNegative`,
`Transition.linkFailureCurrent`; RFC 1122 3.3.1.4, 3.3.1.5) every route
cache entry through it moves to another default (`Rerouted`), and which
usable default it takes is the host's choice. Every choice leaves the same
row counts and the same storage, so one choice fits exactly when every
choice fits (`failedOver_fits_iff`). The engine's room check for a gateway
failure computes that common cost, so its refusal is the spec's: no choice
fits.

`moves cfg v g r` says entry `r` moves. With the default gateways of the
family all as long as `g` (as for the engine's, which are 4 or 16 octets
by type), a moved entry keeps its storage, and its change notice costs
`1 + r.destination.length + g.length` (`rerouted_cost`). The Path MTU
entries a move voids are the ones some moved entry is for, whatever it
moved to (`pathsAfterRoutes_moves`). -/

namespace IpSpec

/-- The state a failure of `g` leaves with route choice `routes`: the target
of `Transition.adviseNegative` and `Transition.linkFailureCurrent`. -/
def Machine.failedOver (s : Machine) (v : Bool) (g : List UInt8) (routes : List Route) :
    Machine :=
  { s.markFailed v g with
    received := s.received ++ (s.routes.zip routes).filterMap (fun e =>
      if e.1.gateway = e.2.gateway then none else
        some (.routeChanged e.2.ipv6 e.2.destination e.2.tos e.2.gateway))
    routes := routes
    pathMtu := pathsAfterRoutes s.pathMtu s.routes routes }

/-- Entry `r` moves when `g` fails: it is of the family, through `g`, and
another default is known (`Rerouted`'s test). -/
def moves (cfg : Config) (v : Bool) (g : List UInt8) (r : Route) : Bool :=
  r.ipv6 == v && r.gateway == g && (gateways cfg v).any (· != g)

/-- A route choice for the failure of `g` (the `moved` premise of the two
transitions). -/
def Moved (cfg : Config) (s : Machine) (v : Bool) (g : List UInt8) (routes : List Route) :
    Prop :=
  routes.length = s.routes.length ∧
    ∀ e ∈ s.routes.zip routes, Rerouted cfg (s.markFailed v g) v g e.1 e.2

theorem moves_iff (cfg : Config) (v : Bool) (g : List UInt8) (r : Route) :
    moves cfg v g r = true ↔ (r.ipv6 = v ∧ r.gateway = g ∧ ∃ g' ∈ gateways cfg v, g' ≠ g) := by
  simp [moves, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, and_assoc]

/-- One entry of a choice: a moved entry keeps its family, destination and
TOS and takes a default other than `g`; any other entry stays. -/
theorem rerouted_moves {cfg : Config} {s : Machine} {v : Bool} {g : List UInt8} {r r' : Route}
    (h : Rerouted cfg s v g r r') :
    (moves cfg v g r = true → r'.ipv6 = r.ipv6 ∧ r'.destination = r.destination ∧
      r'.tos = r.tos ∧ r'.gateway ≠ g ∧ r'.gateway ∈ gateways cfg v) ∧
    (moves cfg v g r = false → r' = r) := by
  unfold Rerouted at h
  constructor
  · intro mv
    split at h
    · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
    · rename_i c
      exact absurd ((moves_iff cfg v g r).mp mv) c
  · intro mv
    split at h
    · rename_i c
      rw [(moves_iff cfg v g r).mpr c] at mv
      cases mv
    · exact h

/-- The pair at position `i` of a zip. -/
theorem zip_mem {α β : Type} {xs : List α} {ys : List β} (i : Nat) (h1 : i < xs.length)
    (h2 : i < ys.length) : (xs[i], ys[i]) ∈ xs.zip ys := by
  have h : i < (xs.zip ys).length := by simp; omega
  have := List.getElem_mem h
  simpa using this

/-- The change notice of one entry. -/
def notice (e : Route × Route) : Option Output :=
  if e.1.gateway = e.2.gateway then none else
    some (.routeChanged e.2.ipv6 e.2.destination e.2.tos e.2.gateway)

theorem storageList_cons {α : Type} (f : α → Nat) (x : α) (xs : List α) :
    storageList f (x :: xs) = (1 + f x) + storageList f xs := by
  simp [storageList, Admission.charge]

theorem storageList_nil {α : Type} (f : α → Nat) : storageList f [] = 0 := by
  simp [storageList, Admission.charge]

theorem storageList_append {α : Type} (f : α → Nat) (xs ys : List α) :
    storageList f (xs ++ ys) = storageList f xs + storageList f ys := by
  simp [storageList, Admission.charge]

/-- Over any choice, the notices are one per moved entry, each costing its
destination and `g`'s length, and the entries keep their storage. -/
theorem rerouted_cost (cfg : Config) (s : Machine) (v : Bool) (g : List UInt8)
    (hg : ∀ g' ∈ gateways cfg v, g'.length = g.length) :
    ∀ (rs routes : List Route), routes.length = rs.length →
      (∀ e ∈ rs.zip routes, Rerouted cfg s v g e.1 e.2) →
      ((rs.zip routes).filterMap notice).length = (rs.filter (moves cfg v g)).length ∧
      storageList Output.storage ((rs.zip routes).filterMap notice) =
        storageList (fun r => r.destination.length + g.length) (rs.filter (moves cfg v g)) ∧
      storageList (fun r => r.destination.length + r.gateway.length) routes =
        storageList (fun r => r.destination.length + r.gateway.length) rs
  | [], routes, len, _ => by
    have : routes = [] := List.eq_nil_of_length_eq_zero (by simpa using len)
    subst this
    simp [storageList_nil]
  | r :: rs, [], len, _ => by simp at len
  | r :: rs, r' :: routes, len, each => by
    have len' : routes.length = rs.length := by simpa using len
    obtain ⟨n1, n2, n3⟩ := rerouted_cost cfg s v g hg rs routes len'
      (fun e mem => each e (List.mem_cons_of_mem _ mem))
    have one := rerouted_moves (each (r, r') List.mem_cons_self)
    simp only at one
    by_cases mv : moves cfg v g r = true
    · obtain ⟨_, d, _, ne, mem⟩ := one.1 mv
      have rg : r.gateway = g := ((moves_iff cfg v g r).mp mv).2.1
      have ne' : ¬ r.gateway = r'.gateway := fun e => ne (by rw [← e, rg])
      have nt : notice (r, r') = some (.routeChanged r'.ipv6 r'.destination r'.tos r'.gateway) := by
        simp [notice, ne']
      have glen : r'.gateway.length = g.length := hg _ mem
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.zip_cons_cons, List.filterMap_cons, nt, List.filter_cons, mv,
          ↓reduceIte, List.length_cons, n1]
      · simp only [List.zip_cons_cons, List.filterMap_cons, nt, List.filter_cons, mv,
          ↓reduceIte, storageList_cons, n2, Output.storage, d, glen]
      · simp only [storageList_cons, n3, d, glen, rg]
    · have mv' : moves cfg v g r = false := by simpa using mv
      rw [one.2 mv']
      have nt : notice (r, r) = none := by simp [notice]
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.zip_cons_cons, List.filterMap_cons, nt, List.filter_cons, mv',
          Bool.false_eq_true, ↓reduceIte, n1]
      · simp only [List.zip_cons_cons, List.filterMap_cons, nt, List.filter_cons, mv',
          Bool.false_eq_true, ↓reduceIte, n2]
      · simp only [storageList_cons, n3]

theorem partner_left {rs routes : List Route} (len : routes.length = rs.length) {r : Route}
    (h : r ∈ rs) : ∃ r', (r, r') ∈ rs.zip routes := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  exact ⟨routes[i]'(by omega), zip_mem i hi (by omega)⟩

theorem partner_right {rs routes : List Route} (len : routes.length = rs.length) {n : Route}
    (h : n ∈ routes) : ∃ r, (r, n) ∈ rs.zip routes := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  exact ⟨rs[i]'(by omega), zip_mem i (by omega) hi⟩

/-- The Path MTU entries a choice voids: those some moved entry is for. -/
def voided (cfg : Config) (v : Bool) (g : List UInt8) (rs : List Route) (paths : List PathMtu) :
    List PathMtu :=
  paths.map (fun e =>
    if rs.any (fun r => r.on e.ipv6 e.destination e.tos && moves cfg v g r) then
      { e with probeMtu := none }
    else e)

theorem route_on_ipv6 {r : Route} {v : Bool} {d : List UInt8} {t : Nat}
    (h : r.on v d t = true) : r.ipv6 = v := by
  simp only [Route.on, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1

theorem pathsAfterRoutes_moves (cfg : Config) (s : Machine) (v : Bool) (g : List UInt8)
    (paths : List PathMtu) (rs routes : List Route) (len : routes.length = rs.length)
    (each : ∀ e ∈ rs.zip routes, Rerouted cfg s v g e.1 e.2) :
    pathsAfterRoutes paths rs routes = voided cfg v g rs paths := by
  unfold pathsAfterRoutes voided
  refine List.map_congr_left (fun e _ => ?_)
  -- For an entry `r` the path is on: some new entry on the path keeps `r`'s
  -- gateway exactly when `r` does not move.
  have kept : ∀ r ∈ rs, r.on e.ipv6 e.destination e.tos = true →
      (routes.any (fun n => n.on e.ipv6 e.destination e.tos && n.gateway == r.gateway) = true ↔
        moves cfg v g r = false) := by
    intro r mem on
    constructor
    · intro any
      by_contra mv
      have mv' : moves cfg v g r = true := by simpa using mv
      obtain ⟨n, nmem, hn⟩ := List.any_eq_true.mp any
      simp only [Bool.and_eq_true, beq_iff_eq] at hn
      obtain ⟨r0, z⟩ := partner_right len nmem
      have one := rerouted_moves (each _ z)
      simp only at one
      obtain ⟨rv, rg, other⟩ := (moves_iff cfg v g r).mp mv'
      by_cases m0 : moves cfg v g r0 = true
      · exact (one.1 m0).2.2.2.1 (hn.2.trans rg)
      · have same : n = r0 := one.2 (by simpa using m0)
        rw [same] at hn
        have v0 : r0.ipv6 = v := by rw [route_on_ipv6 hn.1, ← route_on_ipv6 on, rv]
        exact m0 ((moves_iff cfg v g r0).mpr ⟨v0, hn.2.trans rg, other⟩)
    · intro mv
      obtain ⟨r', z⟩ := partner_left len mem
      have same : r' = r := (rerouted_moves (each _ z)).2 mv
      refine List.any_eq_true.mpr ⟨r', (List.of_mem_zip z).2, ?_⟩
      rw [same]
      simp [on]
  have cond : rs.any (fun r => r.on e.ipv6 e.destination e.tos &&
        !routes.any (fun next => next.on e.ipv6 e.destination e.tos && next.gateway == r.gateway)) =
      rs.any (fun r => r.on e.ipv6 e.destination e.tos && moves cfg v g r) := by
    have pt : ∀ r ∈ rs, (r.on e.ipv6 e.destination e.tos &&
        !routes.any (fun next => next.on e.ipv6 e.destination e.tos &&
          next.gateway == r.gateway)) = (r.on e.ipv6 e.destination e.tos && moves cfg v g r) := by
      intro r mem
      by_cases on : r.on e.ipv6 e.destination e.tos = true
      · have k := kept r mem on
        by_cases mv : moves cfg v g r = true
        · have : routes.any (fun n => n.on e.ipv6 e.destination e.tos && n.gateway == r.gateway) =
              false := by
            by_contra c
            have := k.mp (by simpa using c)
            rw [mv] at this
            cases this
          simp [on, mv, this]
        · have mv' : moves cfg v g r = false := by simpa using mv
          simp [on, mv', k.mpr mv']
      · have on' : r.on e.ipv6 e.destination e.tos = false := by simpa using on
        simp [on']
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    constructor
    · rintro ⟨r, mem, h⟩
      exact ⟨r, mem, (pt r mem) ▸ h⟩
    · rintro ⟨r, mem, h⟩
      exact ⟨r, mem, (pt r mem).symm ▸ h⟩
  rw [cond]

/-- What the failure of `g` costs, whatever the choice: the rows and storage
of the state it leaves, against the state before. `marks` is the storage of
`g`'s old failed marks, which the new mark replaces. -/
theorem failedOver_cost (cfg : Config) (s : Machine) (v : Bool) (g : List UInt8)
    (hg : ∀ g' ∈ gateways cfg v, g'.length = g.length) (routes : List Route)
    (moved : Moved cfg s v g routes) :
    let o := s.failedOver v g routes
    let ms := s.routes.filter (moves cfg v g)
    o.received.length = s.received.length + ms.length ∧
    o.routes.length = s.routes.length ∧
    o.pathMtu = voided cfg v g s.routes s.pathMtu ∧
    o.failed = s.failed.filter (· != (v, g)) ++ [(v, g)] ∧
    o.transmitted = s.transmitted ∧ o.icmpTransmitted = s.icmpTransmitted ∧
    o.delivered = s.delivered ∧ o.slots = s.slots ∧ o.recent = s.recent ∧
    o.sent = s.sent ∧ o.controls = s.controls ∧ o.errors = s.errors ∧
    o.storage + storageList (fun e => e.2.length) (s.failed.filter (· == (v, g))) =
      s.storage + (1 + g.length) +
        storageList (fun r => r.destination.length + g.length) ms := by
  obtain ⟨len, each⟩ := moved
  obtain ⟨n1, n2, n3⟩ := rerouted_cost cfg (s.markFailed v g) v g hg s.routes routes len each
  have paths := pathsAfterRoutes_moves cfg (s.markFailed v g) v g s.pathMtu s.routes routes len
    each
  have nt : (fun e : Route × Route => if e.1.gateway = e.2.gateway then none else
      some (Output.routeChanged e.2.ipv6 e.2.destination e.2.tos e.2.gateway)) = notice := rfl
  -- The failed list splits into `g`'s marks and the rest.
  have split : ∀ fs : List (Bool × List UInt8),
      storageList (fun e => e.2.length) fs =
        storageList (fun e => e.2.length) (fs.filter (· != (v, g))) +
          storageList (fun e => e.2.length) (fs.filter (· == (v, g))) := by
    intro fs
    induction fs with
    | nil => simp [storageList_nil]
    | cons x xs ih =>
      by_cases e : x = (v, g)
      · subst e
        simp only [List.filter_cons, bne_self_eq_false, beq_self_eq_true, Bool.false_eq_true,
          ↓reduceIte, storageList_cons, ih]
        omega
      · have ne : (x != (v, g)) = true := by simpa using e
        have ne' : (x == (v, g)) = false := by simpa using e
        simp only [List.filter_cons, ne, ne', Bool.false_eq_true, ↓reduceIte, storageList_cons, ih]
        omega
  refine ⟨?_, len, paths, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · simp only [Machine.failedOver, List.length_append, nt, n1]
  · have sp := split s.failed
    -- Voiding a probe keeps a Path MTU entry's addresses, so its storage.
    have pst : ∀ ps : List PathMtu,
        storageList (fun p => p.source.length + p.destination.length)
            (pathsAfterRoutes ps s.routes routes) =
          storageList (fun p => p.source.length + p.destination.length) ps := by
      intro ps
      induction ps with
      | nil => rfl
      | cons p ps ih =>
        unfold pathsAfterRoutes at ih ⊢
        simp only [List.map_cons, storageList_cons, ih]
        split <;> rfl
    simp only [Machine.failedOver, Machine.markFailed, Machine.storage, nt,
      storageList_append, n2, n3, storageList_cons, storageList_nil, sp, pst]
    omega

/-- One choice fits exactly when every choice fits. -/
theorem failedOver_fits_iff (cfg : Config) (s : Machine) (v : Bool) (g : List UInt8)
    (hg : ∀ g' ∈ gateways cfg v, g'.length = g.length) (routes routes' : List Route)
    (moved : Moved cfg s v g routes) (moved' : Moved cfg s v g routes') :
    (s.failedOver v g routes).Fits cfg ↔ (s.failedOver v g routes').Fits cfg := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, -, -, -, a13⟩ :=
    failedOver_cost cfg s v g hg routes moved
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, -, -, -, b13⟩ :=
    failedOver_cost cfg s v g hg routes' moved'
  have st : (s.failedOver v g routes).storage = (s.failedOver v g routes').storage := by omega
  unfold Machine.Fits
  rw [st, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, a6, b6, a7, b7, a8, b8, a9, b9]

/-- When no other default is known, nothing moves: the only choice is the
route cache as it is. -/
theorem moved_none (cfg : Config) (s : Machine) (v : Bool) (g : List UInt8)
    (none_ : ¬ ∃ g' ∈ gateways cfg v, g' ≠ g) (routes : List Route) :
    Moved cfg s v g routes ↔ routes = s.routes := by
  have still : ∀ r, moves cfg v g r = false := fun r => by
    by_contra c
    exact none_ ((moves_iff cfg v g r).mp (by simpa using c)).2.2
  constructor
  · rintro ⟨len, each⟩
    apply List.ext_getElem len
    intro i h1 h2
    exact ((rerouted_moves (each _ (zip_mem i h2 h1))).2 (still _))
  · rintro rfl
    refine ⟨rfl, fun e mem => ?_⟩
    have diag : ∀ xs : List Route, ∀ e ∈ xs.zip xs, e.2 = e.1 := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        intro e he
        rw [List.zip_cons_cons, List.mem_cons] at he
        rcases he with rfl | he
        · rfl
        · exact ih e he
    unfold Rerouted
    have no : ¬ (e.1.ipv6 = v ∧ e.1.gateway = g ∧ ∃ g' ∈ gateways cfg v, g' ≠ g) := fun c => by
      have := still e.1
      rw [(moves_iff cfg v g e.1).mpr c] at this
      cases this
    split
    · rename_i c
      exact absurd c no
    · exact diag _ e mem

/-- The admitted steps of negative advice about a destination whose entry
goes through `g`: exactly the failure of `g` with some route choice whose
state fits. With `failedOver_fits_iff`, none is admitted as soon as one
choice does not fit. -/
theorem adviseNegative_admitted (cfg : Config) (s : Machine) (v : Bool) (l r : List UInt8)
    (t : Nat) (g : List UInt8) (found : s.route v r t = some g) (m' : Machine) :
    Admitted cfg s (.advise v false l r t) m' ↔
      ∃ routes, Moved cfg s v g routes ∧ m' = s.failedOver v g routes ∧ m'.Fits cfg := by
  constructor
  · intro h
    cases h with
    | accept tr room =>
      cases tr with
      | adviseDirect _ _ _ _ _ absent => rw [found] at absent; cases absent
      | adviseNegative _ _ _ _ g' routes found' moved =>
        rw [found] at found'
        cases found'
        exact ⟨routes, moved, rfl, room⟩
    | congested lower => exact lower.elim
  · rintro ⟨routes, moved, rfl, room⟩
    exact .accept (.adviseNegative _ _ _ _ _ _ routes found moved) room

/-- Advice about a destination with no entry changes nothing and is the only
admitted step. -/
theorem advise_direct_admitted (cfg : Config) (s : Machine) (v sense : Bool)
    (l r : List UInt8) (t : Nat) (absent : s.route v r t = none) (fits : s.Fits cfg)
    (m' : Machine) :
    Admitted cfg s (.advise v sense l r t) m' ↔ m' = s := by
  constructor
  · intro h
    cases h with
    | accept tr _ =>
      cases tr with
      | adviseDirect => rfl
      | advisePositive _ _ _ _ g found => rw [absent] at found; cases found
      | adviseNegative _ _ _ _ g _ found _ => rw [absent] at found; cases found
    | congested lower => exact lower.elim
  · rintro rfl
    exact .accept (.adviseDirect _ _ _ _ _ _ absent) fits

/-- Every failure of `g` has a route choice: with no other default the
cache as it is; otherwise every moving entry takes one default `u ≠ g`
that is `Usable` once `g` is marked (one not judged failed, or any other
when all are). -/
theorem moved_exists (cfg : Config) (s : Machine) (v : Bool) (g : List UInt8) :
    ∃ routes, Moved cfg s v g routes := by
  classical
  by_cases other : ∃ g' ∈ gateways cfg v, g' ≠ g
  · -- A default other than `g` that is `Usable` once `g` is marked.
    have pick : ∃ u ∈ gateways cfg v, u ≠ g ∧ Usable cfg (s.markFailed v g) v u := by
      by_cases up : ∃ u ∈ gateways cfg v, u ≠ g ∧ (s.markFailed v g).failedGateway v u = false
      · obtain ⟨u, mem, ne, ok⟩ := up
        exact ⟨u, mem, ne, mem, .inl ok⟩
      · obtain ⟨u, mem, ne⟩ := other
        refine ⟨u, mem, ne, mem, .inr fun g' mem' => ?_⟩
        by_cases e : g' = g
        · subst e
          simp [Machine.failedGateway, Machine.markFailed]
        · by_contra c
          exact up ⟨g', mem', e, by simpa using c⟩
    obtain ⟨u, _, ne, use⟩ := pick
    let next := fun r : Route => if moves cfg v g r then { r with gateway := u } else r
    refine ⟨s.routes.map next, by simp, fun e mem => ?_⟩
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem mem
    have h1 : e.1 = s.routes[i]'(by simp at hi; omega) := by rw [← he]; simp
    have h2 : e.2 = next (s.routes[i]'(by simp at hi; omega)) := by rw [← he]; simp
    rw [h1, h2]
    unfold Rerouted
    split
    · rename_i c
      have mv := (moves_iff cfg v g _).mpr c
      simp only [next, mv, ↓reduceIte]
      refine ⟨?_, ?_, ?_, ne, use⟩ <;> trivial
    · rename_i c
      have mv : moves cfg v g (s.routes[i]'(by simp at hi; omega)) = false := by
        by_contra d
        exact c ((moves_iff cfg v g _).mp (by simpa using d))
      simp [next, mv]
  · exact ⟨s.routes, (moved_none cfg s v g other s.routes).mpr rfl⟩

/-- The admitted steps of a link failure for the current next hop of its
destination: the failure of that gateway with some route choice whose state
fits, or, when no choice fits, the congestion drop that leaves the state as
it is. -/
theorem linkFailureCurrent_admitted (cfg : Config) (s : Machine)
    (f : StackBoundary.LinkFailure)
    (current : s.route f.ipv6 f.destination f.tos = some f.nextHop) (m' : Machine) :
    Admitted cfg s (.linkFailure f) m' ↔
      (∃ routes, Moved cfg s f.ipv6 f.nextHop routes ∧
          m' = s.failedOver f.ipv6 f.nextHop routes ∧ m'.Fits cfg) ∨
        (m' = s ∧ ∀ routes, Moved cfg s f.ipv6 f.nextHop routes →
          ¬ (s.failedOver f.ipv6 f.nextHop routes).Fits cfg) := by
  constructor
  · intro h
    cases h with
    | accept tr room =>
      cases tr with
      | linkFailureStale _ stale => exact absurd current stale
      | linkFailureCurrent _ routes _ moved => exact .inl ⟨routes, moved, rfl, room⟩
    | congested _ _ full =>
      refine .inr ⟨rfl, fun routes moved fits => full ⟨_, ?_, fits⟩⟩
      exact .linkFailureCurrent _ _ routes current moved
  · rintro (⟨routes, moved, rfl, room⟩ | ⟨same, none_⟩)
    · exact .accept (.linkFailureCurrent _ _ routes current moved) room
    · rw [same]
      obtain ⟨routes, moved⟩ := moved_exists cfg s f.ipv6 f.nextHop
      refine .congested trivial ⟨_, .linkFailureCurrent _ _ routes current moved⟩ ?_
      rintro ⟨after, tr, fits⟩
      cases tr with
      | linkFailureStale _ stale => exact stale current
      | linkFailureCurrent _ routes' _ moved' => exact none_ routes' moved' fits

/-- A link failure for a gateway that is not the current next hop of its
destination changes nothing, and nothing else is admitted. -/
theorem linkFailureStale_admitted (cfg : Config) (s : Machine) (f : StackBoundary.LinkFailure)
    (stale : s.route f.ipv6 f.destination f.tos ≠ some f.nextHop) (fits : s.Fits cfg)
    (m' : Machine) :
    Admitted cfg s (.linkFailure f) m' ↔ m' = s := by
  constructor
  · intro h
    cases h with
    | accept tr _ =>
      cases tr with
      | linkFailureStale => rfl
      | linkFailureCurrent _ _ current _ => exact absurd current stale
    | congested => rfl
  · rintro rfl
    exact .accept (.linkFailureStale _ _ stale) fits

/-! ## One gateway for every moving entry

The engine moves every entry through `g` to one replacement `a`
(`choice`). These are the facts its step theorem reads. -/

/-- Entry `r` after the failure of `g`, every moving entry going to `a`. -/
def choice (cfg : Config) (v : Bool) (g a : List UInt8) (r : Route) : Route :=
  if moves cfg v g r then { r with gateway := a } else r

/-- Sending every moving entry to one `a ≠ g` that is `Usable` once `g` is
marked is a route choice. -/
theorem choice_moved (cfg : Config) (s : Machine) (v : Bool) (g a : List UInt8) (ne : a ≠ g)
    (use : Usable cfg (s.markFailed v g) v a) :
    Moved cfg s v g (s.routes.map (choice cfg v g a)) := by
  refine ⟨by simp, fun e mem => ?_⟩
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem mem
  have h1 : e.1 = s.routes[i]'(by simp at hi; omega) := by rw [← he]; simp
  have h2 : e.2 = choice cfg v g a (s.routes[i]'(by simp at hi; omega)) := by rw [← he]; simp
  rw [h1, h2]
  unfold Rerouted
  split
  · rename_i c
    have mv := (moves_iff cfg v g _).mpr c
    simp only [choice, mv, ↓reduceIte]
    refine ⟨?_, ?_, ?_, ne, use⟩ <;> trivial
  · rename_i c
    have mv : moves cfg v g (s.routes[i]'(by simp at hi; omega)) = false := by
      by_contra d
      exact c ((moves_iff cfg v g _).mp (by simpa using d))
    simp [choice, mv]

/-- The notices of that choice: one per moving entry, in order, naming `a`. -/
theorem choice_notices (cfg : Config) (v : Bool) (g a : List UInt8) (ne : a ≠ g) :
    ∀ rs : List Route, (rs.zip (rs.map (choice cfg v g a))).filterMap notice =
      (rs.filter (moves cfg v g)).map (fun r => .routeChanged r.ipv6 r.destination r.tos a)
  | [] => rfl
  | r :: rs => by
    have ih := choice_notices cfg v g a ne rs
    by_cases mv : moves cfg v g r = true
    · have rg : r.gateway = g := ((moves_iff cfg v g r).mp mv).2.1
      have nt : notice (r, choice cfg v g a r) = some (.routeChanged r.ipv6 r.destination r.tos a) := by
        have : ¬ r.gateway = a := by rw [rg]; exact Ne.symm ne
        simp [notice, choice, mv, this]
      simp only [List.map_cons, List.zip_cons_cons, List.filterMap_cons, nt, List.filter_cons, mv,
        ↓reduceIte, ih]
    · have mv' : moves cfg v g r = false := by simpa using mv
      have nt : notice (r, choice cfg v g a r) = none := by simp [notice, choice, mv']
      simp only [List.map_cons, List.zip_cons_cons, List.filterMap_cons, nt, List.filter_cons, mv',
        Bool.false_eq_true, ↓reduceIte, ih]

/-- A failure with the cache as it is: only the mark changes. -/
theorem failedOver_same (s : Machine) (v : Bool) (g : List UInt8) :
    s.failedOver v g s.routes = s.markFailed v g := by
  have none_ : ∀ rs : List Route, (rs.zip rs).filterMap notice = [] := by
    intro rs
    induction rs with
    | nil => rfl
    | cons r rs ih => simp [notice, ih]
  have paths : pathsAfterRoutes s.pathMtu s.routes s.routes = s.pathMtu := by
    unfold pathsAfterRoutes
    conv => rhs; rw [← List.map_id s.pathMtu]
    refine List.map_congr_left (fun e _ => ?_)
    have : s.routes.any (fun r => r.on e.ipv6 e.destination e.tos &&
        !s.routes.any (fun next => next.on e.ipv6 e.destination e.tos &&
          next.gateway == r.gateway)) = false := by
      rw [List.any_eq_false]
      intro r mem
      by_cases on : r.on e.ipv6 e.destination e.tos = true
      · have : s.routes.any (fun next => next.on e.ipv6 e.destination e.tos &&
            next.gateway == r.gateway) = true :=
          List.any_eq_true.mpr ⟨r, mem, by simp [on]⟩
        simp [this]
      · simp [on]
    simp [this]
  have nt : (fun e : Route × Route => if e.1.gateway = e.2.gateway then none else
      some (Output.routeChanged e.2.ipv6 e.2.destination e.2.tos e.2.gateway)) = notice := rfl
  simp only [Machine.failedOver, nt, none_, List.append_nil, paths]
  rfl

/-- Marking `g` failed drops its old marks and adds one. -/
theorem markFailed_storage (s : Machine) (v : Bool) (g : List UInt8) :
    (s.markFailed v g).storage + storageList (fun e => e.2.length) (s.failed.filter (· == (v, g))) =
      s.storage + (1 + g.length) := by
  have split : ∀ fs : List (Bool × List UInt8),
      storageList (fun e => e.2.length) fs =
        storageList (fun e => e.2.length) (fs.filter (· != (v, g))) +
          storageList (fun e => e.2.length) (fs.filter (· == (v, g))) := by
    intro fs
    induction fs with
    | nil => simp [storageList_nil]
    | cons x xs ih =>
      by_cases e : x = (v, g)
      · subst e
        simp only [List.filter_cons, bne_self_eq_false, beq_self_eq_true, Bool.false_eq_true,
          ↓reduceIte, storageList_cons, ih]
        omega
      · have ne : (x != (v, g)) = true := by simpa using e
        have ne' : (x == (v, g)) = false := by simpa using e
        simp only [List.filter_cons, ne, ne', Bool.false_eq_true, ↓reduceIte, storageList_cons, ih]
        omega
  have sp := split s.failed
  simp only [Machine.markFailed, Machine.storage, storageList_append, storageList_cons,
    storageList_nil, sp]
  omega

/-- State `s` with every entry that moves when `g` fails sent to `a`: the
notices queued, the entries moved, the paths voided. The failed list is
left as it is. -/
def Machine.movedTo (s : Machine) (cfg : Config) (v : Bool) (g a : List UInt8) : Machine :=
  { s with
    received := s.received ++ (s.routes.filter (moves cfg v g)).map
      (fun r => .routeChanged r.ipv6 r.destination r.tos a)
    routes := s.routes.map (choice cfg v g a)
    pathMtu := voided cfg v g s.routes s.pathMtu }

/-- The failure of `g` with every moving entry sent to `a` is the marked
state with those entries moved. -/
theorem failedOver_choice (cfg : Config) (s : Machine) (v : Bool) (g a : List UInt8) (ne : a ≠ g)
    (use : Usable cfg (s.markFailed v g) v a) :
    s.failedOver v g (s.routes.map (choice cfg v g a)) = (s.markFailed v g).movedTo cfg v g a := by
  obtain ⟨len, each⟩ := choice_moved cfg s v g a ne use
  have paths := pathsAfterRoutes_moves cfg (s.markFailed v g) v g s.pathMtu s.routes _ len each
  have nt : (fun e : Route × Route => if e.1.gateway = e.2.gateway then none else
      some (Output.routeChanged e.2.ipv6 e.2.destination e.2.tos e.2.gateway)) = notice := rfl
  simp only [Machine.failedOver, nt, choice_notices cfg v g a ne, paths]
  rfl

/-- Moving the entries costs their notices: each one row, the destination
and the new gateway, which is as long as `g`. Moved entries and voided
paths keep their storage. -/
theorem movedTo_storage (s : Machine) (cfg : Config) (v : Bool) (g a : List UInt8)
    (alen : a.length = g.length) :
    (s.movedTo cfg v g a).storage =
      s.storage + storageList (fun r => r.destination.length + a.length)
        (s.routes.filter (moves cfg v g)) := by
  have notices : ∀ rs : List Route,
      storageList Output.storage (rs.map (fun r => .routeChanged r.ipv6 r.destination r.tos a)) =
        storageList (fun r => r.destination.length + a.length) rs := by
    intro rs
    induction rs with
    | nil => rfl
    | cons r rs ih => simp only [List.map_cons, storageList_cons, ih, Output.storage]
  have routes : ∀ rs : List Route,
      storageList (fun r => r.destination.length + r.gateway.length) (rs.map (choice cfg v g a)) =
        storageList (fun r => r.destination.length + r.gateway.length) rs := by
    intro rs
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.map_cons, storageList_cons, ih, choice]
      split
      · rename_i mv
        have rg : r.gateway = g := ((moves_iff cfg v g r).mp mv).2.1
        simp [rg, alen]
      · rfl
  have paths : ∀ ps : List PathMtu,
      storageList (fun p => p.source.length + p.destination.length) (voided cfg v g s.routes ps) =
        storageList (fun p => p.source.length + p.destination.length) ps := by
    intro ps
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      unfold voided at ih ⊢
      simp only [List.map_cons, storageList_cons, ih]
      split <;> rfl
  simp only [Machine.movedTo, Machine.storage, storageList_append, notices, routes, paths]
  omega

/-! ## A Redirect

`Machine.redirect` moves the entries a Redirect names to the new gateway,
queues a notice for each whose gateway changes, voids the pending probes of
their paths and drops the sender's failed mark. Its cost against the state
before (`redirect_storage`, `redirect_rows`), and the admitted steps for a
Redirect (`redirect_admitted`). -/

/-- An entry after the Redirect: named, it takes the new gateway. -/
def redirectTo (v : Bool) (sender destination : List UInt8) (tos : Option Nat)
    (gateway : List UInt8) (r : Route) : Route :=
  if r.redirected v sender destination tos then { r with gateway := gateway } else r

/-- The Path MTU entries after a change `f` of the route cache `rs`: an
entry that an entry whose gateway changed is for loses its pending probe. -/
def clearedPaths (rs : List Route) (f : Route → Route) (paths : List PathMtu) :
    List PathMtu :=
  paths.map (fun e =>
    if rs.any (fun r => r.on e.ipv6 e.destination e.tos && (f r).gateway != r.gateway) then
      { e with probeMtu := none } else e)

/-- On a cache with one entry per key, a change that keeps every entry's key
voids exactly the paths an entry whose gateway changed is for (RFC 1191 6.3,
RFC 8201 5.2). -/
theorem pathsAfterRoutes_map (paths : List PathMtu) (rs : List Route) (f : Route → Route)
    (keys : ∀ r, (f r).ipv6 = r.ipv6 ∧ (f r).destination = r.destination ∧ (f r).tos = r.tos)
    (one : (rs.map (fun r => (r.ipv6, r.destination, r.tos))).Nodup) :
    pathsAfterRoutes paths rs (rs.map f) = clearedPaths rs f paths := by
  unfold pathsAfterRoutes clearedPaths
  refine List.map_congr_left (fun e _ => ?_)
  have fon : ∀ n, (f n).on e.ipv6 e.destination e.tos = n.on e.ipv6 e.destination e.tos := by
    intro n
    obtain ⟨a, b, c⟩ := keys n
    simp only [Route.on, a, b, c]
  have pt : ∀ r ∈ rs, (r.on e.ipv6 e.destination e.tos &&
      !(rs.map f).any (fun next => next.on e.ipv6 e.destination e.tos &&
        next.gateway == r.gateway)) =
      (r.on e.ipv6 e.destination e.tos && (f r).gateway != r.gateway) := by
    intro r mem
    by_cases on : r.on e.ipv6 e.destination e.tos = true
    · have uniq : ∀ n ∈ rs, n.on e.ipv6 e.destination e.tos = true → n = r := by
        intro n nmem non
        refine List.inj_on_of_nodup_map one nmem mem ?_
        simp only [Route.on, Bool.and_eq_true, beq_iff_eq] at on non
        simp only [non.1.1, non.1.2, non.2, on.1.1, on.1.2, on.2]
      have any : (rs.map f).any (fun next => next.on e.ipv6 e.destination e.tos &&
          next.gateway == r.gateway) = ((f r).gateway == r.gateway) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_map, List.any_eq_true, Function.comp_apply, Bool.and_eq_true,
          beq_iff_eq]
        constructor
        · rintro ⟨n, nmem, non, ng⟩
          rw [fon n] at non
          rw [uniq n nmem non] at ng
          exact ng
        · intro h
          exact ⟨r, mem, by rw [fon r]; exact on, h⟩
      rw [any, on]
      by_cases g : (f r).gateway = r.gateway
      · simp [g]
      · have g' : ((f r).gateway == r.gateway) = false := beq_eq_false_iff_ne.mpr g
        simp [g', g]
    · have on' : r.on e.ipv6 e.destination e.tos = false := by simpa using on
      simp [on']
  have cond : rs.any (fun r => r.on e.ipv6 e.destination e.tos &&
        !(rs.map f).any (fun next => next.on e.ipv6 e.destination e.tos &&
          next.gateway == r.gateway)) =
      rs.any (fun r => r.on e.ipv6 e.destination e.tos && (f r).gateway != r.gateway) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    constructor
    · rintro ⟨r, mem, h⟩
      exact ⟨r, mem, (pt r mem) ▸ h⟩
    · rintro ⟨r, mem, h⟩
      exact ⟨r, mem, (pt r mem).symm ▸ h⟩
  rw [cond]

/-- An entry's gateway changes under the Redirect exactly when the Redirect
names it and its gateway is not the new one. -/
theorem redirectTo_changes (v : Bool) (sender destination : List UInt8) (tos : Option Nat)
    (gateway : List UInt8) (r : Route) :
    ((redirectTo v sender destination tos gateway r).gateway != r.gateway) =
      (r.redirected v sender destination tos && r.gateway != gateway) := by
  unfold redirectTo
  by_cases h : r.redirected v sender destination tos = true
  · simp only [h, ↓reduceIte, Bool.true_and]
    rw [Bool.eq_iff_iff]
    simp only [bne_iff_ne, ne_eq]
    exact ⟨fun a b => a b.symm, fun a b => a b.symm⟩
  · have h' : r.redirected v sender destination tos = false := by simpa using h
    simp [h']

/-- The Redirect's state, spelled with `redirectTo` and `clearedPaths`. -/
theorem redirect_eq (s : Machine) (v : Bool) (sender destination : List UInt8)
    (tos : Option Nat) (gateway : List UInt8)
    (one : (s.routes.map (fun r => (r.ipv6, r.destination, r.tos))).Nodup) :
    s.redirect v sender destination tos gateway =
      { s with
        received := s.received ++ (s.routes.filter (fun r =>
          r.redirected v sender destination tos && r.gateway != gateway)).map (fun r =>
            .routeChanged v r.destination r.tos gateway)
        routes := s.routes.map (redirectTo v sender destination tos gateway)
        pathMtu := clearedPaths s.routes (redirectTo v sender destination tos gateway) s.pathMtu
        failed := s.failed.filter (· != (v, sender)) } := by
  have keys : ∀ r, (redirectTo v sender destination tos gateway r).ipv6 = r.ipv6 ∧
      (redirectTo v sender destination tos gateway r).destination = r.destination ∧
      (redirectTo v sender destination tos gateway r).tos = r.tos := by
    intro r; unfold redirectTo; split <;> simp
  have paths := pathsAfterRoutes_map s.pathMtu s.routes _ keys one
  have rt : (fun r : Route => if r.redirected v sender destination tos then
      { r with gateway := gateway } else r) = redirectTo v sender destination tos gateway := rfl
  simp only [Machine.redirect, rt, paths]

/-- What the Redirect costs: one notice per entry whose gateway changes,
less the sender's old failed marks. The moved entries keep their storage
when the new gateway is as long as each named entry's gateway. -/
theorem redirect_storage (s : Machine) (v : Bool) (sender destination : List UInt8)
    (tos : Option Nat) (gateway : List UInt8)
    (one : (s.routes.map (fun r => (r.ipv6, r.destination, r.tos))).Nodup)
    (glen : ∀ r ∈ s.routes, r.redirected v sender destination tos = true →
      r.gateway.length = gateway.length) :
    (s.redirect v sender destination tos gateway).storage +
        storageList (fun e => e.2.length) (s.failed.filter (· == (v, sender))) =
      s.storage + storageList (fun r => r.destination.length + gateway.length)
        (s.routes.filter (fun r =>
          r.redirected v sender destination tos && r.gateway != gateway)) := by
  have notices : ∀ rs : List Route,
      storageList Output.storage (rs.map (fun r => .routeChanged v r.destination r.tos gateway)) =
        storageList (fun r => r.destination.length + gateway.length) rs := by
    intro rs
    induction rs with
    | nil => rfl
    | cons r rs ih => simp only [List.map_cons, storageList_cons, ih, Output.storage]
  have routes : ∀ rs : List Route, (∀ r ∈ rs, r.redirected v sender destination tos = true →
        r.gateway.length = gateway.length) →
      storageList (fun r => r.destination.length + r.gateway.length)
          (rs.map (redirectTo v sender destination tos gateway)) =
        storageList (fun r => r.destination.length + r.gateway.length) rs := by
    intro rs
    induction rs with
    | nil => intro _; rfl
    | cons r rs ih =>
      intro gl
      simp only [List.map_cons, storageList_cons, ih (fun x hx => gl x (by simp [hx])), redirectTo]
      split
      · rename_i h
        simp [gl r (by simp) h]
      · rfl
  have paths : ∀ ps : List PathMtu,
      storageList (fun p => p.source.length + p.destination.length)
          (clearedPaths s.routes (redirectTo v sender destination tos gateway) ps) =
        storageList (fun p => p.source.length + p.destination.length) ps := by
    intro ps
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      unfold clearedPaths at ih ⊢
      simp only [List.map_cons, storageList_cons, ih]
      split <;> rfl
  have split : storageList (fun e => e.2.length) s.failed =
      storageList (fun e => e.2.length) (s.failed.filter (· != (v, sender))) +
        storageList (fun e => e.2.length) (s.failed.filter (· == (v, sender))) := by
    generalize s.failed = fs
    induction fs with
    | nil => simp [storageList_nil]
    | cons x xs ih =>
      by_cases e : x = (v, sender)
      · subst e
        simp only [List.filter_cons, bne_self_eq_false, beq_self_eq_true, Bool.false_eq_true,
          ↓reduceIte, storageList_cons, ih]
        omega
      · have ne : (x != (v, sender)) = true := by simpa using e
        have ne' : (x == (v, sender)) = false := by simpa using e
        simp only [List.filter_cons, ne, ne', Bool.false_eq_true, ↓reduceIte, storageList_cons, ih]
        omega
  rw [redirect_eq s v sender destination tos gateway one]
  simp only [Machine.storage, storageList_append, notices, routes s.routes glen, paths, split]
  omega

/-- The Redirect's rows: the notices are added to the upper queue, the
failed list loses the sender, every other count is unchanged. -/
theorem redirect_rows (s : Machine) (v : Bool) (sender destination : List UInt8)
    (tos : Option Nat) (gateway : List UInt8)
    (one : (s.routes.map (fun r => (r.ipv6, r.destination, r.tos))).Nodup) :
    (s.redirect v sender destination tos gateway).received.length = s.received.length +
        (s.routes.filter (fun r =>
          r.redirected v sender destination tos && r.gateway != gateway)).length ∧
      (s.redirect v sender destination tos gateway).transmitted = s.transmitted ∧
      (s.redirect v sender destination tos gateway).icmpTransmitted = s.icmpTransmitted ∧
      (s.redirect v sender destination tos gateway).delivered = s.delivered ∧
      (s.redirect v sender destination tos gateway).slots = s.slots ∧
      (s.redirect v sender destination tos gateway).recent = s.recent ∧
      (s.redirect v sender destination tos gateway).pathMtu.length = s.pathMtu.length ∧
      (s.redirect v sender destination tos gateway).routes.length = s.routes.length ∧
      (s.redirect v sender destination tos gateway).failed.length ≤ s.failed.length := by
  rw [redirect_eq s v sender destination tos gateway one]
  simp only [List.length_append, List.length_map, clearedPaths, true_and]
  exact List.length_filter_le _ _

/-- The admitted steps for a Redirect: a valid one is the state
`Machine.redirect` leaves, when it fits; an invalid one is discarded. -/
theorem redirect_admitted (cfg : Config) (s : Machine) (v : Bool) (sender destination : List UInt8)
    (tos : Option Nat) (gateway : List UInt8) (m' : Machine) :
    Admitted cfg s (.redirect v sender destination tos gateway) m' ↔
      (RedirectValid cfg s v sender destination tos gateway ∧
        m' = s.redirect v sender destination tos gateway ∧ m'.Fits cfg) ∨
      (¬ RedirectValid cfg s v sender destination tos gateway ∧ m' = s ∧ s.Fits cfg) := by
  constructor
  · intro h
    cases h with
    | accept tr room =>
      cases tr with
      | redirect _ _ _ _ _ ok => exact .inl ⟨ok, rfl, room⟩
      | redirectBad _ _ _ _ _ bad => exact .inr ⟨bad, rfl, room⟩
    | congested lower => exact lower.elim
  · rintro (⟨ok, rfl, room⟩ | ⟨bad, rfl, room⟩)
    · exact .accept (.redirect _ _ _ _ _ _ ok) room
    · exact .accept (.redirectBad _ _ _ _ _ _ bad) room

end IpSpec

#print axioms IpSpec.choice_moved
#print axioms IpSpec.choice_notices
#print axioms IpSpec.failedOver_same
#print axioms IpSpec.markFailed_storage
#print axioms IpSpec.failedOver_choice
#print axioms IpSpec.movedTo_storage
#print axioms IpSpec.moved_exists
#print axioms IpSpec.linkFailureCurrent_admitted
#print axioms IpSpec.linkFailureStale_admitted
#print axioms IpSpec.adviseNegative_admitted
#print axioms IpSpec.advise_direct_admitted
#print axioms IpSpec.rerouted_cost
#print axioms IpSpec.pathsAfterRoutes_moves
#print axioms IpSpec.failedOver_cost
#print axioms IpSpec.failedOver_fits_iff
#print axioms IpSpec.moved_none
#print axioms IpSpec.pathsAfterRoutes_map
#print axioms IpSpec.redirect_storage
#print axioms IpSpec.redirect_rows
#print axioms IpSpec.redirect_admitted
