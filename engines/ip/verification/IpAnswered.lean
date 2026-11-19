import IpSpecDone
import IpGood
import IpReroute

/-!
# Every upper request is answered

Spec-only; this file imports no translation.

The layer above hands the IP engine fourteen kinds of request (`Message.request`).
The engine never throws one away: a request it cannot take now stays with its
giver. So the spec must never leave a request without a step for good. The
statement is `Answered`: from every reachable state, once the neighbors do
their own work (the link takes its frames, the transport takes its outputs
and releases its deliveries, the ICMP queue is sent, the clock moves:
`Served`), the request has an admitted step.

This file states it and proves the parts that hold on the spec as it is:

* the neighbors' pulls always go through and empty both queues
  (`served_pulled`), and a served run keeps `Good`, `Kept` and `Fits`;
* each request kind that needs only room is admitted from a state that has
  that room: the settings (`setTtl_answered`, `setHopLimit_answered`), the
  size and source queries (`maxSizes_answered`, `sourceFor_answered`), a probe
  result (`probeSucceeded_answered`), a release (`release_answered`), a
  Redirect (`redirect_answered`), advice (`advise_answered`), and the two
  refusals that carry the request's octets (`refuse_answered`,
  `probeRefused_answered`).

`Answered` itself does not hold on the spec as it is. The requests with no
admitted step after any served run are listed on the IP ledger (I16, 03:58)
with the spec line proposed for each; the premises of the theorems below name
the room each of them is missing.
-/

namespace IpSpec

/-! ## The statement -/

/-- The neighbors' own work: the transport takes an output or releases a
delivery, the link takes a frame, the oldest ICMP message is sent, the clock
moves. -/
def Message.served : Message → Prop
  | .takeReceived | .takeTransmitted | .emitIcmp | .tick _ | .releaseDelivery _ => True
  | _ => False

/-- The requests of the layer above (RFC 1122 3.4 and the Path MTU and route
services beside it). -/
def Message.request : Message → Prop
  | .send _ | .probe _ _ | .portUnreachable4 _ _ | .portUnreachable6 _ _
  | .releaseDelivery _ | .setTtl _ | .setHopLimit _ | .maxSizes _ _ _ _
  | .probeSucceeded _ _ _ _ _ | .sourceFor _ _ _ | .redirect _ _ _ _ _
  | .advise _ _ _ _ _ => True
  | _ => False

/-- A request the transport may make in state `s`: any of the fourteen kinds,
and one that names a delivery names one the transport holds. -/
def Asks (s : Machine) : Message → Prop
  | .releaseDelivery d => d ∈ s.delivered
  | .portUnreachable4 p _ => ∃ d ∈ s.delivered, d.invoking = p
  | .portUnreachable6 p _ => ∃ d ∈ s.delivered, d.invoking = p
  | m => m.request

/-- One admitted step of the neighbors' own work. -/
inductive ServedStep (cfg : Config) : Machine → Message → Machine → Prop where
  | mk {s : Machine} {m : Message} {s' : Machine} (served : m.served)
      (step : Admitted cfg s m s') : ServedStep cfg s m s'

/-- A run of the neighbors' own work. -/
abbrev Served (cfg : Config) (s : Machine) : Machine → Prop :=
  Admission.Steps (ServedStep cfg) s

/-- The storage no neighbor and no clock value releases: the Path MTU
estimates, the route cache and the failed marks. -/
def Machine.cached (s : Machine) : Nat :=
  storageList (fun p : PathMtu => p.source.length + p.destination.length) s.pathMtu +
  storageList (fun r : Route => r.destination.length + r.gateway.length) s.routes +
  storageList (fun e : Bool × List UInt8 => e.2.length) s.failed

/-- Every upper request is answered: in every state the engine reaches, for
every request the transport may make, the neighbors' own work leads to a
state in which the request has an admitted step. -/
def Answered (cfg : Config) : Prop :=
  ∀ (s : Machine) (msg : Message), Good cfg s → Kept cfg s → Asks s msg →
    ∃ s' after, Served cfg s s' ∧ Admitted cfg s' msg after

/-! ## Served runs -/

theorem Served.fits {cfg : Config} {s s' : Machine} (run : Served cfg s s')
    (fits : s.Fits cfg) : s'.Fits cfg := by
  induction run with
  | refl => exact fits
  | step a _ next ih =>
    cases next with
    | mk _ st => exact st.fits ih

theorem Served.good_kept {cfg : Config} (valid : cfg.Valid) {s s' : Machine}
    (run : Served cfg s s') (good : Good cfg s) (kept : Kept cfg s) :
    Good cfg s' ∧ Kept cfg s' := by
  induction run with
  | refl => exact ⟨good, kept⟩
  | step a _ next ih =>
    cases next with
    | mk _ st => exact ⟨Good.admitted valid ih.1 ih.2 st, Kept.admitted valid ih.1 ih.2 st⟩

/-- A served run is a run of admitted steps. -/
theorem Served.admitted {cfg : Config} {s s' : Machine} (run : Served cfg s s') :
    AdmittedRun cfg s s' := by
  induction run with
  | refl => exact .refl
  | step a _ next ih =>
    cases next with
    | mk _ st => exact .step a ih st

theorem steps_head {σ α : Type} {step : σ → α → σ → Prop} {s mid after : σ} (a : α)
    (first : step s a mid) (rest : Admission.Steps step mid after) :
    Admission.Steps step s after :=
  Admission.Steps.trans (.step a .refl first) rest

/-- The transport can take every queued output. -/
theorem served_received (cfg : Config) :
    ∀ (q : List Output) (s : Machine), s.received = q → s.Fits cfg →
      Served cfg s { s with received := [] }
  | [], s, h, _ => by
    have e : ({ s with received := [] } : Machine) = s := by rw [← h]
    rw [e]
    exact .refl
  | o :: rest, s, h, fits =>
    steps_head .takeReceived (.mk trivial (takeReceived_admitted cfg s o rest h fits))
      (served_received cfg rest { s with received := rest } rfl
        (Interface.fits_receive s o rest h fits))

/-- The link can take every queued frame. -/
theorem served_transmitted (cfg : Config) :
    ∀ (q : List Frame) (s : Machine), s.transmitted = q → s.Fits cfg →
      Served cfg s { s with transmitted := [] }
  | [], s, h, _ => by
    have e : ({ s with transmitted := [] } : Machine) = s := by rw [← h]
    rw [e]
    exact .refl
  | f :: rest, s, h, fits =>
    steps_head .takeTransmitted (.mk trivial (takeTransmitted_admitted cfg s f rest h fits))
      (served_transmitted cfg rest { s with transmitted := rest } rfl
        (Interface.fits_transmit s f rest h fits))

/-- Both neighbors pull until their queues are empty; nothing else changes. -/
theorem served_pulled (cfg : Config) (s : Machine) (fits : s.Fits cfg) :
    Served cfg s { s with received := [], transmitted := [] } := by
  have first := served_received cfg s.received s rfl fits
  have second := served_transmitted cfg s.transmitted { s with received := [] } rfl
    (first.fits fits)
  exact Admission.Steps.trans first second

/-! ## Storage of the answers -/

theorem emit_storage (s : Machine) (o : Output) :
    (s.emit o).storage = s.storage + (1 + o.storage) := by
  simp only [Machine.storage, Machine.emit, storageList_append, storageList_cons,
    storageList_nil]
  omega

/-- An output is queued when the budget has its row and octets and the upper
queue has a row. -/
theorem emit_fits {cfg : Config} {s : Machine} (fits : s.Fits cfg) (o : Output)
    (room : s.storage + (1 + o.storage) ≤ cfg.stateBudget)
    (row : s.received.length < cfg.receivedRows) : (s.emit o).Fits cfg := by
  have st := emit_storage s o
  obtain ⟨_, _, f3, f4, f5, f6, f7, f8, f9, f10⟩ := fits
  unfold Machine.Fits
  refine ⟨by omega, ?_, f3, f4, f5, f6, f7, f8, f9, f10⟩
  show (s.received ++ [o]).length ≤ cfg.receivedRows
  rw [List.length_append, List.length_singleton]
  omega

theorem storageList_map_same {α : Type} (f : α → Nat) (g : α → α) (same : ∀ x, f (g x) = f x)
    (xs : List α) : storageList f (xs.map g) = storageList f xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, storageList_cons, storageList_cons, same, ih]

theorem storageList_eraseIdx_le {α : Type} (f : α → Nat) (xs : List α) (i : Nat) :
    storageList f (xs.eraseIdx i) ≤ storageList f xs := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero =>
      rw [List.eraseIdx_cons_zero, storageList_cons]
      omega
    | succ i =>
      rw [List.eraseIdx_cons_succ, storageList_cons, storageList_cons]
      have := ih i
      omega

theorem eraseIdx_length_le {α : Type} (xs : List α) (i : Nat) :
    (xs.eraseIdx i).length ≤ xs.length := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [List.eraseIdx_cons_succ, List.length_cons, List.length_cons]
      have := ih i
      omega

/-- Forgetting a delivery only releases storage. -/
theorem forget_fits {cfg : Config} {s : Machine} (fits : s.Fits cfg) (i : Nat) :
    (s.forgetDelivery i).Fits cfg := by
  have st : (s.forgetDelivery i).storage ≤ s.storage := by
    have := storageList_eraseIdx_le Delivery.storage s.delivered i
    simp only [Machine.storage, Machine.forgetDelivery]
    omega
  have rows := eraseIdx_length_le s.delivered i
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := fits
  unfold Machine.Fits
  refine ⟨by omega, f2, f3, f4, ?_, f6, f7, f8, f9, f10⟩
  show (s.delivered.eraseIdx i).length ≤ cfg.deliveredRows
  omega

/-! ## Requests that need only room -/

/-- RFC 1122 3.2.1.7: a TTL setting is taken, or refused with one row. -/
theorem setTtl_answered {cfg : Config} {s : Machine} (fits : s.Fits cfg) (v : Nat)
    (room : s.storage + 1 ≤ cfg.stateBudget) (row : s.received.length < cfg.receivedRows) :
    ∃ after, Admitted cfg s (.setTtl v) after := by
  by_cases ok : 0 < v ∧ v ≤ 255
  · exact ⟨_, .accept (.setTtl s v ok) fits⟩
  · exact ⟨_, .accept (.setTtlRefused s v ok)
      (emit_fits fits _ (by show s.storage + (1 + 0) ≤ cfg.stateBudget; omega) row)⟩

theorem setHopLimit_answered {cfg : Config} {s : Machine} (fits : s.Fits cfg) (v : Nat)
    (room : s.storage + 1 ≤ cfg.stateBudget) (row : s.received.length < cfg.receivedRows) :
    ∃ after, Admitted cfg s (.setHopLimit v) after := by
  by_cases ok : v ≤ 255
  · exact ⟨_, .accept (.setHopLimit s v ok) fits⟩
  · exact ⟨_, .accept (.setHopLimitRefused s v (by omega))
      (emit_fits fits _ (by show s.storage + (1 + 0) ≤ cfg.stateBudget; omega) row)⟩

theorem maxSizes_storage (cfg : Config) (s : Machine) (l r : List UInt8) (t : Nat) (v : Bool) :
    (maxSizes cfg s l r t v).storage = 0 := by
  unfold maxSizes
  split <;> rfl

/-- RFC 1122 3.3.3, 3.4 GET_MAXSIZES: answered with one row. -/
theorem maxSizes_answered {cfg : Config} {s : Machine} (fits : s.Fits cfg) (l r : List UInt8)
    (t : Nat) (v : Bool) (room : s.storage + 1 ≤ cfg.stateBudget)
    (row : s.received.length < cfg.receivedRows) :
    ∃ after, Admitted cfg s (.maxSizes l r t v) after :=
  ⟨_, .accept (.maxSizes s l r t v)
    (emit_fits fits _ (by rw [maxSizes_storage]; omega) row)⟩

/-- RFC 1122 3.4 GET_SRCADDR: answered with one row and at most one
address. -/
theorem sourceFor_answered {cfg : Config} {s : Machine} (fits : s.Fits cfg) (r : List UInt8)
    (t : Nat) (v : Bool) (room : s.storage + 17 ≤ cfg.stateBudget)
    (row : s.received.length < cfg.receivedRows) :
    ∃ after, Admitted cfg s (.sourceFor r t v) after := by
  by_cases some : ∃ a, Assignable cfg v a
  · obtain ⟨a, ha⟩ := some
    have len : a.length ≤ 16 := by
      unfold Assignable at ha
      split at ha
      · have := ha.1
        omega
      · have := ha.1
        omega
    exact ⟨_, .accept (.sourceFor s r t v (.some a) ha)
      (emit_fits fits _ (by show s.storage + (1 + a.length) ≤ cfg.stateBudget; omega) row)⟩
  · have none : SourceChoice cfg v .none := fun a ha => some ⟨a, ha⟩
    exact ⟨_, .accept (.sourceFor s r t v .none none)
      (emit_fits fits _ (by show s.storage + (1 + 0) ≤ cfg.stateBudget; omega) row)⟩

theorem probeSucceeded_storage (s : Machine) (v : Bool) (src d : List UInt8) (t m : Nat) :
    (s.probeSucceeded v src d t m).storage = s.storage + (1 + (src.length + d.length)) := by
  have paths := storageList_map_same
    (fun p : PathMtu => p.source.length + p.destination.length)
    (fun e : PathMtu =>
      if e.on v src d t then
        { e with mtu := m, lastIncrease := some s.now, probeMtu := none } else e)
    (by intro x; split <;> rfl) s.pathMtu
  simp only [Machine.storage, Machine.probeSucceeded, storageList_append, storageList_cons,
    storageList_nil, Output.storage, paths]
  omega

/-- A confirmed probe is recorded with one notice, or refused with one row. -/
theorem probeSucceeded_answered {cfg : Config} {s : Machine} (fits : s.Fits cfg) (v : Bool)
    (src d : List UInt8) (t m : Nat)
    (room : s.storage + (1 + (src.length + d.length)) ≤ cfg.stateBudget)
    (row : s.received.length < cfg.receivedRows) :
    ∃ after, Admitted cfg s (.probeSucceeded v src d t m) after := by
  by_cases ok : ProbeSucceeded cfg s v src d t m
  · have st := probeSucceeded_storage s v src d t m
    obtain ⟨_, _, f3, f4, f5, f6, f7, f8, f9, f10⟩ := fits
    refine ⟨_, .accept (.probeSucceeded s v src d t m ok) ?_⟩
    unfold Machine.Fits
    refine ⟨by omega, ?_, f3, f4, f5, f6, f7, ?_, f9, f10⟩
    · show (s.received ++ [Output.pathMtuChanged v src d (routeTos v t) m]).length ≤
        cfg.receivedRows
      rw [List.length_append, List.length_singleton]
      omega
    · show (s.pathMtu.map _).length ≤ cfg.pathRows
      rw [List.length_map]
      exact f8
  · exact ⟨_, .accept (.probeSucceededRefused s v src d t m ok)
      (emit_fits fits _ (by show s.storage + (1 + 0) ≤ cfg.stateBudget; omega) row)⟩

/-- A release of a held delivery is always taken. -/
theorem release_answered {cfg : Config} {s : Machine} (fits : s.Fits cfg) (d : Delivery)
    (held : d ∈ s.delivered) : ∃ after, Admitted cfg s (.releaseDelivery d) after := by
  obtain ⟨i, hi, eq⟩ := List.getElem_of_mem held
  have context : s.delivered[i]? = some d := by rw [List.getElem?_eq_getElem hi, eq]
  exact ⟨_, .accept (.releaseDelivery s d i context) (forget_fits fits i)⟩

/-- RFC 1122 3.4: a send that can go neither whole nor in fragments is
refused with its octets, when the budget has room for them. -/
theorem refuse_answered {cfg : Config} {s : Machine} (fits : s.Fits cfg) (req : Send)
    (bad : ¬ Sendable4 cfg s req ∧ ¬ Sendable6 cfg s req) (whole : ¬ Fragmentable4 cfg s req)
    (whole6 : ¬ Fragmentable6 cfg s req)
    (room : s.storage + (1 + req.storage) ≤ cfg.stateBudget)
    (row : s.received.length < cfg.receivedRows) :
    ∃ after, Admitted cfg s (.send req) after :=
  ⟨_, .accept (.refuse s req bad whole whole6) (emit_fits fits _ room row)⟩

theorem probeRefused_answered {cfg : Config} {s : Machine} (fits : s.Fits cfg) (req : Send)
    (mtu : Nat) (bad : ¬ ProbeSendable cfg s req mtu)
    (room : s.storage + (1 + req.storage) ≤ cfg.stateBudget)
    (row : s.received.length < cfg.receivedRows) :
    ∃ after, Admitted cfg s (.probe req mtu) after :=
  ⟨_, .accept (.probeRefused s req mtu bad) (emit_fits fits _ room row)⟩

/-- RFC 1122 3.2.2.2, RFC 4861 8.3: a Redirect is taken when the upper queue
and the budget hold one notice for each entry whose gateway changes; an
invalid one is discarded. -/
theorem redirect_answered {cfg : Config} {s : Machine} (good : Good cfg s) (v : Bool)
    (sender d : List UInt8) (t : Option Nat) (g : List UInt8)
    (room : s.storage + storageList (fun r : Route => r.destination.length + g.length)
      (s.routes.filter (fun r => r.redirected v sender d t && r.gateway != g)) ≤
        cfg.stateBudget)
    (rows : s.received.length +
      (s.routes.filter (fun r => r.redirected v sender d t && r.gateway != g)).length ≤
        cfg.receivedRows) :
    ∃ after, Admitted cfg s (.redirect v sender d t g) after := by
  by_cases ok : RedirectValid cfg s v sender d t g
  · have glen : ∀ r ∈ s.routes, r.redirected v sender d t = true →
        r.gateway.length = g.length := by
      intro r mem red
      have fam := good.routeFamily r mem
      have rv : r.ipv6 = v := by
        unfold Route.redirected at red
        simp only [Bool.and_eq_true, beq_iff_eq] at red
        exact red.1.1.1
      rw [fam, ok.2.2, rv]
    have st := redirect_storage s v sender d t g good.oneRoute glen
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := redirect_rows s v sender d t g good.oneRoute
    obtain ⟨_, _, f3, f4, f5, f6, f7, f8, f9, f10⟩ := good.fits
    refine ⟨_, .accept (.redirect s v sender d t g ok) ?_⟩
    unfold Machine.Fits
    refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_, by omega, by omega, by omega⟩
    · rw [r2]; exact f3
    · rw [r3]; exact f4
    · rw [r4]; exact f5
    · rw [r5]; exact f6
    · rw [r6]; exact f7
  · exact ⟨_, .accept (.redirectBad s v sender d t g ok) good.fits⟩

/-- The gateway of a route cache entry is an address of the family asked
for. -/
theorem route_length {cfg : Config} {s : Machine} (good : Good cfg s) {v : Bool}
    {r : List UInt8} {t : Nat} {g : List UInt8} (found : s.route v r t = some g) :
    g.length = if v then 16 else 4 := by
  unfold Machine.route at found
  cases hf : s.routes.find? (·.on v r t) with
  | none =>
    rw [hf] at found
    cases found
  | some e =>
    rw [hf] at found
    have eg : e.gateway = g := by simpa using found
    have fam := good.routeFamily e (List.mem_of_find?_eq_some hf)
    have on := List.find?_some hf
    have ev : e.ipv6 = v := by
      unfold Route.on at on
      simp only [Bool.and_eq_true, beq_iff_eq] at on
      exact on.1.1
    rw [← eg, fam, ev]

/-- RFC 1122 3.4 ADVISE_DELIVPROB. Advice about a destination with no entry
changes nothing; positive advice only clears marks. Negative advice about
gateway `g` is taken when the budget and the upper queue hold the new mark
and one notice for each entry that moves, and the table of failed marks has
a row for the mark. -/
theorem advise_answered {cfg : Config} (valid : cfg.Valid) {s : Machine} (good : Good cfg s)
    (v sense : Bool) (l r : List UInt8) (t : Nat)
    (room : ∀ g, s.route v r t = some g → sense = false →
      s.storage + (1 + g.length) +
        storageList (fun e : Route => e.destination.length + g.length)
          (s.routes.filter (moves cfg v g)) ≤ cfg.stateBudget ∧
      s.received.length + (s.routes.filter (moves cfg v g)).length ≤ cfg.receivedRows ∧
      (s.failed.filter (· != (v, g))).length < cfg.failedRows) :
    ∃ after, Admitted cfg s (.advise v sense l r t) after := by
  cases found : s.route v r t with
  | none => exact ⟨s, .accept (.adviseDirect s v sense l r t found) good.fits⟩
  | some g =>
    cases sense with
    | true =>
      obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := good.fits
      have st := storageList_filter (fun e : Bool × List UInt8 => e.2.length)
        (· != (v, g)) s.failed
      have rows := List.length_filter_le (· != (v, g)) s.failed
      refine ⟨_, .accept (.advisePositive s v l r t g found) ?_⟩
      unfold Machine.Fits
      refine ⟨?_, f2, f3, f4, f5, f6, f7, f8, f9, ?_⟩
      · simp only [Machine.storage] at f1 ⊢
        omega
      · show (s.failed.filter (· != (v, g))).length ≤ cfg.failedRows
        omega
    | false =>
      obtain ⟨budget, rows, mark⟩ := room g found rfl
      have glen := route_length good found
      have hg : ∀ g' ∈ gateways cfg v, g'.length = g.length := by
        intro g' mem
        rw [glen]
        cases v with
        | false => simpa using valid.gateways.1 g' (by simpa [gateways] using mem)
        | true => simpa using valid.gateways.2 g' (by simpa [gateways] using mem)
      obtain ⟨routes, moved⟩ := moved_exists cfg s v g
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, _, _, _, c13⟩ :=
        failedOver_cost cfg s v g hg routes moved
      obtain ⟨_, _, f3, f4, f5, f6, f7, f8, f9, _⟩ := good.fits
      refine ⟨_, (adviseNegative_admitted cfg s v l r t g found _).2 ⟨routes, moved, rfl, ?_⟩⟩
      unfold Machine.Fits
      refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, by omega, ?_⟩
      · rw [c5]; exact f3
      · rw [c6]; exact f4
      · rw [c7]; exact f5
      · rw [c8]; exact f6
      · rw [c9]; exact f7
      · rw [c3]
        unfold voided
        rw [List.length_map]
        exact f8
      · rw [c4, List.length_append, List.length_singleton]
        omega

end IpSpec

#print axioms IpSpec.served_pulled
#print axioms IpSpec.Served.good_kept
#print axioms IpSpec.setTtl_answered
#print axioms IpSpec.setHopLimit_answered
#print axioms IpSpec.maxSizes_answered
#print axioms IpSpec.sourceFor_answered
#print axioms IpSpec.probeSucceeded_answered
#print axioms IpSpec.release_answered
#print axioms IpSpec.refuse_answered
#print axioms IpSpec.probeRefused_answered
#print axioms IpSpec.redirect_answered
#print axioms IpSpec.advise_answered
