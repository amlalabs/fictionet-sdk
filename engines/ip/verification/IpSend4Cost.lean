import IpEngineSpec

/-! # Every whole IPv4 send of a request costs the same

`Transition.send4` leaves the host three choices: the Identification of a
datagram with Don't Fragment set (RFC 6864 4.1, any value), and, for a
remote destination with no route cache entry, which usable default gateway
the new entry names (RFC 1122 3.3.1.2). `sent4` is the successor state of
one choice. `sent4_fits_iff`: on a state whose route cache gateways and
configured IPv4 defaults are IPv4 addresses, every two choices for one
request have successors that fit alike. So an engine that checks the room
of its own choice decides the room of every choice, and a refusal for room
refuses them all. -/

namespace IpSpec

open FictionetSpec.Ip (v4DF)

/-- The state after `Transition.send4` with octets `bytes`, next hop `hop`
and route cache `routes`. -/
def Machine.sent4 (cfg : Config) (s : Machine) (req : Send) (bytes hop : List UInt8)
    (routes : List Route) : Machine :=
  { s with transmitted := s.transmitted ++ [⟨hop, bytes⟩], recent := remember cfg s req bytes,
           routes := routes, sent := s.record cfg false [bytes] }

theorem storageList_append_one {α : Type} (f : α → Nat) (xs : List α) (a : α) :
    storageList f (xs ++ [a]) = storageList f xs + (1 + f a) := by
  simp [storageList, Admission.charge]

/-- Keeping the newest `n` of a list with its last entry swapped for one of
the same size costs the same. -/
theorem storageList_keepNewest_last {α : Type} (f : α → Nat) (n : Nat) (xs : List α) (a b : α)
    (same : f a = f b) :
    storageList f (keepNewest n (xs ++ [a])) = storageList f (keepNewest n (xs ++ [b])) ∧
      (keepNewest n (xs ++ [a])).length = (keepNewest n (xs ++ [b])).length := by
  unfold keepNewest
  simp only [List.length_append, List.length_singleton]
  by_cases k : xs.length + 1 - n ≤ xs.length
  · rw [List.drop_append_of_le_length k, List.drop_append_of_le_length k]
    simp [storageList_append_one, same]
  · have da : (xs ++ [a]).drop (xs.length + 1 - n) = [] :=
      List.drop_eq_nil_of_le (by simp; omega)
    have db : (xs ++ [b]).drop (xs.length + 1 - n) = [] :=
      List.drop_eq_nil_of_le (by simp; omega)
    rw [da, db]
    exact ⟨rfl, rfl⟩

theorem record_one_same (cfg : Config) (s : Machine) (p q : List UInt8) (len : p.length = q.length) :
    storageList (fun x => x.bytes.length) (s.record cfg false [p]) =
        storageList (fun x => x.bytes.length) (s.record cfg false [q]) ∧
      (s.record cfg false [p]).length = (s.record cfg false [q]).length := by
  unfold Machine.record
  by_cases d : cfg.discover4 = true
  · simp only [Bool.false_eq_true, ↓reduceIte, d, List.map_cons, List.map_nil]
    exact storageList_keepNewest_last _ _ _ _ _ (by simp [len])
  · simp only [Bool.false_eq_true, ↓reduceIte, d]
    simp

theorem remember_same (cfg : Config) (s : Machine) (req : Send) (p q : List UInt8)
    (df : v4DF p = v4DF q) :
    storageList (fun e => e.1.storage) (remember cfg s req p) =
        storageList (fun e => e.1.storage) (remember cfg s req q) ∧
      (remember cfg s req p).length = (remember cfg s req q).length := by
  unfold remember
  rw [df]
  split
  · exact ⟨rfl, rfl⟩
  · simp [storageList_append_one, Key.storage]

/-- Two choices whose next hops, octets and route caches have the same
sizes, and whose Don't Fragment bits agree, have successors that fit alike. -/
theorem sent4_fits_same (cfg : Config) (s : Machine) (req : Send) (p q hp hq : List UInt8)
    (rp rq : List Route) (len : p.length = q.length) (hop : hp.length = hq.length)
    (df : v4DF p = v4DF q) (rows : rp.length = rq.length)
    (cost : storageList (fun r => r.destination.length + r.gateway.length) rp =
      storageList (fun r => r.destination.length + r.gateway.length) rq) :
    (s.sent4 cfg req p hp rp).Fits cfg ↔ (s.sent4 cfg req q hq rq).Fits cfg := by
  obtain ⟨rs, rl⟩ := record_one_same cfg s p q len
  obtain ⟨ms, ml⟩ := remember_same cfg s req p q df
  have st : (s.sent4 cfg req p hp rp).storage = (s.sent4 cfg req q hq rq).storage := by
    simp only [Machine.storage, Machine.sent4, storageList_append_one, rs, ms, cost, len, hop]
  unfold Machine.Fits
  rw [st]
  simp only [Machine.sent4, List.length_append, List.length_singleton, ml, rows]

/-- Every next hop of an IPv4 destination with four-octet route gateways and
four-octet defaults is four octets, and the route caches the choices leave
have one length and one cost. -/
theorem nextHop4_same {cfg : Config} {s : Machine} {src dst : List UInt8} {tos : Nat}
    (d4 : dst.length = 4)
    (fam : ∀ r ∈ s.routes, r.gateway.length = if r.ipv6 then 16 else 4)
    (defaults : ∀ g ∈ gateways cfg false, g.length = 4)
    {h1 h2 : List UInt8} {r1 r2 : List Route}
    (n1 : NextHop cfg s false src dst tos h1 r1) (n2 : NextHop cfg s false src dst tos h2 r2) :
    h1.length = 4 ∧ h2.length = 4 ∧ r1.length = r2.length ∧
      storageList (fun r => r.destination.length + r.gateway.length) r1 =
        storageList (fun r => r.destination.length + r.gateway.length) r2 := by
  have cachedLen : ∀ g, s.route false dst tos = some g → g.length = 4 := by
    intro g found
    simp only [Machine.route, Option.map_eq_some_iff] at found
    obtain ⟨r, hr, rfl⟩ := found
    have mem := List.mem_of_find?_eq_some hr
    have on := List.find?_some hr
    simp only [Route.on, Bool.and_eq_true, beq_iff_eq] at on
    have := fam r mem
    rw [on.1.1] at this
    simpa using this
  cases n1 with
  | direct here =>
    cases n2 with
    | direct => exact ⟨d4, d4, rfl, rfl⟩
    | cached _ remote => rw [here] at remote; cases remote
    | default _ remote => rw [here] at remote; cases remote
  | cached g remote found =>
    cases n2 with
    | direct here => rw [here] at remote; cases remote
    | cached g' _ found' => exact ⟨cachedLen h1 found, cachedLen h2 found', rfl, rfl⟩
    | default _ _ absent => rw [found] at absent; cases absent
  | default g remote absent usable =>
    cases n2 with
    | direct here => rw [here] at remote; cases remote
    | cached _ _ found => rw [found] at absent; cases absent
    | default g' _ _ usable' =>
      have l1 := defaults h1 usable.1
      have l2 := defaults h2 usable'.1
      refine ⟨l1, l2, by simp, ?_⟩
      simp [storageList_append_one, l1, l2]

/-- RFC 791 3.1: every datagram `Emits4` admits for one request has one
length. -/
theorem emits4_same_length {s : Machine} {r : Send} {p q : List UInt8}
    (hp : Emits4 s r p) (hq : Emits4 s r q) : p.length = q.length :=
  hp.1.trans hq.1.symm

/-- Every two choices of a whole IPv4 send fit alike. -/
theorem sent4_fits_iff {cfg : Config} {s : Machine} {req : Send}
    (d4 : req.destination.length = 4)
    (fam : ∀ r ∈ s.routes, r.gateway.length = if r.ipv6 then 16 else 4)
    (defaults : ∀ g ∈ gateways cfg false, g.length = 4)
    {p q h1 h2 : List UInt8} {r1 r2 : List Route}
    (ep : Emits4 s req p) (eq : Emits4 s req q)
    (n1 : NextHop cfg s false req.source req.destination req.tos h1 r1)
    (n2 : NextHop cfg s false req.source req.destination req.tos h2 r2) :
    (s.sent4 cfg req p h1 r1).Fits cfg ↔ (s.sent4 cfg req q h2 r2).Fits cfg := by
  obtain ⟨l1, l2, rows, cost⟩ := nextHop4_same d4 fam defaults n1 n2
  exact sent4_fits_same cfg s req p q h1 h2 r1 r2 (emits4_same_length ep eq) (l1.trans l2.symm)
    (ep.2.2.2.2.2.1.trans eq.2.2.2.2.2.1.symm) rows cost

/-- A next hop keeps one route cache entry per family, destination and TOS:
a new entry is added only when none matches (`NextHop.default`'s
`absent`). -/
theorem NextHop.routes_nodup {cfg : Config} {s : Machine} {ipv6 : Bool}
    {src dst hop : List UInt8} {tos : Nat} {rs : List Route}
    (h : NextHop cfg s ipv6 src dst tos hop rs)
    (one : (s.routes.map (fun r => (r.ipv6, r.destination, r.tos))).Nodup) :
    (rs.map (fun r => (r.ipv6, r.destination, r.tos))).Nodup := by
  cases h with
  | direct => exact one
  | cached => exact one
  | default g _ absent _ =>
    have none : ∀ r ∈ s.routes, r.on ipv6 dst tos = false := by
      intro r hr
      simp only [Machine.route, Option.map_eq_none_iff, List.find?_eq_none] at absent
      simpa using absent r hr
    rw [List.map_append, List.nodup_append]
    refine ⟨one, by simp, ?_⟩
    intro a ha b hb e
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    subst hb
    have := none r hr
    simp only [Prod.mk.injEq] at e
    simp [Route.on, e.1, e.2.1, e.2.2] at this

/-- A next hop keeps every route cache gateway an address of its entry's
family when the defaults are. -/
theorem NextHop.routes_family {cfg : Config} {s : Machine} {ipv6 : Bool}
    {src dst hop : List UInt8} {tos : Nat} {rs : List Route}
    (h : NextHop cfg s ipv6 src dst tos hop rs)
    (fam : ∀ r ∈ s.routes, r.gateway.length = if r.ipv6 then 16 else 4)
    (defaults : ∀ g ∈ gateways cfg ipv6, g.length = if ipv6 then 16 else 4) :
    ∀ r ∈ rs, r.gateway.length = if r.ipv6 then 16 else 4 := by
  cases h with
  | direct => exact fam
  | cached => exact fam
  | default g _ _ usable =>
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact fam r hr
    · rw [List.mem_singleton.mp hr]
      exact defaults _ usable.1

/-- The storage of `sent4`: the frame, the history, the recent
Identifications and the route cache as they become. -/
theorem sent4_storage_sum (cfg : Config) (s : Machine) (req : Send) (p hop : List UInt8)
    (rs : List Route) :
    (s.sent4 cfg req p hop rs).storage + storageList (fun p => p.bytes.length) s.sent +
        storageList (fun e => e.1.storage) s.recent +
        storageList (fun r => r.destination.length + r.gateway.length) s.routes =
      s.storage + (1 + (hop.length + p.length)) +
        storageList (fun p => p.bytes.length) (s.record cfg false [p]) +
        storageList (fun e => e.1.storage) (remember cfg s req p) +
        storageList (fun r => r.destination.length + r.gateway.length) rs := by
  simp only [Machine.storage, Machine.sent4, storageList_append_one, Frame.nextHop, Frame.bytes]
  omega

theorem storageList_cons {α : Type} (f : α → Nat) (a : α) (xs : List α) :
    storageList f (a :: xs) = 1 + f a + storageList f xs := by
  simp [storageList, Admission.charge]

/-- A Don't Fragment datagram takes no Identification (RFC 6864 4.1). -/
theorem remember_df {cfg : Config} {s : Machine} {req : Send} {p : List UInt8}
    (df : v4DF p = true) : remember cfg s req p = s.recent := by
  simp [remember, df]

end IpSpec

#print axioms IpSpec.sent4_fits_same
#print axioms IpSpec.nextHop4_same
#print axioms IpSpec.sent4_fits_iff
#print axioms IpSpec.NextHop.routes_nodup
#print axioms IpSpec.NextHop.routes_family
#print axioms IpSpec.sent4_storage_sum
#print axioms IpSpec.remember_df
