import IpEngineSpec

/-!
# The deadline of the IP engine

The earliest moment at which a later clock alone makes the engine do
something, and the proof that it is exactly that moment.

`Machine.tick` writes the clock and the two error credits on every tick.
Besides those it does four things, each at a moment the state names:

| What | When | Source |
| --- | --- | --- |
| An Identification is released | its `recent` row's time (taken + one MDL) | RFC 6864 4.3 |
| A sent packet is released | `SentPacket.expires` (sent + two MDLs) | RFC 8201 5.2 |
| A reassembly is removed, with its Time Exceeded report | `first + timeout` | RFC 1122 3.3.2; RFC 8200 4.5 |
| A Path MTU aging notice is queued | the next multiple of the aging interval after the row's base | RFC 1191 6.3; RFC 8201 5.3 |

`Machine.deadline` is the least of those moments. `Machine.rest` is a tick
that writes only the clock and the credits.

- `tick_rest_iff`: a tick is `rest` exactly when its moment is before the
  deadline. Two-sided, with no hypothesis: before the deadline nothing else
  is written, and from the deadline on something else is.
- `tick_before`: before the deadline the only admitted tick is `rest`.
- `rest_deadline`, `rest_tick`: a tick before the deadline moves no
  deadline, and the tick that follows it is the tick that would have come
  without it. So a clock left behind while nothing was due cannot be told
  from one moved at every moment.

One more thing waits on time, outside `tick`: an ICMPv6 error at the head of
the outgoing queue needs 1000 of `errorSendCredit` (`Transition.emitIcmp6`
and `emitIcmp6Fragments`, RFC 4443 2.4(f)). `Machine.creditDue` is the
moment a tick first refills that much, and `credit_iff` says so in both
directions.
-/

namespace IpSpec

/-! ## Moments -/

/-- The earlier of two moments. `none` is never. -/
def sooner : Option Nat → Option Nat → Option Nat
  | none, b => b
  | some x, none => some x
  | some x, some y => some (min x y)

/-- The least of a list of moments. -/
def least : List Nat → Option Nat
  | [] => none
  | x :: xs => sooner (some x) (least xs)

/-- `now` is before the moment `d`; every moment is before never. -/
def Before (d : Option Nat) (now : Nat) : Prop := ∀ t, d = some t → now < t

theorem before_none (now : Nat) : Before none now := fun _ h => by cases h

theorem before_some {t now : Nat} : Before (some t) now ↔ now < t :=
  ⟨fun h => h t rfl, fun h u e => by cases e; exact h⟩

theorem not_before {d : Option Nat} {now : Nat} :
    ¬ Before d now ↔ ∃ t, d = some t ∧ t ≤ now := by
  cases d with
  | none => simp [before_none]
  | some t => simp [before_some]

theorem sooner_none_left (b : Option Nat) : sooner none b = b := rfl

theorem sooner_none_right (a : Option Nat) : sooner a none = a := by
  cases a <;> rfl

theorem sooner_assoc (a b c : Option Nat) : sooner (sooner a b) c = sooner a (sooner b c) := by
  cases a <;> cases b <;> cases c <;> simp [sooner, Nat.min_assoc]

theorem sooner_comm (a b : Option Nat) : sooner a b = sooner b a := by
  cases a <;> cases b <;> simp [sooner, Nat.min_comm]

theorem before_sooner {a b : Option Nat} {now : Nat} :
    Before (sooner a b) now ↔ Before a now ∧ Before b now := by
  cases a with
  | none => simp [sooner, before_none]
  | some x =>
    cases b with
    | none => simp [sooner, before_none]
    | some y =>
      simp only [sooner, before_some]
      omega

theorem least_append (xs ys : List Nat) : least (xs ++ ys) = sooner (least xs) (least ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, least, ih, sooner_assoc]

theorem before_least {xs : List Nat} {now : Nat} :
    Before (least xs) now ↔ ∀ t ∈ xs, now < t := by
  induction xs with
  | nil => simp [least, before_none]
  | cons x xs ih => simp [least, before_sooner, before_some, ih]

/-- The least of a list is one of its moments, and none of them is earlier. -/
theorem least_some {xs : List Nat} {t : Nat} (h : least xs = some t) :
    t ∈ xs ∧ ∀ u ∈ xs, t ≤ u := by
  induction xs generalizing t with
  | nil => cases h
  | cons x xs ih =>
    cases hl : least xs with
    | none =>
      have nil : xs = [] := by
        cases xs with
        | nil => rfl
        | cons y ys =>
          cases hy : least ys <;> simp [least, sooner, hy] at hl
      subst nil
      simp only [least, sooner, Option.some.injEq] at h
      subst h
      simp
    | some v =>
      obtain ⟨mem, low⟩ := ih hl
      simp only [least, hl, sooner, Option.some.injEq] at h
      subst h
      refine ⟨?_, fun u hu => ?_⟩
      · by_cases c : x ≤ v
        · rw [Nat.min_eq_left c]
          exact List.mem_cons_self
        · rw [Nat.min_eq_right (by omega)]
          exact List.mem_cons_of_mem _ mem
      · rcases List.mem_cons.mp hu with e | hu
        · subst e
          exact Nat.min_le_left _ _
        · exact Nat.le_trans (Nat.min_le_right _ _) (low u hu)

/-- A list with nothing in it has no least moment, and only such a list. -/
theorem least_none {xs : List Nat} : least xs = none ↔ xs = [] := by
  cases xs with
  | nil => simp [least]
  | cons y ys => cases hy : least ys <;> simp [least, sooner, hy]

/-- In a list in rising order the first moment is the least. -/
theorem least_sorted {x : Nat} {xs : List Nat} (h : ∀ u ∈ xs, x ≤ u) :
    least (x :: xs) = some x := by
  cases hl : least xs with
  | none => simp [least, sooner, hl]
  | some v =>
    have := h v (least_some hl).1
    simp only [least, hl, sooner, Option.some.injEq]
    omega

/-! ## Path MTU aging -/

/-- Whether a Path MTU row ages at all: discovery is on for its family and
its estimate is below the first-hop MTU (`pmtuAgeDue`'s first two tests). -/
def ages (cfg : Config) (e : PathMtu) : Bool :=
  (if e.ipv6 then cfg.discover6 else cfg.discover4) &&
    decide (e.mtu < (if e.ipv6 then cfg.mtu6 else cfg.mtu4))

/-- The moment the next aging notice of a row is due from the clock of `s`:
the next multiple of the aging interval after the row's base (`pmtuAgeDue`'s
`interval` and `base`). None for a row that does not age, and when aging is
off. -/
def agingAt (cfg : Config) (s : Machine) (e : PathMtu) : Option Nat :=
  match cfg.pmtuAge with
  | none => none
  | some age =>
    let interval := max age (max cfg.probeInterval 300000)
    let base := max (e.lastError.getD 0) (max (e.lastIncrease.getD 0) (e.lastProbe.getD 0))
    if ages cfg e then some (base + ((s.now - base) / interval + 1) * interval) else none

theorem pmtuAgeDue_eq (cfg : Config) (s : Machine) (now : Nat) (e : PathMtu) :
    pmtuAgeDue cfg s now e =
      match cfg.pmtuAge with
      | none => false
      | some age =>
        ages cfg e &&
          decide ((s.now - max (e.lastError.getD 0)
              (max (e.lastIncrease.getD 0) (e.lastProbe.getD 0))) /
                max age (max cfg.probeInterval 300000) <
            (now - max (e.lastError.getD 0)
              (max (e.lastIncrease.getD 0) (e.lastProbe.getD 0))) /
                max age (max cfg.probeInterval 300000)) := by
  unfold pmtuAgeDue ages
  cases cfg.pmtuAge <;> rfl

/-- The quotient by a positive interval rises exactly at the next multiple. -/
theorem boundary_iff {a b n i : Nat} (pos : 0 < i) :
    (a - b) / i < (n - b) / i ↔ b + ((a - b) / i + 1) * i ≤ n := by
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le pos]
  have positive : 0 < ((a - b) / i + 1) * i := Nat.mul_pos (Nat.succ_pos _) pos
  generalize ((a - b) / i + 1) * i = k at positive ⊢
  omega

/-- The quotient stays where it is up to the next multiple. -/
theorem boundary_same {a b n i : Nat} (pos : 0 < i) (later : a ≤ n)
    (early : n < b + ((a - b) / i + 1) * i) : (n - b) / i = (a - b) / i := by
  have up : (a - b) / i ≤ (n - b) / i := Nat.div_le_div_right (by omega)
  have down : ¬ (a - b) / i < (n - b) / i := fun h => by
    have := (boundary_iff pos).mp h
    omega
  omega

/-- A row's aging notice is due exactly from its `agingAt` on. -/
theorem pmtuAgeDue_iff (cfg : Config) (s : Machine) (now : Nat) (e : PathMtu) :
    pmtuAgeDue cfg s now e = true ↔ ∃ t, agingAt cfg s e = some t ∧ t ≤ now := by
  rw [pmtuAgeDue_eq]
  unfold agingAt
  cases cfg.pmtuAge with
  | none => simp
  | some age =>
    have pos : 0 < max age (max cfg.probeInterval 300000) := by omega
    dsimp only
    cases ages cfg e with
    | false => simp
    | true =>
      simp only [Bool.true_and, decide_eq_true_eq, ↓reduceIte, Option.some.injEq,
        exists_eq_left']
      exact boundary_iff pos

theorem pmtuAgeDue_false (cfg : Config) (s : Machine) (now : Nat) (e : PathMtu) :
    pmtuAgeDue cfg s now e = false ↔ Before (agingAt cfg s e) now := by
  rw [← Bool.not_eq_true, pmtuAgeDue_iff, ← not_before, Classical.not_not]

/-! ## The deadline -/

/-- The earliest moment a tick does more than move the clock and refill the
error credits: the least of the times the held Identifications and sent
packets are released, the reassemblies expire, and the Path MTU rows age.
None when nothing is held that a later clock acts on. -/
def Machine.deadline (cfg : Config) (s : Machine) : Option Nat :=
  sooner (least (s.recent.map Prod.snd))
    (sooner (least (s.sent.map SentPacket.expires))
      (sooner (least (s.slots.map (fun e => e.2.first + timeout cfg e.1)))
        (least (s.pathMtu.filterMap (agingAt cfg s)))))

/-- A tick that writes only the clock and the two error credits. -/
def Machine.rest (cfg : Config) (s : Machine) (now : Nat) : Machine :=
  { s with now := now,
           errorCredit := min (cfg.errorBurst * 1000)
             (s.errorCredit + (now - s.now) * cfg.errorRate),
           errorSendCredit := min (cfg.errorBurst * 1000)
             (s.errorSendCredit + (now - s.now) * cfg.errorRate) }

/-- Nothing held is due at `now`, list by list. -/
structure Quiet (cfg : Config) (s : Machine) (now : Nat) : Prop where
  recent : ∀ e ∈ s.recent, now < e.2
  sent : ∀ p ∈ s.sent, now < p.expires
  slots : ∀ e ∈ s.slots, due cfg now e = false
  paths : ∀ e ∈ s.pathMtu, pmtuAgeDue cfg s now e = false

/-- Before the deadline is `Quiet`. -/
theorem before_deadline (cfg : Config) (s : Machine) (now : Nat) :
    Before (s.deadline cfg) now ↔ Quiet cfg s now := by
  unfold Machine.deadline
  simp only [before_sooner, before_least, List.mem_map, List.mem_filterMap]
  constructor
  · rintro ⟨r, p, sl, pa⟩
    refine ⟨fun e he => r _ ⟨e, he, rfl⟩, fun q hq => p _ ⟨q, hq, rfl⟩, fun e he => ?_,
      fun e he => ?_⟩
    · have := sl _ ⟨e, he, rfl⟩
      simp only [due, decide_eq_false_iff_not]
      omega
    · exact (pmtuAgeDue_false cfg s now e).mpr (fun t ht => pa t ⟨e, he, ht⟩)
  · rintro ⟨r, p, sl, pa⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro t ⟨e, he, rfl⟩
      exact r e he
    · rintro t ⟨q, hq, rfl⟩
      exact p q hq
    · rintro t ⟨e, he, rfl⟩
      have := sl e he
      simp only [due, decide_eq_false_iff_not] at this
      omega
    · rintro t ⟨e, he, ht⟩
      exact (pmtuAgeDue_false cfg s now e).mp (pa e he) t ht

theorem Machine.tick_rest (cfg : Config) (s : Machine) (now : Nat) :
    s.tick cfg now =
      { s.rest cfg now with
        recent := s.recent.filter (fun e => decide (now < e.2)),
        sent := s.sent.filter (fun p => decide (now < p.expires)),
        received := s.received ++ (s.pathMtu.filter (pmtuAgeDue cfg s now)).map (fun e =>
          .pathMtuProbeDue e.ipv6 e.source e.destination e.tos e.mtu),
        slots := s.slots.filter (fun e => !due cfg now e),
        errors := s.errors ++ (s.slots.filter (due cfg now)).filterMap expiryReport } := rfl

theorem Machine.expire_rest (cfg : Config) (s : Machine) (now : Nat) :
    s.expire cfg now =
      { s.rest cfg now with
        recent := s.recent.filter (fun e => decide (now < e.2)),
        sent := s.sent.filter (fun p => decide (now < p.expires)),
        slots := s.slots.filter (fun e => !due cfg now e) } := rfl

/-- **A tick writes only the clock and the credits exactly when its moment
is before the deadline.** From the deadline on it writes more: one of
`recent`, `sent` and `slots` gets shorter, or `received` gets longer. -/
theorem tick_rest_iff (cfg : Config) (s : Machine) (now : Nat) :
    s.tick cfg now = s.rest cfg now ↔ Before (s.deadline cfg) now := by
  rw [before_deadline, Machine.tick_rest]
  constructor
  · intro h
    have hr := congrArg Machine.recent h
    have hs := congrArg Machine.sent h
    have hv := congrArg Machine.received h
    have hl := congrArg Machine.slots h
    simp only [Machine.rest] at hr hs hv hl
    refine ⟨fun e he => ?_, fun p hp => ?_, fun e he => ?_, fun e he => ?_⟩
    · simpa using (List.filter_eq_self.mp hr) e he
    · simpa using (List.filter_eq_self.mp hs) p hp
    · simpa using (List.filter_eq_self.mp hl) e he
    · have none : s.pathMtu.filter (pmtuAgeDue cfg s now) = [] := by
        have := List.append_right_eq_self.mp hv
        exact List.map_eq_nil_iff.mp this
      have := List.filter_eq_nil_iff.mp none e he
      simpa using this
  · rintro ⟨r, p, sl, pa⟩
    have hr : s.recent.filter (fun e => decide (now < e.2)) = s.recent :=
      List.filter_eq_self.mpr (fun e he => by simpa using r e he)
    have hs : s.sent.filter (fun p => decide (now < p.expires)) = s.sent :=
      List.filter_eq_self.mpr (fun q hq => by simpa using p q hq)
    have hl : s.slots.filter (fun e => !due cfg now e) = s.slots :=
      List.filter_eq_self.mpr (fun e he => by simpa using sl e he)
    have hd : s.slots.filter (due cfg now) = [] :=
      List.filter_eq_nil_iff.mpr (fun e he => by simpa using sl e he)
    have hp : s.pathMtu.filter (pmtuAgeDue cfg s now) = [] :=
      List.filter_eq_nil_iff.mpr (fun e he => by simpa using pa e he)
    rw [hr, hs, hl, hd, hp]
    simp [Machine.rest]

/-- Before the deadline the tick that queues nothing is the same `rest`. -/
theorem expire_rest_of_before {cfg : Config} {s : Machine} {now : Nat}
    (h : Before (s.deadline cfg) now) : s.expire cfg now = s.rest cfg now := by
  obtain ⟨r, p, sl, -⟩ := (before_deadline cfg s now).mp h
  have hr : s.recent.filter (fun e => decide (now < e.2)) = s.recent :=
    List.filter_eq_self.mpr (fun e he => by simpa using r e he)
  have hs : s.sent.filter (fun p => decide (now < p.expires)) = s.sent :=
    List.filter_eq_self.mpr (fun q hq => by simpa using p q hq)
  have hl : s.slots.filter (fun e => !due cfg now e) = s.slots :=
    List.filter_eq_self.mpr (fun e he => by simpa using sl e he)
  rw [Machine.expire_rest, hr, hs, hl]
  simp [Machine.rest]

/-- `rest` holds what the state held: the same room. -/
theorem rest_fits {cfg : Config} {s : Machine} (now : Nat) (fits : s.Fits cfg) :
    (s.rest cfg now).Fits cfg := fits

/-- With nothing left to drain, the drain is the state itself. -/
theorem drain_idle {cfg : Config} {s after : Machine} (controls : s.controls = [])
    (errors : s.errors = []) (h : IcmpDrain cfg s after) : after = s := by
  cases h with
  | done => rfl
  | control => simp_all
  | error => simp_all

/-- **Before the deadline, a tick changes only the clock and the credits.**
For a state with no internal work waiting (every state between two engine
calls) that fits its budget, the one admitted tick to a moment at or after
the clock and before the deadline is `rest`. -/
theorem tick_before {cfg : Config} {s : Machine} {now : Nat} (controls : s.controls = [])
    (errors : s.errors = []) (fits : s.Fits cfg) (later : s.now ≤ now)
    (early : Before (s.deadline cfg) now) (after : Machine) :
    Admitted cfg s (.tick now) after ↔ after = s.rest cfg now := by
  have same := (tick_rest_iff cfg s now).mpr early
  constructor
  · intro h
    cases h with
    | accept action room =>
      cases action with
      | tick =>
        rename_i handled
        rw [same] at handled
        exact drain_idle controls errors handled
      | tickFull => exact expire_rest_of_before early
    | congested lower => cases lower
  · rintro rfl
    refine .accept (.tick s _ now later ?_) (rest_fits now fits)
    rw [same]
    exact .done _ controls errors

/-! ## A clock left behind -/

/-- A tick before a row's aging moment leaves that moment where it was. -/
theorem agingAt_rest {cfg : Config} {s : Machine} {t : Nat} (e : PathMtu) (later : s.now ≤ t)
    (early : Before (agingAt cfg s e) t) : agingAt cfg (s.rest cfg t) e = agingAt cfg s e := by
  unfold agingAt at early ⊢
  cases hp : cfg.pmtuAge with
  | none => rfl
  | some age =>
    have pos : 0 < max age (max cfg.probeInterval 300000) := by omega
    rw [hp] at early
    dsimp only at early ⊢
    cases ha : ages cfg e with
    | false => rfl
    | true =>
      rw [ha] at early
      simp only [↓reduceIte, before_some] at early
      have same := boundary_same pos later early
      simp only [↓reduceIte, Machine.rest, same]

theorem filterMap_same {α β : Type} {f g : α → Option β} {l : List α}
    (h : ∀ x ∈ l, f x = g x) : l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.filterMap_cons, List.filterMap_cons, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- **A tick before the deadline moves no deadline.** -/
theorem rest_deadline {cfg : Config} {s : Machine} {t : Nat} (later : s.now ≤ t)
    (early : Before (s.deadline cfg) t) : (s.rest cfg t).deadline cfg = s.deadline cfg := by
  have quiet := (before_deadline cfg s t).mp early
  have paths : (s.rest cfg t).pathMtu.filterMap (agingAt cfg (s.rest cfg t)) =
      s.pathMtu.filterMap (agingAt cfg s) :=
    filterMap_same (fun e he =>
      agingAt_rest e later ((pmtuAgeDue_false cfg s t e).mp (quiet.paths e he)))
  unfold Machine.deadline
  rw [paths]
  rfl

/-- The refill of an error credit in two parts is the refill in one. -/
theorem refill_twice (full credit rate a b : Nat) :
    min full (min full (credit + a * rate) + b * rate) = min full (credit + (a + b) * rate) := by
  rw [Nat.add_mul]
  generalize a * rate = x
  generalize b * rate = y
  omega

/-- **The tick after a tick before the deadline is the tick that would have
come without it.** A clock that was not moved while nothing was due cannot
be told from one that was. -/
theorem rest_tick {cfg : Config} {s : Machine} {t now : Nat} (later : s.now ≤ t)
    (early : Before (s.deadline cfg) t) (next : t ≤ now) :
    (s.rest cfg t).tick cfg now = s.tick cfg now := by
  have quiet := (before_deadline cfg s t).mp early
  have due : s.pathMtu.filter (pmtuAgeDue cfg (s.rest cfg t) now) =
      s.pathMtu.filter (pmtuAgeDue cfg s now) :=
    List.filter_congr (fun e he => by
      have same := agingAt_rest e later ((pmtuAgeDue_false cfg s t e).mp (quiet.paths e he))
      rw [Bool.eq_iff_iff, pmtuAgeDue_iff, pmtuAgeDue_iff, same])
  have split : now - s.now = (t - s.now) + (now - t) := by omega
  have c1 := refill_twice (cfg.errorBurst * 1000) s.errorCredit cfg.errorRate (t - s.now) (now - t)
  have c2 := refill_twice (cfg.errorBurst * 1000) s.errorSendCredit cfg.errorRate (t - s.now)
    (now - t)
  rw [← split] at c1 c2
  have parts : (s.rest cfg t).pathMtu = s.pathMtu := rfl
  unfold Machine.tick
  rw [parts, due]
  simp only [Machine.rest, c1, c2]

/-! ## The ICMPv6 error send credit -/

/-- The moment the head of the outgoing ICMP queue stops waiting for error
send credit: for a head that is an ICMPv6 error with less than one whole
error of credit (the `credit` of `Transition.emitIcmp6` and
`emitIcmp6Fragments`), the first moment the refill reaches 1000. None when the queue is empty or its head does not wait
for credit. -/
def Machine.creditDue (cfg : Config) (s : Machine) : Option Nat :=
  match s.icmpTransmitted with
  | [] => none
  | o :: _ =>
    if o.error6 = true ∧ s.errorSendCredit < 1000 then
      some (s.now + (1000 - s.errorSendCredit + cfg.errorRate - 1) / cfg.errorRate)
    else none

/-- The quotient rounded up is the first count of steps that covers a gap. -/
theorem steps_cover {gap rate d : Nat} (pos : 0 < rate) :
    d < (gap + rate - 1) / rate ↔ d * rate < gap := by
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le pos, Nat.add_mul]
  generalize d * rate = x
  omega

/-- **The head of the outgoing queue is an ICMPv6 error still short of
credit after a tick to `now` exactly when `now` is before `creditDue`.** -/
theorem credit_iff {cfg : Config} (valid : cfg.Valid) {s : Machine} {now : Nat}
    (later : s.now ≤ now) :
    (∃ o rest, s.icmpTransmitted = o :: rest ∧ o.error6 = true ∧
        (s.rest cfg now).errorSendCredit < 1000) ↔
      ∃ t, s.creditDue cfg = some t ∧ now < t := by
  have rate := valid.errorRate
  have burst := valid.errorBurst
  have cover := @steps_cover (1000 - s.errorSendCredit) cfg.errorRate (now - s.now) rate
  unfold Machine.creditDue
  cases hq : s.icmpTransmitted with
  | nil => simp
  | cons o rest =>
    simp only [List.cons.injEq, Machine.rest]
    generalize (now - s.now) * cfg.errorRate = x at cover
    constructor
    · rintro ⟨o', rest', ⟨rfl, rfl⟩, e6, short⟩
      have low : s.errorSendCredit < 1000 := by omega
      split
      · refine ⟨_, rfl, ?_⟩
        have := cover.mpr (by omega)
        omega
      · rename_i c
        exact absurd ⟨e6, low⟩ c
    · rintro ⟨t, ht, lt⟩
      split at ht
      · rename_i c
        cases ht
        refine ⟨o, rest, ⟨rfl, rfl⟩, c.1, ?_⟩
        have := cover.mp (by omega)
        omega
      · cases ht

end IpSpec

#print axioms IpSpec.tick_rest_iff
#print axioms IpSpec.tick_before
#print axioms IpSpec.rest_deadline
#print axioms IpSpec.rest_tick
#print axioms IpSpec.credit_iff
