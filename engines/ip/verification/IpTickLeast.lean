import IpLeast

/-! # The reports of a tick, raised at once (spec side)

`Machine.tick` queues the Time Exceeded reports of the due reassemblies in
`errors`, and `IcmpDrain` drains them one `ErrorAction` at a time. The engine
has no error queue: it raises each report when it frees its reassembly. The
spec leaves two choices in each `ErrorAction.send`: the source (any
`ErrorSource`) and, for IPv4, the quote (RFC 792, RFC 1122 3.2.2). Every
other part of a drain is decided by the machine: whether a report goes
(a valid source exists; for IPv6 the enable bit and the error credit,
RFC 4443 2.4(f)), the IPv6 quote (RFC 4443 2.4(c)) and the credit.

Each report comes with the source the engine picks for it (`Picked`: a
valid one, or none exactly when none is valid; the engine's pick reads only
the configuration and the report).

* `raiseOne`, `raised`, `raiseAll`: the drain of a list of picked reports
  with the IPv4 quote rule `q` (`QuoteOk`), as one fold over the list.
* `raiseAll_drain`: it is an `IcmpDrain`.
* `drain_raised`: every `IcmpDrain` of the reports queues the same number of
  messages, each no smaller than the one the fold with the shortest quotes
  (`shortQuote4`) queues, and ends with the same credit.
* `raiseAll_least`: so if any drain fits, the shortest-quote one fits.
* `tickWith`, `tickWith_step`, `tick_least`: the same for a tick
  (`Transition.tick`, and `tickFull`'s premise as the contrapositive). -/

namespace IpSpec

open FictionetSpec.Ip

/-- A report with the error source picked for it. -/
abbrev PickedReport := Report × Option (List UInt8)

/-- The picks are the spec's: a valid source, or none exactly when no source
is valid (`ErrorAction.noSource`). -/
def Picked (cfg : Config) (l : List PickedReport) : Prop :=
  ∀ x ∈ l, (∀ a, x.2 = some a → ErrorSource cfg x.1 a) ∧ (x.2 = none → ∀ a, ¬ ErrorSource cfg x.1 a)

theorem Picked.tail {cfg : Config} {x : PickedReport} {l : List PickedReport}
    (h : Picked cfg (x :: l)) : Picked cfg l := fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- An IPv4 quote rule the spec permits (`ErrorAction.send`, RFC 792,
RFC 1122 3.2.2): a prefix of the datagram holding its header and at least its
first eight data octets, short enough to fit a datagram. -/
def QuoteOk (q : List UInt8 → List UInt8) : Prop :=
  ∀ d, q d <+: d ∧ min d.length (v4Ihl d * 4 + 8) ≤ (q d).length ∧ 20 + 8 + (q d).length ≤ 65535

theorem shortQuote4_ok : QuoteOk shortQuote4 := by
  intro d
  have small : v4Ihl d < 16 := by unfold v4Ihl; omega
  refine ⟨List.take_prefix _ _, by simp [shortQuote4], ?_⟩
  simp only [shortQuote4, List.length_take]
  omega

/-- The message `ErrorAction.send` queues for `r` from source `a` with the
IPv4 quote rule `q` (the IPv6 quote is fixed, RFC 4443 2.4(c)). -/
def errorOut (q : List UInt8 → List UInt8) (ttl hop : Nat) (r : Report) (a : List UInt8) :
    IcmpOutgoing :=
  ⟨a, if r.ipv6 then source6 r.invoking else source4 r.invoking, 0, if r.ipv6 then hop else ttl, [],
    errorMessage r (if r.ipv6 then r.invoking.take 1232 else q r.invoking), !r.ipv6⟩

/-- Whether a report with pick `p` goes, with error credit `credit`
(`ErrorAction.send`; else `limited`, `disabled` or `noSource`). -/
def goes (cfg : Config) (credit : Nat) (r : Report) (p : Option (List UInt8)) : Option (List UInt8) :=
  if r.ipv6 = true ∧ ((r.kind = 1 ∧ cfg.unreachable6 = false) ∨ credit < 1000) then none else p

/-- The credit after a report goes (RFC 4443 2.4(f): IPv6 only). -/
def spend (credit : Nat) (r : Report) : Nat := if r.ipv6 then credit - 1000 else credit

/-- The messages a list of picked reports queues, in order, and the credit
left. -/
def raised (cfg : Config) (q : List UInt8 → List UInt8) (ttl hop : Nat) :
    Nat → List PickedReport → List IcmpOutgoing × Nat
  | c, [] => ([], c)
  | c, x :: l =>
    match goes cfg c x.1 x.2 with
    | none => raised cfg q ttl hop c l
    | some a =>
      (errorOut q ttl hop x.1 a :: (raised cfg q ttl hop (spend c x.1) l).1,
        (raised cfg q ttl hop (spend c x.1) l).2)

/-- The machine after the picked reports `l` are drained with the quote
rule `q`. -/
def raiseAll (cfg : Config) (q : List UInt8 → List UInt8) (m : Machine) (l : List PickedReport) :
    Machine :=
  { m with icmpTransmitted := m.icmpTransmitted ++ (raised cfg q m.ttl m.hopLimit m.errorCredit l).1
           errorCredit := (raised cfg q m.ttl m.hopLimit m.errorCredit l).2 }

/-- Which reports go, and the credit, do not depend on the quote rule. -/
theorem raised_credit (cfg : Config) (q q' : List UInt8 → List UInt8) (ttl hop : Nat) :
    ∀ c l, (raised cfg q ttl hop c l).2 = (raised cfg q' ttl hop c l).2 ∧
      (raised cfg q ttl hop c l).1.length = (raised cfg q' ttl hop c l).1.length
  | c, [] => ⟨rfl, rfl⟩
  | c, x :: l => by
    obtain ⟨h1, h2⟩ := raised_credit cfg q q' ttl hop c l
    obtain ⟨h3, h4⟩ := raised_credit cfg q q' ttl hop (spend c x.1) l
    simp only [raised]
    cases goes cfg c x.1 x.2 <;> simp_all

theorem errorSource_length {cfg : Config} {r : Report} {a : List UInt8} (h : ErrorSource cfg r a) :
    a.length = if r.ipv6 then 16 else 4 := by
  unfold ErrorSource at h
  cases hv : r.ipv6 <;> simp only [hv, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · exact h.1
  · exact h.1

/-- A report that does not go is drained with no effect. -/
theorem goes_none {cfg : Config} {m : Machine} {x : PickedReport}
    (pick : (∀ a, x.2 = some a → ErrorSource cfg x.1 a) ∧ (x.2 = none → ∀ a, ¬ ErrorSource cfg x.1 a))
    (h : goes cfg m.errorCredit x.1 x.2 = none) : ErrorAction cfg m x.1 {} := by
  unfold goes at h
  by_cases off : x.1.ipv6 = true ∧ ((x.1.kind = 1 ∧ cfg.unreachable6 = false) ∨ m.errorCredit < 1000)
  · rcases off with ⟨hv, ⟨k, u⟩ | low⟩
    · exact .disabled hv k u
    · exact .limited hv low
  · simp only [off, ↓reduceIte] at h
    exact .noSource (pick.2 h)

/-- A report that goes is drained by `ErrorAction.send` from its pick. -/
theorem goes_some {cfg : Config} {q : List UInt8 → List UInt8} (quoted : QuoteOk q) {m : Machine}
    {x : PickedReport} {a : List UInt8}
    (pick : (∀ a, x.2 = some a → ErrorSource cfg x.1 a) ∧ (x.2 = none → ∀ a, ¬ ErrorSource cfg x.1 a))
    (h : goes cfg m.errorCredit x.1 x.2 = some a) :
    ErrorAction cfg m x.1 { outgoing := [errorOut q m.ttl m.hopLimit x.1 a]
                            credit := if x.1.ipv6 then some (m.errorCredit - 1000) else none } := by
  unfold goes at h
  by_cases off : x.1.ipv6 = true ∧ ((x.1.kind = 1 ∧ cfg.unreachable6 = false) ∨ m.errorCredit < 1000)
  · simp [off] at h
  · simp only [off, ↓reduceIte] at h
    have e := ErrorAction.send (cfg := cfg) (s := m) (r := x.1) a
      (if x.1.ipv6 then x.1.invoking.take 1232 else q x.1.invoking) (pick.1 a h)
      (fun hk => by
        cases hu : cfg.unreachable6
        · exact absurd ⟨hk.1, Or.inl ⟨hk.2, hu⟩⟩ off
        · rfl)
      (fun hv => by
        by_contra low
        exact off ⟨hv, Or.inr (by omega)⟩)
      (by
        cases hv : x.1.ipv6
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨(quoted x.1.invoking).1, (quoted x.1.invoking).2.1⟩
        · simp)
      (by
        cases hv : x.1.ipv6
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact (quoted x.1.invoking).2.2
        · simp)
    simpa [errorOut] using e

/-- The drain of the picked reports, as the fold raises them. -/
theorem raiseAll_drain {cfg : Config} {q : List UInt8 → List UInt8} (quoted : QuoteOk q) :
    ∀ (l : List PickedReport) (m : Machine), Picked cfg l → m.controls = [] → m.errors = [] →
      IcmpDrain cfg { m with errors := l.map Prod.fst } (raiseAll cfg q m l)
  | [], m, _, hc, he => by
    have e : raiseAll cfg q m [] = { m with errors := [] } := by
      rw [with_errors_nil m he]; simp [raiseAll, raised]
    rw [e]
    exact .done _ (by simp [hc]) rfl
  | x :: l, m, pick, hc, he => by
    have px := pick x (List.mem_cons_self ..)
    cases hg : goes cfg m.errorCredit x.1 x.2 with
    | none =>
      have act : ErrorAction cfg { m with errors := (x :: l).map Prod.fst } x.1 {} :=
        goes_none (m := { m with errors := (x :: l).map Prod.fst }) px hg
      refine .error _ _ x.1 (l.map Prod.fst) {} rfl act ?_
      have e1 : ({} : IcmpEffect).apply { { m with errors := (x :: l).map Prod.fst } with
          errors := l.map Prod.fst } = { m with errors := l.map Prod.fst } := by
        cases m; simp [IcmpEffect.apply]
      have e2 : raiseAll cfg q m (x :: l) = raiseAll cfg q m l := by
        simp [raiseAll, raised, hg]
      rw [e1, e2]
      exact raiseAll_drain quoted l m pick.tail hc he
    | some a =>
      have act := goes_some quoted (m := { m with errors := (x :: l).map Prod.fst }) px hg
      refine .error _ _ x.1 (l.map Prod.fst) _ rfl act ?_
      let m1 : Machine :=
        { m with icmpTransmitted := m.icmpTransmitted ++ [errorOut q m.ttl m.hopLimit x.1 a]
                 errorCredit := spend m.errorCredit x.1 }
      have e1 : IcmpEffect.apply
          { outgoing := [errorOut q m.ttl m.hopLimit x.1 a]
            credit := if x.1.ipv6 then some (m.errorCredit - 1000) else none }
          { { m with errors := (x :: l).map Prod.fst } with errors := l.map Prod.fst } =
          { m1 with errors := l.map Prod.fst } := by
        cases hv : x.1.ipv6 <;> (cases m; simp [IcmpEffect.apply, m1, spend, hv])
      have e2 : raiseAll cfg q m (x :: l) = raiseAll cfg q m1 l := by
        simp only [raiseAll, raised, hg, m1]
        cases m; simp
      rw [e1, e2]
      exact raiseAll_drain quoted l m1 pick.tail hc he

/-- Every drain of the picked reports `l`: it ends with no reports left, the
same credit as the fold, and one message for each the fold queues, in order,
each at least as large as the fold's with the shortest quotes (the sources
of a family have one length; an IPv4 quote holds at least `shortQuote4`; an
IPv6 quote is fixed). -/
theorem drain_raised {cfg : Config} :
    ∀ (l : List PickedReport) (m after : Machine), Picked cfg l → m.controls = [] →
      IcmpDrain cfg { m with errors := l.map Prod.fst } after →
      ∃ os, after = { m with errors := [], icmpTransmitted := m.icmpTransmitted ++ os
                             errorCredit := (raised cfg shortQuote4 m.ttl m.hopLimit m.errorCredit l).2 } ∧
        List.Forall₂ (fun o o' : IcmpOutgoing => o'.storage ≤ o.storage) os
          (raised cfg shortQuote4 m.ttl m.hopLimit m.errorCredit l).1
  | [], m, after, _, hc, d => by
    cases d with
    | done => exact ⟨[], by simp [raised], by simp [raised]⟩
    | control _ _ c rest _ head => simp [hc] at head
    | error _ _ r rest _ head => simp at head
  | x :: l, m, after, pick, hc, d => by
    have px := pick x (List.mem_cons_self ..)
    cases d with
    | done _ _ he => simp at he
    | control _ _ c rest _ head => simp [hc] at head
    | error _ _ r' rest effect head action d' =>
      simp only [List.map_cons, List.cons.injEq] at head
      obtain ⟨rfl, rfl⟩ := head
      cases action with
      | send a quote valid enabled credit quoted bounded =>
        -- The pick is some `b`, and the report goes.
        cases hs : x.2 with
        | none => exact absurd valid (px.2 hs a)
        | some b =>
          have vb := px.1 b hs
          have lb := errorSource_length vb
          have la := errorSource_length valid
          have hg : goes cfg m.errorCredit x.1 x.2 = some b := by
            unfold goes
            have on : ¬ (x.1.ipv6 = true ∧
                ((x.1.kind = 1 ∧ cfg.unreachable6 = false) ∨ m.errorCredit < 1000)) := by
              rintro ⟨hv, ⟨k, u⟩ | low⟩
              · have := enabled ⟨hv, k⟩; simp_all
              · have := credit hv; simp at this; omega
            simp only [on, ↓reduceIte, hs]
          let o' : IcmpOutgoing := ⟨a, if x.1.ipv6 then source6 x.1.invoking else source4 x.1.invoking,
            0, if x.1.ipv6 then m.hopLimit else m.ttl, [], errorMessage x.1 quote, !x.1.ipv6⟩
          let m1 : Machine := { m with icmpTransmitted := m.icmpTransmitted ++ [o']
                                       errorCredit := spend m.errorCredit x.1 }
          have e1 : IcmpEffect.apply
              { outgoing := [⟨a, if x.1.ipv6 then source6 x.1.invoking else source4 x.1.invoking, 0,
                  if x.1.ipv6 then ({ m with errors := (x :: l).map Prod.fst } : Machine).hopLimit
                  else ({ m with errors := (x :: l).map Prod.fst } : Machine).ttl, [],
                  errorMessage x.1 quote, !x.1.ipv6⟩]
                credit := if x.1.ipv6 then
                  some (({ m with errors := (x :: l).map Prod.fst } : Machine).errorCredit - 1000)
                  else none }
              { { m with errors := (x :: l).map Prod.fst } with errors := l.map Prod.fst } =
              { m1 with errors := l.map Prod.fst } := by
            cases hv : x.1.ipv6 <;> (cases m; simp [IcmpEffect.apply, m1, o', spend, hv])
          rw [e1] at d'
          obtain ⟨os1, hafter, hos1⟩ := drain_raised l m1 after pick.tail hc d'
          have step : raised cfg shortQuote4 m.ttl m.hopLimit m.errorCredit (x :: l) =
              (errorOut shortQuote4 m.ttl m.hopLimit x.1 b ::
                (raised cfg shortQuote4 m.ttl m.hopLimit (spend m.errorCredit x.1) l).1,
                (raised cfg shortQuote4 m.ttl m.hopLimit (spend m.errorCredit x.1) l).2) := by
            simp only [raised, hg]
          refine ⟨o' :: os1, ?_, ?_⟩
          · rw [hafter, step]
            cases m; simp [m1]
          · rw [step]
            refine List.Forall₂.cons ?_ hos1
            simp only [IcmpOutgoing.storage, errorMessage_storage, o', errorOut, List.length_nil]
            cases hv : x.1.ipv6
            · simp only [hv, Bool.false_eq_true, ↓reduceIte] at quoted la lb ⊢
              simp only [shortQuote4, List.length_take]
              omega
            · simp only [hv, ↓reduceIte] at quoted la lb ⊢
              rw [quoted]
              omega
      | limited family low =>
        have hg : goes cfg m.errorCredit x.1 x.2 = none := by
          unfold goes; simp [family, show m.errorCredit < 1000 from low]
        have e1 : ({} : IcmpEffect).apply { { m with errors := (x :: l).map Prod.fst } with
            errors := l.map Prod.fst } = { m with errors := l.map Prod.fst } := by
          cases m; simp [IcmpEffect.apply]
        rw [e1] at d'
        simpa [raised, hg] using drain_raised l m after pick.tail hc d'
      | disabled family kind off =>
        have hg : goes cfg m.errorCredit x.1 x.2 = none := by
          unfold goes; simp [family, kind, off]
        have e1 : ({} : IcmpEffect).apply { { m with errors := (x :: l).map Prod.fst } with
            errors := l.map Prod.fst } = { m with errors := l.map Prod.fst } := by
          cases m; simp [IcmpEffect.apply]
        rw [e1] at d'
        simpa [raised, hg] using drain_raised l m after pick.tail hc d'
      | noSource absent =>
        have hs : x.2 = none := by
          cases h : x.2 with
          | none => rfl
          | some a => exact absurd (px.1 a h) (absent a)
        have hg : goes cfg m.errorCredit x.1 x.2 = none := by
          unfold goes; split <;> simp [hs]
        have e1 : ({} : IcmpEffect).apply { { m with errors := (x :: l).map Prod.fst } with
            errors := l.map Prod.fst } = { m with errors := l.map Prod.fst } := by
          cases m; simp [IcmpEffect.apply]
        rw [e1] at d'
        simpa [raised, hg] using drain_raised l m after pick.tail hc d'

theorem storageList_forall2 {α : Type} (f : α → Nat) {xs ys : List α}
    (h : List.Forall₂ (fun x y => f y ≤ f x) xs ys) : storageList f ys ≤ storageList f xs := by
  induction h with
  | nil => simp [storageList]
  | cons hxy _ ih =>
    simp only [storageList, Admission.charge_cons] at ih ⊢
    omega

/-- If any drain of the picked reports fits, the drain with the shortest
quotes fits. -/
theorem raiseAll_least {cfg : Config} (m : Machine) (l : List PickedReport) (pick : Picked cfg l)
    (hc : m.controls = [])
    (some_fits : ∃ after, IcmpDrain cfg { m with errors := l.map Prod.fst } after ∧ after.Fits cfg) :
    (raiseAll cfg shortQuote4 { m with errors := [] } l).Fits cfg := by
  obtain ⟨after, d, fits⟩ := some_fits
  obtain ⟨os, rfl, le⟩ := drain_raised l m after pick hc d
  have len := le.length_eq
  have st := storageList_forall2 IcmpOutgoing.storage le
  unfold Machine.Fits at fits ⊢
  simp only [raiseAll, Machine.storage, storageList, Admission.charge_append,
    List.length_append] at fits st ⊢
  omega

/-- A tick's result with the picked reports `l` (the due reports,
`Machine.tick`'s `errors`) and the IPv4 quote rule `q`: `Machine.tick` with
its reports raised at once. -/
def tickWith (cfg : Config) (q : List UInt8 → List UInt8) (m : Machine) (now : Nat)
    (l : List PickedReport) : Machine :=
  raiseAll cfg q { m.tick cfg now with errors := [] } l

theorem with_errors_self (m : Machine) : { m with errors := m.errors } = m := by cases m; rfl

/-- It is a `Transition.tick` of a machine with no ICMP work. -/
theorem tickWith_step {cfg : Config} {q : List UInt8 → List UInt8} (quoted : QuoteOk q)
    (m : Machine) (now : Nat) (later : m.now ≤ now) (hc : m.controls = [])
    (l : List PickedReport) (pick : Picked cfg l) (hl : l.map Prod.fst = (m.tick cfg now).errors) :
    Transition cfg m (.tick now) (tickWith cfg q m now l) := by
  refine .tick m _ now later ?_
  have d := raiseAll_drain quoted l { m.tick cfg now with errors := [] } pick
    (by simp [Machine.tick, hc]) rfl
  have e : { { m.tick cfg now with errors := [] } with errors := l.map Prod.fst } =
      m.tick cfg now := by rw [hl]
  rw [e] at d
  exact d

/-- RFC 1122 3.2.2.3's resource drop is needed only when nothing fits: if any
drain of a tick fits, the shortest-quote one does. -/
theorem tick_least {cfg : Config} (m : Machine) (now : Nat) (hc : m.controls = [])
    (l : List PickedReport) (pick : Picked cfg l) (hl : l.map Prod.fst = (m.tick cfg now).errors)
    (some_fits : ∃ after, IcmpDrain cfg (m.tick cfg now) after ∧ after.Fits cfg) :
    (tickWith cfg shortQuote4 m now l).Fits cfg := by
  refine raiseAll_least (m.tick cfg now) l pick (by simp [Machine.tick, hc]) ?_
  have e : { m.tick cfg now with errors := l.map Prod.fst } = m.tick cfg now := by rw [hl]
  rw [e]
  exact some_fits

end IpSpec

#print axioms IpSpec.shortQuote4_ok
#print axioms IpSpec.raised_credit
#print axioms IpSpec.raiseAll_drain
#print axioms IpSpec.drain_raised
#print axioms IpSpec.raiseAll_least
#print axioms IpSpec.tickWith_step
#print axioms IpSpec.tick_least
