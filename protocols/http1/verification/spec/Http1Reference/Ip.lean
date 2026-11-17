import Http1Reference.Uri

/-!
# IP addresses and the host (RFC 3986 3.2.2; uri-host in RFC 9110 4.1)

dec-octet, IPv4address, h16, ls32, IPv6address, IPvFuture, IP-literal and host.

The address scanners are state machines: one state, one step per octet, no
octet read twice. The IPv4 machine carries the value of the dec-octet it is in.
The IPv6 machine counts the groups read, notes whether "::" was seen, and keeps
the dec-octet reading of the current group beside its hex reading, so a "."
turns the group into the first octet of a trailing IPv4address without reading
it again.
-/

namespace Http1Spec.Ref

set_option autoImplicit false

/-! ## Scanners as state machines -/

/-- A scanner as a state machine over octets: `step` reads one octet (`none`: the
octet cannot follow), `accept` says whether the octets read so far are a whole
string of the rule. -/
structure Machine (σ : Type) where
  step : σ → Byte → Option σ
  accept : σ → Bool

namespace Machine

variable {σ : Type} (m : Machine σ)

/-- The state after reading all of `s`. -/
def reach : σ → Bytes → Option σ
  | st, [] => some st
  | st, x :: r =>
    match m.step st x with
    | some st' => reach st' r
    | none => none

/-- All of `s` is read and the machine accepts at its end. -/
def accepts (st : σ) (s : Bytes) : Bool :=
  match m.reach st s with
  | some st' => m.accept st'
  | none => false

/-- The longest run at the front the machine can read, when it accepts there, and
what follows it. -/
def scan : σ → Bytes → Option (Bytes × Bytes)
  | st, [] => if m.accept st then some ([], []) else none
  | st, x :: r =>
    match m.step st x with
    | some st' => (scan st' r).map (fun q => (x :: q.1, q.2))
    | none => if m.accept st then some ([], x :: r) else none

theorem accepts_nil (st : σ) : m.accepts st [] = m.accept st := rfl

theorem accepts_cons_some {st st' : σ} {x : Byte} (h : m.step st x = some st') (r : Bytes) :
    m.accepts st (x :: r) = m.accepts st' r := by
  simp [accepts, reach, h]

theorem accepts_cons_none {st : σ} {x : Byte} (h : m.step st x = none) (r : Bytes) :
    m.accepts st (x :: r) = false := by
  simp [accepts, reach, h]

theorem reach_append (a b : Bytes) : ∀ st : σ,
    m.reach st (a ++ b) = (m.reach st a).bind (fun st' => m.reach st' b) := by
  induction a with
  | nil => intro st; rfl
  | cons x a ih =>
    intro st
    cases h : m.step st x with
    | none => simp [reach, h]
    | some st' => simp [reach, h, ih]

theorem accepts_append {st st' : σ} {a : Bytes} (h : m.reach st a = some st') (b : Bytes) :
    m.accepts st (a ++ b) = m.accepts st' b := by
  simp [accepts, reach_append, h]

theorem scan_sound : ∀ (s : Bytes) (st : σ) (a rest : Bytes), m.scan st s = some (a, rest) →
    s = a ++ rest ∧ m.accepts st a = true := by
  intro s
  induction s with
  | nil =>
    intro st a rest h
    by_cases hacc : m.accept st = true
    · simp only [scan, hacc, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, hacc⟩
    · simp [scan, hacc] at h
  | cons x r ih =>
    intro st a rest h
    cases hst : m.step st x with
    | some st' =>
      cases hsc : m.scan st' r with
      | none => simp [scan, hst, hsc] at h
      | some q =>
        obtain ⟨a', rest'⟩ := q
        obtain ⟨h1, h2⟩ := ih st' a' rest' hsc
        simp only [scan, hst, hsc, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨by rw [h1]; rfl, by rw [m.accepts_cons_some hst]; exact h2⟩
    | none =>
      by_cases hacc : m.accept st = true
      · simp only [scan, hst, hacc, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, hacc⟩
      · simp [scan, hst, hacc] at h

/-- A string the machine accepts, followed by the end or by an octet no state can
read, is returned whole. -/
theorem scan_complete {rest : Bytes} (hrest : ∀ x r, rest = x :: r → ∀ st, m.step st x = none) :
    ∀ (a : Bytes) (st : σ), m.accepts st a = true → m.scan st (a ++ rest) = some (a, rest) := by
  intro a
  induction a with
  | nil =>
    intro st h
    have hacc : m.accept st = true := h
    cases rest with
    | nil => simp [scan, hacc]
    | cons x r => simp [scan, hrest x r rfl st, hacc]
  | cons y a ih =>
    intro st h
    cases hst : m.step st y with
    | none => rw [m.accepts_cons_none hst] at h; cases h
    | some st' =>
      rw [m.accepts_cons_some hst] at h
      simp [scan, hst, ih st' h]

end Machine

/-! ## Runs of one class -/

/-- A run of the class followed by the end or by an octet outside it is what
`takeWhile` and `dropWhile` split off. -/
theorem span_exact {p : Byte → Bool} {rest : Bytes} (hrest : ∀ x r, rest = x :: r → p x = false)
    (a : Bytes) (h : a.all p = true) :
    (a ++ rest).takeWhile p = a ∧ (a ++ rest).dropWhile p = rest :=
  takeWhile_dropWhile_append p rest hrest a h

/-- An octet outside the class ends the run that `takeWhile` and `dropWhile` read. -/
theorem span_append_stop {p : Byte → Bool} (a : Bytes) {x : Byte} {t : Bytes} (hx : p x = false) :
    (a ++ x :: t).takeWhile p = a.takeWhile p ∧
      (a ++ x :: t).dropWhile p = a.dropWhile p ++ x :: t := by
  have e : a ++ x :: t = a.takeWhile p ++ (a.dropWhile p ++ x :: t) := by
    rw [← List.append_assoc, List.takeWhile_append_dropWhile]
  have hstop : ∀ y r, a.dropWhile p ++ x :: t = y :: r → p y = false := by
    intro y r hr
    cases hd : a.dropWhile p with
    | nil =>
      rw [hd] at hr
      cases hr
      exact hx
    | cons z zs =>
      rw [hd] at hr
      cases hr
      exact dropWhile_head p a _ _ hd
  have h := span_exact hstop (a.takeWhile p) (takeWhile_all p a)
  rw [← e] at h
  exact h

/-! ## dec-octet -/

/-- The dec-octet reading of the digits read so far: none yet, a dec-octet with
its value, or not a dec-octet. -/
inductive DecSt where
  | empty
  | ok (v : Nat)
  | bad

/-- One more octet. A dec-octet stays one when its value is not 0 (no leading
zero) and the new value is at most 255. -/
def DecSt.push : DecSt → Byte → DecSt
  | .empty, x => if isDigit x then .ok (digitVal x) else .bad
  | .ok v, x =>
    if isDigit x && v != 0 && decide (v * 10 + digitVal x ≤ 255) then .ok (v * 10 + digitVal x)
    else .bad
  | .bad, _ => .bad

def DecSt.isOk : DecSt → Bool
  | .ok _ => true
  | _ => false

/-- The reading of a whole string. -/
def decSt (g : Bytes) : DecSt := g.foldl DecSt.push .empty

theorem decSt_snoc (g : Bytes) (x : Byte) : decSt (g ++ [x]) = (decSt g).push x := by
  simp [decSt, List.foldl_append]

theorem foldl_push_bad : ∀ l : Bytes, l.foldl DecSt.push .bad = .bad
  | [] => rfl
  | _ :: l => foldl_push_bad l

theorem decSt_append_bad {a : Bytes} (h : decSt a = .bad) (b : Bytes) : decSt (a ++ b) = .bad := by
  unfold decSt at h ⊢
  rw [List.foldl_append, h]
  exact foldl_push_bad b

/-- dec-octet on the octets themselves: one digit; two digits, the first not "0";
"1" and two digits; "2", "0" to "4" and a digit; "25" and "0" to "5". -/
def decOctetB : Bytes → Bool
  | [a] => isDigit a
  | [a, b] => (0x31 ≤ a && a ≤ 0x39) && isDigit b
  | [a, b, c] =>
    (a == 0x31 && isDigit b && isDigit c) || (a == 0x32 && (0x30 ≤ b && b ≤ 0x34) && isDigit c) ||
      (a == 0x32 && b == 0x35 && (0x30 ≤ c && c ≤ 0x35))
  | _ => false

theorem decOctetB_iff (g : Bytes) : decOctetB g = true ↔ decOctet g := by
  constructor
  · intro h
    match g, h with
    | [a], h => exact Or.inl ⟨a, rfl, h⟩
    | [a, b], h =>
      simp only [decOctetB] at h
      rw [Bool.and_eq_true] at h
      exact Or.inr (Or.inl ⟨[a], [b], rfl, ⟨a, rfl, h.1⟩, ⟨b, rfl, h.2⟩⟩)
    | [a, b, c], h =>
      simp only [decOctetB, Bool.or_eq_true] at h
      rcases h with (h | h) | h
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨rfl, hb⟩, hc⟩ := h
        exact Or.inr (Or.inr (Or.inl ⟨[0x31], [b, c], rfl, rfl, [b], [c], rfl, ⟨b, rfl, hb⟩,
          [c], [], rfl, ⟨c, rfl, hc⟩, rfl⟩))
      · rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨rfl, hb⟩, hc⟩ := h
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨[0x32], [b, c], rfl, rfl, [b], [c], rfl,
          ⟨b, rfl, hb⟩, [c], [], rfl, ⟨c, rfl, hc⟩, rfl⟩)))
      · rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
        obtain ⟨⟨rfl, rfl⟩, hc⟩ := h
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨[0x32, 0x35], [c], rfl, rfl,
          ⟨c, rfl, hc⟩⟩))))
  · rintro (⟨a, rfl, ha⟩ | ⟨_, _, rfl, ⟨a, rfl, ha⟩, ⟨b, rfl, hb⟩⟩ |
      ⟨_, _, rfl, h1, _, _, rfl, ⟨b, rfl, hb⟩, _, _, rfl, ⟨c, rfl, hc⟩, hn⟩ |
      ⟨_, _, rfl, h2, _, _, rfl, ⟨b, rfl, hb⟩, _, _, rfl, ⟨c, rfl, hc⟩, hn⟩ |
      ⟨_, _, rfl, h25, ⟨c, rfl, hc⟩⟩ | h)
    · exact ha
    · show ((0x31 ≤ a && a ≤ 0x39) && isDigit b) = true
      rw [Bool.and_eq_true]
      exact ⟨ha, hb⟩
    · cases h1
      cases hn
      show decOctetB [0x31, b, c] = true
      simp [decOctetB, hb, hc]
    · cases h2
      cases hn
      show decOctetB [0x32, b, c] = true
      have hb' : (0x30 ≤ b && b ≤ 0x34) = true := hb
      simp only [decOctetB, Bool.or_eq_true]
      exact Or.inl (Or.inr (by rw [Bool.and_eq_true, Bool.and_eq_true]; exact ⟨⟨rfl, hb'⟩, hc⟩))
    · cases h25
      show decOctetB [0x32, 0x35, c] = true
      have hc' : (0x30 ≤ c && c ≤ 0x35) = true := hc
      simp only [decOctetB, Bool.or_eq_true]
      exact Or.inr (by rw [Bool.and_eq_true, Bool.and_eq_true]; exact ⟨⟨rfl, rfl⟩, hc'⟩)
    · exact h.elim

theorem push_empty (x : Byte) :
    DecSt.empty.push x = if isDigit x then .ok (digitVal x) else .bad := rfl

theorem push_ok (v : Nat) (x : Byte) :
    (DecSt.ok v).push x =
      if isDigit x = true ∧ v ≠ 0 ∧ v * 10 + digitVal x ≤ 255 then .ok (v * 10 + digitVal x)
      else .bad := by
  simp [DecSt.push, and_assoc]

theorem push_bad (x : Byte) : DecSt.bad.push x = .bad := rfl

theorem push_not_digit (d : DecSt) {x : Byte} (hx : isDigit x = false) : d.push x = .bad := by
  cases d <;> simp [DecSt.push, hx]

theorem decSt_isOk1 (a : Byte) : (decSt [a]).isOk = true ↔ decOctetB [a] = true := by
  show (DecSt.empty.push a).isOk = true ↔ isDigit a = true
  rw [push_empty]
  split <;> simp_all [DecSt.isOk]

theorem decSt_isOk2 (a b : Byte) : (decSt [a, b]).isOk = true ↔ decOctetB [a, b] = true := by
  show ((DecSt.empty.push a).push b).isOk = true ↔ _
  rw [push_empty]
  split
  · rw [push_ok]
    split <;>
      simp_all [DecSt.isOk, decOctetB, isDigit, digitVal, UInt8.le_iff_toNat_le] <;> omega
  · simp_all [push_bad, DecSt.isOk, decOctetB, isDigit, UInt8.le_iff_toNat_le]
    omega

theorem decSt_isOk3 (a b c : Byte) :
    (decSt [a, b, c]).isOk = true ↔ decOctetB [a, b, c] = true := by
  show (((DecSt.empty.push a).push b).push c).isOk = true ↔ _
  rw [push_empty]
  split
  · rw [push_ok]
    split
    · rw [push_ok]
      split <;>
        simp_all [DecSt.isOk, decOctetB, isDigit, digitVal, UInt8.le_iff_toNat_le,
          ← UInt8.toNat_inj] <;> omega
    · simp_all [push_bad, DecSt.isOk, decOctetB, isDigit, digitVal, UInt8.le_iff_toNat_le,
        ← UInt8.toNat_inj]
      omega
  · simp_all [push_bad, DecSt.isOk, decOctetB, isDigit, UInt8.le_iff_toNat_le,
      ← UInt8.toNat_inj]
    omega

theorem decSt_bad4 (a b c d : Byte) :
    (((DecSt.empty.push a).push b).push c).push d = .bad := by
  rw [push_empty]
  split
  · rw [push_ok]
    split
    · rw [push_ok]
      split
      · rw [push_ok]
        split
        · simp_all [isDigit, digitVal, UInt8.le_iff_toNat_le]
          omega
        · rfl
      · rfl
    · rfl
  · rfl

/-- The reading of a string is a dec-octet exactly when the string is one. -/
theorem decSt_isOk_iff (g : Bytes) : (decSt g).isOk = true ↔ decOctet g := by
  rw [← decOctetB_iff]
  match g with
  | [] => simp [decSt, DecSt.isOk, decOctetB]
  | [a] => exact decSt_isOk1 a
  | [a, b] => exact decSt_isOk2 a b
  | [a, b, c] => exact decSt_isOk3 a b c
  | a :: b :: c :: d :: r =>
    have h : decSt (a :: b :: c :: d :: r) = .bad := by
      show List.foldl DecSt.push ((((DecSt.empty.push a).push b).push c).push d) r = .bad
      rw [decSt_bad4]
      exact foldl_push_bad r
    rw [h]
    simp [DecSt.isOk, decOctetB]

/-- A dec-octet holds only digits. -/
theorem decOctet_digits {o : Bytes} (h : decOctet o) : ∀ x ∈ o, isDigit x = true := by
  intro x hx
  cases hd : isDigit x with
  | true => rfl
  | false =>
    obtain ⟨a, b, rfl⟩ := List.append_of_mem hx
    have hbad : decSt (a ++ x :: b) = .bad := by
      have e : a ++ x :: b = (a ++ [x]) ++ b := by simp
      rw [e]
      exact decSt_append_bad (by rw [decSt_snoc]; exact push_not_digit _ hd) b
    have hok := (decSt_isOk_iff _).mpr h
    rw [hbad] at hok
    cases hok

/-! ## IPv4address -/

/-- The IPv4 machine's state: the dots still to come and the dec-octet being read. -/
structure V4St where
  dots : Nat
  cur : DecSt

/-- dec-octet *( "." dec-octet ): a digit extends the current dec-octet, a "."
ends it when one more is due. -/
def v4 : Machine V4St where
  step st x :=
    if x == bDot then
      match st.cur, st.dots with
      | .ok _, k + 1 => some ⟨k, .empty⟩
      | _, _ => none
    else
      match st.cur.push x with
      | .bad => none
      | d => some ⟨st.dots, d⟩
  accept st := st.dots == 0 && st.cur.isOk

/-- IPv4address = dec-octet "." dec-octet "." dec-octet "." dec-octet -/
def ipv4B (s : Bytes) : Bool := v4.accepts ⟨3, .empty⟩ s

theorem v4_step_dot_ok (k v : Nat) : v4.step ⟨k + 1, .ok v⟩ bDot = some ⟨k, .empty⟩ := by
  simp [v4]

theorem v4_step_dot_none (k : Nat) (d : DecSt) (h : ∀ v k', ¬(d = .ok v ∧ k = k' + 1)) :
    v4.step ⟨k, d⟩ bDot = none := by
  cases d with
  | ok v =>
    cases k with
    | zero => simp [v4]
    | succ k => exact absurd ⟨rfl, rfl⟩ (h v k)
  | empty => simp [v4]
  | bad => simp [v4]

theorem v4_step_other (k : Nat) (d : DecSt) {x : Byte} (hx : x ≠ bDot) (hp : d.push x ≠ .bad) :
    v4.step ⟨k, d⟩ x = some ⟨k, d.push x⟩ := by
  have hx' : (x == bDot) = false := by simpa using hx
  show (if (x == bDot) = true then _ else
    (match d.push x with
     | .bad => none
     | d' => some (⟨k, d'⟩ : V4St))) = _
  rw [hx']
  cases h : d.push x with
  | bad => exact absurd h hp
  | empty => rfl
  | ok v => rfl

theorem v4_step_other_bad (k : Nat) (d : DecSt) {x : Byte} (hx : x ≠ bDot) (hp : d.push x = .bad) :
    v4.step ⟨k, d⟩ x = none := by
  simp [v4, hx, hp]

/-- `k` times "." dec-octet. -/
def DotOctets : Nat → Bytes → Prop
  | 0, t => t = []
  | k + 1, t => ∃ o t', t = bDot :: (o ++ t') ∧ decOctet o ∧ DotOctets k t'

theorem dotOctets_head {k : Nat} {x : Byte} {r : Bytes} (h : DotOctets k (x :: r)) : x = bDot := by
  cases k with
  | zero => cases h
  | succ k =>
    obtain ⟨o, t', he, _⟩ := h
    exact (List.cons.inj he).1

theorem decOctet_no_dot {g : Bytes} (h : decOctet g) : bDot ∉ g := by
  intro hm
  have := decOctet_digits h bDot hm
  revert this
  decide

/-- From a state that has read the digits `g` of a dec-octet, the machine accepts
the rest of that dec-octet followed by the remaining "." dec-octet. -/
theorem v4_accepts : ∀ (s : Bytes) (k : Nat) (g : Bytes),
    v4.accepts ⟨k, decSt g⟩ s = true ↔
      ∃ g' tail, s = g' ++ tail ∧ decOctet (g ++ g') ∧ DotOctets k tail := by
  intro s
  induction s with
  | nil =>
    intro k g
    rw [Machine.accepts_nil]
    constructor
    · intro h
      have h' : (k == 0 && (decSt g).isOk) = true := h
      rw [Bool.and_eq_true, beq_iff_eq] at h'
      obtain ⟨rfl, hok⟩ := h'
      exact ⟨[], [], rfl, by simpa using (decSt_isOk_iff g).mp hok, rfl⟩
    · rintro ⟨g', tail, he, hd, ht⟩
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp he.symm
      have hk : k = 0 := by
        cases k with
        | zero => rfl
        | succ k =>
          obtain ⟨o, t', h, _⟩ := ht
          cases h
      subst hk
      simp only [List.append_nil] at hd
      show ((0 : Nat) == 0 && (decSt g).isOk) = true
      rw [(decSt_isOk_iff g).mpr hd]
      rfl
  | cons x r ih =>
    intro k g
    by_cases hx : x = bDot
    · subst hx
      constructor
      · intro h
        cases hd : decSt g with
        | ok v =>
          cases k with
          | succ k =>
            have hst : v4.step ⟨k + 1, decSt g⟩ bDot = some ⟨k, decSt []⟩ := by
              rw [hd]
              exact v4_step_dot_ok k v
            rw [v4.accepts_cons_some hst] at h
            obtain ⟨g', tail, rfl, hg', ht⟩ := (ih k []).mp h
            refine ⟨[], bDot :: (g' ++ tail), rfl, ?_, g', tail, rfl, by simpa using hg', ht⟩
            have hok : (decSt g).isOk = true := by rw [hd]; rfl
            simpa using (decSt_isOk_iff g).mp hok
          | zero =>
            have hst : v4.step ⟨0, decSt g⟩ bDot = none :=
              v4_step_dot_none 0 _ (fun v k' hh => by cases hh.2)
            rw [v4.accepts_cons_none hst] at h
            cases h
        | empty =>
          have hst : v4.step ⟨k, decSt g⟩ bDot = none :=
            v4_step_dot_none k _ (fun v k' hh => by rw [hd] at hh; cases hh.1)
          rw [v4.accepts_cons_none hst] at h
          cases h
        | bad =>
          have hst : v4.step ⟨k, decSt g⟩ bDot = none :=
            v4_step_dot_none k _ (fun v k' hh => by rw [hd] at hh; cases hh.1)
          rw [v4.accepts_cons_none hst] at h
          cases h
      · rintro ⟨g', tail, he, hg, ht⟩
        cases g' with
        | cons y g3 =>
          have hy : bDot = y := (List.cons.inj he).1
          subst hy
          exact absurd (List.mem_append_right g (List.mem_cons_self ..)) (decOctet_no_dot hg)
        | nil =>
          have he' : tail = bDot :: r := he.symm
          subst he'
          simp only [List.append_nil] at hg
          cases k with
          | zero => cases ht
          | succ k =>
            obtain ⟨o, t', he2, ho, ht'⟩ := ht
            have hr : r = o ++ t' := (List.cons.inj he2).2
            have hok := (decSt_isOk_iff g).mpr hg
            cases hd : decSt g with
            | ok v =>
              rw [v4.accepts_cons_some (v4_step_dot_ok k v)]
              exact (ih k []).mpr ⟨o, t', hr, by simpa using ho, ht'⟩
            | empty => rw [hd] at hok; cases hok
            | bad => rw [hd] at hok; cases hok
    · have hnodot : ∀ (g' tail : Bytes), x :: r = g' ++ tail → DotOctets k tail →
          ∃ g3, g' = x :: g3 ∧ r = g3 ++ tail := by
        intro g' tail he ht
        cases g' with
        | nil =>
          have he' : tail = x :: r := he.symm
          subst he'
          exact absurd (dotOctets_head ht) hx
        | cons y g3 =>
          obtain ⟨h1, h2⟩ := List.cons.inj he
          exact ⟨g3, by rw [h1], h2⟩
      by_cases hp : (decSt g).push x = .bad
      · rw [v4.accepts_cons_none (v4_step_other_bad k _ hx hp)]
        constructor
        · intro h
          cases h
        · rintro ⟨g', tail, he, hg, ht⟩
          obtain ⟨g3, rfl, _⟩ := hnodot g' tail he ht
          have hbad : decSt (g ++ x :: g3) = .bad := by
            have e : g ++ x :: g3 = (g ++ [x]) ++ g3 := by simp
            rw [e]
            exact decSt_append_bad (by rw [decSt_snoc]; exact hp) g3
          have hok := (decSt_isOk_iff _).mpr hg
          rw [hbad] at hok
          cases hok
      · have hst : v4.step ⟨k, decSt g⟩ x = some ⟨k, decSt (g ++ [x])⟩ := by
          rw [decSt_snoc]
          exact v4_step_other k _ hx hp
        rw [v4.accepts_cons_some hst, ih k (g ++ [x])]
        constructor
        · rintro ⟨g', tail, rfl, hg, ht⟩
          exact ⟨x :: g', tail, rfl, by simpa using hg, ht⟩
        · rintro ⟨g', tail, he, hg, ht⟩
          obtain ⟨g3, rfl, hr⟩ := hnodot g' tail he ht
          exact ⟨g3, tail, hr, by simpa using hg, ht⟩

theorem ipv4address_iff (s : Bytes) :
    ipv4address s ↔ ∃ o tail, s = o ++ tail ∧ decOctet o ∧ DotOctets 3 tail := by
  constructor
  · rintro ⟨o1, _, rfl, h1, _, _, rfl, d1, o2, _, rfl, h2, _, _, rfl, d2, o3, _, rfl, h3, _, _,
      rfl, d3, o4, _, rfl, h4, hn⟩
    cases d1
    cases d2
    cases d3
    cases hn
    exact ⟨o1, _, rfl, h1, o2, _, rfl, h2, o3, _, rfl, h3, o4, [], rfl, h4, rfl⟩
  · rintro ⟨o1, _, rfl, h1, o2, _, rfl, h2, o3, _, rfl, h3, o4, _, rfl, h4, hn⟩
    cases hn
    exact ⟨o1, _, rfl, h1, [bDot], _, rfl, rfl, o2, _, rfl, h2, [bDot], _, rfl, rfl, o3, _, rfl,
      h3, [bDot], _, rfl, rfl, o4, [], rfl, h4, rfl⟩

theorem ipv4B_iff (s : Bytes) : ipv4B s = true ↔ ipv4address s := by
  rw [ipv4address_iff]
  have h := v4_accepts s 3 []
  simp only [List.nil_append] at h
  exact h

theorem dotOctets_chars : ∀ (k : Nat) (t : Bytes), DotOctets k t →
    t.all (fun x => isDigit x || x == bDot) = true
  | 0, _, h => by cases h; rfl
  | k + 1, _, ⟨o, t', he, ho, ht⟩ => by
    subst he
    have h1 : o.all (fun x => isDigit x || x == bDot) = true := by
      rw [List.all_eq_true]
      intro x hx
      simp [decOctet_digits ho x hx]
    simp [h1, dotOctets_chars k t' ht]

/-- An IPv4address is also a reg-name: its octets are digits and ".". -/
theorem ipv4_regName {s : Bytes} (h : ipv4address s) : regName s := by
  obtain ⟨o, tail, rfl, ho, ht⟩ := (ipv4address_iff s).mp h
  have h1 : o.all (fun x => isDigit x || x == bDot) = true := by
    rw [List.all_eq_true]
    intro x hx
    simp [decOctet_digits ho x hx]
  have hall : (o ++ tail).all (fun x => isDigit x || x == bDot) = true := by
    simp [h1, dotOctets_chars 3 tail ht]
  refine (regNameB_iff _).mp (pctAll_of_all ?_ _ hall)
  intro x hx
  simp only [Bool.or_eq_true, beq_iff_eq] at hx
  rcases hx with hx | rfl
  · simp [isRegChar, isUnreserved, hx]
  · decide

/-! ## IPvFuture -/

/-- unreserved / sub-delims / ":": the octets after the "." of an IPvFuture. -/
def isIpvFutureChar (x : Byte) : Bool := isUnreserved x || isSubDelim x || x == bColon

/-- IPvFuture at the front, read to its longest extent, and what follows it:
"v", hex digits, ".", and octets of the class. -/
def scanIpvFuture : Bytes → Option (Bytes × Bytes)
  | [] => none
  | v :: r =>
    if v == 0x76 || v == 0x56 then
      match r.dropWhile isHexdig with
      | [] => none
      | d :: r2 =>
        if d == bDot && !(r.takeWhile isHexdig).isEmpty &&
            !(r2.takeWhile isIpvFutureChar).isEmpty then
          some (v :: (r.takeWhile isHexdig ++ d :: r2.takeWhile isIpvFutureChar),
            r2.dropWhile isIpvFutureChar)
        else none
    else none

/-- IPvFuture = "v" 1*HEXDIG "." 1*( unreserved / sub-delims / ":" ) -/
def ipvFutureB (s : Bytes) : Bool :=
  match scanIpvFuture s with
  | some (_, []) => true
  | _ => false

theorem lowerByte_v (x : Byte) : lowerByte x = 0x76 ↔ (x = 0x76 ∨ x = 0x56) := by
  unfold lowerByte
  simp only [← UInt8.toNat_inj, UInt8.le_iff_toNat_le, Bool.and_eq_true, decide_eq_true_eq]
  split <;> simp [UInt8.toNat_add] at * <;> omega

/-- The case-insensitive literal "v" is the octet "v" or "V". -/
theorem litCI_v (x : Bytes) :
    litCI (str "v") x ↔ ∃ v, x = [v] ∧ (v == 0x76 || v == 0x56) = true := by
  have hv : lowerBytes (str "v") = [0x76] := by decide
  show (lowerBytes x == lowerBytes (str "v")) = true ↔ _
  rw [hv, beq_iff_eq]
  constructor
  · intro h
    cases x with
    | nil => cases h
    | cons v t =>
      cases t with
      | cons _ _ => cases (List.cons.inj h).2
      | nil => exact ⟨v, rfl, by simpa using (lowerByte_v v).mp (List.cons.inj h).1⟩
  · rintro ⟨v, rfl, hv'⟩
    show [lowerByte v] = [0x76]
    rw [(lowerByte_v v).mpr (by simpa using hv')]

theorem isEmpty_false {l : Bytes} (h : l.isEmpty = false) : l ≠ [] := by
  rintro rfl
  cases h

theorem ipvFuture_iff (s : Bytes) :
    ipvFuture s ↔ ∃ v hx t, s = v :: (hx ++ bDot :: t) ∧ (v == 0x76 || v == 0x56) = true ∧
      hx ≠ [] ∧ hx.all isHexdig = true ∧ t ≠ [] ∧ t.all isIpvFutureChar = true := by
  constructor
  · rintro ⟨x, _, rfl, hx, hxs, _, rfl, hh, _, _, rfl, hd, t, _, rfl, ht, hn⟩
    obtain ⟨v, rfl, hv⟩ := (litCI_v x).mp hx
    cases hd
    cases hn
    obtain ⟨hl1, ha1⟩ := (repMin_oneOf_iff _ 1 hxs).mp hh
    obtain ⟨hl2, ha2⟩ := (repMin_oneOf_iff _ 1 t).mp ht
    refine ⟨v, hxs, t, by simp, hv, ?_, ha1, ?_, ha2⟩
    · rintro rfl
      simp at hl1
    · rintro rfl
      simp at hl2
  · rintro ⟨v, hxs, t, rfl, hv, hne1, ha1, hne2, ha2⟩
    have hl1 : 1 ≤ hxs.length := by
      cases hxs with
      | nil => exact absurd rfl hne1
      | cons _ _ => simp
    have hl2 : 1 ≤ t.length := by
      cases t with
      | nil => exact absurd rfl hne2
      | cons _ _ => simp
    exact ⟨[v], _, rfl, (litCI_v _).mpr ⟨v, rfl, hv⟩, hxs, _, rfl,
      (repMin_oneOf_iff _ 1 hxs).mpr ⟨hl1, ha1⟩, [bDot], _, rfl, rfl, t, [], by simp,
      (repMin_oneOf_iff _ 1 t).mpr ⟨hl2, ha2⟩, rfl⟩

theorem scanIpvFuture_sound {s a rest : Bytes} (h : scanIpvFuture s = some (a, rest)) :
    s = a ++ rest ∧ ipvFuture a := by
  cases s with
  | nil => simp [scanIpvFuture] at h
  | cons v r =>
    by_cases hv : (v == 0x76 || v == 0x56) = true
    · cases hdw : r.dropWhile isHexdig with
      | nil => simp [scanIpvFuture, hv, hdw] at h
      | cons d r2 =>
        by_cases hc : (d == bDot && !(r.takeWhile isHexdig).isEmpty &&
            !(r2.takeWhile isIpvFutureChar).isEmpty) = true
        · simp only [scanIpvFuture, hv, hdw, hc, ite_true, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
          obtain ⟨⟨rfl, hA⟩, hB⟩ := hc
          have e1 := List.takeWhile_append_dropWhile (p := isHexdig) (l := r)
          rw [hdw] at e1
          have e2 := List.takeWhile_append_dropWhile (p := isIpvFutureChar) (l := r2)
          have e : r = r.takeWhile isHexdig ++
              bDot :: (r2.takeWhile isIpvFutureChar ++ r2.dropWhile isIpvFutureChar) := by
            rw [e2]
            exact e1.symm
          refine ⟨?_, (ipvFuture_iff _).mpr ⟨v, _, _, rfl, hv, isEmpty_false hA,
            takeWhile_all _ _, isEmpty_false hB, takeWhile_all _ _⟩⟩
          simp only [List.cons_append, List.append_assoc]
          exact congrArg (v :: ·) e
        · simp [scanIpvFuture, hv, hdw, hc] at h
    · simp [scanIpvFuture, hv] at h

theorem scanIpvFuture_complete {a rest : Bytes} (ha : ipvFuture a)
    (hrest : ∀ x r, rest = x :: r → isIpvFutureChar x = false) :
    scanIpvFuture (a ++ rest) = some (a, rest) := by
  obtain ⟨v, hx, t, rfl, hv, hne1, ha1, hne2, ha2⟩ := (ipvFuture_iff a).mp ha
  have s1 := span_exact (p := isHexdig) (rest := bDot :: (t ++ rest))
    (by intro x r h; cases h; decide) hx ha1
  have s2 := span_exact hrest t ha2
  have e : (v :: (hx ++ bDot :: t)) ++ rest = v :: (hx ++ bDot :: (t ++ rest)) := by simp
  rw [e]
  cases hx with
  | nil => exact absurd rfl hne1
  | cons h0 hx' =>
    cases t with
    | nil => exact absurd rfl hne2
    | cons t0 t' =>
      simp only [scanIpvFuture, hv, ite_true, s1.1, s1.2, s2.1, s2.2]
      simp

theorem ipvFutureB_iff (s : Bytes) : ipvFutureB s = true ↔ ipvFuture s := by
  constructor
  · intro h
    unfold ipvFutureB at h
    cases hs : scanIpvFuture s with
    | none => simp [hs] at h
    | some q =>
      obtain ⟨a, rest⟩ := q
      cases rest with
      | cons _ _ => simp [hs] at h
      | nil =>
        obtain ⟨e, ha⟩ := scanIpvFuture_sound hs
        rw [e]
        simpa using ha
  · intro h
    have := scanIpvFuture_complete (rest := []) h (fun x r hr => by cases hr)
    simp only [List.append_nil] at this
    simp [ipvFutureB, this]

/-! ## IPv6address -/

/-- The IPv6 machine's state. `c` counts the groups read before the current one,
`dc` says whether "::" was seen. -/
inductive V6 where
  /-- Nothing read. -/
  | start
  /-- A single ":" at the very start; the second must follow. -/
  | colon
  /-- After the ":" that ends a group. -/
  | sep (c : Nat) (dc : Bool)
  /-- Just after "::". -/
  | dcolon (c : Nat)
  /-- Inside a group: `n` hex digits read, with their dec-octet reading. -/
  | group (c : Nat) (dc : Bool) (n : Nat) (d : DecSt)
  /-- Inside the trailing IPv4address, after its first ".". -/
  | v4 (c : Nat) (dc : Bool) (st : V4St)

/-- The group count fits: at most seven groups beside a "::", exactly eight
without one. -/
def v6Fits (dc : Bool) (n : Nat) : Bool := if dc then decide (n ≤ 7) else n == 8

/-- Groups of 1 to 4 hex digits separated by ":", at most one "::", and an
IPv4address in place of the last two groups. A "." in a group that reads as a
dec-octet makes it the first octet of the IPv4address. -/
def v6 : Machine V6 where
  step st x :=
    match st with
    | .start =>
      if x == bColon then some .colon
      else if isHexdig x then some (.group 0 false 1 (DecSt.empty.push x))
      else none
    | .colon => if x == bColon then some (.dcolon 0) else none
    | .sep c dc =>
      if isHexdig x then some (.group c dc 1 (DecSt.empty.push x))
      else if x == bColon && !dc then some (.dcolon c)
      else none
    | .dcolon c => if isHexdig x then some (.group c true 1 (DecSt.empty.push x)) else none
    | .group c dc n d =>
      if x == bColon then some (.sep (c + 1) dc)
      else if x == bDot then (if d.isOk then some (.v4 c dc ⟨2, .empty⟩) else none)
      else if isHexdig x && decide (n < 4) then some (.group c dc (n + 1) (d.push x))
      else none
    | .v4 c dc st => (v4.step st x).map (.v4 c dc)
  accept st :=
    match st with
    | .dcolon c => decide (c ≤ 7)
    | .group c dc _ _ => v6Fits dc (c + 1)
    | .v4 c dc st => v4.accept st && v6Fits dc (c + 2)
    | _ => false

/-- IPv6address, the nine alternatives of RFC 3986 3.2.2, in one pass. -/
def ipv6B (s : Bytes) : Bool := v6.accepts .start s

/-- The octets an IPv6address is written with. -/
def isV6Char (x : Byte) : Bool := isHexdig x || x == bColon || x == bDot

/-- No state reads an octet outside hex digits, ":" and ".". -/
theorem v6_step_none {x : Byte} (hx : isV6Char x = false) (st : V6) : v6.step st x = none := by
  simp only [isV6Char, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hx
  obtain ⟨⟨h1, h2⟩, h3⟩ := hx
  have hdig : isDigit x = false := by
    cases hd : isDigit x with
    | false => rfl
    | true => simp [isHexdig, hd] at h1
  cases st with
  | v4 c dc st =>
    obtain ⟨k, d⟩ := st
    show (v4.step ⟨k, d⟩ x).map (V6.v4 c dc) = none
    rw [v4_step_other_bad k d h3 (push_not_digit d hdig)]
    rfl
  | start => simp [v6, h1, h2]
  | colon => simp [v6, h2]
  | sep c dc => simp [v6, h1, h2]
  | dcolon c => simp [v6, h1]
  | group c dc n d => simp [v6, h1, h2, h3]

/-! ### The nine alternatives as one shape

An IPv6address is either eight groups with no "::" (the last two may be an
IPv4address), or groups, "::", and more groups, at most seven in all. -/

/-- Groups from a group position to the end, with their count: `h16`, or an
IPv4address (two groups), or `h16 ":"` and more. -/
inductive V6Tail : Nat → Bytes → Prop
  | last {g : Bytes} : h16 g → V6Tail 1 g
  | v4 {s : Bytes} : ipv4address s → V6Tail 2 s
  | cons {g r : Bytes} {n : Nat} : h16 g → V6Tail n r → V6Tail (n + 1) (g ++ bColon :: r)

/-- What follows "::": nothing, or groups. -/
@[reducible] def V6Post (k : Nat) (post : Bytes) : Prop := (post = [] ∧ k = 0) ∨ V6Tail k post

/-- What precedes the second ":" of "::": a lone ":" (no group before), or `j`
groups each followed by ":". -/
@[reducible] def V6Pre (j : Nat) (x : Bytes) : Prop :=
  (j = 0 ∧ x = [bColon]) ∨ (1 ≤ j ∧ rep j h16c x)

/-- The one shape. -/
def V6NF (s : Bytes) : Prop :=
  V6Tail 8 s ∨
    ∃ j x post k, s = x ++ bColon :: post ∧ V6Pre j x ∧ V6Post k post ∧ j + k ≤ 7

theorem str_colons : str "::" = [bColon, bColon] := by decide

theorem h16_iff (g : Bytes) :
    h16 g ↔ 1 ≤ g.length ∧ g.length ≤ 4 ∧ g.all isHexdig = true :=
  repRange_oneOf_iff isHexdig 1 4 g

theorem h16c_of {g : Bytes} (hg : h16 g) : h16c (g ++ [bColon]) := ⟨g, [bColon], rfl, hg, rfl⟩

theorem rep_snoc {p : Lang} {b : Bytes} (hb : p b) :
    ∀ (n : Nat) (a : Bytes), rep n p a → rep (n + 1) p (a ++ b)
  | 0, a, h => by
    cases h
    exact ⟨b, [], by simp, hb, rfl⟩
  | n + 1, _, ⟨a1, a2, he, h1, h2⟩ => by
    subst he
    exact ⟨a1, a2 ++ b, by simp, h1, rep_snoc hb n a2 h2⟩

theorem rep_unsnoc {p : Lang} :
    ∀ (n : Nat) (x : Bytes), rep (n + 1) p x → ∃ a b, x = a ++ b ∧ rep n p a ∧ p b
  | 0, _, ⟨b, _, he, hb, hn⟩ => by
    cases hn
    subst he
    exact ⟨[], b, by simp, rfl, hb⟩
  | n + 1, _, ⟨a1, r, he, h1, hr⟩ => by
    subst he
    obtain ⟨a, b, rfl, ha, hb⟩ := rep_unsnoc n r hr
    exact ⟨a1 ++ a, b, by simp, ⟨a1, a, rfl, h1, ha⟩, hb⟩

theorem cats2 {a b : Lang} {p q : Bytes} (ha : a p) (hb : b q) : cats [a, b] (p ++ (q ++ [])) :=
  ⟨p, _, rfl, ha, q, [], rfl, hb, rfl⟩

theorem cats3 {a b c : Lang} {p q z : Bytes} (ha : a p) (hb : b q) (hc : c z) :
    cats [a, b, c] (p ++ (q ++ z)) :=
  ⟨p, _, rfl, ha, q, _, rfl, hb, z, [], (List.append_nil z).symm, hc, rfl⟩

theorem cats4 {a b c d : Lang} {p q z w : Bytes} (ha : a p) (hb : b q) (hc : c z) (hd : d w) :
    cats [a, b, c, d] (p ++ (q ++ (z ++ w))) :=
  ⟨p, _, rfl, ha, q, _, rfl, hb, z, _, rfl, hc, w, [], (List.append_nil w).symm, hd, rfl⟩

theorem cats2_inv {a b : Lang} {s : Bytes} (h : cats [a, b] s) :
    ∃ p q, s = p ++ q ∧ a p ∧ b q := by
  obtain ⟨p, _, rfl, ha, q, _, rfl, hb, hn⟩ := h
  cases hn
  exact ⟨p, q, by simp, ha, hb⟩

theorem cats3_inv {a b c : Lang} {s : Bytes} (h : cats [a, b, c] s) :
    ∃ p q z, s = p ++ (q ++ z) ∧ a p ∧ b q ∧ c z := by
  obtain ⟨p, _, rfl, ha, q, _, rfl, hb, z, _, rfl, hc, hn⟩ := h
  cases hn
  exact ⟨p, q, z, by simp, ha, hb, hc⟩

theorem cats4_inv {a b c d : Lang} {s : Bytes} (h : cats [a, b, c, d] s) :
    ∃ p q z w, s = p ++ (q ++ (z ++ w)) ∧ a p ∧ b q ∧ c z ∧ d w := by
  obtain ⟨p, _, rfl, ha, q, _, rfl, hb, z, _, rfl, hc, w, _, rfl, hd, hn⟩ := h
  cases hn
  exact ⟨p, q, z, w, by simp, ha, hb, hc, hd⟩

/-- ls32 is two groups. -/
theorem tail_ls32 {y : Bytes} (h : ls32 y) : V6Tail 2 y := by
  rcases h with h | hv
  · obtain ⟨g1, q, g2, rfl, h1, hq, h2⟩ := cats3_inv h
    cases hq
    exact V6Tail.cons h1 (V6Tail.last h2)
  · exact V6Tail.v4 hv

theorem ls32_of {g1 g2 : Bytes} (h1 : h16 g1) (h2 : h16 g2) : ls32 (g1 ++ bColon :: g2) :=
  Or.inl (cats3 (q := [bColon]) h1 rfl h2)

/-- `n` times `h16 ":"` before groups adds `n` groups. -/
theorem tail_rep {k : Nat} {y : Bytes} (hy : V6Tail k y) :
    ∀ (n : Nat) (x : Bytes), rep n h16c x → V6Tail (k + n) (x ++ y)
  | 0, _, h => by
    cases h
    exact hy
  | n + 1, _, ⟨a, b, he, ⟨g, c, hga, hg, hc⟩, hb⟩ => by
    subst he
    subst hga
    cases hc
    have e : (g ++ [bColon] ++ b) ++ y = g ++ bColon :: (b ++ y) := by simp
    rw [e]
    exact V6Tail.cons hg (tail_rep hy n b hb)

/-- Groups are one `h16`, or some `h16 ":"` and an ls32. -/
theorem tail_inv {k : Nat} {s : Bytes} (h : V6Tail k s) :
    (k = 1 ∧ h16 s) ∨ ∃ m x y, k = m + 2 ∧ s = x ++ y ∧ rep m h16c x ∧ ls32 y := by
  induction h with
  | last hg => exact Or.inl ⟨rfl, hg⟩
  | v4 hv => exact Or.inr ⟨0, [], _, rfl, rfl, rfl, Or.inr hv⟩
  | @cons g r n hg _ ih =>
    rcases ih with ⟨rfl, hr⟩ | ⟨m, x, y, rfl, rfl, hx, hy⟩
    · exact Or.inr ⟨0, [], _, rfl, rfl, rfl, ls32_of hg hr⟩
    · exact Or.inr ⟨m + 1, g ++ [bColon] ++ x, y, rfl, by simp, ⟨g ++ [bColon], x, rfl, h16c_of hg, hx⟩,
        hy⟩

/-- `x` then the second ":" then `post` is `p`, "::" and `post`. -/
theorem glue {x p : Bytes} (he : x ++ [bColon] = p ++ str "::") (post : Bytes) :
    x ++ bColon :: post = p ++ (str "::" ++ post) := by
  rw [← List.append_assoc, ← he]
  simp

theorem nf_of_parts {j k : Nat} {x p post : Bytes} (hj : V6Pre j x)
    (he : x ++ [bColon] = p ++ str "::") (hp : V6Post k post) (hb : j + k ≤ 7) :
    V6NF (p ++ (str "::" ++ post)) :=
  Or.inr ⟨j, x, post, k, (glue he post).symm, hj, hp, hb⟩

theorem pre_of_h16pre {i : Nat} {p : Bytes} (h : h16pre i p) :
    ∃ j x, j ≤ i + 1 ∧ V6Pre j x ∧ x ++ [bColon] = p ++ str "::" := by
  rcases h with h | ⟨y, g, rfl, ⟨n, _, hn, hy⟩, hg⟩
  · cases h
    exact ⟨0, [bColon], by omega, Or.inl ⟨rfl, rfl⟩, by decide⟩
  · exact ⟨n + 1, y ++ (g ++ [bColon]), by omega, Or.inr ⟨by omega, rep_snoc (h16c_of hg) n y hy⟩,
      by simp [str_colons]⟩

theorem pre_of_opt {p : Bytes} (h : opt h16 p) :
    ∃ j x, j ≤ 1 ∧ V6Pre j x ∧ x ++ [bColon] = p ++ str "::" := by
  rcases h with h | hg
  · cases h
    exact ⟨0, [bColon], by omega, Or.inl ⟨rfl, rfl⟩, by decide⟩
  · exact ⟨1, p ++ [bColon], Nat.le_refl 1,
      Or.inr ⟨Nat.le_refl 1, p ++ [bColon], [], by simp, h16c_of hg, rfl⟩, by simp [str_colons]⟩

theorem h16pre_of (i : Nat) {j : Nat} {x : Bytes} (h : V6Pre j x) (hj : j ≤ i + 1) :
    ∃ p, h16pre i p ∧ x ++ [bColon] = p ++ str "::" := by
  rcases h with ⟨rfl, rfl⟩ | ⟨h1, hx⟩
  · exact ⟨[], Or.inl rfl, by decide⟩
  · cases j with
    | zero => omega
    | succ j =>
      obtain ⟨y, b, rfl, hy, ⟨g, c, rfl, hg, hc⟩⟩ := rep_unsnoc j x hx
      cases hc
      exact ⟨y ++ g, Or.inr ⟨y, g, rfl, ⟨j, Nat.zero_le _, by omega, hy⟩, hg⟩, by simp [str_colons]⟩

theorem opt_of {j : Nat} {x : Bytes} (h : V6Pre j x) (hj : j ≤ 1) :
    ∃ p, opt h16 p ∧ x ++ [bColon] = p ++ str "::" := by
  rcases h with ⟨rfl, rfl⟩ | ⟨h1, hx⟩
  · exact ⟨[], Or.inl rfl, by decide⟩
  · have hj1 : j = 1 := by omega
    subst hj1
    obtain ⟨a, b, rfl, ⟨g, c, rfl, hg, hc⟩, hn⟩ := hx
    cases hc
    cases hn
    exact ⟨g, Or.inr hg, by simp [str_colons]⟩

/-- The nine alternatives have the one shape. -/
theorem ipv6_nf {s : Bytes} (h : ipv6address s) : V6NF s := by
  rcases h with h | h | h | h | h | h | h | h | h | h
  · obtain ⟨x, y, rfl, hx, hy⟩ := h
    exact Or.inl (tail_rep (tail_ls32 hy) 6 x hx)
  · obtain ⟨q, z, w, rfl, hq, hz, hw⟩ := cats3_inv h
    cases hq
    exact nf_of_parts (p := []) (j := 0) (x := [bColon]) (Or.inl ⟨rfl, rfl⟩) (by decide)
      (Or.inr (tail_rep (tail_ls32 hw) 5 z hz)) (by omega)
  · obtain ⟨p, q, z, w, rfl, hp, hq, hz, hw⟩ := cats4_inv h
    cases hq
    obtain ⟨j, x, hj, hpre, he⟩ := pre_of_opt hp
    exact nf_of_parts hpre he (Or.inr (tail_rep (tail_ls32 hw) 4 z hz)) (by omega)
  · obtain ⟨p, q, z, w, rfl, hp, hq, hz, hw⟩ := cats4_inv h
    cases hq
    obtain ⟨j, x, hj, hpre, he⟩ := pre_of_h16pre hp
    exact nf_of_parts hpre he (Or.inr (tail_rep (tail_ls32 hw) 3 z hz)) (by omega)
  · obtain ⟨p, q, z, w, rfl, hp, hq, hz, hw⟩ := cats4_inv h
    cases hq
    obtain ⟨j, x, hj, hpre, he⟩ := pre_of_h16pre hp
    exact nf_of_parts hpre he (Or.inr (tail_rep (tail_ls32 hw) 2 z hz)) (by omega)
  · obtain ⟨p, q, z, w, rfl, hp, hq, hz, hw⟩ := cats4_inv h
    cases hq
    obtain ⟨j, x, hj, hpre, he⟩ := pre_of_h16pre hp
    exact nf_of_parts hpre he
      (Or.inr (tail_rep (tail_ls32 hw) 1 z ⟨z, [], (List.append_nil z).symm, hz, rfl⟩)) (by omega)
  · obtain ⟨p, q, w, rfl, hp, hq, hw⟩ := cats3_inv h
    cases hq
    obtain ⟨j, x, hj, hpre, he⟩ := pre_of_h16pre hp
    exact nf_of_parts hpre he (Or.inr (tail_ls32 hw)) (by omega)
  · obtain ⟨p, q, w, rfl, hp, hq, hw⟩ := cats3_inv h
    cases hq
    obtain ⟨j, x, hj, hpre, he⟩ := pre_of_h16pre hp
    exact nf_of_parts hpre he (Or.inr (V6Tail.last hw)) (by omega)
  · obtain ⟨p, q, rfl, hp, hq⟩ := cats2_inv h
    cases hq
    obtain ⟨j, x, hj, hpre, he⟩ := pre_of_h16pre hp
    have h9 := nf_of_parts (post := []) (k := 0) hpre he (Or.inl ⟨rfl, rfl⟩) (by omega)
    rw [List.append_nil] at h9
    exact h9
  · exact h.elim

/-- The one shape is one of the nine alternatives. -/
theorem nf_ipv6 {s : Bytes} (h : V6NF s) : ipv6address s := by
  rcases h with h | ⟨j, x, post, k, rfl, hj, hp, hb⟩
  · rcases tail_inv h with ⟨h8, _⟩ | ⟨m, x, y, hm, rfl, hx, hy⟩
    · omega
    · have hm6 : m = 6 := by omega
      subst hm6
      exact Or.inl ⟨x, y, rfl, hx, hy⟩
  · rcases hp with ⟨rfl, rfl⟩ | ht
    · obtain ⟨p, hp, he⟩ := h16pre_of 6 hj (by omega)
      rw [glue he]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (cats2 hp rfl)))))))))
    · rcases tail_inv ht with ⟨rfl, hg⟩ | ⟨m, z, w, rfl, rfl, hz, hw⟩
      · obtain ⟨p, hp, he⟩ := h16pre_of 5 hj (by omega)
        rw [glue he]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (cats3 hp rfl hg))))))))
      · rcases m with _ | _ | _ | _ | _ | _ | m
        · cases hz
          obtain ⟨p, hp, he⟩ := h16pre_of 4 hj (by omega)
          rw [glue he]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (cats3 hp rfl hw)))))))
        · obtain ⟨a, b, rfl, ha, hn⟩ := hz
          cases hn
          rw [List.append_nil]
          obtain ⟨p, hp, he⟩ := h16pre_of 3 hj (by omega)
          rw [glue he]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (cats4 hp rfl ha hw))))))
        · obtain ⟨p, hp, he⟩ := h16pre_of 2 hj (by omega)
          rw [glue he]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (cats4 hp rfl hz hw)))))
        · obtain ⟨p, hp, he⟩ := h16pre_of 1 hj (by omega)
          rw [glue he]
          exact Or.inr (Or.inr (Or.inr (Or.inl (cats4 hp rfl hz hw))))
        · obtain ⟨p, hp, he⟩ := opt_of hj (by omega)
          rw [glue he]
          exact Or.inr (Or.inr (Or.inl (cats4 hp rfl hz hw)))
        · rcases hj with ⟨rfl, rfl⟩ | ⟨h1, _⟩
          · have he : [bColon] ++ [bColon] = ([] : Bytes) ++ str "::" := by decide
            rw [glue he]
            show ipv6address (str "::" ++ (z ++ w))
            exact Or.inr (Or.inl (cats3 rfl hz hw))
          · omega
        · omega

/-! ### The machine reads exactly that shape -/

theorem Machine.reach_cons_some {σ : Type} (m : Machine σ) {st st' : σ} {x : Byte}
    (h : m.step st x = some st') (r : Bytes) : m.reach st (x :: r) = m.reach st' r := by
  simp [Machine.reach, h]

theorem hex_ne {x : Byte} (h : isHexdig x = true) : x ≠ bColon ∧ x ≠ bDot := by
  constructor <;>
    (rintro rfl
     exact absurd h (by decide))

/-- A state from which a hex digit starts group number `c + 1`. -/
def V6Entry (st : V6) (c : Nat) (dc : Bool) : Prop :=
  ∀ x, isHexdig x = true → v6.step st x = some (.group c dc 1 (decSt [x]))

theorem entry_start : V6Entry .start 0 false := by
  intro x hx
  show _ = some (V6.group 0 false 1 (DecSt.empty.push x))
  simp [v6, (hex_ne hx).1, hx]

theorem entry_sep (c : Nat) (dc : Bool) : V6Entry (.sep c dc) c dc := by
  intro x hx
  show _ = some (V6.group c dc 1 (DecSt.empty.push x))
  simp [v6, hx]

theorem entry_dcolon (c : Nat) : V6Entry (.dcolon c) c true := by
  intro x hx
  show _ = some (V6.group c true 1 (DecSt.empty.push x))
  simp [v6, hx]

theorem step_start_colon : v6.step .start bColon = some .colon := by simp [v6]

theorem step_start_none {x : Byte} (h1 : isHexdig x = false) (h2 : x ≠ bColon) :
    v6.step .start x = none := by
  simp [v6, h1, h2]

theorem step_colon_colon : v6.step .colon bColon = some (.dcolon 0) := by simp [v6]

theorem step_colon_none {x : Byte} (h : x ≠ bColon) : v6.step .colon x = none := by
  simp [v6, h]

theorem step_sep_colon (c : Nat) : v6.step (.sep c false) bColon = some (.dcolon c) := by
  simp [v6, show isHexdig bColon = false from by decide]

theorem step_sep_none (c : Nat) (dc : Bool) {x : Byte} (h1 : isHexdig x = false)
    (h2 : ¬(x = bColon ∧ dc = false)) : v6.step (.sep c dc) x = none := by
  by_cases hc : x = bColon
  · subst hc
    cases dc with
    | false => exact absurd ⟨rfl, rfl⟩ h2
    | true => simp [v6, h1]
  · simp [v6, h1, hc]

theorem step_dcolon_none (c : Nat) {x : Byte} (h : isHexdig x = false) :
    v6.step (.dcolon c) x = none := by
  simp [v6, h]

theorem step_group_colon (c : Nat) (dc : Bool) (n : Nat) (d : DecSt) :
    v6.step (.group c dc n d) bColon = some (.sep (c + 1) dc) := by
  simp [v6]

theorem step_group_dot_ok (c : Nat) (dc : Bool) (n : Nat) {d : DecSt} (h : d.isOk = true) :
    v6.step (.group c dc n d) bDot = some (.v4 c dc ⟨2, .empty⟩) := by
  simp [v6, h, show bDot ≠ bColon from by decide]

theorem step_group_dot_bad (c : Nat) (dc : Bool) (n : Nat) {d : DecSt} (h : d.isOk = false) :
    v6.step (.group c dc n d) bDot = none := by
  simp [v6, h, show bDot ≠ bColon from by decide]

theorem step_group_hex (c : Nat) (dc : Bool) (g : Bytes) {x : Byte} (hx : isHexdig x = true)
    (hn : g.length < 4) :
    v6.step (.group c dc g.length (decSt g)) x =
      some (.group c dc (g ++ [x]).length (decSt (g ++ [x]))) := by
  obtain ⟨h1, h2⟩ := hex_ne hx
  rw [decSt_snoc, List.length_append]
  simp [v6, h1, h2, hx, hn]

theorem step_group_full (c : Nat) (dc : Bool) (n : Nat) (d : DecSt) {x : Byte}
    (h1 : x ≠ bColon) (h2 : x ≠ bDot) (hn : ¬ n < 4) : v6.step (.group c dc n d) x = none := by
  simp [v6, h1, h2, hn]

theorem step_group_other (c : Nat) (dc : Bool) (n : Nat) (d : DecSt) {x : Byte}
    (h1 : x ≠ bColon) (h2 : x ≠ bDot) (hx : isHexdig x = false) :
    v6.step (.group c dc n d) x = none := by
  simp [v6, h1, h2, hx]

/-- Inside the trailing IPv4address the IPv6 machine is the IPv4 machine. -/
theorem v6_accepts_v4 (c : Nat) (dc : Bool) : ∀ (s : Bytes) (st : V4St),
    v6.accepts (.v4 c dc st) s = (v4.accepts st s && v6Fits dc (c + 2)) := by
  intro s
  induction s with
  | nil => intro st; rfl
  | cons x r ih =>
    intro st
    cases h : v4.step st x with
    | none =>
      have h6 : v6.step (.v4 c dc st) x = none := by
        show (v4.step st x).map (V6.v4 c dc) = none
        rw [h]
        rfl
      rw [v6.accepts_cons_none h6, v4.accepts_cons_none h]
      rfl
    | some st' =>
      have h6 : v6.step (.v4 c dc st) x = some (.v4 c dc st') := by
        show (v4.step st x).map (V6.v4 c dc) = _
        rw [h]
        rfl
      rw [v6.accepts_cons_some h6, v4.accepts_cons_some h]
      exact ih st'

theorem decOctet_h16 {o : Bytes} (ho : decOctet o) : h16 o := by
  have hall : o.all isHexdig = true := by
    rw [List.all_eq_true]
    intro x hx
    simp [isHexdig, decOctet_digits ho x hx]
  have hb := (decOctetB_iff o).mpr ho
  refine (h16_iff o).mpr ?_
  match o, hb, hall with
  | [], hb, _ => exact absurd hb (by decide)
  | [_], _, hall => exact ⟨by simp, by simp, hall⟩
  | [_, _], _, hall => exact ⟨by simp, by simp, hall⟩
  | [_, _, _], _, hall => exact ⟨by simp, by simp, hall⟩
  | _ :: _ :: _ :: _ :: _, hb, _ => simp [decOctetB] at hb

/-- More hex digits of a group. -/
theorem reach_group_more (c : Nat) (dc : Bool) : ∀ (g' g : Bytes), g.length + g'.length ≤ 4 →
    g'.all isHexdig = true →
    v6.reach (.group c dc g.length (decSt g)) g' =
      some (.group c dc (g ++ g').length (decSt (g ++ g'))) := by
  intro g'
  induction g' with
  | nil =>
    intro g _ _
    rw [List.append_nil]
    rfl
  | cons x g' ih =>
    intro g hlen hall
    simp only [List.all_cons, Bool.and_eq_true] at hall
    simp only [List.length_cons] at hlen
    rw [v6.reach_cons_some (step_group_hex c dc g hall.1 (by omega))]
    have h := ih (g ++ [x]) (by simp only [List.length_append, List.length_singleton]; omega) hall.2
    have e : (g ++ [x]) ++ g' = g ++ x :: g' := by simp
    rw [e] at h
    exact h

/-- A whole group. -/
theorem reach_h16 {st : V6} {c : Nat} {dc : Bool} (he : V6Entry st c dc) {g : Bytes} (hg : h16 g) :
    v6.reach st g = some (.group c dc g.length (decSt g)) := by
  obtain ⟨h1, h2, h3⟩ := (h16_iff g).mp hg
  cases g with
  | nil => simp at h1
  | cons x g' =>
    simp only [List.all_cons, Bool.and_eq_true] at h3
    simp only [List.length_cons] at h2
    rw [v6.reach_cons_some (he x h3.1)]
    exact reach_group_more c dc g' [x] (by simp only [List.length_singleton]; omega) h3.2

/-- A group and its ":". -/
theorem reach_h16c {st : V6} {c : Nat} {dc : Bool} (he : V6Entry st c dc) {y : Bytes}
    (hy : h16c y) : v6.reach st y = some (.sep (c + 1) dc) := by
  obtain ⟨g, k, rfl, hg, hk⟩ := hy
  cases hk
  rw [v6.reach_append, reach_h16 he hg]
  show v6.reach (.group c dc g.length (decSt g)) [bColon] = _
  rw [v6.reach_cons_some (step_group_colon c dc _ _)]
  rfl

theorem reach_rep (dc : Bool) : ∀ (j : Nat) (x : Bytes) (c : Nat), rep j h16c x →
    v6.reach (.sep c dc) x = some (.sep (c + j) dc)
  | 0, _, c, h => by
    cases h
    rfl
  | j + 1, _, c, ⟨a, b, he, ha, hb⟩ => by
    subst he
    rw [v6.reach_append, reach_h16c (entry_sep c dc) ha]
    show v6.reach (.sep (c + 1) dc) b = _
    rw [reach_rep dc j b (c + 1) hb]
    have e : c + 1 + j = c + (j + 1) := by omega
    rw [e]

/-- Groups that fit the count are accepted from a group position. -/
theorem accepts_tail {k : Nat} {s : Bytes} (h : V6Tail k s) :
    ∀ (st : V6) (c : Nat) (dc : Bool), V6Entry st c dc → v6Fits dc (c + k) = true →
      v6.accepts st s = true := by
  induction h with
  | @last g hg =>
    intro st c dc he hf
    have h := v6.accepts_append (reach_h16 he hg) []
    rw [List.append_nil] at h
    rw [h]
    exact hf
  | @v4 s hv =>
    intro st c dc he hf
    obtain ⟨o, tail, rfl, ho, o2, t', rfl, ho2, ht'⟩ := (ipv4address_iff s).mp hv
    rw [v6.accepts_append (reach_h16 he (decOctet_h16 ho)),
      v6.accepts_cons_some (step_group_dot_ok c dc _ ((decSt_isOk_iff o).mpr ho)),
      v6_accepts_v4, hf, Bool.and_true]
    exact (v4_accepts (o2 ++ t') 2 []).mpr ⟨o2, t', rfl, ho2, ht'⟩
  | @cons g r n hg _ ih =>
    intro st c dc he hf
    have e : g ++ bColon :: r = (g ++ [bColon]) ++ r := by simp
    rw [e, v6.accepts_append (reach_h16c he (h16c_of hg))]
    refine ih _ (c + 1) dc (entry_sep _ _) ?_
    have e2 : c + 1 + n = c + (n + 1) := by omega
    rw [e2]
    exact hf

/-- The machine accepts every string of the shape. -/
theorem v6_complete {s : Bytes} (h : V6NF s) : v6.accepts .start s = true := by
  rcases h with h | ⟨j, x, post, k, rfl, hj, hp, hb⟩
  · exact accepts_tail h _ 0 false entry_start (by decide)
  · have hpost : ∀ c, c + k ≤ 7 → v6.accepts (.dcolon c) post = true := by
      intro c hc
      rcases hp with ⟨rfl, rfl⟩ | ht
      · show decide (c ≤ 7) = true
        simpa using hc
      · exact accepts_tail ht _ c true (entry_dcolon c) (by simpa [v6Fits] using hc)
    rcases hj with ⟨rfl, rfl⟩ | ⟨hj1, hx⟩
    · show v6.accepts .start (bColon :: bColon :: post) = true
      rw [v6.accepts_cons_some step_start_colon, v6.accepts_cons_some step_colon_colon]
      exact hpost 0 (by omega)
    · cases j with
      | zero => omega
      | succ j =>
        obtain ⟨a, b, rfl, ha, hb'⟩ := hx
        have hr : v6.reach .start (a ++ b) = some (.sep (j + 1) false) := by
          rw [v6.reach_append, reach_h16c entry_start ha]
          show v6.reach (.sep 1 false) b = _
          rw [reach_rep false j b 1 hb', Nat.add_comm]
        rw [v6.accepts_append hr, v6.accepts_cons_some (step_sep_colon (j + 1))]
        exact hpost (j + 1) (by omega)

/-- What the machine accepts from a group position, `c` groups read: groups that
fit, or (before any "::") more groups, the second ":" of a "::" and the rest. -/
def V6Sep (c : Nat) (dc : Bool) (s : Bytes) : Prop :=
  (∃ k, V6Tail k s ∧ v6Fits dc (c + k) = true) ∨
    (dc = false ∧ ∃ j x post k, s = x ++ bColon :: post ∧ rep j h16c x ∧ V6Post k post ∧
      c + j + k ≤ 7)

theorem sep_cons {c : Nat} {dc : Bool} {g r : Bytes} (hg : h16 g) (h : V6Sep (c + 1) dc r) :
    V6Sep c dc (g ++ bColon :: r) := by
  rcases h with ⟨k, ht, hf⟩ | ⟨hdc, j, x, post, k, rfl, hx, hp, hb⟩
  · refine Or.inl ⟨k + 1, V6Tail.cons hg ht, ?_⟩
    have e : c + (k + 1) = c + 1 + k := by omega
    rw [e]
    exact hf
  · exact Or.inr ⟨hdc, j + 1, g ++ [bColon] ++ x, post, k, by simp,
      ⟨g ++ [bColon], x, rfl, h16c_of hg, hx⟩, hp, by omega⟩

/-- What the machine accepts has the shape, from inside a group (having read `g`),
from a group position, and from just after "::". -/
theorem v6_sound : ∀ s : Bytes,
    (∀ (c : Nat) (dc : Bool) (g : Bytes), g ≠ [] → g.length ≤ 4 → g.all isHexdig = true →
      v6.accepts (.group c dc g.length (decSt g)) s = true → V6Sep c dc (g ++ s)) ∧
    (∀ (c : Nat) (dc : Bool), v6.accepts (.sep c dc) s = true → V6Sep c dc s) ∧
    (∀ c : Nat, v6.accepts (.dcolon c) s = true → ∃ k, V6Post k s ∧ c + k ≤ 7) := by
  intro s
  induction s with
  | nil =>
    refine ⟨?_, ?_, ?_⟩
    · intro c dc g hne hlen hall h
      have hf : v6Fits dc (c + 1) = true := h
      have h1 : 1 ≤ g.length := by
        cases g with
        | nil => exact absurd rfl hne
        | cons _ _ => simp
      rw [List.append_nil]
      exact Or.inl ⟨1, V6Tail.last ((h16_iff g).mpr ⟨h1, hlen, hall⟩), hf⟩
    · intro c dc h
      have h' : false = true := h
      cases h'
    · intro c h
      have h' : decide (c ≤ 7) = true := h
      exact ⟨0, Or.inl ⟨rfl, rfl⟩, by simpa using h'⟩
  | cons x r ih =>
    obtain ⟨ihG, ihS, ihD⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro c dc g hne hlen hall h
      have h1 : 1 ≤ g.length := by
        cases g with
        | nil => exact absurd rfl hne
        | cons _ _ => simp
      have hg : h16 g := (h16_iff g).mpr ⟨h1, hlen, hall⟩
      by_cases hc : x = bColon
      · subst hc
        rw [v6.accepts_cons_some (step_group_colon c dc _ _)] at h
        exact sep_cons hg (ihS (c + 1) dc h)
      · by_cases hd : x = bDot
        · subst hd
          cases hok : (decSt g).isOk with
          | false =>
            rw [v6.accepts_cons_none (step_group_dot_bad c dc _ hok)] at h
            cases h
          | true =>
            rw [v6.accepts_cons_some (step_group_dot_ok c dc _ hok), v6_accepts_v4,
              Bool.and_eq_true] at h
            obtain ⟨g', tail, hr, hg', ht⟩ := (v4_accepts r 2 []).mp h.1
            have hv : ipv4address (g ++ bDot :: r) :=
              (ipv4address_iff _).mpr ⟨g, bDot :: r, rfl, (decSt_isOk_iff g).mp hok, g', tail,
                by rw [hr], hg', ht⟩
            exact Or.inl ⟨2, V6Tail.v4 hv, h.2⟩
        · by_cases hh : isHexdig x = true
          · by_cases hn : g.length < 4
            · rw [v6.accepts_cons_some (step_group_hex c dc g hh hn)] at h
              have h2 := ihG c dc (g ++ [x]) (by simp)
                (by simp only [List.length_append, List.length_singleton]; omega)
                (by simp [hall, hh]) h
              have e : (g ++ [x]) ++ r = g ++ x :: r := by simp
              rw [e] at h2
              exact h2
            · rw [v6.accepts_cons_none (step_group_full c dc _ _ hc hd hn)] at h
              cases h
          · rw [v6.accepts_cons_none
              (step_group_other c dc _ _ hc hd (Bool.eq_false_iff.mpr hh))] at h
            cases h
    · intro c dc h
      by_cases hh : isHexdig x = true
      · rw [v6.accepts_cons_some (entry_sep c dc x hh)] at h
        exact ihG c dc [x] (by simp) (by simp) (by simp [hh]) h
      · by_cases hcd : x = bColon ∧ dc = false
        · obtain ⟨rfl, rfl⟩ := hcd
          rw [v6.accepts_cons_some (step_sep_colon c)] at h
          obtain ⟨k, hp, hb⟩ := ihD c h
          exact Or.inr ⟨rfl, 0, [], r, k, rfl, rfl, hp, by omega⟩
        · rw [v6.accepts_cons_none (step_sep_none c dc (Bool.eq_false_iff.mpr hh) hcd)] at h
          cases h
    · intro c h
      by_cases hh : isHexdig x = true
      · rw [v6.accepts_cons_some (entry_dcolon c x hh)] at h
        rcases ihG c true [x] (by simp) (by simp) (by simp [hh]) h with ⟨k, ht, hf⟩ | ⟨hdc, _⟩
        · exact ⟨k, Or.inr ht, by simpa [v6Fits] using hf⟩
        · cases hdc
      · rw [v6.accepts_cons_none (step_dcolon_none c (Bool.eq_false_iff.mpr hh))] at h
        cases h

/-- What the machine accepts has the shape. -/
theorem v6_start_sound {s : Bytes} (h : v6.accepts .start s = true) : V6NF s := by
  cases s with
  | nil =>
    have h' : false = true := h
    cases h'
  | cons x r =>
    by_cases hh : isHexdig x = true
    · rw [v6.accepts_cons_some (entry_start x hh)] at h
      rcases (v6_sound r).1 0 false [x] (by simp) (by simp) (by simp [hh]) h with
        ⟨k, ht, hf⟩ | ⟨_, j, y, post, k, he, hy, hp, hb⟩
      · have hk : k = 8 := by simpa [v6Fits] using hf
        subst hk
        exact Or.inl ht
      · cases j with
        | zero =>
          cases hy
          have he' : x :: r = bColon :: post := he
          rw [(List.cons.inj he').1] at hh
          exact absurd hh (by decide)
        | succ j => exact Or.inr ⟨j + 1, y, post, k, he, Or.inr ⟨by omega, hy⟩, hp, by omega⟩
    · have hh' : isHexdig x = false := Bool.eq_false_iff.mpr hh
      by_cases hc : x = bColon
      · subst hc
        rw [v6.accepts_cons_some step_start_colon] at h
        cases r with
        | nil =>
          have h' : false = true := h
          cases h'
        | cons y r' =>
          by_cases hy : y = bColon
          · subst hy
            rw [v6.accepts_cons_some step_colon_colon] at h
            obtain ⟨k, hp, hb⟩ := (v6_sound r').2.2 0 h
            exact Or.inr ⟨0, [bColon], r', k, rfl, Or.inl ⟨rfl, rfl⟩, hp, by omega⟩
          · rw [v6.accepts_cons_none (step_colon_none hy)] at h
            cases h
      · rw [v6.accepts_cons_none (step_start_none hh' hc)] at h
        cases h

theorem ipv6B_iff (s : Bytes) : ipv6B s = true ↔ ipv6address s :=
  ⟨fun h => nf_ipv6 (v6_start_sound h), fun h => v6_complete (ipv6_nf h)⟩

/-! ## IP-literal and host -/

/-- The input begins with "v" or "V". -/
def startsV : Bytes → Bool
  | x :: _ => x == 0x76 || x == 0x56
  | [] => false

/-- IP-literal at the front and what follows it: "[", an IPvFuture when a "v"
comes next and an IPv6address otherwise, and "]". -/
def scanIpLiteral : Bytes → Option (Bytes × Bytes)
  | [] => none
  | b :: r =>
    if b == bLBracket then
      match (if startsV r then scanIpvFuture r else v6.scan .start r) with
      | some (a, c :: rest) => if c == bRBracket then some (b :: (a ++ [c]), rest) else none
      | _ => none
    else none

/-- IP-literal = "[" ( IPv6address / IPvFuture ) "]" -/
def ipLiteralB (s : Bytes) : Bool :=
  match scanIpLiteral s with
  | some (_, []) => true
  | _ => false

theorem ipLiteral_iff (h : Bytes) :
    ipLiteral h ↔ ∃ a, h = bLBracket :: (a ++ [bRBracket]) ∧ (ipv6address a ∨ ipvFuture a) := by
  constructor
  · rintro ⟨_, _, rfl, h1, a, _, rfl, ha, _, _, rfl, h2, hn⟩
    cases h1
    cases h2
    cases hn
    exact ⟨a, rfl, ha⟩
  · rintro ⟨a, rfl, ha⟩
    exact ⟨[bLBracket], _, rfl, rfl, a, _, rfl, ha, [bRBracket], [], rfl, rfl, rfl⟩

theorem ipLiteral_starts {h : Bytes} (hl : ipLiteral h) : ∃ t, h = bLBracket :: t := by
  obtain ⟨a, rfl, _⟩ := (ipLiteral_iff h).mp hl
  exact ⟨_, rfl⟩

theorem ipv6_not_v {a : Bytes} (ha : ipv6address a) : startsV a = false := by
  have h := (ipv6B_iff a).mpr ha
  cases a with
  | nil => rfl
  | cons x r =>
    cases hv : startsV (x :: r) with
    | false => rfl
    | true =>
      have hx : (x == 0x76 || x == 0x56) = true := hv
      have hst : v6.step .start x = none := by
        apply v6_step_none
        simp only [Bool.or_eq_true, beq_iff_eq] at hx
        rcases hx with rfl | rfl <;> decide
      have h' : v6.accepts .start (x :: r) = true := h
      rw [v6.accepts_cons_none hst] at h'
      cases h'

theorem scanIpLiteral_sound {s h rest : Bytes} (hs : scanIpLiteral s = some (h, rest)) :
    s = h ++ rest ∧ ipLiteral h := by
  cases s with
  | nil => simp [scanIpLiteral] at hs
  | cons b r =>
    by_cases hb : b = bLBracket
    · subst hb
      have key : ∀ a c rest', r = a ++ c :: rest' → (ipv6address a ∨ ipvFuture a) →
          (if (c == bRBracket) = true then some (bLBracket :: (a ++ [c]), rest') else none) =
            some (h, rest) → bLBracket :: r = h ++ rest ∧ ipLiteral h := by
        intro a c rest' er ha hc
        by_cases hcb : c = bRBracket
        · subst hcb
          simp only [beq_self_eq_true, ite_true, Option.some.injEq, Prod.mk.injEq] at hc
          obtain ⟨rfl, rfl⟩ := hc
          exact ⟨by rw [er]; simp, (ipLiteral_iff _).mpr ⟨a, rfl, ha⟩⟩
        · simp [hcb] at hc
      by_cases hv : startsV r = true
      · cases hsc : scanIpvFuture r with
        | none => simp [scanIpLiteral, hv, hsc] at hs
        | some q =>
          obtain ⟨a, r1⟩ := q
          obtain ⟨er, ha⟩ := scanIpvFuture_sound hsc
          cases r1 with
          | nil => simp [scanIpLiteral, hv, hsc] at hs
          | cons c rest' =>
            apply key a c rest' er (Or.inr ha)
            simpa [scanIpLiteral, hv, hsc] using hs
      · cases hsc : v6.scan .start r with
        | none => simp [scanIpLiteral, hv, hsc] at hs
        | some q =>
          obtain ⟨a, r1⟩ := q
          obtain ⟨er, ha⟩ := v6.scan_sound _ _ _ _ hsc
          cases r1 with
          | nil => simp [scanIpLiteral, hv, hsc] at hs
          | cons c rest' =>
            apply key a c rest' er (Or.inl ((ipv6B_iff a).mp ha))
            simpa [scanIpLiteral, hv, hsc] using hs
    · simp [scanIpLiteral, hb] at hs

theorem scanIpLiteral_complete {h : Bytes} (hl : ipLiteral h) (rest : Bytes) :
    scanIpLiteral (h ++ rest) = some (h, rest) := by
  obtain ⟨a, rfl, ha⟩ := (ipLiteral_iff h).mp hl
  have e : (bLBracket :: (a ++ [bRBracket])) ++ rest = bLBracket :: (a ++ bRBracket :: rest) := by
    simp
  rw [e]
  rcases ha with ha | ha
  · have hv : startsV (a ++ bRBracket :: rest) = false := by
      have h0 := ipv6_not_v ha
      cases a with
      | nil => rfl
      | cons x r => exact h0
    have hsc : v6.scan .start (a ++ bRBracket :: rest) = some (a, bRBracket :: rest) :=
      v6.scan_complete (fun x r hr st => by cases hr; exact v6_step_none (by decide) st) a _
        ((ipv6B_iff a).mpr ha)
    simp [scanIpLiteral, hv, hsc]
  · have hv : startsV (a ++ bRBracket :: rest) = true := by
      obtain ⟨v, hx, t, rfl, hv, _⟩ := (ipvFuture_iff a).mp ha
      exact hv
    have hsc : scanIpvFuture (a ++ bRBracket :: rest) = some (a, bRBracket :: rest) :=
      scanIpvFuture_complete ha (fun x r hr => by cases hr; decide)
    simp [scanIpLiteral, hv, hsc]

theorem ipLiteralB_iff (s : Bytes) : ipLiteralB s = true ↔ ipLiteral s := by
  constructor
  · intro h
    unfold ipLiteralB at h
    cases hs : scanIpLiteral s with
    | none => simp [hs] at h
    | some q =>
      obtain ⟨a, rest⟩ := q
      cases rest with
      | cons _ _ => simp [hs] at h
      | nil =>
        obtain ⟨e, ha⟩ := scanIpLiteral_sound hs
        rw [e]
        simpa using ha
  · intro h
    have := scanIpLiteral_complete h []
    simp only [List.append_nil] at this
    simp [ipLiteralB, this]

/-- The input begins with "[". -/
def startsBracket : Bytes → Bool
  | x :: _ => x == bLBracket
  | [] => false

/-- host = IP-literal / IPv4address / reg-name. An IPv4address is also a
reg-name, and only an IP-literal begins with "[". -/
def hostB (s : Bytes) : Bool := if startsBracket s then ipLiteralB s else regNameB s

/-- A host is an IP-literal or a reg-name. -/
theorem host_iff (s : Bytes) : host s ↔ ipLiteral s ∨ regName s := by
  constructor
  · rintro (h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (ipv4_regName h)
    · exact Or.inr h
    · exact h.elim
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))

/-- A run of a class without "[" does not begin with "[". -/
theorem run_not_bracket {p : Byte → Bool} (hp : p bLBracket = false) {h r : Bytes}
    (hh : pctAll p h = true) (hr : startsBracket r = false) : startsBracket (h ++ r) = false := by
  cases h with
  | nil => exact hr
  | cons x t =>
    show (x == bLBracket) = false
    rcases pctAll_head hh with hx | hx
    · cases hb : x == bLBracket with
      | false => rfl
      | true =>
        rw [beq_iff_eq.mp hb, hp] at hx
        cases hx
    · rw [hx]
      rfl

theorem hostB_iff (s : Bytes) : hostB s = true ↔ host s := by
  rw [host_iff]
  unfold hostB
  cases hb : startsBracket s with
  | true =>
    simp only [ite_true, ipLiteralB_iff]
    constructor
    · exact Or.inl
    · rintro (h | h)
      · exact h
      · have := run_not_bracket (r := []) (by decide) ((regNameB_iff s).mpr h) rfl
        rw [List.append_nil, hb] at this
        cases this
  | false =>
    simp only [Bool.false_eq_true, ite_false, regNameB_iff]
    constructor
    · exact Or.inr
    · rintro (h | h)
      · obtain ⟨t, rfl⟩ := ipLiteral_starts h
        cases hb
      · exact h

/-! ## Checks -/

example : ipv4B (str "192.0.2.1") = true := by decide
example : ipv4B (str "256.1.1.1") = false := by decide
example : ipv4B (str "1.2.3") = false := by decide
example : ipv4B (str "01.2.3.4") = false := by decide
example : hostB (str "256.1.1.1") = true := by decide
example : ipv6B (str "::1") = true := by decide
example : ipv6B (str "::") = true := by decide
example : ipv6B (str "2001:db8::7") = true := by decide
example : ipv6B (str "::ffff:192.0.2.1") = true := by decide
example : ipv6B (str "1:2:3:4:5:6:7:8") = true := by decide
example : ipv6B (str "1:2:3:4:5:6:192.0.2.1") = true := by decide
example : ipv6B (str "1:2:3:4:5:6:7::") = true := by decide
example : ipv6B (str "1:2:3:4:5:6:7:8:9") = false := by decide
example : ipv6B (str "1:2:3:4:5:6:7:8::") = false := by decide
example : ipv6B (str "::1::2") = false := by decide
example : ipv6B (str "12345::") = false := by decide
example : ipv6B (str "1:2:3:4:5:6:7") = false := by decide
example : ipv6B (str "1:2:3:4:5:6:7:1.2.3.4") = false := by decide
example : ipv6B (str ":1") = false := by decide
example : ipv6B (str "1:") = false := by decide
example : ipvFutureB (str "v1.x") = true := by decide
example : ipvFutureB (str "v.x") = false := by decide
example : ipLiteralB (str "[::1]") = true := by decide
example : ipLiteralB (str "[2001:db8::7]") = true := by decide
example : ipLiteralB (str "[::ffff:192.0.2.1]") = true := by decide
example : ipLiteralB (str "[1:2:3:4:5:6:7:8]") = true := by decide
example : ipLiteralB (str "[v1.x]") = true := by decide
example : ipLiteralB (str "[1:2:3:4:5:6:7:8:9]") = false := by decide
example : ipLiteralB (str "[::1::2]") = false := by decide
example : ipLiteralB (str "[12345::]") = false := by decide
example : ipLiteralB (str "[::1") = false := by decide

end Http1Spec.Ref
