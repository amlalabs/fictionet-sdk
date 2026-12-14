import ByteStream.Satisfiable.Ring

namespace ByteStream.Satisfiable

open ReceiveBuffer

variable {α : Type}

/-! ## The credit account -/

/-- The account as the code keeps it: a 64-bit signed limit and a 64-bit
unsigned count. -/
structure Account where
  limit : Int
  used : Nat

/-- A 64-bit signed number. -/
def fitsI64 (x : Int) : Bool := decide (-(2 ^ 63 : Int) ≤ x) && decide (x < 2 ^ 63)

theorem fitsI64_of {x : Int} (h1 : -(2 ^ 63 : Int) ≤ x) (h2 : x < 2 ^ 63) : fitsI64 x = true := by
  unfold fitsI64
  rw [decide_eq_true h1, decide_eq_true h2]
  rfl

namespace Account

def view (a : Account) : Credit := ⟨a.limit, a.used⟩

/-- `limit - used`, failing outside 64-bit signed. -/
def avail (a : Account) : Option Int :=
  if fitsI64 (a.limit - a.used) then some (a.limit - a.used) else none

def create (l : Int) : Option Account := if fitsI64 l then some ⟨l, 0⟩ else none

def charge (a : Account) (n : Nat) : Option Account :=
  if wordLimit ≤ n ∨ wordLimit ≤ a.used + n then none else some ⟨a.limit, a.used + n⟩

def chargeTo (a : Account) (n : Nat) : Option Account :=
  if wordLimit ≤ n then none else some ⟨a.limit, if a.used < n then n else a.used⟩

def chargeStream (c t : Account) (n : Nat) : Option (Account × Account) :=
  if wordLimit ≤ n ∨ wordLimit ≤ c.used + (if t.used < n then n - t.used else 0) then none
  else some (⟨c.limit, c.used + (if t.used < n then n - t.used else 0)⟩,
    ⟨t.limit, if t.used < n then n else t.used⟩)

def raise (a : Account) (l : Nat) : Option Account :=
  if 2 ^ 63 ≤ l then none else some ⟨if a.limit < l then l else a.limit, a.used⟩

def setLimit (a : Account) (l : Int) : Option Account :=
  if fitsI64 l then some ⟨l, a.used⟩ else none

/-- Accepted (`true`) unless the window would pass `max`. The sum
`limit - used + more` and the new limit are checked for 64-bit overflow. -/
def grant (a : Account) (more max : Nat) : Option (Bool × Account) :=
  if 2 ^ 63 ≤ more ∨ 2 ^ 63 ≤ max then none
  else if fitsI64 (a.limit - a.used) && fitsI64 (a.limit - a.used + more) then
    if (max : Int) < a.limit - a.used + more then some (false, a)
    else if fitsI64 (a.limit + more) then some (true, ⟨a.limit + more, a.used⟩) else none
  else none

/-- Accepted (`true`) unless the window would pass `max`. The test is
`max + old < limit - used + new`, so neither side goes below -2^63. -/
def shift (a : Account) (old new max : Nat) : Option (Bool × Account) :=
  if 2 ^ 63 ≤ old ∨ 2 ^ 63 ≤ new ∨ 2 ^ 63 ≤ max then none
  else if fitsI64 (a.limit - a.used) && fitsI64 ((max : Int) + old) && fitsI64 (a.limit - a.used + new) then
    if (max : Int) + old < a.limit - a.used + new then some (false, a)
    else if fitsI64 (a.limit + new) && fitsI64 (a.limit + new - old) then
      some (true, ⟨a.limit + new - old, a.used⟩)
    else none
  else none

def usable (a : Account) : Option Nat := a.avail.map Int.toNat

def allows (a : Account) (n : Nat) : Option Bool :=
  if wordLimit ≤ n ∨ wordLimit ≤ a.used + n then none
  else some (decide (((a.used + n : Nat) : Int) ≤ a.limit))

def awaitsPositive (was windowUpdate : Bool) (a : Account) : Option Bool :=
  a.avail.map fun v => decide (v < 0) || (was && !(windowUpdate && decide (0 < v)))

/-- The reading is `true` for `EmptyEndStream.allowed`. -/
def maySend (a : Account) (reading held : Bool) (n : Nat) (last : Bool) : Option Bool :=
  if wordLimit ≤ n ∨ wordLimit ≤ a.used + n then none
  else a.avail.map fun v =>
    (!held && decide (((a.used + n : Nat) : Int) ≤ a.limit)) ||
      (reading && decide (n = 0) && last && decide (v ≤ 0))

def exceededBy (a : Account) (n : Nat) (last : Bool) : Option Bool :=
  if wordLimit ≤ n then none
  else a.avail.map fun v => !(decide (n = 0) && last) && decide (v < (n : Int))

def violated (a : Account) : Option Bool := some (decide (a.limit < a.used))

def readingOf (r : Bool) : Credit.EmptyEndStream := if r then .allowed else .blocked

end Account

/-- The account as an implementation. Limits and counts below 2^62 in
absolute value are representable. -/
def Account.impl : Credit.Implementation where
  Machine := Account
  ReadingInput := Bool
  bound := 2 ^ 62
  create := Account.create
  charge := Account.charge
  chargeTo := Account.chargeTo
  chargeStream := Account.chargeStream
  raise := Account.raise
  setLimit := Account.setLimit
  grant := Account.grant
  shift := Account.shift
  available := Account.avail
  usable := Account.usable
  allows := Account.allows
  awaitsPositive := Account.awaitsPositive
  maySend := Account.maySend
  exceededBy := Account.exceededBy
  violated := Account.violated
  view := Account.view
  reading := Account.readingOf

/-- What `Representable` says about an account, in plain numbers. -/
theorem Account.representable_iff (w : Credit) :
    Account.impl.Representable w ↔ -(2 ^ 62 : Int) < w.limit ∧ w.limit < 2 ^ 62 ∧ w.used < 2 ^ 62 := by
  unfold Credit.Implementation.Representable
  simp only [Account.impl]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by omega, by omega, by omega⟩

/-- Within the representable range, `limit - used` never overflows. -/
theorem Account.avail_eq (a : Account) (h : Account.impl.Representable a.view) :
    a.avail = some a.view.available := by
  obtain ⟨h1, h2, h3⟩ := (Account.representable_iff _).mp h
  simp only [Account.view] at h1 h2 h3
  unfold Account.avail
  rw [ite_eq_left (fitsI64_of (by omega) (by omega))]
  rfl

section AccountFacts

variable (a : Account) (h1 : -(2 ^ 62 : Int) < a.limit) (h2 : a.limit < 2 ^ 62) (h3 : a.used < 2 ^ 62)
include h1 h2 h3

theorem Account.grant_spec (more max : Nat) (hmore : more < 2 ^ 62) (hmax : max < 2 ^ 62) :
    ∃ ok s', Account.grant a more max = some (ok, s') ∧
      match a.view.grant more max with
      | some w => ok = true ∧ s'.view = w
      | none => ok = false ∧ s'.view = a.view := by
  unfold Account.grant Credit.grant
  simp only [Account.view, Credit.available]
  rw [ite_eq_right (by omega), ite_eq_left (by
    rw [fitsI64_of (by omega) (by omega), fitsI64_of (by omega) (by omega)]; rfl)]
  by_cases hc : (max : Int) < a.limit - a.used + more
  · rw [ite_eq_left hc]; simp only [hc, ↓reduceIte]
    exact ⟨_, _, rfl, rfl, rfl⟩
  · rw [ite_eq_right hc, ite_eq_left (fitsI64_of (by omega) (by omega))]; simp only [hc, ↓reduceIte]
    exact ⟨_, _, rfl, rfl, rfl⟩

theorem Account.shift_spec (old new max : Nat) (hold : old < 2 ^ 62) (hnew : new < 2 ^ 62)
    (hmax : max < 2 ^ 62) :
    ∃ ok s', Account.shift a old new max = some (ok, s') ∧
      match a.view.shift old new max with
      | some w => ok = true ∧ s'.view = w
      | none => ok = false ∧ s'.view = a.view := by
  unfold Account.shift Credit.shift
  simp only [Account.view, Credit.available]
  rw [ite_eq_right (by omega), ite_eq_left (by
    rw [fitsI64_of (by omega) (by omega), fitsI64_of (by omega) (by omega),
      fitsI64_of (by omega) (by omega)]; rfl)]
  by_cases hc : (max : Int) < a.limit - a.used + new - old
  · rw [ite_eq_left (by omega)]; simp only [hc, ↓reduceIte]
    exact ⟨_, _, rfl, rfl, rfl⟩
  · rw [ite_eq_right (by omega), ite_eq_left (by
      rw [fitsI64_of (by omega) (by omega), fitsI64_of (by omega) (by omega)]; rfl)]; simp only [hc, ↓reduceIte]
    exact ⟨_, _, rfl, rfl, rfl⟩

omit h1 h2 in
theorem Account.allows_spec (n : Nat) (hn : n < 2 ^ 62) :
    Account.allows a n = some (decide (a.view.Allows n)) := by
  unfold Account.allows
  rw [ite_eq_right (by unfold wordLimit; omega)]
  simp only [Account.view, Credit.Allows, Int.natCast_add]
  rfl

theorem Account.maySend_spec (c st : Bool) (n : Nat) (last : Bool) (hn : n < 2 ^ 62) :
    Account.maySend a c st n last = some (decide (a.view.MaySend (Account.readingOf c) st n last)) := by
  unfold Account.maySend Account.avail
  rw [ite_eq_right (by unfold wordLimit; omega), ite_eq_left (fitsI64_of (by omega) (by omega))]
  simp only [Option.map_some, Option.some.injEq]
  cases c <;> cases st <;> cases last <;>
    simp [Account.readingOf, Credit.MaySend, Credit.Allows, Credit.available, Account.view]

end AccountFacts

theorem Account.exceededBy_spec (a : Account) (n : Nat) (last : Bool) (hn : n < 2 ^ 62)
    (hav : a.avail = some a.view.available) :
    Account.exceededBy a n last = some (decide (a.view.ExceededBy n last)) := by
  unfold Account.exceededBy
  rw [ite_eq_right (by unfold wordLimit; omega), hav]
  simp only [Option.map_some, Option.some.injEq]
  cases last <;> simp [Credit.ExceededBy]

theorem Account.obligations : Credit.Obligations Account.impl where
  bound_large := by change 2 ^ 62 ≤ 2 ^ 62; exact Nat.le_refl _
  readings_cover := by
    intro c; cases c
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
  create := by
    intro l h
    obtain ⟨h1, h2, _⟩ := (Account.representable_iff _).mp h
    change -(2 ^ 62 : Int) < l at h1
    change l < 2 ^ 62 at h2
    refine ⟨⟨l, 0⟩, ?_, rfl⟩
    show Account.create l = some ⟨l, 0⟩
    unfold Account.create
    rw [ite_eq_left (fitsI64_of (by omega) (by omega))]
  charge := by
    intro (a : Account) n _ _ h
    obtain ⟨_, _, h3⟩ := (Account.representable_iff _).mp h
    simp only [Account.impl, Account.view, Credit.charge] at h3
    refine ⟨⟨a.limit, a.used + n⟩, ?_, rfl⟩
    show Account.charge a n = some ⟨a.limit, a.used + n⟩
    unfold Account.charge
    rw [ite_eq_right (by unfold wordLimit; omega)]
  chargeTo := by
    intro (a : Account) n _ _ h
    obtain ⟨_, _, h3⟩ := (Account.representable_iff _).mp h
    simp only [Account.impl, Account.view, Credit.chargeTo] at h3
    refine ⟨⟨a.limit, if a.used < n then n else a.used⟩, ?_, ?_⟩
    · show Account.chargeTo a n = some ⟨a.limit, if a.used < n then n else a.used⟩
      unfold Account.chargeTo
      rw [ite_eq_right (by unfold wordLimit; omega)]
    · show (⟨a.limit, if a.used < n then n else a.used⟩ : Credit) = ⟨a.limit, max a.used n⟩
      rw [Nat.max_def]
      by_cases h : a.used < n
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h]; split <;> first | rfl | (congr 1; omega)
  chargeStream := by
    intro (c : Account) (t : Account) n _ _ _ _ hc ht
    obtain ⟨_, _, h3⟩ := (Account.representable_iff _).mp hc
    obtain ⟨_, _, h4⟩ := (Account.representable_iff _).mp ht
    simp only [Account.impl, Account.view, Credit.chargeStream, Credit.charge, Credit.chargeTo] at h3 h4
    have hd : (if t.used < n then n - t.used else 0) = n - t.used := by split <;> omega
    have hm : (if t.used < n then n else t.used) = max t.used n := by rw [Nat.max_def]; split <;> split <;> omega
    refine ⟨⟨c.limit, c.used + (n - t.used)⟩, ⟨t.limit, max t.used n⟩, ?_, rfl⟩
    show Account.chargeStream c t n = some (⟨c.limit, c.used + (n - t.used)⟩, ⟨t.limit, max t.used n⟩)
    unfold Account.chargeStream
    rw [hd, hm, ite_eq_right (by unfold wordLimit; omega)]
  raise := by
    intro (a : Account) l _ _ h
    obtain ⟨_, h2, _⟩ := (Account.representable_iff _).mp h
    simp only [Account.impl, Account.view, Credit.raise] at h2
    have hl : (l : Int) < 2 ^ 62 := by omega
    have hm : (if a.limit < l then (l : Int) else a.limit) = max a.limit l := by
      rw [Int.max_def]; split <;> split <;> omega
    refine ⟨⟨max a.limit l, a.used⟩, ?_, rfl⟩
    show Account.raise a l = some ⟨max a.limit l, a.used⟩
    unfold Account.raise
    rw [hm, ite_eq_right (by omega)]
  setLimit := by
    intro (a : Account) l _ _ h
    obtain ⟨h1, h2, _⟩ := (Account.representable_iff _).mp h
    simp only [Credit.setLimit] at h1 h2
    refine ⟨⟨l, a.used⟩, ?_, rfl⟩
    show Account.setLimit a l = some ⟨l, a.used⟩
    unfold Account.setLimit
    rw [ite_eq_left (fitsI64_of (by omega) (by omega))]
  grant := by
    intro (a : Account) more max _ hr hmore hmax
    obtain ⟨h1, h2, h3⟩ := (Account.representable_iff _).mp hr
    exact Account.grant_spec a h1 h2 h3 more max hmore hmax
  shift := by
    intro (a : Account) old new max _ hr hold hnew hmax
    obtain ⟨h1, h2, h3⟩ := (Account.representable_iff _).mp hr
    exact Account.shift_spec a h1 h2 h3 old new max hold hnew hmax
  available := fun a _ hr => Account.avail_eq a hr
  usable := by
    intro (a : Account) _ hr
    show Account.usable a = _
    unfold Account.usable
    rw [Account.avail_eq a hr]; rfl
  allows := by
    intro (a : Account) n _ hr hn
    obtain ⟨h1, h2, h3⟩ := (Account.representable_iff _).mp hr
    exact Account.allows_spec a h3 n hn
  awaitsPositive := by
    intro was wu (a : Account) _ hr
    show Account.awaitsPositive was wu a = _
    unfold Account.awaitsPositive
    rw [Account.avail_eq a hr]; rfl
  maySend := by
    intro (a : Account) c st n last _ hr hn
    obtain ⟨h1, h2, h3⟩ := (Account.representable_iff _).mp hr
    exact Account.maySend_spec a h1 h2 h3 c st n last hn
  exceededBy := by
    intro (a : Account) n last _ hr hn
    exact Account.exceededBy_spec a n last hn (Account.avail_eq a hr)
  violated := fun _ _ _ => rfl

/-! ## Runs: each engine does the work

Every run goes through the engines' own functions, from `create`, and is
checked by the kernel (`decide`). The buffer has 8 slots and starts at offset
100, so offset `p` lives in slot `p % 8` and the ring wraps inside the runs. -/

namespace Runs

/-- Keep the first copy and trim (the TCP choices). -/
def keep : Bool × Bool := (false, false)
/-- Refuse a conflict and refuse an overflow (QUIC's strict choices). -/
def strict : Bool × Bool := (true, true)

/-- Bytes 103 and 104 arrive before 100 to 102 (RFC 9293 section 3.10.7.4,
SHLD-31: held for later). The frontier stays at the gap; the reader gets
nothing yet. Then 100 to 102 arrive, the frontier moves past all five, and
the reader takes them in stream order (RFC 9000 section 2.2). The right edge
moves right by what was taken (RFC 9293 SHLD-14). -/
def reassemble : Option ((Option Bool × Option UInt8) × (Nat × List UInt8) × (Nat × List UInt8 × Nat) × (Nat × Nat)) := do
  let m ← Ring.create 8 100
  let (r, m) ← Ring.insert 8 keep m (103, [4, 5])
  let held ← Ring.get 8 m 103
  let f₁ ← Ring.frontier 8 m
  let (early, m) ← Ring.take 8 m 10
  let (_, m) ← Ring.insert 8 keep m (100, [1, 2, 3])
  let f₂ ← Ring.frontier 8 m
  let (out, m) ← Ring.take 8 m 10
  let f₃ ← Ring.frontier 8 m
  let e ← Ring.rightEdge 8 m
  let w ← Ring.window 8 m
  pure ((r, held), (f₁, early), (f₂, out, f₃), (e, w))

/-- Equality of `reassemble`'s first and third groups, so deciding the
run's equality searches one level at a time. -/
local instance : DecidableEq (Option Bool × Option UInt8) := inferInstance
local instance : DecidableEq (Nat × List UInt8 × Nat) := inferInstance

example : reassemble = some ((none, some 4), (100, []), (105, [1, 2, 3, 4, 5], 105), (113, 8)) := by decide

/-- After the first take the window is offsets 105 to 112, slots 1 to 7 and
0. Bytes 110 to 112 land in slots 6, 7 and 0, across the wrap; then 105 to
109 arrive and one take hands the reader all eight in order. A take of fewer
bytes than are readable takes just those (`min n readableLength`). -/
def wrap : Option (List UInt8 × List UInt8 × Nat × Nat) := do
  let m ← Ring.create 8 100
  let (_, m) ← Ring.insert 8 keep m (100, [0, 0, 0, 0, 0])
  let (_, m) ← Ring.take 8 m 5
  let (_, m) ← Ring.insert 8 keep m (110, [8, 9, 10])
  let (_, m) ← Ring.insert 8 keep m (105, [3, 4, 5, 6, 7])
  let (two, m) ← Ring.take 8 m 2
  let (rest, m) ← Ring.take 8 m (2 ^ 64 - 1)
  let f ← Ring.frontier 8 m
  let e ← Ring.rightEdge 8 m
  pure (two, rest, f, e)

example : wrap = some ([3, 4], [5, 6, 7, 8, 9, 10], 113, 121) := by decide

/-- A segment that reaches past the right edge (113): refused whole under
the strict choice, the buffer unchanged (RFC 9000 section 7.5 leaves the
reaction to QUIC); trimmed under the TCP choice, which keeps 110 to 112 and
drops 113 and 114 (RFC 9293 section 3.10.7.4). -/
def overflow : Option (Option Bool × Option UInt8 × Option Bool × Option UInt8 ×
    Option UInt8) := do
  let m ← Ring.create 8 100
  let (_, m) ← Ring.insert 8 keep m (100, [0, 0, 0, 0, 0])
  let (_, m) ← Ring.take 8 m 5
  let (r₁, m₁) ← Ring.insert 8 strict m (110, [1, 2, 3, 4, 5])
  let g₁ ← Ring.get 8 m₁ 110
  let (r₂, m₂) ← Ring.insert 8 keep m (110, [1, 2, 3, 4, 5])
  let g₂ ← Ring.get 8 m₂ 112
  let g₃ ← Ring.get 8 m₂ 113
  pure (r₁, g₁, r₂, g₂, g₃)

example : overflow = some (some true, none, none, some 3, none) := by decide

/-- A segment that changes a held byte (offset 103 holds 4, the segment says
7): refused under the strict choice (RFC 9000 section 2.2, PROTOCOL_VIOLATION
is QUIC's); under the TCP choice the first copy stays and the new byte at 105
goes in. -/
def conflict : Option (Option Bool × Option Bool × Option UInt8 × Option UInt8) := do
  let m ← Ring.create 8 100
  let (_, m) ← Ring.insert 8 keep m (103, [4])
  let (r₁, _) ← Ring.insert 8 strict m (103, [7, 0, 6])
  let (r₂, m₂) ← Ring.insert 8 keep m (103, [7, 0, 6])
  let g₁ ← Ring.get 8 m₂ 103
  let g₂ ← Ring.get 8 m₂ 105
  pure (r₁, r₂, g₁, g₂)

example : conflict = some (some false, none, some 4, some 6) := by decide

/-- The RFC 9113 section 6.9.2 example through the account: a 65,535-octet
window, 60 KB sent, SETTINGS lowers the initial window to 16 KB, and the
window is -44 KB. It is held back; nothing fits; the empty END_STREAM frame
may go under the 6.9.1 reading and not under the 6.9.2 one; a receiver would
not flag it. A WINDOW_UPDATE of 44 KB + 1 is accepted and releases the
window, and a one-octet frame may go again. -/
def settings : Option ((Bool × Int × Bool × Bool) × (Bool × Bool × Bool) × (Bool × Int × Bool × Bool)) := do
  let a ← Account.create 65535
  let a ← Account.charge a (60 * 1024)
  let (ok₁, a) ← Account.shift a 65535 (16 * 1024) (2 ^ 31 - 1)
  let v₁ ← Account.avail a
  let held ← Account.awaitsPositive false false a
  let fits ← Account.allows a 1
  let emptyAllowed ← Account.maySend a true held 0 true
  let emptyBlocked ← Account.maySend a false held 0 true
  let flagged ← Account.exceededBy a 0 true
  let (ok₂, a) ← Account.grant a (44 * 1024 + 1) (2 ^ 31 - 1)
  let v₂ ← Account.avail a
  let held₂ ← Account.awaitsPositive held true a
  let one ← Account.maySend a false held₂ 1 false
  pure ((ok₁, v₁, held, fits), (emptyAllowed, emptyBlocked, flagged), (ok₂, v₂, held₂, one))

example : settings = some ((true, -(44 * 1024), true, false), (true, false, false), (true, 1, false, true)) := by
  decide

/-- RFC 9113 section 6.9.1: a WINDOW_UPDATE that takes the window past
2^31 - 1 is refused and the account stays; one that reaches it exactly is
accepted. -/
def ceiling : Option (Bool × Int × Bool × Int) := do
  let a ← Account.create (2 ^ 31 - 2)
  let (ok₁, a) ← Account.grant a 2 (2 ^ 31 - 1)
  let v₁ ← Account.avail a
  let (ok₂, a) ← Account.grant a 1 (2 ^ 31 - 1)
  let v₂ ← Account.avail a
  pure (ok₁, v₁, ok₂, v₂)

example : ceiling = some (false, 2 ^ 31 - 2, true, 2 ^ 31 - 1) := by decide

/-- QUIC counting (RFC 9000 sections 4.1 and 19.10): a stream with a
500-byte limit on a connection with 1000. Data to offset 300 counts 300 on
both; data sent again up to 200 counts nothing; data to 600 passes the
stream limit, which is a violation, and the connection counts 600. A
MAX_DATA of 100 does not lower the connection limit; a TCP right edge taken
as it is can lower it, and the usable window is then 0 (RFC 9293 section
3.8.6). -/
def counting : Option ((Nat × Nat × Nat) × (Bool × Bool) × (Int × Nat)) := do
  let c ← Account.create 1000
  let t ← Account.create 500
  let (c, t) ← Account.chargeStream c t 300
  let (c, t) ← Account.chargeStream c t 200
  let afterResend := c.used
  let (c, t) ← Account.chargeStream c t 600
  let streamOver ← Account.violated t
  let connOver ← Account.violated c
  let c ← Account.raise c 100
  let lim := c.limit
  let c ← Account.setLimit c 400
  let u ← Account.usable c
  pure ((afterResend, c.used, t.used), (streamOver, connOver), (lim, u))

example : counting = some ((300, 600, 600), (true, false), (1000, 0)) := by decide

/-- RFC 9000 section 7.5 on the 4097-slot ring, with the strict choices and
the reader caught up at offset 0, byte 0 missing. The span reading requires
every frame that ends at most 4097 bytes past the missing byte; a frame
carrying offset 4096 is the farthest, and the ring holds it. A frame carrying
offset 4097 is not required, and it is refused for overflow. Then byte 0
arrives and the reader takes it. -/
def crypto : Option (Option Bool × Option Bool × List UInt8 × Option UInt8) := do
  let m ← Ring.create 4097 0
  let (r₁, m₁) ← Ring.insert 4097 strict m (4096, [7])
  let (r₂, _) ← Ring.insert 4097 strict m (4097, [7])
  let (_, m₁) ← Ring.insert 4097 strict m₁ (0, [1])
  let (out, m₁) ← Ring.take 4097 m₁ 10
  let g ← Ring.get 4097 m₁ 4096
  pure (r₁, r₂, out, g)

example : crypto = some (none, some true, [1], some 7) := by decide
example : CryptoReading.span.Requires (empty 4097 0 : ReceiveBuffer UInt8) ⟨4096, [7]⟩ := by decide
example : ¬ CryptoReading.span.Requires (empty 4097 0 : ReceiveBuffer UInt8) ⟨4097, [7]⟩ := by decide

/-- TCP: `chargeTo` counts the largest offset only. -/
example : ((Account.create 10).bind fun a => (Account.chargeTo a 7).bind fun a =>
    (Account.chargeTo a 4).map Account.used) = some 7 := by decide

end Runs

/-! ## All together -/

/-- One plain engine for each structure the byte-stream package asks for: a
4097-slot ring buffer of bytes that meets the buffer obligations and RFC 9000
section 7.5 under the span reading, ring buffers of every size that meet the
buffer obligations, an account in 64-bit arithmetic that meets the credit
obligations, and a byte-stream provider that meets the service laws. -/
theorem satisfiable :
    ReceiveBuffer.CryptoObligations .span (RingBuffer.impl UInt8 4097) ∧
      (∀ cap, ReceiveBuffer.Obligations (RingBuffer.impl UInt8 cap)) ∧
      Credit.Obligations Account.impl ∧
      Service.Obligations Service.Satisfiable.impl :=
  ⟨RingBuffer.cryptoObligations 4097 (by decide), fun cap => RingBuffer.obligations cap, Account.obligations,
    Service.Satisfiable.Provider.obligations⟩

#print axioms RingBuffer.obligations
#print axioms RingBuffer.cryptoObligations
#print axioms Account.obligations
#print axioms satisfiable

end ByteStream.Satisfiable
