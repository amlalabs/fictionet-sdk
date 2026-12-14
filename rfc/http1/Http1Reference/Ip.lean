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

/-- dec-octet on the octets themselves: one digit; two digits, the first not "0";
"1" and two digits; "2", "0" to "4" and a digit; "25" and "0" to "5". -/
def decOctetB : Bytes → Bool
  | [a] => isDigit a
  | [a, b] => (0x31 ≤ a && a ≤ 0x39) && isDigit b
  | [a, b, c] =>
    (a == 0x31 && isDigit b && isDigit c) || (a == 0x32 && (0x30 ≤ b && b ≤ 0x34) && isDigit c) ||
      (a == 0x32 && b == 0x35 && (0x30 ≤ c && c ≤ 0x35))
  | _ => false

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

/-- `k` times "." dec-octet. -/
def DotOctets : Nat → Bytes → Prop
  | 0, t => t = []
  | k + 1, t => ∃ o t', t = bDot :: (o ++ t') ∧ decOctet o ∧ DotOctets k t'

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

/-- A state from which a hex digit starts group number `c + 1`. -/
def V6Entry (st : V6) (c : Nat) (dc : Bool) : Prop :=
  ∀ x, isHexdig x = true → v6.step st x = some (.group c dc 1 (decSt [x]))

/-- What the machine accepts from a group position, `c` groups read: groups that
fit, or (before any "::") more groups, the second ":" of a "::" and the rest. -/
def V6Sep (c : Nat) (dc : Bool) (s : Bytes) : Prop :=
  (∃ k, V6Tail k s ∧ v6Fits dc (c + k) = true) ∨
    (dc = false ∧ ∃ j x post k, s = x ++ bColon :: post ∧ rep j h16c x ∧ V6Post k post ∧
      c + j + k ≤ 7)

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

/-- The input begins with "[". -/
def startsBracket : Bytes → Bool
  | x :: _ => x == bLBracket
  | [] => false

/-- host = IP-literal / IPv4address / reg-name. An IPv4address is also a
reg-name, and only an IP-literal begins with "[". -/
def hostB (s : Bytes) : Bool := if startsBracket s then ipLiteralB s else regNameB s

end Http1Spec.Ref
