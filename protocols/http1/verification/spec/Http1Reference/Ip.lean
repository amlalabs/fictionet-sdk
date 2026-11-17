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
    · simp only [scan, hacc, if_true, Option.some.injEq, Prod.mk.injEq] at h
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
      · simp only [scan, hst, hacc, if_true, Option.some.injEq, Prod.mk.injEq] at h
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
theorem span_exact {p : Byte → Bool} {rest : Bytes} (hrest : ∀ x r, rest = x :: r → p x = false) :
    ∀ a : Bytes, a.all p = true →
      (a ++ rest).takeWhile p = a ∧ (a ++ rest).dropWhile p = rest
  | [], _ => by
    cases rest with
    | nil => exact ⟨rfl, rfl⟩
    | cons x r => simp [List.takeWhile_cons, List.dropWhile_cons, hrest x r rfl]
  | y :: a, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := span_exact hrest a h.2
    simp [List.takeWhile_cons, List.dropWhile_cons, h.1, h1, h2]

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

theorem ipv4B_iff (s : Bytes) : ipv4B s = true ↔ ipv4address s := by
  sorry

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

theorem ipvFutureB_iff (s : Bytes) : ipvFutureB s = true ↔ ipvFuture s := by
  sorry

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

theorem ipv6B_iff (s : Bytes) : ipv6B s = true ↔ ipv6address s := by
  sorry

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

theorem ipLiteralB_iff (s : Bytes) : ipLiteralB s = true ↔ ipLiteral s := by
  sorry

/-- The input begins with "[". -/
def startsBracket : Bytes → Bool
  | x :: _ => x == bLBracket
  | [] => false

/-- host = IP-literal / IPv4address / reg-name. An IPv4address is also a
reg-name, and only an IP-literal begins with "[". -/
def hostB (s : Bytes) : Bool := if startsBracket s then ipLiteralB s else regNameB s

theorem hostB_iff (s : Bytes) : hostB s = true ↔ host s := by
  sorry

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
