import SshEngineSpec

/-! # The preamble check, as a scan over lead bytes

RFC 4253 section 4.2: a line the server sends before its identification is
UTF-8 and holds no CR or LF. The Rust `preamble_ok` checks this in one pass:
at each position it classifies the lead byte (`utf8_lead`, RFC 3629
section 4's table), checks the sequence's continuation bytes, rejects CR and
LF at lead positions, and moves past the sequence.

`scan` is that pass over the spec's byte list, and `scan_eq` proves it
computes `Ssh.validUtf8` together with the absence of CR and LF. CR and LF
are single bytes below 0x80, and every continuation byte is at least 0x80,
so checking lead positions finds every CR and LF of a valid line. This file
imports no translation. -/

namespace SshRefines.PreambleScan

open Ssh

set_option maxRecDepth 8192

/-- RFC 3629 section 4: the sequence a byte leads has `more` continuation
bytes, the first in `low..high`; `more = 4` when the byte leads none. The
same table as the Rust `utf8_lead`. -/
def lead (b : UInt8) : Nat × UInt8 × UInt8 :=
  if b ≤ 0x7f then (0, 0, 0)
  else if 0xc2 ≤ b && b ≤ 0xdf then (1, 0x80, 0xbf)
  else if b = 0xe0 then (2, 0xa0, 0xbf)
  else if (0xe1 ≤ b && b ≤ 0xec) || (0xee ≤ b && b ≤ 0xef) then (2, 0x80, 0xbf)
  else if b = 0xed then (2, 0x80, 0x9f)
  else if b = 0xf0 then (3, 0x90, 0xbf)
  else if 0xf1 ≤ b && b ≤ 0xf3 then (3, 0x80, 0xbf)
  else if b = 0xf4 then (3, 0x80, 0x8f)
  else (4, 0, 0)

/-- The Rust loop of `preamble_ok` over the remaining bytes. -/
def scan : List UInt8 → Bool
  | [] => true
  | b :: r =>
    if b = 10 then false
    else if b = 13 then false
    else if 3 < (lead b).1 then false
    else if r.length < (lead b).1 then false
    else if 0 < (lead b).1 ∧ (r[0]! < (lead b).2.1 ∨ (lead b).2.2 < r[0]!) then false
    else if 1 < (lead b).1 ∧ utf8Tail r[1]! = false then false
    else if 2 < (lead b).1 ∧ utf8Tail r[2]! = false then false
    else scan (r.drop (lead b).1)
termination_by l => l.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

theorem toNat_le (a b : UInt8) : a ≤ b ↔ a.toNat ≤ b.toNat := UInt8.le_iff_toNat_le
theorem toNat_lt (a b : UInt8) : a < b ↔ a.toNat < b.toNat := UInt8.lt_iff_toNat_lt
theorem toNat_eq (a b : UInt8) : a = b ↔ a.toNat = b.toNat := UInt8.toNat_inj.symm

/-- Every comparison on bytes, as one on their values. -/
macro "bytes_nat" : tactic => `(tactic| simp only [toNat_le, toNat_lt, toNat_eq, utf8Tail,
  Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_false_iff_not,
  Bool.and_eq_false_iff, Bool.or_eq_false_iff, UInt8.reduceToNat] at *)

/-- A byte of at least 0x80 is neither LF nor CR. -/
theorem high_not_line (c : UInt8) (high : 0x80 ≤ c.toNat) : c ≠ 10 ∧ c ≠ 13 := by
  constructor <;> intro h <;> subst h <;> simp at high


/-- RFC 3629 section 4: the sequence led by `b` is complete at the front of
`r` and its continuation bytes are in range. -/
def leadOk (b : UInt8) (r : List UInt8) : Bool :=
  decide ((lead b).1 ≤ 3) && decide ((lead b).1 ≤ r.length) &&
  (decide ((lead b).1 = 0) || (decide ((lead b).2.1 ≤ r[0]!) && decide (r[0]! ≤ (lead b).2.2))) &&
  (decide ((lead b).1 ≤ 1) || utf8Tail r[1]!) &&
  (decide ((lead b).1 ≤ 2) || utf8Tail r[2]!)

/-- RFC 3629's table, one sequence at a time. -/
theorem valid_cons (b : UInt8) (r : List UInt8) :
    validUtf8 (b :: r) = (leadOk b r && validUtf8 (r.drop (lead b).1)) := by
  rw [validUtf8.eq_def]
  dsimp only
  by_cases c1 : b ≤ 127
  · simp only [leadOk, lead, c1, ↓reduceIte]
    simp
  by_cases c2 : (decide (194 ≤ b) && decide (b ≤ 223)) = true
  · simp only [leadOk, lead, c1, c2, ↓reduceIte]
    rcases r with _ | ⟨c, r⟩ <;> simp [utf8Tail]
  by_cases c3 : b = 224
  · simp only [leadOk, lead, c3, ↓reduceIte]
    rcases r with _ | ⟨c, _ | ⟨d, r⟩⟩ <;> simp [Bool.and_assoc]
  by_cases c4 : (decide (225 ≤ b) && decide (b ≤ 236) || decide (238 ≤ b) && decide (b ≤ 239)) = true
  · simp only [leadOk, lead, c1, c2, c3, c4, ↓reduceIte]
    rcases r with _ | ⟨c, _ | ⟨d, r⟩⟩ <;> simp [utf8Tail, Bool.and_assoc]
  by_cases c5 : b = 237
  · simp only [leadOk, lead, c5, ↓reduceIte]
    rcases r with _ | ⟨c, _ | ⟨d, r⟩⟩ <;> simp [Bool.and_assoc]
  by_cases c6 : b = 240
  · simp only [leadOk, lead, c6, ↓reduceIte]
    rcases r with _ | ⟨c, _ | ⟨d, _ | ⟨e, r⟩⟩⟩ <;> simp [Bool.and_assoc]
  by_cases c7 : (decide (241 ≤ b) && decide (b ≤ 243)) = true
  · simp only [leadOk, lead, c1, c2, c3, c4, c5, c6, c7, ↓reduceIte]
    rcases r with _ | ⟨c, _ | ⟨d, _ | ⟨e, r⟩⟩⟩ <;> simp [utf8Tail, Bool.and_assoc]
  by_cases c8 : b = 244
  · simp only [leadOk, lead, c8, ↓reduceIte]
    rcases r with _ | ⟨c, _ | ⟨d, _ | ⟨e, r⟩⟩⟩ <;> simp [Bool.and_assoc]
  · simp only [leadOk, lead, c1, c2, c3, c4, c5, c6, c7, c8, ↓reduceIte]
    simp


/-- A lead byte with continuation bytes asks for a first one of at least 0x80. -/
theorem lead_low (b : UInt8) (pos : 0 < (lead b).1) (small : (lead b).1 ≤ 3) : 0x80 ≤ (lead b).2.1.toNat := by
  unfold lead at *
  split_ifs at * <;> simp_all

/-- The bytes a complete, in-range sequence covers after its lead are
continuation bytes, at least 0x80. -/
theorem covered_high (b : UInt8) (r : List UInt8) (ok : leadOk b r = true) :
    ∀ x ∈ r.take (lead b).1, 0x80 ≤ x.toNat := by
  have low := lead_low b
  simp only [leadOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, utf8Tail] at ok
  obtain ⟨⟨⟨⟨h3, -⟩, h0⟩, h1⟩, h2⟩ := ok
  generalize (lead b) = t at *
  obtain ⟨m, lo, hi⟩ := t
  dsimp only at *
  intro x hx
  rcases r with _ | ⟨c, _ | ⟨d, _ | ⟨e, r⟩⟩⟩ <;>
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl <;>
    simp at hx h0 h1 h2 low <;> bytes_nat <;> omega

/-- The scan of a nonempty line, one step. -/
theorem scan_cons (b : UInt8) (r : List UInt8) :
    scan (b :: r) =
      (!(b == 10) && !(b == 13) && leadOk b r && scan (r.drop (lead b).1)) := by
  rw [scan]
  by_cases b10 : b = 10
  · simp [b10]
  by_cases b13 : b = 13
  · simp [b13]
  simp only [b10, b13, ↓reduceIte, leadOk]
  generalize (lead b) = t
  obtain ⟨m, lo, hi⟩ := t
  dsimp only
  generalize r[0]! = x0
  generalize r[1]! = x1
  generalize r[2]! = x2
  generalize scan (r.drop m) = rest
  have e10 : (b == 10) = false := by simpa using b10
  have e13 : (b == 13) = false := by simpa using b13
  rw [e10, e13]
  cases h1 : utf8Tail x1 <;> cases h2 : utf8Tail x2 <;> cases rest <;> simp
  all_goals (apply Bool.eq_iff_iff.mpr; simp)

/-- No byte of a list whose bytes are at least 0x80 is LF or CR. -/
theorem high_contains (l : List UInt8) (high : ∀ x ∈ l, 0x80 ≤ x.toNat) (y : UInt8)
    (line : y = 10 ∨ y = 13) : l.contains y = false := by
  cases h : l.contains y
  · rfl
  · have member := List.contains_iff_mem.mp h
    have := high y member
    rcases line with rfl | rfl <;> simp at this

/-- The result of the scan is RFC 3629's `validUtf8` with no LF and no CR. -/
theorem scan_eq_le : ∀ (n : Nat) (l : List UInt8), l.length ≤ n →
    scan l = (validUtf8 l && !l.contains 10 && !l.contains 13)
  | _, [], _ => by rw [scan]; rfl
  | 0, _ :: _, h => by simp at h
  | n + 1, b :: r, h => by
    have ih := scan_eq_le n (r.drop (lead b).1) (by simp at h ⊢; omega)
    rw [scan_cons, valid_cons, ih]
    cases ok : leadOk b r
    · simp
    · have high := covered_high b r ok
      have rest : ∀ y, y = 10 ∨ y = 13 → r.contains y = (r.drop (lead b).1).contains y := by
        intro y line
        conv => lhs; rw [← List.take_append_drop (lead b).1 r]
        rw [List.contains_append, high_contains _ high y line, Bool.false_or]
      rw [List.contains_cons, List.contains_cons, rest 10 (Or.inl rfl), rest 13 (Or.inr rfl)]
      by_cases b10 : b = 10
      · subst b10; simp
      by_cases b13 : b = 13
      · subst b13; simp
      have e10 : (b == 10) = false := by simpa using b10
      have e13 : (b == 13) = false := by simpa using b13
      have f10 : (10 == b) = false := Bool.eq_false_iff.mpr (fun h => b10 (beq_iff_eq.mp h).symm)
      have f13 : (13 == b) = false := Bool.eq_false_iff.mpr (fun h => b13 (beq_iff_eq.mp h).symm)
      rw [e10, e13, f10, f13]
      generalize validUtf8 (r.drop (lead b).1) = v
      generalize (r.drop (lead b).1).contains 10 = x
      generalize (r.drop (lead b).1).contains 13 = y
      cases v <;> cases x <;> cases y <;> rfl

theorem scan_eq (l : List UInt8) :
    scan l = (validUtf8 l && !l.contains 10 && !l.contains 13) :=
  scan_eq_le l.length l (le_refl _)

#print axioms valid_cons
#print axioms scan_eq

end SshRefines.PreambleScan
