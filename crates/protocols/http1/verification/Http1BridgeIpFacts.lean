import Http1Reference.Ip

import Http1Reference.Ip.Theorems2
/-! # Facts about the reference address machines

Nothing here needs the translation. The Rust reads an address piece by piece
(a run of digits or hex digits, then what follows it); the reference runs a
byte automaton. These facts say what the automaton does on a whole run. -/

namespace Http1Bridge

open Http1Spec Http1Spec.Ref

set_option autoImplicit false

/-- An arithmetic characterization of a whole run of decimal digits. -/
def decRunB : Bytes → Bool
  | [_] => true
  | [a, _] => a != 0x30
  | [a, b, c] => a != 0x30 && decide
      ((a.toNat - 48) * 100 + (b.toNat - 48) * 10 + (c.toNat - 48) ≤ 255)
  | _ => false

/-- On digit runs the arithmetic length/leading-zero/value checks are exactly
the reference's RFC 3986 `dec-octet` alternatives. -/
theorem decRunB_eq (s : Bytes) (h : s.all isDigit = true) : decRunB s = decOctetB s := by
  match s with
  | [] => rfl
  | [a] => simpa [decRunB, decOctetB] using h.symm
  | [a, b] =>
    apply Bool.eq_iff_iff.mpr
    simp_all [decRunB, decOctetB, isDigit, UInt8.le_iff_toNat_le, ← UInt8.toNat_inj]
    omega
  | [a, b, c] =>
    apply Bool.eq_iff_iff.mpr
    simp_all [decRunB, decOctetB, isDigit, UInt8.le_iff_toNat_le, ← UInt8.toNat_inj]
    omega
  | _ :: _ :: _ :: _ :: _ => rfl

/-- The whole leading digit run must be a dec-octet. Unlike `v4.scan`, this
scanner does not accept a shorter prefix of an invalid digit run. -/
def decOctetRunLen (s : Bytes) : Option Nat :=
  let n := (s.takeWhile isDigit).length
  if decOctetB (s.takeWhile isDigit) then some n else none

/-- A decimal-octet run followed by its dot. -/
def decOctetDotRunLen (s : Bytes) : Option Nat :=
  let n := (s.takeWhile isDigit).length
  if decOctetB (s.takeWhile isDigit) = true ∧ (s.drop n).head? = some bDot
    then some (n + 1) else none

/-- Four whole decimal-octet runs with the three mandatory dots. -/
def ipv4RunLen (s : Bytes) : Option Nat := do
  let a ← decOctetDotRunLen s
  let b ← decOctetDotRunLen (s.drop a)
  let c ← decOctetDotRunLen (s.drop (a + b))
  let d ← decOctetRunLen (s.drop (a + b + c))
  some (a + b + c + d)

theorem drop_takeWhile_length (p : Byte → Bool) (s : Bytes) :
    s.drop (s.takeWhile p).length = s.dropWhile p := by
  have h := congrArg (List.drop (s.takeWhile p).length)
    (List.takeWhile_append_dropWhile (p := p) (l := s))
  rw [List.drop_left] at h
  exact h.symm

theorem decOctetRunLen_split {s : Bytes} {n : Nat} (h : decOctetRunLen s = some n) :
    ∃ a rest, s = a ++ rest ∧ decOctet a ∧ n = a.length ∧ s.drop n = rest := by
  unfold decOctetRunLen at h
  split at h
  · rename_i hdec
    have hn : (s.takeWhile isDigit).length = n := Option.some.inj h
    refine ⟨s.takeWhile isDigit, s.dropWhile isDigit,
      List.takeWhile_append_dropWhile.symm, (decOctetB_iff _).mp hdec, hn.symm, ?_⟩
    rw [← hn, drop_takeWhile_length]
  · cases h

theorem decOctetDotRunLen_split {s : Bytes} {n : Nat} (h : decOctetDotRunLen s = some n) :
    ∃ a rest, s = a ++ bDot :: rest ∧ decOctet a ∧
      n = a.length + 1 ∧ s.drop n = rest := by
  unfold decOctetDotRunLen at h
  dsimp only at h
  split at h
  · rename_i hdec
    have hn : (s.takeWhile isDigit).length + 1 = n := Option.some.inj h
    have hhead := hdec.2
    rw [drop_takeWhile_length] at hhead
    cases hd : s.dropWhile isDigit with
    | nil => rw [hd] at hhead; cases hhead
    | cons x rest =>
      rw [hd] at hhead
      have hx : x = bDot := Option.some.inj hhead
      subst x
      have hs : s = s.takeWhile isDigit ++ bDot :: rest := by
        rw [← hd]
        exact List.takeWhile_append_dropWhile.symm
      refine ⟨s.takeWhile isDigit, rest, hs, (decOctetB_iff _).mp hdec.1, hn.symm, ?_⟩
      rw [← hn]
      rw [← List.drop_drop, drop_takeWhile_length, hd]
      rfl
  · cases h

/-- The composed whole-run scanner returns an actual RFC IPv4address and the
untouched suffix. This is the reference relation needed by IPv6 and Host. -/
theorem ipv4RunLen_split {s : Bytes} {n : Nat} (h : ipv4RunLen s = some n) :
    ∃ ip rest, s = ip ++ rest ∧ ipv4address ip ∧ n = ip.length ∧ s.drop n = rest := by
  simp only [ipv4RunLen, Option.bind_eq_bind] at h
  cases hpa : decOctetDotRunLen s with
  | none => simp only [hpa, Option.bind_none] at h; cases h
  | some a =>
    simp only [hpa, Option.bind_some] at h
    obtain ⟨g1, r1, hs1, hg1, hn1, hd1⟩ := decOctetDotRunLen_split hpa
    rw [hd1] at h
    cases hpb : decOctetDotRunLen r1 with
    | none => simp only [hpb, Option.bind_none] at h; cases h
    | some b =>
      simp only [hpb, Option.bind_some] at h
      obtain ⟨g2, r2, hs2, hg2, hn2, hd2⟩ := decOctetDotRunLen_split hpb
      have hd2s : s.drop (a + b) = r2 := by rw [← List.drop_drop, hd1, hd2]
      rw [hd2s] at h
      cases hpc : decOctetDotRunLen r2 with
      | none => simp only [hpc, Option.bind_none] at h; cases h
      | some c =>
        simp only [hpc, Option.bind_some] at h
        obtain ⟨g3, r3, hs3, hg3, hn3, hd3⟩ := decOctetDotRunLen_split hpc
        have hd3s : s.drop (a + b + c) = r3 := by rw [← List.drop_drop, hd2s, hd3]
        rw [hd3s] at h
        cases hpd : decOctetRunLen r3 with
        | none => simp only [hpd, Option.bind_none] at h; cases h
        | some d =>
          simp only [hpd, Option.bind_some] at h
          have hn : a + b + c + d = n := Option.some.inj h
          obtain ⟨g4, rest, hs4, hg4, hn4, hd4⟩ := decOctetRunLen_split hpd
          let ip := g1 ++ bDot :: (g2 ++ bDot :: (g3 ++ bDot :: g4))
          have hip : ipv4address ip := (ipv4address_iff _).mpr
            ⟨g1, _, rfl, hg1, g2, _, rfl, hg2, g3, _, rfl, hg3,
              g4, [], by simp, hg4, rfl⟩
          refine ⟨ip, rest, ?_, hip, ?_, ?_⟩
          · simp only [ip, hs1, hs2, hs3, hs4, List.append_assoc, List.cons_append]
          · dsimp only [ip]
            simp only [List.length_append, List.length_cons]
            omega
          · rw [← hn, ← List.drop_drop, hd3s, hd4]

#print axioms decRunB_eq
#print axioms ipv4RunLen_split

end Http1Bridge
