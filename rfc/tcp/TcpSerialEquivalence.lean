import TcpProtoSpec

/-!
# TCP's modular comparisons before they used the shared serial arithmetic

`TcpProtoSpec.lt32` is now the shared RFC 1982 §3.2 classification
(`SerialArithmetic.classify`) at the TCP width, and `TcpProtoSpec.inRange32`
reads the shared forward distance (`SerialArithmetic.distance`); `le32` is
unchanged text over the new `lt32`. The definitions they had before are kept
here, unchanged, under `TcpProtoSpec.Before`, with a proof that each equals
its replacement on every input. Nothing else imports this file.

The equivalences live beside the user rather than beside the shared
definitions, because they are stated over `UInt32`, and the shared serial
package imports nothing but `Std`.

The bridge lemmas say where the machine word meets the unbounded spec:
`sub_toNat` is the shared forward distance computed by 32-bit wrapping
subtraction, and `inRange32_inWindow` is the shared half-open window for
every length up to one cycle (RFC 9293 §3.4). Above one cycle the two differ
on purpose: `inRange32` holds every value, while the shared `inWindow`
rejects a window longer than the sequence space.
-/

namespace TcpProtoSpec.Before

/-- `lt32` as it was. -/
def lt32 (s t : UInt32) : Bool := 0 < (t - s).toNat && (t - s).toNat < 2 ^ 31

/-- `le32` as it was. -/
def le32 (s t : UInt32) : Bool := s == t || lt32 s t

/-- `inRange32` as it was. -/
def inRange32 (lo : UInt32) (n : Nat) (x : UInt32) : Bool := (x - lo).toNat < n

end TcpProtoSpec.Before

namespace TcpProtoSpec.SerialEquivalence

open SerialArithmetic

/-- Every 32-bit word is a valid TCP-width serial value. -/
theorem valid (s : UInt32) : Valid tcpBits s.toNat := ⟨by decide, s.toNat_lt⟩

/-- Bridge: 32-bit wrapping subtraction is the shared forward distance, on
every pair of words. -/
theorem sub_toNat (s t : UInt32) :
    distance tcpBits s.toNat t.toNat = some (t - s).toNat := by
  have hs := s.toNat_lt
  have ht := t.toNat_lt
  unfold distance
  rw [ite_eq_left ⟨valid s, valid t⟩, UInt32.toNat_sub]
  simp only [modulus, tcpBits]
  congr 1
  omega

/-- The shared classification of two words, with validity discharged. -/
theorem classify_words (s t : UInt32) :
    classify tcpBits s.toNat t.toNat =
      if s.toNat = t.toNat then some .equal
      else if (s.toNat < t.toNat ∧ t.toNat - s.toNat < 2 ^ 31) ∨
          (t.toNat < s.toNat ∧ 2 ^ 31 < s.toNat - t.toNat) then some .less
      else if (s.toNat < t.toNat ∧ 2 ^ 31 < t.toNat - s.toNat) ∨
          (t.toNat < s.toNat ∧ s.toNat - t.toNat < 2 ^ 31) then some .greater
      else some .undefined := by
  unfold classify
  rw [ite_eq_left ⟨valid s, valid t⟩]
  rfl

theorem lt32_eq : Before.lt32 = lt32 := by
  funext s t
  have hs := s.toNat_lt
  have ht := t.toNat_lt
  have hd := UInt32.toNat_sub t s
  simp only [Before.lt32, lt32, classify_words]
  by_cases he : s.toNat = t.toNat
  · have : t - s = 0 := by
      rw [UInt32.toNat_inj.mp he, UInt32.sub_self]
    simp [he, this]
  · rw [ite_eq_right he, ← Bool.decide_and, decide_eq_decide]
    split <;> (try split) <;> simp <;> omega

theorem le32_eq : Before.le32 = le32 := by
  funext s t
  simp only [Before.le32, le32, lt32_eq]

theorem inRange32_eq : Before.inRange32 = inRange32 := by
  funext lo n x
  simp only [Before.inRange32, inRange32, sub_toNat, Option.any_some]

/-- Bridge: for a length of at most one cycle, `inRange32` is the shared
half-open window (RFC 9293 §3.4). -/
theorem inRange32_inWindow (lo : UInt32) (n : Nat) (x : UInt32) (h : n ≤ 2 ^ 32) :
    inRange32 lo n x = inWindow tcpBits lo.toNat n x.toNat := by
  simp only [inRange32, inWindow, sub_toNat, Option.any_some]
  have bound : n ≤ 4294967296 := h
  simp only [modulus, tcpBits]
  simp [bound]

/-- `le32` is the shared classification's equal-or-less. -/
theorem le32_classify (s t : UInt32) :
    le32 s t = decide (classify tcpBits s.toNat t.toNat = some .equal ∨
      classify tcpBits s.toNat t.toNat = some .less) := by
  have equal : classify tcpBits s.toNat t.toNat = some .equal ↔ s = t := by
    rw [classify_words]
    constructor
    · intro h
      by_cases he : s.toNat = t.toNat
      · exact UInt32.toNat_inj.mp he
      · rw [ite_eq_right he] at h
        split at h <;> (try split at h) <;> simp at h
    · intro h
      simp [h]
  by_cases he : s = t
  · subst he
    have same : classify tcpBits s.toNat s.toNat = some .equal := equal.mpr rfl
    simp [le32, same]
  · simp [le32, lt32, equal, he]


#print axioms sub_toNat
#print axioms lt32_eq
#print axioms le32_eq
#print axioms inRange32_eq
#print axioms inRange32_inWindow
#print axioms le32_classify

end TcpProtoSpec.SerialEquivalence
