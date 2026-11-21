module

public import DomainNames

@[expose] public section

namespace DomainNameSyntaxFacts

open DomainNames Wire

theorem labels_cons (b : Wire.Byte) (s : Bytes) :
    labels (b :: s) = if b.val == 46 then [] :: labels s else
      match labels s with
      | [] => [[b]]
      | l :: ls => (b :: l) :: ls := by
  rfl

theorem labels_nonempty (s : Bytes) : labels s ≠ [] := by
  cases s with
  | nil => simp [labels]
  | cons b s =>
    rw [labels_cons]
    split
    · simp
    · split <;> simp

theorem labels_wire_length (s : Bytes) : wireLength (labels s) = s.length + 2 := by
  induction s with
  | nil => simp [labels, wireLength]
  | cons b s ih =>
    have hn := labels_nonempty s
    cases he : labels s with
    | nil => exact False.elim (hn he)
    | cons l ls =>
      rw [labels_cons, he]
      simp only [he, wireLength, List.map_cons, List.sum_cons] at ih
      split <;> simp only [wireLength, List.map_cons, List.sum_cons, List.length_cons,
        List.length_nil] <;> omega

def textLabel (preferred : Bool) (l : Label) : Bool :=
  if preferred then preferredLabel l else hostLabel l

theorem textLabel_valid (preferred : Bool) (l : Label) (h : textLabel preferred l = true) :
    labelValid l = true := by
  cases preferred <;> simp [textLabel, preferredLabel, hostLabel] at h
  · exact h.1
  · exact h.1

theorem text_name (preferred : Bool) (s : Bytes) :
    (nameValid (labels s) && (labels s).all (textLabel preferred)) =
      (decide (s.length ≤ 253) && (labels s).all (textLabel preferred)) := by
  by_cases h : (labels s).all (textLabel preferred) = true
  · have hv : (labels s).all labelValid = true := by
      apply List.all_eq_true.mpr
      intro l hl
      exact textLabel_valid preferred l (List.all_eq_true.mp h l hl)
    simp only [nameValid, hv, Bool.true_and, h, Bool.and_true, labels_wire_length]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  · have hf : (labels s).all (textLabel preferred) = false := Bool.eq_false_iff.mpr h
    simp only [hf, Bool.and_false]

theorem host_name (s : Bytes) : hostName s =
    (decide (s.length ≤ 253) && (labels s).all (textLabel false)) := by
  exact text_name false s

theorem preferred_name (s : Bytes) : preferredName s =
    (s == [byte 32] || (decide (s.length ≤ 253) && (labels s).all (textLabel true))) := by
  unfold preferredName
  rw [show preferredLabel = textLabel true from rfl, text_name]

theorem labels_split (s : Bytes) :
    let first := s.takeWhile (fun b => b.val != 46)
    labels s = if first.length < s.length then
      first :: labels (s.drop (first.length + 1)) else [s] := by
  induction s with
  | nil => simp [labels]
  | cons b s ih =>
    dsimp only
    by_cases hb : b.val = 46
    · simp [labels_cons, hb]
    · have hb' : (b.val != 46) = true := by simp [hb]
      simp only [List.takeWhile_cons, hb', ↓reduceIte]
      rw [labels_cons]
      simp only [show (b.val == 46) = false by simp [hb], Bool.false_eq_true,
        ↓reduceIte, List.length_cons, Nat.succ_lt_succ_iff, List.drop_succ_cons]
      dsimp only at ih
      by_cases hl : (s.takeWhile (fun b => b.val != 46)).length < s.length
      · rw [ite_eq_left hl] at ih ⊢
        rw [ih]
      · rw [ite_eq_right hl] at ih ⊢
        rw [ih]

theorem decimal_growth (s : Bytes) (n : Nat) :
    n ≤ s.foldl (fun acc b => acc * 10 + (b.val - 48)) n := by
  induction s generalizing n with
  | nil => exact Nat.le_refl _
  | cons b s ih =>
    exact Nat.le_trans (by omega) (ih (n * 10 + (b.val - 48)))

def decimalLabel (s : Bytes) : Bool :=
  !s.isEmpty && s.all digit &&
    decide (s.foldl (fun acc b => acc * 10 + (b.val - 48)) 0 ≤ 255)

/-- One part of a dotted quad: a URI dec-octet, or the SNI exclusion's decimal label. -/
def quadPart (uri : Bool) (s : Bytes) : Bool :=
  if uri then decOctet s else decimalLabel s

theorem decOctet_decimal (s : Bytes) :
    decOctet s = (decide (s.length ≤ 3) &&
      (decide (s.length ≤ 1) || s.head? != some (byte 48)) && decimalLabel s) := by
  have hf : (fun n (b : Wire.Byte) => 10 * n + (b.val - 48)) =
      (fun acc (b : Wire.Byte) => acc * 10 + (b.val - 48)) := by
    funext n b
    rw [Nat.mul_comm]
  cases s with
  | nil => simp [decOctet, decimalLabel]
  | cons b t =>
    unfold decOctet decimalLabel
    rw [hf]
    cases t with
    | nil => simp
    | cons c u =>
      simp only [List.isEmpty_cons, Bool.not_false, Bool.true_and, List.length_cons,
        List.head?_cons]
      have h1 : (u.length + 1 + 1 == 1) = false := by simp
      have h2 : decide (u.length + 1 + 1 ≤ 1) = false := by simp
      rw [h1, h2]
      cases (decide (u.length + 1 + 1 ≤ 3)) <;>
        cases (List.all (b :: c :: u) digit) <;>
        cases (some b != some (byte 48)) <;> simp

/-- RFC 6066 section 3 and RFC 3986 section 3.2.2: both dotted forms share one scanner. -/
theorem quad_dotted (s : Bytes) :
    dottedIPv4 s = ((labels s).length == 4 && (labels s).all (quadPart false)) := by
  rfl

theorem quad_ipv4 (s : Bytes) :
    ipv4 s = ((labels s).length == 4 && (labels s).all (quadPart true)) := by
  rfl

end DomainNameSyntaxFacts
