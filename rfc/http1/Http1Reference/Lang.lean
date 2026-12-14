import Http1ProtoSpec
import Http1ProtoSpec.Tail3

/-!
# Byte-class repetitions as list facts (RFC 5234 3.6)

The spec writes grammar rules as sets of octet strings (`Lang`) built from the
ABNF operators. A scanner works on lists. This file ties the two for the shapes
every rule uses: a repetition of one octet class is a list whose octets are all
in the class.
-/

namespace Http1Spec.Ref

set_option autoImplicit false

theorem rep_oneOf_iff (p : Byte → Bool) : ∀ (n : Nat) (s : Bytes),
    rep n (oneOf p) s ↔ s.length = n ∧ s.all p = true
  | 0, s => by
    constructor
    · intro h; cases h; exact ⟨rfl, rfl⟩
    · rintro ⟨h, _⟩
      cases s with
      | nil => rfl
      | cons _ _ => cases h
  | n + 1, s => by
    constructor
    · rintro ⟨a, b, rfl, ⟨x, rfl, hx⟩, hb⟩
      obtain ⟨hl, ha⟩ := (rep_oneOf_iff p n b).mp hb
      exact ⟨by simp [hl], by simp [hx, ha]⟩
    · rintro ⟨hl, ha⟩
      cases s with
      | nil => cases hl
      | cons x xs =>
        simp only [List.all_cons, Bool.and_eq_true] at ha
        exact ⟨[x], xs, rfl, ⟨x, rfl, ha.1⟩,
          (rep_oneOf_iff p n xs).mpr ⟨by simpa using hl, ha.2⟩⟩

/-- `*class` is a list of octets of the class. -/
theorem star_oneOf_iff (p : Byte → Bool) (s : Bytes) : star (oneOf p) s ↔ s.all p = true :=
  ⟨fun ⟨n, h⟩ => ((rep_oneOf_iff p n s).mp h).2,
   fun h => ⟨s.length, (rep_oneOf_iff p _ s).mpr ⟨rfl, h⟩⟩⟩

/-- `m*class` is a list of at least `m` octets of the class. -/
theorem repMin_oneOf_iff (p : Byte → Bool) (m : Nat) (s : Bytes) :
    repMin m (oneOf p) s ↔ m ≤ s.length ∧ s.all p = true :=
  ⟨fun ⟨n, hn, h⟩ => by
    obtain ⟨hl, ha⟩ := (rep_oneOf_iff p n s).mp h
    exact ⟨hl ▸ hn, ha⟩,
   fun ⟨hm, h⟩ => ⟨s.length, hm, (rep_oneOf_iff p _ s).mpr ⟨rfl, h⟩⟩⟩

/-- `lo*hi class` is a list of `lo` to `hi` octets of the class. -/
theorem repRange_oneOf_iff (p : Byte → Bool) (lo hi : Nat) (s : Bytes) :
    repRange lo hi (oneOf p) s ↔ lo ≤ s.length ∧ s.length ≤ hi ∧ s.all p = true :=
  ⟨fun ⟨n, h1, h2, h⟩ => by
    obtain ⟨hl, ha⟩ := (rep_oneOf_iff p n s).mp h
    exact ⟨hl ▸ h1, hl ▸ h2, ha⟩,
   fun ⟨h1, h2, h⟩ => ⟨s.length, h1, h2, (rep_oneOf_iff p _ s).mpr ⟨rfl, h⟩⟩⟩

/-- token = 1*tchar (RFC 9110 5.6.2). -/
def tokenB (s : Bytes) : Bool := !s.isEmpty && s.all isTchar

theorem tokenB_iff (s : Bytes) : tokenB s = true ↔ token s := by
  unfold tokenB token
  rw [repMin_oneOf_iff]
  cases s <;> simp

/-- OWS = *( SP / HTAB ) (RFC 9110 5.6.3). -/
def owsB (s : Bytes) : Bool := s.all isWsp

theorem owsB_iff (s : Bytes) : owsB s = true ↔ OWS s := (star_oneOf_iff isWsp s).symm

theorem rws_iff (s : Bytes) : RWS s ↔ s ≠ [] ∧ s.all isWsp = true := by
  unfold RWS
  rw [repMin_oneOf_iff]
  cases s <;> simp

/-- `*rule` is a concatenation of strings of the rule. -/
theorem star_iff_concat (p : Lang) (s : Bytes) :
    star p s ↔ ∃ parts : List Bytes, s = concat parts ∧ ∀ x ∈ parts, p x := by
  constructor
  · rintro ⟨n, h⟩
    induction n generalizing s with
    | zero => cases h; exact ⟨[], rfl, by simp⟩
    | succ n ih =>
      obtain ⟨a, b, rfl, ha, hb⟩ := h
      obtain ⟨parts, rfl, hp⟩ := ih b hb
      exact ⟨a :: parts, rfl, by simpa using ⟨ha, hp⟩⟩
  · rintro ⟨parts, rfl, hp⟩
    induction parts with
    | nil => exact ⟨0, rfl⟩
    | cons a parts ih =>
      obtain ⟨n, hn⟩ := ih (fun x hx => hp x (List.mem_cons_of_mem _ hx))
      exact ⟨n + 1, a, concat parts, rfl, hp a (List.mem_cons_self ..), hn⟩

end Http1Spec.Ref
