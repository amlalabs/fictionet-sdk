import Ipv4Encode
import Ip.Facts.EncodeUnique
import Ip.Facts.Receive4

/-! # The options of an encoding pass the emitter's check

`ip::check_v4_option_contents`, run before sending, walks the framed
options (`Ipv4Options.walkOk true false`): it stops at an option that breaks
a rule of its definition, at a Security option a sender may not send, at a
kind that appears twice, and at a second source route. `Ipv4Encode`'s
`send_no_option_error` and `security_ok` read that walk one way: what it
passes is an encoding's options. This file reads it the other way: the
options area of every encoding (`Ipv4Encodes`, RFC 791 3.1) passes the walk
(`walk_of_encodes`). The emitter then refuses no options area an encoding
carries. -/

open FictionetSpec.Ip

namespace Ipv4SendWalk

/-! ## The bits of the at-most-once kinds -/

/-- The kind whose bit `once_bit` gives, for each such bit. -/
def kindOfBit : Nat → Nat
  | 1 => 130
  | 2 => 131
  | 4 => 137
  | 8 => 7
  | 16 => 136
  | 32 => 68
  | _ => 0

theorem bits_and : ∀ b ∈ Ipv4Encode.bits, ∀ c ∈ Ipv4Encode.bits,
    b ≠ 0 → b &&& c ≠ 0 → b = c := by decide

theorem bits_six : ∀ b ∈ Ipv4Encode.bits, ∀ c ∈ Ipv4Encode.bits,
    (b ||| c) &&& 6 = 6 → (b = 2 ∧ c = 4) ∨ (b = 4 ∧ c = 2) := by decide

theorem bits_one : ∀ b ∈ Ipv4Encode.bits, (0 ||| b) &&& 6 ≠ 6 := by decide

theorem step_and : ∀ s, s < 64 → ∀ b ∈ Ipv4Encode.bits, ∀ c ∈ Ipv4Encode.bits,
    s &&& c = 0 → b &&& c = 0 → (s ||| b) &&& c = 0 := by decide

theorem step_six : ∀ s, s < 64 → ∀ b ∈ Ipv4Encode.bits, ∀ c ∈ Ipv4Encode.bits,
    (s ||| b) &&& 6 ≠ 6 → (s ||| c) &&& 6 ≠ 6 → (b ||| c) &&& 6 ≠ 6 →
      ((s ||| b) ||| c) &&& 6 ≠ 6 := by decide

/-- A framed option with a once bit decodes to the kind of that bit. -/
theorem kind_of_bit (r : RawOption) (h : Ipv4Options.bitOf r ≠ 0) :
    (decodeIpv4Option r).onceKind = some (kindOfBit (Ipv4Options.bitOf r)) := by
  cases r with
  | single t => simp [Ipv4Options.bitOf] at h
  | tlv t len d =>
    simp only [Ipv4Options.bitOf, Ipv4Options.bitNum] at h ⊢
    unfold decodeIpv4Option
    split_ifs at h ⊢ <;> simp_all [Ipv4Option.onceKind, kindOfBit]

theorem source_route_of (o : Ipv4Option) (k : Nat) (h : o.onceKind = some k)
    (hk : k = 131 ∨ k = 137) : o.isSourceRoute = true := by
  cases o <;> simp_all [Ipv4Option.onceKind, Ipv4Option.isSourceRoute]

/-! ## The walk passes options with no rule broken -/

/-- The walk from the bits `s` passes options each of which breaks no rule
and is no Security option a sender may not send, no two with the same once
bit, and not both source routes. -/
theorem walk_of (items : List (Nat × RawOption)) : ∀ s, s < 64 →
    (∀ p r, (p, r) ∈ items → s &&& Ipv4Options.bitOf r = 0 ∧
      (s ||| Ipv4Options.bitOf r) &&& 6 ≠ 6 ∧
      ipv4OptionErrors p r true = [] ∧ ¬ Ipv4Options.SecBadOpt r) →
    (∀ (i j pi pj : Nat) (ri rj : RawOption), i < j → items[i]? = some (pi, ri) →
      items[j]? = some (pj, rj) →
      Ipv4Options.bitOf ri &&& Ipv4Options.bitOf rj = 0 ∧
        (Ipv4Options.bitOf ri ||| Ipv4Options.bitOf rj) &&& 6 ≠ 6) →
    Ipv4Options.walkOk true false s items = true := by
  induction items with
  | nil => intro s _ _ _; rfl
  | cons hd tl ih =>
    obtain ⟨p0, r0⟩ := hd
    intro s hs one two
    obtain ⟨a, b, c, d⟩ := one p0 r0 List.mem_cons_self
    have hob : Ipv4Options.onceBad true s (Ipv4Options.bitOf r0) = false := by
      simp [Ipv4Options.onceBad, a, b]
    have hoe : Ipv4Options.optErr true p0 r0 = false := by
      simp [Ipv4Options.optErr, c, d]
    unfold Ipv4Options.walkOk
    simp only [hob, hoe, Bool.false_eq_true, Bool.false_and, Bool.or_false, ↓reduceIte]
    apply ih _ (Ipv4Encode.or_lt s hs _ (Ipv4Encode.bitOf_mem r0))
    · intro p r m
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp m
      obtain ⟨a', b', c', d'⟩ := one p r (List.mem_cons_of_mem _ m)
      obtain ⟨x, y⟩ := two 0 (i + 1) p0 p r0 r (by omega) rfl (by simpa using hi)
      exact ⟨step_and s hs _ (Ipv4Encode.bitOf_mem r0) _ (Ipv4Encode.bitOf_mem r) a' x,
        step_six s hs _ (Ipv4Encode.bitOf_mem r0) _ (Ipv4Encode.bitOf_mem r) b b' y, c', d'⟩
    · intro i j pi pj ri rj hij hi hj
      exact two (i + 1) (j + 1) pi pj ri rj (by omega) (by simpa using hi) (by simpa using hj)

/-- An options area that breaks no option rule before sending, and holds no
Security option a sender may not send, passes the walk. -/
theorem walk_of_valid (area : Bytes)
    (hno : ∀ e, ¬ Ipv4OptionsError area e true)
    (hsec : ∀ p r, (p, r) ∈ (frameIpv4Options 20 area).items → ¬ Ipv4Options.SecBadOpt r) :
    Ipv4Options.walkOk true false 0 (frameIpv4Options 20 area).items = true := by
  apply walk_of _ 0 (by omega)
  · intro p r m
    refine ⟨by simp, bits_one _ (Ipv4Encode.bitOf_mem r), ?_, hsec p r m⟩
    cases he : ipv4OptionErrors p r true with
    | nil => rfl
    | cons e _ =>
      exact absurd (Or.inr (Or.inl ⟨p, r, m, by rw [he]; exact List.mem_cons_self⟩)) (hno e)
  · intro i j pi pj ri rj hij hi hj
    have mi := Ipv4Encode.bitOf_mem ri
    have mj := Ipv4Encode.bitOf_mem rj
    constructor
    · apply Classical.byContradiction
      intro ne
      have z : Ipv4Options.bitOf ri ≠ 0 := by
        intro z; rw [z] at ne; simp at ne
      have eq := bits_and _ mi _ mj z ne
      have ki := kind_of_bit ri z
      have kj := kind_of_bit rj (eq ▸ z)
      rw [← eq] at kj
      exact hno _ (Or.inr (Or.inr (Or.inl
        ⟨i, j, pi, pj, ri, rj, _, hij, hi, hj, ki, kj, Or.inr rfl, rfl⟩)))
    · intro six
      have ki := fun z => kind_of_bit ri z
      have kj := fun z => kind_of_bit rj z
      rcases bits_six _ mi _ mj six with ⟨bi, bj⟩ | ⟨bi, bj⟩
      · have ki := ki (by omega)
        have kj := kj (by omega)
        rw [bi] at ki
        rw [bj] at kj
        simp only [kindOfBit] at ki kj
        exact hno _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, pi, pj, ri, rj, hij, hi, hj,
          source_route_of _ _ ki (by omega), source_route_of _ _ kj (by omega),
          by rw [ki, kj]; decide, rfl⟩))))
      · have ki := ki (by omega)
        have kj := kj (by omega)
        rw [bi] at ki
        rw [bj] at kj
        simp only [kindOfBit] at ki kj
        exact hno _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, pi, pj, ri, rj, hij, hi, hj,
          source_route_of _ _ ki (by omega), source_route_of _ _ kj (by omega),
          by rw [ki, kj]; decide, rfl⟩))))

/-! ## The options of an encoding -/

/-- Every error of an options area is an option error. -/
theorem optionsError_kind {area : Bytes} {e : Ipv4Error} {s : Bool}
    (h : Ipv4OptionsError area e s) : Witness.optionKind e = true := by
  rcases h with f | ⟨p, r, -, m⟩ | ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ |
    ⟨-, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ | ⟨-, -, -, rfl⟩
  · exact (Witness.frame_error_kind _ _ e f).1
  · exact (Witness.optionErrors_kind _ _ _ e m).1
  · rfl
  · rfl
  · rfl

/-- The options area of an encoding breaks no option rule before sending. -/
theorem no_options_error {d : Ipv4Datagram} {b : Bytes} (h : Ipv4Encodes d b) :
    ∀ e, ¬ Ipv4OptionsError (slice b 20 (v4HeaderLen b - 20)) e true := by
  intro e he
  exact h.1 e ((Witness.hasError_option (optionsError_kind he)).mpr
    ⟨Witness.valid_trusted h.1, he⟩)

/-- The options area of an encoding passes the emitter's walk before sending:
no option breaks a rule of its definition, no Security option carries a
length other than 11 or a level other than the sixteen of RFC 791 3.1, no
kind appears twice, and not both source routes. -/
theorem walk_of_encodes {d : Ipv4Datagram} {b : Bytes} (h : Ipv4Encodes d b) :
    Ipv4Options.walkOk true false 0
      (frameIpv4Options 20 (slice b 20 (v4HeaderLen b - 20))).items = true := by
  have hno := no_options_error h
  obtain ⟨-, -, -, sec, hm⟩ := h
  obtain ⟨-, -, -, -, -, opts, iok, hd⟩ := Witness.meaning_parts hm
  apply walk_of_valid _ hno
  have noerr : ∀ p r, (p, r) ∈ (frameIpv4Options 20 (slice b 20 (v4HeaderLen b - 20))).items →
      ipv4OptionErrors p r true = [] := by
    intro p r m
    cases he : ipv4OptionErrors p r true with
    | nil => rfl
    | cons e _ =>
      exact absurd (Or.inr (Or.inl ⟨p, r, m, by rw [he]; exact List.mem_cons_self⟩)) (hno e)
  rw [Ipv4Encode.interpret_ok _ true noerr] at iok
  cases iok
  intro p r m bad
  have hmem : decodeIpv4Option r ∈ d.header.options := by
    rw [hd]
    simp only [List.map_map, List.mem_map, Function.comp]
    exact ⟨(p, r), m, rfl⟩
  have hs := sec _ hmem
  cases r with
  | single t => exact bad
  | tlv t len dd =>
    obtain ⟨rfl, bad⟩ := bad
    by_cases l11 : len = 11
    · subst l11
      simp only [decodeIpv4Option, and_self, ↓reduceIte] at hs
      exact (bad.resolve_left (by decide)) hs
    · simp only [decodeIpv4Option, l11, and_false, ↓reduceIte] at hs
      simp at hs

end Ipv4SendWalk
