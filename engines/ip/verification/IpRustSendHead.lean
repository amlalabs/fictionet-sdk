import IpRustOptions
import IpSendOptions4
import IpRustPutOptions

/-! # The header of a send: the option walks

`header_end4` pads the options a send asks for to IHL and walks the padded
area (`strict_route4`, `sendable_options4`), while `Sendable4` reads the
options as asked (`optionList 40 req.options`) for its Strict Source Route
(137) and Stream Identifier (136) clauses.

`anyKind`: the Rust walk read as a function of the octets (each step goes
where `option_end` says). `strict_route4_spec`: the translated
`strict_route4` is `anyKind .. 137` on every input. `anyKind_optionList`: on
a padded area that frames along that walk (`framedFrom`), `anyKind` finds a
kind other than End of Option List and No Operation exactly when
`IpSpec.optionList 40` of the area as asked lists an option of that kind. An option
that crosses the asked end is the last one in both walks (the padding after
it is zero, End of Option List); a lone kind octet at the asked end has
length 0 in the padded area, a framing fault, so the premise excludes it. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)
open FictionetSpec.Ip (byteAt)

namespace IpRust

section Walk

theorem endNat_gt (p : List UInt8) (L o : Nat) (lt : o < L) : o < endNat p L o := by
  unfold endNat; split_ifs <;> omega

/-- Whether the walk of `option_end` from `o` up to `L` meets an option of
kind `k`. -/
def anyKind (p : List UInt8) (L k o : Nat) : Bool :=
  if _lt : o < L then (byteAt p o == k) || anyKind p L k (endNat p L o) else false
termination_by L - o
decreasing_by have := endNat_gt p L o _lt; omega

/-- Every option the walk of `option_end` from `o` meets frames
(`framing_fault` finds nothing at it). -/
def framedFrom (p : List UInt8) (L o : Nat) : Prop :=
  if _lt : o < L then faultNat p L o = 0 ∧ framedFrom p L (endNat p L o) else True
termination_by L - o
decreasing_by have := endNat_gt p L o _lt; omega

/-- The loop of `strict_route4` from `o` adds `anyKind .. 137` to what it
has found, on every input. -/
theorem strict_route4_loop_spec (h : Slice U8) (L : Usize) (hL : L.val ≤ 60) :
    ∀ n (o : Usize) (strict : Bool), L.val - o.val = n →
      options.strict_route4_loop h L o strict =
        ok (strict || anyKind (octets h.val) L.val 137 o.val) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro o strict hn
  unfold options.strict_route4_loop
  rw [anyKind]
  by_cases lt : o.val < L.val
  · have go : o < L := (UScalar.lt_equiv _ _).mpr lt
    simp only [go, ↓reduceIte, lt, ↓reduceDIte]
    obtain ⟨b, hb, hbv⟩ := ok_of_spec (byte_at_step h o)
    obtain ⟨e, he, hev⟩ := ok_of_spec (option_end_step h L o (by omega))
    have gt := endNat_gt (octets h.val) L.val o.val lt
    simp only [hb, he, bind_ok]
    rw [ih (L.val - e.val) (by omega) e _ rfl, hev, Bool.or_assoc]
    rw [← hbv]
    congr 1
    by_cases q : b.val = 137
    · have : b = 137#u8 := UScalar.eq_of_val_eq (by simpa using q)
      simp [this]
    · have : b ≠ 137#u8 := by rintro rfl; simp at q
      simp [this, show (b.val == 137) = false by simpa using q]
  · have stop : ¬ o < L := fun h => lt ((UScalar.lt_equiv _ _).mp h)
    simp [stop, lt]

/-- `strict_route4` on any header and any end up to 60: whether the walk
from offset 20 meets a Strict Source Route. -/
theorem strict_route4_spec (h : Slice U8) (L : Usize) (hL : L.val ≤ 60) :
    options.strict_route4 h L = ok (anyKind (octets h.val) L.val 137 20) := by
  unfold options.strict_route4
  rw [strict_route4_loop_spec h L hL _ 20#usize false rfl]
  simp

/-- Walks agree. `P` holds the area as asked, `a`, at offset 20, then `z`
zero octets of padding, the whole ending at `L`. From the option at offset
`20 + i`, on a walk that frames, `anyKind` meets kind `k` (neither End of
Option List nor No Operation) exactly when `optionList` of what is left of
`a` lists an option of kind `k`, with any fuel at least that length. -/
theorem anyKind_optionList_from (P a : List UInt8) (z L k : Nat) (k0 : k ≠ 0) (k1 : k ≠ 1)
    (hL : L = 20 + a.length + z)
    (asked : ∀ i < a.length, byteAt P (20 + i) = byteAt a i)
    (pad : ∀ i, a.length ≤ i → i < a.length + z → byteAt P (20 + i) = 0) :
    ∀ n i f, L - (20 + i) = n → (a.drop i).length ≤ f → framedFrom P L (20 + i) →
      anyKind P L k (20 + i) = (IpSpec.optionList f (a.drop i)).any (fun o => byteAt o 0 == k) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro i f hn fuel framed
  rw [anyKind]
  rw [framedFrom] at framed
  by_cases lt : 20 + i < L
  · simp only [lt, ↓reduceDIte] at framed ⊢
    obtain ⟨f0, framed⟩ := framed
    by_cases inA : i < a.length
    · obtain ⟨x, hxa⟩ : ∃ x, a[i] = x := ⟨_, rfl⟩
      have hd : a.drop i = x :: a.drop (i + 1) := by rw [← hxa]; exact List.drop_eq_getElem_cons inA
      have hx : byteAt P (20 + i) = x.toNat := by
        rw [asked i inA]
        simp [byteAt, List.getElem?_eq_getElem inA, hxa]
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by rw [hd] at fuel; simp at fuel; omega⟩
      have fuel' : (a.drop (i + 1)).length ≤ f' := by rw [hd] at fuel; simpa using fuel
      rw [hd]
      simp only [IpSpec.optionList]
      by_cases x0 : x.toNat = 0
      · have e : endNat P L (20 + i) = L := by simp [endNat, hx, x0]
        rw [e, anyKind]
        simp [hx, x0, Ne.symm k0]
      by_cases x1 : x.toNat = 1
      · have e : endNat P L (20 + i) = 20 + (i + 1) := by simp [endNat, hx, x1]; omega
        rw [e] at framed ⊢
        have kx : (1 == k) = false := by simp; omega
        simp only [hx, x1, Nat.one_ne_zero, ↓reduceIte, kx, Bool.false_or]
        exact ih _ (by omega) (i + 1) f' rfl fuel' framed
      · simp only [x0, x1, ↓reduceIte]
        -- `framing_fault` found nothing at a framed option: a length octet
        -- of at least 2 inside the area, and the option inside it.
        simp only [faultNat, hx, x0, x1, or_self, ↓reduceIte] at f0
        have c1 : ¬ L ≤ 20 + i + 1 := by intro c; simp only [c, ↓reduceIte] at f0; omega
        have len_at : byteAt P (20 + i + 1) = byteAt a (i + 1) := by
          by_cases inA1 : i + 1 < a.length
          · rw [show 20 + i + 1 = 20 + (i + 1) by omega]; exact asked _ inA1
          · rw [show 20 + i + 1 = 20 + (i + 1) by omega, pad _ (by omega) (by omega)]
            simp [byteAt, List.getElem?_eq_none (by omega : a.length ≤ i + 1)]
        rw [len_at] at f0
        have c2 : ¬ byteAt a (i + 1) < 2 := by intro c; simp only [c, c1, ↓reduceIte] at f0; omega
        have c3 : ¬ L - (20 + i) < byteAt a (i + 1) := by
          intro c; simp only [c, c1, c2, ↓reduceIte] at f0; omega
        cases hr : a.drop (i + 1) with
        | nil =>
          -- A lone kind octet at the asked end: its length octet is padding,
          -- 0, a framing fault.
          exfalso
          have : a.length ≤ i + 1 := List.drop_eq_nil_iff.mp hr
          simp [byteAt, List.getElem?_eq_none this] at c2
        | cons len data =>
          have g : a[i + 1]? = some len := by
            have := congrArg (fun l => l[0]?) hr
            simpa [List.getElem?_drop] using this
          have hlen : byteAt a (i + 1) = len.toNat := by simp [byteAt, g]
          rw [hlen] at c2 c3
          have e : endNat P L (20 + i) = 20 + (i + len.toNat) := by
            simp only [endNat, hx, x0, x1, ↓reduceIte, len_at, hlen]
            split_ifs; omega
          rw [e] at framed ⊢
          have hdata : data.drop (len.toNat - 2) = a.drop (i + len.toNat) := by
            apply List.ext_getElem?
            intro j
            have d1 : ∀ m, data[m]? = a[i + 1 + 1 + m]? := by
              intro m
              have := congrArg (fun l => l[m + 1]?) hr
              simp only [List.getElem?_drop, List.getElem?_cons_succ] at this
              rw [← this]; congr 1; omega
            rw [List.getElem?_drop, List.getElem?_drop, d1]
            congr 1; omega
          rw [hx]
          dsimp only
          rw [hdata]
          simp only [List.any_cons]
          congr 1
          exact ih _ (by omega) (i + len.toNat) f' rfl
            (by have := fuel'; simp only [List.length_drop] at this ⊢; omega) framed
    · -- In the padding: End of Option List, and nothing is left of `a`.
      have hp : byteAt P (20 + i) = 0 := pad i (by omega) (by omega)
      have e : endNat P L (20 + i) = L := by simp [endNat, hp]
      rw [e, anyKind]
      simp [hp, Ne.symm k0, List.drop_eq_nil_of_le (by omega : a.length ≤ i), IpSpec.optionList]
  · simp only [lt, ↓reduceDIte]
    have : a.length ≤ i := by omega
    simp [List.drop_eq_nil_of_le this, IpSpec.optionList]

/-- The walks agree on the header `pad_options4` writes (`pad_options4_spec`):
20 octets, the padded area, anything after. On a walk that frames, the
padded area meets kind `k` exactly when `optionList 40` of the options as
asked lists one. -/
theorem anyKind_optionList (X a Y : List UInt8) (k : Nat) (k0 : k ≠ 0) (k1 : k ≠ 1)
    (hX : 20 ≤ X.length) (h40 : a.length ≤ 40)
    (framed : framedFrom (X.take 20 ++ padArea a ++ Y) (20 + (padArea a).length) 20) :
    anyKind (X.take 20 ++ padArea a ++ Y) (20 + (padArea a).length) k 20 =
      (IpSpec.optionList 40 a).any (fun o => byteAt o 0 == k) := by
  have tl : (X.take 20).length = 20 := by simp; omega
  have at20 : ∀ j, byteAt (X.take 20 ++ padArea a ++ Y) (20 + j) =
      if j < (padArea a).length then byteAt (padArea a) j else byteAt Y (j - (padArea a).length) := by
    intro j
    simp only [byteAt, List.append_assoc]
    rw [List.getElem?_append_right (by omega), tl, show 20 + j - 20 = j by omega]
    split_ifs with c
    · rw [List.getElem?_append_left c]
    · rw [List.getElem?_append_right (by omega)]
  have pl := padArea_length a
  have := anyKind_optionList_from (X.take 20 ++ padArea a ++ Y) a
    (4 * ((a.length + 3) / 4) - a.length) (20 + (padArea a).length) k k0 k1 (by omega)
    (fun i hi => by
      rw [at20]; simp only [show i < (padArea a).length by omega, ↓reduceIte]
      simp [byteAt, padArea, List.getElem?_append_left hi])
    (fun i lo hi => by
      rw [at20]; simp only [show i < (padArea a).length by omega, ↓reduceIte]
      simp only [byteAt, padArea, List.getElem?_append_right lo, List.getElem?_replicate]
      split_ifs <;> rfl)
    _ 0 40 rfl (by simpa using h40) (by simpa using framed)
  simpa using this

end Walk

end IpRust

#print axioms IpRust.strict_route4_spec
#print axioms IpRust.anyKind_optionList_from
#print axioms IpRust.anyKind_optionList
