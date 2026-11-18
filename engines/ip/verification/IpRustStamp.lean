import IpRustOptions

/-! # Which received headers the host stamps

`stamps4_spec`: on a received header whose options have no fault, when the
translated `options::stamps4` finds no Timestamp this host stamps, the
spec's stamped header (`IpSpec.stampHeader4`, RFC 1122 3.2.1.8(e)) is the
header as it arrived, at any time and for any address of the right kind.
This is the case in which `stamped4` hands the received header on without
making a copy. The proof walks the options one at a time, as
`FictionetSpec.Ip.frameIpv4Options` frames them and as `stampArea` stamps
them. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

section Stamp

open FictionetSpec.Ip (byteAt frameIpv4Options interpretAll ipv4OptionErrors)

@[step]
theorem stamped_here_step (h : Slice U8) (o : Usize) (me : Bool) (hat : o.val ≤ 60) :
    options.stamped_here h o me ⦃ b => b = decide (byteAt (octets h.val) o.val = 68 ∧
      (me = true ∨ byteAt (octets h.val) (o.val + 3) % 16 = 0)) ⦄ := by
  unfold options.stamped_here
  step*

theorem byteAt_cons2 (a b : UInt8) (l : List UInt8) (i : Nat) :
    byteAt (a :: b :: l) (i + 2) = byteAt l i := by
  simp [byteAt]

/-- The options from offset `o` that have no fault and in which the loop of
`stamps4` finds nothing to stamp are left as they are by `stampArea`, with
any fuel that covers them. -/
theorem stamps_loop_spec (h : Slice U8) (ihl : Usize) (hL : ihl.val ≤ 60)
    (hlen : ihl.val ≤ h.val.length) (now : Nat) (ma : Option (List UInt8)) :
    ∀ n (o : Usize) (any : Bool), ihl.val - o.val = n → o.val ≤ ihl.val → 20 ≤ o.val →
      faultFrom (octets h.val) ihl.val o.val 0 = none →
      options.stamps4_loop h ihl ma.isSome o any ⦃ b => b = false →
        any = false ∧ ∀ fuel, ihl.val - o.val ≤ fuel →
          IpSpec.stampArea now ma false fuel (area (octets h.val) ihl.val o.val) =
            area (octets h.val) ihl.val o.val ⦄ := by
  have hp : (octets h.val).length = h.val.length := by simp [octets]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro o any hn ho h20 clean
  unfold options.stamps4_loop
  by_cases lt : o.val < ihl.val
  · have go : o < ihl := (UScalar.lt_equiv _ _).mpr lt
    simp only [go, ↓reduceIte]
    obtain ⟨b, hb, hbv⟩ := ok_of_spec (stamped_here_step h o ma.isSome (by omega))
    obtain ⟨a1, ha1, ha1v⟩ := ok_of_spec (option_end_step h ihl o (by omega))
    simp only [hb, ha1, bind_ok]
    have harea := area_cons (octets h.val) ihl.val o.val lt (by omega)
    have ht := byteAt_head (octets h.val) o.val (by omega)
    unfold faultFrom at clean
    rw [harea, frameIpv4Options.eq_def] at clean
    simp only at clean
    rw [ht] at clean
    by_cases t0 : byteAt (octets h.val) o.val = 0
    · have e : a1.val = ihl.val := by rw [ha1v]; simp [endNat, t0]
      obtain ⟨r, hr, hrv⟩ := ok_of_spec
        (ih 0 (by omega) a1 (any || b) (by omega) (by omega) (by omega)
          (by rw [e, faultFrom_end _ _ _ _ (le_refl _)]; simp))
      rw [hr, WP.spec_ok]
      intro rf
      obtain ⟨ab, _⟩ := hrv rf
      simp only [Bool.or_eq_false_iff] at ab
      refine ⟨ab.1, fun fuel hf => ?_⟩
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      have tn0 : (octets h.val)[o.val].toNat = 0 := by rw [ht]; exact t0
      rw [harea]
      simp [IpSpec.stampArea, tn0]
    by_cases t1 : byteAt (octets h.val) o.val = 1
    · have e : a1.val = o.val + 1 := by rw [ha1v]; simp [endNat, t1]
      simp only [t1, ↓reduceIte] at clean
      cases hE : (frameIpv4Options (o.val + 1) (area (octets h.val) ihl.val (o.val + 1))).error with
      | some _ => simp [hE] at clean
      | none =>
      simp only [hE] at clean
      have tail : interpErr (frameIpv4Options (o.val + 1)
          (area (octets h.val) ihl.val (o.val + 1))).items = none := by
        rw [← interp_single o.val 1]; simpa using clean
      obtain ⟨r, hr, hrv⟩ := ok_of_spec
        (ih (ihl.val - a1.val) (by omega) a1 (any || b) rfl (by omega) (by omega)
          (by rw [e]; unfold faultFrom; simp [hE, tail]))
      rw [hr, WP.spec_ok]
      intro rf
      obtain ⟨ab, rest⟩ := hrv rf
      simp only [Bool.or_eq_false_iff] at ab
      refine ⟨ab.1, fun fuel hf => ?_⟩
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      have hrest := rest f (by omega)
      rw [e] at hrest
      have tn1 : (octets h.val)[o.val].toNat = 1 := by rw [ht]; exact t1
      rw [harea]
      simp [IpSpec.stampArea, tn1, hrest]
    · -- A framed option with no fault, and none after it.
      simp only [t0, t1, ↓reduceIte] at clean
      by_cases more : o.val + 1 < ihl.val
      · have harea1 := area_cons (octets h.val) ihl.val (o.val + 1) more (by omega)
        have hl := byteAt_head (octets h.val) (o.val + 1) (by omega)
        have dlen := area_length (octets h.val) ihl.val (o.val + 1 + 1) (by omega)
        rw [harea1] at clean
        simp only at clean
        rw [hl, dlen] at clean
        by_cases framed : byteAt (octets h.val) (o.val + 1) < 2 ∨
            byteAt (octets h.val) (o.val + 1) - 2 > ihl.val - (o.val + 1 + 1)
        · simp only [framed, ↓reduceIte] at clean; simp at clean
        simp only [framed, ↓reduceIte] at clean
        have e : a1.val = o.val + byteAt (octets h.val) (o.val + 1) := by
          rw [ha1v]; unfold endNat; split_ifs <;> omega
        rw [area_drop, show o.val + 1 + 1 + (byteAt (octets h.val) (o.val + 1) - 2) = a1.val by omega,
          show o.val + byteAt (octets h.val) (o.val + 1) = a1.val from e.symm] at clean
        rw [interp_tlv] at clean
        generalize herr : ipv4OptionErrors o.val (.tlv (byteAt (octets h.val) o.val)
          (byteAt (octets h.val) (o.val + 1)) (List.take (byteAt (octets h.val) (o.val + 1) - 2)
            (area (octets h.val) ihl.val (o.val + 1 + 1)))) false = errs at clean
        cases errs with
        | cons _ _ => split at clean <;> simp at clean
        | nil =>
        have next : faultFrom (octets h.val) ihl.val a1.val 0 = none := by
          unfold faultFrom; simpa using clean
        obtain ⟨r, hr, hrv⟩ := ok_of_spec
          (ih (ihl.val - a1.val) (by omega) a1 (any || b) rfl (by omega) (by omega) next)
        rw [hr, WP.spec_ok]
        intro rf
        obtain ⟨ab, rest⟩ := hrv rf
        simp only [Bool.or_eq_false_iff] at ab
        refine ⟨ab.1, fun fuel hf => ?_⟩
        obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
        have hrest := rest f (by omega)
        -- The rule check passed, so a Timestamp here holds its flag octet.
        have rule := rule_spec o.val (byteAt (octets h.val) o.val) (byteAt (octets h.val) (o.val + 1))
          (List.take (byteAt (octets h.val) (o.val + 1) - 2) (area (octets h.val) ihl.val (o.val + 1 + 1)))
        rw [herr, show o.val + 1 + 1 = o.val + 2 by omega,
          rule_bytes _ _ _ _ _ (by omega) (by omega)] at rule
        have notHere : ¬(byteAt (octets h.val) o.val = 68 ∧
            (ma.isSome = true ∨ byteAt (octets h.val) (o.val + 3) % 16 = 0)) := by
          have := ab.2; rw [hbv] at this; simpa using this
        have tn0 : (octets h.val)[o.val].toNat ≠ 0 := by rw [ht]; exact t0
        have tn1 : (octets h.val)[o.val].toNat ≠ 1 := by rw [ht]; exact t1
        have hrest' : IpSpec.stampArea now ma false f
            (List.drop (byteAt (octets h.val) (o.val + 1) - 2) (area (octets h.val) ihl.val (o.val + 1 + 1))) =
            List.drop (byteAt (octets h.val) (o.val + 1) - 2) (area (octets h.val) ihl.val (o.val + 1 + 1)) := by
          rw [area_drop, show o.val + 1 + 1 + (byteAt (octets h.val) (o.val + 1) - 2) = a1.val by omega]
          exact hrest
        rw [harea, harea1]
        simp only [IpSpec.stampArea, tn0, tn1, ↓reduceIte]
        rw [hl]
        split_ifs with c
        swap
        · rw [hrest']; simp
        exfalso
        obtain ⟨k68, k, -⟩ := c
        have k68' : byteAt (octets h.val) o.val = 68 := by rw [← ht]; exact k68
        apply notHere
        refine ⟨k68', ?_⟩
        rcases k with k | k
        · exact Or.inl k
        · right
          have l4 : 4 ≤ byteAt (octets h.val) (o.val + 1) := by
            by_contra c
            rw [k68'] at rule
            simp [ruleNat, tsNat, show byteAt (octets h.val) (o.val + 1) < 4 by omega] at rule
          rw [show (3 : Nat) = 1 + 2 from rfl, byteAt_cons2,
            byteAt_area _ _ _ _ _ (by omega) (by omega)] at k
          simpa [show o.val + 1 + 1 + 1 = o.val + 3 by omega] using k
      · have last : ihl.val ≤ o.val + 1 := by omega
        rw [area_nil _ _ _ last] at clean
        simp at clean
  · have stop : ¬ o < ihl := fun h => lt ((UScalar.lt_equiv _ _).mp h)
    simp only [stop, ↓reduceIte, WP.spec_ok]
    intro rf
    refine ⟨rf, fun fuel _ => ?_⟩
    rw [area_nil _ _ _ (by omega)]
    cases fuel <;> simp [IpSpec.stampArea]

/-- `stamps4` on a received header of `ihl` octets (IHL times four, at
least 20) whose options have no fault (`optionsFault4` none): when it says
no option is one this host stamps, `IpSpec.stampHeader4` leaves the header
as it is, at any time `now` and with any address `ma` whose presence is the
flag `stamps4` was given. -/
theorem stamps4_spec (h : Slice U8) (ihl : Usize)
    (hihl : ihl.val = FictionetSpec.Ip.v4Ihl (octets h.val) * 4) (h20 : 20 ≤ ihl.val)
    (hlen : ihl.val = h.val.length) (clean : IpSpec.optionsFault4 (octets h.val) = none)
    (now : Nat) (ma : Option (List UInt8)) :
    ∃ b, options.stamps4 h ihl ma.isSome = ok b ∧
      (b = false → IpSpec.stampHeader4 now ma (octets h.val) = octets h.val) := by
  have small : FictionetSpec.Ip.v4Ihl (octets h.val) < 16 := by
    unfold FictionetSpec.Ip.v4Ihl; omega
  have hp : (octets h.val).length = h.val.length := by simp [octets]
  have none : faultFrom (octets h.val) ihl.val 20 0 = none := by
    rw [hihl, faultFrom_spec]; exact clean
  obtain ⟨b, hb, hbv⟩ := ok_of_spec
    (stamps_loop_spec h ihl (by omega) (by omega) now ma (ihl.val - 20) 20#usize false (by simp)
      (by simp; omega) (by simp) (by simpa using none))
  refine ⟨b, hb, fun bf => ?_⟩
  obtain ⟨-, same⟩ := hbv bf
  have whole := same (octets h.val).length (by simp; omega)
  have harea : area (octets h.val) ihl.val (20#usize).val = (octets h.val).drop 20 := by
    unfold area; rw [hlen, ← hp, List.take_length]; rfl
  rw [harea] at whole
  unfold IpSpec.stampHeader4
  rw [whole, List.take_append_drop]

end Stamp

end IpRust
