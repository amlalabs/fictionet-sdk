module

public import Qpack.Facts.ProtoSpec
public import PrefixIntProofs.Lemmas.SpecFacts

@[expose] public section

set_option autoImplicit false

/-! # QPACK integers against the prefix-int decoder rule

`Qpack.readInt` (RFC 9204 section 4.1.1, RFC 7541 section 5.1) reads an
integer and waits (`truncated`) while the octets end inside one that has not
yet passed a limit. The prefix-int reader is proved against
`PrefixInt.DecoderMust`, which reports a decoding error as soon as every way
the integer could end passes a limit: that includes octets that end right
after the last continuation octet the limit allows, with its flag set, where
QPACK waits. So the decoder gives the reader room for one more continuation
octet (`wideLimits`) and checks the count itself (`ofOutcome`).
`readIntAt_of_must`: under QPACK's limits, the reader's outcome read this way
is exactly `readInt`. This file imports no translation. -/

namespace QpackRefines

open Qpack PrefixInt PrefixIntFacts

/-- The integer at the front of `bytes`, with an `n`-bit prefix. -/
def readIntAt (lim : Qpack.Limits) (u : IntUse) (n : Nat) : Bytes → Except Fail (Nat × Bytes)
  | [] => .error .truncated
  | b :: rest => readInt lim u n b rest

/-- The prefix-int limits the decoder's reader runs under: QPACK's, with one
more continuation octet. -/
def wideLimits (lim : Qpack.Limits) (u : IntUse) : PrefixInt.Limits :=
  ⟨lim.maxValue u, lim.maxOctets u + 2⟩

/-- The reader's outcome on `input`, with QPACK's octet count checked. -/
def ofOutcome (lim : Qpack.Limits) (u : IntUse) (input : Bytes) : Outcome → Except Fail (Nat × Bytes)
  | .value v k => if lim.maxOctets u + 1 < k then .error .overLimit else .ok (v, input.drop k)
  | .needMore => .error .truncated
  | .decodingError => .error .overLimit

theorem shift_split' (acc c w m : Nat) :
    acc + c * 2 ^ m + w * 2 ^ (m + 7) = acc + (c + 128 * w) * 2 ^ m := by
  have h : w * 2 ^ (m + 7) = 128 * w * 2 ^ m := by
    rw [Nat.pow_add, show (2 : Nat) ^ 7 = 128 from rfl, Nat.mul_comm (2 ^ m) 128,
      ← Nat.mul_assoc, Nat.mul_comm w 128]
  rw [h, Nat.add_mul, Nat.add_assoc]

/-- The continuation reader waits only on flagged octets within both
limits. -/
theorem readCont_needMore (L : PrefixInt.Limits) :
    ∀ (acc m count : Nat) (bs : Bytes), count ≤ L.maxOctets → acc ≤ L.maxValue →
      readCont L acc m count bs = .needMore →
      (∀ c ∈ bs, contFlag c = true) ∧ count + bs.length ≤ L.maxOctets ∧
        acc + contValue bs * 2 ^ m ≤ L.maxValue
  | acc, m, count, [], hc, ha, _ => by simp [contValue]; omega
  | acc, m, count, b :: bs, hc, ha, h => by
    rw [readCont_cons] at h
    split at h
    · cases h
    · rename_i fits
      split at h
      · rename_i flag
        obtain ⟨hf, hl, hv⟩ := readCont_needMore L _ _ _ bs (by omega) (by omega) h
        refine ⟨?_, ?_, ?_⟩
        · intro c hcin
          rcases List.mem_cons.mp hcin with rfl | hin
          · exact flag
          · exact hf c hin
        · simp only [List.length_cons]; omega
        · have := shift_split' acc (contBits b) (contValue bs) m
          simp only [contValue]
          omega
      · cases h

/-- The continuation reader fails at the first octet that passes a limit;
the octets before it are flagged. -/
theorem readCont_error (L : PrefixInt.Limits) :
    ∀ (acc m count : Nat) (bs : Bytes), readCont L acc m count bs = .decodingError →
      ∃ pre c post, bs = pre ++ c :: post ∧ (∀ x ∈ pre, contFlag x = true) ∧
        (L.maxOctets < count + pre.length + 1 ∨
          L.maxValue < acc + contValue (pre ++ [c]) * 2 ^ m)
  | _, _, _, [], h => by simp [readCont] at h
  | acc, m, count, b :: bs, h => by
    rw [readCont_cons] at h
    split at h
    · rename_i over
      refine ⟨[], b, bs, rfl, by simp, ?_⟩
      simp only [List.length_nil, Nat.add_zero, List.nil_append, contValue, Nat.mul_zero,
        Nat.add_zero]
      omega
    · split at h
      · rename_i flag
        obtain ⟨pre, c, post, rfl, hf, ho⟩ := readCont_error L _ _ _ bs h
        refine ⟨b :: pre, c, post, rfl, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hin
          · exact flag
          · exact hf x hin
        · have := shift_split' acc (contBits b) (contValue (pre ++ [c])) m
          simp only [List.length_cons, List.cons_append, contValue]
          omega
      · cases h

/-- A continuation list inside flagged octets is longer than them. -/
theorem contList_longer {cs pre rest r : Bytes} (hc : isContList cs = true)
    (split : rest = cs ++ r) (hpre : pre <+: rest) (hf : ∀ x ∈ pre, contFlag x = true) :
    pre.length < cs.length := by
  obtain ⟨l, c, rfl, _, hc'⟩ := isContList_split hc
  refine Nat.lt_of_not_le fun hle => ?_
  have hcs : l ++ [c] <+: rest := ⟨r, split.symm⟩
  have hpre' : l ++ [c] <+: pre := List.prefix_of_prefix_length_le hcs hpre hle
  have hmem : c ∈ pre := List.IsPrefix.mem (by simp) hpre'
  rw [hf c hmem] at hc'
  cases hc'

/-- The first `k` octets of a list that starts with `pre ++ [c]`, for
`k > pre.length`, start with `pre ++ [c]`. -/
theorem take_prefix {cs rest r pre post : Bytes} {c : UInt8} (split : rest = cs ++ r)
    (hrest : rest = pre ++ c :: post) (hlen : pre.length < cs.length) :
    ∃ w, cs = pre ++ [c] ++ w := by
  have h1 : pre ++ [c] <+: rest := ⟨post, by rw [hrest]; simp⟩
  have h2 : cs <+: rest := ⟨r, split.symm⟩
  obtain ⟨w, hw⟩ := List.prefix_of_prefix_length_le h1 h2 (by simp; omega)
  exact ⟨w, hw.symm⟩

theorem readIntAt_nil (lim : Qpack.Limits) (u : IntUse) (n : Nat) :
    readIntAt lim u n [] = .error .truncated := rfl

/-- Under QPACK's limits, the prefix-int decoder rule for the wide limits,
read with QPACK's count, is exactly `readInt`. -/
theorem readIntAt_of_must (lim : Qpack.Limits) (u : IntUse) (N : PrefixSize) (input : Bytes)
    (o : Outcome) (h : DecoderMust N (wideLimits lim u) input o) :
    readIntAt lim u N.n input = ofOutcome lim u input o := by
  have vfloor := lim.value_floor u
  have ofloor := lim.octets_floor u
  have maxp : N.maxPrefix < 256 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) N.le_eight
    unfold PrefixSize.maxPrefix; simp at this; omega
  have maxp1 : 1 ≤ N.maxPrefix := by
    have := Nat.one_lt_two_pow_iff.mpr (show N.n ≠ 0 by have := N.one_le; omega)
    unfold PrefixSize.maxPrefix; omega
  cases input with
  | nil =>
    have zero : Represents N ([] ++ [(0 : UInt8)]) 0 := by
      have r := Represents.inPrefix (N := N) (0 : UInt8) (by simp [prefixBits]; omega)
      simpa [prefixBits] using r
    have o_eq := (h.2 (no_rep_nil N)).1
      ⟨[0], 0, zero, by simp [Within, wideLimits]⟩
    rw [o_eq]; rfl
  | cons b rest =>
    have hp := prefixBits_le N b
    simp only [readIntAt, readInt, readIntCont]
    by_cases small : b.toNat % 2 ^ N.n < 2 ^ N.n - 1
    · rw [ite_eq_left small]
      have rep : Represents N [b] (prefixBits N b) := Represents.inPrefix b (by
        unfold prefixBits PrefixSize.maxPrefix; exact small)
      have within : Within (wideLimits lim u) [b] (prefixBits N b) := by
        refine ⟨?_, by simp [wideLimits]⟩
        simp only [wideLimits]; omega
      have o_eq := (h.1 [b] _ rest rfl rep).1 within
      rw [o_eq]
      simp [ofOutcome, prefixBits]
    · rw [ite_eq_right small]
      have top : prefixBits N b = N.maxPrefix := by
        unfold prefixBits PrefixSize.maxPrefix at *; omega
      have top' : 2 ^ N.n - 1 = N.maxPrefix := rfl
      rw [top']
      cases hr : readCont (lim.forUse u) N.maxPrefix 0 (0 + 1) rest with
      | value v r =>
        obtain ⟨cs, rfl, hc, hv, hlen, hmax⟩ := readCont_value _ _ _ _ _ _ _ hr
        simp only [Limits.forUse] at hlen hmax
        have rep : Represents N (b :: cs) v := by
          have := Represents.extended b cs top hc
          simpa [hv] using this
        have within : Within (wideLimits lim u) (b :: cs) v := by
          refine ⟨by simpa [wideLimits] using hmax, ?_⟩
          simp only [wideLimits, List.length_cons]; omega
        have o_eq := (h.1 (b :: cs) v r rfl rep).1 within
        rw [o_eq]
        simp only [ofOutcome, List.length_cons]
        rw [ite_eq_right (by omega)]
        simp
      | needMore =>
        obtain ⟨hf, hl, hv⟩ := readCont_needMore _ _ _ _ rest
          (by simp [Limits.forUse]) (by simp [Limits.forUse]; omega) hr
        have hl' : rest.length ≤ lim.maxOctets u := by simp only [Limits.forUse] at hl; omega
        have hv' : N.maxPrefix + contValue rest ≤ lim.maxValue u := by
          simp only [Limits.forUse] at hv; simpa using hv
        have norep : ¬ HasRep N (b :: rest) := no_rep_rest top hf
        have ext : ∃ e w, Represents N (b :: rest ++ e) w ∧ Within (wideLimits lim u) (b :: rest ++ e) w := by
          refine ⟨[0], N.maxPrefix + contValue rest, ?_, ?_⟩
          · have hc : isContList (rest ++ [0]) = true :=
              (isContList_snoc rest 0).mpr ⟨hf, by decide⟩
            have := Represents.extended b (rest ++ [0]) top hc
            have v0 : contValue (rest ++ [0]) = contValue rest := by
              rw [contValue_append]; simp [contValue, contBits]
            simpa [v0] using this
          · refine ⟨?_, ?_⟩
            · simp only [wideLimits]; exact hv'
            · simp only [wideLimits, List.cons_append, List.length_cons, List.length_append]
              simp
              omega
        rw [(h.2 norep).1 ext]
        rfl
      | decodingError =>
        obtain ⟨pre, c, post, hrest, hf, hfail⟩ := readCont_error _ _ _ _ rest hr
        simp only [Limits.forUse] at hfail
        have result : ofOutcome lim u (b :: rest) o = .error .overLimit := by
          by_cases has : HasRep N (b :: rest)
          · obtain ⟨rep, v, r, split, represents⟩ := has
            cases represents with
            | inPrefix b' hb' =>
              simp only [List.singleton_append, List.cons.injEq] at split
              rw [← split.1] at hb'
              omega
            | extended b' cs hb' hc =>
              simp only [List.cons_append, List.cons.injEq] at split
              obtain ⟨rfl, split⟩ := split
              have longer : pre.length < cs.length :=
                contList_longer hc split ⟨c :: post, hrest.symm⟩ hf
              obtain ⟨w, hw⟩ := take_prefix split hrest longer
              have grows : contValue (pre ++ [c]) ≤ contValue cs := by
                rw [hw]; exact contValue_le_append _ _
              by_cases within : Within (wideLimits lim u) (b :: cs) (N.maxPrefix + contValue cs)
              · rw [(h.1 _ _ r (by rw [split]; rfl) (Represents.extended b cs hb' hc)).1 within]
                simp only [ofOutcome, List.length_cons]
                rw [ite_eq_left]
                simp only [Within, wideLimits] at within
                rcases hfail with hfail | hfail
                · omega
                · simp at hfail; omega
              · rw [(h.1 _ _ r (by rw [split]; rfl) (Represents.extended b cs hb' hc)).2 within]
                rfl
          · have none : ∀ e w, Represents N (b :: rest ++ e) w →
                ¬ Within (wideLimits lim u) (b :: rest ++ e) w := by
              intro e w represents within
              generalize heq : b :: rest ++ e = full at represents within
              cases represents with
              | inPrefix b' hb' =>
                simp only [List.cons_append, List.cons.injEq] at heq
                rw [← heq.1] at hb'
                omega
              | extended b' cs hb' hc =>
                simp only [List.cons_append, List.cons.injEq] at heq
                obtain ⟨rfl, hcs⟩ := heq
                have longer : pre.length < cs.length :=
                  contList_longer (rest := cs) (r := []) hc (by simp) ⟨c :: post ++ e, by
                    rw [← hcs, hrest]; simp⟩ hf
                obtain ⟨w', hw⟩ := take_prefix (rest := cs) (r := []) (by simp)
                  (show cs = pre ++ c :: (post ++ e) by rw [← hcs, hrest]; simp) longer
                have grows : contValue (pre ++ [c]) ≤ contValue cs := by
                  rw [hw]; exact contValue_le_append _ _
                simp only [Within, wideLimits, List.length_cons] at within
                rcases hfail with hfail | hfail
                · -- one octet more than `pre ++ [c]` would have to end it
                  have more : pre.length + 1 < cs.length := by
                    refine Nat.lt_of_not_le fun hle => ?_
                    have heq : cs.length = pre.length + 1 := by omega
                    apply has
                    have hw' : w' = [] := by
                      have := congrArg List.length hw
                      simp at this
                      exact List.eq_nil_of_length_eq_zero (by omega)
                    subst hw'
                    have hlen := congrArg List.length hcs
                    simp only [hrest, List.length_append, List.length_cons] at hlen
                    have hpost' : post = [] := List.eq_nil_of_length_eq_zero (by omega)
                    refine ⟨b :: cs, N.maxPrefix + contValue cs, [], ?_,
                      Represents.extended b cs hb' hc⟩
                    rw [hrest, hpost', hw]; simp
                  omega
                · simp at hfail; omega
            rw [(h.2 has).2 none]
            rfl
        rw [result]


/-- An integer `readInt` reads is within the value limit. -/
theorem readInt_le {lim : Qpack.Limits} {u : IntUse} {n : Nat} {b : UInt8} {rest r : Bytes}
    {v : Nat} (h : readInt lim u n b rest = .ok (v, r)) : v ≤ lim.maxValue u := by
  have floor := lim.value_floor u
  simp only [readInt, readIntCont] at h
  split at h
  · cases h
    have : b.toNat % 2 ^ n < 256 := by
      have := Nat.mod_le b.toNat (2 ^ n)
      have := b.toNat_lt
      omega
    omega
  · split at h
    · rename_i hr
      cases h
      obtain ⟨_, _, _, _, _, hm⟩ := readCont_value _ _ _ _ _ _ _ hr
      simpa [Limits.forUse] using hm
    · cases h
    · cases h

theorem readIntAt_le {lim : Qpack.Limits} {u : IntUse} {n : Nat} {input r : Bytes} {v : Nat}
    (h : readIntAt lim u n input = .ok (v, r)) : v ≤ lim.maxValue u := by
  cases input with
  | nil => cases h
  | cons b rest => exact readInt_le h

end QpackRefines
