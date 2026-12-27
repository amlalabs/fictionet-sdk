import FictionetEngineDhcp.Groups.Client_elapsed
import DhcpEngine.Effect.Result

/-! # `Client::elapsed`, the one place proofs read it

Form: one outcome, `elapsed_eq`: `elapsed` always answers `elapsedOf`, the
seconds since the exchange started ('secs', RFC 2131 §2), from the clock and
the start alone: the whole seconds since the start when they fit in 16 bits,
`0` when they do not or when the clock went back. The private run below is
the only proof that unfolds `Client.elapsed`; `elapsedOf_val`,
`elapsedOf_zero_or` and `elapsed_congr` (it reads only the clock and the
start) are read from `elapsed_eq`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S : Type _} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- The seconds `Client::elapsed` answers for the clock `now` and the start
`started`. -/
def elapsedOf (now started : U64) : U16 :=
  if h : started.val ≤ now.val ∧ (now.val - started.val) / 1000 ≤ 65535 then
    UScalar.ofNatCore ((now.val - started.val) / 1000)
      (by have := h.2; show _ < 2 ^ 16; omega)
  else 0#u16

theorem elapsedOf_val (now started : U64) :
    (elapsedOf now started).val =
      if started.val ≤ now.val ∧ (now.val - started.val) / 1000 ≤ 65535 then
        (now.val - started.val) / 1000
      else 0 := by
  unfold elapsedOf
  by_cases h : started.val ≤ now.val ∧ (now.val - started.val) / 1000 ≤ 65535
  · rw [dite_eq_left h, ite_eq_left h, UScalar.ofNatCore_val_eq]
  · rw [dite_eq_right h, ite_eq_right h]; rfl

/-- The seconds are `0` or the whole seconds since the start. -/
theorem elapsedOf_zero_or (now started : U64) :
    (elapsedOf now started).val = 0 ∨
      (elapsedOf now started).val = (now.val - started.val) / 1000 := by
  rw [elapsedOf_val]
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- A run of `Client::elapsed`: one constructor per outcome. -/
private inductive ElapsedRun (now started : U64) : U16 → Prop
  | counted {since seconds : U64} (forward : now ≥ started) (diff : now - started = ok since)
      (div : since / 1000#u64 = ok seconds) (fits : seconds ≤ 65535#u64) :
      ElapsedRun now started (UScalar.cast .U16 seconds)
  | too_long {since seconds : U64} (forward : now ≥ started) (diff : now - started = ok since)
      (div : since / 1000#u64 = ok seconds) (over : ¬ seconds ≤ 65535#u64) :
      ElapsedRun now started 0#u16
  | backwards {seconds : U64} (back : ¬ now ≥ started) (div : 0#u64 / 1000#u64 = ok seconds)
      (fits : seconds ≤ 65535#u64) :
      ElapsedRun now started (UScalar.cast .U16 seconds)

/-- The runs of `Client::elapsed`. -/
private theorem elapsed_effect (c : Client B M V D W S OFFERS OUT) (s : U16) :
    Client.elapsed asRef cl inst c = ok s ↔ ElapsedRun c.now c.started_at s := by
  unfold Client.elapsed
  constructor
  · intro h
    by_cases hge : c.now ≥ c.started_at
    · simp only [hge, ↓reduceIte] at h
      obtain ⟨since, hd, h⟩ := bind_eq_ok.mp h
      obtain ⟨secs, hv, h⟩ := bind_eq_ok.mp h
      by_cases hf : secs ≤ 65535#u64
      · simp only [hf, ↓reduceIte] at h
        rw [← ok_inj h]
        exact .counted hge hd hv hf
      · simp only [hf, ↓reduceIte] at h
        rw [← ok_inj h]
        exact .too_long hge hd hv hf
    · simp only [hge, ↓reduceIte, bind_ok] at h
      obtain ⟨secs, hv, h⟩ := bind_eq_ok.mp h
      by_cases hf : secs ≤ 65535#u64
      · simp only [hf, ↓reduceIte] at h
        rw [← ok_inj h]
        exact .backwards hge hv hf
      · have h0 := (ok_of_spec (U64.div_spec (x := 0#u64) (y := 1000#u64) (by decide)))
        obtain ⟨z, hz, hzv⟩ := h0
        rw [hz] at hv
        have hzs : z = secs := ok_inj hv
        subst hzs
        exact absurd (by
          have : z.val = 0 := by simpa using hzv
          show z.val ≤ (65535#u64).val
          rw [this]; decide) hf
  · intro run
    cases run with
    | counted hge hd hv hf =>
      simp only [hge, ↓reduceIte, hd, bind_ok, hv, hf]
    | too_long hge hd hv hf =>
      simp only [hge, ↓reduceIte, hd, bind_ok, hv, hf]
    | backwards hge hv hf =>
      simp only [hge, ↓reduceIte, bind_ok, hv, hf]

/-- `Client::elapsed` always answers: `0`, or the whole seconds since the
start when the clock has not gone back and they fit in 16 bits. -/
private theorem elapsed_ok (c : Client B M V D W S OFFERS OUT) :
    ∃ s, Client.elapsed asRef cl inst c = ok s ∧
      (s.val = 0 ∨ s.val = (c.now.val - c.started_at.val) / 1000) ∧
      s.val =
        if c.started_at.val ≤ c.now.val ∧
            (c.now.val - c.started_at.val) / 1000 ≤ 65535 then
          (c.now.val - c.started_at.val) / 1000
        else 0 := by
  have h1000 : (1000#u64).val = 1000 := rfl
  have h65535 : (65535#u64).val = 65535 := rfl
  have hu16 : 2 ^ UScalarTy.U16.numBits = 65536 := rfl
  by_cases hge : c.now ≥ c.started_at
  · have hge_nat : c.started_at.val ≤ c.now.val := by
      simpa [ge_iff_le, UScalar.le_equiv] using hge
    obtain ⟨since, hd, hsv, -⟩ :=
      ok_of_spec (U64.sub_spec (x := c.now) (y := c.started_at) hge_nat)
    obtain ⟨secs, hv, hsecv⟩ :=
      ok_of_spec (U64.div_spec (x := since) (y := 1000#u64) (by decide))
    have hsec_nat : secs.val = (c.now.val - c.started_at.val) / 1000 := by
      rw [hsecv, hsv, h1000]
    by_cases hf : secs ≤ 65535#u64
    · have hf_nat : secs.val ≤ 65535 := by
        have := (UScalar.le_equiv _ _).1 hf
        omega
      have hcast : (UScalar.cast .U16 secs).val = secs.val := by
        rw [UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (by omega)
      refine ⟨_, (elapsed_effect asRef cl inst c _).mpr (.counted hge hd hv hf), ?_, ?_⟩
      · right; rw [hcast, hsec_nat]
      · have hcond : c.started_at.val ≤ c.now.val ∧
            (c.now.val - c.started_at.val) / 1000 ≤ 65535 := by omega
        simp [hcond, hcast, hsec_nat]
    · have hgt : ¬ ((c.now.val - c.started_at.val) / 1000 ≤ 65535) := by
        have := (UScalar.le_equiv secs 65535#u64).not.1 hf
        omega
      refine ⟨_, (elapsed_effect asRef cl inst c _).mpr (.too_long hge hd hv hf), Or.inl rfl, ?_⟩
      simp [hgt]
  · have hlt_nat : ¬ (c.started_at.val ≤ c.now.val) := by
      simpa [ge_iff_le, UScalar.le_equiv] using hge
    obtain ⟨z, hv, hzv⟩ :=
      ok_of_spec (U64.div_spec (x := 0#u64) (y := 1000#u64) (by decide))
    have hz0 : z = 0#u64 := UScalar.eq_of_val_eq (by simpa using hzv)
    subst hz0
    have hle0 : (0#u64 : U64) ≤ 65535#u64 := by decide
    refine ⟨_, (elapsed_effect asRef cl inst c _).mpr (.backwards hge hv hle0), Or.inl rfl, ?_⟩
    simp [hlt_nat]

/-- The effect lemma of `Client::elapsed`. -/
theorem elapsed_eq (c : Client B M V D W S OFFERS OUT) :
    Client.elapsed asRef cl inst c = ok (elapsedOf c.now c.started_at) := by
  obtain ⟨s, h, -, hv⟩ := elapsed_ok asRef cl inst c
  rw [h]
  congr 1
  exact UScalar.eq_of_val_eq (by rw [hv, elapsedOf_val])

/-- `Client::elapsed` reads only the clock and the start of the exchange. -/
theorem elapsed_congr (c c' : Client B M V D W S OFFERS OUT) (hn : c'.now = c.now)
    (hs : c'.started_at = c.started_at) :
    Client.elapsed asRef cl inst c' = Client.elapsed asRef cl inst c := by
  rw [elapsed_eq, elapsed_eq, hn, hs]

end DhcpEffect
