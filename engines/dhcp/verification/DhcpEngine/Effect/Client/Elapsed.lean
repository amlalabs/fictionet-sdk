import FictionetEngineDhcp.Groups.Client_elapsed
import DhcpEngine.Effect.Result

/-! # `Client::elapsed`, the one place proofs read it

The seconds since the exchange started ('secs', RFC 2131 §2), from the
clock and the start alone. `elapsed_congr` and `elapsed_ok` are the only proofs that unfold
`Client.elapsed`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S : Type _} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- `Client::elapsed` reads only the clock and the start of the exchange. -/
theorem elapsed_congr (c c' : Client B M V D W S OFFERS OUT) (hn : c'.now = c.now)
    (hs : c'.started_at = c.started_at) :
    Client.elapsed asRef cl inst c' = Client.elapsed asRef cl inst c := by
  unfold Client.elapsed
  rw [hn, hs]

/-- `Client::elapsed` always answers: `0`, or the whole seconds since the
start when the clock has not gone back and they fit in 16 bits. -/
theorem elapsed_ok (c : Client B M V D W S OFFERS OUT) :
    ∃ s, Client.elapsed asRef cl inst c = ok s ∧
      (s.val = 0 ∨ s.val = (c.now.val - c.started_at.val) / 1000) ∧
      s.val =
        if c.started_at.val ≤ c.now.val ∧
            (c.now.val - c.started_at.val) / 1000 ≤ 65535 then
          (c.now.val - c.started_at.val) / 1000
        else 0 := by
  unfold Client.elapsed
  by_cases hge : c.now ≥ c.started_at
  · have hge_nat : c.started_at.val ≤ c.now.val := by
      simpa [ge_iff_le, UScalar.le_equiv] using hge
    obtain ⟨since, hsince_eq, hsince_val, -⟩ :=
      ok_of_spec (U64.sub_spec (x := c.now) (y := c.started_at) hge_nat)
    obtain ⟨seconds, hsec_eq, hsec_val⟩ :=
      ok_of_spec (U64.div_spec (x := since) (y := 1000#u64) (by decide))
    have h1000 : (1000#u64).val = 1000 := rfl
    have h65535 : (65535#u64).val = 65535 := rfl
    have hu16 : 2 ^ UScalarTy.U16.numBits = 65536 := rfl
    have hsec_nat : seconds.val = (c.now.val - c.started_at.val) / 1000 := by
      rw [hsec_val, hsince_val, h1000]
    simp only [hge, ↓reduceIte, hsince_eq, bind_ok, hsec_eq]
    by_cases hle65 : seconds ≤ 65535#u64
    · have hle65_nat : seconds.val ≤ 65535 := by
        have := (UScalar.le_equiv _ _).1 hle65
        omega
      have hcast_val : (UScalar.cast .U16 seconds).val = seconds.val := by
        rw [UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (by omega)
      refine ⟨UScalar.cast .U16 seconds, by simp [hle65], ?_, ?_⟩
      · right; rw [hcast_val, hsec_nat]
      · have hcond : c.started_at.val ≤ c.now.val ∧
            (c.now.val - c.started_at.val) / 1000 ≤ 65535 := by omega
        simp [hcond, hcast_val, hsec_nat]
    · have hgt65_nat : ¬ ((c.now.val - c.started_at.val) / 1000 ≤ 65535) := by
        have := (UScalar.le_equiv seconds 65535#u64).not.1 hle65
        omega
      refine ⟨0#u16, by simp [hle65], Or.inl rfl, ?_⟩
      simp [hgt65_nat]
  · have hlt_nat : ¬ (c.started_at.val ≤ c.now.val) := by
      simpa [ge_iff_le, UScalar.le_equiv] using hge
    obtain ⟨z, hz_eq, hz_val⟩ :=
      ok_of_spec (U64.div_spec (x := 0#u64) (y := 1000#u64) (by decide))
    have hz0 : z = 0#u64 := UScalar.eq_of_val_eq (by simpa using hz_val)
    subst hz0
    have hle0 : (0#u64 : U64) ≤ 65535#u64 := by decide
    simp only [hge, ↓reduceIte, bind_ok, hz_eq, hle0]
    refine ⟨UScalar.cast .U16 0#u64, rfl, Or.inl rfl, ?_⟩
    simp [hlt_nat]

end DhcpEffect
