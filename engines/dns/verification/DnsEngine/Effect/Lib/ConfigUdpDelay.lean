import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind

/-! # `Config::udp_delay`, the one place proofs read it

`udp_delay predicted` is how long a UDP send waits for its reply when the
round trip is predicted to take `predicted`: half again the prediction
(the half rounded up), and never less than `udp_minimum`. It answers exactly
when that sum fits in a `u64`. `udp_delay_effect` states a run with the
closed form `udpDelay`; this file is the only proof that unfolds
`Config.udp_delay`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Lib

variable {P X : Usize}

/-- The wait `udp_delay` answers: `max udp_minimum (predicted + ⌈predicted / 2⌉)`. -/
def udpDelay (c : Config P X) (predicted : U64) : Nat :=
  max c.udp_minimum.val (predicted.val + (predicted.val + 1) / 2)

/-- The sum `udp_delay` computes fits in a `u64`. -/
def UdpDelayFits (predicted : U64) : Prop :=
  predicted.val + (predicted.val + 1) / 2 < 2 ^ 64

private theorem udp_delay_u64_add {x y z : U64} (h : x + y = ok z) :
    x.val + y.val < 2 ^ 64 ∧ z.val = x.val + y.val := by
  have := UScalar.add_equiv x y
  rw [h, Result.match.ok] at this
  exact ⟨this.1, this.2.1⟩

private theorem udp_delay_u64_div (a : U64) :
    ∃ z : U64, a / 2#u64 = ok z ∧ z.val = a.val / 2 := by
  obtain ⟨z, hz, hzv⟩ := UScalar.div_spec a (y := 2#u64) (by scalar_tac)
  exact ⟨z, hz, by simpa using hzv⟩

private theorem udp_delay_u64_add_ok (x y : U64) (h : x.val + y.val < 2 ^ 64) :
    ∃ z : U64, x + y = ok z ∧ z.val = x.val + y.val := by
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := x) (y := y) (by scalar_tac))
  exact ⟨z, hz, by simpa using hzv⟩

/-- A run of `udp_delay`: the sum fits, and the answer is `udpDelay`. -/
private theorem udp_delay_run {c : Config P X} {predicted d : U64}
    (h : Config.udp_delay c predicted = ok d) :
    UdpDelayFits predicted ∧ d.val = udpDelay c predicted := by
  unfold Config.udp_delay at h
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
  obtain ⟨w, hw, h⟩ := bind_ok_inv h
  obtain ⟨hib, hiv⟩ := udp_delay_u64_add hi
  obtain ⟨z, hz, hzv⟩ := udp_delay_u64_div i
  rw [hz] at hi1; cases ok_inj hi1
  obtain ⟨hwb, hwv⟩ := udp_delay_u64_add hw
  have hcast : (UScalar.cast .U64 c.udp_minimum).val = c.udp_minimum.val := by scalar_tac
  have h1 : (1#u64).val = 1 := rfl
  simp only [lift, bind_ok] at h
  refine ⟨by unfold UdpDelayFits; omega, ?_⟩
  unfold udpDelay
  by_cases hlt : w < UScalar.cast .U64 c.udp_minimum
  · simp only [hlt, ↓reduceIte] at h
    rw [← ok_inj h, hcast]
    have : w.val < c.udp_minimum.val := by scalar_tac
    omega
  · simp only [hlt, ↓reduceIte] at h
    rw [← ok_inj h]
    have : c.udp_minimum.val ≤ w.val := by scalar_tac
    omega

/-- When the sum fits, `udp_delay` answers `udpDelay`. -/
private theorem udp_delay_ok (c : Config P X) (predicted : U64) (fits : UdpDelayFits predicted) :
    ∃ d, Config.udp_delay c predicted = ok d ∧ d.val = udpDelay c predicted := by
  unfold UdpDelayFits at fits
  obtain ⟨i, hi, hiv⟩ := udp_delay_u64_add_ok predicted 1#u64 (by
    have h1 : (1#u64).val = 1 := rfl
    omega)
  obtain ⟨i1, hi1, hi1v⟩ := udp_delay_u64_div i
  obtain ⟨w, hw, hwv⟩ := udp_delay_u64_add_ok predicted i1 (by
    have h1 : (1#u64).val = 1 := rfl
    omega)
  have hrun : Config.udp_delay c predicted =
      (if w < UScalar.cast .U64 c.udp_minimum then ok (UScalar.cast .U64 c.udp_minimum)
        else ok w) := by
    unfold Config.udp_delay
    simp only [hi, hi1, hw, lift, bind_ok]
  by_cases hlt : w < UScalar.cast .U64 c.udp_minimum
  · have hd : Config.udp_delay c predicted = ok (UScalar.cast .U64 c.udp_minimum) := by
      rw [hrun]; simp only [hlt, ↓reduceIte]
    exact ⟨_, hd, (udp_delay_run hd).2⟩
  · have hd : Config.udp_delay c predicted = ok w := by rw [hrun]; simp only [hlt, ↓reduceIte]
    exact ⟨_, hd, (udp_delay_run hd).2⟩

/-- The effect lemma of `Config::udp_delay`. -/
theorem udp_delay_effect (c : Config P X) (predicted d : U64) :
    Config.udp_delay c predicted = ok d ↔
      UdpDelayFits predicted ∧ d.val = udpDelay c predicted := by
  constructor
  · exact udp_delay_run
  · rintro ⟨fits, hd⟩
    obtain ⟨d', hd', hv⟩ := udp_delay_ok c predicted fits
    rw [hd', UScalar.eq_of_val_eq (hv.trans hd.symm)]

/-- `udp_delay` answers `udpDelay` when the sum fits. -/
@[step] theorem udp_delay_spec (c : Config P X) (predicted : U64)
    (fits : UdpDelayFits predicted) :
    Config.udp_delay c predicted ⦃ d => d.val = udpDelay c predicted ⦄ := by
  obtain ⟨d, hd, hv⟩ := udp_delay_ok c predicted fits
  rw [hd, WP.spec_ok]
  exact hv

/-- The wait is at least `udp_minimum`. -/
theorem udpDelay_ge (c : Config P X) (predicted : U64) :
    c.udp_minimum.val ≤ udpDelay c predicted :=
  Nat.le_max_left _ _

end DnsEffect.Lib
