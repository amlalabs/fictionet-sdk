import Library
import FictionetEngineDhcp
import DhcpEngine.Effect.Client.Limit
import DhcpEngine.Effect.Result

/-! # `TimeSpan::milliseconds` rounds a span up, and answers none longer than `LIMIT` -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

theorem milliseconds_ok {t : setup.TimeSpan} {n : U64} (run : t.milliseconds = ok (some n)) :
    n.val ≤ 2^62 ∧
      n.val = t.seconds.val * 1000 + (t.nanoseconds.val + 999999) / 1000000 := by
  simp only [setup.TimeSpan.milliseconds, DhcpEngineClient.limit_eq, bind_ok, lift] at run
  obtain ⟨_, -, run⟩ := bind_eq_ok.mp run
  split at run
  · cases ok_inj run
  obtain ⟨padded, pad, run⟩ := bind_eq_ok.mp run
  obtain ⟨part, div, run⟩ := bind_eq_ok.mp run
  obtain ⟨whole, times, run⟩ := bind_eq_ok.mp run
  obtain ⟨all, sum, run⟩ := bind_eq_ok.mp run
  split at run
  · cases ok_inj run
  next most =>
  obtain rfl := Option.some.inj (ok_inj run)
  have most : ¬ (4611686018427387904#u64).val < all.val := most
  obtain ⟨_, div', part_⟩ := UScalar.div_spec padded (y := 1000000#u64) (by simp)
  cases ok_inj (div.symm.trans div')
  obtain ⟨_, times', whole_⟩ := Library.ok_of_spec (UScalar.mul_spec (x := t.seconds)
    (y := 1000#u64) (by
      have := UScalar.mul_equiv t.seconds 1000#u64
      have run : t.seconds.mul 1000#u64 = ok whole := times
      rw [run, Result.match.ok] at this
      exact this.1))
  cases ok_inj (times.symm.trans times')
  have all_ := add_val sum
  have padded_ := add_val pad
  rw [U32.cast_U64_val_eq] at padded_
  simp only [UScalar.ofNatCore_val_eq] at *
  omega

end DhcpEffect
