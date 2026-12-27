import FictionetEngineDhcp.Groups.Codes
import DhcpEngine.Effect.Result
import FictionetEngineDhcp.Groups.Codes_add

/-! # `Codes::add`, the one place proofs read it

Form: Run + iff (`CodesAddRun`, `codes_add_effect`), one outcome.

`add` sets a code's bit: the word `code / 64` gets the bit `code % 64`.
`codes_add_effect` and `codes_add_ok` (it answers for every code) are the
only proofs that unfold `Codes.add`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

/-- A run of `Codes::add`: the word and bit of the code, the word read and
written back with the bit set. -/
inductive CodesAddRun (r : Codes) (code : U8) : Codes → Prop
  | run {word bit : U8} {mask current : U64} {r' : Codes}
      (div : code / 64#u8 = ok word) (rem : code % 64#u8 = ok bit)
      (shift : 1#u64 <<< (UScalar.cast .U32 bit) = ok mask)
      (read : Array.index_usize r (UScalar.cast .Usize word) = ok current)
      (write : Array.update r (UScalar.cast .Usize word) (current ||| mask) = ok r') :
      CodesAddRun r code r'

/-- The effect lemma of `Codes::add`. -/
theorem codes_add_effect (r : Codes) (code : U8) (r' : Codes) :
    Codes.add r code = ok r' ↔ CodesAddRun r code r' := by
  unfold Codes.add
  constructor
  · intro h
    simp only [lift, bind_ok] at h
    obtain ⟨word, hw, h⟩ := bind_eq_ok.mp h
    obtain ⟨bit, hb, h⟩ := bind_eq_ok.mp h
    obtain ⟨mask, hm, h⟩ := bind_eq_ok.mp h
    obtain ⟨cur, hc, h⟩ := bind_eq_ok.mp h
    obtain ⟨a, ha, h⟩ := bind_eq_ok.mp h
    rw [← ok_inj h]
    exact .run hw hb hm hc ha
  · intro run
    cases run with
    | run hw hb hm hc ha =>
      simp only [hw, hb, hm, hc, ha, lift, bind_ok]

/-- `Codes::add` answers for every code. -/
theorem codes_add_ok (r : Codes) (code : U8) : ∃ r', Codes.add r code = ok r' := by
  have h : Codes.add r code ⦃ fun _ => True ⦄ := by
    unfold Codes.add
    step*
  obtain ⟨v, hv, -⟩ := ok_of_spec h
  exact ⟨v, hv⟩

end DhcpEffect
