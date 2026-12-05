import FictionetEngineDns

/-! # `reply::offered`, the one place proofs read it

`offered` is the UDP payload size a transmission offered: its OPT's size, a
size below 512 counting as 512, or 512 without OPT (RFC 6891 section 6.2.5).
`offered_eq` states it as the closed form `offeredSize`; it is the only proof
that unfolds `reply.offered`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Reply

/-- The size a transmission with OPT size `opt` offered. -/
def offeredSize (opt : Option U16) : Usize :=
  match opt with
  | none => 512#usize
  | some size => if size < 512#u16 then 512#usize else UScalar.cast .Usize size

/-- The effect lemma of `reply::offered`. -/
theorem offered_eq (opt : Option U16) : reply.offered opt = ok (offeredSize opt) := by
  unfold reply.offered offeredSize
  cases opt with
  | none => rfl
  | some size => by_cases h : size < 512#u16 <;> simp [h]

theorem offeredSize_none : offeredSize none = 512#usize := rfl

/-- The offered size: 512 at least, the OPT size above that. -/
theorem offeredSize_some_val (size : U16) :
    (offeredSize (some size)).val = max 512 size.val := by
  unfold offeredSize
  by_cases h : size < 512#u16
  · have : size.val < 512 := by scalar_tac
    simp only [h, ↓reduceIte]
    simp; omega
  · have : 512 ≤ size.val := by scalar_tac
    simp only [h, ↓reduceIte, U16.cast_Usize_val_eq]
    omega

end DnsEffect.Reply
