import FictionetInterfaceDatagrams.Groups.octet
import Library

/-! # `octet`, the one place proofs read it

`octet p at_` returns the byte at index `at_` in `p` when `at_ < Slice.len p`,
and `0` otherwise.

`octet_eq` states its exact result (`p.val.getD at_.val 0#u8`). This is the
only file that unfolds `fictionet_interface_datagrams.octet`. -/

open Aeneas Aeneas.Std Result
open fictionet_interface_datagrams

set_option autoImplicit false

namespace DatagramsEffect

/-- `octet` always returns `p.val.getD at_.val 0#u8`. -/
theorem octet_eq (p : Slice U8) (at_ : Usize) :
    octet p at_ = ok (p.val.getD at_.val 0#u8) := by
  unfold octet
  have hlen : (Slice.len p).val = p.length := by simp [Slice.len, Slice.length]
  by_cases hlt : at_.val < p.length
  · have hlt' : at_ < Slice.len p := by scalar_tac
    simp only [hlt', ↓reduceIte]
    obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec (Slice.index_usize_spec p at_ hlt)
    rw [hv, hvv, Result.ok.injEq]
    have hkv : at_.val < p.val.length := hlt
    simp [List.getD, List.getElem?_eq_getElem hkv]
  · have hge' : ¬ at_ < Slice.len p := by scalar_tac
    simp only [hge', ↓reduceIte, Result.ok.injEq]
    have hge : p.val.length ≤ at_.val := by show p.length ≤ at_.val; omega
    simp [List.getD, List.getElem?_eq_none hge]

end DatagramsEffect
