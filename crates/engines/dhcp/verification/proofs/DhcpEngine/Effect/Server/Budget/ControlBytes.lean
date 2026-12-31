import DhcpEncodeValidate
import DhcpEngine.Lemmas.Server.Lib

/-! # `budget::CONTROL_BYTES`, the one place proofs read it

`CONTROL_BYTES`: the octets of a reply outside its parameters, 273: the
fixed header, the magic cookie and the options every reply carries.

Form: a constant. `control_bytes` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

theorem control_bytes : server.budget.CONTROL_BYTES = ok 273#usize := by
  have hmax := DhcpEncode.usize_max_ge_2_32
  unfold server.budget.CONTROL_BYTES
  obtain ⟨a1, h1, v1⟩ := ok_of_spec (Usize.add_spec (x := 240#usize) (y := 3#usize)
      (by simp; omega))
  rw [h1, bind_ok]
  obtain ⟨a2, h2, v2⟩ := ok_of_spec (Usize.add_spec (x := a1) (y := 6#usize)
      (by simp at v1 ⊢; omega))
  rw [h2, bind_ok]
  obtain ⟨a3, h3, v3⟩ := ok_of_spec (Usize.add_spec (x := a2) (y := 6#usize)
      (by simp at v1 v2 ⊢; omega))
  rw [h3, bind_ok]
  obtain ⟨a4, h4, v4⟩ := ok_of_spec (Usize.add_spec (x := a3) (y := 6#usize)
      (by simp at v1 v2 v3 ⊢; omega))
  rw [h4, bind_ok]
  obtain ⟨a5, h5, v5⟩ := ok_of_spec (Usize.add_spec (x := a4) (y := 6#usize)
      (by simp at v1 v2 v3 v4 ⊢; omega))
  rw [h5, bind_ok]
  obtain ⟨a6, h6, v6⟩ := ok_of_spec (Usize.add_spec (x := a5) (y := 5#usize)
      (by simp at v1 v2 v3 v4 v5 ⊢; omega))
  rw [h6, bind_ok]
  obtain ⟨a7, h7, v7⟩ := ok_of_spec (Usize.add_spec (x := a6) (y := 1#usize)
      (by simp at v1 v2 v3 v4 v5 v6 ⊢; omega))
  rw [h7]
  congr 1
  apply UScalar.eq_of_val_eq
  simp at v1 v2 v3 v4 v5 v6 v7 ⊢
  omega

end DhcpServerEffect
