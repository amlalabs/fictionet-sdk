import FictionetEngineDhcp.Groups.server_places_fresh_head
import Library

/-! # `places::fresh_head`, the one place proofs read it

`fresh_head heads pool`: returns `freshHead heads pool h`, the row index
`heads + 2 * pool` of pool `pool`'s fresh-address list head.

Form: straight-line (one outcome). `fresh_head_eq` is the only proof that
unfolds `server.places.fresh_head`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerPlaces

/-- Pure model of `places::fresh_head`. -/
def freshHead (heads pool : Usize) (h : heads.val + 2 * pool.val ≤ Usize.max) : Usize :=
  UScalar.ofNatCore (heads.val + 2 * pool.val) (by scalar_tac)

theorem freshHead_val (heads pool : Usize) (h : heads.val + 2 * pool.val ≤ Usize.max) :
    (freshHead heads pool h).val = heads.val + 2 * pool.val :=
  UScalar.ofNatCore_val_eq _

/-- The effect lemma of `places::fresh_head`. -/
theorem fresh_head_eq (heads pool : Usize)
    (h : heads.val + 2 * pool.val ≤ Usize.max) :
    server.places.fresh_head heads pool = ok (freshHead heads pool h) := by
  unfold server.places.fresh_head
  obtain ⟨m, hm, hmv⟩ :=
    Library.ok_of_spec (UScalar.mul_spec (x := 2#usize) (y := pool) (by scalar_tac))
  have hm' : m.val = 2 * pool.val := by simpa using hmv
  obtain ⟨r, hr, hrv⟩ :=
    Library.ok_of_spec (UScalar.add_spec (x := heads) (y := m) (by scalar_tac))
  rw [hm, bind_ok, hr]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [freshHead_val]
  omega

end DhcpServerPlaces
