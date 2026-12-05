import DhcpEngine.Effect.Server.Table.BindingFor

/-! # `table::first_of_client`, the one place proofs read it

`first_of_client rows i`: no row before row `i` is the binding of row `i`'s
client (`binding_for` over the first `i` rows finds none).

Form: a check answering a `Bool`. `first_of_client_true` is the iff for
`true`; every other run answers `false`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- The effect lemma of `table::first_of_client`. -/
theorem first_of_client_true (rows : Slice server.Binding) (i : Usize)
    (hi : i.val < rows.val.length) :
    server.table.first_of_client rows i = ok true ↔
      server.table.binding_for rows i rows.val[i.val].pool rows.val[i.val].key = ok none := by
  unfold server.table.first_of_client
  rw [index_ok rows i hi, bind_ok, bind_ok_iff]
  constructor
  · rintro ⟨o, ho, h⟩
    cases o with
    | none => exact ho
    | some _ => simp at h
  · intro h
    exact ⟨none, h, rfl⟩

end DhcpServerEffect
