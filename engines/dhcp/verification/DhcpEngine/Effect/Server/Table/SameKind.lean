import FictionetEngineDhcp

/-! # `table::same_kind`, the one place proofs read it

`same_kind a b`: the two key kinds are the same.

Form: straight-line (one outcome). `same_kind_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- Whether two key kinds are the same. -/
def sameKind : server.config.KeyKind → server.config.KeyKind → Bool
  | .ClientId, .ClientId => true
  | .Hardware, .Hardware => true
  | _, _ => false

/-- The effect lemma of `table::same_kind`. -/
theorem same_kind_eq (a b : server.config.KeyKind) :
    server.table.same_kind a b = ok (sameKind a b) := by
  cases a <;> cases b <;> rfl

end DhcpServerEffect
