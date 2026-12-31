import FictionetEngineDhcp

/-! # `receive::in_range`, the one place proofs read it

`in_range p a`: `a` lies in pool `p`'s range, from `first` to `last`.

Form: straight-line (one outcome). `in_range_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerRecv

/-- The effect lemma of `receive::in_range`. -/
theorem in_range_eq (p : server.config.PoolRow) (a : U32) :
    server.receive.in_range p a = ok (decide (p.first ≤ a) && decide (a ≤ p.last)) := by
  unfold server.receive.in_range
  rfl

end DhcpServerRecv
