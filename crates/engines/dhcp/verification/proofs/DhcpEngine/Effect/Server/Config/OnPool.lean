import FictionetEngineDhcp

/-! # `config::on_pool`, the one place proofs read it

`on_pool pool address`: the address under the pool's mask is the pool's
subnet number.

Form: straight-line (one outcome). `on_pool_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- The effect lemma of `config::on_pool`. -/
theorem on_pool_eq (p : server.config.PoolRow) (a : U32) :
    server.config.on_pool p a = ok (decide (a &&& p.mask = p.network)) := by
  simp only [server.config.on_pool, lift, bind_ok]

end DhcpServerEffect
