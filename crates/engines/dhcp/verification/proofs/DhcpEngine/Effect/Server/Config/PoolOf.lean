import DhcpEngine.Effect.Server.Config.OnPool
import DhcpEngine.Lemmas.Server.Lib

/-! # `config::pool_of`, the one place proofs read it

`pool_of pools address`: the first pool row whose subnet holds the address
(`on_pool`), none when no pool does.

Form: branching. `pool_of_effect` is its iff; `pool_of_ok` reads a run. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- What `on_pool` answers of pool `p` and the address `a`. -/
def onPool (a : U32) (p : server.config.PoolRow) : Bool := decide (a &&& p.mask = p.network)

/-- `pool_of` answers, and its answer is the first pool row holding `a`. -/
theorem pool_of_ok (pools : Slice server.config.PoolRow) (a : U32) :
    ∃ r, server.config.pool_of pools a = ok r ∧ FirstAt pools.val (onPool a) 0 r := by
  have h := find_loop pools.val pools.property (onPool a) (server.config.pool_of_loop pools a)
    (by
      intro i z hi hz
      rw [server.config.pool_of_loop]
      simp only [(len_lt pools i).2 hi, ↓reduceIte, index_ok pools i hi, bind_ok, on_pool_eq, hz,
        onPool]
      rfl)
    (by
      intro i hi
      have hn : ¬ i < Slice.len pools := fun h => by have := (len_lt pools i).1 h; omega
      rw [server.config.pool_of_loop]
      simp only [hn, ↓reduceIte])
    0#usize
  have h0 : (0#usize).val = 0 := rfl
  rw [h0] at h
  unfold server.config.pool_of
  exact h

/-- The effect lemma of `config::pool_of`. -/
theorem pool_of_effect (pools : Slice server.config.PoolRow) (a : U32) (r : Option Usize) :
    server.config.pool_of pools a = ok r ↔ FirstAt pools.val (onPool a) 0 r :=
  find_iff (pool_of_ok pools a) r

end DhcpServerEffect
