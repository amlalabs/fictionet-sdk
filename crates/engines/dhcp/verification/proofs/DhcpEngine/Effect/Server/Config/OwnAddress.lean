import DhcpEngine.Lemmas.Server.Lib

/-! # `config::own_address`, the one place proofs read it

`own_address pools address`: the address is some pool's server address.

Form: straight-line (one outcome). `own_address_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- The effect lemma of `config::own_address`. -/
theorem own_address_eq (pools : Slice server.config.PoolRow) (a : U32) :
    server.config.own_address pools a = ok (decide (∃ p ∈ pools.val, p.server_address = a)) := by
  have h := any_loop pools.val pools.property (fun p => decide (p.server_address = a))
    (server.config.own_address_loop pools a)
    (by
      intro i z hi hz
      rw [server.config.own_address_loop]
      simp only [(len_lt pools i).2 hi, ↓reduceIte, index_ok pools i hi, bind_ok, hz,
        decide_eq_true_eq])
    (by
      intro i hi
      have hn : ¬ i < Slice.len pools := fun h => by have := (len_lt pools i).1 h; omega
      rw [server.config.own_address_loop]
      simp only [hn, ↓reduceIte])
    0#usize
  have h0 : (0#usize).val = 0 := rfl
  rw [h0, List.drop_zero] at h
  unfold server.config.own_address
  rw [h]
  congr 1
  rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
  simp only [decide_eq_true_eq]

end DhcpServerEffect
