import DhcpEngine.Lemmas.Server.Lib

/-! # `config::leasing` and `config::leased`, the one place proofs read them

`leasing pools address`: the first pool that leases the address (it lies between the pool's
first and last leased address); `leased`: whether there is one.

Form: `leasing_find` says which row `leasing` answers; `leased_eq` is the equation lemma of
`leased`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- Whether pool `p` leases `a`, as the translation tests it. -/
def leases (a : U32) (p : server.config.PoolRow) : Bool :=
  decide (p.first ≤ a) && decide (a ≤ p.last)

/-- Whether some pool of `pools` leases `a`. -/
def leasedIn (pools : List server.config.PoolRow) (a : U32) : Bool :=
  pools.any (leases a)

/-- The effect lemma of `config::leasing`. -/
theorem leasing_find (pools : Slice server.config.PoolRow) (a : U32) :
    ∃ r, server.config.leasing pools a = ok r ∧ FirstAt pools.val (leases a) 0 r :=
  find_loop pools.val pools.property (leases a) (server.config.leasing_loop pools a)
    (by
      intro i z hi hz
      rw [server.config.leasing_loop]
      simp only [(len_lt pools i).2 hi, ↓reduceIte, index_ok pools i hi, bind_ok, hz]
      rfl)
    (by
      intro i hi
      have hn : ¬ i < Slice.len pools := fun h => by have := (len_lt pools i).1 h; omega
      rw [server.config.leasing_loop]
      simp only [hn, ↓reduceIte])
    0#usize

/-- The effect lemma of `config::leased`. -/
theorem leased_eq (pools : Slice server.config.PoolRow) (a : U32) :
    server.config.leased pools a = ok (leasedIn pools.val a) := by
  obtain ⟨r, hr, hf⟩ := leasing_find pools a
  unfold server.config.leased
  rw [hr, bind_ok]
  cases hf with
  | none miss =>
    rw [leasedIn, List.any_eq_false.2 fun x hx => ?_]
    · rfl
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      simp [miss j hj (Nat.zero_le _)]
  | some lo hk hit miss =>
    rw [leasedIn, List.any_eq_true.2 ⟨_, List.getElem_mem hk, hit⟩]
    rfl

end DhcpServerEffect
