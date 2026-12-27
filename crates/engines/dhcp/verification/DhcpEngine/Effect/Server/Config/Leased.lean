import DhcpEngine.Lemmas.Server.Lib

/-! # `config::leased`, the one place proofs read it

`leased pools address`: some pool leases the address (it lies between the
pool's first and last leased address).

Form: straight-line (one outcome). `leased_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- Whether some pool of `pools` leases `a`, as the translation tests it. -/
def leasedIn (pools : List server.config.Pool) (a : U32) : Bool :=
  pools.any (fun p => decide (p.first ≤ a) && decide (a ≤ p.last))

/-- The effect lemma of `config::leased`. -/
theorem leased_eq (pools : Slice server.config.Pool) (a : U32) :
    server.config.leased pools a = ok (leasedIn pools.val a) := by
  have h := any_loop pools.val pools.property
    (fun p => decide (p.first ≤ a) && decide (a ≤ p.last)) (server.config.leased_loop pools a)
    (by
      intro i z hi hz
      rw [server.config.leased_loop]
      simp only [(len_lt pools i).2 hi, ↓reduceIte, index_ok pools i hi, bind_ok, hz])
    (by
      intro i hi
      have hn : ¬ i < Slice.len pools := fun h => by have := (len_lt pools i).1 h; omega
      rw [server.config.leased_loop]
      simp only [hn, ↓reduceIte])
    0#usize
  have h0 : (0#usize).val = 0 := rfl
  rw [h0, List.drop_zero] at h
  unfold server.config.leased
  exact h

end DhcpServerEffect
