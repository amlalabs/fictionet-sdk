import DhcpEngine.Lemmas.Server.Lib

/-! # `receive::authority`, the one place proofs read it

`authority config a`: the pool of `a`'s subnet (`pool_of`) leases on the
server's own authority.

Form: branching (three outcomes). `AuthorityRun` has one constructor per
outcome and `authority_effect` is the iff. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerRecv

/-- A run of `authority`, one constructor per outcome. -/
inductive AuthorityRun (c : server.config.Config) (a : U32) : Bool → Prop
  /-- No pool for `a`: no. -/
  | no_pool (pool : server.config.pool_of c.pools a = ok none) : AuthorityRun c a false
  /-- The pool extends leases on its own authority: yes. -/
  | extends_ {p : Usize} {x : server.config.PoolRow}
      (pool : server.config.pool_of c.pools a = ok (some p))
      (read : Slice.index_usize c.pools p = ok x) (auth : x.authority = .Extends) :
      AuthorityRun c a true
  /-- The pool defers to another mechanism: no. -/
  | defers {p : Usize} {x : server.config.PoolRow}
      (pool : server.config.pool_of c.pools a = ok (some p))
      (read : Slice.index_usize c.pools p = ok x) (auth : x.authority = .Defers) :
      AuthorityRun c a false

/-- The effect lemma of `receive::authority`. -/
theorem authority_effect (c : server.config.Config) (a : U32) (res : Bool) :
    server.receive.authority c a = ok res ↔ AuthorityRun c a res := by
  unfold server.receive.authority
  constructor
  · intro h
    obtain ⟨o, ho, h⟩ := bind_ok_iff.1 h
    cases o with
    | none => cases ok_inj h; exact .no_pool ho
    | some p =>
      simp only at h
      obtain ⟨x, hx, h⟩ := bind_ok_iff.1 h
      cases hauth : x.authority with
      | Extends => rw [hauth] at h; cases ok_inj h; exact .extends_ ho hx hauth
      | Defers => rw [hauth] at h; cases ok_inj h; exact .defers ho hx hauth
  · intro hr
    cases hr with
    | no_pool ho => simp only [ho, bind_ok]
    | extends_ ho hx ha => simp only [ho, bind_ok, hx, ha]
    | defers ho hx ha => simp only [ho, bind_ok, hx, ha]

end DhcpServerRecv
