import DhcpEngine.Lemmas.Server.Lib

/-! # `receive::may_give`, the one place proofs read it

`may_give t pool key a`: `a` is not marked declined (`declined_row`) and
no other client of the pool holds a live lease of it at the tables'
second (`bound_elsewhere`).

Form: branching (two outcomes). `MayGiveRun` has one constructor per
outcome and `may_give_effect` is the iff. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerRecv

/-- A run of `may_give`, one constructor per outcome. -/
inductive MayGiveRun (t : server.receive.Tables) (pool : Usize) (key : server.Key) (a : U32) :
    Bool → Prop
  /-- `a` is marked declined: no. -/
  | declined {j : Usize}
      (row : server.table.declined_row t.declined (Slice.len t.declined) a = ok (some j)) :
      MayGiveRun t pool key a false
  /-- Not declined: unless another client holds a live lease of `a`. -/
  | open_ {n : U64} {e : Bool}
      (row : server.table.declined_row t.declined (Slice.len t.declined) a = ok none)
      (now : t.now_ms / 1000#u64 = ok n)
      (elsewhere : server.table.bound_elsewhere t.bindings (Slice.len t.bindings) pool key a n =
        ok e) :
      MayGiveRun t pool key a (!e)

/-- The effect lemma of `receive::may_give`. -/
theorem may_give_effect (t : server.receive.Tables) (pool : Usize) (key : server.Key) (a : U32)
    (res : Bool) :
    server.receive.may_give t pool key a = ok res ↔ MayGiveRun t pool key a res := by
  unfold server.receive.may_give
  constructor
  · intro h
    obtain ⟨o, ho, h⟩ := bind_ok_iff.1 h
    cases o with
    | some j => cases ok_inj h; exact .declined ho
    | none =>
      simp only at h
      obtain ⟨n, hn, h⟩ := bind_ok_iff.1 h
      obtain ⟨e, he, h⟩ := bind_ok_iff.1 h
      cases ok_inj h
      rw [decide_not, Bool.decide_eq_true]
      exact .open_ ho hn he
  · intro hr
    cases hr with
    | declined ho => simp only [ho, bind_ok]
    | open_ ho hn he => simp only [ho, bind_ok, hn, he, decide_not, Bool.decide_eq_true]

end DhcpServerRecv
