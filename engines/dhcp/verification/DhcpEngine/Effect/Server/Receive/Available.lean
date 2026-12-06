import DhcpEngine.Lemmas.Server.Lib

/-! # `receive::available`, the one place proofs read it

`available t pool key a`: the server may give `a` to the client
(`may_give`) and holds no live offer of it to another client
(`offered_elsewhere`).

Form: branching (two outcomes). `AvailableRun` has one constructor per
outcome and `available_effect` is the iff. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerRecv

/-- A run of `available`, one constructor per outcome. -/
inductive AvailableRun (t : server.receive.Tables) (pool : Usize) (key : server.Key) (a : U32) :
    Bool → Prop
  /-- The server may not give `a`: no. -/
  | refused (may : server.receive.may_give t pool key a = ok false) :
      AvailableRun t pool key a false
  /-- It may: unless it holds a live offer of `a` to another client. -/
  | open_ {e : Bool}
      (may : server.receive.may_give t pool key a = ok true)
      (elsewhere : server.table.offered_elsewhere t.offers (Slice.len t.offers) t.now_ms pool key
        a = ok e) :
      AvailableRun t pool key a (!e)

/-- The effect lemma of `receive::available`. -/
theorem available_effect (t : server.receive.Tables) (pool : Usize) (key : server.Key) (a : U32)
    (res : Bool) :
    server.receive.available t pool key a = ok res ↔ AvailableRun t pool key a res := by
  unfold server.receive.available
  constructor
  · intro h
    obtain ⟨b, hb, h⟩ := bind_ok_iff.1 h
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases ok_inj h; exact .refused hb
    · simp only [↓reduceIte] at h
      obtain ⟨e, he, h⟩ := bind_ok_iff.1 h
      cases ok_inj h
      rw [decide_not, Bool.decide_eq_true]
      exact .open_ hb he
  · intro hr
    cases hr with
    | refused hb => simp only [hb, bind_ok, Bool.false_eq_true, ↓reduceIte]
    | open_ hb he => simp only [hb, bind_ok, ↓reduceIte, he, decide_not, Bool.decide_eq_true]

end DhcpServerRecv
