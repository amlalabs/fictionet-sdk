import DhcpEngine.Lemmas.Server.Lib

/-! # `receive::deadline_s`, the one place proofs read it

`deadline_s now d`: the second a lease of `d` from second `now` ends; none
for an infinite lease.

Form: branching (two outcomes). `DeadlineRun` has one constructor per
outcome and `deadline_s_effect` is the iff. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerRecv

/-- A run of `deadline_s`, one constructor per outcome. -/
inductive DeadlineRun (now : U64) : Duration → Option U64 → Prop
  /-- A lease of `n` seconds: `now` plus `n`. -/
  | seconds {n : U32} {e : U64} (sum : now + UScalar.cast .U64 n = ok e) :
      DeadlineRun now (.Seconds n) (some e)
  /-- An infinite lease: none. -/
  | infinity : DeadlineRun now .Infinity none

/-- The effect lemma of `receive::deadline_s`. -/
theorem deadline_s_effect (now : U64) (d : Duration) (res : Option U64) :
    server.receive.deadline_s now d = ok res ↔ DeadlineRun now d res := by
  unfold server.receive.deadline_s
  constructor
  · intro h
    cases d with
    | Seconds n =>
      simp only [lift, bind_ok] at h
      obtain ⟨e, he, h⟩ := bind_ok_iff.1 h
      cases ok_inj h
      exact .seconds he
    | Infinity => cases ok_inj h; exact .infinity
  · intro hr
    cases hr with
    | seconds he => simp only [lift, bind_ok, he]
    | infinity => rfl

end DhcpServerRecv
