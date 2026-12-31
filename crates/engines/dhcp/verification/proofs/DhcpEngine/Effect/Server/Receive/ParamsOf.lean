import DhcpEngine.Lemmas.Server.Lib

/-! # `receive::State::params_of`, the one place proofs read it

`params_of row`: the parameters the client's row (`Server::row`) records;
none without a row.

Form: branching (two outcomes). `ParamsOfRun` has one constructor per
outcome and `params_of_effect` is the iff. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerRecv

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- A run of `params_of`, one constructor per outcome. -/
inductive ParamsOfRun (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) :
    Option Usize → server.Params → Prop
  /-- No row: no parameters. -/
  | empty : ParamsOfRun inst s none server.Params.EMPTY
  /-- Row `j`: its parameters. -/
  | row {j : Usize} {b : server.Binding} (read : server.receive.State.row inst s j = ok b) :
      ParamsOfRun inst s (some j) b.params

/-- The effect lemma of `receive::State::params_of`. -/
theorem params_of_effect (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (row : Option Usize) (res : server.Params) :
    server.receive.State.params_of inst s row = ok res ↔ ParamsOfRun inst s row res := by
  unfold server.receive.State.params_of
  constructor
  · intro h
    cases row with
    | none => cases ok_inj h; exact .empty
    | some j =>
      simp only at h
      obtain ⟨b, hb, h⟩ := bind_ok_iff.1 h
      cases ok_inj h
      exact .row hb
  · intro hr
    cases hr with
    | empty => rfl
    | row hb => simp only [hb, bind_ok]

end DhcpServerRecv
