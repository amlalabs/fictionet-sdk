import FictionetEngineDhcp

/-! # `receive::State::now_s`, the one place proofs read it

`now_s`: the server's clock in whole seconds, its milliseconds over 1000.

Form: straight-line (one outcome). `now_s_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerRecv

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- The effect lemma of `receive::State::now_s`. -/
theorem now_s_eq (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) :
    server.receive.State.now_s inst s = s.now_ms / 1000#u64 := by
  unfold server.receive.State.now_s
  rfl

end DhcpServerRecv
