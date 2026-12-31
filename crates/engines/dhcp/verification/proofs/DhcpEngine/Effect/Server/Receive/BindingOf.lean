import FictionetEngineDhcp

/-! # `receive::State::binding_of`, the one place proofs read it

`binding_of pool key`: the row of `key`'s binding on `pool`
(`table::binding_for` over the rows in use).

Form: straight-line (one outcome). `binding_of_eq` is its equation lemma,
with the arena's view. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerRecv

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- The effect lemma of `receive::State::binding_of`. -/
theorem binding_of_eq (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (pool : Usize) (key : server.Key) (sb : Slice server.Binding)
    (view : inst.coreconvertAsRefSelf_BindingsSliceBindingInst.as_ref s.bindings = ok sb) :
    server.receive.State.binding_of inst s pool key =
      server.table.binding_for sb s.bindings_len pool key := by
  unfold server.receive.State.binding_of
  rw [view, bind_ok]

end DhcpServerRecv
