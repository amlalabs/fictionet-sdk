import FictionetEngineDhcp

/-! # `receive::Server::row`, the one place proofs read it

`row j`: row `j` of the bindings arena.

Form: straight-line (one outcome). `row_eq` is its equation lemma, with the
arena's view. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerRecv

variable {M B O D Pl J : Type}

/-- The effect lemma of `receive::Server::row`. -/
theorem row_eq (inst : server.Memory M B O D Pl J) (s : server.Server M B O D Pl J) (j : Usize)
    (sb : Slice server.Binding)
    (view : inst.coreconvertAsRefSelf_BindingsSliceBindingInst.as_ref s.arenas.bindings = ok sb) :
    server.receive.Server.row inst s j = Slice.index_usize sb j := by
  unfold server.receive.Server.row
  rw [view, bind_ok]

end DhcpServerRecv
