import FictionetEngineDhcp

/-! # `acknowledge::Server::slot`, the one place proofs read it

`slot row`: where a new binding goes: the client's own row when it has
one; else the next unused row of the bindings arena, or with none left an
inactive row (`now_s`, `inactive_row`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerAck

variable {M B O D J : Type}

/-- `slot` of the client's own row: that row. -/
theorem slot_own (inst : server.Memory M B O D J) (s : server.Server M B O D J) (j : Usize) :
    server.acknowledge.Server.slot inst s (some j) = ok (some j) := by
  unfold server.acknowledge.Server.slot
  rfl

/-- `slot` with an unused row left: the next one. -/
theorem slot_next (inst : server.Memory M B O D J) (s : server.Server M B O D J)
    (sb : Slice server.Binding)
    (hsb : core.convert.AsRef.as_ref inst.coreconvertAsRefSelf_BindingsSliceBindingInst
      s.arenas.bindings = ok sb)
    (hlt : s.bindings_len < Slice.len sb) :
    server.acknowledge.Server.slot inst s none = ok (some s.bindings_len) := by
  unfold server.acknowledge.Server.slot
  simp only [hsb, bind_ok, hlt, ↓reduceIte]

/-- `slot` with every row used: an inactive row at the server's second. -/
theorem slot_inactive (inst : server.Memory M B O D J) (s : server.Server M B O D J)
    (sb : Slice server.Binding) (t : U64)
    (hsb : core.convert.AsRef.as_ref inst.coreconvertAsRefSelf_BindingsSliceBindingInst
      s.arenas.bindings = ok sb)
    (hlt : ¬ s.bindings_len < Slice.len sb)
    (ht : server.receive.Server.now_s inst s = ok t) :
    server.acknowledge.Server.slot inst s none = server.table.inactive_row sb s.bindings_len t := by
  unfold server.acknowledge.Server.slot
  simp only [hsb, bind_ok, hlt, ↓reduceIte, ht]

end DhcpServerAck
