import DhcpEngine.Effect.Server.Lib

/-! # `acknowledge::Server::live_binding`, the one place proofs read it

`live_binding row address`: the binding at `row` (`Server::row`) when it is
active at the server's second (`now_s`, `active`) and holds `address`;
none otherwise, and none without a row. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerAck

variable {M B O D J : Type}

/-- `live_binding` without a row: none. -/
theorem live_binding_none (inst : server.Memory M B O D J) (s : server.Server M B O D J) (a : U32) :
    server.acknowledge.Server.live_binding inst s none a = ok none := rfl

/-- `live_binding` of row `j`, through the answers of `Server::row`, `now_s`
and `active`. -/
theorem live_binding_some (inst : server.Memory M B O D J) (s : server.Server M B O D J)
    (j : Usize) (a : U32) (b : server.Binding) (ns : U64) (act : Bool)
    (hr : server.receive.Server.row inst s j = ok b)
    (hn : server.receive.Server.now_s inst s = ok ns)
    (ha : server.table.active b ns = ok act) :
    server.acknowledge.Server.live_binding inst s (some j) a =
      ok (if act = true ∧ b.address = a then some b else none) := by
  unfold server.acknowledge.Server.live_binding
  simp only [hr, bind_ok, hn, ha]
  by_cases h : act = true ∧ b.address = a
  · obtain ⟨h1, h2⟩ := h
    simp [h1, h2]
  · simp only [h, ↓reduceIte]
    rw [Classical.not_and_iff_not_or_not] at h
    rcases h with h | h
    · simp [h]
    · simp [h]

end DhcpServerAck
