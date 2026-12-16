import StackProofs.Top.Glue.PollNetTraceUdpRan

/-! # A call that also marks the socket set's generation

`permit_ipv4_bootstrap` writes the high bit of the socket set's `config_gen` with the UDP
rows. The reached state reads the low bit alone. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {model : PublicModel p}

/-- A reached state stays reached when the generation changes and its low bit does not. -/
theorem PublicReached.withConfigGen (reached : PublicReached p before model) {gen : U64}
    (low : gen.bv.getLsbD 0 = before.sockets.config_gen.bv.getLsbD 0) :
    PublicReached p (before.withSockets { before.sockets with config_gen := gen }) model where
  lower := { reached.lower with }
  tcp := reached.tcp
  udp := ⟨⟨reached.udp.carrier.rows, reached.udp.carrier.table, reached.udp.carrier.eligible,
    reached.udp.carrier.aligned⟩, reached.udp.aligned, reached.udp.ledger,
    reached.udp.rooms⟩
  crossed := reached.crossed
  synced := reached.synced.imp id low.trans

/-- What `aux_gen_set` writes. -/
theorem PublicReached.withAuxGen (reached : PublicReached p before model) {gen : U64} {on : Bool}
    (set : facade.aux_gen_set before.sockets.config_gen on = ok gen) :
    PublicReached p (before.withSockets { before.sockets with config_gen := gen }) model :=
  reached.withConfigGen (aux_gen_set_keeps_low_bit set)

#print axioms PublicReached.withAuxGen

end StackGlue.Poll
