import FictionetLayerTcp

/-! # Whose row it is, its sockets and the reset it owes -/

open Aeneas Aeneas.Std fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}

/-- What says whose row it is: its generation, its IPv6 resolution marker, and whether the
application released it. -/
def waiter (row : conn.Conn B E) : Nat × U128 × Bool :=
  (row.generation.val, row.incarnation.wait_v6, row.orphaned)

/-- Whose row it is, its sockets and the reset it owes. -/
def named (row : conn.Conn B E) : (Nat × U128 × Bool) × conn.Ends × conn.Reset :=
  (waiter row, row.incarnation.ends, row.reset)

end TcpEffect
