import FictionetLayerTcp.Groups.output_Conn_needs_full_header

/-! # `Conn::needs_full_header`, the one place proofs read it

A segment needs the full header when it is a SYN, or when its row is marked
`COLD_TX` and holds what only that header writes: runs out of order (SACK
blocks), agreed ECN or urgent octets. This is the only file that unfolds
`output.Conn.needs_full_header`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem needs_full_header_val (c : conn.Conn B E) (pl : output.Plan) :
    output.Conn.needs_full_header iR iM eR eM c pl =
      ok ((pl.flags &&& arrive.SYN != 0#u8) || (c.incarnation.cold_mask &&& conn.COLD_TX != 0#u8 &&
        ((0#usize < c.early.len) || (match c.incarnation.agreed.ecn with | .On => true | .Off => false) ||
          c.incarnation.send_cold.urgent_active))) := by
  unfold output.Conn.needs_full_header
  simp only [lift, bind_ok]
  cases c.incarnation.cold_mask &&& conn.COLD_TX != 0#u8 <;> cases c.incarnation.agreed.ecn <;> simp

variable {iR iM eR eM}

theorem needs_full_header_cases (c : conn.Conn B E) (pl : output.Plan) :
    output.Conn.needs_full_header iR iM eR eM c pl = ok false ∨
      output.Conn.needs_full_header iR iM eR eM c pl = ok true := by
  rw [needs_full_header_val]
  exact (Bool.eq_false_or_eq_true _).symm.imp (congrArg ok) (congrArg ok)

/-- A segment without SYN of a row without the `COLD_TX` mark takes the short header. -/
theorem needs_full_header_warm {c : conn.Conn B E} {pl : output.Plan}
    (warm : c.incarnation.cold_mask &&& conn.COLD_TX = 0#u8) (noSyn : pl.flags &&& arrive.SYN = 0#u8) :
    output.Conn.needs_full_header iR iM eR eM c pl = ok false := by
  simp [needs_full_header_val, warm, noSyn]

/-- A segment without SYN takes the full header only when its row has the `COLD_TX` mark. -/
theorem cold_of_needs_full_header {c : conn.Conn B E} {pl : output.Plan}
    (full : output.Conn.needs_full_header iR iM eR eM c pl = ok true) (noSyn : pl.flags &&& arrive.SYN = 0#u8) :
    c.incarnation.cold_mask &&& conn.COLD_TX ≠ 0#u8 := fun warm => by
  simp [needs_full_header_warm warm noSyn] at full

end TcpEffect
