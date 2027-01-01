import FictionetLayerTcp.Groups.conn_Conn_rests

/-! # `Conn::rests`, the one place proofs read it -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The program let the connection of the row go, and it is in TIME-WAIT. -/
def Rests {B E : Type} (row : conn.Conn B E) : Prop := row.orphaned = true ∧ row.incarnation.state = .TimeWait

instance {B E : Type} (row : conn.Conn B E) : Decidable (Rests row) :=
  decidable_of_iff (row.orphaned && row.incarnation.state matches .TimeWait) (by
    unfold Rests; cases row.incarnation.state <;> simp)

theorem rests_eq {B E : Type} (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) : conn.Conn.rests bR bM eR eM row = ok (decide (Rests row)) := by
  have is : decide (Rests row) = (row.orphaned && row.incarnation.state matches .TimeWait) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    unfold Rests
    cases row.incarnation.state <;> simp
  rw [is, conn.Conn.rests]
  cases row.incarnation.state <;> simp only [bind_ok]

end TcpEffect
