import FictionetLayerTcp

/-! # `Conn::returns_to_listen`, the one place proofs read it

`returns_to_listen` answers whether a SYN-RECEIVED row that a reset, a SYN,
the R2 timeout or a hard ICMP error ends goes back to LISTEN (RFC 9293
section 3.10.7.4): the row was opened passively and the user has not called
CLOSE, so no FIN is queued or sent (`returnsToListen`). Nothing changes.
`returns_to_listen_eq` is the only proof that unfolds
`arrive.Conn.returns_to_listen`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerReturnsToListen

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Whether the row was opened passively. -/
def openedPassive (row : conn.Conn B E) : Bool :=
  match row.incarnation.opened with
  | .Active => false
  | .Passive => true

theorem openedPassive_iff (row : conn.Conn B E) :
    openedPassive row = true ↔ row.incarnation.opened = .Passive := by
  cases role : row.incarnation.opened <;> simp [openedPassive, role]

/-- A host row's opening tag gives the native passive-open test. -/
theorem openedPassive_of_opened (row : conn.Conn B E) :
    (match row.incarnation.opened with | .Passive => true | .Active => false) = openedPassive row := by
  cases role : row.incarnation.opened <;> simp [openedPassive, role]

/-- Whether no FIN is queued or sent: the user has not called CLOSE. -/
def noFin (row : conn.Conn B E) : Bool :=
  match row.incarnation.send.fin with
  | .None => true
  | .Queued => false
  | .Sent _ => false

/-- The answer of `returns_to_listen`: opened passively, and no FIN. -/
def returnsToListen (row : conn.Conn B E) : Bool :=
  openedPassive row && noFin row

/-- The effect lemma of `Conn::returns_to_listen`: it answers `returnsToListen`
and changes nothing. -/
theorem returns_to_listen_eq (row : conn.Conn B E) :
    arrive.Conn.returns_to_listen iR iM eR eM row = ok (returnsToListen row) := by
  unfold arrive.Conn.returns_to_listen returnsToListen openedPassive noFin
  cases row.incarnation.opened <;> cases row.incarnation.send.fin <;> simp only [bind_ok]

/-- The row goes back to LISTEN exactly when it was opened passively and has
no FIN. -/
theorem returnsToListen_iff (row : conn.Conn B E) :
    returnsToListen row = true ↔
      row.incarnation.opened = .Passive ∧ row.incarnation.send.fin = .None := by
  unfold returnsToListen openedPassive noFin
  cases row.incarnation.opened <;> cases row.incarnation.send.fin <;> simp

/-- Two rows with the same opening and the same FIN answer the same. -/
theorem returnsToListen_congr {row row' : conn.Conn B E}
    (opened : row'.incarnation.opened = row.incarnation.opened)
    (fin : row'.incarnation.send.fin = row.incarnation.send.fin) :
    returnsToListen row' = returnsToListen row := by
  unfold returnsToListen openedPassive noFin
  rw [opened, fin]

end TcpLayerReturnsToListen
