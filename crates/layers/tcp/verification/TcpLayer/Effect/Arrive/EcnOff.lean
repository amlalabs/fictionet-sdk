import FictionetLayerTcp.Groups.arrive_Conn_ecn_off

/-! # `Conn::ecn_off`, the one place proofs read it

`ecn_off self` takes ECN off the row: no ECN for the connection, and no ECE owed (RFC 3168
section 6.1.1). `ecn_off_eq` states it and is the only proof that unfolds `arrive.Conn.ecn_off`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The row with ECN off and no ECE owed, when `off`. -/
def ecnOffIf (off : Bool) (self : conn.Conn B E) : conn.Conn B E :=
  { self with incarnation := { self.incarnation with
      agreed := { self.incarnation.agreed with
        ecn := bif off then conn.Ecn.Off else self.incarnation.agreed.ecn }
      ecn := { self.incarnation.ecn with ece_owed := !off && self.incarnation.ecn.ece_owed } } }

/-- The effect lemma of `Conn::ecn_off`. -/
theorem ecn_off_eq (self : conn.Conn B E) :
    arrive.Conn.ecn_off iR iM eR eM self = ok (ecnOffIf true self) := by
  unfold arrive.Conn.ecn_off
  rfl

end TcpEffect
