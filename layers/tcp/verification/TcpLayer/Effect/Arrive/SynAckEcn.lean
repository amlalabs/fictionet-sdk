import FictionetLayerTcp.Groups.arrive_Conn_syn_ack_ecn
import Library

/-! # `Conn::syn_ack_ecn`, the one place proofs read it

`syn_ack_ecn self seg` takes the ECN setting of a SYN,ACK that comes after the peer's initial
SYN: without the ECN setup pair (ECE set, CWR clear) ECN goes off and an owed ECE is cleared
(RFC 3168 section 6.1.1). With the pair the row stays as it was.

`syn_ack_ecn_effect` states a run. It is the only proof that unfolds
`arrive.Conn.syn_ack_ecn`. -/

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
      agreed := if off then { self.incarnation.agreed with ecn := conn.Ecn.Off }
        else self.incarnation.agreed,
      ecn := if off then { self.incarnation.ecn with ece_owed := false }
        else self.incarnation.ecn } }

/-- The hold of an ECN-Echo stays. -/
theorem ecnOffIf_hold (off : Bool) (self : conn.Conn B E) :
    (ecnOffIf off self).incarnation.ecn.timer_hold = self.incarnation.ecn.timer_hold := by
  cases off <;> rfl

theorem syn_ack_ecn_effect (self : conn.Conn B E) (seg : arrive.Seg) (out : conn.Conn B E) :
    arrive.Conn.syn_ack_ecn iR iM eR eM self seg = ok out ↔
      ∃ ece cwr, arrive.has seg.flags arrive.ECE = ok ece ∧
        arrive.has seg.flags arrive.CWR = ok cwr ∧ out = ecnOffIf (!(ece && !cwr)) self := by
  unfold arrive.Conn.syn_ack_ecn
  constructor
  · intro h
    obtain ⟨ece, eceFlag, h⟩ := Library.bind_ok_inv h
    obtain ⟨cwr, cwrFlag, h⟩ := Library.bind_ok_inv h
    refine ⟨ece, cwr, eceFlag, cwrFlag, ?_⟩
    cases ece <;> cases cwr <;> exact (Library.ok_inj h).symm
  · rintro ⟨ece, cwr, eceFlag, cwrFlag, rfl⟩
    simp only [eceFlag, cwrFlag, bind_ok]
    cases ece <;> cases cwr <;> rfl

end TcpEffect
