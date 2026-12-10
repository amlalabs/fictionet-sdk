import FictionetLayerTcp
import Library
import TcpLayer.Effect.Seq.Wire
import TcpLayer.Lemmas.Arrive.PawsRejectsFieldsTotal

/-! # `Conn::arrive_open` on a row not ESTABLISHED

The header prediction of `arrive_open` needs an ESTABLISHED row, so on any
other row `arrive_open` is `arrive_open_general`.
`arrive_open_eq_general_of_not_established` states that equation over the
whole `Result`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- On a row not ESTABLISHED the header prediction does not hold: `arrive_open`
is `arrive_open_general`. -/
theorem arrive_open_eq_general_of_not_established (c : conn.Conn B E) (seg : arrive.Seg)
    (bytes : Slice U8) (notEstablished : c.incarnation.state ≠ .Established) :
    arrive.Conn.arrive_open iR iM eR eM c seg bytes =
      arrive.Conn.arrive_open_general iR iM eR eM c seg bytes := by
  unfold arrive.Conn.arrive_open
  have eta : ∀ (fi : conn.Fin) (id_ : conn.Idle) (st : conn.Stamps),
      c.incarnation.send.fin = fi → c.incarnation.idle = id_ → c.incarnation.agreed.stamps = st →
      ({ c with
        incarnation.state := c.incarnation.state,
        incarnation.idle := id_,
        incarnation.agreed := { c.incarnation.agreed with stamps := st },
        incarnation.send := { c.incarnation.send with fin := fi } } : conn.Conn B E) = c := by
    intro fi id_ st hfi hid hst; rw [← hfi, ← hid, ← hst]
  cases hst : c.incarnation.state with
  | Established => exact absurd hst notEstablished
  | Closed | Listen | SynSent | SynReceived | FinWait1 | FinWait2 | CloseWait | Closing | LastAck
    | TimeWait =>
    simp only [bind_ok, uncurry_apply_pair, lift, wire_eq]
    cases hf : c.incarnation.send.fin <;> cases hi : c.incarnation.idle <;>
      cases hs : c.incarnation.agreed.stamps <;> (
      have he := eta _ _ _ hf hi hs; rw [hst] at he
      obtain ⟨rejects, paws⟩ := TcpLayerPaws.paws_rejects_fields_total iR iM eR eM c seg.flags seg.stamps
      simp only [bind_ok, uncurry_apply_pair, he, paws, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte])

end TcpEffect
