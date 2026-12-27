import TcpLayer.Effect.Arrive.ArriveText
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult

/-!
# The text stage of a row with no receive window takes no FIN

RFC 9293 §3.10.7.4, first check: "If the RCV.WND is zero, no segments will be
acceptable, but special allowance should be made to accept valid ACKs, URGs,
and RSTs." A row whose window is shut (RCV.NXT at the edge) and that has
taken no FIN takes no text and no FIN in `arrive_text`: text in a shut window
is not taken, and a FIN after whole text at the edge only owes an ACK.

`arrive_text_shut`: after `arrive_text` on such a row the row has still
taken no FIN and is in the same state.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerCookieSeatedAck

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- `arrive_text` on a row whose window is shut and that has taken no FIN
takes no FIN and keeps the state. -/
theorem arrive_text_shut {row row' : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    (shut : row.incarnation.recv.edge = row.incarnation.recv.next)
    (noFin : row.incarnation.recv.fin = false)
    (below : row.incarnation.recv.next.val < seq.LIMIT.val)
    (h : arrive.Conn.arrive_text iR iM eR eM row seg bytes = ok row') :
    row'.incarnation.recv.fin = false ∧ row'.incarnation.state = row.incarnation.state := by
  cases TcpEffect.arrive_text_to_run iR iM eR eM h with
  | @run position textPos syn whole row1 row2 row3 _ liftSeq readSyn textAt urgent text fin limit =>
    have r1 : row1.incarnation.recv.next = row.incarnation.recv.next ∧
        row1.incarnation.recv.edge = row.incarnation.recv.edge ∧
        row1.incarnation.recv.fin = row.incarnation.recv.fin ∧
        row1.incarnation.state = row.incarnation.state := by
      cases urgent with
      | noted _ _ _ note =>
        obtain ⟨a, b, -, -, e, f⟩ := TcpLayerArrive.note_urgent_frame iR iM eR eM _ _ _ _ note
        exact ⟨a, b, e, f⟩
      | kept _ _ => exact ⟨rfl, rfl, rfl, rfl⟩
    have r2 : row2.incarnation.recv.next = row1.incarnation.recv.next ∧
        row2.incarnation.recv.edge = row1.incarnation.recv.edge ∧
        row2.incarnation.recv.fin = row1.incarnation.recv.fin ∧
        row2.incarnation.state = row1.incarnation.state := by
      cases text with
      | taken _ _ readWindow open_ _ =>
        exfalso
        obtain ⟨w, hw, hwv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM row1
        rw [hw] at readWindow
        obtain rfl := TcpLayerArrive.ok_inj readWindow
        have zero : w.val = 0 := by rw [hwv, r1.1, r1.2.1, shut]; simp
        have pos : (0#u64 : U64).val < w.val := open_
        simp at pos
        omega
      | shut _ _ _ _ => exact ⟨rfl, rfl, rfl, rfl⟩
      | atNext _ _ _ => exact ⟨rfl, rfl, rfl, rfl⟩
      | away _ _ _ _ => exact ⟨rfl, rfl, rfl, rfl⟩
      | ignored _ => exact ⟨rfl, rfl, rfl, rfl⟩
    have r3 : row3.incarnation.recv.next = row2.incarnation.recv.next ∧
        row3.incarnation.recv.fin = row2.incarnation.recv.fin ∧
        row3.incarnation.state = row2.incarnation.state := by
      cases fin with
      | arrived _ _ pending _ =>
        exfalso
        rcases pending with f | lt
        · rw [r2.2.2.1, r1.2.2.1, noFin] at f; cases f
        · rw [r2.1, r2.2.1, r1.1, r1.2.1, shut] at lt
          exact absurd lt (by simp)
      | acked _ _ _ _ => exact ⟨rfl, rfl, rfl⟩
      | held _ _ _ _ hold =>
        rcases TcpLayerTier1.hold_fin_cases iR iM eR eM _ _ _ hold with e | ⟨_, _, e, -⟩ | ⟨_, _, -, e, -⟩ <;>
          (subst e; exact ⟨rfl, rfl, rfl⟩)
      | kept _ _ => exact ⟨rfl, rfl, rfl⟩
    cases limit with
    | reset past _ =>
      exfalso
      have p : seq.LIMIT.val ≤ row3.incarnation.recv.next.val := past
      rw [r3.1, r2.1, r1.1] at p
      omega
    | below _ =>
      refine ⟨?_, ?_⟩
      · rw [r3.2.1, r2.2.2.1, r1.2.2.1, noFin]
      · rw [r3.2.2, r2.2.2.2, r1.2.2.2]

end TcpLayerCookieSeatedAck
