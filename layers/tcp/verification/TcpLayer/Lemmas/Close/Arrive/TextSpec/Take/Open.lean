import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Frames
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Helpers
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Hold.Early
import TcpLayer.Lemmas.Close.Arrive.TextSpec.InorderKept
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Take.Text
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

/-! # TcpLayerTopCloseArriveTextSpec: take_text in an open frame -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveSyncSpec TcpLayerTopCloseArriveAckSpec
open TcpLayerTopCloseArriveUnaSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopDataRunsMem (inBoard)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTextSpec

section ConnText
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- **`take_text` as a text-stage step** on an ESTABLISHED, FIN-WAIT-1 or
FIN-WAIT-2 row (RFC 9293 section 3.10.7.4, seventh check): text ahead of
RCV.NXT is held (`hold_early_total_spec`); in-order text before a kept FIN is
taken up to it and the FIN taken when reached
(`take_text_inorder_kept_open_frame`); text already received owes an ACK;
without a kept FIN, `take_text_total_spec`. -/
theorem take_text_open_frame (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (position : U64)
    (state : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (sound : ColdMaskSound c)
    (ringWf : RingWf lwB c.recv_buffer)
    (runs : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val +
        ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (window : c.recv.next.val ≤ c.recv.edge.val) (edge : c.recv.edge.val ≤ seq.LIMIT.val)
    (fit : seg.at.val + seg.text.val ≤ bytes.length)
    (skip : c.recv.next.val - position.val < 2 ^ UScalarTy.Usize.numBits) :
    ∃ whole final, arrive.Conn.take_text iR iM eR eM c seg bytes position = ok (whole, final) ∧
      OpenTextStep c final ∧ final.recv.edge = c.recv.edge := by
  by_cases kept : TcpLayerArrive.KeptFin c
  · by_cases ahead : position > c.recv.next
    · obtain ⟨mask, buffer, early, cold, held, _, _, _, _, _, _, _, _, newSound, _⟩ :=
        hold_early_total_spec iR iM eR eM lwB lwE c seg.at seg.text bytes position
          sound ringWf runs window edge ahead fit
      let row : conn.Conn B E := { c with
        incarnation.ack_owed := true, incarnation.cold_mask := mask,
        recv_buffer := buffer, early := early, incarnation.recv_cold := cold }
      exact ⟨false, row,
        by unfold arrive.Conn.take_text; simp only [ahead, ↓reduceIte, held, bind_ok, row],
        openTextStep_of_keep ⟨rfl, rfl, rfl, rfl, fun _ => rfl, newSound, window, Or.inl state, fun _ => ⟨rfl, rfl⟩⟩, rfl⟩
    · have inOrder : position.val ≤ c.recv.next.val := Nat.le_of_not_gt ahead
      by_cases fresh : c.recv.next.val - position.val < seg.text.val
      · obtain ⟨whole, final, run, step, edge', _⟩ :=
          take_text_inorder_kept_open_frame iR iM eR eM lwB lwE
            c seg bytes position state sound ringWf runs kept edge inOrder fresh fit
        exact ⟨whole, final, run, step, edge'⟩
      · obtain ⟨diff, diffRun, diffValue⟩ := sub_ok c.recv.next position inOrder
        let skipped := UScalar.cast .Usize diff
        have skippedValue : skipped.val = diff.val := by
          dsimp only [skipped]
          rw [UScalar.cast_val_eq]
          exact Nat.mod_eq_of_lt (by rwa [diffValue])
        have exhausted : skipped ≥ seg.text := by
          change seg.text.val ≤ skipped.val
          omega
        exact ⟨decide (skipped = seg.text), { c with incarnation.ack_owed := true },
          by unfold arrive.Conn.take_text; simp only [ahead, ↓reduceIte, diffRun, bind_ok, lift, exhausted, skipped],
          openTextStep_of_keep ⟨rfl, rfl, rfl, rfl, fun _ => rfl, sound, window, Or.inl state, fun _ => ⟨rfl, rfl⟩⟩, rfl⟩
  · obtain ⟨whole, _, _, _, _, _, _, _, _, _, run, _, bound, _, _, _, _, _, _, _,
      newSound, timer, timeWait, _, _, _, _, _, _, mono⟩ :=
      take_text_total_spec iR iM eR eM lwB lwE c seg bytes position
        sound ringWf runs window edge fit skip kept
    exact ⟨whole, _, run, openTextStep_of_keep ⟨rfl, rfl, rfl, timer, mono, newSound, bound, Or.inl state, fun _ => ⟨timeWait, rfl⟩⟩, rfl⟩

#print axioms take_text_open_frame

end ConnText

end TcpLayerTopCloseArriveTextSpec
