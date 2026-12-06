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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Backed.Fin.TakeTextReachesBackedFinWithBytes
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Helpers
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Min64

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

/-! # TcpLayerTopCloseArriveTextSpec: take_text reaching a backed FIN -/

/-- The native early-run branch caps its text count at the stored FIN. The
capped count is a valid slice index and never exceeds the offered count. -/
theorem take_text_fin_cap_readback {A : Type} (c : conn.Conn B E) (count : Usize)
    (tail : Usize → Result A) :
    ∃ capped, (do
      let wide ← lift (UScalar.cast .U64 count)
      let room ← arrive.Conn.fin_room iR iM eR eM c
      let minimum ← seq.min64 wide room
      let capped ← lift (UScalar.cast .Usize minimum)
      tail capped) = tail capped ∧
      capped.val = min count.val (if c.recv.next.val ≤ c.recv_cold.early_fin.val then
        c.recv_cold.early_fin.val - c.recv.next.val else 18446744073709551615) := by
  obtain ⟨room, roomRun, roomValue⟩ := TcpLayerArrive.fin_room_spec iR iM eR eM c
  obtain ⟨minimum, minRun, minValue⟩ := TcpEffect.min64_exists (UScalar.cast .U64 count) room
  rw [cast_u64_usize] at minValue
  let capped := UScalar.cast .Usize minimum
  have capValue : capped.val = minimum.val := by
    dsimp only [capped]
    rw [UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    have bounded : count.val < 2 ^ UScalarTy.Usize.numBits := by simpa using count.hBounds
    have le : minimum.val ≤ count.val := by rw [minValue]; exact Nat.min_le_left _ _
    exact Nat.lt_of_le_of_lt le bounded
  refine ⟨capped, ?_, ?_⟩
  · simp only [lift, bind_ok, roomRun, minRun, capped]
  · rw [capValue, minValue, roomValue]

theorem take_text_reaches_backed_fin (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (position : U64) (lo : Nat)
    (ringWf : RingWf lwB c.recv_buffer)
    (runs : TcpLayerSackInv.RunsInv lwE c.early lo
      (min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (kept : TcpLayerArrive.KeptFin c) (edge : c.recv.edge.val ≤ seq.LIMIT.val)
    (fresh : c.recv.fin = false)
    (inOrder : position.val ≤ c.recv.next.val)
    (newText : c.recv.next.val - position.val < seg.text.val)
    (noNewFin : (seg.flags &&& arrive.FIN) = 0#u8)
    (fit : seg.at.val + seg.text.val ≤ bytes.length)
    (backed : ∃ run ∈ TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len,
      run.2 = c.recv_cold.early_fin.val ∧
      run.1 ≤ c.recv.next.val + min
        (min (min (seg.text.val - (c.recv.next.val - position.val)) (c.recv.edge.val - c.recv.next.val))
          ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))
        (c.recv_cold.early_fin.val - c.recv.next.val)) :
    ∃ (whole : Bool) (beforeFin afterFin final : conn.Conn B E),
      arrive.Conn.take_text iR iM eR eM c seg bytes position = ok (whole, final) ∧
      arrive.Conn.arrive_fin iR iM eR eM beforeFin = ok afterFin ∧
      beforeFin.recv.next = c.recv_cold.early_fin ∧
      beforeFin.state = c.state ∧ beforeFin.send = c.send ∧ beforeFin.now = c.now ∧
      final.recv.fin = true ∧ final.recv.next.val = c.recv_cold.early_fin.val + 1 := by
  obtain ⟨whole, beforeFin, afterFin, final, took, finish, atFin, state, sender, now,
    consumed, next, -⟩ := take_text_reaches_backed_fin_with_bytes iR iM eR eM lwB lwE c seg bytes position lo
      ringWf runs kept edge fresh inOrder newText noNewFin fit backed
  exact ⟨whole, beforeFin, afterFin, final, took, finish, atFin, state, sender, now, consumed, next⟩

/-- A non-FIN segment at RCV.NXT consumes a stored FIN when its capped
text reaches the start or interior of the FIN's backing run. -/
theorem take_text_with_backed_fin (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (lo : Nat)
    (ringWf : RingWf lwB c.recv_buffer)
    (runs : TcpLayerSackInv.RunsInv lwE c.early lo
      (min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (kept : TcpLayerArrive.KeptFin c) (edge : c.recv.edge.val ≤ seq.LIMIT.val)
    (fresh : c.recv.fin = false) (_early : c.early.len ≠ 0#usize)
    (nonempty : seg.text > 0#usize) (noNewFin : (seg.flags &&& arrive.FIN) = 0#u8)
    (fit : seg.at.val + seg.text.val ≤ bytes.length)
    (backed : ∃ run ∈ TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len,
      run.2 = c.recv_cold.early_fin.val ∧
      run.1 ≤ c.recv.next.val + min
        (min (min seg.text.val (c.recv.edge.val - c.recv.next.val))
          ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))
        (c.recv_cold.early_fin.val - c.recv.next.val)) :
    ∃ (whole : Bool) (beforeFin afterFin final : conn.Conn B E),
      arrive.Conn.take_text iR iM eR eM c seg bytes c.recv.next = ok (whole, final) ∧
      arrive.Conn.arrive_fin iR iM eR eM beforeFin = ok afterFin ∧
      beforeFin.recv.next = c.recv_cold.early_fin ∧
      beforeFin.state = c.state ∧ beforeFin.send = c.send ∧ beforeFin.now = c.now ∧
      final.recv.fin = true ∧ final.recv.next.val = c.recv_cold.early_fin.val + 1 := by
  refine take_text_reaches_backed_fin iR iM eR eM lwB lwE c seg bytes c.recv.next lo
    ringWf runs kept edge fresh (Nat.le_refl _) ?_ noNewFin fit ?_
  · have text : 0 < seg.text.val := nonempty
    simpa using text
  · simpa using backed

end ConnText

#print axioms take_text_fin_cap_readback

#print axioms take_text_reaches_backed_fin

#print axioms take_text_with_backed_fin

end TcpLayerTopCloseArriveTextSpec
