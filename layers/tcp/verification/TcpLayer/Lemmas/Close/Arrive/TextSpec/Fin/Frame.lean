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
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveFinSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Data.Arrive.Text.ArriveResetSyncRttSpec
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

/-! # Phase 3 (close): total 2H Aeneas `*_spec` lemmas for `note_urgent`, `Ring.write`/`write_at`/`extend`, `write_uncovered`, `hold_early`, `join_early_held`, `text_taken`, `take_text`, and `arrive_text`

Covers `arrive.Conn.arrive_text` in `Established`, `FinWait1`, and `FinWait2`
(used by `ArriveOpenFin` when `FIN = true` segments carry payload or `URG`).
-/

/-! The parts, each its own module:

- `TcpLayerTopCloseArriveTextSpecFinFrame`: the receive frame and storage of an open FIN arrival and joining the held FIN
- `TcpLayerTopCloseArriveTextSpecHelpers`: machine-integer, slice and ring wrap and extend helpers
- `TcpLayerTopCloseArriveTextSpecRingWrite`: Ring.copy_at, Ring.write_at and Ring.write total specs
- `TcpLayerTopCloseArriveTextSpecTextOps`: note_urgent, record_sack_recent, text_taken and runs_reached total specs
- `TcpLayerTopCloseArriveTextSpecFrames`: TextHostFrame, TextTimerFrame and TakenTimers
- `TcpLayerTopCloseArriveTextSpecJoin`: join_early_held total spec and readback
- `TcpLayerTopCloseArriveTextSpecWriteUncovered`: write_uncovered total spec
- `TcpLayerTopCloseArriveTextSpecHoldEarly`: the receive window, the connection's room and hold_early
- `TcpLayerTopCloseArriveTextSpecBackedFin`: take_text reaching a backed FIN
- `TcpLayerTopCloseArriveTextSpecTakeText`: take_text total spec
- `TcpLayerTopCloseArriveTextSpecFinSplit`: take_text split at the FIN
- `TcpLayerTopCloseArriveTextSpecKeptFinSplit`: take_text split at a kept FIN
- `TcpLayerTopCloseArriveTextSpecTextSteps`: tail frames, OpenTailState, OpenTextStep and KeepTextStep
- `TcpLayerTopCloseArriveTextSpecInorderKept`: an in-order take_text with a kept FIN in an open frame
- `TcpLayerTopCloseArriveTextSpecPendingFin`: arrive_text in order keeps a pending FIN
- `TcpLayerTopCloseArriveTextSpecTakeOpen`: take_text in an open frame
- `TcpLayerTopCloseArriveTextSpecHoldFinMask`: the FIN hold mask
- `TcpLayerTopCloseArriveTextSpecBackedArrive`: arrive_text reaching a backed FIN
- `TcpLayerTopCloseArriveTextSpecOpenTotal`: arrive_text on an open row: total spec with timers and frame
- `TcpLayerTopCloseArriveTextSpecNonReceiving`: arrive_text on a non-receiving row
- `TcpLayerTopCloseArriveTextSpecOpenFrame`: arrive_text in an open frame and the ESTABLISHED timer mask
-/

/-! # TcpLayerTopCloseArriveTextSpec: the receive frame and storage of an open FIN arrival and joining the held FIN -/

open Aeneas Aeneas.Std Result

open fictionet_layer_tcp

open TcpProtoSpec

open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec



open TcpLayerAcceptable (ok_of_spec lift_seq_spec)

open TcpLayerTopDataRunsMem (inBoard)

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTextSpec

/-- Taking the first peer FIN clears held runs and preserves bytes already
placed in the receive ring. -/
theorem arrive_fin_open_receive_frame {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c final : conn.Conn B E}
    (state : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (fresh : c.recv.fin = false) (bounded : c.recv.next.val < seq.LIMIT.val)
    (run : arrive.Conn.arrive_fin bR bM eR eM c = ok final) :
    final.recv_buffer = c.recv_buffer ∧ final.early.len = 0#usize ∧
      final.recv.edge = c.recv.edge ∧ final.recv.irs = c.recv.irs := by
  obtain ⟨actual, called, _, completed⟩ :=
    TcpLayerTopCloseArriveSpec.arrive_fin_spec bR bM eR eM c bounded
  rw [run] at called
  obtain rfl := TcpLayerArrive.ok_inj called
  obtain ⟨_, _, _, _, _, established, wait1, wait2, -⟩ := completed fresh
  rcases state with est | closing | waiting
  · obtain ⟨off, on⟩ := established est
    cases idle : c.idle
    · rw [off idle]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · obtain ⟨_, _, row, -⟩ := on idle
      rw [row]
      exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨unsent, sent⟩ := wait1 closing
    cases fin : c.send.fin with
    | None =>
      obtain ⟨off, on⟩ := unsent (Or.inl fin)
      cases idle : c.idle
      · rw [off idle]
        exact ⟨rfl, rfl, rfl, rfl⟩
      · obtain ⟨_, _, row, -⟩ := on idle
        rw [row]
        exact ⟨rfl, rfl, rfl, rfl⟩
    | Queued =>
      obtain ⟨off, on⟩ := unsent (Or.inr fin)
      cases idle : c.idle
      · rw [off idle]
        exact ⟨rfl, rfl, rfl, rfl⟩
      · obtain ⟨_, _, row, -⟩ := on idle
        rw [row]
        exact ⟨rfl, rfl, rfl, rfl⟩
    | Sent position =>
      obtain ⟨acked, pending⟩ := sent position fin
      by_cases done : c.send.una.val > position.val
      · obtain ⟨_, row, -⟩ := acked done
        rw [row]
        exact ⟨rfl, rfl, rfl, rfl⟩
      · obtain ⟨off, on⟩ := pending done
        cases idle : c.idle
        · rw [off idle]
          exact ⟨rfl, rfl, rfl, rfl⟩
        · obtain ⟨_, _, row, -⟩ := on idle
          rw [row]
          exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨_, row, -⟩ := wait2 waiting
    rw [row]
    exact ⟨rfl, rfl, rfl, rfl⟩

theorem arrive_fin_open_receive_storage {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c final : conn.Conn B E}
    (state : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (fresh : c.recv.fin = false) (bounded : c.recv.next.val < seq.LIMIT.val)
    (run : arrive.Conn.arrive_fin bR bM eR eM c = ok final) :
    final.recv_buffer = c.recv_buffer ∧ final.early.len = 0#usize := by
  have frame := arrive_fin_open_receive_frame state fresh bounded run
  exact ⟨frame.1, frame.2.1⟩

/-- When the native scan reaches the stored FIN inside the window, the join
takes that FIN after assembling the contiguous held run. -/
theorem arrive_join_held_fin_at_reached {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (lo hi : Nat)
    (ringWf : RingWf lwB c.recv_buffer) (runs : TcpLayerSackInv.RunsInv lwE c.early lo hi)
    (nextLe : c.recv.next.val ≤ hi)
    (room : hi - c.recv.next.val ≤ (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    {held : assemble.Runs E}
    (reached : assemble.Runs.reached eR eM c.early c.recv.next = ok (c.recv_cold.early_fin, held))
    (inside : c.recv_cold.early_fin < c.recv.edge)
    (bounded : c.recv.edge.val ≤ seq.LIMIT.val) (fresh : c.recv.fin = false) :
    ∃ beforeFin final, arrive.Conn.join_early_held bR bM eR eM c = ok final ∧
      arrive.Conn.arrive_fin bR bM eR eM beforeFin = ok final ∧
      beforeFin.recv.next = c.recv_cold.early_fin ∧
      beforeFin.recv_buffer.len.val =
        c.recv_buffer.len.val + (c.recv_cold.early_fin.val - c.recv.next.val) ∧
      beforeFin.recv.edge = c.recv.edge ∧ beforeFin.recv.fin = false ∧
      beforeFin.state = c.state ∧ beforeFin.send = c.send ∧ beforeFin.now = c.now ∧
      final.recv.next.val = c.recv_cold.early_fin.val + 1 ∧ final.recv.fin = true ∧
      final.recv.edge = c.recv.edge ∧ final.ack_owed = true ∧
      RingWf lwB beforeFin.recv_buffer ∧
      beforeFin.recv_buffer.storage = c.recv_buffer.storage ∧
      beforeFin.recv_buffer.start = c.recv_buffer.start ∧
      (∀ q, c.recv.next.val ≤ q → q < beforeFin.recv.next.val →
        inBoard (TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len) q) ∧
      beforeFin.recv.irs = c.recv.irs ∧ beforeFin.congestion = c.congestion ∧
      beforeFin = { c with
        incarnation.ack_owed := true
        incarnation.cold_mask := beforeFin.cold_mask
        incarnation.recv := { c.recv with next := beforeFin.recv.next },
        recv_buffer := beforeFin.recv_buffer, early := beforeFin.early } ∧
      (lwE.view beforeFin.early.rows).length = (lwE.view c.early.rows).length := by
  obtain ⟨beforeFin, joined, same, wf, storage, start, _, rowsLen, _, _, len, _, scan⟩ :=
    TcpLayerTopDataArriveText.arrive_join_early_held_spec lwB lwE c lo hi ringWf runs nextLe room
  have nextFin : beforeFin.recv.next = c.recv_cold.early_fin :=
    (Prod.mk.inj (TcpLayerArrive.ok_inj (scan.symm.trans reached))).1
  rw [nextFin] at len
  have edge' : beforeFin.recv.edge = c.recv.edge := by rw [same]
  have fresh' : beforeFin.recv.fin = false := by rw [same]; exact fresh
  have nativeState : beforeFin.state = c.state := by rw [same]
  have nativeSend : beforeFin.send = c.send := by rw [same]
  have nativeNow : beforeFin.now = c.now := by rw [same]
  have inside' : beforeFin.recv.next < c.recv.edge := by rw [nextFin]; exact inside
  have bound : beforeFin.recv.next.val < seq.LIMIT.val := by
    have h : beforeFin.recv.next.val < c.recv.edge.val := inside'
    omega
  obtain ⟨final, finRun, _, _⟩ :=
    TcpLayerTopCloseArriveSpec.arrive_fin_spec bR bM eR eM beforeFin bound
  have guard : beforeFin.recv.next = c.recv_cold.early_fin ∧ beforeFin.recv.next < c.recv.edge :=
    ⟨nextFin, inside'⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true guard), finRun] at joined
  have afterNext := (TcpLayerArrive.arrive_fin_next bR bM eR eM beforeFin final finRun).1
  rw [fresh', nextFin] at afterNext
  change final.recv.next.val = c.recv_cold.early_fin.val + 1 at afterNext
  obtain ⟨done, edgeFinal⟩ := TcpLayerArrive.arrive_fin_fin_edge bR bM eR eM beforeFin final finRun
  obtain ⟨reachedNext, reachedEarly, scanned, -, -, -, -, covers, -, -⟩ :=
    TcpLayerTopDataRunsMem.assemble_runs_reached_mem_spec lwE c.early c.recv.next lo hi runs nextLe
  have reachedFin : reachedNext = c.recv_cold.early_fin :=
    (Prod.mk.inj (TcpLayerArrive.ok_inj (scanned.symm.trans reached))).1
  rw [reachedFin, ← nextFin] at covers
  exact ⟨beforeFin, final, joined, finRun, nextFin, len, edge', fresh', nativeState, nativeSend,
    nativeNow, afterNext, done, edgeFinal.trans edge',
    TcpLayerArrive.arrive_fin_ack_owed bR bM eR eM beforeFin final finRun, wf, storage, start, covers,
    by rw [same], by rw [same], same, rowsLen⟩

#print axioms arrive_join_held_fin_at_reached

end TcpLayerTopCloseArriveTextSpec
