import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveOpenGeneralWithSyncSpec
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Lists.RecvOctetsHeldSubsetQueued
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.SackRecovery
open TcpLayerTopInv TcpLayerTopDataRunsMem TcpLayerTopDataArriveRfcCore TcpLayerTopDataProcPos
open TcpLayerArrive (ofNat32 le32_nat)
open TcpLayerSackInv (boardOf RunsInv)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoTextSpec

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The positions the receive state holds are the ones the row's runs cover
(`rcv_sync` for one direction, `recv_early_bytes` with the held octets for
the other). -/
theorem queued_iff_board (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (row : conn.Conn B E) (a : Agreed) (p : List Event) (rs : ReceiveState)
    (hrs : receiveState a p = some rs)
    (hqu : ∀ y ∈ rs.queued,
      ∃ r ∈ boardOf (lwE.view row.early.rows) row.early.len,
        ∃ q, r.1 ≤ q ∧ q < r.2 ∧ y = UInt32.ofNat q)
    (hearly : RecvEarlyAt lwB lwE row a p) :
    ∀ y, y ∈ rs.queued ↔
      y ∈ boardSeqs (boardOf (lwE.view row.early.rows) row.early.len) := by
  intro y
  constructor
  · intro hy
    obtain ⟨r, hr, q, h1, h2, rfl⟩ := hqu y hy
    exact mem_boardSeqs_of hr h1 h2
  · intro hy
    obtain ⟨r, hr, q, h1, h2, rfl⟩ := exists_of_mem_boardSeqs hy
    obtain ⟨hlk, -⟩ := hearly r hr q h1 h2
    obtain ⟨e, he, he1⟩ := lookup_some_exists hlk
    have hc := recvOctets_held_subset_queued a p rs hrs e he
    rw [he1, List.contains_eq_mem, decide_eq_true_eq] at hc
    exact hc

/-- The accepted-segment continuation from the ACK result to the text input
keeps the receive ring, early runs and FIN position, and keeps the cold mask sound. -/
theorem accepted_text_input_frame {ackRow heard stamped textRow : conn.Conn B E}
    {seg : arrive.Seg} {ce : Bool} (bound : ackRow.recv.next.val < seq.LIMIT.val)
    (sound : ColdMaskSound ackRow)
    (heardRun : alive.Conn.heard iR iM eR eM ackRow ackRow.now = ok heard)
    (stampRun : heard.agreed.stamps = .On →
      arrive.Conn.note_timestamp iR iM eR eM heard seg = ok stamped)
    (stampOff : heard.agreed.stamps = .Off → stamped = heard)
    (markRun : ce = true → stamped.agreed.ecn = .On →
      conn.Conn.refresh_cold_mask iR iM eR eM
        { stamped with incarnation.ecn := { stamped.ecn with ece_owed := true } } = ok textRow)
    (markOff : (ce = true → stamped.agreed.ecn = .Off) →
      textRow = { stamped with incarnation.ecn :=
        if (match stamped.agreed.ecn with | .Off => false | .On => true) &&
          ((seg.flags &&& arrive.CWR) != 0#u8)
        then { stamped.ecn with ece_owed := false } else stamped.ecn }) :
    textRow.state = ackRow.state ∧ textRow.recv = ackRow.recv ∧
    textRow.recv_buffer = ackRow.recv_buffer ∧ textRow.early = ackRow.early ∧
    textRow.recv_cold.early_fin = ackRow.recv_cold.early_fin ∧ ColdMaskSound textRow := by
  let Frame (row : conn.Conn B E) :=
    row.state = ackRow.state ∧ row.recv = ackRow.recv ∧
    row.recv_buffer = ackRow.recv_buffer ∧ row.early = ackRow.early ∧
    row.recv_cold.early_fin = ackRow.recv_cold.early_fin ∧ ColdMaskSound row
  have heardFrame : Frame heard := by
    obtain ⟨row, run, off, on⟩ :=
      TcpLayerTopCloseArriveSyncSpec.heard_spec iR iM eR eM ackRow ackRow.now
    rw [heardRun] at run
    obtain rfl := TcpLayerArrive.ok_inj run
    cases idle : ackRow.idle
    · rw [off idle]
      exact ⟨rfl, rfl, rfl, rfl, rfl, sound⟩
    · obtain ⟨_, shape, _⟩ := on idle
      rw [shape]
      exact ⟨rfl, rfl, rfl, rfl, rfl, sound⟩
  have stampFrame : Frame stamped := by
    cases stamp : heard.agreed.stamps
    · rw [stampOff stamp]
      exact heardFrame
    · obtain ⟨row, run, shape⟩ :=
        TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec iR iM eR eM heard seg
          (by change heard.recv.next.val < seq.LIMIT.val; rw [heardFrame.2.1]; exact bound)
      rw [stampRun stamp] at run
      obtain rfl := TcpLayerArrive.ok_inj run
      cases option : seg.stamps with
      | none =>
        rw [option] at shape
        rw [shape]
        exact heardFrame
      | some pair =>
        obtain ⟨value, echo⟩ := pair
        rw [option] at shape
        obtain ⟨_, _, shape⟩ := shape
        rw [shape]
        split <;> exact heardFrame
  obtain ⟨state, recv, buffer, early, fin, stampSound⟩ := stampFrame
  by_cases mark : ce = true ∧ stamped.agreed.ecn = .On
  · obtain ⟨cm, run, _, snd⟩ :=
      TcpLayerTopCloseArriveSpec.refresh_cold_mask_spec iR iM eR eM
        { stamped with incarnation.ecn := { stamped.ecn with ece_owed := true } }
    rw [markRun mark.1 mark.2] at run
    obtain rfl := TcpLayerArrive.ok_inj run
    exact ⟨state, recv, buffer, early, fin, snd⟩
  · have noMark (marked : ce = true) : stamped.agreed.ecn = .Off := by
      cases tag : stamped.agreed.ecn
      · rfl
      · exact False.elim (mark ⟨marked, tag⟩)
    rw [markOff noMark]
    refine ⟨state, recv, buffer, early, fin, ?_⟩
    by_cases clear : ((match stamped.agreed.ecn with
        | .Off => false
        | .On => true) && ((seg.flags &&& arrive.CWR) != 0#u8)) = true
    · rw [ite_eq_left clear]
      exact TcpLayerTopCloseArriveSyncSpec.cold_mask_clear_ece stampSound
    · rw [ite_eq_right clear]
      exact stampSound

#print axioms accepted_text_input_frame

#print axioms queued_iff_board
end TcpLayerTopDataGeneralGoTextSpec
