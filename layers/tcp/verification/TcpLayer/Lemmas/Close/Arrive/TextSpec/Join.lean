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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveFinSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Frames
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Helpers
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Ops
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

/-! # TcpLayerTopCloseArriveTextSpec: join_early_held total spec and readback -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveSyncSpec TcpLayerTopCloseArriveAckSpec
open TcpLayerTopCloseArriveUnaSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTextSpec

section ConnText
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Read the row after joining the held text, before any stored FIN is taken. -/
theorem join_early_held_before_fin_spec (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (lo : Nat) (hcms : ColdMaskSound c) (hwfB : RingWf lwB c.recv_buffer)
    (hearly : TcpLayerSackInv.RunsInv lwE c.early lo
      (min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hlo_le : lo ≤ c.recv.next.val) (hnext_le : c.recv.next.val ≤ c.recv.edge.val) :
    ∃ (cm : U8) (nxt' : U64) (buf' : ring.Ring B) (early' : assemble.Runs E),
      let beforeFin := { c with
        incarnation.ack_owed := true, incarnation.cold_mask := cm,
        incarnation.recv.next := nxt', recv_buffer := buf', early := early' }
      arrive.Conn.join_early_held iR iM eR eM c =
        (if nxt' = c.recv_cold.early_fin ∧ nxt' < c.recv.edge
          then arrive.Conn.arrive_fin iR iM eR eM beforeFin else ok beforeFin) ∧
      c.recv.next.val ≤ nxt'.val ∧
      nxt'.val ≤ min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) ∧
      buf'.storage = c.recv_buffer.storage ∧ buf'.start = c.recv_buffer.start ∧
      buf'.len.val = c.recv_buffer.len.val + (nxt'.val - c.recv.next.val) ∧
      RingWf lwB buf' ∧
      TcpLayerSackInv.RunsInv lwE early' nxt'.val
        (min c.recv.edge.val (nxt'.val + ((lwB.view buf'.storage).length - buf'.len.val))) ∧
      (lwE.view early'.rows).length = (lwE.view c.early.rows).length ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound { c with
        incarnation.ack_owed := true, incarnation.cold_mask := cm,
        incarnation.recv.next := nxt', recv_buffer := buf', early := early' } ∧
      assemble.Runs.reached eR eM c.early c.recv.next = ok (nxt', early') := by
  unfold arrive.Conn.join_early_held
  set hi := min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))
  obtain ⟨end_, early', hreach, hend_ge, hend_hi, hlen_le, hearly', hcap'⟩ :=
    runs_reached_total_spec eR eM lwE c.early c.recv.next lo hi hearly hlo_le (by dsimp only [hi]; omega)
  simp only [hreach, bind_ok, uncurry_apply_pair]
  by_cases hgt : end_ > c.recv.next
  · obtain ⟨delta, hdelta, hdeltav⟩ := sub_ok end_ c.recv.next hend_ge
    have hdelta_le_cap : delta.val ≤ (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val := by
      dsimp only [hi] at hend_hi; omega
    have hcap_lt : (lwB.view c.recv_buffer.storage).length < 2 ^ UScalarTy.Usize.numBits :=
      slice_len_lt_usize_bits _
    have hcast_d : (UScalar.cast .Usize delta).val = delta.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨buf', hext, hst, hstart, hlen', hwfB'⟩ :=
      ring_extend_total_spec iR iM lwB c.recv_buffer (UScalar.cast .Usize delta) hwfB (by omega)
    let c1 : conn.Conn B E := { c with
      incarnation.ack_owed := true,
      incarnation.recv.next := end_, recv_buffer := buf', early := early' }
    obtain ⟨cm, hcm, hdef, hsound⟩ := refresh_cold_mask_spec iR iM eR eM c1
    have hhi_eq : min c.recv.edge.val (end_.val + ((lwB.view buf'.storage).length - buf'.len.val)) = hi := by
      rw [hst, hlen']; dsimp only [hi]; omega
    refine ⟨cm, end_, buf', early', ?_, hend_ge, hend_hi, hst, hstart, by omega, hwfB',
      by rw [hhi_eq]; exact hearly', hcap', hdef, hsound, rfl⟩
    simp only [hgt, ↓reduceIte, hdelta, bind_ok, lift, hext, hcm, c1]
    rw [TcpLayerArrive.join_kept_cond c { c1 with incarnation.cold_mask := cm } end_ _ _ rfl rfl rfl]
  · have heq : end_.val = c.recv.next.val := by have : ¬ (c.recv.next.val < end_.val) := hgt; omega
    have hcms' : ColdMaskSound { c with incarnation.ack_owed := true, early := early' } := by
      constructor
      · intro htx
        apply hcms.1
        unfold coldTx at htx ⊢
        by_cases hpos : 0 < early'.len.val
        · have hpos0 : 0 < c.early.len.val := by omega
          simp [hpos0]
        · simp only [decide_eq_false hpos, Bool.or_false] at htx
          cases decide (0 < c.early.len.val) <;> simp_all
      · intro hrx; exact hcms.2 (by unfold coldRx at hrx ⊢; exact hrx)
    have heq' : c.recv.next = end_ := UScalar.eq_of_val_eq heq.symm
    refine ⟨c.cold_mask, c.recv.next, c.recv_buffer, early', ?_, Nat.le_refl _, by dsimp only [hi]; omega,
      rfl, rfl, by omega, hwfB, by simpa [heq] using hearly', hcap', rfl, hcms', by rw [heq']⟩
    simp only [hgt, ↓reduceIte, bind_ok]
    rw [TcpLayerArrive.join_kept_cond c _ end_ _ _ rfl rfl heq']

theorem join_early_held_total_spec (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (lo : Nat) (hcms : ColdMaskSound c) (hwfB : RingWf lwB c.recv_buffer)
    (hearly : TcpLayerSackInv.RunsInv lwE c.early lo
      (min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hlo_le : lo ≤ c.recv.next.val) (hnext_le : c.recv.next.val ≤ c.recv.edge.val)
    (hnk : ¬ TcpLayerArrive.KeptFin c) :
    ∃ (cm : U8) (nxt' : U64) (buf' : ring.Ring B) (early' : assemble.Runs E),
      arrive.Conn.join_early_held iR iM eR eM c =
        ok { c with
          incarnation.ack_owed := true, incarnation.cold_mask := cm,
          incarnation.recv.next := nxt', recv_buffer := buf', early := early' } ∧
      c.recv.next.val ≤ nxt'.val ∧
      nxt'.val ≤ min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) ∧
      buf'.storage = c.recv_buffer.storage ∧ buf'.start = c.recv_buffer.start ∧
      buf'.len.val = c.recv_buffer.len.val + (nxt'.val - c.recv.next.val) ∧
      RingWf lwB buf' ∧
      TcpLayerSackInv.RunsInv lwE early' nxt'.val
        (min c.recv.edge.val (nxt'.val + ((lwB.view buf'.storage).length - buf'.len.val))) ∧
      (lwE.view early'.rows).length = (lwE.view c.early.rows).length ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound { c with
        incarnation.ack_owed := true, incarnation.cold_mask := cm,
        incarnation.recv.next := nxt', recv_buffer := buf', early := early' } := by
  obtain ⟨mask, next, buffer, early, run, lower, upper, storage, start, len, ring, runs,
    capacity, deferred, sound, _⟩ :=
    join_early_held_before_fin_spec iR iM eR eM lwB lwE c lo hcms hwfB hearly hlo_le hnext_le
  let beforeFin := { c with
    incarnation.ack_owed := true, incarnation.cold_mask := mask,
    incarnation.recv.next := next, recv_buffer := buffer, early := early }
  change arrive.Conn.join_early_held iR iM eR eM c =
    (if beforeFin.recv.next = c.recv_cold.early_fin ∧ beforeFin.recv.next < c.recv.edge
      then arrive.Conn.arrive_fin iR iM eR eM beforeFin else ok beforeFin) at run
  rw [TcpLayerArrive.join_nokept_ite c beforeFin _ _ lower hnk] at run
  exact ⟨mask, next, buffer, early, run, lower, upper, storage, start, len, ring, runs,
    capacity, deferred, sound⟩

/-- The actual join either returns the assembled text or takes the stored FIN
at exactly the next sequence position inside the receive window. -/
theorem join_early_held_readback (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (lo : Nat) (sound : ColdMaskSound c) (ring : RingWf lwB c.recv_buffer)
    (runs : TcpLayerSackInv.RunsInv lwE c.early lo
      (min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (lower : lo ≤ c.recv.next.val) (window : c.recv.next.val ≤ c.recv.edge.val)
    (edge : c.recv.edge.val ≤ seq.LIMIT.val) :
    ∃ beforeFin final, arrive.Conn.join_early_held iR iM eR eM c = ok final ∧
      beforeFin.recv.edge = c.recv.edge ∧ beforeFin.recv.fin = c.recv.fin ∧
      beforeFin.recv.irs = c.recv.irs ∧
      beforeFin.recv.urgent = c.recv.urgent ∧ beforeFin.recv_cold = c.recv_cold ∧ beforeFin.state = c.state ∧
      beforeFin.send = c.send ∧ beforeFin.now = c.now ∧ beforeFin.reports = c.reports ∧ beforeFin.ack_owed = true ∧
      beforeFin.recv.unacknowledged = c.recv.unacknowledged ∧
      TextHostFrame c beforeFin ∧ TextTimerFrame c beforeFin ∧
      c.recv.next.val ≤ beforeFin.recv.next.val ∧ beforeFin.recv.next.val ≤ c.recv.edge.val ∧
      beforeFin.recv_buffer.len.val =
        c.recv_buffer.len.val + (beforeFin.recv.next.val - c.recv.next.val) ∧
      beforeFin.recv_buffer.storage = c.recv_buffer.storage ∧
      beforeFin.recv_buffer.start = c.recv_buffer.start ∧
      RingWf lwB beforeFin.recv_buffer ∧
      assemble.Runs.reached eR eM c.early c.recv.next = ok (beforeFin.recv.next, beforeFin.early) ∧
      (((beforeFin.recv.next = c.recv_cold.early_fin ∧ beforeFin.recv.next < c.recv.edge) ∧
          arrive.Conn.arrive_fin iR iM eR eM beforeFin = ok final ∧
          final.recv.next.val = beforeFin.recv.next.val + (if c.recv.fin then 0 else 1)) ∨
        (¬ (beforeFin.recv.next = c.recv_cold.early_fin ∧ beforeFin.recv.next < c.recv.edge) ∧
          final = beforeFin)) := by
  obtain ⟨mask, next, buffer, early, runsJoin, ge, le, storage, start, len, wf, _, _, deferred, _, scan, -⟩ :=
    join_early_held_before_fin_spec iR iM eR eM lwB lwE c lo sound ring runs lower window
  let beforeFin := { c with
    incarnation.ack_owed := true, incarnation.cold_mask := mask,
    incarnation.recv.next := next, recv_buffer := buffer, early := early }
  have hostFrame : TextHostFrame c beforeFin := ⟨rfl, rfl, rfl, rfl, deferred⟩
  have timerFrame : TextTimerFrame c beforeFin := ⟨rfl, rfl, rfl, rfl, rfl, Or.inr rfl⟩
  have nextLe : next.val ≤ c.recv.edge.val := (Nat.le_min.mp le).1
  change arrive.Conn.join_early_held iR iM eR eM c =
    (if next = c.recv_cold.early_fin ∧ next < c.recv.edge
      then arrive.Conn.arrive_fin iR iM eR eM beforeFin else ok beforeFin) at runsJoin
  by_cases reached : next = c.recv_cold.early_fin ∧ next < c.recv.edge
  · have nextEdge : next.val < c.recv.edge.val := reached.2
    have nextLimit : beforeFin.recv.next.val < seq.LIMIT.val := by
      change next.val < seq.LIMIT.val
      omega
    obtain ⟨final, finRun, _, _⟩ := arrive_fin_spec iR iM eR eM beforeFin nextLimit
    have finNext := (TcpLayerArrive.arrive_fin_next iR iM eR eM beforeFin final finRun).1
    refine ⟨beforeFin, final, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hostFrame, timerFrame,
      ge, nextLe, len, storage, start, wf, scan,
      Or.inl ⟨reached, finRun, finNext⟩⟩
    rw [runsJoin, ite_eq_left_of_eq_true _ _ (eq_true reached), finRun]
  · refine ⟨beforeFin, beforeFin, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hostFrame, timerFrame,
      ge, nextLe, len, storage, start, wf, scan,
      Or.inr ⟨reached, rfl⟩⟩
    rw [runsJoin, ite_eq_right_of_eq_false _ _ (eq_false reached)]

end ConnText

#print axioms join_early_held_before_fin_spec

#print axioms join_early_held_readback

end TcpLayerTopCloseArriveTextSpec
