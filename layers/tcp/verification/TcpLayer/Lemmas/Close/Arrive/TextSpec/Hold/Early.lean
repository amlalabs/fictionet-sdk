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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Helpers
import TcpLayer.Lemmas.Close.Arrive.TextSpec.RingWrite
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Ops
import TcpLayer.Lemmas.Close.Arrive.TextSpec.WriteUncovered
import TcpLayer.Lemmas.Data.Arrive.Text.ArriveResetSyncRttSpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Ring.Room
import TcpLayer.Effect.Conn.ReceiveWindow
import TcpLayer.Effect.Conn.Room

/-! # TcpLayerTopCloseArriveTextSpec: the receive window, the connection's room and hold_early -/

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

theorem receive_window_total (c : conn.Conn B E) :
    ∃ w : U64, conn.Conn.receive_window iR iM eR eM c = ok w ∧ w.val = c.recv.edge.val - c.recv.next.val := by
  rewrite [conn.Conn.receive_window_eq]; exact seq_sub0_spec c.recv.edge c.recv.next

theorem conn_room_total (lwB : PoolProofs.Lawful iR iM) (c : conn.Conn B E)
    (hwfB : RingWf lwB c.recv_buffer) :
    ∃ rm : U64, conn.Conn.room iR iM eR eM c = ok rm ∧
      rm.val = (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val := by
  rewrite [conn.Conn.room_eq]
  obtain ⟨rm, hrm, hrmv⟩ := sub_ok (lwB.view c.recv_buffer.storage).len c.recv_buffer.len
    (by simpa [Slice.len_val] using hwfB.2.1)
  simp only [Slice.len_val] at hrmv
  refine ⟨UScalar.cast .U64 rm, by simp only [TcpEffect.room_lawful lwB, bind_ok, hrm], by rw [cast_u64_usize, hrmv]⟩

theorem hold_early_total_spec (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (at_ text : Usize) (bytes : Slice U8) (position : U64)
    (hcms : ColdMaskSound c) (hwfB : RingWf lwB c.recv_buffer)
    (hearly : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hnext_le : c.recv.next.val ≤ c.recv.edge.val) (hedge_lim : c.recv.edge.val ≤ seq.LIMIT.val)
    (hpos_gt : c.recv.next.val < position.val) (hat_fit : at_.val + text.val ≤ bytes.length) :
    ∃ (cm : U8) (buf' : ring.Ring B) (early' : assemble.Runs E) (rcold' : conn.RecvCold),
      arrive.Conn.hold_early iR iM eR eM c at_ text bytes position =
        ok { c with
          incarnation.ack_owed := true, incarnation.cold_mask := cm,
          recv_buffer := buf', early := early', incarnation.recv_cold := rcold' } ∧
      buf'.start = c.recv_buffer.start ∧ buf'.len = c.recv_buffer.len ∧
      (lwB.view buf'.storage).length = (lwB.view c.recv_buffer.storage).length ∧
      RingWf lwB buf' ∧
      (∀ k, k < c.recv_buffer.len.val → ringByteAt lwB buf' k = ringByteAt lwB c.recv_buffer k) ∧
      TcpLayerSackInv.RunsInv lwE early' c.recv.next.val
        (min c.recv.edge.val (c.recv.next.val + ((lwB.view buf'.storage).length - buf'.len.val))) ∧
      (lwE.view early'.rows).length = (lwE.view c.early.rows).length ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound { c with
        incarnation.ack_owed := true, incarnation.cold_mask := cm,
        recv_buffer := buf', early := early', incarnation.recv_cold := rcold' } ∧
      rcold'.consumed = c.recv_cold.consumed ∧ rcold'.urgent_signaled = c.recv_cold.urgent_signaled ∧
      rcold'.ts_recent_at = c.recv_cold.ts_recent_at := by
  unfold arrive.Conn.hold_early
  obtain ⟨off, hoff, hoffv⟩ := sub_ok position c.recv.next (by omega)
  obtain ⟨win, hwin, hwinv⟩ := receive_window_total iR iM eR eM { c with incarnation.ack_owed := true }
  obtain ⟨rm, hrm, hrmv⟩ := conn_room_total iR iM eR eM lwB { c with incarnation.ack_owed := true } hwfB
  change win.val = c.recv.edge.val - c.recv.next.val at hwinv
  change rm.val = (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val at hrmv
  obtain ⟨lim0, hlim0, hlim0v⟩ := TcpEffect.min64_exists win rm
  obtain ⟨frm, hfrm, -⟩ := TcpLayerArrive.fin_room_spec iR iM eR eM { c with incarnation.ack_owed := true }
  obtain ⟨lim, hlim, hlimv'⟩ := TcpEffect.min64_exists lim0 frm
  have hlimv : lim.val ≤ min win.val rm.val := by rw [hlimv', ← hlim0v]; exact Nat.min_le_left _ _
  rw [hoff, bind_ok, hwin, bind_ok, hrm, bind_ok, hlim0, bind_ok, hfrm, bind_ok, hlim, bind_ok]
  by_cases hge : off >= lim
  · have hcms' : ColdMaskSound { c with incarnation.ack_owed := true } := by
      constructor <;> [exact hcms.1; exact hcms.2]
    exact ⟨c.cold_mask, c.recv_buffer, c.early, c.recv_cold, by simp only [hge, ↓reduceIte],
      rfl, rfl, rfl, hwfB, fun _ _ => rfl, hearly, rfl, rfl, hcms', rfl, rfl, rfl⟩
  · have hlt_lim : off.val < lim.val := by have : ¬ (lim.val ≤ off.val) := hge; omega
    obtain ⟨rem, hrem, hremv⟩ := sub_ok lim off (by omega)
    obtain ⟨cnt, hcnt, hcntv⟩ := TcpEffect.min64_exists (UScalar.cast .U64 text) rem
    have htxt_u64 : (UScalar.cast .U64 text).val = text.val := cast_u64_usize text
    have hcap_lt : (lwB.view c.recv_buffer.storage).length < 2 ^ UScalarTy.Usize.numBits :=
      slice_len_lt_usize_bits _
    have hcnt_u : (UScalar.cast .Usize cnt).val = cnt.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by omega)
    have hoff_u : (UScalar.cast .Usize off).val = off.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by omega)
    have hlim_val : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
    have hmaxB := usize_max_ge_slice_len bytes
    obtain ⟨end_p, hend_p, hend_pv⟩ := add_ok position cnt (by rw [u64_max_eq]; omega)
    obtain ⟨at_end, hat_end, hat_endv⟩ := add_ok at_ (UScalar.cast .Usize cnt) (by omega)
    obtain ⟨sl, hsl, _, hsl_len⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
        { start := at_, «end» := at_end } bytes
        (by change at_.val ≤ at_end.val; omega) (by change at_end.val ≤ bytes.length; omega))
    dsimp only at hsl_len
    set hi := min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))
    have hpos_lo : c.recv.next.val ≤ position.val := by omega
    have hend_hi : end_p.val ≤ hi := by dsimp only [hi]; omega
    simp only [hge, ↓reduceIte, lift, bind_ok, hrem, hcnt]
    by_cases he0 : c.early.len = 0#usize
    · simp only [he0, ↓reduceIte, hend_p, bind_ok]
      obtain ⟨o, early1, hadd, hearly1, hcap1, hnone1, hidx_lt⟩ :=
        runs_add_at_total eR eM lwE c.early position end_p c.recv.next.val hi hearly hpos_lo hend_hi
      simp only [hadd, bind_ok, uncurry_apply_pair]
      cases o with
      | none =>
        have he1_eq : early1.len = c.early.len := hnone1 rfl
        have hcms' : ColdMaskSound { c with incarnation.ack_owed := true, early := early1 } := by
          constructor
          · intro htx; apply hcms.1; unfold coldTx at htx ⊢; rwa [he1_eq] at htx
          · intro hrx; exact hcms.2 (by unfold coldRx at hrx ⊢; exact hrx)
        exact ⟨c.cold_mask, c.recv_buffer, early1, c.recv_cold, rfl,
          rfl, rfl, rfl, hwfB, fun _ _ => rfl, hearly1, hcap1, rfl, hcms', rfl, rfl, rfl⟩
      | some idx =>
        have hidx_v : idx.val < (lwE.view early1.rows).length := Nat.lt_of_lt_of_le (hidx_lt idx rfl) hearly1.len_le
        obtain ⟨run, hrun, _⟩ := slice_index_total (lwE.view early1.rows) idx hidx_v
        let s1_pre : conn.Conn B E := { c with
          incarnation.ack_owed := true,
          early := early1,
          incarnation.recv_cold := { c.recv_cold with early_last := idx } }
        obtain ⟨sr, srl, hsr, _⟩ := record_sack_recent_total_spec iR iM eR eM s1_pre run.start run.«end»
        obtain ⟨buf1, hwa, hst1, hln1, hcp1, hwf1, hout1, _⟩ :=
          ring_write_at_total_spec iR iM lwB c.recv_buffer (UScalar.cast .Usize off) sl hwfB (by omega)
        let c_fin : conn.Conn B E := { s1_pre with
          recv_buffer := buf1, early := early1,
          incarnation.recv_cold := { s1_pre.recv_cold with sack_recent := sr, sack_recent_len := srl } }
        obtain ⟨cm, hcm, hdef, hsound⟩ := refresh_cold_mask_spec iR iM eR eM c_fin
        have hhi_eq : min c.recv.edge.val (c.recv.next.val + ((lwB.view buf1.storage).length - buf1.len.val)) = hi := by
          rw [hcp1, hln1]
        refine ⟨cm, buf1, early1, c_fin.recv_cold, ?_, hst1, hln1, hcp1, hwf1,
          fun k hk => hout1 k (by have := hwfB.2.1; omega) (Or.inl (by omega)),
          by rw [hhi_eq]; exact hearly1, hcap1, hdef, hsound, rfl, rfl, rfl⟩
        simp only [lwE.as_ref, bind_ok, hrun, hsr, lift, hat_end,
          core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice, hsl, hwa, hcm, c_fin, s1_pre]
    · simp only [he0, ↓reduceIte, hat_end, bind_ok,
        core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice, hsl]
      obtain ⟨buf1, hwu, hst1, hln1, hcp1, hwf1, hby1⟩ :=
        write_uncovered_total_spec iR iM eR eM lwB lwE { c with incarnation.ack_owed := true } position sl
          hwfB hearly.len_le (by exact hpos_lo)
          (by change position.val + sl.length ≤ c.recv.next.val +
              ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val); omega)
          (by omega)
      rw [hwu, bind_ok, hend_p, bind_ok]
      obtain ⟨o, early1, hadd1, hearly1, hcap1, hnone1, hidx1⟩ :=
        runs_add_at_total eR eM lwE c.early position end_p c.recv.next.val hi hearly hpos_lo hend_hi
      simp only [hadd1, bind_ok, uncurry_apply_pair]
      have he_pos : 0 < c.early.len.val := by
        have : c.early.len.val ≠ 0 := fun hv => he0 (UScalar.eq_of_val_eq hv); omega
      have hhi_eq : min c.recv.edge.val (c.recv.next.val + ((lwB.view buf1.storage).length - buf1.len.val)) = hi := by
        rw [hcp1, hln1]
      have hfinish : ∀ (early2 : assemble.Runs E) (added : Option Usize) (fin : U64),
          TcpLayerSackInv.RunsInv lwE early2 c.recv.next.val hi →
          (lwE.view early2.rows).length = (lwE.view c.early.rows).length →
          (∀ idx, added = some idx → idx.val < early2.len.val) →
          ∃ (cm : U8) (buf' : ring.Ring B) (early' : assemble.Runs E) (rcold' : conn.RecvCold),
            (match added with
             | none => ok { c with
                 incarnation.ack_owed := true, recv_buffer := buf1, early := early2,
                 incarnation.recv_cold.early_fin := fin }
             | some idx => do
                 let s1 ← eR.as_ref early2.rows
                 let run ← Slice.index_usize s1 idx
                 let self2 ← arrive.Conn.record_sack_recent iR iM eR eM
                   { c with
                     incarnation.ack_owed := true, recv_buffer := buf1, early := early2,
                     incarnation.recv_cold := { c.recv_cold with early_last := idx, early_fin := fin } }
                   run.start run.«end»
                 conn.Conn.refresh_cold_mask iR iM eR eM self2) =
            ok { c with
              incarnation.ack_owed := true, incarnation.cold_mask := cm,
              recv_buffer := buf', early := early', incarnation.recv_cold := rcold' } ∧
            buf'.start = c.recv_buffer.start ∧ buf'.len = c.recv_buffer.len ∧
            (lwB.view buf'.storage).length = (lwB.view c.recv_buffer.storage).length ∧
            RingWf lwB buf' ∧
            (∀ k, k < c.recv_buffer.len.val → ringByteAt lwB buf' k = ringByteAt lwB c.recv_buffer k) ∧
            TcpLayerSackInv.RunsInv lwE early' c.recv.next.val
              (min c.recv.edge.val (c.recv.next.val + ((lwB.view buf'.storage).length - buf'.len.val))) ∧
            (lwE.view early'.rows).length = (lwE.view c.early.rows).length ∧
            (cm.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
            ColdMaskSound { c with
              incarnation.ack_owed := true, incarnation.cold_mask := cm,
              recv_buffer := buf', early := early', incarnation.recv_cold := rcold' } ∧
            rcold'.consumed = c.recv_cold.consumed ∧ rcold'.urgent_signaled = c.recv_cold.urgent_signaled ∧
            rcold'.ts_recent_at = c.recv_cold.ts_recent_at := by
        intro early2 added fin hearly2 hcap2 hidx2
        cases added with
        | none =>
          have hcms' : ColdMaskSound { c with
              incarnation.ack_owed := true,
              recv_buffer := buf1, early := early2, incarnation.recv_cold.early_fin := fin } := by
            constructor
            · intro htx; apply hcms.1; unfold coldTx at htx ⊢
              have h1 : decide (0 < c.early.len.val) = true := decide_eq_true he_pos
              simp [h1]
            · intro hrx; exact hcms.2 (by unfold coldRx at hrx ⊢; exact hrx)
          exact ⟨c.cold_mask, buf1, early2, { c.recv_cold with early_fin := fin }, rfl,
            hst1, hln1, hcp1, hwf1, hby1, by rw [hhi_eq]; exact hearly2, hcap2, rfl, hcms', rfl, rfl, rfl⟩
        | some idx =>
          have hidx_v : idx.val < (lwE.view early2.rows).length := Nat.lt_of_lt_of_le (hidx2 idx rfl) hearly2.len_le
          obtain ⟨run, hrun, _⟩ := slice_index_total (lwE.view early2.rows) idx hidx_v
          let s2_pre : conn.Conn B E := { c with
            incarnation.ack_owed := true,
            recv_buffer := buf1, early := early2,
            incarnation.recv_cold := { c.recv_cold with early_last := idx, early_fin := fin } }
          obtain ⟨sr, srl, hsr, _⟩ := record_sack_recent_total_spec iR iM eR eM s2_pre run.start run.«end»
          let c_fin : conn.Conn B E := { s2_pre with
            incarnation.recv_cold := { s2_pre.recv_cold with sack_recent := sr, sack_recent_len := srl } }
          obtain ⟨cm, hcm, hdef, hsound⟩ := refresh_cold_mask_spec iR iM eR eM c_fin
          refine ⟨cm, buf1, early2, c_fin.recv_cold, ?_, hst1, hln1, hcp1, hwf1, hby1,
            by rw [hhi_eq]; exact hearly2, hcap2, hdef, hsound, rfl, rfl, rfl⟩
          simp only [lwE.as_ref, bind_ok, hrun, hsr, hcm, c_fin, s2_pre]
      cases o with
      | some idx =>
        simp only [bind_ok, uncurry_apply_pair]
        exact hfinish early1 (some idx) c.recv_cold.early_fin hearly1 hcap1
          (fun idx' h => hidx1 idx' h)
      | none =>
        have he1_eq : early1.len = c.early.len := hnone1 rfl
        let c1 := { c with incarnation.ack_owed := true, recv_buffer := buf1, early := early1 }
        obtain ⟨i4, removed, evicted, last, -, evictRun, evictFrame⟩ :=
          TcpLayerTopDataArriveText.evict_highest_kept_fin_spec (bR := iR) (bM := iM) lwE c1
            (by change 0 < early1.len.val; rw [he1_eq]; exact he_pos) hearly1.len_le
        change i4.val + 1 = early1.len.val at last
        have htrunc_inv : TcpLayerSackInv.RunsInv lwE { early1 with len := i4 } c.recv.next.val hi := by
          have hsok := TcpLayerSackInv.runsInv_to_sliceRunsOk hearly1
          apply TcpLayerSackInv.sliceRunsOk_to_runsInv
          exact ⟨by dsimp only; have := hsok.le_len; omega,
            fun j hj => hsok.bounds j (by dsimp only at hj; omega),
            fun j hj => hsok.apart j (by dsimp only at hj; omega)⟩
        obtain ⟨added1, r2, hadd2, hr2_inv, hr2_cap, _, hidx2⟩ :=
          runs_add_at_total eR eM lwE { early1 with len := i4 } position end_p c.recv.next.val hi htrunc_inv hpos_lo hend_hi
        have earlyAfter : evicted.early = { early1 with len := i4 } := by rw [evictFrame]
        simp only [c1, evictRun, bind_ok, earlyAfter, hadd2, uncurry_apply_pair]
        have result := hfinish r2 added1 evicted.recv_cold.early_fin hr2_inv (hr2_cap.trans hcap1) hidx2
        by_cases onFin : removed.«end» = c1.recv_cold.early_fin
        all_goals
          simp only [onFin, ↓reduceIte] at evictFrame
          cases added1 <;> simpa only [evictFrame, c1] using result

end ConnText

end TcpLayerTopCloseArriveTextSpec
