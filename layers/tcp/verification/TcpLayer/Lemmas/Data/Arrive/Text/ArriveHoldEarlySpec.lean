import FictionetLayerTcp.Groups.arrive_Conn_evict_highest_run
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.Arrive.Text.ArriveResetSyncRttSpec
import TcpLayer.Lemmas.Data.Ring.RingCopyIntoFreeSpec
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.Data.Runs.RunsInvDropLen
import TcpLayer.Lemmas.Data.User.UserSendDataSpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Arrive.HoldEarly

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataUser TcpLayerTopDataRuns
open TcpLayerTopDataArriveCore

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveText

open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok cast_usize_u64)
open TcpLayerAcceptable (ok_of_spec sub0_spec lift_seq_spec)
open TcpLayerSackInv (RunsInv SliceRunsOk runsInv_to_sliceRunsOk sliceRunsOk_to_runsInv)

theorem arrive_hold_early_min_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (at_ text : Usize) (bytes : Slice U8) (position : U64) (lo hi : Nat)
    (hwf_buf : RingWf lwB c.recv_buffer)
    (hinv_early : RunsInv lwE c.early lo hi)
    (hpos_ge : c.recv.next.val ≤ position.val)
    (hlo : lo ≤ position.val)
    (hseg : at_.val + text.val ≤ bytes.length)
    (hhi_fit : min c.recv.edge.val
      (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) ≤ hi)
    (hhi_u64 : hi ≤ U64.max) :
    ∃ c', arrive.Conn.hold_early bR bM eR eM c at_ text bytes position = ok c' ∧
      c' = { c with
        incarnation.ack_owed := true
        incarnation.cold_mask := c'.cold_mask
        incarnation.recv_cold := c'.recv_cold
        recv_buffer := c'.recv_buffer, early := c'.early } ∧
      RingWf lwB c'.recv_buffer ∧
      (lwB.view c'.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length ∧
      c'.recv_buffer.start = c.recv_buffer.start ∧
      c'.recv_buffer.len = c.recv_buffer.len ∧
      ringBytes lwB c'.recv_buffer = ringBytes lwB c.recv_buffer ∧
      RunsInv lwE c'.early lo hi ∧
      (lwE.view c'.early.rows).length = (lwE.view c.early.rows).length ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      (((c.cold_mask &&& conn.COLD_RX) = 0#u8 → c.sacked.len = 0#usize) →
        ((c'.cold_mask &&& conn.COLD_RX) = 0#u8 → c'.sacked.len = 0#usize)) := by
  have hcm_sync : ∀ {x : conn.Conn B E}, ColdMaskSound x →
      (x.cold_mask &&& conn.COLD_RX) = 0#u8 → x.sacked.len = 0#usize := by
    intro x hcm hz
    by_cases h0 : x.sacked.len.val = 0
    · exact UScalar.eq_of_val_eq h0
    · exfalso
      have hpos : 0 < x.sacked.len.val := Nat.pos_of_ne_zero h0
      have hrx : coldRx x = true := by unfold coldRx; simp [hpos]
      have hval0 : (x.cold_mask.val &&& conn.COLD_RX.val) = 0 := by
        have h0u8 : (0#u8).val = 0 := rfl
        have := congrArg UScalar.val hz; simpa only [UScalar.val_and, h0u8] using this
      exact hcm.2 hrx hval0
  obtain ⟨offset, hoff, hoffv, -⟩ := ok_of_spec
    (UScalar.sub_spec (x := position) (y := c.recv.next) hpos_ge)
  obtain ⟨win, hwin, hwinv⟩ := receive_window_spec bR bM eR eM { c with incarnation.ack_owed := true }
  obtain ⟨rm, hrm, hrmv⟩ := conn_room_spec eR eM lwB { c with incarnation.ack_owed := true } hwf_buf
  obtain ⟨fr, hfr, -⟩ := fin_room_spec bR bM eR eM { c with incarnation.ack_owed := true }
  let lim0 := TcpEffect.lesser win rm
  let lim := TcpEffect.holdEarlyLimit win rm fr
  have hlim0v : lim0.val = min win.val rm.val := TcpEffect.lesser_val win rm
  have hlimv' : lim.val = min lim0.val fr.val := TcpEffect.lesser_val lim0 fr
  have hlimv : lim.val ≤ min win.val rm.val := by
    rw [hlimv', ← hlim0v]; exact Nat.min_le_left _ _
  have hbounds : TcpEffect.HoldEarlyBounds bR bM eR eM c position offset win rm fr :=
    ⟨hoff, hwin, hrm, hfr⟩
  by_cases hge : offset >= lim
  · exact ⟨{ c with incarnation.ack_owed := true },
      (TcpEffect.hold_early_effect bR bM eR eM c at_ text bytes position _).mpr
        (.at_limit hbounds hge),
      rfl, hwf_buf, rfl, rfl, rfl, rfl, hinv_early, rfl, rfl, fun h => h⟩
  · have hlt : offset.val < lim.val := by
      have : ¬ lim.val ≤ offset.val := hge; omega
    obtain ⟨i1, hi1, hi1v, -⟩ := ok_of_spec
      (UScalar.sub_spec (x := lim) (y := offset) (by omega))
    let cnt := TcpEffect.holdEarlyCount text i1
    have hcntv : cnt.val = min (UScalar.cast .U64 text).val i1.val :=
      TcpEffect.lesser_val (UScalar.cast .U64 text) i1
    have htext64 : (UScalar.cast .U64 text).val = text.val := cast_usize_u64 text
    have hlim_le_rm : lim.val ≤ (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val := by
      exact le_trans hlimv (by rw [hrmv]; exact Nat.min_le_right _ _)
    have hlim_le_win : lim.val ≤ c.recv.edge.val - c.recv.next.val := by
      exact le_trans hlimv (by rw [hwinv]; exact Nat.min_le_left _ _)
    have hpos_cnt_le : position.val + cnt.val ≤ hi := by
      have : cnt.val ≤ i1.val := by rw [hcntv]; exact Nat.min_le_right _ _
      omega
    have hnb : Usize.numBits = UScalarTy.Usize.numBits := by simp [Usize.numBits, UScalarTy.numBits]
    have hcnt_le_text : cnt.val ≤ text.val := by rw [hcntv, htext64]; exact Nat.min_le_left _ _
    have hcnt_us : cnt.val ≤ Usize.max := by have := text.hBounds; rw [Usize.max_def, hnb]; omega
    have hcnt_cast : (UScalar.cast .Usize cnt).val = cnt.val := cast_u64_usize cnt hcnt_us
    have hoff_us : offset.val ≤ Usize.max := by have := hwf_buf.1; omega
    have hoff_cast : (UScalar.cast .Usize offset).val = offset.val := cast_u64_usize offset hoff_us
    have hbytes_le : bytes.length ≤ Usize.max := by
      have := (Slice.len bytes).hBounds
      rw [Slice.len_val] at this; rw [Usize.max_def, hnb]; omega
    obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec
      (UScalar.add_spec (x := position) (y := cnt) (by rw [u64_max_eq]; omega))
    obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec
      (UScalar.add_spec (x := at_) (y := UScalar.cast .Usize cnt) (by rw [usize_max_eq]; omega))
    obtain ⟨s, hs, hsv, hsl⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
        { start := at_, «end» := i4 } bytes
        (by change at_.val ≤ i4.val; rw [hi4v]; exact Nat.le_add_right _ _)
        (by dsimp only; omega))
    dsimp only at hsv hsl
    by_cases hz : c.early.len = 0#usize
    · obtain ⟨o, r, hadd, hinv_r, hcap_r, hidx_r, -⟩ :=
        runs_add_at_idx_spec lwE c.early position i2 lo hi hinv_early hlo (by omega)
      cases o with
      | none =>
        exact ⟨{ c with incarnation.ack_owed := true, early := r },
          (TcpEffect.hold_early_effect bR bM eR eM c at_ text bytes position _).mpr
            (.empty_full hbounds hlt hi1 hz hi2 hadd),
          rfl, hwf_buf, rfl, rfl, rfl, rfl, hinv_r, hcap_r, rfl, fun h => h⟩
      | some idx =>
        have hidx_len : idx.val < (lwE.view r.rows).length := Nat.lt_of_lt_of_le (hidx_r idx rfl) hinv_r.len_le
        obtain ⟨run, hrun, -⟩ := ok_of_spec (Slice.index_usize_spec (lwE.view r.rows) idx hidx_len)
        set c0 := { c with
          incarnation.ack_owed := true
          early := r
          incarnation.recv_cold := { c.recv_cold with early_last := idx } }
        obtain ⟨c1, hc1, hc1eq⟩ := arrive_record_sack_recent_spec bR bM eR eM c0 run.start run.«end»
        have hc1_buf : c1.recv_buffer = c.recv_buffer := by rw [hc1eq]
        obtain ⟨r1, hr1, hr1_wf, hr1_cap, hr1_st, hr1_len, hr1_rb, -, -⟩ :=
          ring_write_at_spec lwB c1.recv_buffer (UScalar.cast .Usize offset) s (by rw [hc1_buf]; exact hwf_buf)
            (by rw [hc1_buf]; omega)
        set c2 := { c1 with recv_buffer := r1 }
        obtain ⟨c', hc', hc'eq, hdef⟩ := refresh_cold_mask_spec bR bM eR eM c2
        have hcm' := refresh_cold_mask_sound bR bM eR eM c2 c' hc'
        have hsl' : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes
            { start := at_, «end» := i4 } = ok s := hs
        refine ⟨c',
          (TcpEffect.hold_early_effect bR bM eR eM c at_ text bytes position _).mpr
            (.empty_added hbounds hlt hi1 hz hi2 hadd (lwE.as_ref r.rows) hrun hc1 hi4 hsl' hr1 hc'),
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => hcm_sync hcm'⟩
        · rw [hc'eq]; dsimp only [c2]; rw [hc1eq]
        · rw [hc'eq]; exact hr1_wf
        · rw [hc'eq]; rw [hr1_cap, hc1_buf]
        · rw [hc'eq]; rw [hr1_st, hc1_buf]
        · rw [hc'eq]; rw [hr1_len, hc1_buf]
        · rw [hc'eq]; rw [hr1_rb, hc1_buf]
        · rw [hc'eq]; dsimp only [c2]; show RunsInv lwE c1.early lo hi; rw [hc1eq]; exact hinv_r
        · rw [hc'eq]; dsimp only [c2]; show (lwE.view c1.early.rows).length = _; rw [hc1eq]; exact hcap_r
        · show (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = _; rw [hdef]; dsimp only [c2]; rw [hc1eq]
    · have hlen_pos : 0 < c.early.len.val := by
        have h0v : (0#usize).val = 0 := rfl
        by_contra h0; apply hz; apply UScalar.eq_of_val_eq; omega
      obtain ⟨c1, hc1, hc1eq, hwf1, hcap1, hst1, hlen1, hrb1⟩ :=
        arrive_write_uncovered_spec lwB lwE { c with incarnation.ack_owed := true } position s lo hi
          hwf_buf hinv_early hpos_ge (by
            change (position.val - c.recv.next.val) + s.length ≤
              (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val
            omega) (by omega)
      have hc1_early : c1.early = c.early := by rw [hc1eq]
      obtain ⟨o, r, hadd, hinv_r, hcap_r, hidx_r, hnone_r⟩ :=
        runs_add_at_idx_spec lwE c1.early position i2 lo hi
          (by rw [hc1_early]; exact hinv_early) hlo (by omega)
      have hsl' : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes
          { start := at_, «end» := i4 } = ok s := hs
      have hfin_evict : ∀ (b : conn.Conn B E) (r1 : assemble.Runs E) (added : Option Usize),
          TcpEffect.HoldEarlyInsert bR bM eR eM c1 position i2 b added r1 →
          b = { c1 with early := b.early, incarnation.recv_cold := b.recv_cold } →
          RunsInv lwE r1 lo hi →
          (lwE.view r1.rows).length = (lwE.view c.early.rows).length →
          (∀ idx, added = some idx → idx.val < r1.len.val) →
          ∃ c',
            arrive.Conn.hold_early bR bM eR eM c at_ text bytes position = ok c' ∧
            c' = { c with
              incarnation.ack_owed := true
              incarnation.cold_mask := c'.cold_mask
              incarnation.recv_cold := c'.recv_cold
              recv_buffer := c'.recv_buffer, early := c'.early } ∧
            RingWf lwB c'.recv_buffer ∧
            (lwB.view c'.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length ∧
            c'.recv_buffer.start = c.recv_buffer.start ∧
            c'.recv_buffer.len = c.recv_buffer.len ∧
            ringBytes lwB c'.recv_buffer = ringBytes lwB c.recv_buffer ∧
            RunsInv lwE c'.early lo hi ∧
            (lwE.view c'.early.rows).length = (lwE.view c.early.rows).length ∧
            (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
              (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
            (((c.cold_mask &&& conn.COLD_RX) = 0#u8 → c.sacked.len = 0#usize) →
              ((c'.cold_mask &&& conn.COLD_RX) = 0#u8 → c'.sacked.len = 0#usize)) := by
        intro b r1 added hinsert hb hinv_r1 hcap_r1 hidx_r1
        have hbuf_b : b.recv_buffer = c1.recv_buffer := by rw [hb]
        have hcm_b : b.cold_mask = c1.cold_mask := by rw [hb]
        have hsk_b : b.sacked = c1.sacked := by rw [hb]
        cases added with
        | none =>
          refine ⟨{ b with early := r1 },
            (TcpEffect.hold_early_effect bR bM eR eM c at_ text bytes position _).mpr
              (.nonempty_full hbounds hlt hi1 hz hi4 hsl' hc1 hi2 hinsert),
            ?_,
            by rw [hbuf_b]; exact hwf1, by rw [hbuf_b]; exact hcap1, by rw [hbuf_b]; exact hst1,
            by rw [hbuf_b]; exact hlen1, by rw [hbuf_b]; exact hrb1, hinv_r1, hcap_r1,
            by show (b.cold_mask.val &&& _) = _; rw [hcm_b, hc1eq], fun hs hzz => ?_⟩
          · rw [hb, hc1eq]
          · change (b.cold_mask &&& conn.COLD_RX) = 0#u8 at hzz
            show b.sacked.len = 0#usize
            rw [hcm_b, hc1eq] at hzz; rw [hsk_b, hc1eq]; exact hs hzz
        | some idx =>
          have hidx_len : idx.val < (lwE.view r1.rows).length := Nat.lt_of_lt_of_le (hidx_r1 idx rfl) hinv_r1.len_le
          obtain ⟨run, hrun, -⟩ := ok_of_spec (Slice.index_usize_spec (lwE.view r1.rows) idx hidx_len)
          set c2 := TcpEffect.holdEarlyRecordRow b r1 idx
          obtain ⟨c3, hc3, hc3eq⟩ := arrive_record_sack_recent_spec bR bM eR eM c2 run.start run.«end»
          obtain ⟨c', hc', hc'eq, hdef⟩ := refresh_cold_mask_spec bR bM eR eM c3
          have hcm' := refresh_cold_mask_sound bR bM eR eM c3 c' hc'
          refine ⟨c',
            (TcpEffect.hold_early_effect bR bM eR eM c at_ text bytes position _).mpr
              (.nonempty_added hbounds hlt hi1 hz hi4 hsl' hc1 hi2 hinsert
                (lwE.as_ref r1.rows) hrun hc3 hc'),
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => hcm_sync hcm'⟩
          · rw [hc'eq, hc3eq]; dsimp only [c2, TcpEffect.holdEarlyRecordRow]; rw [hb, hc1eq]
          · rw [hc'eq, hc3eq]; dsimp only [c2, TcpEffect.holdEarlyRecordRow]; rw [hbuf_b]; exact hwf1
          · rw [hc'eq, hc3eq]; dsimp only [c2, TcpEffect.holdEarlyRecordRow]; rw [hbuf_b]; exact hcap1
          · rw [hc'eq, hc3eq]; dsimp only [c2, TcpEffect.holdEarlyRecordRow]; rw [hbuf_b]; exact hst1
          · rw [hc'eq, hc3eq]; dsimp only [c2, TcpEffect.holdEarlyRecordRow]; rw [hbuf_b]; exact hlen1
          · rw [hc'eq, hc3eq]; dsimp only [c2, TcpEffect.holdEarlyRecordRow]; rw [hbuf_b]; exact hrb1
          · rw [hc'eq, hc3eq]; exact hinv_r1
          · rw [hc'eq, hc3eq]; exact hcap_r1
          · show (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = _
            rw [hdef, hc3eq]
            change b.cold_mask.val &&& conn.COLD_DEFERRED.val = _
            rw [hcm_b, hc1eq]
      cases o with
      | some idx =>
        exact hfin_evict c1 r (some idx) (.direct hadd) rfl hinv_r (by rw [hcap_r, hc1_early]) hidx_r
      | none =>
        have hr_pos : 0 < r.len.val := by rw [hnone_r rfl, hc1_early]; exact hlen_pos
        obtain ⟨last, removed, ev, hlast, -, hev, hev_eq⟩ :=
          evict_highest_kept_fin_spec (bR := bR) (bM := bM) lwE
            { c1 with early := r } hr_pos hinv_r.len_le
        have hlast' : last.val + 1 = r.len.val := hlast
        have hinv_drop : RunsInv lwE { r with len := last } lo hi :=
          runsInv_drop_len lwE r last lo hi hinv_r (by omega)
        have hev_early : ev.early = { r with len := last } := by rw [hev_eq]
        obtain ⟨added1, r2, hadd2, hinv_r2, hcap_r2, hidx_r2, -⟩ :=
          runs_add_at_idx_spec lwE { r with len := last } position i2 lo hi hinv_drop
            hlo (by omega)
        have hadd2' : assemble.Runs.add_at eR eM ev.early position i2 = ok (added1, r2) := by
          rw [hev_early]; exact hadd2
        have hev_b : ev = { c1 with early := ev.early, incarnation.recv_cold := ev.recv_cold } := by
          rw [hev_eq]
        rw [hev_early] at hev_b
        cases added1 <;>
          exact hfin_evict ev r2 _ (.evicted hadd hev hadd2') (by rw [hev_early]; exact hev_b) hinv_r2
            (by rw [hcap_r2]; show (lwE.view r.rows).length = _; rw [hcap_r, hc1_early]) hidx_r2

theorem arrive_hold_early_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (at_ text : Usize) (bytes : Slice U8) (position : U64) (lo hi : Nat)
    (hwf_buf : RingWf lwB c.recv_buffer)
    (hinv_early : RunsInv lwE c.early lo hi)
    (hpos_ge : c.recv.next.val ≤ position.val)
    (hlo : lo ≤ position.val)
    (hseg : at_.val + text.val ≤ bytes.length)
    (hhi_fit : c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val) ≤ hi)
    (hhi_u64 : hi ≤ U64.max) :
    ∃ c', arrive.Conn.hold_early bR bM eR eM c at_ text bytes position = ok c' ∧
      c' = { c with
        incarnation.ack_owed := true
        incarnation.cold_mask := c'.cold_mask
        incarnation.recv_cold := c'.recv_cold
        recv_buffer := c'.recv_buffer, early := c'.early } ∧
      RingWf lwB c'.recv_buffer ∧
      (lwB.view c'.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length ∧
      c'.recv_buffer.start = c.recv_buffer.start ∧
      c'.recv_buffer.len = c.recv_buffer.len ∧
      ringBytes lwB c'.recv_buffer = ringBytes lwB c.recv_buffer ∧
      RunsInv lwE c'.early lo hi ∧
      (lwE.view c'.early.rows).length = (lwE.view c.early.rows).length ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
  obtain ⟨c', hc', h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ :=
    arrive_hold_early_min_spec lwB lwE c at_ text bytes position lo hi hwf_buf hinv_early
      hpos_ge hlo hseg (Nat.le_trans (Nat.min_le_right _ _) hhi_fit) hhi_u64
  exact ⟨c', hc', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

#print axioms arrive_hold_early_spec
end TcpLayerTopDataArriveText
