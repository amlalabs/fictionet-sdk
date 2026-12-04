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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.Arrive.Text.ArriveResetSyncRttSpec
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.Data.Runs.Mem.ArriveNoteUrgentExactSpec
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Data.Runs.Mem.RunsAddAtMemSpec
import TcpLayer.Lemmas.Data.Runs.RunsInvDropLen
import TcpLayer.Lemmas.Data.User.UserSendDataSpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec.SackRecovery
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataUser TcpLayerTopDataRuns
open TcpLayerTopDataArriveCore TcpLayerTopDataArriveText TcpLayerTopDataUserHelpers

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRunsMem

open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok cast_usize_u64)
open TcpLayerAcceptable (ok_of_spec sub0_spec lift_seq_spec)
open TcpLayerSackInv (boardOf RunsInv SliceRunsOk runsInv_to_sliceRunsOk sliceRunsOk_to_runsInv)

theorem arrive_hold_early_bytes_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (at_ text : Usize) (bytes : Slice U8) (position : U64) (lo hi : Nat)
    (hwf_buf : RingWf lwB c.recv_buffer)
    (hinv_early : RunsInv lwE c.early lo hi)
    (hpos_ge : c.recv.next.val ≤ position.val)
    (hlo_ge : c.recv.next.val ≤ lo)
    (hlo : lo ≤ position.val)
    (hseg : at_.val + text.val ≤ bytes.length)
    (hwin_le_rm : c.recv.edge.val - c.recv.next.val ≤ (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hhi_eq : hi = c.recv.edge.val)
    (hhi_u64 : hi ≤ U64.max) :
    ∃ c', arrive.Conn.hold_early bR bM eR eM c at_ text bytes position = ok c' ∧
      c' = { c with
        incarnation.ack_owed := true, incarnation.cold_mask := c'.cold_mask,
        incarnation.recv_cold := { c.recv_cold with
          early_last := c'.recv_cold.early_last
          sack_recent := c'.recv_cold.sack_recent
          sack_recent_len := c'.recv_cold.sack_recent_len
          early_fin := c'.recv_cold.early_fin },
        recv_buffer := c'.recv_buffer, early := c'.early } ∧
      (c'.recv_cold.early_fin = c.recv_cold.early_fin ∨ c'.recv_cold.early_fin = seq.FAR) ∧
      -- The FIN's backing run keeps its octets while the FIN stays kept.
      (∀ held ∈ boardOf (lwE.view c.early.rows) c.early.len, held.2 = c.recv_cold.early_fin.val →
        c'.recv_cold.early_fin ≠ seq.FAR → ∀ p, held.1 ≤ p → p < held.2 →
          inBoard (boardOf (lwE.view c'.early.rows) c'.early.len) p) ∧
      RingWf lwB c'.recv_buffer ∧
      (lwB.view c'.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length ∧
      c'.recv_buffer.start = c.recv_buffer.start ∧
      c'.recv_buffer.len = c.recv_buffer.len ∧
      ringBytes lwB c'.recv_buffer = ringBytes lwB c.recv_buffer ∧
      RunsInv lwE c'.early lo hi ∧
      (lwE.view c'.early.rows).length = (lwE.view c.early.rows).length ∧
      (let b0 := boardOf (lwE.view c.early.rows) c.early.len
       let b1 := boardOf (lwE.view c'.early.rows) c'.early.len
       let cnt := min text.val (c.recv.edge.val - position.val)
       (∀ p, inBoard b1 p → inBoard b0 p ∨ (position.val ≤ p ∧ p < position.val + cnt ∧
         (c.recv.next.val ≤ c.recv_cold.early_fin.val → p < c.recv_cold.early_fin.val))) ∧
       (∀ p, inBoard b1 p →
         let k := c.recv_buffer.len.val + (p - c.recv.next.val)
         ringByteAt lwB c'.recv_buffer k =
           if inBoard b0 p then ringByteAt lwB c.recv_buffer k
           else UInt8.ofNat (bytes.val.getD (at_.val + (p - position.val)) 0#u8).val)) := by
  classical
  unfold arrive.Conn.hold_early
  obtain ⟨offset, hoff, hoffv, -⟩ := ok_of_spec (UScalar.sub_spec (x := position) (y := c.recv.next) hpos_ge)
  obtain ⟨win, hwin, hwinv⟩ := receive_window_spec bR bM eR eM { c with incarnation.ack_owed := true }
  obtain ⟨rm, hrm, hrmv⟩ := conn_room_spec eR eM lwB { c with incarnation.ack_owed := true } hwf_buf
  obtain ⟨room, hroom, hroomVal⟩ := min64_spec win rm
  obtain ⟨finCap, hfin, hfinCapV⟩ := fin_room_spec bR bM eR eM { c with incarnation.ack_owed := true }
  obtain ⟨lim, hlim, hlimv⟩ := min64_spec room finCap
  change finCap.val = (if c.recv.next.val ≤ c.recv_cold.early_fin.val then
    c.recv_cold.early_fin.val - c.recv.next.val else 18446744073709551615) at hfinCapV
  change win.val = c.recv.edge.val - c.recv.next.val at hwinv
  change rm.val = (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val at hrmv
  have limitWindow : lim.val ≤ c.recv.edge.val - c.recv.next.val := by
    rw [hlimv, hroomVal, hwinv]
    exact (Nat.min_le_left _ _).trans (Nat.min_le_left _ _)
  have limitRoom : lim.val ≤ (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val := by
    rw [hlimv, hroomVal, hrmv]
    exact (Nat.min_le_left _ _).trans (Nat.min_le_right _ _)
  rw [hoff, bind_ok, hwin, bind_ok, hrm, bind_ok, hroom, bind_ok, hfin, bind_ok, hlim, bind_ok]
  by_cases hge : offset >= lim
  · simp only [hge, ↓reduceIte]
    refine ⟨{ c with incarnation.ack_owed := true }, rfl, rfl, Or.inl rfl,
      fun held hm _ _ p h1 h2 => ⟨held, hm, h1, h2⟩, hwf_buf, rfl, rfl, rfl, rfl, hinv_early, rfl,
      fun _ hp => Or.inl hp, fun p hp => ?_⟩
    dsimp only at hp ⊢; rw [ite_eq_left_of_eq_true _ _ (eq_true hp)]
  · have hlt : offset.val < lim.val := by have : ¬ lim.val ≤ offset.val := hge; omega
    simp only [hge, ↓reduceIte, lift, bind_ok]
    obtain ⟨i1, hi1, hi1v, -⟩ := ok_of_spec (UScalar.sub_spec (x := lim) (y := offset) (by omega))
    obtain ⟨cnt, hcnt, hcntv⟩ := min64_spec (UScalar.cast .U64 text) i1
    have htext64 : (UScalar.cast .U64 text).val = text.val := cast_usize_u64 text
    have countWindow : cnt.val ≤ min text.val (c.recv.edge.val - position.val) := by
      rw [hcntv, htext64, hi1v, hoffv]
      exact Nat.le_min.mpr ⟨Nat.min_le_left _ _, (Nat.min_le_right _ _).trans (by omega)⟩
    have countFin : c.recv.next.val ≤ c.recv_cold.early_fin.val →
        position.val + cnt.val ≤ c.recv_cold.early_fin.val := by
      intro hk
      rw [ite_eq_left_of_eq_true _ _ (eq_true hk)] at hfinCapV
      have hl2 : lim.val ≤ finCap.val := by rw [hlimv]; exact Nat.min_le_right _ _
      have hc2 : cnt.val ≤ i1.val := by rw [hcntv]; exact Nat.min_le_right _ _
      omega
    have hnb : Usize.numBits = UScalarTy.Usize.numBits := by simp [Usize.numBits, UScalarTy.numBits]
    have hcnt_us : cnt.val ≤ Usize.max := by have := text.hBounds; rw [Usize.max_def, hnb]; omega
    have hcnt_cast : (UScalar.cast .Usize cnt).val = cnt.val := cast_u64_usize cnt hcnt_us
    have hoff_cast : (UScalar.cast .Usize offset).val = offset.val := cast_u64_usize offset (by have := hwf_buf.1; omega)
    have hbytes_le : bytes.length ≤ Usize.max := by
      have := (Slice.len bytes).hBounds; rw [Slice.len_val] at this; rw [Usize.max_def, hnb]; omega
    obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.add_spec (x := position) (y := cnt) (by rw [u64_max_eq]; omega))
    obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (UScalar.add_spec (x := at_) (y := UScalar.cast .Usize cnt) (by rw [usize_max_eq]; omega))
    obtain ⟨s, hs, hsv, hsl⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
        { start := at_, «end» := i4 } bytes (by change at_.val ≤ i4.val; omega) (by dsimp only; omega))
    dsimp only at hsv hsl
    simp only [hi1, hcnt, lift, bind_ok]
    have hs_get : ∀ j, j < cnt.val → s.val.getD j 0#u8 = bytes.val.getD (at_.val + j) 0#u8 := by
      intro j hj
      have hj_s : j < s.val.length := by show j < s.length; omega
      have hj_b : at_.val + j < bytes.val.length := by show at_.val + j < bytes.length; omega
      rw [List.getD_eq_getElem _ _ hj_s, List.getD_eq_getElem _ _ hj_b]
      have hg : s.val[j]? = bytes.val[at_.val + j]? := by
        rw [hsv]; simp only [List.slice, List.getElem?_take_of_lt (by omega : j < i4.val - at_.val), List.getElem?_drop]
      rw [List.getElem?_eq_getElem hj_s, List.getElem?_eq_getElem hj_b] at hg
      exact Option.some.inj hg
    by_cases hz : c.early.len = 0#usize
    · simp only [hz, ↓reduceIte]
      have hb0_nil : boardOf (lwE.view c.early.rows) c.early.len = [] := by rw [hz]; exact boardOf_zero
      obtain ⟨o, r, hadd, hinv_r, hcap_r, hnone, hsome⟩ :=
        runs_add_at_mem_spec lwE c.early position i2 lo hi hinv_early hlo (by omega)
      obtain ⟨o', r', hadd', -, -, hidx_r, -⟩ :=
        runs_add_at_idx_spec lwE c.early position i2 lo hi hinv_early hlo (by omega)
      rw [hadd'] at hadd; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hadd)
      simp only [hi2, hadd', bind_ok, uncurry_apply_pair]
      cases o' with
      | none =>
        refine ⟨{ c with incarnation.ack_owed := true, early := r' }, rfl, rfl, Or.inl rfl,
          (fun held hm => by simp [boardOf, hz] at hm),
          hwf_buf, rfl, rfl, rfl, rfl, hinv_r, hcap_r,
          fun p hp => Or.inl (by dsimp only at hp; rwa [hnone rfl, hz] at hp), fun p hp => ?_⟩
        dsimp only at hp ⊢; rw [hnone rfl, hz] at hp; rw [ite_eq_left_of_eq_true _ _ (eq_true hp)]
      | some idx =>
        have hidx_len : idx.val < (lwE.view r'.rows).length := Nat.lt_of_lt_of_le (hidx_r idx rfl) hinv_r.len_le
        obtain ⟨run, hrun, -⟩ := ok_of_spec (Slice.index_usize_spec (lwE.view r'.rows) idx hidx_len)
        set c0 := { c with
          incarnation.ack_owed := true
          early := r'
          incarnation.recv_cold := { c.recv_cold with early_last := idx } }
        obtain ⟨c1, hc1, hc1eq⟩ := arrive_record_sack_recent_spec bR bM eR eM c0 run.start run.«end»
        have hc1_buf : c1.recv_buffer = c.recv_buffer := by rw [hc1eq]
        obtain ⟨r1, hr1, hr1_wf, hr1_cap, hr1_st, hr1_len, hr1_rb, -, hwr1, -⟩ :=
          ringByteAt_write_at_spec lwB c1.recv_buffer (UScalar.cast .Usize offset) s
            (by rw [hc1_buf]; exact hwf_buf) (by rw [hc1_buf]; omega)
        set c2 := { c1 with recv_buffer := r1 }
        obtain ⟨c', hc', hc'eq, -⟩ := refresh_cold_mask_spec bR bM eR eM c2
        dsimp only [c2] at hc'
        dsimp only [c0] at hc1
        simp only [lwE.as_ref, hrun, hc1, hi4, lift, Slice.index_SliceIndexRangeUsizeSliceInst, hs, hr1, hc', bind_ok]
        have hmem_r := hsome idx rfl
        have hc1_early : c1.early = r' := by rw [hc1eq]
        refine ⟨c', rfl, by rw [hc'eq]; dsimp only [c2]; rw [hc1eq],
          Or.inl (by rw [hc'eq]; change c1.recv_cold.early_fin = _; rw [hc1eq]),
          (fun held hm => by simp [boardOf, hz] at hm),
          by rw [hc'eq]; exact hr1_wf, by rw [hc'eq]; rw [hr1_cap, hc1_buf],
          by rw [hc'eq]; rw [hr1_st, hc1_buf], by rw [hc'eq]; rw [hr1_len, hc1_buf],
          by rw [hc'eq]; rw [hr1_rb, hc1_buf],
          by rw [hc'eq]; dsimp only [c2]; rw [hc1_early]; exact hinv_r,
          by rw [hc'eq]; dsimp only [c2]; rw [hc1_early]; exact hcap_r, ?_, ?_⟩
        · intro p hp
          rw [hc'eq] at hp; dsimp only [c2] at hp; rw [hc1_early] at hp
          rw [hmem_r p, hi2v, hz] at hp
          exact hp.imp_right (fun h => ⟨h.1, by omega, fun hk => by have := countFin hk; omega⟩)
        · intro p hp
          rw [hc'eq] at hp ⊢; dsimp only [c2] at hp ⊢; rw [hc1_early] at hp
          rw [hmem_r p, hb0_nil] at hp
          rcases hp with hnil | ⟨hp1, hp2⟩
          · exact False.elim (inBoard_nil p hnil)
          · have hnot0 : ¬ inBoard (boardOf (lwE.view c.early.rows) 0#usize) p := by
              rw [boardOf_zero]; exact inBoard_nil p
            rw [ite_eq_right_of_eq_false _ _ (eq_false hnot0)]
            have hidx : c.recv_buffer.len.val + (p - c.recv.next.val) =
                c1.recv_buffer.len.val + (UScalar.cast .Usize offset).val + (p - position.val) := by
              rw [hc1_buf]; omega
            rw [hidx, hwr1 (p - position.val) (by omega), hs_get (p - position.val) (by omega)]
    · simp only [hz, ↓reduceIte]
      have hlen_pos : 0 < c.early.len.val := by
        have h0v : (0#usize).val = 0 := rfl
        by_contra h0; apply hz; apply UScalar.eq_of_val_eq; omega
      obtain ⟨c1, hc1, hc1eq, hwf1, hcap1, hst1, hlen1, hrb1, -, hbytes1⟩ :=
        arrive_write_uncovered_bytes_spec lwB lwE { c with incarnation.ack_owed := true } position s lo hi
          hwf_buf hinv_early hpos_ge
            (by
              change (position.val - c.recv.next.val) + s.length ≤
                (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val
              omega)
            (by omega)
      have hc1_early : c1.early = c.early := by rw [hc1eq]
      obtain ⟨o, r, hadd, hinv_r, hcap_r, hnone, hsome⟩ :=
        runs_add_at_mem_spec lwE c1.early position i2 lo hi
          (by rw [hc1_early]; exact hinv_early) hlo (by omega)
      obtain ⟨o', r', hadd', -, -, hidx_r, hnone_len⟩ :=
        runs_add_at_idx_spec lwE c1.early position i2 lo hi
          (by rw [hc1_early]; exact hinv_early) hlo (by omega)
      rw [hadd'] at hadd; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hadd)
      have hfin_evict : ∀ (base : conn.Conn B E) (r1 : assemble.Runs E) (added : Option Usize),
          base = { c1 with early := base.early, incarnation.recv_cold := base.recv_cold } →
          base.recv_cold = { c1.recv_cold with early_fin := base.recv_cold.early_fin } →
          (base.recv_cold.early_fin = c.recv_cold.early_fin ∨ base.recv_cold.early_fin = seq.FAR) →
          RunsInv lwE r1 lo hi →
          (lwE.view r1.rows).length = (lwE.view c.early.rows).length →
          (∀ idx, added = some idx → idx.val < r1.len.val) →
          (∀ p, inBoard (boardOf (lwE.view r1.rows) r1.len) p →
            inBoard (boardOf (lwE.view c.early.rows) c.early.len) p ∨
              (position.val ≤ p ∧ p < position.val + cnt.val)) →
          (∀ held ∈ boardOf (lwE.view c.early.rows) c.early.len, held.2 = c.recv_cold.early_fin.val →
            base.recv_cold.early_fin ≠ seq.FAR → ∀ p, held.1 ≤ p → p < held.2 →
              inBoard (boardOf (lwE.view r1.rows) r1.len) p) →
          ∃ c',
            (match added with
             | none => ok { base with early := r1 }
             | some idx => do
               let s1 ← eR.as_ref r1.rows
               let run ← Slice.index_usize s1 idx
               let self1 ← arrive.Conn.record_sack_recent bR bM eR eM
                 { base with early := r1, incarnation.recv_cold := { base.recv_cold with early_last := idx } }
                 run.start run.«end»
               conn.Conn.refresh_cold_mask bR bM eR eM self1) = ok c' ∧
            c' = { c with
              incarnation.ack_owed := true, incarnation.cold_mask := c'.cold_mask,
              incarnation.recv_cold := { c.recv_cold with
                early_last := c'.recv_cold.early_last
                sack_recent := c'.recv_cold.sack_recent
                sack_recent_len := c'.recv_cold.sack_recent_len
                early_fin := c'.recv_cold.early_fin },
              recv_buffer := c'.recv_buffer, early := c'.early } ∧
            (c'.recv_cold.early_fin = c.recv_cold.early_fin ∨ c'.recv_cold.early_fin = seq.FAR) ∧
            (∀ held ∈ boardOf (lwE.view c.early.rows) c.early.len, held.2 = c.recv_cold.early_fin.val →
              c'.recv_cold.early_fin ≠ seq.FAR → ∀ p, held.1 ≤ p → p < held.2 →
                inBoard (boardOf (lwE.view c'.early.rows) c'.early.len) p) ∧
            RingWf lwB c'.recv_buffer ∧
            (lwB.view c'.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length ∧
            c'.recv_buffer.start = c.recv_buffer.start ∧
            c'.recv_buffer.len = c.recv_buffer.len ∧
            ringBytes lwB c'.recv_buffer = ringBytes lwB c.recv_buffer ∧
            RunsInv lwE c'.early lo hi ∧
            (lwE.view c'.early.rows).length = (lwE.view c.early.rows).length ∧
            (let b0 := boardOf (lwE.view c.early.rows) c.early.len
             let b1 := boardOf (lwE.view c'.early.rows) c'.early.len
             let cnt := min text.val (c.recv.edge.val - position.val)
             (∀ p, inBoard b1 p → inBoard b0 p ∨ (position.val ≤ p ∧ p < position.val + cnt ∧
         (c.recv.next.val ≤ c.recv_cold.early_fin.val → p < c.recv_cold.early_fin.val))) ∧
             (∀ p, inBoard b1 p →
               let k := c.recv_buffer.len.val + (p - c.recv.next.val)
               ringByteAt lwB c'.recv_buffer k =
                 if inBoard b0 p then ringByteAt lwB c.recv_buffer k
                 else UInt8.ofNat (bytes.val.getD (at_.val + (p - position.val)) 0#u8).val)) := by
        intro base r1 added hbase hcold marker hinv_r1 hcap_r1 hidx_r1 hsub_r1 hback_r1
        have hbuf : base.recv_buffer = c1.recv_buffer := by rw [hbase]
        have hsub_window (p : Nat) (hp : inBoard (boardOf (lwE.view r1.rows) r1.len) p) :
            inBoard (boardOf (lwE.view c.early.rows) c.early.len) p ∨
              (position.val ≤ p ∧ p < position.val + min text.val (c.recv.edge.val - position.val) ∧
              (c.recv.next.val ≤ c.recv_cold.early_fin.val → p < c.recv_cold.early_fin.val)) :=
          (hsub_r1 p hp).imp_right (fun h => ⟨h.1, by omega, fun hk => by have := countFin hk; omega⟩)
        have hbytes_r1 : ∀ p, inBoard (boardOf (lwE.view r1.rows) r1.len) p →
            let k := c.recv_buffer.len.val + (p - c.recv.next.val)
            ringByteAt lwB c1.recv_buffer k =
              if inBoard (boardOf (lwE.view c.early.rows) c.early.len) p
              then ringByteAt lwB c.recv_buffer k
              else UInt8.ofNat (bytes.val.getD (at_.val + (p - position.val)) 0#u8).val := by
          intro p hp
          have hp_w := hinv_r1.within
          rcases hp with ⟨run0, hrun0, h1, h2⟩
          have hb_r := hp_w run0 hrun0
          have hk_lt : p - c.recv.next.val < (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val := by omega
          have hby := hbytes1 (p - c.recv.next.val) hk_lt
          dsimp only at hby
          have hp_eq : c.recv.next.val + (p - c.recv.next.val) = p := by omega
          rw [hp_eq] at hby
          dsimp only
          rw [hby]
          by_cases hin0 : inBoard (boardOf (lwE.view c.early.rows) c.early.len) p
          · have hf0 : ¬ (position.val ≤ p ∧ p < position.val + s.length ∧
                ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) p) :=
              fun h => h.2.2 hin0
            rw [ite_eq_left_of_eq_true _ _ (eq_true hin0), ite_eq_right_of_eq_false _ _ (eq_false hf0)]
          · rcases hsub_r1 p ⟨run0, hrun0, h1, h2⟩ with h0 | ⟨hp1, hp2⟩
            · exact absurd h0 hin0
            · have hcond : position.val ≤ p ∧ p < position.val + s.length ∧
                  ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) p :=
                ⟨hp1, by omega, hin0⟩
              rw [ite_eq_right_of_eq_false _ _ (eq_false hin0), ite_eq_left_of_eq_true _ _ (eq_true hcond)]
              rw [hs_get (p - position.val) (by omega)]
        cases added with
        | none =>
          refine ⟨{ base with early := r1 }, rfl, ?_, marker, hback_r1, ?_, ?_, ?_, ?_, ?_,
            hinv_r1, hcap_r1, hsub_window, ?_⟩
          · rw [hbase, hcold, hc1eq]
          · rw [hbuf]; exact hwf1
          · rw [hbuf]; exact hcap1
          · rw [hbuf]; exact hst1
          · rw [hbuf]; exact hlen1
          · rw [hbuf]; exact hrb1
          · intro p hp
            change ringByteAt lwB base.recv_buffer _ = _
            rw [hbuf]
            exact hbytes_r1 p hp
        | some idx =>
          have hidx_len : idx.val < (lwE.view r1.rows).length := Nat.lt_of_lt_of_le (hidx_r1 idx rfl) hinv_r1.len_le
          obtain ⟨run, hrun, -⟩ := ok_of_spec (Slice.index_usize_spec (lwE.view r1.rows) idx hidx_len)
          set c2 := { base with
            early := r1
            incarnation.recv_cold := { base.recv_cold with early_last := idx } }
          obtain ⟨c3, hc3, hc3eq⟩ := arrive_record_sack_recent_spec bR bM eR eM c2 run.start run.«end»
          obtain ⟨c', hc', hc'eq, -⟩ := refresh_cold_mask_spec bR bM eR eM c3
          dsimp only [c2] at hc3
          simp only [lwE.as_ref, hrun, hc3, hc', bind_ok]
          refine ⟨c', rfl, by
              rw [hc'eq, hc3eq]
              dsimp only [c2]
              rw [hbase, hcold, hc1eq],
            by rw [hc'eq, hc3eq]; exact marker, by rw [hc'eq, hc3eq]; exact hback_r1,
            by rw [hc'eq, hc3eq]; dsimp only [c2]; rw [hbuf]; exact hwf1, by rw [hc'eq, hc3eq]; dsimp only [c2]; rw [hbuf]; exact hcap1,
            by rw [hc'eq, hc3eq]; dsimp only [c2]; rw [hbuf]; exact hst1, by rw [hc'eq, hc3eq]; dsimp only [c2]; rw [hbuf]; exact hlen1,
            by rw [hc'eq, hc3eq]; dsimp only [c2]; rw [hbuf]; exact hrb1, by rw [hc'eq, hc3eq]; exact hinv_r1,
            by rw [hc'eq, hc3eq]; exact hcap_r1, ?_, ?_⟩
          · intro p hp; rw [hc'eq, hc3eq] at hp; exact hsub_window p hp
          · intro p hp; rw [hc'eq, hc3eq] at hp ⊢; dsimp only [c2]; rw [hbuf]; exact hbytes_r1 p hp
      simp only [hi4, Slice.index_SliceIndexRangeUsizeSliceInst, hs, hc1, hi2, hadd',
        bind_ok, uncurry_apply_pair]
      cases o' with
      | some idx =>
        simp only [bind_ok, uncurry_apply_pair]
        refine hfin_evict c1 r' (some idx) rfl (by cases c1; rfl)
          (Or.inl (by rw [hc1eq])) hinv_r (by rw [hcap_r, hc1_early]) hidx_r ?_ ?_
        · intro p hp
          have hm := (hsome idx rfl p).mp hp
          rw [hc1_early, hi2v] at hm
          exact hm.imp_right (fun h => ⟨h.1, by omega⟩)
        · intro held hm _ _ p h1 h2
          exact (hsome idx rfl p).mpr (Or.inl (by rw [hc1_early]; exact ⟨held, hm, h1, h2⟩))
      | none =>
        have hr_pos : 0 < r'.len.val := by rw [hnone_len rfl, hc1_early]; exact hlen_pos
        obtain ⟨i4_sub, removed, ev, hi4_v, hremoved, hev, hev_eq⟩ :=
          evict_highest_kept_fin_spec (bR := bR) (bM := bM) lwE
            { c1 with early := r' } hr_pos hinv_r.len_le
        have hev_early : ev.early = { r' with len := i4_sub } := by rw [hev_eq]
        have hev_frame : ev = { c1 with early := ev.early, incarnation.recv_cold := ev.recv_cold } := by
          rw [hev_eq]
        have hev_cold :
            ev.recv_cold = { c1.recv_cold with early_fin := ev.recv_cold.early_fin } := by
          rw [hev_eq]
          split <;> cases c1.recv_cold <;> rfl
        have evictedMarker : ev.recv_cold.early_fin = c.recv_cold.early_fin ∨
            ev.recv_cold.early_fin = seq.FAR := by
          rw [hev_eq]
          split
          · exact Or.inr rfl
          · left
            change c1.recv_cold.early_fin = _
            rw [hc1eq]
        change i4_sub.val + 1 = r'.len.val at hi4_v
        have hinv_drop : RunsInv lwE { r' with len := i4_sub } lo hi :=
          runsInv_drop_len lwE r' i4_sub lo hi hinv_r (by omega)
        have hsub_drop : ∀ p, inBoard (boardOf (lwE.view r'.rows) i4_sub) p →
            inBoard (boardOf (lwE.view c.early.rows) c.early.len) p := by
          rintro p ⟨run0, hrun0, h1, h2⟩
          rw [← hc1_early, ← hnone rfl]
          refine ⟨run0, ?_, h1, h2⟩
          simp only [boardOf, List.mem_map] at hrun0 ⊢
          rcases hrun0 with ⟨x, hx, rfl⟩
          refine ⟨x, ?_, rfl⟩
          rw [List.mem_iff_getElem] at hx ⊢
          rcases hx with ⟨j, hj, rfl⟩
          simp only [List.length_take] at hj
          refine ⟨j, by simp only [List.length_take]; omega, ?_⟩
          simp only [List.getElem_take]
        -- The FIN's backing run is not the evicted one while the FIN stays kept.
        have hback_drop : ∀ held ∈ boardOf (lwE.view c.early.rows) c.early.len,
            held.2 = c.recv_cold.early_fin.val → ev.recv_cold.early_fin ≠ seq.FAR →
            held ∈ boardOf (lwE.view r'.rows) i4_sub := by
          intro held hm hend hne
          rw [← hc1_early, ← hnone rfl] at hm
          simp only [boardOf, List.mem_map] at hm ⊢
          obtain ⟨x, hx, rfl⟩ := hm
          refine ⟨x, ?_, rfl⟩
          rw [List.mem_iff_getElem] at hx ⊢
          obtain ⟨j, hj, rfl⟩ := hx
          simp only [List.length_take] at hj
          by_cases hjl : j = i4_sub.val
          · exfalso
            apply hne
            obtain ⟨rem, hrem, hremv⟩ := ok_of_spec (Slice.index_usize_spec (lwE.view r'.rows) i4_sub
              (by have := hinv_r.len_le; omega))
            rw [hremoved] at hrem
            obtain rfl := ok_inj hrem
            have hfe : removed.«end» = c1.recv_cold.early_fin := by
              apply UScalar.eq_of_val_eq
              rw [hremv]
              simp only [List.getElem_take] at hend
              have hc1fin : c1.recv_cold.early_fin = c.recv_cold.early_fin := by rw [hc1eq]
              rw [hc1fin, ← hend]
              simp only [hjl]
            rw [hev_eq]
            simp only [hfe, ↓reduceIte]
          · exact ⟨j, by simp only [List.length_take]; omega, by simp only [List.getElem_take]⟩
        obtain ⟨added1, r2, hadd2, hinv_r2, hcap_r2, hnone2, hsome2⟩ :=
          runs_add_at_mem_spec lwE { r' with len := i4_sub } position i2 lo hi hinv_drop
            hlo (by omega)
        obtain ⟨added1', r2', hadd2', -, -, hidx_r2, -⟩ :=
          runs_add_at_idx_spec lwE { r' with len := i4_sub } position i2 lo hi hinv_drop
            hlo (by omega)
        rw [hadd2'] at hadd2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hadd2)
        simp only [hev, hev_early, hadd2', bind_ok, uncurry_apply_pair]
        cases added1' with
        | none =>
          exact hfin_evict ev r2' none hev_frame hev_cold evictedMarker hinv_r2
            (by rw [hcap_r2]; show (lwE.view r'.rows).length = _; rw [hcap_r, hc1_early]) hidx_r2
            (fun p hp => Or.inl (hsub_drop p (by rwa [hnone2 rfl] at hp)))
            (fun held hm hend hne p h1 h2 => by
              rw [hnone2 rfl]; exact ⟨held, hback_drop held hm hend hne, h1, h2⟩)
        | some idx =>
          refine hfin_evict ev r2' (some idx) hev_frame hev_cold evictedMarker hinv_r2
            (by rw [hcap_r2]; show (lwE.view r'.rows).length = _; rw [hcap_r, hc1_early]) hidx_r2 ?_
            (fun held hm hend hne p h1 h2 => (hsome2 idx rfl p).mpr
              (Or.inl ⟨held, hback_drop held hm hend hne, h1, h2⟩))
          intro p hp
          rcases (hsome2 idx rfl p).mp hp with hd | ⟨hp1, hp2⟩
          · exact Or.inl (hsub_drop p hd)
          · exact Or.inr ⟨hp1, by omega⟩

#print axioms arrive_hold_early_bytes_spec
end TcpLayerTopDataRunsMem
