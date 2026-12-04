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
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Data.Runs.Mem.RunsAddAtMemSpec
import TcpLayer.Lemmas.Data.User.Helpers.RetransRtoSnocDataUser
import TcpLayer.Lemmas.Data.User.UserSendDataSpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec.SackRecovery
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataUser
open TcpLayerTopDataArriveCore TcpLayerTopDataArriveText TcpLayerTopDataUserHelpers

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRunsMem

open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok cast_usize_u64)
open TcpLayerAcceptable (ok_of_spec sub0_spec lift_seq_spec)
open TcpLayerSackInv (boardOf RunsInv SliceRunsOk runsInv_to_sliceRunsOk sliceRunsOk_to_runsInv)

/-! ## Byte-exact `arrive.Conn.write_uncovered`, `hold_early`, `join_early_held`, `note_urgent` -/

/-- One step of `write_uncovered_loop` at a run that ends past `cur`: the octets of
the gap between `cur` and the run's start (if any) are written into the ring. The
ring keeps its shape, and each octet of the window reads as the text's when it lies
in the text, before `cur1 = max cur run.end` and in no held run, else as before. -/
theorem arrive_write_uncovered_bytes_spec_gap {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (start_pos : U64) (data : Slice U8) (end_pos : U64)
    (r : ring.Ring B) (cur cur1 : U64) (run : assemble.Run)
    (hwf_buf : RingWf lwB c.recv_buffer)
    (hfit : (start_pos.val - c.recv.next.val) + data.length ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hstart_ge : c.recv.next.val ≤ start_pos.val)
    (hendv : end_pos.val = start_pos.val + data.length)
    (hdata_us : data.length ≤ Usize.max)
    (hwf : RingWf lwB r) (hcap : (lwB.view r.storage).length = (lwB.view c.recv_buffer.storage).length)
    (hst : r.start = c.recv_buffer.start) (hlen : r.len = c.recv_buffer.len)
    (hrb : ringBytes lwB r = ringBytes lwB c.recv_buffer)
    (hcur : start_pos.val ≤ cur.val)
    (hbytes : ∀ k, k < (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val →
      let p := c.recv.next.val + k
      ringByteAt lwB r (c.recv_buffer.len.val + k) =
        if start_pos.val ≤ p ∧ p < min cur.val end_pos.val ∧ ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) p then
          UInt8.ofNat (data.val.getD (p - start_pos.val) 0#u8).val
        else ringByteAt lwB c.recv_buffer (c.recv_buffer.len.val + k))
    (hcur_lt : cur.val < end_pos.val) (hrs_lt : run.start.val < end_pos.val)
    (hrun_ord : run.start.val < run.«end».val)
    (hgap_not_in : ∀ p, cur.val ≤ p → p < run.start.val → ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) p)
    (hrun_in : ∀ p, run.start.val ≤ p → p < run.«end».val → inBoard (boardOf (lwE.view c.early.rows) c.early.len) p)
    (hcur1v : cur1.val = max cur.val run.«end».val) :
    ∃ r1,
        (if cur < run.start then do
          let j1 ← cur - c.recv.next
          let off ← lift (UScalar.cast .Usize j1)
          let j2 ← cur - start_pos
          let d_from ← lift (UScalar.cast .Usize j2)
          let j3 ← run.start - start_pos
          let d_to ← lift (UScalar.cast .Usize j3)
          let s1 ← core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice U8) data { start := d_from, «end» := d_to }
          ring.Ring.write_at bR bM r off s1
        else ok r) = ok r1 ∧
        RingWf lwB r1 ∧ (lwB.view r1.storage).length = (lwB.view c.recv_buffer.storage).length ∧ r1.start = c.recv_buffer.start ∧
        r1.len = c.recv_buffer.len ∧ ringBytes lwB r1 = ringBytes lwB c.recv_buffer ∧
        (∀ k, k < (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val →
          let p := c.recv.next.val + k
          ringByteAt lwB r1 (c.recv_buffer.len.val + k) =
            if start_pos.val ≤ p ∧ p < min cur1.val end_pos.val ∧ ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) p then
              UInt8.ofNat (data.val.getD (p - start_pos.val) 0#u8).val
            else ringByteAt lwB c.recv_buffer (c.recv_buffer.len.val + k)) := by
  classical
  set b := boardOf (lwE.view c.early.rows) c.early.len with hb_def
  set cap := (lwB.view c.recv_buffer.storage).length
  set blen := c.recv_buffer.len.val
  by_cases hgap : cur < run.start
  · have hgapv : cur.val < run.start.val := hgap
    simp only [hgap, ↓reduceIte]
    obtain ⟨j1, hj1, hj1v, -⟩ := ok_of_spec (UScalar.sub_spec (x := cur) (y := c.recv.next) (by omega))
    obtain ⟨j2, hj2, hj2v, -⟩ := ok_of_spec (UScalar.sub_spec (x := cur) (y := start_pos) hcur)
    obtain ⟨j3, hj3, hj3v, -⟩ := ok_of_spec (UScalar.sub_spec (x := run.start) (y := start_pos) (by omega))
    have hj1c : (UScalar.cast .Usize j1).val = j1.val := cast_u64_usize j1 (by have := hwf_buf.1; omega)
    have hj2c : (UScalar.cast .Usize j2).val = j2.val := cast_u64_usize j2 (by omega)
    have hj3c : (UScalar.cast .Usize j3).val = j3.val := cast_u64_usize j3 (by omega)
    obtain ⟨s1, hs1, hs1v, hs1l⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
        { start := UScalar.cast .Usize j2, «end» := UScalar.cast .Usize j3 } data
        (by change (UScalar.cast .Usize j2).val ≤ (UScalar.cast .Usize j3).val; omega)
        (by dsimp only; omega))
    dsimp only at hs1v hs1l
    obtain ⟨r1, hr1, hwf1, hcap1, hst1, hlen1, hrb1, -, hwr1, hrem1⟩ :=
      ringByteAt_write_at_spec lwB r (UScalar.cast .Usize j1) s1 hwf (by rw [hcap, hlen]; omega)
    simp only [hj1, hj2, hj3, lift, Slice.index_SliceIndexRangeUsizeSliceInst, hs1, hr1, bind_ok]
    refine ⟨r1, rfl, hwf1, hcap1.trans hcap, hst1.trans hst, hlen1.trans hlen, hrb1.trans hrb, fun k hk => ?_⟩
    by_cases hin_gap : cur.val ≤ c.recv.next.val + k ∧ c.recv.next.val + k < run.start.val
    · have hnot_in := hgap_not_in (c.recv.next.val + k) hin_gap.1 hin_gap.2
      have hcond_t : start_pos.val ≤ c.recv.next.val + k ∧
          c.recv.next.val + k < min cur1.val end_pos.val ∧ ¬ inBoard b (c.recv.next.val + k) :=
        ⟨by omega, by omega, hnot_in⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hcond_t)]
      set j_off := c.recv.next.val + k - cur.val
      have hj_off_lt : j_off < s1.length := by omega
      have hidx_eq : blen + k = r.len.val + (UScalar.cast .Usize j1).val + j_off := by
        rw [hlen]; omega
      rw [hidx_eq, hwr1 j_off hj_off_lt]
      congr 1
      have hd_len : data.val.length = data.length := rfl
      rw [List.getD_eq_getElem _ _ hj_off_lt, List.getD_eq_getElem _ _ (by omega : c.recv.next.val + k - start_pos.val < data.val.length)]
      have hget_s1 : s1.val[j_off]? = data.val[c.recv.next.val + k - start_pos.val]? := by
        rw [hs1v]; simp only [List.slice, List.getElem?_take_of_lt (by omega : j_off < (UScalar.cast .Usize j3).val - (UScalar.cast .Usize j2).val), List.getElem?_drop]
        congr 1; omega
      rw [List.getElem?_eq_getElem hj_off_lt, List.getElem?_eq_getElem (by omega)] at hget_s1
      rw [Option.some.inj hget_s1]
    · have hrem_eq : ringByteAt lwB r1 (blen + k) = ringByteAt lwB r (blen + k) := by
        dsimp only [blen]; rw [← hlen]
        exact hrem1 k (by rw [hcap, hlen]; exact hk) (by omega)
      rw [hrem_eq, hbytes k hk]
      by_cases hlt_c : c.recv.next.val + k < cur.val
      · have hiff : (start_pos.val ≤ c.recv.next.val + k ∧ c.recv.next.val + k < min cur.val end_pos.val ∧ ¬ inBoard b (c.recv.next.val + k)) ↔
            (start_pos.val ≤ c.recv.next.val + k ∧ c.recv.next.val + k < min cur1.val end_pos.val ∧ ¬ inBoard b (c.recv.next.val + k)) := by
          constructor <;> rintro ⟨a, h_b, c_⟩ <;> exact ⟨a, by omega, c_⟩
        exact if_congr hiff rfl rfl
      · have hge_rs : run.start.val ≤ c.recv.next.val + k := by omega
        have hf1 : ¬ (start_pos.val ≤ c.recv.next.val + k ∧ c.recv.next.val + k < min cur.val end_pos.val ∧ ¬ inBoard b (c.recv.next.val + k)) := by omega
        have hf2 : ¬ (start_pos.val ≤ c.recv.next.val + k ∧ c.recv.next.val + k < min cur1.val end_pos.val ∧ ¬ inBoard b (c.recv.next.val + k)) := by
          rintro ⟨_, hlt_m, hni⟩
          exact hni (hrun_in _ hge_rs (by omega))
        rw [ite_eq_right_of_eq_false _ _ (eq_false hf1), ite_eq_right_of_eq_false _ _ (eq_false hf2)]
  · have hge_rs : run.start.val ≤ cur.val := by have : ¬ cur.val < run.start.val := hgap; omega
    simp only [hgap, ↓reduceIte]
    refine ⟨r, rfl, hwf, hcap, hst, hlen, hrb, fun k hk => ?_⟩
    rw [hbytes k hk]
    by_cases hlt_c : c.recv.next.val + k < cur.val
    · have hiff : (start_pos.val ≤ c.recv.next.val + k ∧ c.recv.next.val + k < min cur.val end_pos.val ∧ ¬ inBoard b (c.recv.next.val + k)) ↔
          (start_pos.val ≤ c.recv.next.val + k ∧ c.recv.next.val + k < min cur1.val end_pos.val ∧ ¬ inBoard b (c.recv.next.val + k)) := by
        constructor <;> rintro ⟨a, h_b, c_⟩ <;> exact ⟨a, by omega, c_⟩
      exact if_congr hiff rfl rfl
    · have hf1 : ¬ (start_pos.val ≤ c.recv.next.val + k ∧ c.recv.next.val + k < min cur.val end_pos.val ∧ ¬ inBoard b (c.recv.next.val + k)) := by omega
      have hf2 : ¬ (start_pos.val ≤ c.recv.next.val + k ∧ c.recv.next.val + k < min cur1.val end_pos.val ∧ ¬ inBoard b (c.recv.next.val + k)) := by
        rintro ⟨_, hlt_m, hni⟩
        exact hni (hrun_in _ (by omega) (by omega))
      rw [ite_eq_right_of_eq_false _ _ (eq_false hf1), ite_eq_right_of_eq_false _ _ (eq_false hf2)]


/-- `write_uncovered_loop` from any point of its walk over the held runs: with the
ring written so far meeting the invariant, the loop finishes with the ring holding
the text's octets wherever no run is held, before `end_pos`. -/
theorem arrive_write_uncovered_bytes_spec_loop {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (start_pos : U64) (data : Slice U8) (end_pos : U64) (lo hi : Nat)
    (hwf_buf : RingWf lwB c.recv_buffer)
    (hinv_early : RunsInv lwE c.early lo hi)
    (hstart_ge : c.recv.next.val ≤ start_pos.val)
    (hfit : (start_pos.val - c.recv.next.val) + data.length ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hendv : end_pos.val = start_pos.val + data.length)
    (hdata_us : data.length ≤ Usize.max) :
    ∀ (fuel : Nat) (r : ring.Ring B) (cur : U64) (i : Usize),
        RingWf lwB r → (lwB.view r.storage).length = (lwB.view c.recv_buffer.storage).length → r.start = c.recv_buffer.start →
        r.len = c.recv_buffer.len → ringBytes lwB r = ringBytes lwB c.recv_buffer →
        start_pos.val ≤ cur.val → i.val ≤ c.early.len.val → c.early.len.val - i.val ≤ fuel →
        (∀ j, j < i.val → ∀ (hl : j < (lwE.view c.early.rows).val.length),
          ((lwE.view c.early.rows).val[j]'hl).«end».val ≤ cur.val) →
        (∀ k, k < (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val →
          let p := c.recv.next.val + k
          ringByteAt lwB r (c.recv_buffer.len.val + k) =
            if start_pos.val ≤ p ∧ p < min cur.val end_pos.val ∧ ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) p then
              UInt8.ofNat (data.val.getD (p - start_pos.val) 0#u8).val
            else ringByteAt lwB c.recv_buffer (c.recv_buffer.len.val + k)) →
        ∃ r' cur', arrive.Conn.write_uncovered_loop bR bM eR r c.early.rows
            start_pos data c.recv.next end_pos cur i c.early.len = ok (r', cur') ∧
          RingWf lwB r' ∧ (lwB.view r'.storage).length = (lwB.view c.recv_buffer.storage).length ∧ r'.start = c.recv_buffer.start ∧
          r'.len = c.recv_buffer.len ∧ ringBytes lwB r' = ringBytes lwB c.recv_buffer ∧
          start_pos.val ≤ cur'.val ∧
          (∀ p, cur'.val ≤ p → p < end_pos.val → ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) p) ∧
          (∀ k, k < (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val →
            let p := c.recv.next.val + k
            ringByteAt lwB r' (c.recv_buffer.len.val + k) =
              if start_pos.val ≤ p ∧ p < min cur'.val end_pos.val ∧ ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) p then
                UInt8.ofNat (data.val.getD (p - start_pos.val) 0#u8).val
              else ringByteAt lwB c.recv_buffer (c.recv_buffer.len.val + k)) := by
  classical
  set b := boardOf (lwE.view c.early.rows) c.early.len with hb_def
  set cap := (lwB.view c.recv_buffer.storage).length
  set blen := c.recv_buffer.len.val
  have hok_early : SliceRunsOk (lwE.view c.early.rows).val c.early.len.val lo hi :=
    runsInv_to_sliceRunsOk hinv_early
  intro fuel
  induction fuel with
  | zero =>
    intro r cur i hwf hcap hst hlen hrb hcur hi hfuel hprev hbytes
    unfold arrive.Conn.write_uncovered_loop
    have hge : ¬ (i < c.early.len) := fun hlt => by have : i.val < c.early.len.val := hlt; omega
    simp only [hge, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    refine ⟨r, cur, rfl, hwf, hcap, hst, hlen, hrb, hcur, ?_, hbytes⟩
    intro p hp1 _ hin
    rw [hb_def, inBoard_iff_slice_idx hok_early.le_len] at hin
    obtain ⟨j, hj, _, h2⟩ := hin
    have := hprev j (by omega) (by have := hok_early.le_len; omega); omega
  | succ fuel ih =>
    intro r cur i hwf hcap hst hlen hrb hcur hi hfuel hprev hbytes
    unfold arrive.Conn.write_uncovered_loop
    by_cases hcond : ((i < c.early.len) && (cur < end_pos)) = true
    · simp only [hcond, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hilt : i.val < c.early.len.val := hcond.1
      have hcur_lt : cur.val < end_pos.val := hcond.2
      have hilt_cap : i.val < (lwE.view c.early.rows).val.length :=
        Nat.lt_of_lt_of_le hilt hok_early.le_len
      rw [lwE.as_ref, bind_ok]
      obtain ⟨run, hrun, hrunv⟩ := ok_of_spec (Slice.index_usize_spec (lwE.view c.early.rows) i hilt_cap)
      have hrun_eq : (lwE.view c.early.rows).val[i.val]'hilt_cap = run := by simpa using hrunv.symm
      rw [hrun, bind_ok]
      have h1v : (1#usize).val = 1 := rfl
      have hcap_ev : (lwE.view c.early.rows).val.length ≤ Usize.max :=
        Slice.length_ineq (lwE.view c.early.rows)
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec
        (UScalar.add_spec (x := i) (y := 1#usize) (by rw [usize_max_eq]; omega))
      by_cases hskip : run.«end» <= cur
      · have hskipv : run.«end».val ≤ cur.val := hskip
        simp only [hskip, ↓reduceIte, hi1, bind_ok]
        apply ih r cur i1 hwf hcap hst hlen hrb hcur (by omega) (by omega) _ hbytes
        intro j hj hl
        by_cases hji : j < i.val
        · exact hprev j hji hl
        · have hjeq : j = i.val := by omega
          subst hjeq; rw [hrun_eq]; exact hskipv
      · simp only [hskip, ↓reduceIte]
        by_cases hstop : run.start >= end_pos
        · have hstopv : end_pos.val ≤ run.start.val := hstop
          simp only [hstop, ↓reduceIte]
          refine ⟨r, cur, rfl, hwf, hcap, hst, hlen, hrb, hcur, ?_, hbytes⟩
          intro p hp1 hp2 hin
          rw [hb_def, inBoard_iff_slice_idx hok_early.le_len] at hin
          obtain ⟨j, hj, h1, h2⟩ := hin
          by_cases hji : j < i.val
          · have := hprev j hji (by have := hok_early.le_len; omega); omega
          · have hm := sliceRunsOk_start_mono hok_early (by omega : i.val ≤ j) hj
            rw [hrun_eq] at hm; omega
        · have hrs_lt : run.start.val < end_pos.val := by have : ¬ end_pos.val ≤ run.start.val := hstop; omega
          simp only [hstop, ↓reduceIte]
          let cur1 : U64 := if run.«end» > cur then run.«end» else cur
          have hcur1_eq : (if run.«end» > cur then ok run.«end» else ok cur) = ok cur1 := by
            by_cases h : run.«end» > cur <;> simp [cur1, h]
          have hcur1v : cur1.val = max cur.val run.«end».val := by
            dsimp only [cur1]; by_cases h : run.«end» > cur
            · have : cur.val < run.«end».val := h; simp only [h, ↓reduceIte]; omega
            · have : ¬ cur.val < run.«end».val := h; simp only [h, ↓reduceIte]; omega
          have hgap_not_in : ∀ p, cur.val ≤ p → p < run.start.val → ¬ inBoard b p := by
            intro p hp1 hp2 hin
            rw [hb_def, inBoard_iff_slice_idx hok_early.le_len] at hin
            obtain ⟨j, hj, h1, h2⟩ := hin
            by_cases hji : j < i.val
            · have := hprev j hji (by have := hok_early.le_len; omega); omega
            · have hm := sliceRunsOk_start_mono hok_early (by omega : i.val ≤ j) hj
              rw [hrun_eq] at hm; omega
          have hrun_in : ∀ p, run.start.val ≤ p → p < run.«end».val → inBoard b p := by
            intro p hp1 hp2
            rw [hb_def, inBoard_iff_slice_idx hok_early.le_len]
            exact ⟨i.val, hilt, by rw [hrun_eq]; exact hp1, by rw [hrun_eq]; exact hp2⟩
          have hrun_ord : run.start.val < run.«end».val := by
            have := (hok_early.bounds i.val hilt).2.1; rwa [hrun_eq] at this
          have hr1_step := arrive_write_uncovered_bytes_spec_gap lwB lwE c start_pos data end_pos
            r cur cur1 run hwf_buf hfit hstart_ge hendv hdata_us hwf hcap hst hlen hrb hcur hbytes
            hcur_lt hrs_lt hrun_ord hgap_not_in hrun_in hcur1v
          obtain ⟨r1, hr1, hwf1, hcap1, hst1, hlen1, hrb1, hbytes1⟩ := hr1_step
          rw [hr1, bind_ok, hcur1_eq, bind_ok, hi1, bind_ok]
          apply ih r1 cur1 i1 hwf1 hcap1 hst1 hlen1 hrb1 (by omega) (by omega) (by omega) _ hbytes1
          intro j hj hl
          by_cases hji : j < i.val
          · have := hprev j hji hl; omega
          · have hjeq : j = i.val := by omega
            subst hjeq; rw [hrun_eq]; omega
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      refine ⟨r, cur, rfl, hwf, hcap, hst, hlen, hrb, hcur, ?_, hbytes⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and_or, not_lt] at hcond
      intro p hp1 hp2 hin
      rcases hcond with hge_i | hge_c
      · rw [hb_def, inBoard_iff_slice_idx hok_early.le_len] at hin
        obtain ⟨j, hj, _, h2⟩ := hin
        have hge_iv : c.early.len.val ≤ i.val := hge_i
        have := hprev j (by omega) (by have := hok_early.le_len; omega); omega
      · have hge_cv : end_pos.val ≤ cur.val := hge_c; omega

theorem arrive_write_uncovered_bytes_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (start_pos : U64) (data : Slice U8) (lo hi : Nat)
    (hwf_buf : RingWf lwB c.recv_buffer)
    (hinv_early : RunsInv lwE c.early lo hi)
    (hstart_ge : c.recv.next.val ≤ start_pos.val)
    (hfit : (start_pos.val - c.recv.next.val) + data.length ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hend_u64 : start_pos.val + data.length ≤ U64.max) :
    ∃ c', arrive.Conn.write_uncovered bR bM eR eM c start_pos data = ok c' ∧
      c' = { c with recv_buffer := c'.recv_buffer } ∧
      RingWf lwB c'.recv_buffer ∧
      (lwB.view c'.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length ∧
      c'.recv_buffer.start = c.recv_buffer.start ∧
      c'.recv_buffer.len = c.recv_buffer.len ∧
      ringBytes lwB c'.recv_buffer = ringBytes lwB c.recv_buffer ∧
      (∀ k, k < c.recv_buffer.len.val → ringByteAt lwB c'.recv_buffer k = ringByteAt lwB c.recv_buffer k) ∧
      (∀ k, k < (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val →
        let p := c.recv.next.val + k
        ringByteAt lwB c'.recv_buffer (c.recv_buffer.len.val + k) =
          if start_pos.val ≤ p ∧ p < start_pos.val + data.length ∧
              ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) p then
            UInt8.ofNat (data.val.getD (p - start_pos.val) 0#u8).val
          else
            ringByteAt lwB c.recv_buffer (c.recv_buffer.len.val + k)) := by
  classical
  unfold arrive.Conn.write_uncovered
  simp only [lift, bind_ok]
  have hlen64 : (UScalar.cast .U64 (Slice.len data)).val = data.length := by
    rw [cast_usize_u64, Slice.len_val]
  obtain ⟨end_pos, hend, hendv⟩ := ok_of_spec
    (UScalar.add_spec (x := start_pos) (y := UScalar.cast .U64 (Slice.len data))
      (by rw [u64_max_eq, hlen64]; exact hend_u64))
  rw [hend, bind_ok]
  have hnb : Usize.numBits = UScalarTy.Usize.numBits := by simp [Usize.numBits, UScalarTy.numBits]
  have hdata_us : data.length ≤ Usize.max := by
    have := (Slice.len data).hBounds; rw [Slice.len_val] at this; rw [Usize.max_def, hnb]; omega
  have hloop := arrive_write_uncovered_bytes_spec_loop lwB lwE c start_pos data end_pos lo hi
    hwf_buf hinv_early hstart_ge hfit (by rw [hendv, hlen64]) hdata_us
  set b := boardOf (lwE.view c.early.rows) c.early.len with hb_def
  set cap := (lwB.view c.recv_buffer.storage).length
  set blen := c.recv_buffer.len.val
  have hok_early : SliceRunsOk (lwE.view c.early.rows).val c.early.len.val lo hi :=
    runsInv_to_sliceRunsOk hinv_early
  have h0v : (0#usize).val = 0 := rfl
  obtain ⟨r, cur, hlp, hwf_r, hcap_r, hst_r, hlen_r, hrb_r, hcur_ge, htail_not_in, hbytes_r⟩ :=
    hloop c.early.len.val c.recv_buffer start_pos 0#usize hwf_buf rfl rfl rfl rfl
      (Nat.le_refl _) (Nat.zero_le _) (by omega) (fun _ hj _ => by omega)
      (fun k _ => by
        have hf : ¬ (start_pos.val ≤ c.recv.next.val + k ∧ c.recv.next.val + k < min start_pos.val end_pos.val ∧
            ¬ inBoard b (c.recv.next.val + k)) := by omega
        simp only [hf, ↓reduceIte])
  simp only [hlp, bind_ok, uncurry_apply_pair]
  have hbuf_eq : ∀ r_fin, RingWf lwB r_fin → r_fin.len = c.recv_buffer.len →
      ringBytes lwB r_fin = ringBytes lwB c.recv_buffer →
      ∀ k, k < blen → ringByteAt lwB r_fin k = ringByteAt lwB c.recv_buffer k := by
    intro r_fin hwf_f hlen_f hrb_f k hk
    have h1 := (ringByteAt_eq_of_ringBytes_getElem? lwB r_fin hwf_f (by rw [hlen_f]; exact hk)).1.symm
    have h2 := (ringByteAt_eq_of_ringBytes_getElem? lwB c.recv_buffer hwf_buf hk).1
    have hget_eq := Option.some.inj (h1.trans (by rw [hrb_f]; exact h2))
    unfold ringByteAt
    have hpos1 : (lwB.view r_fin.storage).length ≠ 0 := by have := hwf_f.2.1; rw [hlen_f] at this; dsimp only [blen] at hk; omega
    have hpos2 : (lwB.view c.recv_buffer.storage).length ≠ 0 := by have := hwf_buf.2.1; dsimp only [blen] at hk; omega
    simp only [hpos1, hpos2, ↓reduceIte, hget_eq]
  by_cases htail : cur < end_pos
  · have htailv : cur.val < end_pos.val := htail
    simp only [htail, ↓reduceIte]
    obtain ⟨j2, hj2, hj2v, -⟩ := ok_of_spec (UScalar.sub_spec (x := cur) (y := c.recv.next) (by omega))
    obtain ⟨j3, hj3, hj3v, -⟩ := ok_of_spec (UScalar.sub_spec (x := cur) (y := start_pos) hcur_ge)
    have hj2c : (UScalar.cast .Usize j2).val = j2.val := cast_u64_usize j2 (by have := hwf_buf.1; omega)
    have hj3c : (UScalar.cast .Usize j3).val = j3.val := cast_u64_usize j3 (by omega)
    obtain ⟨s, hs, hsv, hsl⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
        { start := UScalar.cast .Usize j3 } data (by dsimp only; omega))
    dsimp only at hsv hsl
    obtain ⟨r1, hr1, hwf1, hcap1, hst1, hlen1, hrb1, -, hwr1, hrem1⟩ :=
      ringByteAt_write_at_spec lwB r (UScalar.cast .Usize j2) s hwf_r (by rw [hcap_r, hlen_r]; omega)
    simp only [hj2, hj3, lift, Slice.index_SliceIndexRangeFromUsizeSliceInst, hs, hr1, bind_ok]
    refine ⟨{ c with recv_buffer := r1 }, rfl, rfl,
      hwf1, hcap1.trans hcap_r, hst1.trans hst_r, hlen1.trans hlen_r, hrb1.trans hrb_r,
      hbuf_eq r1 hwf1 (hlen1.trans hlen_r) (hrb1.trans hrb_r), fun k hk => ?_⟩
    dsimp only
    by_cases hin_tail : cur.val ≤ c.recv.next.val + k ∧ c.recv.next.val + k < end_pos.val
    · have hnot_in := htail_not_in (c.recv.next.val + k) hin_tail.1 hin_tail.2
      have hcond_t : start_pos.val ≤ c.recv.next.val + k ∧ c.recv.next.val + k < start_pos.val + data.length ∧
          ¬ inBoard b (c.recv.next.val + k) := ⟨by omega, by omega, hnot_in⟩
      simp only [hcond_t, and_self, ↓reduceIte]
      set j_off := c.recv.next.val + k - cur.val
      have hj_off_lt : j_off < s.length := by omega
      have hidx_eq : blen + k = r.len.val + (UScalar.cast .Usize j2).val + j_off := by rw [hlen_r]; omega
      rw [hidx_eq, hwr1 j_off hj_off_lt]
      congr 1
      have hd_len : data.val.length = data.length := rfl
      rw [List.getD_eq_getElem _ _ hj_off_lt, List.getD_eq_getElem _ _ (by omega : c.recv.next.val + k - start_pos.val < data.val.length)]
      have hget_s : s.val[j_off]? = data.val[c.recv.next.val + k - start_pos.val]? := by
        rw [hsv, List.getElem?_drop]; congr 1; omega
      rw [List.getElem?_eq_getElem hj_off_lt, List.getElem?_eq_getElem (by omega : c.recv.next.val + k - start_pos.val < data.val.length)] at hget_s
      rw [Option.some.inj hget_s]
    · have hrem_eq : ringByteAt lwB r1 (blen + k) = ringByteAt lwB r (blen + k) := by
        dsimp only [blen]; rw [← hlen_r]; exact hrem1 k (by rw [hcap_r, hlen_r]; exact hk) (by omega)
      rw [hrem_eq, hbytes_r k hk]
      have hiff : (start_pos.val ≤ c.recv.next.val + k ∧ c.recv.next.val + k < min cur.val end_pos.val ∧ ¬ inBoard b (c.recv.next.val + k)) ↔
          (start_pos.val ≤ c.recv.next.val + k ∧ c.recv.next.val + k < start_pos.val + data.length ∧ ¬ inBoard b (c.recv.next.val + k)) := by
        constructor <;> rintro ⟨a, h_b, c_⟩ <;> exact ⟨a, by omega, c_⟩
      simp only [hiff]
  · have hge_end : end_pos.val ≤ cur.val := by have : ¬ cur.val < end_pos.val := htail; omega
    simp only [htail, ↓reduceIte]
    refine ⟨{ c with recv_buffer := r }, rfl, rfl,
      hwf_r, hcap_r, hst_r, hlen_r, hrb_r, hbuf_eq r hwf_r hlen_r hrb_r, fun k hk => ?_⟩
    dsimp only
    rw [hbytes_r k hk]
    have hmin : min cur.val end_pos.val = start_pos.val + data.length := by omega
    rw [hmin]

theorem arrive_join_early_held_bytes_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (lo hi : Nat)
    (hwf_buf : RingWf lwB c.recv_buffer)
    (hinv_early : RunsInv lwE c.early lo hi)
    (hnext_le : c.recv.next.val ≤ hi)
    (hhi_room : hi - c.recv.next.val ≤ (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val) :
    ∃ c', arrive.Conn.join_early_held bR bM eR eM c =
        (if c'.recv.next = c.recv_cold.early_fin ∧ c'.recv.next < c.recv.edge
          then arrive.Conn.arrive_fin bR bM eR eM c' else ok c') ∧
      c' = { c with
        incarnation.ack_owed := true, incarnation.cold_mask := c'.cold_mask,
        incarnation.recv.next := c'.recv.next, recv_buffer := c'.recv_buffer, early := c'.early } ∧
      RingWf lwB c'.recv_buffer ∧
      c'.recv_buffer.storage = c.recv_buffer.storage ∧
      c'.recv_buffer.start = c.recv_buffer.start ∧
      RunsInv lwE c'.early c'.recv.next.val hi ∧
      (lwE.view c'.early.rows).length = (lwE.view c.early.rows).length ∧
      c.recv.next.val ≤ c'.recv.next.val ∧ c'.recv.next.val ≤ hi ∧
      c'.recv_buffer.len.val = c.recv_buffer.len.val + (c'.recv.next.val - c.recv.next.val) ∧
      (∀ k, ringByteAt lwB c'.recv_buffer k = ringByteAt lwB c.recv_buffer k) ∧
      (∀ p, c.recv.next.val ≤ p → p < c'.recv.next.val →
        inBoard (boardOf (lwE.view c.early.rows) c.early.len) p) ∧
      (¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c'.recv.next.val) ∧
      (∀ p, inBoard (boardOf (lwE.view c'.early.rows) c'.early.len) p ↔
        (inBoard (boardOf (lwE.view c.early.rows) c.early.len) p ∧ c'.recv.next.val ≤ p)) := by
  unfold arrive.Conn.join_early_held
  obtain ⟨end_, r, hreach, hcap_r, hle_next, hle_hi, hinv_r, hcov, hnot_end, hmem_r⟩ :=
    assemble_runs_reached_mem_spec lwE c.early c.recv.next lo hi hinv_early hnext_le
  simp only [hreach, bind_ok, uncurry_apply_pair]
  have hkc := fun (x : conn.Conn B E) {α : Type} (t u : Result α) => join_kept_cond c x end_ (α := α) t u
  by_cases hgt : end_ > c.recv.next
  · have hgtv : c.recv.next.val < end_.val := hgt
    simp only [hgt, ↓reduceIte]
    obtain ⟨diff, hdiff, hdiffv, -⟩ := ok_of_spec (UScalar.sub_spec (x := end_) (y := c.recv.next) (by omega))
    have hcast : (UScalar.cast .Usize diff).val = diff.val := cast_u64_usize diff (by have := hwf_buf.1; omega)
    obtain ⟨r1, hr1, hr1_st, hr1_start, hr1_wf, hr1_len⟩ :=
      ring_extend_spec lwB c.recv_buffer (UScalar.cast .Usize diff) hwf_buf
    set c1 := { c with incarnation.ack_owed := true, incarnation.recv.next := end_, recv_buffer := r1, early := r }
    obtain ⟨c', hc', hc'eq, -⟩ := refresh_cold_mask_spec bR bM eR eM c1
    dsimp only [c1] at hc'
    simp only [hdiff, lift, hr1, hc', bind_ok]
    refine ⟨c', hkc c' _ _ (by rw [hc'eq]) (by rw [hc'eq]) (by rw [hc'eq]), by rw [hc'eq], by rw [hc'eq]; exact hr1_wf, by rw [hc'eq]; exact hr1_st,
      by rw [hc'eq]; exact hr1_start, by rw [hc'eq]; exact hinv_r, by rw [hc'eq]; exact hcap_r,
      by rw [hc'eq]; exact hle_next, by rw [hc'eq]; exact hle_hi,
      by rw [hc'eq]; show r1.len.val = c.recv_buffer.len.val + (end_.val - c.recv.next.val); omega,
      fun k => ringByteAt_of_storage_eq lwB c'.recv_buffer c.recv_buffer k (by rw [hc'eq]; exact hr1_st) (by rw [hc'eq]; exact hr1_start),
      by rw [hc'eq]; exact hcov, by rw [hc'eq]; exact hnot_end, by rw [hc'eq]; exact hmem_r⟩
  · simp only [hgt, ↓reduceIte]
    have heq : end_.val = c.recv.next.val := by have : ¬ c.recv.next.val < end_.val := hgt; omega
    have hinv_r' : RunsInv lwE r c.recv.next.val hi := by rw [← heq]; exact hinv_r
    have heq' : c.recv.next = end_ := UScalar.eq_of_val_eq heq.symm
    exact ⟨{ c with incarnation.ack_owed := true, early := r },
      by rw [bind_ok]; exact hkc _ _ _ rfl rfl heq', rfl,
      hwf_buf, rfl, rfl, hinv_r', hcap_r, Nat.le_refl _, hnext_le, by simp, fun _ => rfl,
      fun p h1 h2 => by
        change p < c.recv.next.val at h2
        exact (Nat.not_lt_of_ge h1 h2).elim,
      by rw [← heq]; exact hnot_end, by intro p; rw [← heq]; exact hmem_r p⟩

theorem arrive_note_urgent_exact_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (seg : arrive.Seg) (base : U64)
    (hcap : c.recv_buffer.len.val ≤ Usize.max / 2) (hbase : base.val < 2 ^ 62) :
    let held : Nat := c.recv_buffer.len.val + (if c.recv.fin then 1 else 0)
    let cons : Nat := c.recv.next.val - held
    let up : Nat := TcpLayerAcceptable.lifted base.val ((seg.seq.val + seg.urgent.val) % 4294967296)
    let newUrg : Nat := max c.recv.urgent.val up
    let notify : Bool := decide (cons < up) && ((!c.recv_cold.urgent_signaled) || decide (c.recv.urgent.val < up))
    ∃ c', arrive.Conn.note_urgent bR bM eR eM c seg base = ok c' ∧
      c' = { c with
        incarnation.recv.urgent := c'.recv.urgent
        reports := c'.reports, incarnation.recv_cold := c'.recv_cold, incarnation.cold_mask := c'.cold_mask } ∧
      c'.recv_cold.consumed.val = cons ∧
      c'.recv.urgent.val = newUrg ∧
      c'.recv_cold.urgent_signaled = (notify || c.recv_cold.urgent_signaled) ∧
      (notify = true →
        c'.reports = { c.reports with urgent := true, urgent_remaining := c'.reports.urgent_remaining, pending := true } ∧
        c'.reports.urgent_remaining.val = newUrg - cons) ∧
      (notify = false → c'.reports = c.reports) := by
  intro held cons up newUrg notify
  unfold arrive.Conn.note_urgent
  simp only [lift, bind_ok]
  have hb_len : (UScalar.cast .U64 c.recv_buffer.len).val = c.recv_buffer.len.val := cast_usize_u64 _
  have hb_fin : (UScalar.cast_fromBool .U64 c.recv.fin).val = if c.recv.fin then 1 else 0 := by
    cases c.recv.fin <;> rfl
  have h64 : UScalar.max .U64 = 2 ^ 64 - 1 := by
    simp only [u64_max_eq, U64.max_def, U64.numBits, UScalarTy.numBits]
  have husize_le : Usize.max ≤ 2 ^ 64 - 1 := by
    have h := usize_max_le_u64_max; simp only [U64.max_def, U64.numBits, UScalarTy.numBits] at h; exact h
  obtain ⟨h_u64, hh_u64, hh_v⟩ := ok_of_spec
    (UScalar.add_spec (x := UScalar.cast .U64 c.recv_buffer.len)
      (y := UScalar.cast_fromBool .U64 c.recv.fin)
      (by rw [h64, hb_len, hb_fin]; cases h : c.recv.fin <;> simp only [h, Bool.false_eq_true, ↓reduceIte] <;> omega))
  have hh_eq : h_u64.val = held := by rw [hh_v, hb_len, hb_fin]
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (sub0_spec c.recv.next h_u64)
  have hi2_eq : i2.val = cons := by rw [hi2v, hh_eq]
  set i4 := core.num.U32.wrapping_add seg.seq (UScalar.cast .U32 seg.urgent)
  have hi4v : i4.val = (seg.seq.val + seg.urgent.val) % 4294967296 := by
    have hu16 : (UScalar.cast .U32 seg.urgent).val = seg.urgent.val := by
      rw [UScalar.cast_val_eq]
      have hlt : seg.urgent.val < 2 ^ 32 := Nat.lt_trans seg.urgent.bv.isLt (by decide)
      exact Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using hlt)
    simp only [i4, core.num.U32.wrapping_add, UScalar.wrapping_add, UScalar.val, BitVec.toNat_add, hu16]; rfl
  obtain ⟨up_u, hup, hupv⟩ := ok_of_spec (lift_seq_spec base i4 hbase)
  have hup_eq : up_u.val = up := by rw [hupv, hi4v]
  rw [hh_u64, bind_ok, hi2, bind_ok, hup, bind_ok]
  let i5 : U64 := if up_u > c.recv.urgent then up_u else c.recv.urgent
  have hi5_eq : (if up_u > c.recv.urgent then ok up_u else ok c.recv.urgent) = ok i5 := by
    by_cases h : up_u > c.recv.urgent <;> simp [i5, h]
  have hi5_val : i5.val = newUrg := by
    dsimp only [i5, newUrg]; by_cases h : up_u > c.recv.urgent
    · have : c.recv.urgent.val < up_u.val := h; simp only [h, ↓reduceIte]; omega
    · have : ¬ c.recv.urgent.val < up_u.val := h; simp only [h, ↓reduceIte]; omega
  rw [hi5_eq, bind_ok]
  by_cases hgt : up_u > i2
  · have hgtv : cons < up := by have : i2.val < up_u.val := hgt; omega
    simp only [hgt, ↓reduceIte]
    by_cases hnot : (decide (¬ c.recv_cold.urgent_signaled = true) || decide (up_u > c.recv.urgent)) = true
    · have hnot_eq : notify = true := by
        simp only [notify, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hnot
        refine ⟨hgtv, ?_⟩
        rcases hnot with hn | hlt
        · left; cases hs : c.recv_cold.urgent_signaled <;> simp [hs] at hn ⊢
        · right; have : c.recv.urgent.val < up_u.val := hlt; omega
      simp only [hnot, ↓reduceIte]
      obtain ⟨i6, hi6, hi6v, -⟩ := ok_of_spec (UScalar.sub_spec (x := i5) (y := i2) (by omega))
      rw [hi6, bind_ok]
      obtain ⟨c', hc', hceq, -⟩ := refresh_cold_mask_spec bR bM eR eM
        { c with
          incarnation.recv.urgent := i5
          reports := { c.reports with urgent := true, urgent_remaining := i6, pending := true }
          incarnation.recv_cold := { c.recv_cold with consumed := i2, urgent_signaled := true } }
      refine ⟨c', hc', by rw [hceq], by rw [hceq]; exact hi2_eq, by rw [hceq]; exact hi5_val,
        by rw [hceq, hnot_eq]; rfl,
        fun _ => ⟨by rw [hceq], by rw [hceq]; dsimp only; omega⟩,
        fun hf => by rw [hnot_eq] at hf; cases hf⟩
    · have hnot_eq : notify = false := by
        simp only [notify, hgtv, decide_true, Bool.true_and]
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hnot
        have hs : c.recv_cold.urgent_signaled = true := by
          cases h : c.recv_cold.urgent_signaled <;> simp [h] at hnot ⊢
        have hle : ¬ (c.recv.urgent.val < up) := fun hlt => hnot.2 (by show c.recv.urgent.val < up_u.val; omega)
        simp [hs, hle]
      simp only [hnot, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, rfl, hi2_eq, hi5_val, by rw [hnot_eq]; simp,
        (fun ht => by rw [hnot_eq] at ht; cases ht), fun _ => rfl⟩
  · have hnot_eq : notify = false := by
      have hle : ¬ (cons < up) := by have : ¬ i2.val < up_u.val := hgt; omega
      simp [notify, hle]
    simp only [hgt, ↓reduceIte]
    exact ⟨_, rfl, rfl, hi2_eq, hi5_val, by rw [hnot_eq]; simp,
      (fun ht => by rw [hnot_eq] at ht; cases ht), fun _ => rfl⟩

#print axioms arrive_write_uncovered_bytes_spec
#print axioms arrive_join_early_held_bytes_spec
#print axioms arrive_note_urgent_exact_spec

end TcpLayerTopDataRunsMem
