import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.Segment.Out.BeginEstablishedTotal
import TcpLayer.Effect.Ring.RunAt
import TcpLayer.Effect.Ring.Write
import TcpLayer.Effect.Ring.WriteAt
import TcpLayer.Effect.Ring.CopyIntoFree
import TcpLayer.Effect.Output.CopyText

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRing

open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok)
open TcpLayerAcceptable (ok_of_spec)

/-- A bounded span of a lawful send ring always yields the native pair
of reader slices, including the span that wraps at the end of storage. -/
theorem ring_run_at_spec {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B) (offset count : Usize)
    (wf : RingWf lw r) (span : offset.val + count.val ≤ r.len.val) :
    ∃ first second, ring.Ring.run_at bR bM r offset count = ok (first, second) ∧
      first.length + second.length = count.val := by
  have total : ∃ first second, ring.Ring.run_at bR bM r offset count = ok (first, second) := by
    by_cases empty : count = 0#usize
    · exact ⟨_, _, (TcpEffect.run_at_effect bR bM r offset count _).mpr
        (.empty (lw.as_ref r.storage) empty)⟩
    · set storage := lw.view r.storage with storageEq
      set capacity := Slice.len storage
      have cap : capacity.val = storage.length := Slice.len_val _
      obtain ⟨capSmall, lenFits, startFits, _⟩ := wf
      rw [← storageEq] at capSmall lenFits startFits
      have nonempty : 0 < count.val := by
        by_contra zero
        have zeroValue : (0#usize).val = 0 := rfl
        exact empty (UScalar.eq_of_val_eq (by omega))
      have capPos : 0 < capacity.val := by omega
      have start : r.start.val < capacity.val := by
        rw [cap]
        exact startFits (by omega)
      obtain ⟨at0, addOffset, at0Value⟩ := ok_of_spec (UScalar.add_spec (x := r.start)
        (y := offset) (by rw [usize_max_eq]; omega))
      obtain ⟨at1, wrapped, _, at1Bound⟩ := TcpEffect.wrap_mod at0 capacity capPos (by omega)
      obtain ⟨finish, addCount, finishValue⟩ := ok_of_spec (UScalar.add_spec (x := at1)
        (y := count) (by rw [usize_max_eq]; omega))
      by_cases fits : finish ≤ capacity
      · have bound : finish.val ≤ storage.length := by rw [← cap]; exact fits
        obtain ⟨first, read, _, _⟩ := ok_of_spec
          (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
            { start := at1, «end» := finish } storage (by change at1.val ≤ finish.val; omega) bound)
        exact ⟨first, _, (TcpEffect.run_at_effect bR bM r offset count _).mpr
          (.whole (lw.as_ref r.storage) empty addOffset wrapped addCount fits
            (by simpa only [Slice.index_SliceIndexRangeUsizeSliceInst] using read))⟩
      · have bound : capacity.val ≤ finish.val := by
          exact Nat.le_of_lt (Nat.lt_of_not_ge fits)
        obtain ⟨rest, subtract, restValue, _⟩ := ok_of_spec
          (UScalar.sub_spec (x := finish) (y := capacity) bound)
        obtain ⟨first, readFirst, _, _⟩ := ok_of_spec
          (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
            { start := at1 } storage (by change at1.val ≤ storage.length; omega))
        obtain ⟨second, readSecond, _, _⟩ := ok_of_spec
          (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
            { «end» := rest } storage (by change rest.val ≤ storage.length; omega))
        exact ⟨first, second, (TcpEffect.run_at_effect bR bM r offset count _).mpr
          (.split (lw.as_ref r.storage) empty addOffset wrapped addCount fits
            (by simpa only [Slice.index_SliceIndexRangeFromUsizeSliceInst] using readFirst) subtract
            (by simpa only [Slice.index_SliceIndexRangeToUsizeSliceInst] using readSecond))⟩
  obtain ⟨first, second, run⟩ := total
  obtain ⟨_, _, length, _⟩ := TcpLayerSegmentOut.run_at_facts bR bM r offset count first second run
  exact ⟨first, second, run, length⟩

#print axioms ring_run_at_spec

/-- The native writer copies the whole bounded payload and computes its
checksum in the same pass, even when the send ring wraps. -/
theorem copy_text_total {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM) (row : conn.Conn B E)
    (sum : fictionet_codec.checksum.Internet) (offset : Usize) (out : Slice U8)
    (wf : RingWf lw row.send_buffer) (span : offset.val + out.length ≤ row.send_buffer.len.val)
    (bounded : out.length + 8 ≤ Usize.max) :
    ∃ sum' out', output.Conn.copy_text bR bM eR eM row sum offset out = ok (sum', out') ∧
      out'.length = out.length ∧ sum' = out'.val.foldl CodecMeaning.ibyte sum := by
  have total : ∃ sum' out', output.Conn.copy_text bR bM eR eM row sum offset out = ok (sum', out') := by
    obtain ⟨first, second, run, spanLength⟩ :=
      ring_run_at_spec lw row.send_buffer offset (Slice.len out) wf (by rwa [Slice.len_val])
    rw [Slice.len_val] at spanLength
    obtain ⟨⟨lead, putPrefix⟩, prefixRead, _, prefixLength, putPrefixValue⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := Slice.len first } out
        (by rw [Slice.len_val]; omega))
    have prefixSize : first.val.length = lead.val.length := by
      change first.length = lead.length
      simpa only [Slice.len_val] using prefixLength.symm
    obtain ⟨⟨_, sum1, filledPrefix⟩, prefixCopy, hcopied1⟩ :=
      ok_of_spec (CodecMeaning.copy_spec sum first lead prefixSize (by
        change first.length + 8 ≤ Usize.max
        omega))
    have slice1 : core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice U8) out { «end» := Slice.len first } =
        ok (lead, putPrefix) := by
      simpa only [Slice.index_mut_SliceIndexRangeToUsizeSliceInst] using prefixRead
    have checkedEmpty : core.slice.Slice.is_empty second = ok (decide (second.length = 0)) := rfl
    by_cases noSecond : second.length = 0
    · have hempty : core.slice.Slice.is_empty second = ok true := by
        simp [noSecond]
      exact ⟨sum1, putPrefix filledPrefix,
        (TcpEffect.copy_text_effect bR bM eR eM row sum offset out _).mpr
          (.single run slice1 prefixCopy hempty)⟩
    · have hnonempty : core.slice.Slice.is_empty second = ok false := by
        simp [noSecond]
      have sameLength : (putPrefix filledPrefix).length = out.length := by
        change (putPrefix filledPrefix).val.length = out.val.length
        rw [putPrefixValue, setSlice_length]
      obtain ⟨⟨suffix, putSuffix⟩, suffixRead, _, suffixLength, _⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := Slice.len first }
          (putPrefix filledPrefix) (by rw [sameLength, Slice.len_val]; omega))
      have suffixSize : second.val.length = suffix.val.length := by
        change second.length = suffix.length
        simp only [sameLength, Slice.len_val] at suffixLength
        omega
      obtain ⟨⟨_, sum2, filledSuffix⟩, suffixCopy, hcopied2⟩ :=
        ok_of_spec (CodecMeaning.copy_spec sum1 second suffix suffixSize (by
          change second.length + 8 ≤ Usize.max
          omega))
      have slice2 : core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeFromUsizeSlice U8) (putPrefix filledPrefix)
          { start := Slice.len first } = ok (suffix, putSuffix) := by
        simpa only [Slice.index_mut_SliceIndexRangeFromUsizeSliceInst] using suffixRead
      exact ⟨sum2, putSuffix filledSuffix,
        (TcpEffect.copy_text_effect bR bM eR eM row sum offset out _).mpr
          (.wrapped run slice1 prefixCopy hnonempty slice2 suffixCopy)⟩
  obtain ⟨sum', out', run⟩ := total
  obtain ⟨_, _, _, length, computed⟩ :=
    TcpLayerSegmentOut.copy_text_facts bR bM eR eM row sum offset out sum' out' bounded run
  exact ⟨sum', out', run, length, computed⟩

#print axioms copy_text_total

theorem ring_read_at_zero_spec {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B) (out : Slice U8)
    (hwf : RingWf lw r) (hle : out.length ≤ r.len.val) :
    ∃ out', ring.Ring.read_at bR bM r 0#usize out = ok out' ∧
      out'.length = out.length ∧
      out'.val = (ringBytes lw r).take out.length := by
  have hfit : (0#usize).val + out.length ≤ (lw.view r.storage).length := by
    have h0 : (0#usize).val = 0 := rfl
    have := hwf.2.1; omega
  obtain ⟨out', hr, hlen, hval⟩ := ring_read_at_spec lw r 0#usize out hwf hfit
  refine ⟨out', hr, hlen, ?_⟩
  rw [hval, ringBytes, ringSlice_take, Nat.min_eq_left hle]
  have h0 : (0#usize).val = 0 := rfl
  rw [h0, Nat.add_zero]

/-! ## `ring.Ring.write` -/

theorem ring_write_spec {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B) (data : Slice U8) (hwf : RingWf lw r) :
    ∃ taken r', ring.Ring.write bR bM r data = ok (taken, r') ∧
      RingWf lw r' ∧
      (lw.view r'.storage).length = (lw.view r.storage).length ∧
      taken.val = min data.length ((lw.view r.storage).length - r.len.val) ∧
      r'.start = r.start ∧
      r'.len.val = r.len.val + taken.val ∧
      ringBytes lw r' = ringBytes lw r ++ data.val.take taken.val ∧
      (∀ k, taken.val ≤ k → k < (lw.view r.storage).length - r.len.val →
        (lw.view r'.storage).val[(r.start.val + r.len.val + k) % (lw.view r.storage).length]? =
          (lw.view r.storage).val[(r.start.val + r.len.val + k) % (lw.view r.storage).length]?) := by
  set st := lw.view r.storage with hst_def
  set cap := Slice.len st with hcap_def
  have hcapv : cap.val = st.length := Slice.len_val _
  obtain ⟨hwf_cap, hwf_len, hwf_pos, hwf_zero⟩ := hwf
  rw [← hst_def] at hwf_cap hwf_len hwf_pos hwf_zero
  by_cases hcap0 : cap = 0#usize
  · have hst0 : st.length = 0 := by
      have h0 : (0#usize).val = 0 := rfl
      have := congrArg UScalar.val hcap0; omega
    refine ⟨0#usize, r, (TcpEffect.write_effect bR bM r data _).mpr
      (.empty (lw.as_ref r.storage) hcap0), ⟨hwf_cap, hwf_len, hwf_pos, hwf_zero⟩, rfl, by simp [hst0], rfl,
      by simp, by simp [ringBytes, ringSlice, show st.val.length = 0 from hst0],
      fun _ _ hk => by omega⟩
  · have hcap_pos : 0 < st.length := by
      have h0 : (0#usize).val = 0 := rfl
      by_contra hc; apply hcap0; apply UScalar.eq_of_val_eq; omega
    have hst_lt : r.start.val < st.length := hwf_pos hcap_pos
    obtain ⟨rm, hrm, hrmv, -⟩ := ok_of_spec
      (UScalar.sub_spec (x := cap) (y := r.len) (by omega))
    let cnt : Usize := if Slice.len data < rm then Slice.len data else rm
    have hcntv : cnt.val = min data.length (st.length - r.len.val) := by
      by_cases h : Slice.len data < rm
      · have hdl := Slice.len_val data
        have : (Slice.len data).val < rm.val := h
        simp only [cnt, h, ↓reduceIte]; omega
      · have hdl := Slice.len_val data
        have : ¬ (Slice.len data).val < rm.val := h
        simp only [cnt, h, ↓reduceIte]; omega
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec
      (UScalar.add_spec (x := r.start) (y := r.len) (by rw [usize_max_eq]; omega))
    obtain ⟨at_, hat_, hatv, hatlt⟩ := TcpEffect.wrap_mod i1 cap (by omega) (by omega)
    obtain ⟨i2, hi2, hi2v, -⟩ := ok_of_spec
      (UScalar.sub_spec (x := cap) (y := at_) (by omega))
    let first : Usize := if cnt < i2 then cnt else i2
    have hfirstv : first.val = min cnt.val (st.length - at_.val) := by
      by_cases h : cnt < i2
      · have : cnt.val < i2.val := h; simp only [first, h, ↓reduceIte]; omega
      · have : ¬ cnt.val < i2.val := h; simp only [first, h, ↓reduceIte]; omega
    obtain ⟨back0, hmut0, hback0⟩ := lw.as_mut r.storage
    obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec
      (UScalar.add_spec (x := at_) (y := first) (by rw [usize_max_eq]; omega))
    have hat_lt_st : at_.val < st.length := by omega
    have hi3_le : i3.val ≤ st.length :=
      calc i3.val = at_.val + first.val := hi3v
        _ ≤ at_.val + (st.length - at_.val) := Nat.add_le_add_left (by rw [hfirstv]; exact Nat.min_le_right _ _) _
        _ = st.length := Nat.add_sub_of_le (Nat.le_of_lt hat_lt_st)
    obtain ⟨⟨s2, back_s2⟩, hs2, hs2v, hs2l, hback_s2⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
        { start := at_, «end» := i3 } st (by change at_.val ≤ i3.val; rw [hi3v]; exact Nat.le_add_right _ _) (by exact hi3_le))
    dsimp only at hs2v hs2l hback_s2
    obtain ⟨s3, hs3, hs3v, hs3l⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        { «end» := first } data (by dsimp only; omega))
    dsimp only at hs3v hs3l
    obtain ⟨s4, hs4, hs4v⟩ := ok_of_spec
      (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s2 s3 (by omega))
    obtain ⟨lnew, hlnew, hlnewv⟩ := ok_of_spec
      (UScalar.add_spec (x := r.len) (y := cnt) (by rw [usize_max_eq]; omega))
    have hs2' : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8)
        st { start := at_, «end» := i3 } = ok (s2, back_s2) := by
      simp only [Slice.index_mut_SliceIndexRangeUsizeSliceInst, hs2]
    have hs3' : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        data { «end» := first } = ok s3 := by
      simp only [Slice.index_SliceIndexRangeToUsizeSliceInst, hs3]
    set s5 := back_s2 s4 with hs5_def
    have hs5_len : s5.length = st.length := by
      rw [hs5_def, hback_s2, Slice.setSlice!_length]
    have hs5_get : ∀ p, p < st.length →
        s5.val[p]? =
          if at_.val ≤ p ∧ p < at_.val + first.val then data.val[p - at_.val]? else st.val[p]? := by
      intro p hp
      rw [hs5_def, hback_s2, Slice.setSlice!_val, setSlice_getElem? st.val s4.val at_.val p
        (by rw [hs4v]; show at_.val + s3.length ≤ st.length; clear hatv; omega)]
      have hlen4 : s4.val.length = first.val := by rw [hs4v]; exact hs3l
      rw [hlen4]
      split
      · rename_i hcond
        rw [hs4v, hs3v, list_slice_getElem? _ _ _ _ (by omega), Nat.zero_add]
      · rfl
    have hat_eq : at_.val = (r.start.val + r.len.val) % st.length := by rw [hatv, hi1v, hcapv]
    by_cases hlt_fc : first < cnt
    · have hlt_fcv : first.val < cnt.val := hlt_fc
      have hfirst_eq_rem : first.val = st.length - at_.val := by
        rcases Nat.le_total cnt.val (st.length - at_.val) with hle | hle
        · rw [hfirstv, Nat.min_eq_left hle] at hlt_fcv; exact absurd hlt_fcv (Nat.lt_irrefl _)
        · rw [hfirstv, Nat.min_eq_right hle]
      have ht1_view : lw.view (back0 s5) = s5 := hback0 s5 hs5_len
      obtain ⟨back1, hmut1, hback1⟩ := lw.as_mut (back0 s5)
      obtain ⟨i4, hi4, hi4v, -⟩ := ok_of_spec
        (UScalar.sub_spec (x := cnt) (y := first) (by omega))
      obtain ⟨⟨s7, back_s7⟩, hs7, hs7v, hs7l, hback_s7⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
          { «end» := i4 } s5 (by dsimp only; rw [hs5_len]; clear hatv; omega))
      dsimp only at hs7v hs7l hback_s7
      obtain ⟨s8, hs8, hs8v, hs8l⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
          { start := first, «end» := cnt } data (by change first.val ≤ cnt.val; exact Nat.le_of_lt hlt_fcv) (by dsimp only; omega))
      dsimp only at hs8v hs8l
      obtain ⟨s9, hs9, hs9v⟩ := ok_of_spec
        (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s7 s8 (by omega))
      have hs7' : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8)
          (lw.view (back0 s5)) { «end» := i4 } = ok (s7, back_s7) := by
        simp only [ht1_view, Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs7]
      have hs8' : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
          data { start := first, «end» := cnt } = ok s8 := by
        simp only [Slice.index_SliceIndexRangeUsizeSliceInst, hs8]
      set s10 := back_s7 s9 with hs10_def
      have hs10_len : s10.length = st.length := by
        show (back_s7 s9).val.length = st.val.length; rw [hback_s7, setSlice_length]; exact hs5_len
      have hvt : lw.view (back1 s10) = s10 :=
        hback1 s10 (by rw [ht1_view, hs5_len]; exact hs10_len)
      have ht_len : (lw.view (back1 s10)).length = st.length := by rw [hvt]; exact hs10_len
      have ht_get : ∀ p, p < st.length →
          (lw.view (back1 s10)).val[p]? =
            if at_.val ≤ p ∧ p < at_.val + first.val then data.val[p - at_.val]?
            else if p < cnt.val - first.val then data.val[first.val + p]?
            else st.val[p]? := by
        intro p hp
        rw [hvt, hs10_def, hback_s7, setSlice_getElem? s5.val s9.val 0 p
          (by rw [hs9v]; show 0 + s8.length ≤ s5.length; rw [hs5_len]; omega)]
        have hlen9 : s9.val.length = cnt.val - first.val := by rw [hs9v]; exact hs8l
        simp only [Nat.zero_le, true_and, Nat.zero_add, hlen9, Nat.sub_zero]
        by_cases hp1 : at_.val ≤ p ∧ p < at_.val + first.val
        · have hnot2 : ¬ p < cnt.val - first.val := by clear hatv; omega
          simp only [hp1, and_self, ↓reduceIte, hnot2]
          rw [hs5_get p hp]
          simp only [hp1, and_self, ↓reduceIte]
        · simp only [hp1, ↓reduceIte]
          by_cases hp2 : p < cnt.val - first.val
          · simp only [hp2, ↓reduceIte]
            rw [hs9v, hs8v, list_slice_getElem? _ _ _ _ (by omega)]
          · simp only [hp2, ↓reduceIte]
            rw [hs5_get p hp]
            simp only [hp1, ↓reduceIte]
      obtain ⟨hwf', hrb', hrem'⟩ := ring_write_post lw r data (back1 s10) cnt lnew at_.val first.val
        ⟨hwf_cap, hwf_len, hwf_pos, hwf_zero⟩ hcap_pos (by rw [← hst_def, hcntv]; exact Nat.min_le_right _ _)
        (by rw [hcntv]; exact Nat.min_le_left _ _) hlnewv hat_eq hat_lt_st hfirstv ht_len ht_get
      exact ⟨cnt, { r with storage := back1 s10, len := lnew },
        (TcpEffect.write_effect bR bM r data _).mpr
        (.copy (lw.as_ref r.storage) hcap0 hrm rfl hi1 hat_ hi2 rfl hmut0 hi3 hs2' hs3' hs4
          (.wrapped hlt_fc hmut1 hi4 hs7' hs8' hs9) hlnew),
        hwf', ht_len, hcntv, rfl, hlnewv, hrb', hrem'⟩
    · have hfeq : first.val = cnt.val := by have : ¬ first.val < cnt.val := hlt_fc; omega
      have hvt : lw.view (back0 s5) = s5 := hback0 s5 hs5_len
      have ht_len : (lw.view (back0 s5)).length = st.length := by rw [hvt]; exact hs5_len
      have ht_get : ∀ p, p < st.length →
          (lw.view (back0 s5)).val[p]? =
            if at_.val ≤ p ∧ p < at_.val + first.val then data.val[p - at_.val]?
            else if p < cnt.val - first.val then data.val[first.val + p]?
            else st.val[p]? := by
        intro p hp
        rw [hvt, hs5_get p hp]
        have h0 : cnt.val - first.val = 0 := by omega
        simp [h0]
      obtain ⟨hwf', hrb', hrem'⟩ := ring_write_post lw r data (back0 s5) cnt lnew at_.val first.val
        ⟨hwf_cap, hwf_len, hwf_pos, hwf_zero⟩ hcap_pos (by rw [← hst_def, hcntv]; exact Nat.min_le_right _ _)
        (by rw [hcntv]; exact Nat.min_le_left _ _) hlnewv hat_eq hat_lt_st hfirstv ht_len ht_get
      exact ⟨cnt, { r with storage := back0 s5, len := lnew },
        (TcpEffect.write_effect bR bM r data _).mpr
        (.copy (lw.as_ref r.storage) hcap0 hrm rfl hi1 hat_ hi2 rfl hmut0 hi3 hs2' hs3' hs4
          (.whole hlt_fc) hlnew),
        hwf', ht_len, hcntv, rfl, hlnewv, hrb', hrem'⟩

/-! ## `ring.Ring.write_at` -/

theorem ring_write_at_spec {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B) (offset : Usize) (data : Slice U8)
    (hwf : RingWf lw r)
    (hfit : offset.val + data.length ≤ (lw.view r.storage).length - r.len.val) :
    ∃ r', ring.Ring.write_at bR bM r offset data = ok r' ∧
      RingWf lw r' ∧
      (lw.view r'.storage).length = (lw.view r.storage).length ∧
      r'.start = r.start ∧ r'.len = r.len ∧
      ringBytes lw r' = ringBytes lw r ∧
      (∀ j, j < data.length →
        (lw.view r'.storage).val[(r.start.val + r.len.val + offset.val + j) % (lw.view r.storage).length]? =
          data.val[j]?) ∧
      (∀ k, k < (lw.view r.storage).length - r.len.val →
        (k < offset.val ∨ offset.val + data.length ≤ k) →
        (lw.view r'.storage).val[(r.start.val + r.len.val + k) % (lw.view r.storage).length]? =
          (lw.view r.storage).val[(r.start.val + r.len.val + k) % (lw.view r.storage).length]?) := by
  set st := lw.view r.storage with hst_def
  set cap := Slice.len st with hcap_def
  set cnt := Slice.len data with hcnt_def
  have hcapv : cap.val = st.length := Slice.len_val _
  have hcntv : cnt.val = data.length := Slice.len_val _
  obtain ⟨hwf_cap, hwf_len, hwf_pos, hwf_zero⟩ := hwf
  rw [← hst_def] at hwf_cap hwf_len hwf_pos hwf_zero
  by_cases hcnt0 : cnt = 0#usize
  · have hd0 : data.length = 0 := by
      have h0 : (0#usize).val = 0 := rfl
      have := congrArg UScalar.val hcnt0; omega
    exact ⟨r, (TcpEffect.write_at_effect bR bM r offset data r).mpr
      (.empty (lw.as_ref r.storage) hcnt0), ⟨hwf_cap, hwf_len, hwf_pos, hwf_zero⟩, rfl, rfl, rfl, rfl,
      fun _ hj => by omega, fun _ _ _ => rfl⟩
  · have hd_pos : 0 < data.length := by
      have h0 : (0#usize).val = 0 := rfl
      by_contra hc; apply hcnt0; apply UScalar.eq_of_val_eq; omega
    have hcap_pos : 0 < st.length := by omega
    have hst_lt : r.start.val < st.length := hwf_pos hcap_pos
    obtain ⟨i0, hi0, hi0v⟩ := ok_of_spec
      (UScalar.add_spec (x := r.start) (y := r.len) (by rw [usize_max_eq]; omega))
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec
      (UScalar.add_spec (x := i0) (y := offset) (by rw [usize_max_eq]; omega))
    obtain ⟨at_, hat_, hatv, hatlt⟩ := TcpEffect.wrap_mod i1 cap (by omega) (by omega)
    obtain ⟨i2, hi2, hi2v, -⟩ := ok_of_spec
      (UScalar.sub_spec (x := cap) (y := at_) (by omega))
    let first : Usize := if cnt < i2 then cnt else i2
    have hfirstv : first.val = min data.length (st.length - at_.val) := by
      by_cases h : cnt < i2
      · have : cnt.val < i2.val := h; simp only [first, h, ↓reduceIte]; omega
      · have : ¬ cnt.val < i2.val := h; simp only [first, h, ↓reduceIte]; omega
    obtain ⟨back0, hmut0, hback0⟩ := lw.as_mut r.storage
    obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec
      (UScalar.add_spec (x := at_) (y := first) (by rw [usize_max_eq]; omega))
    have hat_lt_st : at_.val < st.length := by omega
    have hi3_le : i3.val ≤ st.length :=
      calc i3.val = at_.val + first.val := hi3v
        _ ≤ at_.val + (st.length - at_.val) := Nat.add_le_add_left (by rw [hfirstv]; exact Nat.min_le_right _ _) _
        _ = st.length := Nat.add_sub_of_le (Nat.le_of_lt hat_lt_st)
    obtain ⟨⟨s2, back_s2⟩, hs2, hs2v, hs2l, hback_s2⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
        { start := at_, «end» := i3 } st (by change at_.val ≤ i3.val; rw [hi3v]; exact Nat.le_add_right _ _) (by exact hi3_le))
    dsimp only at hs2v hs2l hback_s2
    obtain ⟨s3, hs3, hs3v, hs3l⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        { «end» := first } data (by dsimp only; omega))
    dsimp only at hs3v hs3l
    obtain ⟨s4, hs4, hs4v⟩ := ok_of_spec
      (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s2 s3 (by omega))
    have hs2' : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8)
        st { start := at_, «end» := i3 } = ok (s2, back_s2) := by
      simp only [Slice.index_mut_SliceIndexRangeUsizeSliceInst, hs2]
    have hs3' : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        data { «end» := first } = ok s3 := by
      simp only [Slice.index_SliceIndexRangeToUsizeSliceInst, hs3]
    set s5 := back_s2 s4 with hs5_def
    have hs5_len : s5.length = st.length := by
      rw [hs5_def, hback_s2, Slice.setSlice!_length]
    have hs5_get : ∀ p, p < st.length →
        s5.val[p]? =
          if at_.val ≤ p ∧ p < at_.val + first.val then data.val[p - at_.val]? else st.val[p]? := by
      intro p hp
      rw [hs5_def, hback_s2, Slice.setSlice!_val, setSlice_getElem? st.val s4.val at_.val p
        (by rw [hs4v]; show at_.val + s3.length ≤ st.length; clear hatv; omega)]
      have hlen4 : s4.val.length = first.val := by rw [hs4v]; exact hs3l
      rw [hlen4]
      split
      · rename_i hcond
        rw [hs4v, hs3v, list_slice_getElem? _ _ _ _ (by omega), Nat.zero_add]
      · rfl
    have hat_eq : at_.val = (r.start.val + r.len.val + offset.val) % st.length := by
      rw [hatv, hi1v, hi0v, hcapv]
    by_cases hlt_fc : first < cnt
    · have hlt_fcv : first.val < data.length := by have : first.val < cnt.val := hlt_fc; omega
      have hfirst_eq_rem : first.val = st.length - at_.val := by
        rcases Nat.le_total data.length (st.length - at_.val) with hle | hle
        · rw [hfirstv, Nat.min_eq_left hle] at hlt_fcv; exact absurd hlt_fcv (Nat.lt_irrefl _)
        · rw [hfirstv, Nat.min_eq_right hle]
      have ht1_view : lw.view (back0 s5) = s5 := hback0 s5 hs5_len
      obtain ⟨back1, hmut1, hback1⟩ := lw.as_mut (back0 s5)
      obtain ⟨i4, hi4, hi4v, -⟩ := ok_of_spec
        (UScalar.sub_spec (x := cnt) (y := first) (by omega))
      obtain ⟨⟨s7, back_s7⟩, hs7, hs7v, hs7l, hback_s7⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
          { «end» := i4 } s5 (by dsimp only; rw [hs5_len]; clear hatv; omega))
      dsimp only at hs7v hs7l hback_s7
      obtain ⟨s8, hs8, hs8v, hs8l⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
          { start := first } data (by dsimp only; omega))
      dsimp only at hs8v hs8l
      obtain ⟨s9, hs9, hs9v⟩ := ok_of_spec
        (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s7 s8 (by omega))
      have hs7' : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8)
          (lw.view (back0 s5)) { «end» := i4 } = ok (s7, back_s7) := by
        simp only [ht1_view, Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs7]
      have hs8' : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
          data { start := first } = ok s8 := by
        simp only [Slice.index_SliceIndexRangeFromUsizeSliceInst, hs8]
      set s10 := back_s7 s9 with hs10_def
      have hs10_len : s10.length = st.length := by
        show (back_s7 s9).val.length = st.val.length; rw [hback_s7, setSlice_length]; exact hs5_len
      have hvt : lw.view (back1 s10) = s10 := hback1 s10 (by rw [ht1_view, hs5_len]; exact hs10_len)
      have ht_len : (lw.view (back1 s10)).length = st.length := by rw [hvt]; exact hs10_len
      have ht_get : ∀ p, p < st.length →
          (lw.view (back1 s10)).val[p]? =
            if at_.val ≤ p ∧ p < at_.val + first.val then data.val[p - at_.val]?
            else if p < data.length - first.val then data.val[first.val + p]?
            else st.val[p]? := by
        intro p hp
        rw [hvt, hs10_def, hback_s7, setSlice_getElem? s5.val s9.val 0 p
          (by rw [hs9v]; show 0 + s8.length ≤ s5.length; rw [hs5_len]; omega)]
        have hlen9 : s9.val.length = data.length - first.val := by rw [hs9v]; exact hs8l
        simp only [Nat.zero_le, true_and, Nat.zero_add, hlen9, Nat.sub_zero]
        by_cases hp1 : at_.val ≤ p ∧ p < at_.val + first.val
        · have hnot2 : ¬ p < data.length - first.val := by clear hatv; omega
          simp only [hp1, and_self, ↓reduceIte, hnot2]
          rw [hs5_get p hp]
          simp only [hp1, and_self, ↓reduceIte]
        · simp only [hp1, ↓reduceIte]
          by_cases hp2 : p < data.length - first.val
          · simp only [hp2, ↓reduceIte]
            rw [hs9v, hs8v, List.getElem?_drop]
          · simp only [hp2, ↓reduceIte]
            rw [hs5_get p hp]
            simp only [hp1, ↓reduceIte]
      obtain ⟨hwf', hrb', hwr', hrem'⟩ := ring_write_at_post lw r offset.val data (back1 s10) at_.val first.val
        ⟨hwf_cap, hwf_len, hwf_pos, hwf_zero⟩ hcap_pos hfit hat_eq hat_lt_st hfirstv ht_len ht_get
      exact ⟨{ r with storage := back1 s10 },
        (TcpEffect.write_at_effect bR bM r offset data _).mpr
        (.copy (lw.as_ref r.storage) hcnt0 hi0 hi1 hat_ hi2 rfl hmut0 hi3 hs2' hs3' hs4
          (.wrapped hlt_fc hmut1 hi4 hs7' hs8' hs9)), hwf', ht_len, rfl, rfl, hrb', hwr', hrem'⟩
    · have hfeq : first.val = data.length := by have : ¬ first.val < cnt.val := hlt_fc; omega
      have hvt : lw.view (back0 s5) = s5 := hback0 s5 hs5_len
      have ht_len : (lw.view (back0 s5)).length = st.length := by rw [hvt]; exact hs5_len
      have ht_get : ∀ p, p < st.length →
          (lw.view (back0 s5)).val[p]? =
            if at_.val ≤ p ∧ p < at_.val + first.val then data.val[p - at_.val]?
            else if p < data.length - first.val then data.val[first.val + p]?
            else st.val[p]? := by
        intro p hp
        rw [hvt, hs5_get p hp]
        have h0 : data.length - first.val = 0 := by omega
        simp [h0]
      obtain ⟨hwf', hrb', hwr', hrem'⟩ := ring_write_at_post lw r offset.val data (back0 s5) at_.val first.val
        ⟨hwf_cap, hwf_len, hwf_pos, hwf_zero⟩ hcap_pos hfit hat_eq hat_lt_st hfirstv ht_len ht_get
      exact ⟨{ r with storage := back0 s5 },
        (TcpEffect.write_at_effect bR bM r offset data _).mpr
        (.copy (lw.as_ref r.storage) hcnt0 hi0 hi1 hat_ hi2 rfl hmut0 hi3 hs2' hs3' hs4
          (.whole hlt_fc)), hwf', ht_len, rfl, rfl, hrb', hwr', hrem'⟩

/-! ## `ring.Ring.copy_into_free` -/

theorem ring_copy_into_free_spec {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B)
    (sum : fictionet_codec.checksum.Internet) (data : Slice U8)
    (hwf : RingWf lw r)
    (hfit : data.length ≤ (lw.view r.storage).length - r.len.val)
    (hsz : data.length + 8 ≤ Usize.max) :
    ∃ r' sum', ring.Ring.copy_into_free bR bM r sum data = ok (r', sum') ∧
      RingWf lw r' ∧
      (lw.view r'.storage).length = (lw.view r.storage).length ∧
      r'.start = r.start ∧ r'.len = r.len ∧
      sum' = data.val.foldl CodecMeaning.ibyte sum ∧
      ringBytes lw r' = ringBytes lw r ∧
      (∀ j, j < data.length →
        (lw.view r'.storage).val[(r.start.val + r.len.val + j) % (lw.view r.storage).length]? =
          data.val[j]?) := by
  set st := lw.view r.storage with hst_def
  set cap := Slice.len st with hcap_def
  set cnt := Slice.len data with hcnt_def
  have hcapv : cap.val = st.length := Slice.len_val _
  have hcntv : cnt.val = data.length := Slice.len_val _
  obtain ⟨hwf_cap, hwf_len, hwf_pos, hwf_zero⟩ := hwf
  rw [← hst_def] at hwf_cap hwf_len hwf_pos hwf_zero
  by_cases hskip : ((cap = 0#usize) || (cnt = 0#usize)) = true
  · have hd0 : data.length = 0 := by
      have h0 : (0#usize).val = 0 := rfl
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hskip
      rcases hskip with h1 | h2
      · have := congrArg UScalar.val h1; omega
      · have := congrArg UScalar.val h2; omega
    have hdnil : data.val = [] := List.eq_nil_of_length_eq_zero hd0
    exact ⟨r, sum, (TcpEffect.copy_into_free_effect bR bM r sum data _).mpr
      (.empty (lw.as_ref r.storage) hskip), ⟨hwf_cap, hwf_len, hwf_pos, hwf_zero⟩, rfl, rfl, rfl,
      by simp [hdnil], rfl, fun _ hj => by omega⟩
  · have hnz : ((cap = 0#usize) || (cnt = 0#usize)) = false := by
      simpa only [Bool.not_eq_true] using hskip
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hskip
    have hcap_pos : 0 < st.length := by
      have h0 : (0#usize).val = 0 := rfl
      by_contra hc; apply hskip.1; apply UScalar.eq_of_val_eq; omega
    have hd_pos : 0 < data.length := by
      have h0 : (0#usize).val = 0 := rfl
      by_contra hc; apply hskip.2; apply UScalar.eq_of_val_eq; omega
    have hst_lt : r.start.val < st.length := hwf_pos hcap_pos
    obtain ⟨i0, hi0, hi0v⟩ := ok_of_spec
      (UScalar.add_spec (x := r.start) (y := r.len) (by rw [usize_max_eq]; omega))
    obtain ⟨at_, hat_, hatv, hatlt⟩ := TcpEffect.wrap_mod i0 cap (by omega) (by omega)
    obtain ⟨i1, hi1, hi1v, -⟩ := ok_of_spec
      (UScalar.sub_spec (x := cap) (y := at_) (by omega))
    let first : Usize := if cnt < i1 then cnt else i1
    have hfirstv : first.val = min data.length (st.length - at_.val) := by
      by_cases h : cnt < i1
      · have : cnt.val < i1.val := h; simp only [first, h, ↓reduceIte]; omega
      · have : ¬ cnt.val < i1.val := h; simp only [first, h, ↓reduceIte]; omega
    obtain ⟨s1, hs1, hs1v, hs1l⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        { «end» := first } data (by dsimp only; omega))
    dsimp only at hs1v hs1l
    obtain ⟨back0, hmut0, hback0⟩ := lw.as_mut r.storage
    obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec
      (UScalar.add_spec (x := at_) (y := first) (by rw [usize_max_eq]; omega))
    have hat_lt_st : at_.val < st.length := by omega
    have hi2_le : i2.val ≤ st.length :=
      calc i2.val = at_.val + first.val := hi2v
        _ ≤ at_.val + (st.length - at_.val) := Nat.add_le_add_left (by rw [hfirstv]; exact Nat.min_le_right _ _) _
        _ = st.length := Nat.add_sub_of_le (Nat.le_of_lt hat_lt_st)
    obtain ⟨⟨s3, back_s3⟩, hs3, hs3v, hs3l, hback_s3⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
        { start := at_, «end» := i2 } st (by change at_.val ≤ i2.val; rw [hi2v]; exact Nat.le_add_right _ _) (by exact hi2_le))
    dsimp only at hs3v hs3l hback_s3
    obtain ⟨⟨_, sum1, s4⟩, hc1, hcopied3⟩ := ok_of_spec
      (CodecMeaning.copy_spec sum s1 s3
        (by show s1.length = s3.length; omega)
        (by show s1.length + 8 ≤ Usize.max; omega))
    have hsum1 := hcopied3.sum
    have hs4v := hcopied3.copied
    simp only at hsum1 hs4v
    have hs1' : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        data { «end» := first } = ok s1 := by
      simp only [Slice.index_SliceIndexRangeToUsizeSliceInst, hs1]
    have hs3' : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8)
        st { start := at_, «end» := i2 } = ok (s3, back_s3) := by
      simp only [Slice.index_mut_SliceIndexRangeUsizeSliceInst, hs3]
    set s6 := back_s3 s4 with hs6_def
    have hs6_len : s6.length = st.length := by
      rw [hs6_def, hback_s3, Slice.setSlice!_length]
    have hs6_get : ∀ p, p < st.length →
        s6.val[p]? =
          if at_.val ≤ p ∧ p < at_.val + first.val then data.val[p - at_.val]? else st.val[p]? := by
      intro p hp
      rw [hs6_def, hback_s3, Slice.setSlice!_val, setSlice_getElem? st.val s4.val at_.val p
        (by rw [hs4v]; show at_.val + s1.length ≤ st.length; clear hatv; omega)]
      have hlen4 : s4.val.length = first.val := by rw [hs4v]; exact hs1l
      rw [hlen4]
      split
      · rename_i hcond
        rw [hs4v, hs1v, list_slice_getElem? _ _ _ _ (by omega), Nat.zero_add]
      · rfl
    have hat_eq : at_.val = (r.start.val + r.len.val + 0) % st.length := by
      rw [Nat.add_zero, hatv, hi0v, hcapv]
    have hfit0 : 0 + data.length ≤ st.length - r.len.val := by omega
    by_cases hlt_fc : first < cnt
    · have hlt_fcv : first.val < data.length := by have : first.val < cnt.val := hlt_fc; omega
      have hfirst_eq_rem : first.val = st.length - at_.val := by
        rcases Nat.le_total data.length (st.length - at_.val) with hle | hle
        · rw [hfirstv, Nat.min_eq_left hle] at hlt_fcv; exact absurd hlt_fcv (Nat.lt_irrefl _)
        · rw [hfirstv, Nat.min_eq_right hle]
      obtain ⟨s5, hs5, hs5v, hs5l⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
          { start := first, «end» := cnt } data (by change first.val ≤ cnt.val; exact Nat.le_of_lt hlt_fc) (by dsimp only; omega))
      dsimp only at hs5v hs5l
      have ht1_view : lw.view (back0 s6) = s6 := hback0 s6 hs6_len
      obtain ⟨back1, hmut1, hback1⟩ := lw.as_mut (back0 s6)
      obtain ⟨i3, hi3, hi3v, -⟩ := ok_of_spec
        (UScalar.sub_spec (x := cnt) (y := first) (by omega))
      obtain ⟨⟨s8, back_s8⟩, hs8, hs8v, hs8l, hback_s8⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
          { «end» := i3 } s6 (by dsimp only; rw [hs6_len]; clear hatv; omega))
      dsimp only at hs8v hs8l hback_s8
      obtain ⟨⟨_, sum2, s9⟩, hc2, hcopied4⟩ := ok_of_spec
        (CodecMeaning.copy_spec sum1 s5 s8
          (by show s5.length = s8.length; omega)
          (by show s5.length + 8 ≤ Usize.max; omega))
      have hsum2 := hcopied4.sum
      have hs9v := hcopied4.copied
      simp only at hsum2 hs9v
      have hs5' : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
          data { start := first, «end» := cnt } = ok s5 := by
        simp only [Slice.index_SliceIndexRangeUsizeSliceInst, hs5]
      have hs8' : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8)
          (lw.view (back0 s6)) { «end» := i3 } = ok (s8, back_s8) := by
        simp only [ht1_view, Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs8]
      set s10 := back_s8 s9 with hs10_def
      have hs10_len : s10.length = st.length := by
        show (back_s8 s9).val.length = st.val.length; rw [hback_s8, setSlice_length]; exact hs6_len
      have hvt : lw.view (back1 s10) = s10 := hback1 s10 (by rw [ht1_view, hs6_len]; exact hs10_len)
      have ht_len : (lw.view (back1 s10)).length = st.length := by rw [hvt]; exact hs10_len
      have hsum_eq : sum2 = data.val.foldl CodecMeaning.ibyte sum := by
        rw [hsum2, hsum1, ← List.foldl_append, hs1v, hs5v]
        have h1 : data.val.slice 0 first.val = data.val.take first.val := by simp [List.slice]
        have h2 : data.val.slice first.val cnt.val = data.val.drop first.val := by
          simp [List.slice, hcntv, show data.length = data.val.length from rfl]
        rw [h1, h2, List.take_append_drop]
      have ht_get : ∀ p, p < st.length →
          (lw.view (back1 s10)).val[p]? =
            if at_.val ≤ p ∧ p < at_.val + first.val then data.val[p - at_.val]?
            else if p < data.length - first.val then data.val[first.val + p]?
            else st.val[p]? := by
        intro p hp
        rw [hvt, hs10_def, hback_s8, setSlice_getElem? s6.val s9.val 0 p
          (by rw [hs9v]; show 0 + s5.length ≤ s6.length; rw [hs6_len]; omega)]
        have hlen9 : s9.val.length = data.length - first.val := by
          rw [hs9v]; show s5.length = data.length - first.val; omega
        simp only [Nat.zero_le, true_and, Nat.zero_add, hlen9, Nat.sub_zero]
        by_cases hp1 : at_.val ≤ p ∧ p < at_.val + first.val
        · have hnot2 : ¬ p < data.length - first.val := by clear hatv; omega
          simp only [hp1, and_self, ↓reduceIte, hnot2]
          rw [hs6_get p hp]
          simp only [hp1, and_self, ↓reduceIte]
        · simp only [hp1, ↓reduceIte]
          by_cases hp2 : p < data.length - first.val
          · simp only [hp2, ↓reduceIte]
            rw [hs9v, hs5v, list_slice_getElem? _ _ _ _ (by omega)]
          · simp only [hp2, ↓reduceIte]
            rw [hs6_get p hp]
            simp only [hp1, ↓reduceIte]
      obtain ⟨hwf', hrb', hwr', -⟩ := ring_write_at_post lw r 0 data (back1 s10) at_.val first.val
        ⟨hwf_cap, hwf_len, hwf_pos, hwf_zero⟩ hcap_pos hfit0 hat_eq hat_lt_st hfirstv ht_len ht_get
      exact ⟨{ r with storage := back1 s10 }, sum2,
        (TcpEffect.copy_into_free_effect bR bM r sum data _).mpr
        (.copy (done := (back1 s10, sum2)) (lw.as_ref r.storage) hnz hi0 hat_ hi1 rfl hs1' hmut0 hi2 hs3' hc1
          (.wrapped hlt_fc hs5' hmut1 hi3 hs8' hc2)), hwf', ht_len, rfl, rfl, hsum_eq, hrb',
        fun j hj => by simpa [Nat.add_zero] using hwr' j hj⟩
    · have hfeq : first.val = data.length := by have : ¬ first.val < cnt.val := hlt_fc; omega
      have hvt : lw.view (back0 s6) = s6 := hback0 s6 hs6_len
      have ht_len : (lw.view (back0 s6)).length = st.length := by rw [hvt]; exact hs6_len
      have hsum_eq : sum1 = data.val.foldl CodecMeaning.ibyte sum := by
        rw [hsum1, hs1v]
        have h1 : data.val.slice 0 first.val = data.val.take first.val := by simp [List.slice]
        rw [h1, List.take_of_length_le (Nat.le_of_eq hfeq.symm)]
      have ht_get : ∀ p, p < st.length →
          (lw.view (back0 s6)).val[p]? =
            if at_.val ≤ p ∧ p < at_.val + first.val then data.val[p - at_.val]?
            else if p < data.length - first.val then data.val[first.val + p]?
            else st.val[p]? := by
        intro p hp
        rw [hvt, hs6_get p hp]
        have h0 : data.length - first.val = 0 := by omega
        simp [h0]
      obtain ⟨hwf', hrb', hwr', -⟩ := ring_write_at_post lw r 0 data (back0 s6) at_.val first.val
        ⟨hwf_cap, hwf_len, hwf_pos, hwf_zero⟩ hcap_pos hfit0 hat_eq hat_lt_st hfirstv ht_len ht_get
      exact ⟨{ r with storage := back0 s6 }, sum1,
        (TcpEffect.copy_into_free_effect bR bM r sum data _).mpr
        (.copy (done := (back0 s6, sum1)) (lw.as_ref r.storage) hnz hi0 hat_ hi1 rfl hs1' hmut0 hi2 hs3' hc1
          (.whole hlt_fc)), hwf', ht_len, rfl, rfl, hsum_eq, hrb',
        fun j hj => by simpa [Nat.add_zero] using hwr' j hj⟩

#print axioms ring_read_at_zero_spec
#print axioms ring_write_spec
#print axioms ring_write_at_spec
#print axioms ring_copy_into_free_spec

end TcpLayerTopDataRing
