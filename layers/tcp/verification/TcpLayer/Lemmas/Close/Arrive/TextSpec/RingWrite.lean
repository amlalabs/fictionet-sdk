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
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Helpers

/-! # TcpLayerTopCloseArriveTextSpec: Ring.copy_at, Ring.write_at and Ring.write total specs -/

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

section Helpers

private theorem ring_copy_at_total {B : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (lwB : PoolProofs.Lawful iR iM) (r : ring.Ring B) (offset : Usize) (data : Slice U8)
    (hwf : RingWf lwB r) (hpos : 0 < data.length)
    (hfit : offset.val + data.length ≤ (lwB.view r.storage).length - r.len.val) :
    let cap := (lwB.view r.storage).length
    ∃ (t : B),
      (do
        let i ← r.start + r.len
        let i1 ← i + offset
        let at_ ← ring.wrap i1 (lwB.view r.storage).len
        let i2 ← (lwB.view r.storage).len - at_
        let first ← if data.len < i2 then ok data.len else ok i2
        let (s1, as_mut_back) ← iM.as_mut r.storage
        let i3 ← at_ + first
        let (s2, index_mut_back) ←
          core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) s1
            { start := at_, «end» := i3 }
        let s3 ←
          core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) data
            { «end» := first }
        let s4 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s2 s3
        if first < data.len then
          let s5 := index_mut_back s4
          let t0 := as_mut_back s5
          let (s6, as_mut_back1) ← iM.as_mut t0
          let i4 ← data.len - first
          let (s7, index_mut_back1) ←
            core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8) s6
              { «end» := i4 }
          let s8 ←
            core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) data
              { start := first }
          let s9 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s7 s8
          let s10 := index_mut_back1 s9
          ok { r with storage := as_mut_back1 s10 }
        else
          let s5 := index_mut_back s4
          ok { r with storage := as_mut_back s5 }) = ok { r with storage := t } ∧
      (lwB.view t).length = cap ∧
      (∀ k, k < cap →
        (∀ j, j < data.length → k ≠ (r.start.val + r.len.val + offset.val + j) % cap) →
        (lwB.view t).val[k]? = (lwB.view r.storage).val[k]?) ∧
      (∀ j, j < data.length →
        (lwB.view t).val[(r.start.val + r.len.val + offset.val + j) % cap]? = data.val[j]?) := by
  intro cap
  have hcap_half : cap ≤ Usize.max / 2 := hwf.1
  have hcap_pos : 0 < cap := by omega
  have hst_lt : r.start.val < cap := hwf.2.2.1 hcap_pos
  have hlen_le : r.len.val ≤ cap := hwf.2.1
  have hmax : Usize.max = UScalar.max UScalarTy.Usize := by
    simp [Usize.max_def, UScalar.max_def, Usize.numBits, UScalarTy.numBits]
  obtain ⟨i, hi, hiv⟩ := add_ok r.start r.len (by omega)
  obtain ⟨i1, hi1, hi1v⟩ := add_ok i offset (by omega)
  obtain ⟨at_, hat, hatv, hat_lt⟩ := ring_wrap_spec i1 (lwB.view r.storage).len (by simpa using hcap_pos) (by simpa [Slice.len_val] using (by omega : i1.val < 2 * cap))
  simp only [Slice.len_val] at hatv hat_lt
  obtain ⟨i2, hi2, hi2v⟩ := sub_ok (lwB.view r.storage).len at_ (by simpa [Slice.len_val] using (by omega : at_.val ≤ cap))
  simp only [Slice.len_val] at hi2v
  set first : Usize := if data.len < i2 then data.len else i2
  have hfirst_ok : (if data.len < i2 then ok data.len else ok i2) = ok first := by dsimp only [first]; split <;> rfl
  have hfirst_v : first.val = min data.length (cap - at_.val) := by
    dsimp only [first]; split
    · rename_i h; have : data.len.val < i2.val := h; simp only [Slice.len_val] at this; rw [Slice.len_val]; omega
    · rename_i h; have : ¬ (data.len.val < i2.val) := h; simp only [Slice.len_val] at this; omega
  obtain ⟨back0, hmut0, hback0⟩ := lwB.as_mut r.storage
  obtain ⟨i3, hi3, hi3v⟩ := add_ok at_ first (by omega)
  obtain ⟨⟨s2, idx_back0⟩, him0, hs2_val, hs2_len, hidx0⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec { start := at_, «end» := i3 }
      (lwB.view r.storage) (by change at_.val ≤ i3.val; omega) (by change i3.val ≤ cap; omega))
  dsimp only at hs2_len
  obtain ⟨s3, hi_s3, hs3_val, hs3_len⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := first }
      data (by change first.val ≤ data.length; omega))
  dsimp only at hs3_len
  obtain ⟨s4, hcopy0, hs4_eq⟩ := ok_of_spec
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s2 s3 (by omega))
  have hs5_len : (idx_back0 s4).length = cap := by
    have h1 := hidx0 s4
    rw [h1]; simp [Slice.length, Slice.setSlice!, setSlice_length, cap]
  have hs5_l : (idx_back0 s4).val.length = cap := hs5_len
  have hs5_val : (idx_back0 s4).val = (lwB.view r.storage).val.setSlice! at_.val s3.val := by
    rw [hidx0 s4, hs4_eq]; simp [Slice.setSlice!]
  have ht0_view : lwB.view (back0 (idx_back0 s4)) = idx_back0 s4 := hback0 (idx_back0 s4) hs5_len
  have hat_eq : (r.start.val + r.len.val + offset.val) % cap = at_.val := by
    dsimp only [cap]; rw [hatv, hi1v, hiv]
  by_cases hwrap : first < data.len
  · have hwrapv : first.val < data.length := by simpa [Slice.len_val] using hwrap
    have hfirst_eq : first.val = cap - at_.val := by omega
    obtain ⟨back1, hmut1, hback1⟩ := lwB.as_mut (back0 (idx_back0 s4))
    obtain ⟨i4, hi4, hi4v⟩ := sub_ok data.len first (by simpa [Slice.len_val] using (by omega : first.val ≤ data.length))
    simp only [Slice.len_val] at hi4v
    obtain ⟨⟨s7, idx_back1⟩, him1, hs7_val, hs7_len, hidx1⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := i4 }
        (lwB.view (back0 (idx_back0 s4))) (by rw [ht0_view, hs5_len]; change i4.val ≤ cap; omega))
    dsimp only at hs7_len
    obtain ⟨s8, hi_s8, hs8_val, hs8_len⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := first }
        data (by change first.val ≤ data.length; omega))
    dsimp only at hs8_len
    obtain ⟨s9, hcopy1, hs9_eq⟩ := ok_of_spec
      (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s7 s8 (by omega))
    have hs10_len : (idx_back1 s9).length = cap := by
      change (idx_back1 s9).val.length = cap
      rw [hidx1 s9, setSlice_length, ht0_view]; exact hs5_len
    have hs10_l : (idx_back1 s9).val.length = cap := hs10_len
    have ht1_view : lwB.view (back1 (idx_back1 s9)) = idx_back1 s9 :=
      hback1 (idx_back1 s9) (by rw [ht0_view, hs5_len]; exact hs10_len)
    have ht1_val : (lwB.view (back1 (idx_back1 s9))).val =
        ((lwB.view r.storage).val.setSlice! at_.val s3.val).setSlice! 0 s8.val := by
      rw [ht1_view, hidx1 s9, hs9_eq, ht0_view, hs5_val]
    have hlt_at : i4.val ≤ at_.val := by omega
    refine ⟨back1 (idx_back1 s9), ?_, by rw [ht1_view]; exact hs10_len, ?_, ?_⟩
    · simp only [hi, bind_ok, hi1, hat, hi2, hfirst_ok, hmut0, uncurry_apply_pair, hi3,
        core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice, him0,
        core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice, hi_s3, hcopy0,
        hwrap, ↓reduceIte, hmut1, hi4, core.slice.index.SliceIndexRangeToUsizeSlice, him1,
        core.slice.index.SliceIndexRangeFromUsizeSlice, hi_s8, hcopy1]
    · intro k hk hnot
      rw [List.getElem?_eq_getElem (by rw [ht1_view, hs10_l]; exact hk),
          List.getElem?_eq_getElem (show k < (lwB.view r.storage).val.length from hk)]
      congr 1
      have hmid_len : ((lwB.view r.storage).val.setSlice! at_.val s3.val).length = cap := by
        rw [setSlice_length]
      have hk_ge_i4 : i4.val ≤ k := by
        by_contra hlt_k
        have hlt_k' : k < i4.val := by omega
        apply hnot (first.val + k) (by omega)
        rw [add_mod_eq hat_eq hat_lt, show at_.val + (first.val + k) = k + cap by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      have hk_lt_at : k < at_.val := by
        by_contra hge_at
        have hge_at' : at_.val ≤ k := by omega
        apply hnot (k - at_.val) (by omega)
        rw [add_mod_eq hat_eq hat_lt, show at_.val + (k - at_.val) = k by omega, Nat.mod_eq_of_lt hk]
      have hstep1 := setSlice_getElem_outside ((lwB.view r.storage).val.setSlice! at_.val s3.val) s8.val 0 k
        (by rw [hmid_len]; exact hk) (Or.inr (by rw [Nat.zero_add]; change s8.length ≤ k; omega))
      have hstep2 := setSlice_getElem_outside (lwB.view r.storage).val s3.val at_.val k hk (Or.inl hk_lt_at)
      simpa only [ht1_val] using hstep1.trans hstep2
    · intro j hj
      have hidx_eq : (r.start.val + r.len.val + offset.val + j) % cap = (at_.val + j) % cap :=
        add_mod_eq hat_eq hat_lt
      rw [hidx_eq]
      have hmod_lt : (at_.val + j) % cap < cap := Nat.mod_lt _ hcap_pos
      rw [List.getElem?_eq_getElem (by rw [ht1_view, hs10_l]; exact hmod_lt),
          List.getElem?_eq_getElem (show j < data.val.length from hj)]
      congr 1
      by_cases hj1 : j < first.val
      · have hm : (at_.val + j) % cap = at_.val + j := Nat.mod_eq_of_lt (by omega)
        have hstep1 := setSlice_getElem_outside ((lwB.view r.storage).val.setSlice! at_.val s3.val) s8.val 0 (at_.val + j)
          (by rw [setSlice_length]; change at_.val + j < cap; omega)
          (Or.inr (by rw [Nat.zero_add]; change s8.length ≤ at_.val + j; omega))
        have hstep2 := setSlice_getElem_inside (lwB.view r.storage).val s3.val at_.val j
          (by change j < s3.length; omega) (by change at_.val + j < cap; omega)
        have hs3_get : s3.val[j]'(by change j < s3.length; omega) = data.val[j] := by
          simp only [hs3_val]
          simpa only [Nat.zero_add] using
            List.getElem_slice 0 first.val j data.val ⟨by change first.val ≤ data.length; omega, by omega⟩
        simpa only [hm, ht1_val] using (hstep1.trans hstep2).trans hs3_get
      · have hm : (at_.val + j) % cap = j - first.val := by
          rw [show at_.val + j = (j - first.val) + cap by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hstep1 := setSlice_getElem_inside ((lwB.view r.storage).val.setSlice! at_.val s3.val) s8.val 0 (j - first.val)
          (by change j - first.val < s8.length; omega) (by rw [setSlice_length]; change 0 + (j - first.val) < cap; omega)
        have hs8_get : s8.val[j - first.val]'(by change j - first.val < s8.length; omega) = data.val[j] := by
          simp [hs8_val, List.getElem_drop, Nat.add_sub_of_le (by omega : first.val ≤ j)]
        simpa only [hm, ht1_val, Nat.zero_add] using hstep1.trans hs8_get
  · have hnowrap : data.length ≤ cap - at_.val := by
      have : ¬ (first.val < data.len.val) := hwrap; simp only [Slice.len_val] at this; omega
    have hfirst_eq : first.val = data.length := by omega
    refine ⟨back0 (idx_back0 s4), ?_, by rw [ht0_view]; exact hs5_len, ?_, ?_⟩
    · simp only [hi, bind_ok, hi1, hat, hi2, hfirst_ok, hmut0, uncurry_apply_pair, hi3,
        core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice, him0,
        core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice, hi_s3, hcopy0,
        hwrap, ↓reduceIte]
    · intro k hk hnot
      rw [List.getElem?_eq_getElem (by rw [ht0_view, hs5_l]; exact hk),
          List.getElem?_eq_getElem (show k < (lwB.view r.storage).val.length from hk)]
      congr 1
      have hout : k < at_.val ∨ at_.val + s3.val.length ≤ k := by
        by_contra h
        push Not at h
        have hs3_l : s3.val.length = first.val := hs3_len
        apply hnot (k - at_.val) (by omega)
        rw [add_mod_eq hat_eq hat_lt, show at_.val + (k - at_.val) = k by omega, Nat.mod_eq_of_lt hk]
      have hstep := setSlice_getElem_outside (lwB.view r.storage).val s3.val at_.val k hk hout
      simpa only [ht0_view, hs5_val] using hstep
    · intro j hj
      have hidx_eq : (r.start.val + r.len.val + offset.val + j) % cap = at_.val + j := by
        rw [add_mod_eq hat_eq hat_lt]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hidx_eq]
      rw [List.getElem?_eq_getElem (by rw [ht0_view, hs5_l]; omega),
          List.getElem?_eq_getElem (show j < data.val.length from hj)]
      congr 1
      have hstep := setSlice_getElem_inside (lwB.view r.storage).val s3.val at_.val j
        (by change j < s3.length; omega) (by change at_.val + j < cap; omega)
      have hs3_get : s3.val[j]'(by change j < s3.length; omega) = data.val[j] := by
        simp only [hs3_val]
        simpa only [Nat.zero_add] using
          List.getElem_slice 0 first.val j data.val ⟨by change first.val ≤ data.length; omega, by omega⟩
      simpa only [ht0_view, hs5_val] using hstep.trans hs3_get

theorem ring_write_at_total_spec {B : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (lwB : PoolProofs.Lawful iR iM) (r : ring.Ring B) (offset : Usize) (data : Slice U8)
    (hwf : RingWf lwB r)
    (hfit : offset.val + data.length ≤ (lwB.view r.storage).length - r.len.val) :
    ∃ r' : ring.Ring B,
      ring.Ring.write_at iR iM r offset data = ok r' ∧
      r'.start = r.start ∧ r'.len = r.len ∧
      (lwB.view r'.storage).length = (lwB.view r.storage).length ∧
      RingWf lwB r' ∧
      (∀ k, k < (lwB.view r.storage).length →
        (k < r.len.val + offset.val ∨ r.len.val + offset.val + data.length ≤ k) →
        ringByteAt lwB r' k = ringByteAt lwB r k) ∧
      (∀ j, j < data.length →
        ringByteAt lwB r' (r.len.val + offset.val + j) = UInt8.ofNat (data.val[j]!).val) := by
  unfold ring.Ring.write_at
  rw [lwB.as_ref, bind_ok]
  by_cases h0 : data.len = 0#usize
  · have hlen0 : data.length = 0 := by
      have := congrArg UScalar.val h0; simpa [Slice.len_val] using this
    exact ⟨r, by simp [h0], rfl, rfl, rfl, hwf, fun _ _ _ => rfl, fun j hj => by omega⟩
  · have hpos : 0 < data.length := by
      by_contra h
      apply h0; apply UScalar.eq_of_val_eq
      have : data.length = 0 := by omega
      simpa [Slice.len_val] using this
    obtain ⟨t, ht, hcap_eq, hout, hin⟩ := ring_copy_at_total iR iM lwB r offset data hwf hpos hfit
    have hcap_pos : 0 < (lwB.view r.storage).length := by omega
    refine ⟨{ r with storage := t }, by dsimp only; rw [ite_eq_right_iff.mpr (fun h => absurd h h0)]; exact ht, rfl, rfl, hcap_eq,
      ⟨by rw [hcap_eq]; exact hwf.1, by rw [hcap_eq]; exact hwf.2.1,
       fun h => by rw [hcap_eq]; exact hwf.2.2.1 (by rw [← hcap_eq]; exact h),
       fun h => hwf.2.2.2 (by rw [← hcap_eq]; exact h)⟩, ?_, ?_⟩
    · intro k hk hnot
      unfold ringByteAt
      simp only [hcap_eq, show (lwB.view r.storage).length ≠ 0 by omega, ↓reduceIte]
      have hidx_lt : (r.start.val + k) % (lwB.view r.storage).length < (lwB.view r.storage).length :=
        Nat.mod_lt _ hcap_pos
      have hne : ∀ j, j < data.length →
          (r.start.val + k) % (lwB.view r.storage).length ≠
          (r.start.val + r.len.val + offset.val + j) % (lwB.view r.storage).length := by
        intro j hj heq
        have h1 : r.len.val + offset.val + j < (lwB.view r.storage).length := by omega
        have hmod_cancel : ∀ a b : Nat, a < (lwB.view r.storage).length → b < (lwB.view r.storage).length →
            (r.start.val + a) % (lwB.view r.storage).length = (r.start.val + b) % (lwB.view r.storage).length → a = b := by
          intro a b ha hb hab
          have hst := hwf.2.2.1 hcap_pos
          have ha_case : (r.start.val + a) % (lwB.view r.storage).length =
              if r.start.val + a < (lwB.view r.storage).length then r.start.val + a else r.start.val + a - (lwB.view r.storage).length := by
            split
            · rename_i hlt; exact Nat.mod_eq_of_lt hlt
            · conv_lhs => rw [show r.start.val + a = (r.start.val + a - (lwB.view r.storage).length) + (lwB.view r.storage).length by omega]
              rw [Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
          have hb_case : (r.start.val + b) % (lwB.view r.storage).length =
              if r.start.val + b < (lwB.view r.storage).length then r.start.val + b else r.start.val + b - (lwB.view r.storage).length := by
            split
            · rename_i hlt; exact Nat.mod_eq_of_lt hlt
            · conv_lhs => rw [show r.start.val + b = (r.start.val + b - (lwB.view r.storage).length) + (lwB.view r.storage).length by omega]
              rw [Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
          rw [ha_case, hb_case] at hab
          split at hab <;> split at hab <;> omega
        have := hmod_cancel k (r.len.val + offset.val + j) hk h1
          (by simpa [Nat.add_assoc] using heq)
        omega
      have hget := hout ((r.start.val + k) % (lwB.view r.storage).length) hidx_lt hne
      simp only [List.getD, hget]
    · intro j hj
      unfold ringByteAt
      simp only [hcap_eq, show (lwB.view r.storage).length ≠ 0 by omega, ↓reduceIte]
      have hget := hin j hj
      rw [show r.start.val + r.len.val + offset.val + j = r.start.val + (r.len.val + offset.val + j) by omega] at hget
      rw [List.getD, hget, List.getElem?_eq_getElem (show j < data.val.length from hj), Option.getD_some,
        getElem!_pos data.val j hj]

theorem ring_write_total_spec {B : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (lwB : PoolProofs.Lawful iR iM) (r : ring.Ring B) (data : Slice U8)
    (hwf : RingWf lwB r)
    (hfit : data.length ≤ (lwB.view r.storage).length - r.len.val) :
    ∃ r' : ring.Ring B,
      ring.Ring.write iR iM r data = ok (data.len, r') ∧
      r'.start = r.start ∧ r'.len.val = r.len.val + data.length ∧
      (lwB.view r'.storage).length = (lwB.view r.storage).length ∧
      RingWf lwB r' ∧
      (∀ k, k < r.len.val → ringByteAt lwB r' k = ringByteAt lwB r k) ∧
      (∀ j, j < data.length → ringByteAt lwB r' (r.len.val + j) = UInt8.ofNat (data.val[j]!).val) := by
  unfold ring.Ring.write
  rw [lwB.as_ref, bind_ok]
  set cap := (lwB.view r.storage).length
  by_cases hcap0 : (lwB.view r.storage).len = 0#usize
  · have hc0 : cap = 0 := by have := congrArg UScalar.val hcap0; simpa [Slice.len_val, cap] using this
    have hd0 : data.length = 0 := by omega
    have hdl0 : data.len = 0#usize := UScalar.eq_of_val_eq (by simpa [Slice.len_val] using hd0)
    refine ⟨r, by simp [hcap0, hdl0], rfl, by omega, rfl, hwf, fun _ _ => rfl, fun j hj => by omega⟩
  · have hcap_pos : 0 < cap := by
      by_contra h
      apply hcap0; apply UScalar.eq_of_val_eq
      have : cap = 0 := by omega
      simpa [Slice.len_val, cap] using this
    have hlen_le : r.len.val ≤ cap := hwf.2.1
    have hst_lt : r.start.val < cap := hwf.2.2.1 hcap_pos
    have hcap_half : cap ≤ Usize.max / 2 := hwf.1
    have hmax : Usize.max = UScalar.max UScalarTy.Usize := by
      simp [Usize.max_def, UScalar.max_def, Usize.numBits, UScalarTy.numBits]
    obtain ⟨room, hroom, hroomv⟩ := sub_ok (lwB.view r.storage).len r.len (by simpa [Slice.len_val] using hlen_le)
    simp only [Slice.len_val] at hroomv
    have hcount_ok : (if data.len < room then ok data.len else ok room) = ok data.len := by
      by_cases hlt : data.len < room
      · simp [hlt]
      · have hge : room.val ≤ data.len.val := by have : ¬ (data.len.val < room.val) := hlt; omega
        simp only [Slice.len_val] at hge
        have heq : room = data.len := UScalar.eq_of_val_eq (by rw [Slice.len_val]; omega)
        simp [hlt, heq]
    obtain ⟨i1, hi1, hi1v⟩ := add_ok r.start r.len (by omega)
    obtain ⟨at_, hat, hatv, hat_lt⟩ := ring_wrap_spec i1 (lwB.view r.storage).len (by simpa using hcap_pos)
      (by simpa [Slice.len_val] using (by omega : i1.val < 2 * cap))
    simp only [Slice.len_val] at hatv hat_lt
    obtain ⟨i2, hi2, hi2v⟩ := sub_ok (lwB.view r.storage).len at_ (by simpa [Slice.len_val] using (by omega : at_.val ≤ cap))
    simp only [Slice.len_val] at hi2v
    set first : Usize := if data.len < i2 then data.len else i2
    have hfirst_ok : (if data.len < i2 then ok data.len else ok i2) = ok first := by dsimp only [first]; split <;> rfl
    have hfirst_v : first.val = min data.length (cap - at_.val) := by
      dsimp only [first]; split
      · rename_i h; have : data.len.val < i2.val := h; simp only [Slice.len_val] at this; rw [Slice.len_val]; omega
      · rename_i h; have : ¬ (data.len.val < i2.val) := h; simp only [Slice.len_val] at this; omega
    obtain ⟨back0, hmut0, hback0⟩ := lwB.as_mut r.storage
    obtain ⟨i3, hi3, hi3v⟩ := add_ok at_ first (by omega)
    obtain ⟨⟨s2, idx_back0⟩, him0, _, hs2_len, hidx0⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec { start := at_, «end» := i3 }
        (lwB.view r.storage) (by change at_.val ≤ i3.val; omega) (by change i3.val ≤ cap; omega))
    dsimp only at hs2_len
    obtain ⟨s3, hi_s3, hs3_val, hs3_len⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := first }
        data (by change first.val ≤ data.length; omega))
    dsimp only at hs3_len
    obtain ⟨s4, hcopy0, hs4_eq⟩ := ok_of_spec
      (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s2 s3 (by omega))
    have hs5_len : (idx_back0 s4).length = cap := by
      rw [hidx0 s4]; simp [Slice.length, Slice.setSlice!, setSlice_length, cap]
    have hs5_l : (idx_back0 s4).val.length = cap := hs5_len
    have hs5_val : (idx_back0 s4).val = (lwB.view r.storage).val.setSlice! at_.val s3.val := by
      rw [hidx0 s4, hs4_eq]; simp [Slice.setSlice!]
    have ht0_view : lwB.view (back0 (idx_back0 s4)) = idx_back0 s4 := hback0 (idx_back0 s4) hs5_len
    have hat_eq : (r.start.val + r.len.val) % cap = at_.val := by
      dsimp only [cap]; rw [hatv, hi1v]
    obtain ⟨len', hlen', hlen'v⟩ := add_ok r.len data.len (by simp only [Slice.len_val]; omega)
    simp only [Slice.len_val] at hlen'v
    have hmod_cancel : ∀ a b : Nat, a < cap → b < cap →
        (r.start.val + a) % cap = (r.start.val + b) % cap → a = b := by
      intro a b ha hb hab
      have ha_c : (r.start.val + a) % cap = if r.start.val + a < cap then r.start.val + a else r.start.val + a - cap := by
        split
        · rename_i hlt; exact Nat.mod_eq_of_lt hlt
        · conv_lhs => rw [show r.start.val + a = (r.start.val + a - cap) + cap by omega]
          rw [Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
      have hb_c : (r.start.val + b) % cap = if r.start.val + b < cap then r.start.val + b else r.start.val + b - cap := by
        split
        · rename_i hlt; exact Nat.mod_eq_of_lt hlt
        · conv_lhs => rw [show r.start.val + b = (r.start.val + b - cap) + cap by omega]
          rw [Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
      rw [ha_c, hb_c] at hab; split at hab <;> split at hab <;> omega
    by_cases hwrap : first < data.len
    · have hwrapv : first.val < data.length := by simpa [Slice.len_val] using hwrap
      have hfirst_eq : first.val = cap - at_.val := by omega
      obtain ⟨back1, hmut1, hback1⟩ := lwB.as_mut (back0 (idx_back0 s4))
      obtain ⟨i4, hi4, hi4v⟩ := sub_ok data.len first (by simpa [Slice.len_val] using (by omega : first.val ≤ data.length))
      simp only [Slice.len_val] at hi4v
      obtain ⟨⟨s7, idx_back1⟩, him1, _, hs7_len, hidx1⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := i4 }
          (lwB.view (back0 (idx_back0 s4))) (by rw [ht0_view, hs5_len]; change i4.val ≤ cap; omega))
      dsimp only at hs7_len
      obtain ⟨s8, hi_s8, hs8_val, hs8_len⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := first, «end» := data.len }
          data (by change first.val ≤ data.len.val; rw [Slice.len_val]; omega) (by rw [Slice.len_val]))
      dsimp only at hs8_len
      obtain ⟨s9, hcopy1, hs9_eq⟩ := ok_of_spec
        (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s7 s8 (by simp only [Slice.len_val] at hs8_len; omega))
      have hs10_len : (idx_back1 s9).length = cap := by
        change (idx_back1 s9).val.length = cap
        rw [hidx1 s9, setSlice_length, ht0_view]; exact hs5_len
      have hs10_l : (idx_back1 s9).val.length = cap := hs10_len
      have ht1_view : lwB.view (back1 (idx_back1 s9)) = idx_back1 s9 :=
        hback1 (idx_back1 s9) (by rw [ht0_view, hs5_len]; exact hs10_len)
      have ht1_val : (lwB.view (back1 (idx_back1 s9))).val =
          ((lwB.view r.storage).val.setSlice! at_.val s3.val).setSlice! 0 s8.val := by
        rw [ht1_view, hidx1 s9, hs9_eq, ht0_view, hs5_val]
      refine ⟨{ r with storage := back1 (idx_back1 s9), len := len' }, ?_, rfl, hlen'v,
        by rw [ht1_view]; exact hs10_len,
        ⟨by dsimp only; rw [ht1_view, hs10_len]; exact hwf.1,
         by dsimp only; rw [ht1_view, hs10_len]; omega,
         fun _ => by dsimp only; rw [ht1_view, hs10_len]; exact hst_lt,
         fun h => by dsimp only at h; rw [ht1_view, hs10_len] at h; omega⟩, ?_, ?_⟩
      · simp only [hcap0, ↓reduceIte, hroom, bind_ok, hcount_ok, hi1, hat, hi2, hfirst_ok, hmut0,
          uncurry_apply_pair, hi3, core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice, him0,
          core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice, hi_s3, hcopy0,
          hwrap, hmut1, hi4, core.slice.index.SliceIndexRangeToUsizeSlice, him1, hi_s8, hcopy1, hlen']
      · intro k hk
        unfold ringByteAt
        simp only [show (lwB.view (back1 (idx_back1 s9))).length = cap by rw [ht1_view]; exact hs10_len,
          show (lwB.view r.storage).length = cap from rfl, show cap ≠ 0 by omega, ↓reduceIte]
        set p := (r.start.val + k) % cap
        have hp_lt : p < cap := Nat.mod_lt _ hcap_pos
        have hp_ge_i4 : i4.val ≤ p := by
          by_contra hlt_p
          have := hmod_cancel k (r.len.val + (first.val + p)) (by omega) (by omega) (by
            rw [← Nat.add_assoc, add_mod_eq hat_eq hat_lt,
              show at_.val + (first.val + p) = p + cap by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hp_lt])
          omega
        have hp_lt_at : p < at_.val := by
          by_contra hge_at
          have := hmod_cancel k (r.len.val + (p - at_.val)) (by omega) (by omega) (by
            rw [← Nat.add_assoc, add_mod_eq hat_eq hat_lt,
              show at_.val + (p - at_.val) = p by omega, Nat.mod_eq_of_lt hp_lt])
          omega
        have hstep1 := setSlice_getElem_outside ((lwB.view r.storage).val.setSlice! at_.val s3.val) s8.val 0 p
          (by rw [setSlice_length]; exact hp_lt)
          (Or.inr (by rw [Nat.zero_add]; change s8.length ≤ p; simp only [Slice.len_val] at hs8_len; omega))
        have hstep2 := setSlice_getElem_outside (lwB.view r.storage).val s3.val at_.val p hp_lt (Or.inl hp_lt_at)
        have hget1 := List.getElem?_eq_getElem (l := (lwB.view (back1 (idx_back1 s9))).val) (i := p) (by rw [ht1_view, hs10_l]; exact hp_lt)
        have hget2 := List.getElem?_eq_getElem (l := (lwB.view r.storage).val) (i := p) hp_lt
        rw [List.getD, hget1, List.getD, hget2, Option.getD_some, Option.getD_some]
        congr 1; congr 1
        simp only [ht1_val]; exact hstep1.trans hstep2
      · intro j hj
        unfold ringByteAt
        simp only [show (lwB.view (back1 (idx_back1 s9))).length = cap by rw [ht1_view]; exact hs10_len,
          show cap ≠ 0 by omega, ↓reduceIte]
        have hidx_eq : (r.start.val + (r.len.val + j)) % cap = (at_.val + j) % cap := by
          rw [← Nat.add_assoc, add_mod_eq hat_eq hat_lt]
        rw [hidx_eq]
        have hmod_lt : (at_.val + j) % cap < cap := Nat.mod_lt _ hcap_pos
        have hget1 := List.getElem?_eq_getElem (l := (lwB.view (back1 (idx_back1 s9))).val) (i := (at_.val + j) % cap)
          (by rw [ht1_view, hs10_l]; exact hmod_lt)
        rw [List.getD, hget1, Option.getD_some, getElem!_pos data.val j hj]
        congr 1; congr 1
        by_cases hj1 : j < first.val
        · have hm : (at_.val + j) % cap = at_.val + j := Nat.mod_eq_of_lt (by omega)
          have hstep1 := setSlice_getElem_outside ((lwB.view r.storage).val.setSlice! at_.val s3.val) s8.val 0 (at_.val + j)
            (by rw [setSlice_length]; change at_.val + j < cap; omega)
            (Or.inr (by rw [Nat.zero_add]; change s8.length ≤ at_.val + j; simp only [Slice.len_val] at hs8_len; omega))
          have hstep2 := setSlice_getElem_inside (lwB.view r.storage).val s3.val at_.val j
            (by change j < s3.length; omega) (by change at_.val + j < cap; omega)
          have hs3_get : s3.val[j]'(by change j < s3.length; omega) = data.val[j] := by
            simp only [hs3_val]
            simpa only [Nat.zero_add] using
              List.getElem_slice 0 first.val j data.val ⟨by change first.val ≤ data.length; omega, by omega⟩
          simp only [hm, ht1_val]; exact (hstep1.trans hstep2).trans hs3_get
        · have hm : (at_.val + j) % cap = j - first.val := by
            rw [show at_.val + j = (j - first.val) + cap by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hstep1 := setSlice_getElem_inside ((lwB.view r.storage).val.setSlice! at_.val s3.val) s8.val 0 (j - first.val)
            (by change j - first.val < s8.length; simp only [Slice.len_val] at hs8_len; omega)
            (by rw [setSlice_length]; change 0 + (j - first.val) < cap; omega)
          have hs8_get : s8.val[j - first.val]'(by change j - first.val < s8.length; simp only [Slice.len_val] at hs8_len; omega) = data.val[j] := by
            simp only [hs8_val]
            have := List.getElem_slice first.val data.len.val (j - first.val) data.val
              ⟨by rw [Slice.len_val], by rw [Slice.len_val]; omega⟩
            simpa [Nat.add_sub_of_le (by omega : first.val ≤ j)] using this
          simp only [hm, ht1_val]; simpa only [Nat.zero_add] using hstep1.trans hs8_get
    · have hnowrap : data.length ≤ cap - at_.val := by
        have : ¬ (first.val < data.len.val) := hwrap; simp only [Slice.len_val] at this; omega
      have hfirst_eq : first.val = data.length := by omega
      refine ⟨{ r with storage := back0 (idx_back0 s4), len := len' }, ?_, rfl, hlen'v,
        by rw [ht0_view]; exact hs5_len,
        ⟨by dsimp only; rw [ht0_view, hs5_len]; exact hwf.1,
         by dsimp only; rw [ht0_view, hs5_len]; omega,
         fun _ => by dsimp only; rw [ht0_view, hs5_len]; exact hst_lt,
         fun h => by dsimp only at h; rw [ht0_view, hs5_len] at h; omega⟩, ?_, ?_⟩
      · simp only [hcap0, ↓reduceIte, hroom, bind_ok, hcount_ok, hi1, hat, hi2, hfirst_ok, hmut0,
          uncurry_apply_pair, hi3, core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice, him0,
          core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice, hi_s3, hcopy0,
          hwrap, hlen']
      · intro k hk
        unfold ringByteAt
        simp only [show (lwB.view (back0 (idx_back0 s4))).length = cap by rw [ht0_view]; exact hs5_len,
          show (lwB.view r.storage).length = cap from rfl, show cap ≠ 0 by omega, ↓reduceIte]
        set p := (r.start.val + k) % cap
        have hp_lt : p < cap := Nat.mod_lt _ hcap_pos
        have hout : p < at_.val ∨ at_.val + s3.val.length ≤ p := by
          by_contra h; push Not at h
          have hs3_l : s3.val.length = first.val := hs3_len
          have := hmod_cancel k (r.len.val + (p - at_.val)) (by omega) (by omega) (by
            rw [← Nat.add_assoc, add_mod_eq hat_eq hat_lt,
              show at_.val + (p - at_.val) = p by omega, Nat.mod_eq_of_lt hp_lt])
          omega
        have hget1 := List.getElem?_eq_getElem (l := (lwB.view (back0 (idx_back0 s4))).val) (i := p) (by rw [ht0_view, hs5_l]; exact hp_lt)
        have hget2 := List.getElem?_eq_getElem (l := (lwB.view r.storage).val) (i := p) hp_lt
        rw [List.getD, hget1, List.getD, hget2, Option.getD_some, Option.getD_some]
        congr 1; congr 1
        simp only [ht0_view, hs5_val]; exact setSlice_getElem_outside (lwB.view r.storage).val s3.val at_.val p hp_lt hout
      · intro j hj
        unfold ringByteAt
        simp only [show (lwB.view (back0 (idx_back0 s4))).length = cap by rw [ht0_view]; exact hs5_len,
          show cap ≠ 0 by omega, ↓reduceIte]
        have hidx_eq : (r.start.val + (r.len.val + j)) % cap = at_.val + j := by
          rw [← Nat.add_assoc, add_mod_eq hat_eq hat_lt]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hidx_eq]
        have hget1 := List.getElem?_eq_getElem (l := (lwB.view (back0 (idx_back0 s4))).val) (i := at_.val + j)
          (by rw [ht0_view, hs5_l]; omega)
        rw [List.getD, hget1, Option.getD_some, getElem!_pos data.val j hj]
        congr 1; congr 1
        have hstep := setSlice_getElem_inside (lwB.view r.storage).val s3.val at_.val j
          (by change j < s3.length; omega) (by change at_.val + j < cap; omega)
        have hs3_get : s3.val[j]'(by change j < s3.length; omega) = data.val[j] := by
          simp only [hs3_val]
          simpa only [Nat.zero_add] using
            List.getElem_slice 0 first.val j data.val ⟨by change first.val ≤ data.length; omega, by omega⟩
        simp only [ht0_view, hs5_val]; exact hstep.trans hs3_get

end Helpers

end TcpLayerTopCloseArriveTextSpec
