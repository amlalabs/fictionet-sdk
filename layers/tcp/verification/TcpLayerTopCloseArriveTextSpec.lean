import TcpLayerTopCloseArriveAckSyncSpec

/-! # Phase 3 (close): total 2H Aeneas `*_spec` lemmas for `note_urgent`, `Ring.write`/`write_at`/`extend`, `write_uncovered`, `hold_early`, `join_early_held`, `text_taken`, `take_text`, and `arrive_text`

Covers `arrive.Conn.arrive_text` in `Established`, `FinWait1`, and `FinWait2`
(used by `ArriveOpenFin` when `FIN = true` segments carry payload or `URG`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveSyncSpec TcpLayerTopCloseArriveAckSpec
open TcpLayerTopCloseArriveUnaSpec TcpLayerTopCloseArriveAckSyncSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTextSpec

section Helpers

private theorem u64_max_eq : UScalar.max UScalarTy.U64 = 2 ^ 64 - 1 := by
  rw [UScalar.max_def]; simp [UScalarTy.numBits]

private theorem usize_max_ge_slice_len {α : Type} (s : Slice α) :
    s.length ≤ UScalar.max UScalarTy.Usize := by
  have hb := s.len.hBounds
  rw [UScalar.max_def]
  simp only [Slice.len_val, Slice.length] at hb ⊢
  omega

private theorem usize_le_u64 (x : Usize) : x.val < 2 ^ 64 := by
  have hb := x.hBounds
  have hs : 2 ^ UScalarTy.Usize.numBits ≤ 2 ^ 64 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
  omega

private theorem cast_u64_usize (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]
  exact Nat.mod_eq_of_lt (usize_le_u64 x)

private theorem slice_len_lt_usize_bits {α : Type} (s : Slice α) :
    s.length < 2 ^ UScalarTy.Usize.numBits := by
  have := s.len.hBounds
  simpa [Slice.len_val] using this

private theorem add_ok {ty : UScalarTy} (x y : UScalar ty) (h : x.val + y.val ≤ UScalar.max ty) :
    ∃ z : UScalar ty, x + y = ok z ∧ z.val = x.val + y.val :=
  ok_of_spec (UScalar.add_spec (x := x) (y := y) h)

private theorem sub_ok {ty : UScalarTy} (x y : UScalar ty) (h : y.val ≤ x.val) :
    ∃ z : UScalar ty, x - y = ok z ∧ z.val = x.val - y.val := by
  obtain ⟨z, hz, hzv, _⟩ := ok_of_spec (UScalar.sub_spec (x := x) (y := y) h)
  exact ⟨z, hz, hzv⟩

private theorem one_usize_val : (1#usize).val = 1 := rfl
private theorem zero_usize_val : (0#usize).val = 0 := rfl

private theorem add_mod_eq {a b c m : Nat} (h : a % m = c) (hc : c < m) :
    (a + b) % m = (c + b) % m := by
  rw [Nat.add_mod a b m, Nat.add_mod c b m, h, Nat.mod_eq_of_lt hc]

private theorem seq_min64_total (a b : U64) : ∃ v, seq.min64 a b = ok v ∧ v.val = min a.val b.val :=
  seq_min64_spec a b

private theorem slice_index_total {α : Type} (s : Slice α) (i : Usize) (hi : i.val < s.length) :
    ∃ x, Slice.index_usize s i = ok x ∧ x = s.val[i.val] := by
  obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec s i hi)
  exact ⟨x, hx, hxv⟩

private theorem setSlice_length {α : Type} (l s : List α) (i : Nat) :
    (l.setSlice! i s).length = l.length := by
  simp [List.length_setSlice!]

private theorem setSlice_getElem_outside {α : Type} [Inhabited α] (l s : List α) (i k : Nat)
    (hk : k < l.length) (hout : k < i ∨ i + s.length ≤ k) :
    (l.setSlice! i s)[k]'(by rw [setSlice_length]; exact hk) = l[k] := by
  have h1 := List.getElem!_setSlice!_same l s i k hout
  rw [getElem!_pos _ k (by rw [setSlice_length]; exact hk), getElem!_pos l k hk] at h1
  exact h1

private theorem setSlice_getElem_inside {α : Type} [Inhabited α] (l s : List α) (i j : Nat)
    (hj : j < s.length) (hfit : i + j < l.length) :
    (l.setSlice! i s)[i + j]'(by rw [setSlice_length]; exact hfit) = s[j] := by
  have h1 : (l.setSlice! i s)[i + j]! = s[j]! := by
    have := List.getElem!_setSlice!_middle l s i (i + j) ⟨by omega, by omega, by omega⟩
    simpa [Nat.add_sub_cancel_left] using this
  rw [getElem!_pos _ (i + j) (by rw [setSlice_length]; exact hfit), getElem!_pos s j hj] at h1
  exact h1

theorem ring_wrap_spec (at_ cap : Usize) (_hcap : 0 < cap.val) (hbound : at_.val < 2 * cap.val) :
    ∃ w : Usize, ring.wrap at_ cap = ok w ∧ w.val = at_.val % cap.val ∧ w.val < cap.val := by
  unfold ring.wrap
  by_cases hlt : at_ < cap
  · have hv : at_.val < cap.val := hlt
    exact ⟨at_, by simp [hlt], (Nat.mod_eq_of_lt hv).symm, hv⟩
  · have hge : cap.val ≤ at_.val := by have : ¬ (at_.val < cap.val) := hlt; omega
    obtain ⟨w, hw, hwv⟩ := sub_ok at_ cap hge
    have hmod : at_.val % cap.val = at_.val - cap.val := by
      have h1 : at_.val = (at_.val - cap.val) + cap.val := by omega
      conv_lhs => rw [h1, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    exact ⟨w, by simp only [hlt, ↓reduceIte, hw], by omega, by omega⟩

theorem ring_extend_total_spec {B : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (lwB : PoolProofs.Lawful iR iM) (r : ring.Ring B) (count : Usize)
    (hwf : RingWf lwB r) (hfit : count.val ≤ (lwB.view r.storage).length - r.len.val) :
    ∃ r' : ring.Ring B,
      ring.Ring.extend iR iM r count = ok r' ∧
      r'.storage = r.storage ∧ r'.start = r.start ∧
      r'.len.val = r.len.val + count.val ∧
      RingWf lwB r' := by
  unfold ring.Ring.extend
  have hlen_le : r.len.val ≤ (lwB.view r.storage).length := hwf.2.1
  have hmax := usize_max_ge_slice_len (lwB.view r.storage)
  obtain ⟨room, hroom, hroomv⟩ := sub_ok (lwB.view r.storage).len r.len (by simpa [Slice.len_val] using hlen_le)
  simp only [Slice.len_val] at hroomv
  set c1 : Usize := if count < room then count else room
  have hc1_ok : (if count < room then ok count else ok room) = ok c1 := by dsimp only [c1]; split <;> rfl
  have hc1_v : c1.val = count.val := by
    dsimp only [c1]; split
    · rfl
    · rename_i h; have : ¬ (count.val < room.val) := h; omega
  obtain ⟨l', hl', hl'v⟩ := add_ok r.len c1 (by omega)
  refine ⟨{ r with len := l' }, ?_, rfl, rfl, by dsimp only; omega,
    ⟨hwf.1, by dsimp only; omega, hwf.2.2.1,
     fun h0 => ⟨(hwf.2.2.2 h0).1, by dsimp only at h0 ⊢; omega⟩⟩⟩
  rw [lwB.as_ref, bind_ok]; dsimp only
  rw [hroom, bind_ok, hc1_ok, bind_ok, hl', bind_ok]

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

/-! ## 2. `note_urgent`, `record_sack_recent`, `text_taken`, `runs_reached`, `join_early_held` -/

section ConnText
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem note_urgent_total_spec (c : conn.Conn B E) (seg : arrive.Seg) (base : U64)
    (hbase_lim : base.val < seq.LIMIT.val) (hbuf_lt : c.recv.buffer.len.val < 2 ^ 64 - 1)
    (hcms : ColdMaskSound c) :
    ∃ (cm : U8) (up_new : U64) (reps : conn.Reports) (rcold : conn.RecvCold),
      arrive.Conn.note_urgent iR iM eR eM c seg base =
        ok { c with
          cold_mask := cm, recv := { c.recv with urgent := up_new },
          reports := reps, recv_cold := rcold } ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound { c with
          cold_mask := cm, recv := { c.recv with urgent := up_new },
          reports := reps, recv_cold := rcold } ∧
      reps.close = c.reports.close ∧ reps.icmp = c.reports.icmp ∧
      reps.r1 = c.reports.r1 ∧
      rcold.consumed.val = c.recv.next.val - (c.recv.buffer.len.val + if c.recv.fin then 1 else 0) ∧
      rcold.ts_recent_at = c.recv_cold.ts_recent_at ∧
      rcold.sack_recent = c.recv_cold.sack_recent ∧
      rcold.sack_recent_len = c.recv_cold.sack_recent_len ∧
      rcold.early_last = c.recv_cold.early_last := by
  unfold arrive.Conn.note_urgent
  have hlen_u64 : (UScalar.cast .U64 c.recv.buffer.len).val = c.recv.buffer.len.val := cast_u64_usize _
  have hfin_u64 : (UScalar.cast_fromBool .U64 c.recv.fin).val = if c.recv.fin then 1 else 0 := by
    cases c.recv.fin <;> rfl
  obtain ⟨held, hheld, hheldv⟩ := add_ok (UScalar.cast .U64 c.recv.buffer.len) (UScalar.cast_fromBool .U64 c.recv.fin)
    (by rw [u64_max_eq, hlen_u64, hfin_u64]; split <;> omega)
  obtain ⟨i2, hi2, hi2v⟩ := seq_sub0_spec c.recv.next held
  have hlim62 : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  obtain ⟨up, hup, _⟩ := ok_of_spec
    (lift_seq_spec base (core.num.U32.wrapping_add seg.seq (UScalar.cast .U32 seg.urgent)) (by omega))
  set i5 : U64 := if up > c.recv.urgent then up else c.recv.urgent
  have hi5_ok : (if up > c.recv.urgent then ok up else ok c.recv.urgent) = ok i5 := by
    dsimp only [i5]; split <;> rfl
  have hi5_ge : up.val ≤ i5.val := by
    dsimp only [i5]; split
    · exact Nat.le_refl _
    · rename_i h; have : ¬ (c.recv.urgent.val < up.val) := h; omega
  have hcons_eq : i2.val = c.recv.next.val - (c.recv.buffer.len.val + if c.recv.fin then 1 else 0) := by omega
  by_cases hgt : up > i2
  · have hgtv : i2.val < up.val := hgt
    by_cases hsig : (¬ c.recv_cold.urgent_signaled) || (up > c.recv.urgent)
    · obtain ⟨i6, hi6, _⟩ := sub_ok i5 i2 (by omega)
      let c1 : conn.Conn B E := { c with
        recv := { c.recv with urgent := i5 },
        reports := { c.reports with urgent := true, urgent_remaining := i6, pending := true },
        recv_cold := { c.recv_cold with consumed := i2, urgent_signaled := true } }
      obtain ⟨cm, hcm, hdef, hsound⟩ := refresh_cold_mask_spec iR iM eR eM c1
      refine ⟨cm, i5, c1.reports, c1.recv_cold, ?_, hdef, hsound, rfl, rfl, rfl,
        hcons_eq, rfl, rfl, rfl, rfl⟩
      simp only [lift, bind_ok, hheld, hi2, hup, hi5_ok, hgt, ↓reduceIte, hsig, hi6, hcm, c1]
    · have hcms' : ColdMaskSound { c with
          recv := { c.recv with urgent := i5 },
          recv_cold := { c.recv_cold with consumed := i2 } } := by
        constructor
        · intro htx; exact hcms.1 (by unfold coldTx at htx ⊢; exact htx)
        · intro hrx; exact hcms.2 (by unfold coldRx at hrx ⊢; exact hrx)
      refine ⟨c.cold_mask, i5, c.reports, { c.recv_cold with consumed := i2 }, ?_, rfl, hcms',
        rfl, rfl, rfl, hcons_eq, rfl, rfl, rfl, rfl⟩
      simp only [lift, bind_ok, hheld, hi2, hup, hi5_ok, hgt, ↓reduceIte, hsig, Bool.false_eq_true]
  · have hcms' : ColdMaskSound { c with
        recv := { c.recv with urgent := i5 },
        recv_cold := { c.recv_cold with consumed := i2 } } := by
      constructor
      · intro htx; exact hcms.1 (by unfold coldTx at htx ⊢; exact htx)
      · intro hrx; exact hcms.2 (by unfold coldRx at hrx ⊢; exact hrx)
    refine ⟨c.cold_mask, i5, c.reports, { c.recv_cold with consumed := i2 }, ?_, rfl, hcms',
      rfl, rfl, rfl, hcons_eq, rfl, rfl, rfl, rfl⟩
    simp only [lift, bind_ok, hheld, hi2, hup, hi5_ok, hgt, Bool.false_eq_true, ↓reduceIte]

private theorem record_sack_recent_loop_total (a : Array U64 4#usize) (start end_ : U64) (len : Usize) :
    ∀ fuel (next : Array U64 4#usize) (out i : Usize),
      4 - i.val ≤ fuel → out.val ≤ 4 →
      ∃ (next' : Array U64 4#usize) (out' : Usize),
        arrive.Conn.record_sack_recent_loop a start end_ next out i len = ok (next', out') ∧
        out'.val ≤ 4 := by
  intro fuel
  induction fuel with
  | zero =>
    intro next out i hfuel hout
    rw [arrive.Conn.record_sack_recent_loop]
    have hnot : ¬ (((i < len) && (i < 4#usize)) && (out < 4#usize)) := by
      intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have : i.val < 4 := h.1.2; omega
    exact ⟨next, out, by simp only [hnot, Bool.false_eq_true, ↓reduceIte], hout⟩
  | succ k ih =>
    intro next out i hfuel hout
    rw [arrive.Conn.record_sack_recent_loop]
    by_cases hcond : ((i < len) && (i < 4#usize)) && (out < 4#usize)
    · have hc := hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hi4 : i.val < 4 := hc.1.2
      have ho4 : out.val < 4 := hc.2
      have h1u := one_usize_val
      have husize : 4 ≤ UScalar.max UScalarTy.Usize := by
        rw [UScalar.max_def]; rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
      obtain ⟨old, hidx, _⟩ := ok_of_spec (Array.index_usize_spec a i (by simp; omega))
      obtain ⟨i1, hi1, hi1v⟩ := add_ok i 1#usize (by omega)
      simp only [hcond, ↓reduceIte, hidx, bind_ok]
      by_cases hin : (start <= old) && (old < end_)
      · obtain ⟨n', o', hrec, ho'⟩ := ih next out i1 (by omega) hout
        exact ⟨n', o', by simp only [hin, ↓reduceIte, bind_ok, uncurry_apply_pair, hi1, hrec], ho'⟩
      · obtain ⟨a1, ha1, _⟩ := ok_of_spec (Array.update_spec next out old (by simp; omega))
        obtain ⟨out2, hout2, hout2v⟩ := add_ok out 1#usize (by omega)
        obtain ⟨n', o', hrec, ho'⟩ := ih a1 out2 i1 (by omega) (by omega)
        exact ⟨n', o', by simp only [hin, Bool.false_eq_true, ↓reduceIte, ha1, bind_ok, hout2, uncurry_apply_pair, hi1, hrec], ho'⟩
    · exact ⟨next, out, by simp only [hcond, Bool.false_eq_true, ↓reduceIte], hout⟩

theorem record_sack_recent_total_spec (c : conn.Conn B E) (start end_ : U64) :
    ∃ (sr : Array U64 4#usize) (srl : Usize),
      arrive.Conn.record_sack_recent iR iM eR eM c start end_ =
        ok { c with recv_cold := { c.recv_cold with sack_recent := sr, sack_recent_len := srl } } ∧
      srl.val ≤ 4 := by
  unfold arrive.Conn.record_sack_recent
  obtain ⟨a, ha, _⟩ := ok_of_spec (Array.update_spec (Array.repeat 4#usize 0#u64) 0#usize start (by simp))
  obtain ⟨sr, srl, hloop, hsrl⟩ :=
    record_sack_recent_loop_total c.recv_cold.sack_recent start end_ c.recv_cold.sack_recent_len
      4 a 1#usize 0#usize (by decide) (by decide)
  exact ⟨sr, srl, by simp only [ha, bind_ok, hloop, uncurry_apply_pair], hsrl⟩

theorem text_taken_total_spec (c : conn.Conn B E) :
    ∃ (ao : Bool) (tm : conn.Timers),
      arrive.Conn.text_taken iR iM eR eM c =
        ok { c with
          ack_owed := ao, timers := tm,
          recv := { c.recv with unacknowledged := core.num.U8.saturating_add c.recv.unacknowledged 1#u8 } } ∧
      tm.retransmit = c.timers.retransmit ∧ tm.time_wait = c.timers.time_wait ∧
      tm.persist = c.timers.persist ∧ tm.idle = c.timers.idle ∧
      (tm.wake.val = min tm.retransmit.val
        (min tm.ack.val (min tm.time_wait.val (min tm.persist.val tm.idle.val))) ∨
       tm = c.timers) := by
  unfold arrive.Conn.text_taken
  simp only [lift, bind_ok]
  set u1 := core.num.U8.saturating_add c.recv.unacknowledged 1#u8
  by_cases hnow : (c.ack_delay_ms = 0#u64) || (u1 >= 2#u8)
  · refine ⟨true, c.timers, ?_, rfl, rfl, rfl, rfl, Or.inr rfl⟩
    change (if (c.ack_delay_ms = 0#u64) || (u1 >= 2#u8) then _ else _) = _
    simp only [hnow, ↓reduceIte]
  · change ∃ ao tm, (if (c.ack_delay_ms = 0#u64) || (u1 >= 2#u8) then _ else _) = _ ∧ _
    simp only [hnow, Bool.false_eq_true, ↓reduceIte]
    unfold arrive.Conn.text_taken_delayed
    have hfar_pos : 1 ≤ seq.FAR.val := by unfold seq.FAR; decide
    obtain ⟨fm1, hfm1, _⟩ := sub_ok seq.FAR 1#u64 hfar_pos
    rw [hfm1, bind_ok]
    by_cases hge : c.now >= fm1
    · exact ⟨true, c.timers, by simp only [hge, ↓reduceIte], rfl, rfl, rfl, rfl, Or.inr rfl⟩
    · by_cases hfar : c.timers.ack = seq.FAR
      · set at_ := if core.num.U64.saturating_add c.now c.ack_delay_ms = seq.FAR then fm1 else core.num.U64.saturating_add c.now c.ack_delay_ms
        have harm : seq.arm c.now c.ack_delay_ms = ok at_ := by
          unfold seq.arm; simp only [lift, bind_ok]; dsimp only [at_]; split
          · exact hfm1
          · rfl
        obtain ⟨w, hw, hwv⟩ := TcpLayerTopCloseArriveAckSpec.timers_settle_spec { c.timers with ack := at_ }
        refine ⟨c.ack_owed, { c.timers with ack := at_, wake := w },
          ?_, rfl, rfl, rfl, rfl, Or.inl hwv⟩
        simp only [hge, ↓reduceIte, hfar, harm, bind_ok, conn.Conn.set_ack, hw]
      · exact ⟨c.ack_owed, c.timers, by simp only [hge, hfar, ↓reduceIte], rfl, rfl, rfl, rfl, Or.inr rfl⟩

private theorem reached_loop_total (rows : Slice assemble.Run) (len : Usize) (lo hi : Nat)
    (hok : TcpLayerSackInv.SliceRunsOk rows.val len.val lo hi) (_hlo_hi : lo ≤ hi) :
    ∀ fuel (cur : U64) (gone : Usize),
      len.val - gone.val ≤ fuel → gone.val ≤ len.val →
      lo ≤ cur.val → cur.val ≤ hi →
      ∃ (end_ : U64) (gone' : Usize),
        assemble.reached_loop rows len cur gone = ok (end_, gone') ∧
        cur.val ≤ end_.val ∧ end_.val ≤ hi ∧ gone'.val ≤ len.val ∧
        (∀ j (_hj : gone'.val ≤ j) (hjlt : j < len.val),
          end_.val < (rows.val[j]'(Nat.lt_of_lt_of_le hjlt hok.le_len)).start.val) := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur gone hfuel hgle hclo hchi
    have hnot : ¬ (gone < len) := by change ¬ (gone.val < len.val); omega
    rw [assemble.reached_loop]
    exact ⟨cur, gone, by simp [hnot], Nat.le_refl _, hchi, hgle, fun j hj hjlt => by omega⟩
  | succ k ih =>
    intro cur gone hfuel hgle hclo hchi
    rw [assemble.reached_loop]
    by_cases hlt : gone < len
    · have hltv : gone.val < len.val := hlt
      have hlen_le : len.val ≤ rows.length := hok.le_len
      obtain ⟨run, hrun, hrun_eq⟩ := slice_index_total rows gone (by omega)
      have hb := hok.bounds gone.val hltv
      have hrun_hi : run.«end».val ≤ hi := by simpa [hrun_eq] using hb.2.2
      simp only [hlt, ↓reduceIte, hrun, bind_ok]
      by_cases hgt : run.start > cur
      · have hgtv : cur.val < run.start.val := hgt
        refine ⟨cur, gone, by simp [hgt], Nat.le_refl _, hchi, hgle, ?_⟩
        intro j hj hjlt
        by_cases heq : j = gone.val
        · subst heq; simpa [hrun_eq] using hgtv
        · have hmono : ∀ a b (ha : a < len.val) (hb' : b < len.val), a < b →
              (rows.val[a]'(Nat.lt_of_lt_of_le ha hok.le_len)).start.val <
              (rows.val[b]'(Nat.lt_of_lt_of_le hb' hok.le_len)).start.val := by
            intro a b ha hb' hab
            induction b with
            | zero => omega
            | succ m ihm =>
              by_cases ham : a = m
              · subst ham
                have h1 := (hok.bounds a ha).2.1
                have h2 := hok.apart a hb'
                omega
              · have h1 := ihm (by omega) (by omega)
                have h2 := (hok.bounds m (by omega)).2.1
                have h3 := hok.apart m hb'
                omega
          have hlt_s := hmono gone.val j hltv hjlt (by omega)
          have hr_s : run.start.val = (rows.val[gone.val]'(by change gone.val < rows.length; omega)).start.val := by simp [hrun_eq]
          omega
      · set cur1 : U64 := if run.«end» > cur then run.«end» else cur
        have hcur1_ok : (if run.«end» > cur then ok run.«end» else ok cur) = ok cur1 := by
          dsimp only [cur1]; split <;> rfl
        have hcur1_ge : cur.val ≤ cur1.val := by
          dsimp only [cur1]; split
          · rename_i h; have : cur.val < run.«end».val := h; omega
          · exact Nat.le_refl _
        have hcur1_hi : cur1.val ≤ hi := by dsimp only [cur1]; split <;> omega
        have hmax := usize_max_ge_slice_len rows
        have h1u := one_usize_val
        obtain ⟨g1, hg1, hg1v⟩ := add_ok gone 1#usize (by omega)
        obtain ⟨end_, gone', hrec, h1, h2, h3, h4⟩ :=
          ih cur1 g1 (by omega) (by omega) (by omega) hcur1_hi
        exact ⟨end_, gone', by simp only [hgt, ↓reduceIte, hcur1_ok, bind_ok, hg1, hrec],
          by omega, h2, h3, h4⟩
    · exact ⟨cur, gone, by simp [hlt], Nat.le_refl _, hchi, hgle, fun j hj hjlt => by
        have : ¬ (gone.val < len.val) := hlt; omega⟩

private theorem remove_loop_shift (len count : Usize) (hcount : 0 < count.val) :
    ∀ fuel (rows : Slice assemble.Run) (k : Usize),
      len.val - (k.val + count.val) ≤ fuel → len.val ≤ rows.length →
      k.val + count.val ≤ len.val →
      ∃ rows', assemble.remove_loop rows len count k = ok rows' ∧
        rows'.length = rows.length ∧
        (∀ j, j < k.val → rows'.val[j]? = rows.val[j]?) ∧
        (∀ j, k.val ≤ j → j < len.val - count.val → rows'.val[j]? = rows.val[j + count.val]?) := by
  intro fuel
  induction fuel with
  | zero =>
    intro rows k hfuel hlen hk
    have hnot : ¬ (k.val + count.val < len.val) := by omega
    rw [assemble.remove_loop]
    have hmax := usize_max_ge_slice_len rows
    obtain ⟨kc, hkc, hkcv⟩ := add_ok k count (by omega)
    have hltf : ¬ (kc < len) := by change ¬ (kc.val < len.val); omega
    exact ⟨rows, by simp only [hkc, bind_ok, hltf, ↓reduceIte], rfl, fun _ _ => rfl, fun j hj1 hj2 => by omega⟩
  | succ m ih =>
    intro rows k hfuel hlen hk
    rw [assemble.remove_loop]
    have hmax := usize_max_ge_slice_len rows
    have h1u := one_usize_val
    obtain ⟨kc, hkc, hkcv⟩ := add_ok k count (by omega)
    by_cases hlt : kc < len
    · have hltv : kc.val < len.val := hlt
      obtain ⟨v, hv, hveq⟩ := slice_index_total rows kc (by omega)
      obtain ⟨rows1, hrows1, hr1_eq⟩ := ok_of_spec (Slice.update_spec rows k v (by omega))
      have hr1v : rows1.val = rows.val.set k.val v := by rw [hr1_eq]; simp [Slice.set, Slice.setAtNat]
      have hr1len : rows1.length = rows.length := by change rows1.val.length = rows.val.length; rw [hr1v, List.length_set]
      obtain ⟨k1, hk1, hk1v⟩ := add_ok k 1#usize (by omega)
      obtain ⟨rows', hrec, hr'len, hpre, hsh⟩ := ih rows1 k1 (by omega) (by omega) (by omega)
      refine ⟨rows', by simp only [hkc, bind_ok, hlt, ↓reduceIte, hv, hrows1, hk1, hrec],
        hr'len.trans hr1len, ?_, ?_⟩
      · intro j hj
        rw [hpre j (by omega), hr1v, List.getElem?_set_ne (by omega)]
      · intro j hj1 hj2
        by_cases hjk : j = k.val
        · subst hjk
          rw [hpre k.val (by omega), hr1v, List.getElem?_set_self (by change k.val < rows.length; omega), hveq,
              List.getElem?_eq_getElem (by change k.val + count.val < rows.length; omega)]
          have hget_eq : ∀ a b (ha : a < rows.val.length) (hb : b < rows.val.length), a = b →
              rows.val[a]'ha = rows.val[b]'hb := by intro a b _ _ hab; subst hab; rfl
          exact congrArg some (hget_eq _ _ _ _ hkcv)
        · rw [hsh j (by omega) hj2, hr1v, List.getElem?_set_ne (by omega)]
    · have hge : len.val ≤ kc.val := by have : ¬ (kc.val < len.val) := hlt; omega
      exact ⟨rows, by simp only [hkc, bind_ok, hlt, ↓reduceIte], rfl, fun _ _ => rfl, fun j hj1 hj2 => by omega⟩

theorem runs_reached_total_spec (lwE : PoolProofs.Lawful eR eM) (r : assemble.Runs E)
    (next : U64) (lo hi : Nat)
    (hinv : TcpLayerSackInv.RunsInv lwE r lo hi) (hlo_le : lo ≤ next.val) (hle : next.val ≤ hi) :
    ∃ (end_ : U64) (r' : assemble.Runs E),
      assemble.Runs.reached eR eM r next = ok (end_, r') ∧
      next.val ≤ end_.val ∧ end_.val ≤ hi ∧
      r'.len.val ≤ r.len.val ∧
      TcpLayerSackInv.RunsInv lwE r' end_.val hi ∧
      (lwE.view r'.rows).length = (lwE.view r.rows).length := by
  unfold assemble.Runs.reached assemble.reached
  obtain ⟨back, hmut, hback⟩ := lwE.as_mut r.rows
  have hok := TcpLayerSackInv.runsInv_to_sliceRunsOk hinv
  have hok_len : r.len.val ≤ (lwE.view r.rows).length := hok.le_len
  obtain ⟨end_, gone, hloop, hend_ge, hend_hi, hgone_le, hrem_gt⟩ :=
    reached_loop_total (lwE.view r.rows) r.len lo hi hok (by omega)
      r.len.val next 0#usize (by omega) (Nat.zero_le _) hlo_le hle
  have hrem : ∃ left s1, assemble.remove (lwE.view r.rows) r.len 0#usize gone = ok (left, s1) ∧
      left.val = r.len.val - gone.val ∧ s1.length = (lwE.view r.rows).length ∧
      ∀ j, j < left.val → s1.val[j]? = (lwE.view r.rows).val[j + gone.val]? := by
    unfold assemble.remove
    by_cases hg0 : gone = 0#usize
    · subst hg0
      exact ⟨r.len, lwE.view r.rows, by simp, by simp, rfl, fun j _ => by simp⟩
    · have hgpos : 0 < gone.val := by
        have : gone.val ≠ 0 := fun h => hg0 (UScalar.eq_of_val_eq h); omega
      have h0u := zero_usize_val
      obtain ⟨s1, hs1, hs1len, _, hsh⟩ := remove_loop_shift r.len gone hgpos r.len.val
        (lwE.view r.rows) 0#usize (by omega) hok_len (by omega)
      obtain ⟨left, hleft, hleftv⟩ := sub_ok r.len gone hgone_le
      exact ⟨left, s1, by simp only [hg0, ↓reduceIte, hs1, bind_ok, hleft], hleftv, hs1len,
        fun j hj => hsh j (Nat.zero_le _) (by omega)⟩
  obtain ⟨left, s1, hrem_ok, hleftv, hs1len, hsh⟩ := hrem
  have hs1_view : lwE.view (back s1) = s1 := hback s1 hs1len
  have hsok' : TcpLayerSackInv.SliceRunsOk s1.val left.val end_.val hi := by
    have hs1_l : s1.val.length = (lwE.view r.rows).length := hs1len
    have hr_l : (lwE.view r.rows).val.length = (lwE.view r.rows).length := rfl
    refine ⟨by omega, ?_, ?_⟩
    · intro j hj
      have hsrc := hsh j hj
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hsrc
      have heq := Option.some.inj hsrc
      have hb := hok.bounds (j + gone.val) (by omega)
      have hgt := hrem_gt (j + gone.val) (by omega) (by omega)
      rw [heq]; exact ⟨by omega, hb.2.1, hb.2.2⟩
    · intro j hj
      have h1 := hsh j (by omega)
      have h2 := hsh (j + 1) hj
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h1
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h2
      have he1 := Option.some.inj h1
      have he2 := Option.some.inj h2
      have hap := hok.apart (j + gone.val) (by omega)
      have hidx : j + 1 + gone.val = j + gone.val + 1 := by omega
      rw [he1, he2]; simpa [hidx] using hap
  have hinv' : TcpLayerSackInv.RunsInv lwE { rows := back s1, len := left } end_.val hi := by
    apply TcpLayerSackInv.sliceRunsOk_to_runsInv
    simpa [hs1_view] using hsok'
  refine ⟨end_, { rows := back s1, len := left }, ?_, hend_ge, hend_hi, by dsimp only; omega, hinv', by dsimp only; rw [hs1_view]; exact hs1len⟩
  simp only [hmut, bind_ok, uncurry_apply_pair, hloop, hrem_ok]

theorem join_early_held_total_spec (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (lo : Nat) (hcms : ColdMaskSound c) (hwfB : RingWf lwB c.recv.buffer)
    (hearly : TcpLayerSackInv.RunsInv lwE c.recv.early lo
      (min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val))))
    (hlo_le : lo ≤ c.recv.next.val) (hnext_le : c.recv.next.val ≤ c.recv.edge.val) :
    ∃ (cm : U8) (nxt' : U64) (buf' : ring.Ring B) (early' : assemble.Runs E),
      arrive.Conn.join_early_held iR iM eR eM c =
        ok { c with
          ack_owed := true, cold_mask := cm,
          recv := { c.recv with next := nxt', buffer := buf', early := early' } } ∧
      c.recv.next.val ≤ nxt'.val ∧
      nxt'.val ≤ min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val)) ∧
      buf'.storage = c.recv.buffer.storage ∧ buf'.start = c.recv.buffer.start ∧
      buf'.len.val = c.recv.buffer.len.val + (nxt'.val - c.recv.next.val) ∧
      RingWf lwB buf' ∧
      TcpLayerSackInv.RunsInv lwE early' nxt'.val
        (min c.recv.edge.val (nxt'.val + ((lwB.view buf'.storage).length - buf'.len.val))) ∧
      (lwE.view early'.rows).length = (lwE.view c.recv.early.rows).length ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound { c with
        ack_owed := true, cold_mask := cm,
        recv := { c.recv with next := nxt', buffer := buf', early := early' } } := by
  unfold arrive.Conn.join_early_held
  set hi := min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val))
  obtain ⟨end_, early', hreach, hend_ge, hend_hi, hlen_le, hearly', hcap'⟩ :=
    runs_reached_total_spec eR eM lwE c.recv.early c.recv.next lo hi hearly hlo_le (by dsimp only [hi]; omega)
  simp only [hreach, bind_ok, uncurry_apply_pair]
  by_cases hgt : end_ > c.recv.next
  · have hgtv : c.recv.next.val < end_.val := hgt
    obtain ⟨delta, hdelta, hdeltav⟩ := sub_ok end_ c.recv.next hend_ge
    have hdelta_le_cap : delta.val ≤ (lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val := by
      dsimp only [hi] at hend_hi; omega
    have hcap_lt : (lwB.view c.recv.buffer.storage).length < 2 ^ UScalarTy.Usize.numBits :=
      slice_len_lt_usize_bits _
    have hcast_d : (UScalar.cast .Usize delta).val = delta.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨buf', hext, hst, hstart, hlen', hwfB'⟩ :=
      ring_extend_total_spec iR iM lwB c.recv.buffer (UScalar.cast .Usize delta) hwfB (by omega)
    let c1 : conn.Conn B E := { c with
      ack_owed := true,
      recv := { c.recv with next := end_, buffer := buf', early := early' } }
    obtain ⟨cm, hcm, hdef, hsound⟩ := refresh_cold_mask_spec iR iM eR eM c1
    have hhi_eq : min c.recv.edge.val (end_.val + ((lwB.view buf'.storage).length - buf'.len.val)) = hi := by
      rw [hst, hlen']; dsimp only [hi]; omega
    refine ⟨cm, end_, buf', early', ?_, hend_ge, hend_hi, hst, hstart, by omega, hwfB',
      by rw [hhi_eq]; exact hearly', hcap', hdef, hsound⟩
    simp only [hgt, ↓reduceIte, hdelta, bind_ok, lift, hext, hcm, c1]
  · have heq : end_.val = c.recv.next.val := by have : ¬ (c.recv.next.val < end_.val) := hgt; omega
    have hcms' : ColdMaskSound { c with ack_owed := true, recv := { c.recv with early := early' } } := by
      constructor
      · intro htx
        apply hcms.1
        unfold coldTx at htx ⊢
        by_cases hpos : 0 < early'.len.val
        · have hpos0 : 0 < c.recv.early.len.val := by omega
          simp [hpos0]
        · simp only [decide_eq_false hpos, Bool.or_false] at htx
          cases decide (0 < c.recv.early.len.val) <;> simp_all
      · intro hrx; exact hcms.2 (by unfold coldRx at hrx ⊢; exact hrx)
    refine ⟨c.cold_mask, c.recv.next, c.recv.buffer, early', ?_, Nat.le_refl _, by dsimp only [hi]; omega,
      rfl, rfl, by omega, hwfB, by simpa [heq] using hearly', hcap', rfl, hcms'⟩
    simp only [hgt, ↓reduceIte]

/-! ## 3. `write_uncovered`, `hold_early`, `take_text`, and `arrive_text` -/

private theorem write_uncovered_loop_total (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (t : E) (start_pos : U64) (data : Slice U8) (base end_pos : U64) (len : Usize)
    (hlen : len.val ≤ (lwE.view t).length)
    (hbase_st : base.val ≤ start_pos.val) (hend_eq : end_pos.val = start_pos.val + data.length) :
    ∀ fuel (r : ring.Ring B) (cur : U64) (i : Usize),
      len.val - i.val ≤ fuel → i.val ≤ len.val →
      RingWf lwB r →
      start_pos.val ≤ cur.val → cur.val ≤ end_pos.val →
      end_pos.val - base.val ≤ (lwB.view r.storage).length - r.len.val →
      ∃ (r' : ring.Ring B) (cur' : U64),
        arrive.Conn.write_uncovered_loop iR iM eR r t start_pos data base end_pos cur i len =
          ok (r', cur') ∧
        r'.start = r.start ∧ r'.len = r.len ∧
        (lwB.view r'.storage).length = (lwB.view r.storage).length ∧
        RingWf lwB r' ∧ start_pos.val ≤ cur'.val ∧
        (∀ k, k < r.len.val → ringByteAt lwB r' k = ringByteAt lwB r k) := by
  intro fuel
  induction fuel with
  | zero =>
    intro r cur i hfuel hile hwf hsc hce hfit
    rw [arrive.Conn.write_uncovered_loop]
    have hnot : ¬ ((i < len) && (cur < end_pos)) := by
      intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have : i.val < len.val := h.1; omega
    exact ⟨r, cur, by simp only [hnot, Bool.false_eq_true, ↓reduceIte], rfl, rfl, rfl, hwf, hsc, fun _ _ => rfl⟩
  | succ m ih =>
    intro r cur i hfuel hile hwf hsc hce hfit
    rw [arrive.Conn.write_uncovered_loop]
    by_cases hcond : (i < len) && (cur < end_pos)
    · have hc := hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hilt : i.val < len.val := hc.1
      have hclt : cur.val < end_pos.val := hc.2
      obtain ⟨run, hrun, _⟩ := slice_index_total (lwE.view t) i (by omega)
      have hmaxE := usize_max_ge_slice_len (lwE.view t)
      have h1u := one_usize_val
      obtain ⟨i1, hi1, hi1v⟩ := add_ok i 1#usize (by omega)
      simp only [hcond, ↓reduceIte, lwE.as_ref, bind_ok, hrun]
      by_cases h1 : run.«end» <= cur
      · obtain ⟨r', cur', hrec, hst, hln, hcp, hwf', hsc', hby⟩ :=
          ih r cur i1 (by omega) (by omega) hwf hsc hce hfit
        exact ⟨r', cur', by simp only [h1, ↓reduceIte, hi1, bind_ok, hrec], hst, hln, hcp, hwf', hsc', hby⟩
      · by_cases h2 : run.start >= end_pos
        · exact ⟨r, cur, by simp only [h1, h2, ↓reduceIte], rfl, rfl, rfl, hwf, hsc, fun _ _ => rfl⟩
        · have hrun_lt_end : run.start.val < end_pos.val := by
            have : ¬ (end_pos.val ≤ run.start.val) := h2; omega
          have hr1 : ∃ r1 : ring.Ring B,
              (if cur < run.start then do
                let i1 ← cur - base
                let off ← lift (UScalar.cast .Usize i1)
                let i2 ← cur - start_pos
                let d_from ← lift (UScalar.cast .Usize i2)
                let i3 ← run.start - start_pos
                let d_to ← lift (UScalar.cast .Usize i3)
                let s1 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) data
                  { start := d_from, «end» := d_to }
                ring.Ring.write_at iR iM r off s1
               else ok r) = ok r1 ∧
              r1.start = r.start ∧ r1.len = r.len ∧
              (lwB.view r1.storage).length = (lwB.view r.storage).length ∧
              RingWf lwB r1 ∧
              (∀ k, k < r.len.val → ringByteAt lwB r1 k = ringByteAt lwB r k) := by
            by_cases h3 : cur < run.start
            · have h3v : cur.val < run.start.val := h3
              obtain ⟨j1, hj1, hj1v⟩ := sub_ok cur base (by omega)
              obtain ⟨j2, hj2, hj2v⟩ := sub_ok cur start_pos hsc
              obtain ⟨j3, hj3, hj3v⟩ := sub_ok run.start start_pos (by omega)
              have hcap_lt : (lwB.view r.storage).length < 2 ^ UScalarTy.Usize.numBits := slice_len_lt_usize_bits _
              have hdata_lt : data.length < 2 ^ UScalarTy.Usize.numBits := slice_len_lt_usize_bits _
              have hoff_v : (UScalar.cast .Usize j1).val = j1.val := by
                rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by omega)
              have hdf_v : (UScalar.cast .Usize j2).val = j2.val := by
                rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by omega)
              have hdt_v : (UScalar.cast .Usize j3).val = j3.val := by
                rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by omega)
              obtain ⟨s1, hs1, _, hs1_len⟩ := ok_of_spec
                (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
                  { start := UScalar.cast .Usize j2, «end» := UScalar.cast .Usize j3 }
                  data (by change (UScalar.cast .Usize j2).val ≤ (UScalar.cast .Usize j3).val; omega)
                  (by change (UScalar.cast .Usize j3).val ≤ data.length; omega))
              dsimp only at hs1_len
              obtain ⟨r1, hwa, hst1, hln1, hcp1, hwf1, hout1, _⟩ :=
                ring_write_at_total_spec iR iM lwB r (UScalar.cast .Usize j1) s1 hwf (by omega)
              refine ⟨r1, ?_, hst1, hln1, hcp1, hwf1,
                fun k hk => hout1 k (by have := hwf.2.1; omega) (Or.inl (by omega))⟩
              simp only [h3, ↓reduceIte, hj1, bind_ok, lift, hj2, hj3,
                core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice, hs1, hwa]
            · exact ⟨r, by simp only [h3, ↓reduceIte], rfl, rfl, rfl, hwf, fun _ _ => rfl⟩
          obtain ⟨r1, hr1_ok, hst1, hln1, hcp1, hwf1, hby1⟩ := hr1
          set cur1 : U64 := if run.«end» > cur then run.«end» else cur
          have hcur1_ok : (if run.«end» > cur then ok run.«end» else ok cur) = ok cur1 := by
            dsimp only [cur1]; split <;> rfl
          have hcur1_ge : start_pos.val ≤ cur1.val := by
            dsimp only [cur1]; split
            · rename_i h; have : cur.val < run.«end».val := h; omega
            · exact hsc
          by_cases hcur1_le : cur1.val ≤ end_pos.val
          · obtain ⟨r', cur', hrec, hst', hln', hcp', hwf', hsc', hby'⟩ :=
              ih r1 cur1 i1 (by omega) (by omega) hwf1 hcur1_ge hcur1_le (by rw [hcp1, hln1]; exact hfit)
            exact ⟨r', cur', by simp only [h1, h2, ↓reduceIte, hr1_ok, bind_ok, hcur1_ok, hi1, hrec],
              hst'.trans hst1, hln'.trans hln1, hcp'.trans hcp1, hwf', hsc',
              fun k hk => (hby' k (by rw [hln1]; exact hk)).trans (hby1 k hk)⟩
          · have hnext : arrive.Conn.write_uncovered_loop iR iM eR r1 t start_pos data base end_pos cur1 i1 len =
                ok (r1, cur1) := by
              rw [arrive.Conn.write_uncovered_loop]
              have hnot : ¬ ((i1 < len) && (cur1 < end_pos)) := by
                intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
                have : cur1.val < end_pos.val := h.2; omega
              simp only [hnot, Bool.false_eq_true, ↓reduceIte]
            exact ⟨r1, cur1, by simp only [h1, h2, ↓reduceIte, hr1_ok, bind_ok, hcur1_ok, hi1, hnext],
              hst1, hln1, hcp1, hwf1, hcur1_ge, hby1⟩
    · exact ⟨r, cur, by simp only [hcond, Bool.false_eq_true, ↓reduceIte], rfl, rfl, rfl, hwf, hsc, fun _ _ => rfl⟩

theorem write_uncovered_total_spec (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (start_pos : U64) (data : Slice U8)
    (hwfB : RingWf lwB c.recv.buffer)
    (hlenE : c.recv.early.len.val ≤ (lwE.view c.recv.early.rows).length)
    (hbase_st : c.recv.next.val ≤ start_pos.val)
    (hfit : start_pos.val + data.length ≤ c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val))
    (hlim : start_pos.val + data.length ≤ seq.LIMIT.val) :
    ∃ r' : ring.Ring B,
      arrive.Conn.write_uncovered iR iM eR eM c start_pos data =
        ok { c with recv := { c.recv with buffer := r' } } ∧
      r'.start = c.recv.buffer.start ∧ r'.len = c.recv.buffer.len ∧
      (lwB.view r'.storage).length = (lwB.view c.recv.buffer.storage).length ∧
      RingWf lwB r' ∧
      (∀ k, k < c.recv.buffer.len.val → ringByteAt lwB r' k = ringByteAt lwB c.recv.buffer k) := by
  unfold arrive.Conn.write_uncovered
  have hcast_d : (UScalar.cast .U64 data.len).val = data.length := by
    rw [cast_u64_usize, Slice.len_val]
  have hlim_val : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; decide
  obtain ⟨end_pos, hend, hendv⟩ := add_ok start_pos (UScalar.cast .U64 data.len) (by rw [u64_max_eq, hcast_d]; omega)
  have h0u := zero_usize_val
  obtain ⟨r1, cur1, hloop, hst1, hln1, hcp1, hwf1, hsc1, hby1⟩ :=
    write_uncovered_loop_total iR iM eR eM lwB lwE c.recv.early.rows start_pos data c.recv.next end_pos
      c.recv.early.len hlenE hbase_st (by omega) c.recv.early.len.val c.recv.buffer start_pos 0#usize
      (by omega) (Nat.zero_le _) hwfB (Nat.le_refl _) (by omega) (by omega)
  simp only [lift, bind_ok, hend, hloop, uncurry_apply_pair]
  by_cases hlt : cur1 < end_pos
  · have hltv : cur1.val < end_pos.val := hlt
    obtain ⟨j2, hj2, hj2v⟩ := sub_ok cur1 c.recv.next (by omega)
    obtain ⟨j3, hj3, hj3v⟩ := sub_ok cur1 start_pos hsc1
    have hcap_lt : (lwB.view r1.storage).length < 2 ^ UScalarTy.Usize.numBits := slice_len_lt_usize_bits _
    have hdata_lt : data.length < 2 ^ UScalarTy.Usize.numBits := slice_len_lt_usize_bits _
    have hoff_v : (UScalar.cast .Usize j2).val = j2.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by omega)
    have hdf_v : (UScalar.cast .Usize j3).val = j3.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨s, hs, _, hs_len⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := UScalar.cast .Usize j3 }
        data (by change (UScalar.cast .Usize j3).val ≤ data.length; omega))
    dsimp only at hs_len
    obtain ⟨r2, hwa, hst2, hln2, hcp2, hwf2, hout2, _⟩ :=
      ring_write_at_total_spec iR iM lwB r1 (UScalar.cast .Usize j2) s hwf1 (by rw [hcp1, hln1]; omega)
    refine ⟨r2, ?_, hst2.trans hst1, hln2.trans hln1, hcp2.trans hcp1, hwf2,
      fun k hk => (hout2 k (by rw [hcp1]; have := hwfB.2.1; omega) (Or.inl (by rw [hln1]; omega))).trans (hby1 k hk)⟩
    simp only [hlt, ↓reduceIte, hj2, bind_ok, lift, hj3,
      core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice, hs, hwa]
  · exact ⟨r1, by simp only [hlt, ↓reduceIte], hst1, hln1, hcp1, hwf1, hby1⟩

private theorem receive_window_total (c : conn.Conn B E) :
    ∃ w : U64, conn.Conn.receive_window iR iM eR eM c = ok w ∧ w.val = c.recv.edge.val - c.recv.next.val := by
  unfold conn.Conn.receive_window; exact seq_sub0_spec c.recv.edge c.recv.next

private theorem conn_room_total (lwB : PoolProofs.Lawful iR iM) (c : conn.Conn B E)
    (hwfB : RingWf lwB c.recv.buffer) :
    ∃ rm : U64, conn.Conn.room iR iM eR eM c = ok rm ∧
      rm.val = (lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val := by
  unfold conn.Conn.room ring.Ring.room
  obtain ⟨rm, hrm, hrmv⟩ := sub_ok (lwB.view c.recv.buffer.storage).len c.recv.buffer.len
    (by simpa [Slice.len_val] using hwfB.2.1)
  simp only [Slice.len_val] at hrmv
  refine ⟨UScalar.cast .U64 rm, by simp only [lwB.as_ref, bind_ok, hrm], by rw [cast_u64_usize, hrmv]⟩

theorem hold_early_total_spec (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (at_ text : Usize) (bytes : Slice U8) (position : U64)
    (hcms : ColdMaskSound c) (hwfB : RingWf lwB c.recv.buffer)
    (hearly : TcpLayerSackInv.RunsInv lwE c.recv.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val))))
    (hnext_le : c.recv.next.val ≤ c.recv.edge.val) (hedge_lim : c.recv.edge.val ≤ seq.LIMIT.val)
    (hpos_gt : c.recv.next.val < position.val) (hat_fit : at_.val + text.val ≤ bytes.length) :
    ∃ (cm : U8) (buf' : ring.Ring B) (early' : assemble.Runs E) (rcold' : conn.RecvCold),
      arrive.Conn.hold_early iR iM eR eM c at_ text bytes position =
        ok { c with
          ack_owed := true, cold_mask := cm,
          recv := { c.recv with buffer := buf', early := early' }, recv_cold := rcold' } ∧
      buf'.start = c.recv.buffer.start ∧ buf'.len = c.recv.buffer.len ∧
      (lwB.view buf'.storage).length = (lwB.view c.recv.buffer.storage).length ∧
      RingWf lwB buf' ∧
      (∀ k, k < c.recv.buffer.len.val → ringByteAt lwB buf' k = ringByteAt lwB c.recv.buffer k) ∧
      TcpLayerSackInv.RunsInv lwE early' c.recv.next.val
        (min c.recv.edge.val (c.recv.next.val + ((lwB.view buf'.storage).length - buf'.len.val))) ∧
      (lwE.view early'.rows).length = (lwE.view c.recv.early.rows).length ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound { c with
        ack_owed := true, cold_mask := cm,
        recv := { c.recv with buffer := buf', early := early' }, recv_cold := rcold' } ∧
      rcold'.consumed = c.recv_cold.consumed ∧ rcold'.urgent_signaled = c.recv_cold.urgent_signaled ∧
      rcold'.ts_recent_at = c.recv_cold.ts_recent_at := by
  unfold arrive.Conn.hold_early
  obtain ⟨off, hoff, hoffv⟩ := sub_ok position c.recv.next (by omega)
  obtain ⟨win, hwin, hwinv⟩ := receive_window_total iR iM eR eM { c with ack_owed := true }
  obtain ⟨rm, hrm, hrmv⟩ := conn_room_total iR iM eR eM lwB { c with ack_owed := true } hwfB
  dsimp only at hwinv hrmv
  obtain ⟨lim, hlim, hlimv⟩ := seq_min64_total win rm
  rw [hoff, bind_ok, hwin, bind_ok, hrm, bind_ok, hlim, bind_ok]
  by_cases hge : off >= lim
  · have hcms' : ColdMaskSound { c with ack_owed := true } := by
      constructor <;> [exact hcms.1; exact hcms.2]
    exact ⟨c.cold_mask, c.recv.buffer, c.recv.early, c.recv_cold, by simp only [hge, ↓reduceIte],
      rfl, rfl, rfl, hwfB, fun _ _ => rfl, hearly, rfl, rfl, hcms', rfl, rfl, rfl⟩
  · have hlt_lim : off.val < lim.val := by have : ¬ (lim.val ≤ off.val) := hge; omega
    obtain ⟨rem, hrem, hremv⟩ := sub_ok lim off (by omega)
    obtain ⟨cnt, hcnt, hcntv⟩ := seq_min64_total (UScalar.cast .U64 text) rem
    have htxt_u64 : (UScalar.cast .U64 text).val = text.val := cast_u64_usize text
    have hcap_lt : (lwB.view c.recv.buffer.storage).length < 2 ^ UScalarTy.Usize.numBits :=
      slice_len_lt_usize_bits _
    have hcnt_u : (UScalar.cast .Usize cnt).val = cnt.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by omega)
    have hoff_u : (UScalar.cast .Usize off).val = off.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by omega)
    have hlim_val : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; decide
    have hmaxB := usize_max_ge_slice_len bytes
    obtain ⟨end_p, hend_p, hend_pv⟩ := add_ok position cnt (by rw [u64_max_eq]; omega)
    obtain ⟨at_end, hat_end, hat_endv⟩ := add_ok at_ (UScalar.cast .Usize cnt) (by omega)
    obtain ⟨sl, hsl, _, hsl_len⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
        { start := at_, «end» := at_end } bytes
        (by change at_.val ≤ at_end.val; omega) (by change at_end.val ≤ bytes.length; omega))
    dsimp only at hsl_len
    set hi := min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val))
    have hpos_lo : c.recv.next.val ≤ position.val := by omega
    have hend_hi : end_p.val ≤ hi := by dsimp only [hi]; omega
    simp only [hge, ↓reduceIte, lift, bind_ok, hrem, hcnt]
    by_cases he0 : c.recv.early.len = 0#usize
    · simp only [he0, ↓reduceIte, hend_p, bind_ok]
      obtain ⟨o, early1, hadd, hearly1, hcap1, hnone1, hidx_lt⟩ :=
        runs_add_at_total eR eM lwE c.recv.early position end_p c.recv.next.val hi hearly hpos_lo hend_hi
      simp only [hadd, bind_ok, uncurry_apply_pair]
      cases o with
      | none =>
        have he1_eq : early1.len = c.recv.early.len := hnone1 rfl
        have hcms' : ColdMaskSound { c with ack_owed := true, recv := { c.recv with early := early1 } } := by
          constructor
          · intro htx; apply hcms.1; unfold coldTx at htx ⊢; rwa [he1_eq] at htx
          · intro hrx; exact hcms.2 (by unfold coldRx at hrx ⊢; exact hrx)
        exact ⟨c.cold_mask, c.recv.buffer, early1, c.recv_cold, rfl,
          rfl, rfl, rfl, hwfB, fun _ _ => rfl, hearly1, hcap1, rfl, hcms', rfl, rfl, rfl⟩
      | some idx =>
        have hidx_v : idx.val < (lwE.view early1.rows).length := Nat.lt_of_lt_of_le (hidx_lt idx rfl) hearly1.len_le
        obtain ⟨run, hrun, _⟩ := slice_index_total (lwE.view early1.rows) idx hidx_v
        let s1_pre : conn.Conn B E := { c with
          ack_owed := true,
          recv := { c.recv with early := early1 },
          recv_cold := { c.recv_cold with early_last := idx } }
        obtain ⟨sr, srl, hsr, _⟩ := record_sack_recent_total_spec iR iM eR eM s1_pre run.start run.«end»
        obtain ⟨buf1, hwa, hst1, hln1, hcp1, hwf1, hout1, _⟩ :=
          ring_write_at_total_spec iR iM lwB c.recv.buffer (UScalar.cast .Usize off) sl hwfB (by omega)
        let c_fin : conn.Conn B E := { s1_pre with
          recv := { c.recv with buffer := buf1, early := early1 },
          recv_cold := { s1_pre.recv_cold with sack_recent := sr, sack_recent_len := srl } }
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
        write_uncovered_total_spec iR iM eR eM lwB lwE { c with ack_owed := true } position sl
          hwfB hearly.len_le (by dsimp only; omega) (by dsimp only; omega) (by omega)
      rw [hwu, bind_ok, hend_p, bind_ok]
      obtain ⟨o, early1, hadd1, hearly1, hcap1, hnone1, hidx1⟩ :=
        runs_add_at_total eR eM lwE c.recv.early position end_p c.recv.next.val hi hearly hpos_lo hend_hi
      simp only [hadd1, bind_ok, uncurry_apply_pair]
      have he_pos : 0 < c.recv.early.len.val := by
        have : c.recv.early.len.val ≠ 0 := fun hv => he0 (UScalar.eq_of_val_eq hv); omega
      have hhi_eq : min c.recv.edge.val (c.recv.next.val + ((lwB.view buf1.storage).length - buf1.len.val)) = hi := by
        rw [hcp1, hln1]
      have hfinish : ∀ (early2 : assemble.Runs E) (added : Option Usize),
          TcpLayerSackInv.RunsInv lwE early2 c.recv.next.val hi →
          (lwE.view early2.rows).length = (lwE.view c.recv.early.rows).length →
          (∀ idx, added = some idx → idx.val < early2.len.val) →
          ∃ (cm : U8) (buf' : ring.Ring B) (early' : assemble.Runs E) (rcold' : conn.RecvCold),
            (match added with
             | none => ok { c with ack_owed := true, recv := { c.recv with buffer := buf1, early := early2 } }
             | some idx => do
                 let s1 ← eR.as_ref early2.rows
                 let run ← Slice.index_usize s1 idx
                 let self2 ← arrive.Conn.record_sack_recent iR iM eR eM
                   { c with
                     ack_owed := true, recv := { c.recv with buffer := buf1, early := early2 },
                     recv_cold := { c.recv_cold with early_last := idx } } run.start run.«end»
                 conn.Conn.refresh_cold_mask iR iM eR eM self2) =
            ok { c with
              ack_owed := true, cold_mask := cm,
              recv := { c.recv with buffer := buf', early := early' }, recv_cold := rcold' } ∧
            buf'.start = c.recv.buffer.start ∧ buf'.len = c.recv.buffer.len ∧
            (lwB.view buf'.storage).length = (lwB.view c.recv.buffer.storage).length ∧
            RingWf lwB buf' ∧
            (∀ k, k < c.recv.buffer.len.val → ringByteAt lwB buf' k = ringByteAt lwB c.recv.buffer k) ∧
            TcpLayerSackInv.RunsInv lwE early' c.recv.next.val
              (min c.recv.edge.val (c.recv.next.val + ((lwB.view buf'.storage).length - buf'.len.val))) ∧
            (lwE.view early'.rows).length = (lwE.view c.recv.early.rows).length ∧
            (cm.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
            ColdMaskSound { c with
              ack_owed := true, cold_mask := cm,
              recv := { c.recv with buffer := buf', early := early' }, recv_cold := rcold' } ∧
            rcold'.consumed = c.recv_cold.consumed ∧ rcold'.urgent_signaled = c.recv_cold.urgent_signaled ∧
            rcold'.ts_recent_at = c.recv_cold.ts_recent_at := by
        intro early2 added hearly2 hcap2 hidx2
        cases added with
        | none =>
          have hcms' : ColdMaskSound { c with
              ack_owed := true,
              recv := { c.recv with buffer := buf1, early := early2 } } := by
            constructor
            · intro htx; apply hcms.1; unfold coldTx at htx ⊢
              have h1 : decide (0 < c.recv.early.len.val) = true := decide_eq_true he_pos
              simp [h1]
            · intro hrx; exact hcms.2 (by unfold coldRx at hrx ⊢; exact hrx)
          exact ⟨c.cold_mask, buf1, early2, c.recv_cold, rfl,
            hst1, hln1, hcp1, hwf1, hby1, by rw [hhi_eq]; exact hearly2, hcap2, rfl, hcms', rfl, rfl, rfl⟩
        | some idx =>
          have hidx_v : idx.val < (lwE.view early2.rows).length := Nat.lt_of_lt_of_le (hidx2 idx rfl) hearly2.len_le
          obtain ⟨run, hrun, _⟩ := slice_index_total (lwE.view early2.rows) idx hidx_v
          let s2_pre : conn.Conn B E := { c with
            ack_owed := true,
            recv := { c.recv with buffer := buf1, early := early2 },
            recv_cold := { c.recv_cold with early_last := idx } }
          obtain ⟨sr, srl, hsr, _⟩ := record_sack_recent_total_spec iR iM eR eM s2_pre run.start run.«end»
          let c_fin : conn.Conn B E := { s2_pre with
            recv_cold := { s2_pre.recv_cold with sack_recent := sr, sack_recent_len := srl } }
          obtain ⟨cm, hcm, hdef, hsound⟩ := refresh_cold_mask_spec iR iM eR eM c_fin
          refine ⟨cm, buf1, early2, c_fin.recv_cold, ?_, hst1, hln1, hcp1, hwf1, hby1,
            by rw [hhi_eq]; exact hearly2, hcap2, hdef, hsound, rfl, rfl, rfl⟩
          simp only [lwE.as_ref, bind_ok, hrun, hsr, hcm, c_fin, s2_pre]
      cases o with
      | some idx =>
        simp only [bind_ok, uncurry_apply_pair]
        exact hfinish early1 (some idx) hearly1 hcap1 (fun idx' h => hidx1 idx' h)
      | none =>
        have he1_eq : early1.len = c.recv.early.len := hnone1 rfl
        have h1u := one_usize_val
        obtain ⟨i4, hi4, hi4v⟩ := sub_ok early1.len 1#usize (by rw [he1_eq]; omega)
        have htrunc_inv : TcpLayerSackInv.RunsInv lwE { early1 with len := i4 } c.recv.next.val hi := by
          have hsok := TcpLayerSackInv.runsInv_to_sliceRunsOk hearly1
          apply TcpLayerSackInv.sliceRunsOk_to_runsInv
          exact ⟨by dsimp only; have := hsok.le_len; omega,
            fun j hj => hsok.bounds j (by dsimp only at hj; omega),
            fun j hj => hsok.apart j (by dsimp only at hj; omega)⟩
        obtain ⟨added1, r2, hadd2, hr2_inv, hr2_cap, _, hidx2⟩ :=
          runs_add_at_total eR eM lwE { early1 with len := i4 } position end_p c.recv.next.val hi htrunc_inv hpos_lo hend_hi
        simp only [hi4, bind_ok, hadd2, uncurry_apply_pair]
        exact hfinish r2 added1 hr2_inv (hr2_cap.trans hcap1) hidx2

theorem take_text_total_spec (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (position : U64)
    (hcms : ColdMaskSound c) (hwfB : RingWf lwB c.recv.buffer)
    (hearly : TcpLayerSackInv.RunsInv lwE c.recv.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val))))
    (hnext_le : c.recv.next.val ≤ c.recv.edge.val) (hedge_lim : c.recv.edge.val ≤ seq.LIMIT.val)
    (hat_fit : seg.at.val + seg.text.val ≤ bytes.length)
    (hskip_usize : c.recv.next.val - position.val < 2 ^ UScalarTy.Usize.numBits) :
    ∃ (whole : Bool) (ao ch : Bool) (cm : U8) (tm : conn.Timers)
      (nxt' : U64) (buf' : ring.Ring B) (unack' : U8) (early' : assemble.Runs E) (rcold' : conn.RecvCold),
      arrive.Conn.take_text iR iM eR eM c seg bytes position =
        ok (whole, { c with
          ack_owed := ao, changed := ch, cold_mask := cm, timers := tm,
          recv := { c.recv with next := nxt', buffer := buf', unacknowledged := unack', early := early' },
          recv_cold := rcold' }) ∧
      c.recv.next.val ≤ nxt'.val ∧ nxt'.val ≤ c.recv.edge.val ∧
      (lwB.view buf'.storage).length = (lwB.view c.recv.buffer.storage).length ∧
      RingWf lwB buf' ∧
      buf'.len.val = c.recv.buffer.len.val + (nxt'.val - c.recv.next.val) ∧
      (∀ k, k < c.recv.buffer.len.val → ringByteAt lwB buf' k = ringByteAt lwB c.recv.buffer k) ∧
      (((seg.flags &&& arrive.FIN) != 0#u8 ∧ whole = true ∧ nxt'.val < c.recv.edge.val) ∨
        TcpLayerSackInv.RunsInv lwE early' nxt'.val
          (min c.recv.edge.val (nxt'.val + ((lwB.view buf'.storage).length - buf'.len.val)))) ∧
      (lwE.view early'.rows).length = (lwE.view c.recv.early.rows).length ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound { c with
        ack_owed := ao, changed := ch, cold_mask := cm, timers := tm,
        recv := { c.recv with next := nxt', buffer := buf', unacknowledged := unack', early := early' },
        recv_cold := rcold' } ∧
      tm.retransmit = c.timers.retransmit ∧ tm.time_wait = c.timers.time_wait ∧
      tm.persist = c.timers.persist ∧ tm.idle = c.timers.idle ∧
      (tm.wake.val = min tm.retransmit.val
        (min tm.ack.val (min tm.time_wait.val (min tm.persist.val tm.idle.val))) ∨ tm = c.timers) ∧
      rcold'.consumed = c.recv_cold.consumed ∧ rcold'.urgent_signaled = c.recv_cold.urgent_signaled ∧
      rcold'.ts_recent_at = c.recv_cold.ts_recent_at ∧
      (position = c.recv.next → 0 < seg.text.val → (seg.flags &&& arrive.FIN) != 0#u8 →
        c.recv.next.val + seg.text.val < c.recv.edge.val →
        seg.text.val ≤ (lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val →
        whole = true ∧ nxt'.val = c.recv.next.val + seg.text.val) := by
  unfold arrive.Conn.take_text
  by_cases hgt : position > c.recv.next
  · have hgtv : c.recv.next.val < position.val := hgt
    obtain ⟨cm, buf', early', rcold', hhe, _, hln, hcp, hwf', hby, hearly', hcapE, hdef, hcms', hrc1, hrc2, hrc3⟩ :=
      hold_early_total_spec iR iM eR eM lwB lwE c seg.at seg.text bytes position hcms hwfB hearly
        hnext_le hedge_lim hgtv hat_fit
    refine ⟨false, true, c.changed, cm, c.timers, c.recv.next, buf', c.recv.unacknowledged, early', rcold',
      by simp only [hgt, ↓reduceIte, hhe, bind_ok], Nat.le_refl _, hnext_le, hcp, hwf', by rw [hln]; omega,
      hby, Or.inr hearly', hcapE, hdef, hcms', rfl, rfl, rfl, rfl, Or.inr rfl, hrc1, hrc2, hrc3, ?_⟩
    intro heq
    subst position
    omega
  · have hle : position.val ≤ c.recv.next.val := by have : ¬ (c.recv.next.val < position.val) := hgt; omega
    obtain ⟨diff, hdiff, hdiffv⟩ := sub_ok c.recv.next position hle
    have hskip_v : (UScalar.cast .Usize diff).val = diff.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by omega)
    set skip := UScalar.cast .Usize diff
    simp only [hgt, ↓reduceIte, hdiff, bind_ok, lift]
    by_cases hsk : skip >= seg.text
    · have hcms' : ColdMaskSound { c with ack_owed := true } := by constructor <;> [exact hcms.1; exact hcms.2]
      refine ⟨decide (skip = seg.text), true, c.changed, c.cold_mask, c.timers, c.recv.next, c.recv.buffer,
        c.recv.unacknowledged, c.recv.early, c.recv_cold, ?_,
        Nat.le_refl _, hnext_le, rfl, hwfB, by omega, fun _ _ => rfl, Or.inr hearly, rfl, rfl, hcms',
        rfl, rfl, rfl, rfl, Or.inr rfl, rfl, rfl, rfl, ?_⟩
      · change (if skip >= seg.text then _ else _) = _
        simp only [hsk, ↓reduceIte]; rfl
      · intro halign htext
        have hskv : seg.text.val ≤ skip.val := hsk
        change skip.val = diff.val at hskip_v
        rw [halign] at hdiffv
        omega
    · have hsk_lt : skip.val < seg.text.val := by have : ¬ (seg.text.val ≤ skip.val) := hsk; omega
      obtain ⟨win, hwin, hwinv⟩ := receive_window_total iR iM eR eM c
      obtain ⟨offd, hoffd, hoffdv⟩ := sub_ok seg.text skip (by omega)
      obtain ⟨i2, hi2, hi2v⟩ := seq_min64_total (UScalar.cast .U64 offd) win
      obtain ⟨rm, hrm, hrmv⟩ := conn_room_total iR iM eR eM lwB c hwfB
      obtain ⟨i4, hi4, hi4v⟩ := seq_min64_total i2 rm
      have hoffd_u64 : (UScalar.cast .U64 offd).val = offd.val := cast_u64_usize offd
      have hcap_lt : (lwB.view c.recv.buffer.storage).length < 2 ^ UScalarTy.Usize.numBits :=
        slice_len_lt_usize_bits _
      have hcnt_v : (UScalar.cast .Usize i4).val = i4.val := by
        rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by omega)
      set cnt := UScalar.cast .Usize i4
      have hmaxB := usize_max_ge_slice_len bytes
      obtain ⟨fr, hfr, hfrv⟩ := add_ok seg.at skip (by omega)
      obtain ⟨to_, hto, htov⟩ := add_ok fr cnt (by omega)
      obtain ⟨sl, hsl, _, hsl_len⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := fr, «end» := to_ } bytes
          (by change fr.val ≤ to_.val; omega) (by change to_.val ≤ bytes.length; omega))
      dsimp only at hsl_len
      have hlim_val : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; decide
      have hcnt_u64 : (UScalar.cast .U64 cnt).val = cnt.val := cast_u64_usize cnt
      obtain ⟨nxt1, hnxt1, hnxt1v⟩ := add_ok c.recv.next (UScalar.cast .U64 cnt) (by rw [u64_max_eq]; omega)
      have hatNext (halign : position = c.recv.next)
          (hwinFit : c.recv.next.val + seg.text.val < c.recv.edge.val)
          (hroomFit : seg.text.val ≤ (lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val) :
          cnt = offd ∧ nxt1.val = c.recv.next.val + seg.text.val ∧ nxt1 < c.recv.edge := by
        have hdiff0 : diff.val = 0 := by rw [halign] at hdiffv; omega
        have hskip0 : skip.val = 0 := hskip_v.trans hdiff0
        have hoffd_text : offd.val = seg.text.val := by omega
        have hwin_text : offd.val ≤ win.val := by omega
        have hi2_text : i2.val = seg.text.val := by
          rw [hi2v, hoffd_u64, Nat.min_eq_left hwin_text, hoffd_text]
        have hi4_text : i4.val = seg.text.val := by
          rw [hi4v, hi2_text, Nat.min_eq_left (by omega)]
        have hcnt_eq : cnt = offd := UScalar.eq_of_val_eq (by omega)
        exact ⟨hcnt_eq, by omega, by change nxt1.val < c.recv.edge.val; omega⟩
      have hmid : ∃ (ao1 : Bool) (cm1 : U8) (nxt' : U64) (buf' : ring.Ring B) (early' : assemble.Runs E),
          (if c.recv.early.len = 0#usize then do
            let i5 ← fr + cnt
            let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes { start := fr, «end» := i5 }
            let (n, r) ← ring.Ring.write iR iM c.recv.buffer s
            let i6 ← lift (UScalar.cast .U64 n)
            let i7 ← c.recv.next + i6
            ok ({ c with recv := { c.recv with next := i7, buffer := r } }, n)
           else do
            let i5 ← fr + cnt
            let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes { start := fr, «end» := i5 }
            let self2 ← arrive.Conn.write_uncovered iR iM eR eM c c.recv.next s
            let r ← ring.Ring.extend iR iM self2.recv.buffer cnt
            let i6 ← lift (UScalar.cast .U64 cnt)
            let i7 ← self2.recv.next + i6
            let b ← arrive.has seg.flags arrive.FIN
            let c' ← if (b && (cnt = offd)) && (i7 < self2.recv.edge) then
                ok { self2 with recv := { self2.recv with next := i7, buffer := r } }
              else arrive.Conn.join_early_held iR iM eR eM { self2 with recv := { self2.recv with next := i7, buffer := r } }
            ok (c', cnt)) =
          ok ({ c with ack_owed := ao1, cold_mask := cm1, recv := { c.recv with next := nxt', buffer := buf', early := early' } }, cnt) ∧
          c.recv.next.val ≤ nxt'.val ∧ nxt'.val ≤ c.recv.edge.val ∧
          (lwB.view buf'.storage).length = (lwB.view c.recv.buffer.storage).length ∧
          RingWf lwB buf' ∧ buf'.len.val = c.recv.buffer.len.val + (nxt'.val - c.recv.next.val) ∧
          (∀ k, k < c.recv.buffer.len.val → ringByteAt lwB buf' k = ringByteAt lwB c.recv.buffer k) ∧
          (((seg.flags &&& arrive.FIN) != 0#u8 ∧ decide (cnt = offd) = true ∧ nxt'.val < c.recv.edge.val) ∨
            TcpLayerSackInv.RunsInv lwE early' nxt'.val
              (min c.recv.edge.val (nxt'.val + ((lwB.view buf'.storage).length - buf'.len.val)))) ∧
          (lwE.view early'.rows).length = (lwE.view c.recv.early.rows).length ∧
          (cm1.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
          ColdMaskSound { c with ack_owed := ao1, cold_mask := cm1, recv := { c.recv with next := nxt', buffer := buf', early := early' } } ∧
          (position = c.recv.next → (seg.flags &&& arrive.FIN) != 0#u8 →
            c.recv.next.val + seg.text.val < c.recv.edge.val →
            seg.text.val ≤ (lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val →
            cnt = offd ∧ nxt'.val = c.recv.next.val + seg.text.val) := by
        by_cases he0 : c.recv.early.len = 0#usize
        · obtain ⟨buf', hwr, _, hln', hcp', hwf', hby', _⟩ :=
            ring_write_total_spec iR iM lwB c.recv.buffer sl hwfB (by omega)
          have hsl_eq : sl.len = cnt := UScalar.eq_of_val_eq (by rw [Slice.len_val, hsl_len]; omega)
          have he0_v : c.recv.early.len.val = 0 := by rw [he0]; rfl
          have hearly' : TcpLayerSackInv.RunsInv lwE c.recv.early nxt1.val
              (min c.recv.edge.val (nxt1.val + ((lwB.view buf'.storage).length - buf'.len.val))) :=
            ⟨hearly.len_le, hearly.apart, fun x hx => by simp [TcpLayerSackInv.boardOf, he0_v] at hx⟩
          have hcms' : ColdMaskSound { c with recv := { c.recv with next := nxt1, buffer := buf' } } := by
            constructor <;> [exact hcms.1; exact hcms.2]
          refine ⟨c.ack_owed, c.cold_mask, nxt1, buf', c.recv.early, ?_,
            by omega, by omega, hcp', hwf', by omega, hby', Or.inr hearly', rfl, rfl, hcms', ?_⟩
          · simp only [he0, ↓reduceIte, hto, bind_ok,
              core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice, hsl, hwr, hsl_eq, lift, hnxt1,
              uncurry_apply_pair]
          · intro halign _ hw hr
            have h := hatNext halign hw hr
            exact ⟨h.1, h.2.1⟩
        · obtain ⟨buf1, hwu, hst1, hln1, hcp1, hwf1, hby1⟩ :=
            write_uncovered_total_spec iR iM eR eM lwB lwE c c.recv.next sl hwfB hearly.len_le
              (Nat.le_refl _) (by omega) (by omega)
          obtain ⟨buf2, hext, hst2, hstart2, hln2, hwf2⟩ :=
            ring_extend_total_spec iR iM lwB buf1 cnt hwf1 (by rw [hcp1, hln1]; omega)
          have hby2 : ∀ k, k < c.recv.buffer.len.val → ringByteAt lwB buf2 k = ringByteAt lwB c.recv.buffer k := by
            intro k hk
            have h1 : ringByteAt lwB buf2 k = ringByteAt lwB buf1 k := by
              unfold ringByteAt; rw [hst2, hstart2]
            exact h1.trans (hby1 k hk)
          have hhi_eq : min c.recv.edge.val (nxt1.val + ((lwB.view buf2.storage).length - buf2.len.val)) =
              min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val)) := by
            rw [hst2, hcp1, hln2, hln1]; omega
          let c_mid : conn.Conn B E := { c with recv := { c.recv with next := nxt1, buffer := buf2 } }
          have hcms_mid : ColdMaskSound c_mid := by constructor <;> [exact hcms.1; exact hcms.2]
          by_cases hskip_join : (((seg.flags &&& arrive.FIN) != 0#u8) && (cnt = offd)) && (nxt1 < c.recv.edge)
          · have hsp := hskip_join
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hsp
            refine ⟨c.ack_owed, c.cold_mask, nxt1, buf2, c.recv.early, ?_,
              by omega, by omega, by rw [hst2, hcp1], hwf2, by rw [hln2, hln1]; omega, hby2,
              Or.inl ⟨hsp.1.1, decide_eq_true hsp.1.2, hsp.2⟩, rfl, rfl, hcms_mid, ?_⟩
            · simp only [he0, ↓reduceIte, hto, bind_ok,
                core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice, hsl, hwu, hext, lift,
                hnxt1, arrive_has_spec, hskip_join]
            · intro halign _ hw hr
              exact ⟨(hatNext halign hw hr).1, (hatNext halign hw hr).2.1⟩
          · obtain ⟨cm', nxt', buf', early', hje, hge', hle', hst', hstart', hlen', hwf', hearly', hcapE', hdef', hcms'⟩ :=
              join_early_held_total_spec iR iM eR eM lwB lwE c_mid c.recv.next.val hcms_mid hwf2
                (by dsimp only [c_mid]; rw [hhi_eq]; exact hearly) (by dsimp only [c_mid]; omega) (by dsimp only [c_mid]; omega)
            dsimp only [c_mid] at hge' hle' hst' hstart' hlen' hearly' hcapE' hdef'
            have hby' : ∀ k, k < c.recv.buffer.len.val → ringByteAt lwB buf' k = ringByteAt lwB c.recv.buffer k := by
              intro k hk
              have h1 : ringByteAt lwB buf' k = ringByteAt lwB buf2 k := by
                unfold ringByteAt; rw [hst', hstart']
              exact h1.trans (hby2 k hk)
            refine ⟨true, cm', nxt', buf', early', ?_, by omega, by omega,
              by rw [hst', hst2, hcp1], hwf', by rw [hlen', hln2, hln1]; omega, hby',
              Or.inr hearly', hcapE', hdef', hcms', ?_⟩
            · simp only [he0, ↓reduceIte, hto, bind_ok,
                core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice, hsl, hwu, hext, lift,
                hnxt1, arrive_has_spec, hskip_join, Bool.false_eq_true, hje, c_mid]
            · intro halign hfin hw hr
              obtain ⟨hc, _, hn⟩ := hatNext halign hw hr
              exact (hskip_join (by simp [hfin, hc, hn])).elim
      obtain ⟨ao1, cm1, nxt', buf', early', hmid_ok, hge', hle', hcp', hwf', hlen', hby', hearly_or, hcapE', hdef', hcms1, hordered⟩ := hmid
      let c1 : conn.Conn B E := { c with
        ack_owed := ao1, changed := true, cold_mask := cm1,
        recv := { c.recv with next := nxt', buffer := buf', early := early' } }
      obtain ⟨ao2, tm2, htt, hr, htw, hp, hi, hwk⟩ := text_taken_total_spec iR iM eR eM c1
      have hcms2 : ColdMaskSound { c1 with
          ack_owed := ao2, timers := tm2,
          recv := { c1.recv with unacknowledged := core.num.U8.saturating_add c.recv.unacknowledged 1#u8 } } := by
        constructor <;> [exact hcms1.1; exact hcms1.2]
      refine ⟨decide (cnt = offd), ao2, true, cm1, tm2, nxt', buf',
        core.num.U8.saturating_add c.recv.unacknowledged 1#u8, early', c.recv_cold, ?_,
        hge', hle', hcp', hwf', hlen', hby', hearly_or, hcapE', hdef', hcms2, hr, htw, hp, hi, hwk, rfl, rfl, rfl, ?_⟩
      · dsimp only [skip] at hsk hoffd hfr
        dsimp only [cnt] at hmid_ok
        simp only [hsk, ↓reduceIte, hwin, bind_ok, hoffd, lift, hi2, hrm, hi4, hfr]
        refine (congrArg (fun x => Std.bind x _) (by simpa only [lift, bind_ok] using hmid_ok)).trans ?_
        simp only [bind_ok, uncurry_apply_pair]
        rw [htt, bind_ok]
      · intro halign _ hfin hw hroom
        obtain ⟨he, hn⟩ := hordered halign hfin hw hroom
        exact ⟨decide_eq_true he, hn⟩

/-- FIN retains the sender, clock and RTT. Entering TIME-WAIT clears the timers. -/
theorem arrive_fin_open_timer_frame (c final : conn.Conn B E)
    (state : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (fresh : c.recv.fin = false) (bounded : c.recv.next.val < seq.LIMIT.val)
    (called : arrive.Conn.arrive_fin iR iM eR eM c = ok final) :
    final.send = c.send ∧
      (final.timers.persist = c.timers.persist ∨ final.timers.persist = seq.FAR) ∧
      final.now = c.now ∧ final.rtt = c.rtt ∧
      (final.timers.retransmit = c.timers.retransmit ∨
        final.state = .TimeWait ∧ final.timers.retransmit = seq.FAR) := by
  obtain ⟨actual, run, _, completed⟩ := arrive_fin_spec iR iM eR eM c bounded
  rw [called] at run
  rw [Result.ok.injEq] at run
  obtain rfl := run
  obtain ⟨next, nextValue, mask, deferred, sound, established, wait1, wait2, other⟩ := completed fresh
  rcases state with state | state | state
  · obtain ⟨off, on⟩ := established state
    cases idle : c.idle with
    | Off => have same := off idle; exact ⟨by rw [same], Or.inl (by rw [same]), by rw [same], by rw [same], Or.inl (by rw [same])⟩
    | On =>
      obtain ⟨timer, wake, same, _, _⟩ := on idle
      exact ⟨by rw [same], Or.inl (by rw [same]), by rw [same], by rw [same], Or.inl (by rw [same])⟩
  · obtain ⟨unsent, sent⟩ := wait1 state
    cases fin : c.send.fin with
    | None =>
      obtain ⟨off, on⟩ := unsent (Or.inl fin)
      cases idle : c.idle with
      | Off => have same := off idle; exact ⟨by rw [same], Or.inl (by rw [same]), by rw [same], by rw [same], Or.inl (by rw [same])⟩
      | On =>
        obtain ⟨timer, wake, same, _, _⟩ := on idle
        exact ⟨by rw [same], Or.inl (by rw [same]), by rw [same], by rw [same], Or.inl (by rw [same])⟩
    | Queued =>
      obtain ⟨off, on⟩ := unsent (Or.inr fin)
      cases idle : c.idle with
      | Off => have same := off idle; exact ⟨by rw [same], Or.inl (by rw [same]), by rw [same], by rw [same], Or.inl (by rw [same])⟩
      | On =>
        obtain ⟨timer, wake, same, _, _⟩ := on idle
        exact ⟨by rw [same], Or.inl (by rw [same]), by rw [same], by rw [same], Or.inl (by rw [same])⟩
    | Sent position =>
      obtain ⟨acked, pending⟩ := sent position fin
      by_cases done : c.send.una.val > position.val
      · obtain ⟨timers, same, retransmit, _, clear, _⟩ := acked done
        exact ⟨by rw [same], Or.inr (by rw [same]; exact clear),
          by rw [same], by rw [same], Or.inr ⟨by rw [same], by rw [same]; exact retransmit⟩⟩
      · obtain ⟨off, on⟩ := pending done
        cases idle : c.idle with
        | Off => have same := off idle; exact ⟨by rw [same], Or.inl (by rw [same]), by rw [same], by rw [same], Or.inl (by rw [same])⟩
        | On =>
          obtain ⟨timer, wake, same, _, _⟩ := on idle
          exact ⟨by rw [same], Or.inl (by rw [same]), by rw [same], by rw [same], Or.inl (by rw [same])⟩
  · obtain ⟨timers, same, retransmit, _, clear, _⟩ := wait2 state
    exact ⟨by rw [same], Or.inr (by rw [same]; exact clear),
          by rw [same], by rw [same], Or.inr ⟨by rw [same], by rw [same]; exact retransmit⟩⟩

/-- Full text handling retains or explicitly clears the retransmission timer. -/
theorem arrive_text_open_total_timer_spec (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hno_fin : c.recv.fin = false)
    (hcms : ColdMaskSound c) (hwfB : RingWf lwB c.recv.buffer)
    (hearly : TcpLayerSackInv.RunsInv lwE c.recv.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val))))
    (hnext_le : c.recv.next.val ≤ c.recv.edge.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val) (hedge_lim : c.recv.edge.val < seq.LIMIT.val)
    (hat_fit : seg.at.val + seg.text.val ≤ bytes.length)
    (hskip_usize : ∀ pos : U64, seq.lift_seq c.recv.next seg.seq = ok pos →
      c.recv.next.val - pos.val < 2 ^ UScalarTy.Usize.numBits) :
    ∃ c' : conn.Conn B E,
      arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok c' ∧
      ColdMaskSound c' ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (match c'.state with | .Closed => 0 | _ => (c.cold_mask.val &&& conn.COLD_DEFERRED.val)) ∧
      RingWf lwB c'.recv.buffer ∧
      (lwB.view c'.recv.buffer.storage).length = (lwB.view c.recv.buffer.storage).length ∧
      (lwB.view c'.send.buffer.storage).length = (lwB.view c.send.buffer.storage).length ∧
      (lwE.view c'.recv.early.rows).length = (lwE.view c.recv.early.rows).length ∧
      (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
      (c'.state ≠ .Closed →
        c'.recv.next.val < seq.LIMIT.val ∧ c'.recv.edge = c.recv.edge ∧
        c'.recv.next.val ≤ c'.recv.edge.val ∧
        TcpLayerSackInv.RunsInv lwE c'.recv.early c'.recv.next.val
          (min c'.recv.edge.val (c'.recv.next.val + ((lwB.view c'.recv.buffer.storage).length - c'.recv.buffer.len.val)))) ∧
      (c'.timers.persist = c.timers.persist ∨ c'.timers.persist = seq.FAR) ∧
      (c'.timers.persist ≠ seq.FAR → c'.send.next = c.send.next ∧ c'.send.una = c.send.una) ∧
      c'.now = c.now ∧ c'.rtt = c.rtt ∧
      (c'.timers.retransmit = c.timers.retransmit ∨
        (c'.state = .TimeWait ∧ c'.timers.retransmit = seq.FAR) ∨
        (c'.state = .Closed ∧ c'.timers.retransmit = seq.FAR)) := by
  have hc_st : { c with state := c.state } = c := by cases c; rfl
  have hst_m : (match c.state with
      | .Closed => ok (conn.State.Closed, false) | .Listen => ok (conn.State.Listen, false)
      | .SynSent => ok (conn.State.SynSent, false) | .SynReceived => ok (conn.State.SynReceived, false)
      | .Established => ok (conn.State.Established, true) | .FinWait1 => ok (conn.State.FinWait1, true)
      | .FinWait2 => ok (conn.State.FinWait2, true) | .CloseWait => ok (conn.State.CloseWait, false)
      | .Closing => ok (conn.State.Closing, false) | .LastAck => ok (conn.State.LastAck, false)
      | .TimeWait => ok (conn.State.TimeWait, false)) = ok (c.state, true) := by
    rcases hstate with h | h | h <;> rw [h]
  have hlim_val : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; decide
  have hlim62 : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  obtain ⟨pos, hpos, hposv⟩ := ok_of_spec (lift_seq_spec c.recv.next seg.seq (by omega))
  have hsyn_le : (core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8)).val ≤ 1 := by
    cases ((seg.flags &&& arrive.SYN) != 0#u8) <;> decide
  have hpos_le : pos.val ≤ c.recv.next.val + 2 ^ 31 := by
    rw [hposv]; unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist; split <;> omega
  obtain ⟨tpos, htpos, htposv⟩ := add_ok pos (core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8))
    (by rw [u64_max_eq]; omega)
  have hbuf_lt : c.recv.buffer.len.val < 2 ^ 64 - 1 := by
    have h1 := hwfB.2.1; have h2 := hwfB.1
    have hmax_le : Usize.max < 2 ^ 64 := by
      rw [Usize.max_def]; rcases System.Platform.numBits_eq with h | h <;> simp [Usize.numBits, h]
    omega
  -- Step 1: note_urgent
  have hs1 : ∃ s1 : conn.Conn B E,
      (if (((seg.flags &&& arrive.URG) != 0#u8) && true) && (¬ c.recv.fin) then
        arrive.Conn.note_urgent iR iM eR eM c seg c.recv.next
       else ok c) = ok s1 ∧
      s1.state = c.state ∧ ColdMaskSound s1 ∧
      (s1.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      s1.recv.next = c.recv.next ∧ s1.recv.edge = c.recv.edge ∧ s1.recv.buffer = c.recv.buffer ∧
      s1.recv.fin = c.recv.fin ∧ s1.recv.early = c.recv.early ∧
      s1.send = c.send ∧ s1.sacked = c.sacked ∧ s1.timers.persist = c.timers.persist ∧
      s1.timers.retransmit = c.timers.retransmit ∧ s1.now = c.now ∧ s1.rtt = c.rtt := by
    by_cases hurg : (((seg.flags &&& arrive.URG) != 0#u8) && true) && (¬ c.recv.fin)
    · obtain ⟨cm1, up1, reps1, rc1, hnu, hdef1, hcms1, _, _, _, _, _, _, _, _⟩ :=
        note_urgent_total_spec iR iM eR eM c seg c.recv.next hrx_lim hbuf_lt hcms
      exact ⟨{ c with cold_mask := cm1, recv := { c.recv with urgent := up1 }, reports := reps1, recv_cold := rc1 },
        by simp only [hurg, ↓reduceIte, hnu], rfl, hcms1, hdef1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨c, by simp only [hurg, Bool.false_eq_true, ↓reduceIte], rfl, hcms, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨s1, hs1_ok, h1_st, h1_cms, h1_def, h1_nxt, h1_ed, h1_buf, h1_fin, h1_ear, h1_snd, h1_sk, h1_persist, h1_retransmit, h1_now, h1_rtt⟩ := hs1
  -- Step 2: take_text / zero-length check
  have hs2 : ∃ (s2 : conn.Conn B E) (whole : Bool),
      (if true && (seg.text > 0#usize) then do
        let i1 ← conn.Conn.receive_window iR iM eR eM s1
        if i1 > 0#u64 then do
          let (w1, s3) ← arrive.Conn.take_text iR iM eR eM s1 seg bytes tpos
          ok (s3, w1)
        else ok (s1, false)
       else do
        let (b2, b3) ← if tpos = s1.recv.next then ok (s1.ack_owed, true)
          else do
            let b4 ← arrive.has seg.flags arrive.FIN
            let b5 ← if b4 && (tpos > s1.recv.next) then ok true else ok s1.ack_owed
            ok (b5, false)
        ok ({ s1 with ack_owed := b2 }, b3)) = ok (s2, whole) ∧
      s2.state = c.state ∧ ColdMaskSound s2 ∧
      (s2.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      RingWf lwB s2.recv.buffer ∧
      (lwB.view s2.recv.buffer.storage).length = (lwB.view c.recv.buffer.storage).length ∧
      s2.recv.edge = c.recv.edge ∧ s2.recv.next.val ≤ s2.recv.edge.val ∧
      s2.recv.fin = false ∧
      (((seg.flags &&& arrive.FIN) != 0#u8 ∧ whole = true ∧ s2.recv.next.val < s2.recv.edge.val) ∨
        TcpLayerSackInv.RunsInv lwE s2.recv.early s2.recv.next.val
          (min s2.recv.edge.val (s2.recv.next.val + ((lwB.view s2.recv.buffer.storage).length - s2.recv.buffer.len.val)))) ∧
      (lwE.view s2.recv.early.rows).length = (lwE.view c.recv.early.rows).length ∧
      s2.send = c.send ∧ s2.sacked = c.sacked ∧ s2.timers.persist = c.timers.persist ∧
      s2.timers.retransmit = c.timers.retransmit ∧ s2.now = c.now ∧ s2.rtt = c.rtt := by
    by_cases htxt : true && (seg.text > 0#usize)
    · obtain ⟨win, hwin, hwinv⟩ := receive_window_total iR iM eR eM s1
      by_cases hwpos : win > 0#u64
      · have hsk_u : s1.recv.next.val - tpos.val < 2 ^ UScalarTy.Usize.numBits := by
          rw [h1_nxt]; have := hskip_usize pos hpos; omega
        obtain ⟨whole, ao, ch, cm2, tm2, nxt2, buf2, unack2, ear2, rc2, htt,
          _, hle2, hcp2, hwf2, _, _, hear2, hcapE2, hdef2, hcms2, retransmit2, _, persist2, _, _, _, _, _, _⟩ :=
          take_text_total_spec iR iM eR eM lwB lwE s1 seg bytes tpos h1_cms
            (by rw [h1_buf]; exact hwfB) (by rw [h1_ear, h1_nxt, h1_ed, h1_buf]; exact hearly)
            (by rw [h1_nxt, h1_ed]; exact hnext_le) (by rw [h1_ed]; omega) hat_fit hsk_u
        refine ⟨{ s1 with
            ack_owed := ao, changed := ch, cold_mask := cm2, timers := tm2,
            recv := { s1.recv with next := nxt2, buffer := buf2, unacknowledged := unack2, early := ear2 },
            recv_cold := rc2 }, whole,
          by simp only [htxt, ↓reduceIte, hwin, bind_ok, hwpos, htt, uncurry_apply_pair],
          h1_st, hcms2, hdef2.trans h1_def, hwf2, by dsimp only; rw [hcp2, h1_buf], h1_ed,
          by dsimp only; exact hle2, h1_fin.trans hno_fin,
          by dsimp only; exact hear2, by dsimp only; rw [hcapE2, h1_ear], h1_snd, h1_sk, persist2.trans h1_persist, retransmit2.trans h1_retransmit, h1_now, h1_rtt⟩
      · refine ⟨s1, false, by simp only [htxt, ↓reduceIte, hwin, bind_ok, hwpos],
          h1_st, h1_cms, h1_def, by rw [h1_buf]; exact hwfB, by rw [h1_buf], h1_ed,
          by rw [h1_nxt, h1_ed]; exact hnext_le, h1_fin.trans hno_fin,
          Or.inr (by rw [h1_ear, h1_nxt, h1_ed, h1_buf]; exact hearly), by rw [h1_ear], h1_snd, h1_sk, h1_persist, h1_retransmit, h1_now, h1_rtt⟩
    · by_cases heq : tpos = s1.recv.next
      · refine ⟨{ s1 with ack_owed := s1.ack_owed }, true, by simp only [htxt, Bool.false_eq_true, ↓reduceIte, heq, bind_ok, uncurry_apply_pair],
          h1_st, h1_cms, h1_def, by rw [h1_buf]; exact hwfB, by rw [h1_buf], h1_ed,
          by rw [h1_nxt, h1_ed]; exact hnext_le, h1_fin.trans hno_fin,
          Or.inr (by rw [h1_ear, h1_nxt, h1_ed, h1_buf]; exact hearly), by rw [h1_ear], h1_snd, h1_sk, h1_persist, h1_retransmit, h1_now, h1_rtt⟩
      · set ao2 := if ((seg.flags &&& arrive.FIN) != 0#u8) && (tpos > s1.recv.next) then true else s1.ack_owed
        have hao2 : (if ((seg.flags &&& arrive.FIN) != 0#u8) && (tpos > s1.recv.next) then ok true else ok s1.ack_owed) = ok ao2 := by
          dsimp only [ao2]; split <;> rfl
        have hcms2 : ColdMaskSound { s1 with ack_owed := ao2 } := by constructor <;> [exact h1_cms.1; exact h1_cms.2]
        refine ⟨{ s1 with ack_owed := ao2 }, false,
          by simp only [htxt, Bool.false_eq_true, ↓reduceIte, heq, arrive_has_spec, bind_ok, hao2, uncurry_apply_pair],
          h1_st, hcms2, h1_def, by rw [h1_buf]; exact hwfB, by rw [h1_buf], h1_ed,
          by rw [h1_nxt, h1_ed]; exact hnext_le, h1_fin.trans hno_fin,
          Or.inr (by rw [h1_ear, h1_nxt, h1_ed, h1_buf]; exact hearly), by rw [h1_ear], h1_snd, h1_sk, h1_persist, h1_retransmit, h1_now, h1_rtt⟩
  obtain ⟨s2, whole, hs2_ok, h2_st, h2_cms, h2_def, h2_bwf, h2_bcap, h2_ed, h2_nle, h2_fin, h2_ear_or, h2_ecap, h2_snd, h2_sk, h2_persist, h2_retransmit, h2_now, h2_rtt⟩ := hs2
  -- Step 3: arrive_fin if FIN && whole
  have hs3 : ∃ s3 : conn.Conn B E,
      (if ((seg.flags &&& arrive.FIN) != 0#u8) && whole then
        if s2.recv.fin || (s2.recv.next < s2.recv.edge) then arrive.Conn.arrive_fin iR iM eR eM s2
        else ok { s2 with ack_owed := true }
       else ok s2) = ok s3 ∧
      s3.state ≠ .Closed ∧ s3.state ≠ .SynReceived ∧ ColdMaskSound s3 ∧
      (s3.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      RingWf lwB s3.recv.buffer ∧
      (lwB.view s3.recv.buffer.storage).length = (lwB.view c.recv.buffer.storage).length ∧
      (lwB.view s3.send.buffer.storage).length = (lwB.view c.send.buffer.storage).length ∧
      (lwE.view s3.recv.early.rows).length = (lwE.view c.recv.early.rows).length ∧
      (lwE.view s3.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
      s3.recv.edge = c.recv.edge ∧
      (s3.recv.next.val < seq.LIMIT.val →
        s3.recv.next.val ≤ s3.recv.edge.val ∧
        TcpLayerSackInv.RunsInv lwE s3.recv.early s3.recv.next.val
          (min s3.recv.edge.val (s3.recv.next.val + ((lwB.view s3.recv.buffer.storage).length - s3.recv.buffer.len.val)))) := by
    have h2_nc : s2.state ≠ .Closed := by rw [h2_st]; rcases hstate with h | h | h <;> (rw [h]; intro hx; cases hx)
    have h2_nsr : s2.state ≠ .SynReceived := by rw [h2_st]; rcases hstate with h | h | h <;> (rw [h]; intro hx; cases hx)
    by_cases hfw : ((seg.flags &&& arrive.FIN) != 0#u8) && whole
    · by_cases hroom : s2.recv.fin || (s2.recv.next < s2.recv.edge)
      · obtain ⟨s3, haf, hrf_t, hrf_f⟩ := arrive_fin_spec iR iM eR eM s2 (by rw [h2_ed] at h2_nle; omega)
        cases hrf : s2.recv.fin with
        | true => rw [h2_fin] at hrf; cases hrf
        | false =>
          obtain ⟨next1, hnxt1v, cm3, hdef3, hcms3, hest, hfw1, hfw2, hoth⟩ := hrf_f hrf
          have hroom_lt : s2.recv.next.val < s2.recv.edge.val := by simpa [hrf] using hroom
          have hnext1_le : next1.val ≤ s2.recv.edge.val := by omega
          have hcms_zero_early : ∀ (x : conn.Conn B E),
              x.recv.early = { s2.recv.early with len := 0#usize } →
              (lwE.view x.recv.early.rows).length = (lwE.view c.recv.early.rows).length ∧
              TcpLayerSackInv.RunsInv lwE x.recv.early x.recv.next.val
                (min x.recv.edge.val (x.recv.next.val + ((lwB.view x.recv.buffer.storage).length - x.recv.buffer.len.val))) := by
            intro x hx
            refine ⟨by rw [hx, h2_ecap], ?_⟩
            have h0 : x.recv.early.len.val = 0 := by rw [hx]; rfl
            refine ⟨by rw [h0]; exact Nat.zero_le _, ?_, fun y hy => by simp [TcpLayerSackInv.boardOf, h0] at hy⟩
            simp [TcpLayerSackInv.boardOf, h0]; trivial
          have hcms_state_eq : ∀ (x : conn.Conn B E),
              (x.state = .CloseWait ∨ x.state = .Closing ∨ x.state = .TimeWait) →
              x.tos = s2.tos → x.hop_limit = s2.hop_limit → x.ecn = s2.ecn →
              x.agreed = s2.agreed → x.send_cold = s2.send_cold → x.congestion = s2.congestion →
              x.send = s2.send → x.recv.early = { s2.recv.early with len := 0#usize } →
              x.cc = s2.cc → x.sacked = s2.sacked → x.reopen.from_tw = s2.reopen.from_tw →
              x.retrans = s2.retrans → x.recv_cold = s2.recv_cold → x.cold_mask = cm3 →
              ColdMaskSound x := by
            intro x hxst htos hhl hecn hag hsc hcg hsnd hear hcc hsk hftw hret hrc hcm
            constructor
            · intro htx
              rw [hcm]; apply hcms3.1
              unfold coldTx at htx ⊢; dsimp only
              rw [htos, hhl, hecn, hag, hsc, hcg, hsnd, hear, hcc] at htx
              rcases hxst with hx | hx | hx <;> (rw [hx] at htx; rcases hstate with hs | hs | hs <;> (rw [h2_st, hs]; exact htx))
            · intro hrx
              rw [hcm]; apply hcms3.2
              unfold coldRx at hrx ⊢; dsimp only
              rw [hsc, hcg, hsk, hftw, hret, hecn, hag, hcc, hrc] at hrx
              exact hrx
          -- Dispatch on s2.state = Established | FinWait1 | FinWait2:
          rw [hrf] at hroom
          rcases hstate with hst | hst | hst
          · -- Established -> CloseWait
            obtain ⟨h_off, h_on⟩ := hest (h2_st.trans hst)
            have hs3_fields : s3.state = .CloseWait ∧ ColdMaskSound s3 ∧
                (s3.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
                s3.recv = { s2.recv with next := next1, fin := true, early := { s2.recv.early with len := 0#usize } } ∧
                s3.send = s2.send ∧ s3.sacked = s2.sacked := by
              cases hid : s2.idle with
              | Off =>
                have heq := h_off hid
                refine ⟨by rw [heq], hcms_state_eq s3 (Or.inl (by rw [heq])) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
                    (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
                    (by rw [heq]) (by rw [heq]) (by rw [heq]),
                  by rw [heq]; exact hdef3.trans h2_def, by rw [heq], by rw [heq], by rw [heq]⟩
              | On =>
                obtain ⟨_, _, heq, _, _⟩ := h_on hid
                refine ⟨by rw [heq], hcms_state_eq s3 (Or.inl (by rw [heq])) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
                    (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
                    (by rw [heq]) (by rw [heq]) (by rw [heq]),
                  by rw [heq]; exact hdef3.trans h2_def, by rw [heq], by rw [heq], by rw [heq]⟩
            obtain ⟨hst3, hcms3', hdef3', hrcv3, hsnd3, hsk3⟩ := hs3_fields
            have hea := hcms_zero_early s3 (by rw [hrcv3])
            refine ⟨s3, (by simp only [hfw, hroom, ↓reduceIte]; exact haf), (by rw [hst3]; intro hx; cases hx), (by rw [hst3]; intro hx; cases hx),
              hcms3', hdef3', by rw [hrcv3]; exact h2_bwf, by rw [hrcv3]; exact h2_bcap,
              by rw [hsnd3, h2_snd], hea.1, by rw [hsk3, h2_sk], by rw [hrcv3]; exact h2_ed,
              fun _ => ⟨by rw [hrcv3]; exact hnext1_le, hea.2⟩⟩
          · -- FinWait1 -> Closing | TimeWait
            obtain ⟨h_nq, h_snt⟩ := hfw1 (h2_st.trans hst)
            have hs3_fields : s3.state ≠ .Closed ∧ s3.state ≠ .SynReceived ∧ ColdMaskSound s3 ∧
                (s3.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
                s3.recv = { s2.recv with next := next1, fin := true, early := { s2.recv.early with len := 0#usize } } ∧
                s3.send = s2.send ∧ s3.sacked = s2.sacked := by
              cases hfin : s2.send.fin with
              | None | Queued =>
                obtain ⟨h_off, h_on⟩ := h_nq (by simp [hfin])
                cases hid : s2.idle with
                | Off =>
                  have heq := h_off hid
                  refine ⟨(by rw [heq]; intro hx; cases hx), (by rw [heq]; intro hx; cases hx),
                    hcms_state_eq s3 (Or.inr (Or.inl (by rw [heq]))) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
                      (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
                      (by rw [heq]) (by rw [heq]) (by rw [heq]),
                    by rw [heq]; exact hdef3.trans h2_def, by rw [heq], by rw [heq], by rw [heq]⟩
                | On =>
                  obtain ⟨_, _, heq, _, _⟩ := h_on hid
                  refine ⟨(by rw [heq]; intro hx; cases hx), (by rw [heq]; intro hx; cases hx),
                    hcms_state_eq s3 (Or.inr (Or.inl (by rw [heq]))) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
                      (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
                      (by rw [heq]) (by rw [heq]) (by rw [heq]),
                    by rw [heq]; exact hdef3.trans h2_def, by rw [heq], by rw [heq], by rw [heq]⟩
              | Sent at' =>
                obtain ⟨h_gt, h_ngt⟩ := h_snt at' hfin
                by_cases hgt : s2.send.una.val > at'.val
                · obtain ⟨_, heq, _, _, _, _, _, _⟩ := h_gt hgt
                  refine ⟨(by rw [heq]; intro hx; cases hx), (by rw [heq]; intro hx; cases hx),
                    hcms_state_eq s3 (Or.inr (Or.inr (by rw [heq]))) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
                      (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
                      (by rw [heq]) (by rw [heq]) (by rw [heq]),
                    by rw [heq]; exact hdef3.trans h2_def, by rw [heq], by rw [heq], by rw [heq]⟩
                · obtain ⟨h_off, h_on⟩ := h_ngt hgt
                  cases hid : s2.idle with
                  | Off =>
                    have heq := h_off hid
                    refine ⟨(by rw [heq]; intro hx; cases hx), (by rw [heq]; intro hx; cases hx),
                      hcms_state_eq s3 (Or.inr (Or.inl (by rw [heq]))) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
                        (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
                        (by rw [heq]) (by rw [heq]) (by rw [heq]),
                      by rw [heq]; exact hdef3.trans h2_def, by rw [heq], by rw [heq], by rw [heq]⟩
                  | On =>
                    obtain ⟨_, _, heq, _, _⟩ := h_on hid
                    refine ⟨(by rw [heq]; intro hx; cases hx), (by rw [heq]; intro hx; cases hx),
                      hcms_state_eq s3 (Or.inr (Or.inl (by rw [heq]))) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
                        (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
                        (by rw [heq]) (by rw [heq]) (by rw [heq]),
                      by rw [heq]; exact hdef3.trans h2_def, by rw [heq], by rw [heq], by rw [heq]⟩
            obtain ⟨hnc3, hnsr3, hcms3', hdef3', hrcv3, hsnd3, hsk3⟩ := hs3_fields
            have hea := hcms_zero_early s3 (by rw [hrcv3])
            refine ⟨s3, (by simp only [hfw, hroom, ↓reduceIte]; exact haf), hnc3, hnsr3,
              hcms3', hdef3', by rw [hrcv3]; exact h2_bwf, by rw [hrcv3]; exact h2_bcap,
              by rw [hsnd3, h2_snd], hea.1, by rw [hsk3, h2_sk], by rw [hrcv3]; exact h2_ed,
              fun _ => ⟨by rw [hrcv3]; exact hnext1_le, hea.2⟩⟩
          · -- FinWait2 -> TimeWait
            obtain ⟨_, heq, _, _, _, _, _, _⟩ := hfw2 (h2_st.trans hst)
            have hea := hcms_zero_early s3 (by rw [heq])
            refine ⟨s3, (by simp only [hfw, hroom, ↓reduceIte]; exact haf), (by rw [heq]; intro hx; cases hx), (by rw [heq]; intro hx; cases hx),
              hcms_state_eq s3 (Or.inr (Or.inr (by rw [heq]))) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
                (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
                (by rw [heq]) (by rw [heq]) (by rw [heq]),
              by rw [heq]; exact hdef3.trans h2_def, by rw [heq]; exact h2_bwf, by rw [heq]; exact h2_bcap,
              by rw [heq, h2_snd], hea.1, by rw [heq, h2_sk], by rw [heq]; exact h2_ed,
              fun _ => ⟨by rw [heq]; exact hnext1_le, hea.2⟩⟩
      · have hnr : ¬ (s2.recv.next.val < s2.recv.edge.val) := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hroom; exact hroom.2
        have hear2 : TcpLayerSackInv.RunsInv lwE s2.recv.early s2.recv.next.val
            (min s2.recv.edge.val (s2.recv.next.val + ((lwB.view s2.recv.buffer.storage).length - s2.recv.buffer.len.val))) := by
          rcases h2_ear_or with ⟨_, _, hlt⟩ | hinv
          · exact absurd hlt hnr
          · exact hinv
        have hcms3 : ColdMaskSound { s2 with ack_owed := true } := by constructor <;> [exact h2_cms.1; exact h2_cms.2]
        refine ⟨{ s2 with ack_owed := true }, by simp only [hfw, hroom, Bool.false_eq_true, ↓reduceIte], h2_nc, h2_nsr, hcms3, h2_def,
          h2_bwf, h2_bcap, by rw [h2_snd], h2_ecap, by rw [h2_sk], h2_ed, fun _ => ⟨h2_nle, hear2⟩⟩
    · have hear2 : TcpLayerSackInv.RunsInv lwE s2.recv.early s2.recv.next.val
          (min s2.recv.edge.val (s2.recv.next.val + ((lwB.view s2.recv.buffer.storage).length - s2.recv.buffer.len.val))) := by
        rcases h2_ear_or with ⟨h1, h2, _⟩ | hinv
        · exfalso; apply hfw; simp only [Bool.and_eq_true, h1, h2, and_self]
        · exact hinv
      refine ⟨s2, by simp only [hfw, Bool.false_eq_true, ↓reduceIte], h2_nc, h2_nsr, h2_cms, h2_def,
        h2_bwf, h2_bcap, by rw [h2_snd], h2_ecap, by rw [h2_sk], h2_ed, fun _ => ⟨h2_nle, hear2⟩⟩
  obtain ⟨s3, hs3_ok, h3_nc, h3_nsr, h3_cms, h3_def, h3_bwf, h3_bcap, h3_sbcap, h3_ecap, h3_skcap, h3_ed, h3_lim⟩ := hs3
  have h3_frame : s3.send = c.send ∧
      (s3.timers.persist = c.timers.persist ∨ s3.timers.persist = seq.FAR) ∧
      s3.now = c.now ∧ s3.rtt = c.rtt ∧
      (s3.timers.retransmit = c.timers.retransmit ∨
        s3.state = .TimeWait ∧ s3.timers.retransmit = seq.FAR) := by
    by_cases fin : ((seg.flags &&& arrive.FIN) != 0#u8) && whole
    · by_cases room : s2.recv.fin || (s2.recv.next < s2.recv.edge)
      · have called : arrive.Conn.arrive_fin iR iM eR eM s2 = ok s3 := by
          simpa only [fin, room, ↓reduceIte] using hs3_ok
        obtain ⟨sender, timer, clock, rtt, retransmit⟩ := arrive_fin_open_timer_frame iR iM eR eM s2 s3
          (by rw [h2_st]; exact hstate) h2_fin (by rw [h2_ed] at h2_nle; omega) called
        refine ⟨sender.trans h2_snd, ?_, clock.trans h2_now, rtt.trans h2_rtt, ?_⟩
        · rcases timer with same | clear
          · exact Or.inl (same.trans h2_persist)
          · exact Or.inr clear
        · exact retransmit.imp_left (fun same => same.trans h2_retransmit)
      · have same : { s2 with ack_owed := true } = s3 := by
          simpa only [fin, room, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] using hs3_ok
        rw [← same]
        exact ⟨h2_snd, Or.inl h2_persist, h2_now, h2_rtt, Or.inl h2_retransmit⟩
    · have same : s2 = s3 := by
        simpa only [fin, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] using hs3_ok
      rw [← same]
      exact ⟨h2_snd, Or.inl h2_persist, h2_now, h2_rtt, Or.inl h2_retransmit⟩
  obtain ⟨h3_sender, h3_persist, h3_now, h3_rtt, h3_retransmit⟩ := h3_frame
  have hrun_pre : arrive.Conn.arrive_text iR iM eR eM c seg bytes =
      (if s3.recv.next >= seq.LIMIT then arrive.Conn.reset iR iM eR eM s3 else ok s3) := by
    unfold arrive.Conn.arrive_text
    refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok (c.state, true))).trans ?_
    · rcases hstate with h | h | h <;> rw [h]
    simp only [bind_ok, uncurry_apply_pair, hpos, arrive_has_spec, lift, htpos, hc_st]
    refine (congrArg (fun x => Std.bind x _) hs1_ok).trans ?_
    rw [bind_ok]
    simp only [ite_true]
    refine (congrArg (fun x => Std.bind x _) (by simpa only [arrive_has_spec, bind_ok] using hs2_ok)).trans ?_
    simp only [bind_ok, uncurry_apply_pair, arrive_has_spec]
    refine (congrArg (fun x => Std.bind x _) hs3_ok).trans ?_
    rw [bind_ok]
  by_cases hge : s3.recv.next >= seq.LIMIT
  · obtain ⟨cm4, hres, hdef4, hcms4⟩ := reset_sync_spec iR iM eR eM s3 h3_nsr
    refine ⟨_, by rw [hrun_pre]; simp only [hge, ↓reduceIte]; exact hres, hcms4, by simpa using hdef4,
      ⟨h3_bwf.1, Nat.zero_le _, fun h => h, fun _ => ⟨rfl, rfl⟩⟩,
      h3_bcap, h3_sbcap, h3_ecap, h3_skcap, (fun h => absurd rfl h),
      Or.inr (by simp [conn.Timers.NONE]),
      (fun finite => False.elim (finite (by simp [conn.Timers.NONE]))),
      h3_now, h3_rtt, Or.inr (Or.inr ⟨rfl, by simp [conn.Timers.NONE]⟩)⟩
  · have hlt : s3.recv.next.val < seq.LIMIT.val := by have : ¬ (seq.LIMIT.val ≤ s3.recv.next.val) := hge; omega
    obtain ⟨hnle, hear3⟩ := h3_lim hlt
    refine ⟨s3, by rw [hrun_pre]; simp only [hge, ↓reduceIte], h3_cms,
      by cases hst : s3.state with | Closed => exact absurd hst h3_nc | _ => exact h3_def,
      h3_bwf, h3_bcap, h3_sbcap, h3_ecap, h3_skcap, (fun _ => ⟨hlt, h3_ed, hnle, hear3⟩),
      h3_persist, (fun _ => by rw [h3_sender]; exact ⟨rfl, rfl⟩),
      h3_now, h3_rtt, h3_retransmit.imp_right Or.inl⟩


theorem arrive_text_open_total_frame_spec (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hno_fin : c.recv.fin = false)
    (hcms : ColdMaskSound c) (hwfB : RingWf lwB c.recv.buffer)
    (hearly : TcpLayerSackInv.RunsInv lwE c.recv.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val))))
    (hnext_le : c.recv.next.val ≤ c.recv.edge.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val) (hedge_lim : c.recv.edge.val < seq.LIMIT.val)
    (hat_fit : seg.at.val + seg.text.val ≤ bytes.length)
    (hskip_usize : ∀ pos : U64, seq.lift_seq c.recv.next seg.seq = ok pos →
      c.recv.next.val - pos.val < 2 ^ UScalarTy.Usize.numBits) :
    ∃ c' : conn.Conn B E,
      arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok c' ∧
      ColdMaskSound c' ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (match c'.state with | .Closed => 0 | _ => (c.cold_mask.val &&& conn.COLD_DEFERRED.val)) ∧
      RingWf lwB c'.recv.buffer ∧
      (lwB.view c'.recv.buffer.storage).length = (lwB.view c.recv.buffer.storage).length ∧
      (lwB.view c'.send.buffer.storage).length = (lwB.view c.send.buffer.storage).length ∧
      (lwE.view c'.recv.early.rows).length = (lwE.view c.recv.early.rows).length ∧
      (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
      (c'.state ≠ .Closed →
        c'.recv.next.val < seq.LIMIT.val ∧ c'.recv.edge = c.recv.edge ∧
        c'.recv.next.val ≤ c'.recv.edge.val ∧
        TcpLayerSackInv.RunsInv lwE c'.recv.early c'.recv.next.val
          (min c'.recv.edge.val (c'.recv.next.val + ((lwB.view c'.recv.buffer.storage).length - c'.recv.buffer.len.val)))) ∧
      (c'.timers.persist = c.timers.persist ∨ c'.timers.persist = seq.FAR) ∧
      (c'.timers.persist ≠ seq.FAR → c'.send.next = c.send.next ∧ c'.send.una = c.send.una) := by
  obtain ⟨final, run, sound, deferred, ring, receiveSize, sendSize, earlySize, sackSize,
    bounds, persist, sender, _⟩ :=
    arrive_text_open_total_timer_spec iR iM eR eM lwB lwE c seg bytes hstate hno_fin
      hcms hwfB hearly hnext_le hrx_lim hedge_lim hat_fit hskip_usize
  exact ⟨final, run, sound, deferred, ring, receiveSize, sendSize, earlySize, sackSize,
    bounds, persist, sender⟩

/-- The original open receive contract with its existing caller interface. -/
theorem arrive_text_open_total_spec (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hno_fin : c.recv.fin = false)
    (hcms : ColdMaskSound c) (hwfB : RingWf lwB c.recv.buffer)
    (hearly : TcpLayerSackInv.RunsInv lwE c.recv.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val))))
    (hnext_le : c.recv.next.val ≤ c.recv.edge.val)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val) (hedge_lim : c.recv.edge.val < seq.LIMIT.val)
    (hat_fit : seg.at.val + seg.text.val ≤ bytes.length)
    (hskip_usize : ∀ pos : U64, seq.lift_seq c.recv.next seg.seq = ok pos →
      c.recv.next.val - pos.val < 2 ^ UScalarTy.Usize.numBits) :
    ∃ c' : conn.Conn B E,
      arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok c' ∧
      ColdMaskSound c' ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (match c'.state with | .Closed => 0 | _ => (c.cold_mask.val &&& conn.COLD_DEFERRED.val)) ∧
      RingWf lwB c'.recv.buffer ∧
      (lwB.view c'.recv.buffer.storage).length = (lwB.view c.recv.buffer.storage).length ∧
      (lwB.view c'.send.buffer.storage).length = (lwB.view c.send.buffer.storage).length ∧
      (lwE.view c'.recv.early.rows).length = (lwE.view c.recv.early.rows).length ∧
      (lwE.view c'.sacked.rows).length = (lwE.view c.sacked.rows).length ∧
      (c'.state ≠ .Closed →
        c'.recv.next.val < seq.LIMIT.val ∧ c'.recv.edge = c.recv.edge ∧
        c'.recv.next.val ≤ c'.recv.edge.val ∧
        TcpLayerSackInv.RunsInv lwE c'.recv.early c'.recv.next.val
          (min c'.recv.edge.val (c'.recv.next.val + ((lwB.view c'.recv.buffer.storage).length - c'.recv.buffer.len.val)))) := by
  obtain ⟨final, run, sound, deferred, ring, receiveSize, sendSize, earlySize, sackSize, bounds, _, _⟩ :=
    arrive_text_open_total_frame_spec iR iM eR eM lwB lwE c seg bytes hstate hno_fin
      hcms hwfB hearly hnext_le hrx_lim hedge_lim hat_fit hskip_usize
  exact ⟨final, run, sound, deferred, ring, receiveSize, sendSize, earlySize, sackSize, bounds⟩

/-- FIN outside the text-receiving states preserves the sender, clock and RTT.
A duplicate FIN in TIME-WAIT clears the timers while renewing TIME-WAIT. -/
theorem arrive_fin_nonreceiving_timer_frame (c : conn.Conn B E)
    (state : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck ∨ c.state = .TimeWait)
    (bounded : c.recv.next.val < seq.LIMIT.val) :
    ∃ final, arrive.Conn.arrive_fin iR iM eR eM c = ok final ∧
      final.state = c.state ∧ final.send = c.send ∧
      (final.timers.persist = c.timers.persist ∨ final.timers.persist = seq.FAR) ∧
      final.now = c.now ∧ final.rtt = c.rtt ∧
      (final.timers.retransmit = c.timers.retransmit ∨
        final.state = .TimeWait ∧ final.timers.retransmit = seq.FAR) := by
  obtain ⟨final, run, duplicate, fresh⟩ := arrive_fin_spec iR iM eR eM c bounded
  refine ⟨final, run, ?_⟩
  cases received : c.recv.fin with
  | false =>
    obtain ⟨next, nextValue, mask, deferred, sound, established, wait1, wait2, other⟩ := fresh received
    have same := other state
    exact ⟨by rw [same], by rw [same], Or.inl (by rw [same]),
      by rw [same], by rw [same], Or.inl (by rw [same])⟩
  | true =>
    obtain ⟨waiting, other⟩ := duplicate received
    by_cases timeWait : c.state = .TimeWait
    · obtain ⟨timers, same, retransmit, _, clear, _⟩ := waiting timeWait
      exact ⟨by rw [same, timeWait], by rw [same], Or.inr (by rw [same]; exact clear),
        by rw [same], by rw [same], Or.inr ⟨by rw [same], by rw [same]; exact retransmit⟩⟩
    · have same := other timeWait
      exact ⟨by rw [same], by rw [same], Or.inl (by rw [same]),
      by rw [same], by rw [same], Or.inl (by rw [same])⟩

/-- The actual nonreceiving text path includes FIN processing and the final
sequence-limit reset. A finite persist timer retains both sender cursors. -/
theorem arrive_text_nonreceiving_timer_spec (c : conn.Conn B E)
    (seg : arrive.Seg) (bytes : Slice U8)
    (state : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck ∨ c.state = .TimeWait)
    (bounded : c.recv.next.val < seq.LIMIT.val) :
    ∃ final, arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok final ∧
      (final.timers.persist = c.timers.persist ∨ final.timers.persist = seq.FAR) ∧
      (final.timers.persist ≠ seq.FAR →
        final.send.next = c.send.next ∧ final.send.una = c.send.una) ∧
      final.now = c.now ∧ final.rtt = c.rtt ∧
      (final.timers.retransmit = c.timers.retransmit ∨
        (final.state = .TimeWait ∧ final.timers.retransmit = seq.FAR) ∨
        (final.state = .Closed ∧ final.timers.retransmit = seq.FAR)) := by
  have stateRead : (match c.state with
      | .Closed => ok (conn.State.Closed, false) | .Listen => ok (conn.State.Listen, false)
      | .SynSent => ok (conn.State.SynSent, false) | .SynReceived => ok (conn.State.SynReceived, false)
      | .Established => ok (conn.State.Established, true) | .FinWait1 => ok (conn.State.FinWait1, true)
      | .FinWait2 => ok (conn.State.FinWait2, true) | .CloseWait => ok (conn.State.CloseWait, false)
      | .Closing => ok (conn.State.Closing, false) | .LastAck => ok (conn.State.LastAck, false)
      | .TimeWait => ok (conn.State.TimeWait, false)) = ok (c.state, false) := by
    rcases state with same | same | same | same <;> rw [same]
  have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  obtain ⟨position, lifted, positionValue⟩ := ok_of_spec
    (lift_seq_spec c.recv.next seg.seq (by rw [limit] at bounded; omega))
  have positionBound : position.val ≤ c.recv.next.val + 2 ^ 31 := by
    rw [positionValue]
    unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
    split <;> omega
  have synBound : (core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8)).val ≤ 1 := by
    cases ((seg.flags &&& arrive.SYN) != 0#u8) <;> decide
  obtain ⟨textPosition, added, textValue⟩ := add_ok position
    (core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8))
    (by rw [u64_max_eq]; rw [limit] at bounded; omega)
  have pending : ∃ next : conn.Conn B E,
      (if (seg.flags &&& arrive.FIN) != 0#u8 then
        if c.recv.fin || (c.recv.next < c.recv.edge) then arrive.Conn.arrive_fin iR iM eR eM c
        else ok { c with ack_owed := true }
       else ok c) = ok next ∧
      next.state = c.state ∧ next.send = c.send ∧
      (next.timers.persist = c.timers.persist ∨ next.timers.persist = seq.FAR) ∧
      next.now = c.now ∧ next.rtt = c.rtt ∧
      (next.timers.retransmit = c.timers.retransmit ∨
        next.state = .TimeWait ∧ next.timers.retransmit = seq.FAR) := by
    by_cases fin : (seg.flags &&& arrive.FIN) != 0#u8
    · by_cases room : c.recv.fin || (c.recv.next < c.recv.edge)
      · obtain ⟨next, run, sameState, sender, timer, clock, rtt, retransmit⟩ :=
          arrive_fin_nonreceiving_timer_frame iR iM eR eM c state bounded
        exact ⟨next, by simp only [fin, room, ↓reduceIte, run], sameState, sender, timer, clock, rtt, retransmit⟩
      · exact ⟨{ c with ack_owed := true },
          by simp only [fin, room, Bool.false_eq_true, ↓reduceIte], rfl, rfl, Or.inl rfl, rfl, rfl, Or.inl rfl⟩
    · exact ⟨c, by simp only [fin, Bool.false_eq_true, ↓reduceIte], rfl, rfl, Or.inl rfl, rfl, rfl, Or.inl rfl⟩
  obtain ⟨next, pendingRun, sameState, sender, timer, clock, rtt, retransmit⟩ := pending
  have execute : arrive.Conn.arrive_text iR iM eR eM c seg bytes =
      (if next.recv.next >= seq.LIMIT then arrive.Conn.reset iR iM eR eM next else ok next) := by
    unfold arrive.Conn.arrive_text
    refine (congrArg (fun result => Std.bind result _)
      (?_ : _ = ok (c.state, false))).trans ?_
    · exact stateRead
    simp only [bind_ok, uncurry_apply_pair, lifted, arrive_has_spec, lift, added,
      Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have unchanged : ({ c with state := c.state } : conn.Conn B E) = c := by cases c; rfl
    rw [unchanged]
    simp only [bind_ok, uncurry_apply_pair, arrive_has_spec, Bool.and_true]
    rw [pendingRun, bind_ok]
  by_cases reset : next.recv.next >= seq.LIMIT
  · have notSynReceived : next.state ≠ .SynReceived := by
      rw [sameState]
      rcases state with same | same | same | same <;> rw [same] <;> intro impossible <;> cases impossible
    obtain ⟨mask, run, deferred, sound⟩ := reset_sync_spec iR iM eR eM next notSynReceived
    have completed : ∃ final, arrive.Conn.reset iR iM eR eM next = ok final ∧
        final.now = next.now ∧ final.rtt = next.rtt ∧
        final.state = .Closed ∧ final.timers = conn.Timers.NONE :=
      ⟨_, run, rfl, rfl, rfl, rfl⟩
    obtain ⟨final, resetRun, resetClock, resetRtt, resetState, resetTimers⟩ := completed
    refine ⟨final, by rw [execute]; simp only [reset, ↓reduceIte]; exact resetRun,
      Or.inr (by simp [resetTimers, conn.Timers.NONE]), ?_,
      resetClock.trans clock, resetRtt.trans rtt,
      Or.inr (Or.inr ⟨resetState, by simp [resetTimers, conn.Timers.NONE]⟩)⟩
    intro finite
    exact False.elim (finite (by simp [resetTimers, conn.Timers.NONE]))
  · exact ⟨next, by rw [execute]; simp only [reset, Bool.false_eq_true, ↓reduceIte],
      timer, (fun _ => by rw [sender]; exact ⟨rfl, rfl⟩), clock, rtt, retransmit.imp_right Or.inl⟩

theorem arrive_text_nonreceiving_frame_spec (c : conn.Conn B E)
    (seg : arrive.Seg) (bytes : Slice U8)
    (state : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck ∨ c.state = .TimeWait)
    (bounded : c.recv.next.val < seq.LIMIT.val) :
    ∃ final, arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok final ∧
      (final.timers.persist = c.timers.persist ∨ final.timers.persist = seq.FAR) ∧
      (final.timers.persist ≠ seq.FAR →
        final.send.next = c.send.next ∧ final.send.una = c.send.una) := by
  obtain ⟨final, run, timer, sender, _⟩ :=
    arrive_text_nonreceiving_timer_spec iR iM eR eM c seg bytes state bounded
  exact ⟨final, run, timer, sender⟩

end ConnText

#print axioms arrive_fin_open_timer_frame
#print axioms arrive_fin_nonreceiving_timer_frame
#print axioms arrive_text_open_total_timer_spec
#print axioms arrive_text_open_total_frame_spec
#print axioms arrive_text_open_total_spec
#print axioms arrive_text_nonreceiving_timer_spec
#print axioms arrive_text_nonreceiving_frame_spec

end TcpLayerTopCloseArriveTextSpec
