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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Effect.Ring.CopyIntoFree
import TcpLayer.Effect.Ring.Write

/-! # The fused receive copy is `Ring::write` (`TcpLayerTopDataTakePredictedRing`)

`Tcp::take`'s header-predicted data branch (crates/layers/tcp/src/lib.rs) copies the
payload into the receive ring's free room with `Ring::copy_into_free`, which
folds the octets into the checksum as it copies, and after the checksum
checks counts them as held (`len += text`). `Conn::arrive_open`'s data
branch (arrive.rs) writes the same octets with `Ring::write`.

* `write_of_copy_into_free`: when the octets fit the room, `Ring::write`
  answers their count and the ring `copy_into_free` leaves, with the length
  raised by the count: the same storage, written by the same `as_mut` and
  `index_mut` calls with the same octets.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace TcpLayerTopDataTakePredictedRing

open TcpLayerArrive (ok_inj bind_ok_inv uscalar_lt_iff uscalar_le_iff)
open TcpLayerAcceptable (ok_of_spec)

/-- `copy_from_slice` into a slice as long as the source answers the source. -/
theorem copy_from_slice_eq (d s : Slice U8) (h : d.length = s.length) :
    core.slice.Slice.copy_from_slice core.marker.CopyU8 d s = ok s := by
  unfold core.slice.Slice.copy_from_slice
  have : Slice.len d = Slice.len s := UScalar.eq_of_val_eq (by rw [Slice.len_val, Slice.len_val]; exact h)
  simp only [this, ↓reduceIte]

theorem slice_eq_of_val {a b : Slice U8} (h : a.val = b.val) : a = b := Slice.ext a b h

/-- When `data` is not empty and fits the ring's free room, `Ring::write`
answers what `Ring::copy_into_free` writes, its length raised by the count of
`data`, and answers that count. -/
theorem write_of_copy_into_free {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r r' : ring.Ring B) (stored : (lw.view r.storage).length = r.size.val)
    (sum sum' : fictionet_codec.checksum.Internet) (data : Slice U8)
    (hpos : 0 < data.length)
    (hfit : data.length ≤ r.size.val - r.len.val)
    (hsz : data.length + 8 ≤ Usize.max)
    (h : ring.Ring.copy_into_free bR bM r sum data = ok (r', sum')) :
    ∃ n : Usize, r.len + Slice.len data = ok n ∧ n.val = r.len.val + data.length ∧
      ring.Ring.write bR bM r data = ok (Slice.len data, { r' with len := n }) := by
  rw [← stored] at hfit
  set st := lw.view r.storage with hst
  have hcap_pos : 0 < st.length := by omega
  have hcapv : (Slice.len st).val = st.length := Slice.len_val _
  have hcntv : (Slice.len data).val = data.length := Slice.len_val _
  have h0 : (0#usize : Usize).val = 0 := rfl
  have hcap_ne : Slice.len st ≠ 0#usize := fun e => by
    have h1 : (Slice.len st).val = (0#usize : Usize).val := congrArg UScalar.val e
    rw [hcapv, h0] at h1; omega
  have hcnt_ne : Slice.len data ≠ 0#usize := fun e => by
    have h1 : (Slice.len data).val = (0#usize : Usize).val := congrArg UScalar.val e
    rw [hcntv, h0] at h1; omega
  have hst_le : st.val.length ≤ Usize.max := Slice.length_ineq st
  have hst_len : st.length = st.val.length := rfl
  obtain ⟨n, hn, hnv⟩ := ok_of_spec
    (UScalar.add_spec (x := r.len) (y := Slice.len data) (by rw [TcpLayerTopDataRing.usize_max_eq, hcntv]; omega))
  refine ⟨n, hn, by rw [hnv, hcntv], ?_⟩
  have hskip : ((Slice.len st = 0#usize) || (Slice.len data = 0#usize)) = false := by
    simp [hcap_ne, hcnt_ne]
  rcases (TcpEffect.copy_into_free_effect bR bM r sum data _).mp h with
    ⟨view, zero⟩ | @⟨_, i, at', i1, first, i2, s1, s2, back, s3, ib, x1, sum1, s4, _, view, _,
      hi, hat, hi1, hfirst, hs1, hmut, hi2, hs3, hc1, tail⟩
  · rw [lw.as_ref] at view
    obtain rfl := ok_inj view
    rw [hskip] at zero
    exact absurd zero (by decide)
  rw [lw.as_ref] at view
  obtain rfl := ok_inj view
  -- the write
  have hroom_le : r.len.val ≤ (Slice.len st).val := by rw [hcapv]; omega
  obtain ⟨room, hroom, hroomv⟩ := ok_of_spec
    (UScalar.sub_spec (x := Slice.len st) (y := r.len) hroom_le)
  have hcount : (if Slice.len data < room then ok (Slice.len data) else ok room :
      Result Usize) = ok (Slice.len data) := by
    by_cases hlt : Slice.len data < room
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      have : ¬ data.length < room.val := by
        intro h'; apply hlt; rw [uscalar_lt_iff, hcntv]; exact h'
      congr 1
      apply UScalar.eq_of_val_eq; rw [hcntv, hroomv.1, hcapv]; omega
  -- the lengths of the first piece
  have hfle : first.val ≤ data.length := by
    rw [← hfirst, TcpEffect.upTo_val, hcntv]; omega
  obtain ⟨s1', hs1', hs1v, hs1l⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := first } data hfle)
  have hs1e : s1' = s1 := by
    rw [Slice.index_SliceIndexRangeToUsizeSliceInst, hs1'] at hs1
    exact ok_inj hs1
  rw [hs1e] at hs1' hs1v hs1l
  have hs3l : s3.val.length = first.val := by
    have h' := hs3
    simp only [Slice.index_mut_SliceIndexRangeUsizeSliceInst,
      core.slice.index.SliceIndexRangeUsizeSlice.index_mut] at h'
    split at h'
    · rename_i hc
      obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj h')
      have hi2v := TcpLayerArrive.add_ok _ _ _ hi2
      have hc2 : i2.val ≤ s2.val.length := by
        have := (uscalar_le_iff i2 (Slice.len s2)).mp hc.2
        simpa [Slice.len_val, Slice.length] using this
      simp only [Slice.slice, Slice.from_val, List.slice, List.length_take, List.length_drop,
        hi2v]; omega
    · simp at h'
  have hs1l' : s1.val.length = first.val := hs1l
  obtain ⟨p1, hp1, hcopied1⟩ := ok_of_spec (CodecMeaning.copy_spec sum s1 s3
    (by rw [hs1l', hs3l]) (by rw [hs1l']; omega))
  have hs4v := hcopied1.copied
  rw [hc1] at hp1
  obtain rfl := ok_inj hp1
  simp only at hs4v
  have hs4 : s4 = s1 := slice_eq_of_val hs4v
  subst s4
  have hcp1 : core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s1 = ok s1 :=
    copy_from_slice_eq s3 s1 (by show s3.val.length = s1.val.length; rw [hs3l, hs1l'])
  have hsource : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      data { «end» := first } = ok s1 := by
    simpa only [Slice.index_SliceIndexRangeToUsizeSliceInst] using hs1'
  cases tail with
  | @wrapped s5 s7 back1 i3 s8 ib1 x2 sum2 s9 hlt hs5 hmut1 hi3 hs8 hc2 =>
    have hltv : first.val < data.length := by
      have := (uscalar_lt_iff _ _).mp hlt; rwa [hcntv] at this
    have hs5l : s5.val.length = data.length - first.val := by
      have h' := hs5
      simp only [Slice.index_SliceIndexRangeUsizeSliceInst,
        core.slice.index.SliceIndexRangeUsizeSlice.index] at h'
      split at h'
      · rw [← ok_inj h']
        simp only [Slice.slice, Slice.from_val, List.slice, List.length_take, List.length_drop,
          Slice.len_val, Slice.length]; omega
      · simp at h'
    have hi3v := (TcpLayerArrive.sub_ok _ _ _ hi3).2
    rw [hcntv] at hi3v
    have hs8l : s8.val.length = data.length - first.val := by
      have h' := hs8
      simp only [Slice.index_mut_SliceIndexRangeToUsizeSliceInst,
        core.slice.index.SliceIndexRangeToUsizeSlice.index_mut] at h'
      split at h'
      · rename_i hc
        obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj h')
        have hc' : i3.val ≤ s7.val.length := by
          have := (uscalar_le_iff i3 (Slice.len s7)).mp hc
          simpa [Slice.len_val, Slice.length] using this
        simp only [Slice.slice, Slice.from_val, List.slice, List.length_take, List.length_drop,
          Nat.sub_zero, hi3v]; omega
      · simp at h'
    obtain ⟨p2, hp2, hcopied2⟩ := ok_of_spec (CodecMeaning.copy_spec sum1 s5 s8
      (by rw [hs5l, hs8l]) (by rw [hs5l]; omega))
    have hs9v := hcopied2.copied
    rw [hc2] at hp2
    obtain rfl := ok_inj hp2
    simp only at hs9v
    have hs9 : s9 = s5 := slice_eq_of_val hs9v
    subst s9
    have hcp2 : core.slice.Slice.copy_from_slice core.marker.CopyU8 s8 s5 = ok s5 :=
      copy_from_slice_eq s8 s5 (by show s8.val.length = s5.val.length; rw [hs8l, hs5l])
    exact (TcpEffect.write_effect bR bM r data _).mpr
      (.copy (lw.as_ref r.storage) hcap_ne hroom (TcpEffect.upTo_of hcount) hi hat hi1 hfirst hmut
        hi2 hs3 hsource hcp1 (.wrapped hlt hmut1 hi3 hs8 hs5 hcp2) hn)
  | whole hge =>
    exact (TcpEffect.write_effect bR bM r data _).mpr
      (.copy (lw.as_ref r.storage) hcap_ne hroom (TcpEffect.upTo_of hcount) hi hat hi1 hfirst hmut
        hi2 hs3 hsource hcp1 (.whole hge) hn)

end TcpLayerTopDataTakePredictedRing

#print axioms TcpLayerTopDataTakePredictedRing.write_of_copy_into_free
