import FictionetLayerTcp
import Pool
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Effect.Ring.Front

/-! # The octets held, where they lie (`Ring::front`)

`Ring::front(count)` hands back the first `count` octets of a ring in place,
as one or two runs of its storage: from `start` to the end of the storage,
then from the start of the storage. `ring_front_spec` says that for all the
octets held (`count = len`), the two runs in order are the octets held.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopDataRing

open TcpLayerAcceptable (ok_of_spec)

/-- The two runs `Ring::front` hands back for all the octets held are, in
order, the octets held. -/
theorem ring_front_spec {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B) (hwf : RingWf lw r) :
    ∃ a b, ring.Ring.front bR bM r r.len = ok (a, b) ∧
      a.val ++ b.val = ringBytes lw r := by
  set st := lw.view r.storage with hst_def
  have hcapv : (Slice.len st).val = st.length := Slice.len_val _
  obtain ⟨⟨hwf_cap, hwf_len, hwf_pos, hwf_zero⟩, stored⟩ := hwf
  rw [← hst_def] at stored
  rw [← stored] at hwf_cap hwf_len hwf_pos hwf_zero
  by_cases hc : r.len = 0#usize
  · have h0 : r.len.val = 0 := by rw [hc]; rfl
    refine ⟨Array.to_slice (Std.Array.empty U8), Array.to_slice (Std.Array.empty U8),
      (TcpEffect.front_effect bR bM r r.len _).mpr (.empty (lw.as_ref r.storage) hc), ?_⟩
    · show [] ++ [] = ringSlice st.val r.start.val r.len.val
      rw [h0, ringSlice_zero]; rfl
  have hlen_pos : 0 < r.len.val := by
    have h00 : (0#usize).val = 0 := rfl
    by_contra hn; apply hc; apply UScalar.eq_of_val_eq; omega
  have hcap_pos : 0 < st.length := by
    by_contra hn
    have := (hwf_zero (by omega)).2
    omega
  have hst_lt : r.start.val < st.length := hwf_pos hcap_pos
  have hsl : st.length = st.val.length := rfl
  obtain ⟨e, he, hev⟩ := ok_of_spec
    (UScalar.add_spec (x := r.start) (y := r.len) (by rw [usize_max_eq]; omega))
  by_cases hle : e ≤ Slice.len st
  · have hlev : e.val ≤ st.length := by rw [← hcapv]; exact hle
    obtain ⟨s1, hs1, hs1v, hs1l⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
        { start := r.start, «end» := e } st
        (by change r.start.val ≤ e.val; omega) (by change e.val ≤ st.length; exact hlev))
    dsimp only at hs1v hs1l
    refine ⟨s1, Array.to_slice (Std.Array.empty U8),
      (TcpEffect.front_effect bR bM r r.len _).mpr (.whole (lw.as_ref r.storage) hc he hle
        (by simpa only [Slice.index_SliceIndexRangeUsizeSliceInst] using hs1)), ?_⟩
    show s1.val ++ [] = ringSlice st.val r.start.val r.len.val
    rw [List.append_nil]
    apply List.ext_getElem?
    intro i
    by_cases hi : i < r.len.val
    · rw [ringSlice_getElem? (by omega) hi, hs1v, list_slice_getElem? _ _ _ _ (by omega),
        Nat.mod_eq_of_lt (by show r.start.val + i < st.length; omega)]
    · rw [List.getElem?_eq_none (by show s1.length ≤ i; omega),
        List.getElem?_eq_none (by rw [ringSlice_length _ _ _ (by omega)]; omega)]
  · have hgtv : st.length < e.val := by
      have : ¬ e.val ≤ (Slice.len st).val := hle
      omega
    obtain ⟨s1, hs1, hs1v, hs1l⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
        { start := r.start } st (by change r.start.val ≤ st.length; omega))
    dsimp only at hs1v hs1l
    obtain ⟨i, hi, hiv, -⟩ := ok_of_spec
      (UScalar.sub_spec (x := e) (y := Slice.len st) (by omega))
    obtain ⟨s2, hs2, hs2v, hs2l⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        { «end» := i } st (by change i.val ≤ st.length; omega))
    dsimp only at hs2v hs2l
    have hs2len : s2.val.length = i.val := hs2l
    refine ⟨s1, s2, (TcpEffect.front_effect bR bM r r.len _).mpr (.split (lw.as_ref r.storage) hc he hle
      (by simpa only [Slice.index_SliceIndexRangeFromUsizeSliceInst] using hs1) hi
      (by simpa only [Slice.index_SliceIndexRangeToUsizeSliceInst] using hs2)), ?_⟩
    show s1.val ++ s2.val = ringSlice st.val r.start.val r.len.val
    have hs1len : s1.val.length = st.length - r.start.val := hs1l
    apply List.ext_getElem?
    intro k
    by_cases hk1 : k < st.length - r.start.val
    · rw [List.getElem?_append_left (by omega), ringSlice_getElem? (by omega) (by omega), hs1v,
        List.getElem?_drop, Nat.mod_eq_of_lt (by show r.start.val + k < st.length; omega)]
    · by_cases hk2 : k < r.len.val
      · rw [List.getElem?_append_right (by omega), ringSlice_getElem? (by omega) hk2, hs2v,
          list_slice_getElem? _ _ _ _ (by omega), hs1len]
        have hmod : (r.start.val + k) % st.length = r.start.val + k - st.length := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        show st.val[0 + (k - (st.length - r.start.val))]? = st.val[(r.start.val + k) % st.length]?
        rw [hmod]
        congr 1
        omega
      · rw [List.getElem?_eq_none (by rw [List.length_append, hs1len, hs2len]; omega),
          List.getElem?_eq_none (by rw [ringSlice_length _ _ _ (by omega)]; omega)]

/-- The first run goes to the end of the octets held or of the storage, whichever comes first. -/
theorem ring_front_first {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B) (wf : RingWf lw r) {first second : Slice U8}
    (front : ring.Ring.front bR bM r r.len = ok (first, second)) :
    first.length = min r.len.val (r.size.val - r.start.val) := by
  obtain ⟨⟨-, held, inside, none_⟩, stored⟩ := wf
  rw [← stored] at held inside none_ ⊢
  have size := Slice.len_val (lw.view r.storage)
  cases (TcpEffect.front_effect _ _ _ _ _).mp front with
  | empty _ zero =>
    have : r.len.val = 0 := by rw [zero]; rfl
    exact (show TcpEffect.emptyRun.length = 0 from rfl).trans (by omega)
  | @whole _ stop _ view _ stopAt fits part =>
    obtain rfl := Library.ok_inj ((lw.as_ref r.storage).symm.trans view)
    have reach := Library.add_val stopAt
    have fits : stop.val ≤ (lw.view r.storage).length := fits
    obtain ⟨_, cut, -, length⟩ := ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
      { start := r.start, «end» := stop } (lw.view r.storage)
      (by change r.start.val ≤ stop.val; omega) (by change stop.val ≤ (lw.view r.storage).length; omega))
    obtain rfl := Library.ok_inj ((show _ = ok _ from part).symm.trans cut)
    exact (show _ = stop.val - r.start.val from length).trans (by omega)
  | split view _ stopAt past toEnd _ _ =>
    obtain rfl := Library.ok_inj ((lw.as_ref r.storage).symm.trans view)
    have reach := Library.add_val stopAt
    have past : ¬ _ ≤ (lw.view r.storage).length := past
    obtain ⟨_, cut, -, length⟩ := ok_of_spec (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
      { start := r.start } (lw.view r.storage) (by change r.start.val ≤ (lw.view r.storage).length; omega))
    obtain rfl := Library.ok_inj ((show _ = ok _ from toEnd).symm.trans cut)
    exact (show _ = (lw.view r.storage).length - r.start.val from length).trans (by omega)

end TcpLayerTopDataRing
