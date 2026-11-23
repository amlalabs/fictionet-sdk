import DhcpEncodeAreas

open Aeneas Aeneas.Std Result
open fictionet_proto_dhcp DhcpArea DhcpSpecFacts DhcpRead DhcpDecode DhcpOptionKind

namespace DhcpEncode

/-! ## `emit_one_allocated` and `emit_allocated` specification -/

/-- Exact byte split and per-area instances for one option entry under budgets `(fi, si)`. -/
def allocSplit (len fi si : Nat) : Nat × Nat × Nat :=
  let df := min len (fi - 2)
  let ds := min (len - df) (si - 2)
  (len - df - ds, df, ds)

def allocOptInsts (code : UInt8) (v : Dhcp.Bytes) (fi si : Nat) : List (UInt8 × Dhcp.Bytes) :=
  let (ol, _, _) := allocSplit v.length fi si
  if 0 < ol ∨ (v.length = 0 ∧ fi < 2 ∧ si < 2) then chunksInsts code (v.take ol) else []

def allocFileInsts (code : UInt8) (v : Dhcp.Bytes) (fi si : Nat) : List (UInt8 × Dhcp.Bytes) :=
  let (ol, df, _) := allocSplit v.length fi si
  if 2 ≤ fi then [(code, (v.drop ol).take df)] else []

def allocSnameInsts (code : UInt8) (v : Dhcp.Bytes) (fi si : Nat) : List (UInt8 × Dhcp.Bytes) :=
  let (ol, df, _) := allocSplit v.length fi si
  if 2 ≤ si then [(code, v.drop (ol + df))] else []

def allocOptCost (len fi si : Nat) : Nat :=
  let (ol, _, _) := allocSplit len fi si
  if 0 < ol ∨ (len = 0 ∧ fi < 2 ∧ si < 2) then minTlvCost ol else 0

def allocFileCost (len fi si : Nat) : Nat :=
  let (_, df, _) := allocSplit len fi si
  if 2 ≤ fi then df + 2 else 0

def allocSnameCost (len fi si : Nat) : Nat :=
  let (_, _, ds) := allocSplit len fi si
  if 2 ≤ si then ds + 2 else 0

theorem collect_alloc_insts (code c : UInt8) (v : Dhcp.Bytes) (fi si : Nat) :
    Dhcp.collect (allocOptInsts code v fi si ++ allocFileInsts code v fi si ++
      allocSnameInsts code v fi si) c =
      if c = code then some v else none := by
  unfold allocOptInsts allocFileInsts allocSnameInsts allocSplit
  dsimp only
  set df := min v.length (fi - 2)
  set ds := min (v.length - df) (si - 2)
  set ol := v.length - df - ds
  simp only [collect_append]
  have hsum : ol + df + ds = v.length := by omega
  have hpart : v.take ol ++ (v.drop ol).take df ++ v.drop (ol + df) = v := by
    have h1 : (v.drop ol).take df ++ v.drop (ol + df) = v.drop ol := by
      rw [← List.drop_drop, List.take_append_drop]
    rw [List.append_assoc, h1, List.take_append_drop]
  by_cases hcc : c = code
  · subst hcc
    simp only [↓reduceIte]
    have h1 : ∀ l : Dhcp.Bytes, Dhcp.collect [(c, l)] c = some l := by
      intro l; simp [collect_cons]
    have hnot : ¬ (0 < ol ∨ (v.length = 0 ∧ fi < 2 ∧ si < 2)) →
        (2 ≤ fi ∨ 2 ≤ si) ∧ v.take ol = [] := by
      intro h
      push Not at h
      have hol0 : ol = 0 := by omega
      refine ⟨?_, by simp [hol0]⟩
      by_cases hv0 : v.length = 0
      · by_contra hlt; push Not at hlt; have := h.2 hv0 hlt.1; omega
      · by_contra hlt; push Not at hlt
        have : fi - 2 = 0 := by omega
        have : si - 2 = 0 := by omega
        have : df = 0 := by omega
        have : ds = 0 := by omega
        omega
    by_cases ho : 0 < ol ∨ (v.length = 0 ∧ fi < 2 ∧ si < 2)
    · simp only [ho, ↓reduceIte, collect_chunksInsts]
      by_cases hf : 2 ≤ fi
      · by_cases hs : 2 ≤ si
        · simp only [hf, hs, ↓reduceIte, h1, joinO, List.append_assoc]; rw [← List.append_assoc, hpart]
        · have hds0 : ds = 0 := by omega
          have hdrop : v.drop (ol + df) = [] := List.drop_eq_nil_of_le (by omega)
          have hpart' : v.take ol ++ (v.drop ol).take df = v := by (conv_rhs => rw [← hpart]); rw [hdrop, List.append_nil]
          simp only [hf, hs, ↓reduceIte, h1, collect_nil, joinO, hpart']
      · have hdf0 : df = 0 := by omega
        by_cases hs : 2 ≤ si
        · have hpart' : v.take ol ++ v.drop (ol + df) = v := by (conv_rhs => rw [← hpart]); rw [hdf0, List.take_zero, List.append_nil]
          simp only [hf, hs, ↓reduceIte, h1, collect_nil, joinO, hpart']
        · have hds0 : ds = 0 := by omega
          have hdrop : v.drop (ol + df) = [] := List.drop_eq_nil_of_le (by omega)
          have hpart' : v.take ol = v := by (conv_rhs => rw [← hpart]); rw [hdrop, hdf0, List.take_zero, List.append_nil, List.append_nil]
          simp only [hf, hs, ↓reduceIte, collect_nil, joinO, hpart']
    · obtain ⟨hfs, htake0⟩ := hnot ho
      simp only [ho, ↓reduceIte, collect_nil, joinO_none_left]
      by_cases hf : 2 ≤ fi
      · by_cases hs : 2 ≤ si
        · have hpart' : (v.drop ol).take df ++ v.drop (ol + df) = v := by (conv_rhs => rw [← hpart]); rw [htake0, List.nil_append]
          simp only [hf, hs, ↓reduceIte, h1, joinO, hpart']
        · have hds0 : ds = 0 := by omega
          have hdrop : v.drop (ol + df) = [] := List.drop_eq_nil_of_le (by omega)
          have hpart' : (v.drop ol).take df = v := by (conv_rhs => rw [← hpart]); rw [htake0, hdrop, List.nil_append, List.append_nil]
          simp only [hf, hs, ↓reduceIte, h1, collect_nil, joinO, hpart']
      · have hs : 2 ≤ si := hfs.resolve_left hf
        have hdf0 : df = 0 := by omega
        have hpart' : v.drop (ol + df) = v := by (conv_rhs => rw [← hpart]); rw [htake0, hdf0, List.take_zero, List.nil_append, List.nil_append]
        simp only [hf, hs, ↓reduceIte, h1, collect_nil, joinO, hpart']
  · simp only [hcc, ↓reduceIte]
    have hne : code ≠ c := fun h => hcc h.symm
    have h0 : ∀ l : Dhcp.Bytes, Dhcp.collect [(code, l)] c = none := by
      intro l; simp [collect_cons, hne]
    by_cases ho : 0 < ol ∨ (v.length = 0 ∧ fi < 2 ∧ si < 2) <;>
      by_cases hf : 2 ≤ fi <;> by_cases hs : 2 ≤ si <;>
      simp only [ho, hf, hs, ↓reduceIte, collect_chunksInsts, collect_nil, hcc, h0, joinO_none_left]

theorem alloc_insts_ok (code : UInt8) (v : Dhcp.Bytes) (fi si : Nat)
    (h0 : code ≠ 0) (h255 : code ≠ 255) (hfi : fi ≤ 255) (hsi : si ≤ 255) :
    (∀ p ∈ allocOptInsts code v fi si, p.1 = code ∧ p.1 ≠ 0 ∧ p.1 ≠ 255 ∧ p.2.length ≤ 255) ∧
    (∀ p ∈ allocFileInsts code v fi si, p.1 = code ∧ p.1 ≠ 0 ∧ p.1 ≠ 255 ∧ p.2.length ≤ 255) ∧
    (∀ p ∈ allocSnameInsts code v fi si, p.1 = code ∧ p.1 ≠ 0 ∧ p.1 ≠ 255 ∧ p.2.length ≤ 255) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    unfold allocOptInsts at hp
    dsimp only [allocSplit] at hp
    by_cases ho : 0 < v.length - min v.length (fi - 2) - min (v.length - min v.length (fi - 2)) (si - 2) ∨
        (v.length = 0 ∧ fi < 2 ∧ si < 2)
    · simp only [ho, ↓reduceIte] at hp
      have h1 := chunksInsts_codes code _ p hp
      exact ⟨h1.1, h1.1 ▸ h0, h1.1 ▸ h255, h1.2⟩
    · simp only [ho, ↓reduceIte, List.not_mem_nil] at hp
  · intro p hp
    unfold allocFileInsts at hp
    dsimp only [allocSplit] at hp
    by_cases hf : 2 ≤ fi
    · simp only [hf, ↓reduceIte, List.mem_singleton] at hp; subst hp
      refine ⟨rfl, h0, h255, ?_⟩
      simp only [List.length_take]; omega
    · simp only [hf, ↓reduceIte, List.not_mem_nil] at hp
  · intro p hp
    unfold allocSnameInsts at hp
    dsimp only [allocSplit] at hp
    by_cases hs : 2 ≤ si
    · simp only [hs, ↓reduceIte, List.mem_singleton] at hp; subst hp
      refine ⟨rfl, h0, h255, ?_⟩
      simp only [List.length_drop]; omega
    · simp only [hs, ↓reduceIte, List.not_mem_nil] at hp

theorem area_cap_spec (space : Usize) :
    ∃ r, dhcp.area_cap space = ok r ∧ r.val = space.val - 2 := by
  unfold dhcp.area_cap
  refine ⟨core.num.Usize.saturating_sub space 2#usize, rfl, ?_⟩
  simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub, UScalar.val]
  have hlt : space.val - 2 < 2 ^ System.Platform.numBits := by
    have := space.hmax; simp only [UScalarTy.numBits] at this; omega
  exact Nat.mod_eq_of_lt hlt

private theorem emit_one_allocated_sname (e : dhcp.OptionEntry) (values out val : Slice U8)
    (fi si df ds ol : Usize) (limit : Usize) (c0 c1 c2 : Nat)
    (helen : e.len.val ≤ 65507) (_hfi : fi.val ≤ 255) (hsi : si.val ≤ 255)
    (hlim : 240 ≤ limit.val ∧ limit.val ≤ out.val.length)
    (hc0_b : 240 ≤ c0 ∧ c0 ≤ limit.val - 1)
    (hc1_b : 108 ≤ c1 ∧ c1 ≤ 235)
    (hc2_b : 44 ≤ c2 ∧ c2 ≤ 107)
    (hval_len : val.val.length = e.len.val) (hval_wire : wire val = entryBytes e values)
    (hdfv : df.val = min e.len.val (fi.val - 2))
    (hdsv : ds.val = min (e.len.val - df.val) (si.val - 2))
    (holv' : ol.val = e.len.val - df.val - ds.val)
    (cur : Array Usize 3#usize) (buf : Slice U8)
    (hblen : buf.val.length = out.val.length)
    (hc0' : (cur.val[0]'(by rw [cur.property]; simp)).val = c0 + allocOptCost e.len.val fi.val si.val)
    (hc1' : (cur.val[1]'(by rw [cur.property]; simp)).val = c1 + allocFileCost e.len.val fi.val si.val)
    (hc2' : (cur.val[2]'(by rw [cur.property]; simp)).val = c2)
    (hfit0 : c0 + allocOptCost e.len.val fi.val si.val ≤ limit.val - 1)
    (hfit1 : c1 + allocFileCost e.len.val fi.val si.val ≤ 235)
    (hbo : (buf.val.slice c0 (c0 + allocOptCost e.len.val fi.val si.val)).map ofW =
      (allocOptInsts (ofW e.code) (entryBytes e values) fi.val si.val).flatMap (fun p => tlvBytes p.1 p.2))
    (hbf : (buf.val.slice c1 (c1 + allocFileCost e.len.val fi.val si.val)).map ofW =
      (allocFileInsts (ofW e.code) (entryBytes e values) fi.val si.val).flatMap (fun p => tlvBytes p.1 p.2))
    (hpres_of : ∀ j (_ : j < out.val.length),
      ¬ (c0 ≤ j ∧ j < c0 + allocOptCost e.len.val fi.val si.val) →
      ¬ (c1 ≤ j ∧ j < c1 + allocFileCost e.len.val fi.val si.val) →
      buf.val[j]! = out.val[j]!) :
    let oc := allocOptCost e.len.val fi.val si.val
    let fc := allocFileCost e.len.val fi.val si.val
    let sc := allocSnameCost e.len.val fi.val si.val
    ∃ (r : core.result.Result Unit dhcp.EncodeError), ∃ cur' out',
      (if si >= 2#usize then do
          let i12 ← ds + 2#usize
          let i13 ← dhcp.FILE_AT - 1#usize
          let i14 ← Array.index_usize cur 2#usize
          let i15 ← i13 - i14
          if i12 > i15 then ok (core.result.Result.Err dhcp.EncodeError.NoRoom, cur, buf)
          else do
            let i10 ← ol + df
            let s2 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) val
              { start := i10, «end» := e.len }
            let (i16, out3) ← dhcp.write_tlv buf i14 e.code s2
            let cursors3 ← Array.update cur 2#usize i16
            ok (core.result.Result.Ok (), cursors3, out3)
       else ok (core.result.Result.Ok (), cur, buf)) = ok (r, cur', out') ∧
      out'.val.length = out.val.length ∧
      match r with
      | .Ok () =>
        c0 + oc ≤ limit.val - 1 ∧ c1 + fc ≤ 235 ∧ c2 + sc ≤ 107 ∧
        (cur'.val[0]'(by rw [cur'.property]; simp)).val = c0 + oc ∧
        (cur'.val[1]'(by rw [cur'.property]; simp)).val = c1 + fc ∧
        (cur'.val[2]'(by rw [cur'.property]; simp)).val = c2 + sc ∧
        (out'.val.slice c0 (c0 + oc)).map ofW =
          (allocOptInsts (ofW e.code) (entryBytes e values) fi.val si.val).flatMap (fun p => tlvBytes p.1 p.2) ∧
        (out'.val.slice c1 (c1 + fc)).map ofW =
          (allocFileInsts (ofW e.code) (entryBytes e values) fi.val si.val).flatMap (fun p => tlvBytes p.1 p.2) ∧
        (out'.val.slice c2 (c2 + sc)).map ofW =
          (allocSnameInsts (ofW e.code) (entryBytes e values) fi.val si.val).flatMap (fun p => tlvBytes p.1 p.2) ∧
        (∀ j (_ : j < out.val.length),
          ¬ (c0 ≤ j ∧ j < c0 + oc) → ¬ (c1 ≤ j ∧ j < c1 + fc) → ¬ (c2 ≤ j ∧ j < c2 + sc) →
          out'.val[j]! = out.val[j]!)
      | .Err _ => ¬ (c0 + oc ≤ limit.val - 1 ∧ c1 + fc ≤ 235 ∧ c2 + sc ≤ 107) := by
  intro oc fc sc
  have hfi_at : dhcp.FILE_AT.val = 108 := by simp [dhcp.FILE_AT]
  by_cases hsi2 : si >= 2#usize
  · have hsi_ge : 2 ≤ si.val := hsi2
    have hsc_eq : sc = ds.val + 2 := by
      simp only [sc, allocSnameCost, allocSplit, hsi_ge, ↓reduceIte, hdfv, hdsv]
    obtain ⟨i12, hi12, hi12v⟩ := Library.ok_of_spec (Usize.add_spec (x := ds) (y := 2#usize) (by have := usize_max_ge_2_32; scalar_tac))
    have hi12v' : i12.val = ds.val + 2 := by simpa using hi12v
    obtain ⟨i13, hi13, hi13v⟩ := Library.ok_of_spec (Usize.sub_spec (x := dhcp.FILE_AT) (y := 1#usize) (by rw [hfi_at]; decide))
    have hi13v' : i13.val = 107 := by have h1 := hi13v.1; change i13.val = dhcp.FILE_AT.val - 1 at h1; omega
    have hidx2 := array_idx cur 2#usize (by simp)
    set cur2 := cur.val[(2#usize).val]'(by rw [cur.property]; simp)
    have hcur2v : cur2.val = c2 := hc2'
    obtain ⟨i15, hi15, hi15v⟩ := Library.ok_of_spec (Usize.sub_spec (x := i13) (y := cur2) (by omega))
    have hi15v' : i15.val = 107 - c2 := by have h1 := hi15v.1; change i15.val = i13.val - cur2.val at h1; omega
    by_cases hgt : i12 > i15
    · have hfail : 107 < c2 + sc := by have : i15.val < i12.val := hgt; omega
      refine ⟨core.result.Result.Err dhcp.EncodeError.NoRoom, cur, buf,
        by simp only [hsi2, ↓reduceIte, hi12, bind_ok, hi13, hidx2, hi15, hgt],
        hblen, fun h => by omega⟩
    · have hfit2 : c2 + sc ≤ 107 := by have : ¬ i15.val < i12.val := hgt; omega
      obtain ⟨i10, hi10, hi10v⟩ := Library.ok_of_spec (Usize.add_spec (x := ol) (y := df) (by scalar_tac))
      have hi10v' : i10.val = ol.val + df.val := by simpa using hi10v
      obtain ⟨s2, hs2, hs2v⟩ := DhcpValues.range_index val i10 e.len (by omega) (by omega)
      have hs2_len : s2.val.length = ds.val := by
        rw [hs2v, DhcpValues.slice_length _ _ _ (by omega)]; omega
      obtain ⟨i16, out3, htlv, hi16v, hl3, hbytes3, hpres3⟩ :=
        write_tlv_spec buf cur2 e.code s2 (by omega) (by omega)
      obtain ⟨cur3, hcur3, hcur3v⟩ := array_update_ok cur 2#usize i16 (by simp)
      have hcur3v' : cur3.val = cur.val.set 2 i16 := hcur3v
      refine ⟨core.result.Result.Ok (), cur3, out3,
        by
          simp only [hsi2, ↓reduceIte, hi12, bind_ok, hi13, hidx2, hi15, hgt, hi10, hs2, htlv]
          exact (by rw [hcur3, bind_ok] :
            (do let cursors3 ← cur.update 2#usize i16; ok (core.result.Result.Ok (), cursors3, out3)) =
            ok (core.result.Result.Ok (), cur3, out3)),
        by omega, hfit0, hfit1, hfit2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [hcur3v', List.getElem_set_ne (by decide : (2 : Nat) ≠ 0)]; exact hc0'
      · simp only [hcur3v', List.getElem_set_ne (by decide : (2 : Nat) ≠ 1)]; exact hc1'
      · simp only [hcur3v', List.getElem_set_self]; omega
      · have hsame : out3.val.slice c0 (c0 + oc) = buf.val.slice c0 (c0 + oc) := by
          apply slice_eq_of_getElem _ _ c0 (c0 + oc) (by omega) (by omega)
          intro j hj1 hj2
          rw [← getElem!_pos out3.val j (by omega), ← getElem!_pos buf.val j (by omega)]
          exact hpres3 j (by omega) (Or.inr (by omega))
        rw [hsame]; exact hbo
      · have hsame : out3.val.slice c1 (c1 + fc) = buf.val.slice c1 (c1 + fc) := by
          apply slice_eq_of_getElem _ _ c1 (c1 + fc) (by omega) (by omega)
          intro j hj1 hj2
          rw [← getElem!_pos out3.val j (by omega), ← getElem!_pos buf.val j (by omega)]
          exact hpres3 j (by omega) (Or.inr (by omega))
        rw [hsame]; exact hbf
      · have hs2_wire : wire s2 = (entryBytes e values).drop (ol.val + df.val) := by
          rw [← hval_wire, wire, wire, hs2v, List.slice, List.map_take, List.map_drop, hi10v']
          have htk : ((val.val.map ofW).drop (ol.val + df.val)).take (e.len.val - (ol.val + df.val)) =
              (val.val.map ofW).drop (ol.val + df.val) := List.take_of_length_le (by simp; omega)
          rw [htk]
        have hslice_eq : out3.val.slice c2 (c2 + sc) = out3.val.slice cur2.val i16.val := by
          congr 1 <;> omega
        rw [hslice_eq, hbytes3, hs2_wire]
        simp only [allocSnameInsts, allocSplit, hsi_ge, ↓reduceIte, List.flatMap_singleton,
          ← hval_wire, wire_length, hval_len, hdfv, hdsv, holv']
      · intro j hj hn0 hn1 hn2
        rw [hpres3 j (by omega) (by omega), hpres_of j hj hn0 hn1]
  · have hsi_lt : ¬ (2 ≤ si.val) := hsi2
    have hsc0 : sc = 0 := by simp [sc, allocSnameCost, hsi_lt]
    refine ⟨core.result.Result.Ok (), cur, buf, by simp [hsi2], hblen, hfit0, hfit1, by omega, hc0', hc1', by omega,
      hbo, hbf, ?_, fun j hj hn0 hn1 _ => hpres_of j hj hn0 hn1⟩
    simp [hsc0, List.slice, allocSnameInsts, hsi_lt]

private theorem emit_one_allocated_fs (e : dhcp.OptionEntry) (values out val : Slice U8)
    (fi si df ds ol : Usize) (limit : Usize) (c0 c1 c2 : Nat)
    (helen : e.len.val ≤ 65507) (hfi : fi.val ≤ 255) (hsi : si.val ≤ 255)
    (hlim : 240 ≤ limit.val ∧ limit.val ≤ out.val.length)
    (hc0_b : 240 ≤ c0 ∧ c0 ≤ limit.val - 1)
    (hc1_b : 108 ≤ c1 ∧ c1 ≤ 235)
    (hc2_b : 44 ≤ c2 ∧ c2 ≤ 107)
    (hval_len : val.val.length = e.len.val) (hval_wire : wire val = entryBytes e values)
    (hdfv : df.val = min e.len.val (fi.val - 2))
    (hdsv : ds.val = min (e.len.val - df.val) (si.val - 2))
    (holv' : ol.val = e.len.val - df.val - ds.val)
    (cur : Array Usize 3#usize) (buf : Slice U8)
    (hblen : buf.val.length = out.val.length)
    (hc0' : (cur.val[0]'(by rw [cur.property]; simp)).val = c0 + allocOptCost e.len.val fi.val si.val)
    (hc1' : (cur.val[1]'(by rw [cur.property]; simp)).val = c1)
    (hc2' : (cur.val[2]'(by rw [cur.property]; simp)).val = c2)
    (hfit0 : c0 + allocOptCost e.len.val fi.val si.val ≤ limit.val - 1)
    (hbo : (buf.val.slice c0 (c0 + allocOptCost e.len.val fi.val si.val)).map ofW =
      (allocOptInsts (ofW e.code) (entryBytes e values) fi.val si.val).flatMap (fun p => tlvBytes p.1 p.2))
    (hpres_o : ∀ j (_ : j < out.val.length),
      ¬ (c0 ≤ j ∧ j < c0 + allocOptCost e.len.val fi.val si.val) → buf.val[j]! = out.val[j]!) :
    let oc := allocOptCost e.len.val fi.val si.val
    let fc := allocFileCost e.len.val fi.val si.val
    let sc := allocSnameCost e.len.val fi.val si.val
    ∃ (r : core.result.Result Unit dhcp.EncodeError), ∃ cur' out',
      (if fi >= 2#usize then do
          let i6 ← df + 2#usize
          let i7 ← dhcp.OPTIONS_AT - 1#usize
          let i8 ← Array.index_usize cur 1#usize
          let i9 ← i7 - i8
          if i6 > i9 then ok (core.result.Result.Err dhcp.EncodeError.NoRoom, cur, buf)
          else do
            let i10 ← ol + df
            let s1 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) val
              { start := ol, «end» := i10 }
            let (i11, out2) ← dhcp.write_tlv buf i8 e.code s1
            let (_, back1) ← Array.index_mut_usize cur 1#usize
            let cur2 := back1 i11
            if si >= 2#usize then do
              let i12 ← ds + 2#usize
              let i13 ← dhcp.FILE_AT - 1#usize
              let i14 ← Array.index_usize cur2 2#usize
              let i15 ← i13 - i14
              if i12 > i15 then ok (core.result.Result.Err dhcp.EncodeError.NoRoom, cur2, out2)
              else do
                let s2 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) val
                  { start := i10, «end» := e.len }
                let (i16, out3) ← dhcp.write_tlv out2 i14 e.code s2
                let cursors3 ← Array.update cur2 2#usize i16
                ok (core.result.Result.Ok (), cursors3, out3)
            else ok (core.result.Result.Ok (), cur2, out2)
       else
         if si >= 2#usize then do
           let i6 ← ds + 2#usize
           let i7 ← dhcp.FILE_AT - 1#usize
           let i8 ← Array.index_usize cur 2#usize
           let i9 ← i7 - i8
           if i6 > i9 then ok (core.result.Result.Err dhcp.EncodeError.NoRoom, cur, buf)
           else do
             let i10 ← ol + df
             let s1 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) val
               { start := i10, «end» := e.len }
             let (i11, out2) ← dhcp.write_tlv buf i8 e.code s1
             let cursors2 ← Array.update cur 2#usize i11
             ok (core.result.Result.Ok (), cursors2, out2)
         else ok (core.result.Result.Ok (), cur, buf)) = ok (r, cur', out') ∧
      out'.val.length = out.val.length ∧
      match r with
      | .Ok () =>
        c0 + oc ≤ limit.val - 1 ∧ c1 + fc ≤ 235 ∧ c2 + sc ≤ 107 ∧
        (cur'.val[0]'(by rw [cur'.property]; simp)).val = c0 + oc ∧
        (cur'.val[1]'(by rw [cur'.property]; simp)).val = c1 + fc ∧
        (cur'.val[2]'(by rw [cur'.property]; simp)).val = c2 + sc ∧
        (out'.val.slice c0 (c0 + oc)).map ofW =
          (allocOptInsts (ofW e.code) (entryBytes e values) fi.val si.val).flatMap (fun p => tlvBytes p.1 p.2) ∧
        (out'.val.slice c1 (c1 + fc)).map ofW =
          (allocFileInsts (ofW e.code) (entryBytes e values) fi.val si.val).flatMap (fun p => tlvBytes p.1 p.2) ∧
        (out'.val.slice c2 (c2 + sc)).map ofW =
          (allocSnameInsts (ofW e.code) (entryBytes e values) fi.val si.val).flatMap (fun p => tlvBytes p.1 p.2) ∧
        (∀ j (_ : j < out.val.length),
          ¬ (c0 ≤ j ∧ j < c0 + oc) → ¬ (c1 ≤ j ∧ j < c1 + fc) → ¬ (c2 ≤ j ∧ j < c2 + sc) →
          out'.val[j]! = out.val[j]!)
      | .Err _ => ¬ (c0 + oc ≤ limit.val - 1 ∧ c1 + fc ≤ 235 ∧ c2 + sc ≤ 107) := by
  intro oc fc sc
  have hop_at : dhcp.OPTIONS_AT.val = 236 := by simp [dhcp.OPTIONS_AT]
  by_cases hfi2 : fi >= 2#usize
  · have hfi_ge : 2 ≤ fi.val := hfi2
    have hfc_eq : fc = df.val + 2 := by
      simp only [fc, allocFileCost, allocSplit, hfi_ge, ↓reduceIte, hdfv]
    obtain ⟨i6, hi6, hi6v⟩ := Library.ok_of_spec (Usize.add_spec (x := df) (y := 2#usize) (by have := usize_max_ge_2_32; scalar_tac))
    have hi6v' : i6.val = df.val + 2 := by simpa using hi6v
    obtain ⟨i7, hi7, hi7v⟩ := Library.ok_of_spec (Usize.sub_spec (x := dhcp.OPTIONS_AT) (y := 1#usize) (by rw [hop_at]; decide))
    have hi7v' : i7.val = 235 := by have h1 := hi7v.1; change i7.val = dhcp.OPTIONS_AT.val - 1 at h1; omega
    have hidx1 := array_idx cur 1#usize (by simp)
    set cur1 := cur.val[(1#usize).val]'(by rw [cur.property]; simp)
    have hcur1v : cur1.val = c1 := hc1'
    obtain ⟨i9, hi9, hi9v⟩ := Library.ok_of_spec (Usize.sub_spec (x := i7) (y := cur1) (by omega))
    have hi9v' : i9.val = 235 - c1 := by have h1 := hi9v.1; change i9.val = i7.val - cur1.val at h1; omega
    by_cases hgt : i6 > i9
    · have hfail : 235 < c1 + fc := by have : i9.val < i6.val := hgt; omega
      refine ⟨core.result.Result.Err dhcp.EncodeError.NoRoom, cur, buf,
        by simp only [hfi2, ↓reduceIte, hi6, bind_ok, hi7, hidx1, hi9, hgt],
        hblen, fun h => by omega⟩
    · have hfit1 : c1 + fc ≤ 235 := by have : ¬ i9.val < i6.val := hgt; omega
      obtain ⟨i10, hi10, hi10v⟩ := Library.ok_of_spec (Usize.add_spec (x := ol) (y := df) (by scalar_tac))
      have hi10v' : i10.val = ol.val + df.val := by simpa using hi10v
      obtain ⟨s1, hs1, hs1v⟩ := DhcpValues.range_index val ol i10 (by omega) (by omega)
      have hs1_len : s1.val.length = df.val := by
        rw [hs1v, DhcpValues.slice_length _ _ _ (by omega)]; omega
      obtain ⟨i11, out2, htlv, hi11v, hl2, hbytes2, hpres2⟩ :=
        write_tlv_spec buf cur1 e.code s1 (by omega) (by omega)
      obtain ⟨_, back1, hmut1, -, hback1⟩ := array_index_mut_ok cur 1#usize (by simp)
      set cur2 := back1 i11
      have hcur2v : cur2.val = cur.val.set 1 i11 := hback1 i11
      have hcur2_0 : (cur2.val[0]'(by rw [cur2.property]; simp)).val = c0 + oc := by
        simp only [hcur2v, List.getElem_set_ne (by decide : (1 : Nat) ≠ 0)]; exact hc0'
      have hcur2_1 : (cur2.val[1]'(by rw [cur2.property]; simp)).val = c1 + fc := by
        simp only [hcur2v, List.getElem_set_self]; omega
      have hcur2_2 : (cur2.val[2]'(by rw [cur2.property]; simp)).val = c2 := by
        simp only [hcur2v, List.getElem_set_ne (by decide : (1 : Nat) ≠ 2)]; exact hc2'
      have hbo2 : (out2.val.slice c0 (c0 + oc)).map ofW =
          (allocOptInsts (ofW e.code) (entryBytes e values) fi.val si.val).flatMap (fun p => tlvBytes p.1 p.2) := by
        have hsame : out2.val.slice c0 (c0 + oc) = buf.val.slice c0 (c0 + oc) := by
          apply slice_eq_of_getElem _ _ c0 (c0 + oc) (by omega) (by omega)
          intro j hj1 hj2
          rw [← getElem!_pos out2.val j (by omega), ← getElem!_pos buf.val j (by omega)]
          exact hpres2 j (by omega) (Or.inr (by omega))
        rw [hsame]; exact hbo
      have hbf2 : (out2.val.slice c1 (c1 + fc)).map ofW =
          (allocFileInsts (ofW e.code) (entryBytes e values) fi.val si.val).flatMap (fun p => tlvBytes p.1 p.2) := by
        have hs1_wire : wire s1 = ((entryBytes e values).drop ol.val).take df.val := by
          rw [← hval_wire, wire, wire, hs1v, List.slice, List.map_take, List.map_drop, hi10v']
          have : ol.val + df.val - ol.val = df.val := by omega
          rw [this]
        have hslice_eq : out2.val.slice c1 (c1 + fc) = out2.val.slice cur1.val i11.val := by
          congr 1 <;> omega
        rw [hslice_eq, hbytes2, hs1_wire]
        simp only [allocFileInsts, allocSplit, hfi_ge, ↓reduceIte, List.flatMap_singleton,
          ← hval_wire, wire_length, hval_len, hdfv, hdsv, holv']
      have hpres_of : ∀ j (_ : j < out.val.length),
          ¬ (c0 ≤ j ∧ j < c0 + oc) → ¬ (c1 ≤ j ∧ j < c1 + fc) →
          out2.val[j]! = out.val[j]! := by
        intro j hj hn0 hn1
        rw [hpres2 j (by omega) (by omega), hpres_o j hj hn0]
      obtain ⟨r, cur3, out3, hs_ev, hl3, hs_post⟩ :=
        emit_one_allocated_sname e values out val fi si df ds ol limit c0 c1 c2
          helen hfi hsi hlim hc0_b hc1_b hc2_b hval_len hval_wire hdfv hdsv holv'
          cur2 out2 (by omega) hcur2_0 hcur2_1 hcur2_2 hfit0 hfit1 hbo2 hbf2 hpres_of
      refine ⟨r, cur3, out3, ?_, hl3, hs_post⟩
      simp only [hfi2, ↓reduceIte, hi6, bind_ok, hi7, hidx1, hi9, hgt, hi10, hs1, htlv, hmut1]
      have hsi_ev' : (if si >= 2#usize then do
            let i12 ← ds + 2#usize
            let i13 ← dhcp.FILE_AT - 1#usize
            let i14 ← Array.index_usize cur2 2#usize
            let i15 ← i13 - i14
            if i12 > i15 then ok (core.result.Result.Err dhcp.EncodeError.NoRoom, cur2, out2)
            else do
              let s2 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) val
                { start := i10, «end» := e.len }
              let (i16, out3) ← dhcp.write_tlv out2 i14 e.code s2
              let cursors3 ← Array.update cur2 2#usize i16
              ok (core.result.Result.Ok (), cursors3, out3)
          else ok (core.result.Result.Ok (), cur2, out2)) = ok (r, cur3, out3) := by
        by_cases hsi2 : si >= 2#usize
        · simp only [hsi2, ↓reduceIte, hi10, bind_ok] at hs_ev ⊢; exact hs_ev
        · simp only [hsi2, ↓reduceIte] at hs_ev ⊢; exact hs_ev
      dsimp only [cur2] at hsi_ev'
      exact hsi_ev'
  · have hfi_lt : ¬ (2 ≤ fi.val) := hfi2
    have hfc0 : fc = 0 := by simp [fc, allocFileCost, hfi_lt]
    have hbf0 : (buf.val.slice c1 (c1 + fc)).map ofW =
        (allocFileInsts (ofW e.code) (entryBytes e values) fi.val si.val).flatMap (fun p => tlvBytes p.1 p.2) := by
      simp [hfc0, List.slice, allocFileInsts, hfi_lt]
    obtain ⟨r, cur3, out3, hs_ev, hl3, hs_post⟩ :=
      emit_one_allocated_sname e values out val fi si df ds ol limit c0 c1 c2
        helen hfi hsi hlim hc0_b hc1_b hc2_b hval_len hval_wire hdfv hdsv holv'
        cur buf hblen hc0' (by omega) hc2' hfit0 (by omega) hbo hbf0 (fun j hj hn0 _ => hpres_o j hj hn0)
    refine ⟨r, cur3, out3, ?_, hl3, hs_post⟩
    simp only [hfi2, ↓reduceIte]
    exact hs_ev

theorem emit_one_allocated_spec (e : dhcp.OptionEntry) (values out : Slice U8)
    (fi si : Usize) (cursors : Array Usize 3#usize) (limit : Usize)
    (hbounds : e.start.val + e.len.val ≤ values.val.length)
    (helen : e.len.val ≤ 65507)
    (hfi : fi.val ≤ 255) (hsi : si.val ≤ 255)
    (hlim : 240 ≤ limit.val ∧ limit.val ≤ out.val.length)
    (hc0 : 240 ≤ (cursors.val[0]'(by rw [cursors.property]; simp)).val ∧
      (cursors.val[0]'(by rw [cursors.property]; simp)).val ≤ limit.val - 1)
    (hc1 : 108 ≤ (cursors.val[1]'(by rw [cursors.property]; simp)).val ∧
      (cursors.val[1]'(by rw [cursors.property]; simp)).val ≤ 235)
    (hc2 : 44 ≤ (cursors.val[2]'(by rw [cursors.property]; simp)).val ∧
      (cursors.val[2]'(by rw [cursors.property]; simp)).val ≤ 107) :
    let c0 := (cursors.val[0]'(by rw [cursors.property]; simp)).val
    let c1 := (cursors.val[1]'(by rw [cursors.property]; simp)).val
    let c2 := (cursors.val[2]'(by rw [cursors.property]; simp)).val
    let oc := allocOptCost e.len.val fi.val si.val
    let fc := allocFileCost e.len.val fi.val si.val
    let sc := allocSnameCost e.len.val fi.val si.val
    ∃ r cursors' out',
      dhcp.emit_one_allocated e values fi si cursors limit out = ok (r, cursors', out') ∧
      out'.val.length = out.val.length ∧
      match r with
      | .Ok () =>
        c0 + oc ≤ limit.val - 1 ∧ c1 + fc ≤ 235 ∧ c2 + sc ≤ 107 ∧
        (cursors'.val[0]'(by rw [cursors'.property]; simp)).val = c0 + oc ∧
        (cursors'.val[1]'(by rw [cursors'.property]; simp)).val = c1 + fc ∧
        (cursors'.val[2]'(by rw [cursors'.property]; simp)).val = c2 + sc ∧
        (out'.val.slice c0 (c0 + oc)).map ofW =
          (allocOptInsts (ofW e.code) (entryBytes e values) fi.val si.val).flatMap (fun p => tlvBytes p.1 p.2) ∧
        (out'.val.slice c1 (c1 + fc)).map ofW =
          (allocFileInsts (ofW e.code) (entryBytes e values) fi.val si.val).flatMap (fun p => tlvBytes p.1 p.2) ∧
        (out'.val.slice c2 (c2 + sc)).map ofW =
          (allocSnameInsts (ofW e.code) (entryBytes e values) fi.val si.val).flatMap (fun p => tlvBytes p.1 p.2) ∧
        (∀ j (_ : j < out.val.length),
          ¬ (c0 ≤ j ∧ j < c0 + oc) → ¬ (c1 ≤ j ∧ j < c1 + fc) → ¬ (c2 ≤ j ∧ j < c2 + sc) →
          out'.val[j]! = out.val[j]!)
      | .Err _ => ¬ (c0 + oc ≤ limit.val - 1 ∧ c1 + fc ≤ 235 ∧ c2 + sc ≤ 107) := by
  intro c0 c1 c2 oc fc sc
  unfold dhcp.emit_one_allocated
  obtain ⟨endp, hendp, hendpv⟩ := Library.ok_of_spec (Usize.add_spec (x := e.start) (y := e.len) (by scalar_tac))
  have hendpv' : endp.val = e.start.val + e.len.val := by simpa using hendpv
  obtain ⟨val, hval, hvalv⟩ := DhcpValues.range_index values e.start endp (by omega) (by omega)
  have hval_len : val.val.length = e.len.val := by
    rw [hvalv, DhcpValues.slice_length _ _ _ (by omega)]; omega
  have hval_wire : wire val = entryBytes e values := by simp [wire, entryBytes, hvalv, hendpv']
  obtain ⟨fcap, hfcap, hfcapv⟩ := area_cap_spec fi
  obtain ⟨scap, hscap, hscapv⟩ := area_cap_spec si
  set df : Usize := if e.len < fcap then e.len else fcap
  have hdf_eval : (if e.len < fcap then ok e.len else ok fcap) = ok df := by
    by_cases h : e.len < fcap <;> simp [df, h]
  have hdfv : df.val = min e.len.val (fi.val - 2) := by
    by_cases h : e.len < fcap
    · have h1 : e.len.val < fcap.val := h; simp [df, h]; omega
    · have h1 : ¬ e.len.val < fcap.val := h; simp [df, h]; omega
  obtain ⟨rem1, hrem1, hrem1v⟩ := Library.ok_of_spec (Usize.sub_spec (x := e.len) (y := df) (by omega))
  have hrem1v' : rem1.val = e.len.val - df.val := by
    have h1 := hrem1v.1; change rem1.val = e.len.val - df.val at h1; exact h1
  set ds : Usize := if rem1 < scap then rem1 else scap
  have hds_eval : (if rem1 < scap then ok rem1 else ok scap) = ok ds := by
    by_cases h : rem1 < scap <;> simp [ds, h]
  have hdsv : ds.val = min (e.len.val - df.val) (si.val - 2) := by
    by_cases h : rem1 < scap
    · have h1 : rem1.val < scap.val := h; simp [ds, h]; omega
    · have h1 : ¬ rem1.val < scap.val := h; simp [ds, h]; omega
  obtain ⟨ol, hol, holv⟩ := Library.ok_of_spec (Usize.sub_spec (x := rem1) (y := ds) (by omega))
  have holv' : ol.val = e.len.val - df.val - ds.val := by
    have h1 := holv.1; change ol.val = rem1.val - ds.val at h1; omega
  rw [hendp, bind_ok, hval, bind_ok, hfcap, bind_ok, hscap, bind_ok, hdf_eval, bind_ok,
    hrem1, bind_ok, hds_eval, bind_ok, hol, bind_ok]
  have hstep_fs := emit_one_allocated_fs e values out val fi si df ds ol limit c0 c1 c2
    helen hfi hsi hlim hc0 hc1 hc2 hval_len hval_wire hdfv hdsv holv'
  -- Now handle options area branch
  have hcond_eq : ((ol > 0#usize) || (((e.len = 0#usize) && (fi < 2#usize)) && (si < 2#usize))) =
      decide (0 < ol.val ∨ (e.len.val = 0 ∧ fi.val < 2 ∧ si.val < 2)) := by
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, usize_eq_iff]
    constructor
    · rintro (h | ⟨⟨h1, h2⟩, h3⟩)
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2, h3⟩
    · rintro (h | ⟨h1, h2, h3⟩)
      · exact Or.inl h
      · exact Or.inr ⟨⟨h1, h2⟩, h3⟩
  rw [hcond_eq]
  by_cases ho : 0 < ol.val ∨ (e.len.val = 0 ∧ fi.val < 2 ∧ si.val < 2)
  · have ho' : 0 < e.len.val - df.val - ds.val ∨ (e.len.val = 0 ∧ fi.val < 2 ∧ si.val < 2) := by
      rwa [holv'] at ho
    have hoc_eq : oc = minTlvCost ol.val := by
      simp only [oc, allocOptCost, allocSplit, holv', ← hdfv, ← hdsv, ho', ↓reduceIte]
    simp only [ho, decide_true, ↓reduceIte]
    obtain ⟨need, hneed, hneedv⟩ := min_tlv_cost_spec ol (by have := usize_max_ge_2_32; unfold minTlvCost; split <;> omega)
    obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (Usize.sub_spec (x := limit) (y := 1#usize) (by change 1 ≤ limit.val; omega))
    have hi2v' : i2.val = limit.val - 1 := by have h1 := hi2v.1; change i2.val = limit.val - 1 at h1; exact h1
    have hidx0 := array_idx cursors 0#usize (by simp)
    set cur0 := cursors.val[(0#usize).val]'(by rw [cursors.property]; simp)
    have hcur0v : cur0.val = c0 := rfl
    obtain ⟨i4, hi4, hi4v⟩ := Library.ok_of_spec (Usize.sub_spec (x := i2) (y := cur0) (by omega))
    have hi4v' : i4.val = limit.val - 1 - c0 := by have h1 := hi4v.1; change i4.val = i2.val - cur0.val at h1; omega
    dsimp only [cur0] at hi4
    rw [hneed, bind_ok, hi2, bind_ok, hidx0, bind_ok, hi4, bind_ok]
    by_cases hgt : need > i4
    · have hfail : limit.val - 1 < c0 + oc := by have : i4.val < need.val := hgt; omega
      simp only [hgt, ↓reduceIte]
      exact ⟨_, cursors, out, rfl, rfl, fun h => by omega⟩
    · have hfit0 : c0 + oc ≤ limit.val - 1 := by have : ¬ i4.val < need.val := hgt; omega
      simp only [hgt, ↓reduceIte]
      obtain ⟨s, hs, hsv⟩ := range_to_index val ol (by omega)
      have hs_len : s.val.length = ol.val := by rw [hsv, List.length_take, Nat.min_eq_left (by omega)]
      obtain ⟨i5, out1, hwc, hi5v, hl1, hbytes1, hpres1⟩ :=
        write_chunks_spec out cur0 e.code s (by rw [hs_len]; omega)
      rw [hcur0v, hs_len] at hi5v
      rw [hcur0v] at hbytes1 hpres1
      obtain ⟨_, back0, hmut0, -, hback0⟩ := array_index_mut_ok cursors 0#usize (by simp)
      set cursors1 := back0 i5
      have hcur1v : cursors1.val = cursors.val.set 0 i5 := hback0 i5
      have hc1_0 : (cursors1.val[0]'(by rw [cursors1.property]; simp)).val = c0 + oc := by
        simp only [hcur1v, List.getElem_set_self]; omega
      have hc1_1 : (cursors1.val[1]'(by rw [cursors1.property]; simp)).val = c1 := by
        simp only [hcur1v, List.getElem_set_ne (by decide : (0 : Nat) ≠ 1)]; rfl
      have hc1_2 : (cursors1.val[2]'(by rw [cursors1.property]; simp)).val = c2 := by
        simp only [hcur1v, List.getElem_set_ne (by decide : (0 : Nat) ≠ 2)]; rfl
      have hbo1 : (out1.val.slice c0 (c0 + oc)).map ofW =
          (allocOptInsts (ofW e.code) (entryBytes e values) fi.val si.val).flatMap (fun p => tlvBytes p.1 p.2) := by
        have hs_wire : wire s = (entryBytes e values).take ol.val := by
          rw [← hval_wire, wire, wire, hsv, List.map_take]
        have hslice_eq : out1.val.slice c0 (c0 + oc) = out1.val.slice c0 i5.val := by
          congr 1; omega
        rw [hslice_eq, hbytes1, hs_wire]
        simp only [allocOptInsts, allocSplit, ← hval_wire, wire_length, hval_len, holv', ← hdfv, ← hdsv,
          ho', ↓reduceIte, chunksBytes]
      have hpres_o : ∀ j (_ : j < out.val.length), ¬ (c0 ≤ j ∧ j < c0 + oc) → out1.val[j]! = out.val[j]! := by
        intro j hj hn0; exact hpres1 j hj (by omega)
      obtain ⟨r, cur', out', hfs_ev, hl', hfs_post⟩ :=
        hstep_fs cursors1 out1 hl1 hc1_0 hc1_1 hc1_2 hfit0 hbo1 hpres_o
      rw [hs, bind_ok]
      simp only [hwc, bind_ok, hmut0]
      refine ⟨r, cur', out', ?_, hl', hfs_post⟩
      dsimp only [cursors1] at hfs_ev
      exact hfs_ev
  · have ho' : ¬ (0 < e.len.val - df.val - ds.val ∨ (e.len.val = 0 ∧ fi.val < 2 ∧ si.val < 2)) := by
      rwa [holv'] at ho
    have hoc0 : oc = 0 := by simp only [oc, allocOptCost, allocSplit, ← hdfv, ← hdsv, ho', ↓reduceIte]
    simp only [ho, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hbo0 : (out.val.slice c0 (c0 + oc)).map ofW =
        (allocOptInsts (ofW e.code) (entryBytes e values) fi.val si.val).flatMap (fun p => tlvBytes p.1 p.2) := by
      simp only [hoc0, Nat.add_zero, List.slice, Nat.sub_self, List.take_zero, List.map_nil,
        allocOptInsts, allocSplit, ← hval_wire, wire_length, hval_len, ← hdfv, ← hdsv, ho', ↓reduceIte,
        List.flatMap_nil]
    exact hstep_fs cursors out rfl (by omega) rfl rfl (by omega) hbo0 (fun _ _ _ => rfl)

/-- Aggregated per-area instances emitted by `emit_allocated_loop` from index `start`. -/
def allocatedAreas (options : Slice dhcp.OptionEntry) (values : Slice U8)
    (af as_ : Array U8 256#usize) (start : Nat) :
    List (UInt8 × Dhcp.Bytes) × List (UInt8 × Dhcp.Bytes) × List (UInt8 × Dhcp.Bytes) :=
  (List.range (options.val.length - start)).foldl (fun acc d =>
    let idx := start + d
    if h : idx < options.val.length then
      let e := options.val[idx]'h
      if e.code != 52#u8 then
        let fi := (af.val.getD idx 0#u8).val
        let si := (as_.val.getD idx 0#u8).val
        (acc.1 ++ allocOptInsts (ofW e.code) (entryBytes e values) fi si,
         acc.2.1 ++ allocFileInsts (ofW e.code) (entryBytes e values) fi si,
         acc.2.2 ++ allocSnameInsts (ofW e.code) (entryBytes e values) fi si)
      else acc
    else acc) ([], [], [])

/-- Aggregated per-area wire costs for `emit_allocated_loop` from index `start`. -/
def allocatedCosts (options : Slice dhcp.OptionEntry)
    (af as_ : Array U8 256#usize) (start : Nat) : Nat × Nat × Nat :=
  (List.range (options.val.length - start)).foldl (fun acc d =>
    let idx := start + d
    if h : idx < options.val.length then
      let e := options.val[idx]'h
      if e.code != 52#u8 then
        let fi := (af.val.getD idx 0#u8).val
        let si := (as_.val.getD idx 0#u8).val
        (acc.1 + allocOptCost e.len.val fi si,
         acc.2.1 + allocFileCost e.len.val fi si,
         acc.2.2 + allocSnameCost e.len.val fi si)
      else acc
    else acc) (0, 0, 0)

theorem allocatedAreas_step (options : Slice dhcp.OptionEntry) (values : Slice U8)
    (af as_ : Array U8 256#usize) (i : Nat) (hi : i < options.val.length) :
    let e := options.val[i]'hi
    let rest := allocatedAreas options values af as_ (i + 1)
    allocatedAreas options values af as_ i =
      if e.code != 52#u8 then
        let fi := (af.val.getD i 0#u8).val
        let si := (as_.val.getD i 0#u8).val
        (allocOptInsts (ofW e.code) (entryBytes e values) fi si ++ rest.1,
         allocFileInsts (ofW e.code) (entryBytes e values) fi si ++ rest.2.1,
         allocSnameInsts (ofW e.code) (entryBytes e values) fi si ++ rest.2.2)
      else rest := by
  -- Foldl append homomorphism
  have hfold_shift : ∀ (n st : Nat) (init : List (UInt8 × Dhcp.Bytes) × List (UInt8 × Dhcp.Bytes) × List (UInt8 × Dhcp.Bytes)),
      (List.range n).foldl (fun acc d =>
        let idx := st + d
        if h : idx < options.val.length then
          let e := options.val[idx]'h
          if e.code != 52#u8 then
            let fi := (af.val.getD idx 0#u8).val
            let si := (as_.val.getD idx 0#u8).val
            (acc.1 ++ allocOptInsts (ofW e.code) (entryBytes e values) fi si,
             acc.2.1 ++ allocFileInsts (ofW e.code) (entryBytes e values) fi si,
             acc.2.2 ++ allocSnameInsts (ofW e.code) (entryBytes e values) fi si)
          else acc
        else acc) init =
      (init.1 ++ ((List.range n).foldl (fun acc d =>
        let idx := st + d
        if h : idx < options.val.length then
          let e := options.val[idx]'h
          if e.code != 52#u8 then
            let fi := (af.val.getD idx 0#u8).val
            let si := (as_.val.getD idx 0#u8).val
            (acc.1 ++ allocOptInsts (ofW e.code) (entryBytes e values) fi si,
             acc.2.1 ++ allocFileInsts (ofW e.code) (entryBytes e values) fi si,
             acc.2.2 ++ allocSnameInsts (ofW e.code) (entryBytes e values) fi si)
          else acc
        else acc) ([], [], [])).1,
       init.2.1 ++ ((List.range n).foldl (fun acc d =>
        let idx := st + d
        if h : idx < options.val.length then
          let e := options.val[idx]'h
          if e.code != 52#u8 then
            let fi := (af.val.getD idx 0#u8).val
            let si := (as_.val.getD idx 0#u8).val
            (acc.1 ++ allocOptInsts (ofW e.code) (entryBytes e values) fi si,
             acc.2.1 ++ allocFileInsts (ofW e.code) (entryBytes e values) fi si,
             acc.2.2 ++ allocSnameInsts (ofW e.code) (entryBytes e values) fi si)
          else acc
        else acc) ([], [], [])).2.1,
       init.2.2 ++ ((List.range n).foldl (fun acc d =>
        let idx := st + d
        if h : idx < options.val.length then
          let e := options.val[idx]'h
          if e.code != 52#u8 then
            let fi := (af.val.getD idx 0#u8).val
            let si := (as_.val.getD idx 0#u8).val
            (acc.1 ++ allocOptInsts (ofW e.code) (entryBytes e values) fi si,
             acc.2.1 ++ allocFileInsts (ofW e.code) (entryBytes e values) fi si,
             acc.2.2 ++ allocSnameInsts (ofW e.code) (entryBytes e values) fi si)
          else acc
        else acc) ([], [], [])).2.2) := by
    intro n
    induction n with
    | zero => intro st init; simp
    | succ m ih =>
      intro st init
      rw [List.range_succ, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_cons, List.foldl_nil, ih]
      by_cases hlt : st + m < options.val.length
      · simp only [hlt, ↓reduceDIte]
        by_cases h52 : (options.val[st + m]'hlt).code != 52#u8
        · simp [h52, List.append_assoc]
        · simp [h52]
      · simp [hlt]
  unfold allocatedAreas
  have hsub : options.val.length - i = (options.val.length - (i + 1)) + 1 := by omega
  rw [hsub, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
  simp only [Nat.add_zero, hi, ↓reduceDIte]
  have hshift_eq : (fun acc d =>
      if h : i + (d + 1) < options.val.length then
        let e := options.val[i + (d + 1)]'h
        if e.code != 52#u8 then
          let fi := (af.val.getD (i + (d + 1)) 0#u8).val
          let si := (as_.val.getD (i + (d + 1)) 0#u8).val
          (acc.1 ++ allocOptInsts (ofW e.code) (entryBytes e values) fi si,
           acc.2.1 ++ allocFileInsts (ofW e.code) (entryBytes e values) fi si,
           acc.2.2 ++ allocSnameInsts (ofW e.code) (entryBytes e values) fi si)
        else acc
      else acc) =
    (fun acc d =>
      if h : (i + 1) + d < options.val.length then
        let e := options.val[(i + 1) + d]'h
        if e.code != 52#u8 then
          let fi := (af.val.getD ((i + 1) + d) 0#u8).val
          let si := (as_.val.getD ((i + 1) + d) 0#u8).val
          (acc.1 ++ allocOptInsts (ofW e.code) (entryBytes e values) fi si,
           acc.2.1 ++ allocFileInsts (ofW e.code) (entryBytes e values) fi si,
           acc.2.2 ++ allocSnameInsts (ofW e.code) (entryBytes e values) fi si)
        else acc
      else acc) := by
    funext acc d
    have : i + (d + 1) = (i + 1) + d := by omega
    simp only [this]
  rw [hshift_eq]
  split
  · rw [hfold_shift]; simp
  · rfl

private theorem allocatedCosts_step (options : Slice dhcp.OptionEntry)
    (af as_ : Array U8 256#usize) (i : Nat) (hi : i < options.val.length) :
    let e := options.val[i]'hi
    let rest := allocatedCosts options af as_ (i + 1)
    allocatedCosts options af as_ i =
      if e.code != 52#u8 then
        let fi := (af.val.getD i 0#u8).val
        let si := (as_.val.getD i 0#u8).val
        (allocOptCost e.len.val fi si + rest.1,
         allocFileCost e.len.val fi si + rest.2.1,
         allocSnameCost e.len.val fi si + rest.2.2)
      else rest := by
  have hfold_shift : ∀ (n st : Nat) (init : Nat × Nat × Nat),
      (List.range n).foldl (fun acc d =>
        let idx := st + d
        if h : idx < options.val.length then
          let e := options.val[idx]'h
          if e.code != 52#u8 then
            let fi := (af.val.getD idx 0#u8).val
            let si := (as_.val.getD idx 0#u8).val
            (acc.1 + allocOptCost e.len.val fi si,
             acc.2.1 + allocFileCost e.len.val fi si,
             acc.2.2 + allocSnameCost e.len.val fi si)
          else acc
        else acc) init =
      (init.1 + ((List.range n).foldl (fun acc d =>
        let idx := st + d
        if h : idx < options.val.length then
          let e := options.val[idx]'h
          if e.code != 52#u8 then
            let fi := (af.val.getD idx 0#u8).val
            let si := (as_.val.getD idx 0#u8).val
            (acc.1 + allocOptCost e.len.val fi si,
             acc.2.1 + allocFileCost e.len.val fi si,
             acc.2.2 + allocSnameCost e.len.val fi si)
          else acc
        else acc) (0, 0, 0)).1,
       init.2.1 + ((List.range n).foldl (fun acc d =>
        let idx := st + d
        if h : idx < options.val.length then
          let e := options.val[idx]'h
          if e.code != 52#u8 then
            let fi := (af.val.getD idx 0#u8).val
            let si := (as_.val.getD idx 0#u8).val
            (acc.1 + allocOptCost e.len.val fi si,
             acc.2.1 + allocFileCost e.len.val fi si,
             acc.2.2 + allocSnameCost e.len.val fi si)
          else acc
        else acc) (0, 0, 0)).2.1,
       init.2.2 + ((List.range n).foldl (fun acc d =>
        let idx := st + d
        if h : idx < options.val.length then
          let e := options.val[idx]'h
          if e.code != 52#u8 then
            let fi := (af.val.getD idx 0#u8).val
            let si := (as_.val.getD idx 0#u8).val
            (acc.1 + allocOptCost e.len.val fi si,
             acc.2.1 + allocFileCost e.len.val fi si,
             acc.2.2 + allocSnameCost e.len.val fi si)
          else acc
        else acc) (0, 0, 0)).2.2) := by
    intro n
    induction n with
    | zero => intro st init; simp
    | succ m ih =>
      intro st init
      rw [List.range_succ, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_cons, List.foldl_nil, ih]
      by_cases hlt : st + m < options.val.length
      · simp only [hlt, ↓reduceDIte]
        by_cases h52 : (options.val[st + m]'hlt).code != 52#u8
        · simp [h52, Nat.add_assoc]
        · simp [h52]
      · simp [hlt]
  unfold allocatedCosts
  have hsub : options.val.length - i = (options.val.length - (i + 1)) + 1 := by omega
  rw [hsub, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
  simp only [Nat.add_zero, hi, ↓reduceDIte]
  have hshift_eq : (fun acc d =>
      if h : i + (d + 1) < options.val.length then
        let e := options.val[i + (d + 1)]'h
        if e.code != 52#u8 then
          let fi := (af.val.getD (i + (d + 1)) 0#u8).val
          let si := (as_.val.getD (i + (d + 1)) 0#u8).val
          (acc.1 + allocOptCost e.len.val fi si,
           acc.2.1 + allocFileCost e.len.val fi si,
           acc.2.2 + allocSnameCost e.len.val fi si)
        else acc
      else acc) =
    (fun acc d =>
      if h : (i + 1) + d < options.val.length then
        let e := options.val[(i + 1) + d]'h
        if e.code != 52#u8 then
          let fi := (af.val.getD ((i + 1) + d) 0#u8).val
          let si := (as_.val.getD ((i + 1) + d) 0#u8).val
          (acc.1 + allocOptCost e.len.val fi si,
           acc.2.1 + allocFileCost e.len.val fi si,
           acc.2.2 + allocSnameCost e.len.val fi si)
        else acc
      else acc) := by
    funext acc d
    have : i + (d + 1) = (i + 1) + d := by omega
    simp only [this]
  rw [hshift_eq]
  split
  · rw [hfold_shift]; simp
  · rfl

theorem collect_allocatedAreas (options : Slice dhcp.OptionEntry) (values : Slice U8)
    (af as_ : Array U8 256#usize) (hnodup : (options.val.map (·.code)).Nodup) :
    ∀ k i, options.val.length - i = k → i ≤ options.val.length →
      ∀ c : UInt8, c ≠ 52 →
        let areas := allocatedAreas options values af as_ i
        Dhcp.collect (areas.1 ++ areas.2.1 ++ areas.2.2) c =
          ((options.val.drop i).find? (fun e => ofW e.code == c)).map (fun e => entryBytes e values) := by
  intro k
  induction k with
  | zero =>
    intro i hk hi c _
    have hieq : i = options.val.length := by omega
    subst hieq
    simp [allocatedAreas]
  | succ k ih =>
    intro i hk hi c hc52
    have hlt : i < options.val.length := by omega
    rw [allocatedAreas_step options values af as_ i hlt, List.drop_eq_getElem_cons hlt]
    set e := options.val[i]'hlt
    have hne_rest : ∀ x ∈ options.val.drop (i + 1), x.code ≠ e.code := by
      intro x hx heq
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      rw [List.length_drop] at hj
      rw [List.getElem_drop] at heq
      rw [List.nodup_iff_injective_getElem] at hnodup
      have hidx := @hnodup ⟨i + 1 + j, by simp; omega⟩ ⟨i, by simp; omega⟩ (by simpa [e] using heq)
      simp at hidx; omega
    by_cases h52e : e.code = 52#u8
    · have hcne : (ofW 52#u8 == c) = false := by
        rw [beq_eq_false_iff_ne]; exact fun h => hc52 h.symm
      simp only [h52e, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.find?_cons, hcne]
      exact ih (i + 1) (by omega) (by omega) c hc52
    · have h52b : (e.code != 52#u8) = true := bne_iff_ne.mpr h52e
      simp only [h52b, ↓reduceIte]
      set areas' := allocatedAreas options values af as_ (i + 1)
      have hreassoc :
          Dhcp.collect ((allocOptInsts (ofW e.code) (entryBytes e values) (af.val.getD i 0#u8).val (as_.val.getD i 0#u8).val ++ areas'.1) ++
            (allocFileInsts (ofW e.code) (entryBytes e values) (af.val.getD i 0#u8).val (as_.val.getD i 0#u8).val ++ areas'.2.1) ++
            (allocSnameInsts (ofW e.code) (entryBytes e values) (af.val.getD i 0#u8).val (as_.val.getD i 0#u8).val ++ areas'.2.2)) c =
          joinO (Dhcp.collect (allocOptInsts (ofW e.code) (entryBytes e values) (af.val.getD i 0#u8).val (as_.val.getD i 0#u8).val ++
              allocFileInsts (ofW e.code) (entryBytes e values) (af.val.getD i 0#u8).val (as_.val.getD i 0#u8).val ++
              allocSnameInsts (ofW e.code) (entryBytes e values) (af.val.getD i 0#u8).val (as_.val.getD i 0#u8).val) c)
            (Dhcp.collect (areas'.1 ++ areas'.2.1 ++ areas'.2.2) c) := by
        -- For c = ofW e.code, rest is none; for c ≠ ofW e.code, current is none!
        have hjoin_none : ∀ {a b : Option Dhcp.Bytes}, joinO a b = none → a = none ∧ b = none := by
          intro a b h; cases a <;> cases b <;> simp [joinO] at h ⊢
        have hih := ih (i + 1) (by omega) (by omega) c hc52
        simp only [collect_append] at hih ⊢
        by_cases hcc : c = ofW e.code
        · have hfind_none : (options.val.drop (i + 1)).find? (fun x => ofW x.code == c) = none := by
            rw [List.find?_eq_none]
            intro x hx; rw [beq_iff_eq, hcc]
            intro h; exact hne_rest x hx ((ofW_eq _ _).mp h)
          rw [hfind_none, Option.map_none] at hih
          have ⟨h12, h3⟩ := hjoin_none hih
          have ⟨h1, h2⟩ := hjoin_none h12
          simp only [areas', h1, h2, h3, joinO_none_right]
        · have hcol := collect_alloc_insts (ofW e.code) c (entryBytes e values) (af.val.getD i 0#u8).val (as_.val.getD i 0#u8).val
          simp only [hcc, ↓reduceIte, collect_append] at hcol
          have ⟨h12, h3⟩ := hjoin_none hcol
          have ⟨h1, h2⟩ := hjoin_none h12
          simp only [h1, h2, h3, joinO_none_left, joinO_none_right]
      rw [hreassoc, collect_alloc_insts, ih (i + 1) (by omega) (by omega) c hc52]
      by_cases hcc : c = ofW e.code
      · subst hcc
        have hfind_none : (options.val.drop (i + 1)).find? (fun x => ofW x.code == ofW e.code) = none := by
          rw [List.find?_eq_none]
          intro x hx; rw [beq_iff_eq]
          intro h; exact hne_rest x hx ((ofW_eq _ _).mp h)
        simp [hfind_none]
      · have hne : (ofW e.code == c) = false := by
          rw [beq_eq_false_iff_ne]; exact fun h => hcc h.symm
        simp [hcc, hne]

theorem allocatedAreas_ok (options : Slice dhcp.OptionEntry) (values : Slice U8)
    (af as_ : Array U8 256#usize)
    (hcodes : ∀ j (hj : j < options.val.length), options.val[j].code ≠ 0#u8 ∧ options.val[j].code ≠ 255#u8) :
    ∀ k i, options.val.length - i = k → i ≤ options.val.length →
      let areas := allocatedAreas options values af as_ i
      (∀ p ∈ areas.1, p.1 ≠ 0 ∧ p.1 ≠ 255 ∧ p.1 ≠ 52 ∧ p.2.length ≤ 255) ∧
      (∀ p ∈ areas.2.1, p.1 ≠ 0 ∧ p.1 ≠ 255 ∧ p.1 ≠ 52 ∧ p.2.length ≤ 255) ∧
      (∀ p ∈ areas.2.2, p.1 ≠ 0 ∧ p.1 ≠ 255 ∧ p.1 ≠ 52 ∧ p.2.length ≤ 255) := by
  intro k
  induction k with
  | zero =>
    intro i hk hi
    have hieq : i = options.val.length := by omega
    subst hieq; simp [allocatedAreas]
  | succ k ih =>
    intro i hk hi
    have hlt : i < options.val.length := by omega
    rw [allocatedAreas_step options values af as_ i hlt]
    obtain ⟨ih1, ih2, ih3⟩ := ih (i + 1) (by omega) (by omega)
    by_cases h52 : options.val[i].code = 52#u8
    · have h52f : (options.val[i].code != 52#u8) = false := by simp [h52]
      simp only [h52f, Bool.false_eq_true, ↓reduceIte]
      exact ⟨ih1, ih2, ih3⟩
    · have h52b : (options.val[i].code != 52#u8) = true := bne_iff_ne.mpr h52
      simp only [h52b, ↓reduceIte]
      have ⟨h0, h255⟩ := hcodes i hlt
      have h0' : ofW options.val[i].code ≠ 0 := fun h => h0 ((ofW_eq _ _).mp h)
      have h255' : ofW options.val[i].code ≠ 255 := fun h => h255 ((ofW_eq _ _).mp h)
      have h52' : ofW options.val[i].code ≠ 52 := fun h => h52 ((ofW_eq _ _).mp h)
      have hfi_le : (af.val.getD i 0#u8).val ≤ 255 := by have := u8_lt (af.val.getD i 0#u8); omega
      have hsi_le : (as_.val.getD i 0#u8).val ≤ 255 := by have := u8_lt (as_.val.getD i 0#u8); omega
      obtain ⟨ha1, ha2, ha3⟩ := alloc_insts_ok _ _ _ _ h0' h255' hfi_le hsi_le
      refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
      · rcases List.mem_append.mp hp with h | h
        · obtain ⟨heq, a, b, c⟩ := ha1 p h; exact ⟨a, b, heq ▸ h52', c⟩
        · exact ih1 p h
      · rcases List.mem_append.mp hp with h | h
        · obtain ⟨heq, a, b, c⟩ := ha2 p h; exact ⟨a, b, heq ▸ h52', c⟩
        · exact ih2 p h
      · rcases List.mem_append.mp hp with h | h
        · obtain ⟨heq, a, b, c⟩ := ha3 p h; exact ⟨a, b, heq ▸ h52', c⟩
        · exact ih3 p h

private theorem emit_allocated_loop_spec (options : Slice dhcp.OptionEntry) (values : Slice U8)
    (af as_ : Array U8 256#usize) (limit : Usize) (ov : dhcp.Overload)
    (hopt_len : options.val.length ≤ 256)
    (hbounds : ∀ j (hj : j < options.val.length),
      options.val[j].start.val + options.val[j].len.val ≤ values.val.length)
    (helen : ∀ j (hj : j < options.val.length), options.val[j].len.val ≤ 65507) :
    ∀ k (out : Slice U8) (cursors : Array Usize 3#usize) (i : Usize),
      options.val.length - i.val = k →
      i.val ≤ options.val.length →
      240 ≤ limit.val ∧ limit.val ≤ out.val.length →
      240 ≤ (cursors.val[0]'(by rw [cursors.property]; simp)).val ∧
        (cursors.val[0]'(by rw [cursors.property]; simp)).val ≤ limit.val - 1 →
      108 ≤ (cursors.val[1]'(by rw [cursors.property]; simp)).val ∧
        (cursors.val[1]'(by rw [cursors.property]; simp)).val ≤ 235 →
      44 ≤ (cursors.val[2]'(by rw [cursors.property]; simp)).val ∧
        (cursors.val[2]'(by rw [cursors.property]; simp)).val ≤ 107 →
      (Dhcp.usesFile (ovOf ov) = false → ∀ j (hj : j < options.val.length), i.val ≤ j →
        options.val[j].code ≠ 52#u8 → (af.val.getD j 0#u8).val < 2) →
      (Dhcp.usesSname (ovOf ov) = false → ∀ j (hj : j < options.val.length), i.val ≤ j →
        options.val[j].code ≠ 52#u8 → (as_.val.getD j 0#u8).val < 2) →
      let c0 := (cursors.val[0]'(by rw [cursors.property]; simp)).val
      let c1 := (cursors.val[1]'(by rw [cursors.property]; simp)).val
      let c2 := (cursors.val[2]'(by rw [cursors.property]; simp)).val
      let costs := allocatedCosts options af as_ i.val
      let areas := allocatedAreas options values af as_ i.val
      ∃ r out',
        dhcp.emit_allocated_loop options values af as_ out limit cursors ov i = ok (r, out') ∧
        out'.val.length = out.val.length ∧
        match r with
        | .Ok len =>
          c0 + costs.1 ≤ limit.val - 1 ∧ c1 + costs.2.1 ≤ 235 ∧ c2 + costs.2.2 ≤ 107 ∧
          len.val = c0 + costs.1 + 1 ∧
          (out'.val.slice c0 len.val).map ofW =
            areas.1.flatMap (fun p => tlvBytes p.1 p.2) ++ [255] ∧
          (Dhcp.usesFile (ovOf ov) = true →
            (out'.val.slice c1 236).map ofW =
              areas.2.1.flatMap (fun p => tlvBytes p.1 p.2) ++ (255 :: List.replicate (235 - (c1 + costs.2.1)) 0)) ∧
          (Dhcp.usesSname (ovOf ov) = true →
            (out'.val.slice c2 108).map ofW =
              areas.2.2.flatMap (fun p => tlvBytes p.1 p.2) ++ (255 :: List.replicate (107 - (c2 + costs.2.2)) 0)) ∧
          (∀ j (_ : j < out.val.length),
            j < 44 ∨ (44 ≤ j ∧ j < c2) ∨ (44 ≤ j ∧ j < 108 ∧ Dhcp.usesSname (ovOf ov) = false) ∨
            (108 ≤ j ∧ j < c1) ∨ (108 ≤ j ∧ j < 236 ∧ Dhcp.usesFile (ovOf ov) = false) ∨
            (236 ≤ j ∧ j < c0) ∨ len.val ≤ j →
            out'.val[j]! = out.val[j]!)
        | .Err _ => ¬ (c0 + costs.1 ≤ limit.val - 1 ∧ c1 + costs.2.1 ≤ 235 ∧ c2 + costs.2.2 ≤ 107) := by
  intro k
  induction k with
  | zero =>
    intro out cursors i hk hi hlim hc0 hc1 hc2 _ _ c0 c1 c2 costs areas
    have hieq : i.val = options.val.length := by omega
    have hnot : ¬ (i < Slice.len options) := by change ¬ (i.val < options.val.length); omega
    have hcosts0 : costs = (0, 0, 0) := by simp [costs, allocatedCosts, hieq]
    have hareas0 : areas = ([], [], []) := by simp [areas, allocatedAreas, hieq]
    rw [dhcp.emit_allocated_loop]
    simp only [hnot, ↓reduceIte, array_idx cursors 0#usize (by simp), bind_ok]
    set cur0 := cursors.val[(0#usize).val]'(by rw [cursors.property]; simp)
    have hcur0v : cur0.val = c0 := rfl
    obtain ⟨_, back0, hmut0, -, hback0⟩ := slice_index_mut_ok out cur0 (by omega)
    simp only [hmut0, bind_ok, overload_file_spec]
    obtain ⟨out0, ho0_eq⟩ : ∃ x, x = back0 255#u8 := ⟨_, rfl⟩
    have ho0v : out0.val = out.val.set c0 255#u8 := by rw [ho0_eq]; exact hback0 255#u8
    have hl0 : out0.val.length = out.val.length := by rw [ho0v]; simp
    have hop_at : dhcp.OPTIONS_AT.val = 236 := by simp [dhcp.OPTIONS_AT]
    have hfi_at : dhcp.FILE_AT.val = 108 := by simp [dhcp.FILE_AT]
    -- file terminator
    have hstep_f : ∃ out1,
        (if Dhcp.usesFile (ovOf ov) = true then do
            let i3 ← Array.index_usize cursors 1#usize
            let out3 ← Slice.update out0 i3 255#u8
            let i4 ← i3 + 1#usize
            let (s, back1) ← core.slice.index.Slice.index_mut
              (core.slice.index.SliceIndexRangeUsizeSlice U8) out3 { start := i4, «end» := dhcp.OPTIONS_AT }
            let s1 ← core.slice.Slice.fill core.clone.CloneU8 s 0#u8
            ok (back1 s1)
         else ok out0) = ok out1 ∧
        out1.val.length = out.val.length ∧
        (Dhcp.usesFile (ovOf ov) = true →
          (out1.val.slice c1 236).map ofW = 255 :: List.replicate (235 - c1) 0) ∧
        (∀ j (_ : j < out.val.length), j < c1 ∨ 236 ≤ j ∨ Dhcp.usesFile (ovOf ov) = false →
          out1.val[j]! = out0.val[j]!) := by
      cases hfu : Dhcp.usesFile (ovOf ov) with
      | false => exact ⟨out0, rfl, hl0, (fun h => by cases h), fun _ _ _ => rfl⟩
      | true =>
        have hidx1 := array_idx cursors 1#usize (by simp)
        set cur1 := cursors.val[(1#usize).val]'(by rw [cursors.property]; simp)
        have hcur1v : cur1.val = c1 := rfl
        obtain ⟨out3, hout3, hout3v⟩ := slice_update_ok out0 cur1 255#u8 (by omega)
        have hl3 : out3.val.length = out.val.length := by rw [hout3v]; simp [hl0]
        obtain ⟨i4, hi4, hi4v⟩ := Library.ok_of_spec (Usize.add_spec (x := cur1) (y := 1#usize) (by scalar_tac))
        have hi4v' : i4.val = c1 + 1 := by have h1 : i4.val = cur1.val + 1 := hi4v; omega
        rw [hcur1v] at hout3v
        obtain ⟨s, back1, hmut1, hsv, hback1⟩ := DhcpValues.range_index_mut out3 i4 dhcp.OPTIONS_AT (by omega) (by omega)
        obtain ⟨s1, hs1, hs1v⟩ := slice_fill_ok s 0#u8
        have hslen : s.val.length = 235 - c1 := by rw [hsv, DhcpValues.slice_length _ _ _ (by omega)]; omega
        obtain ⟨out1, ho1_eq⟩ : ∃ x, x = back1 s1 := ⟨_, rfl⟩
        have ho1v : out1.val = out3.val.take (c1 + 1) ++ List.replicate (235 - c1) 0#u8 ++ out3.val.drop 236 := by
          have h1 := hback1 s1; rw [← ho1_eq, hs1v, hslen, hi4v'] at h1
          rw [h1, setSlice_eq_append _ _ (c1 + 1) (by rw [List.length_replicate]; omega), List.length_replicate]
          have : c1 + 1 + (235 - c1) = 236 := by omega
          rw [this]
        have hl1 : out1.val.length = out.val.length := by
          rw [ho1v, List.length_append, List.length_append, List.length_take, List.length_replicate, List.length_drop]; omega
        have hev_f : (do
            let i3 ← Array.index_usize cursors 1#usize
            let out3 ← Slice.update out0 i3 255#u8
            let i4 ← i3 + 1#usize
            let (s, back1) ← core.slice.index.Slice.index_mut
              (core.slice.index.SliceIndexRangeUsizeSlice U8) out3 { start := i4, «end» := dhcp.OPTIONS_AT }
            let s1 ← core.slice.Slice.fill core.clone.CloneU8 s 0#u8
            ok (back1 s1)) = ok out1 := by
          rw [hidx1, bind_ok, hout3, bind_ok, hi4, bind_ok, hmut1, bind_ok]
          exact (by rw [hs1, bind_ok, ← ho1_eq] :
            (do let s1 ← core.slice.Slice.fill core.clone.CloneU8 s 0#u8; ok (back1 s1)) = ok out1)
        refine ⟨out1, by simp only [↓reduceIte, hev_f],
          hl1, fun _ => ?_, ?_⟩
        · apply List.ext_getElem
          · simp [DhcpValues.slice_length out1.val c1 236 (by omega)]; omega
          · intro j hj1 hj2
            simp only [List.getElem_map, List.slice, List.getElem_take, List.getElem_drop]
            simp only [List.length_cons, List.length_replicate] at hj2
            cases j with
            | zero =>
              simp only [Nat.add_zero, List.getElem_cons_zero]
              have : out1.val[c1]'(by omega) = 255#u8 := by
                rw [← getElem!_pos out1.val c1 (by omega), ho1v,
                  getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_replicate, List.length_drop]; omega),
                  List.getElem_append_left (by rw [List.length_append, List.length_take, List.length_replicate]; omega),
                  List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take,
                  ← getElem!_pos out3.val c1 (by omega), hout3v,
                  getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_self]
              rw [this]; rfl
            | succ m =>
              simp only [List.getElem_cons_succ, List.getElem_replicate]
              have : out1.val[c1 + (m + 1)]'(by omega) = 0#u8 := by
                rw [← getElem!_pos out1.val (c1 + (m + 1)) (by omega), ho1v,
                  getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_replicate, List.length_drop]; omega),
                  List.getElem_append_left (by rw [List.length_append, List.length_take, List.length_replicate]; omega),
                  List.getElem_append_right (by rw [List.length_take]; omega), List.getElem_replicate]
              rw [this]; rfl
        · intro j hj hcond
          rcases hcond with hlt | hge | hf
          · rw [ho1v, getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_replicate, List.length_drop]; omega),
              List.getElem_append_left (by rw [List.length_append, List.length_take, List.length_replicate]; omega),
              List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take,
              ← getElem!_pos out3.val j (by omega), hout3v,
              getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_ne (by omega), ← getElem!_pos out0.val j (by omega)]
          · rw [ho1v, getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_replicate, List.length_drop]; omega),
              List.getElem_append_right (by rw [List.length_append, List.length_take, List.length_replicate]; omega)]
            simp only [List.length_append, List.length_take, List.length_replicate,
              Nat.min_eq_left (by omega : c1 + 1 ≤ out3.val.length), List.getElem_drop]
            have heq : 236 + (j - (c1 + 1 + (235 - c1))) = j := by omega
            simp only [heq]
            rw [← getElem!_pos out3.val j (by omega), hout3v,
              getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_ne (by omega), ← getElem!_pos out0.val j (by omega)]
          · cases hf
    obtain ⟨out1, hout1, hl1, hf1, hpres1⟩ := hstep_f
    -- sname terminator
    have hstep_s : ∃ out2,
        (if Dhcp.usesSname (ovOf ov) = true then do
            let i3 ← Array.index_usize cursors 2#usize
            let out3 ← Slice.update out1 i3 255#u8
            let i4 ← i3 + 1#usize
            let (s, back1) ← core.slice.index.Slice.index_mut
              (core.slice.index.SliceIndexRangeUsizeSlice U8) out3 { start := i4, «end» := dhcp.FILE_AT }
            let s1 ← core.slice.Slice.fill core.clone.CloneU8 s 0#u8
            ok (back1 s1)
         else ok out1) = ok out2 ∧
        out2.val.length = out.val.length ∧
        (Dhcp.usesSname (ovOf ov) = true →
          (out2.val.slice c2 108).map ofW = 255 :: List.replicate (107 - c2) 0) ∧
        (∀ j (_ : j < out.val.length), j < c2 ∨ 108 ≤ j ∨ Dhcp.usesSname (ovOf ov) = false →
          out2.val[j]! = out1.val[j]!) := by
      cases hsu : Dhcp.usesSname (ovOf ov) with
      | false => exact ⟨out1, rfl, hl1, (fun h => by cases h), fun _ _ _ => rfl⟩
      | true =>
        have hidx2 := array_idx cursors 2#usize (by simp)
        set cur2 := cursors.val[(2#usize).val]'(by rw [cursors.property]; simp)
        have hcur2v : cur2.val = c2 := rfl
        obtain ⟨out3, hout3, hout3v⟩ := slice_update_ok out1 cur2 255#u8 (by omega)
        have hl3 : out3.val.length = out.val.length := by rw [hout3v]; simp [hl1]
        obtain ⟨i4, hi4, hi4v⟩ := Library.ok_of_spec (Usize.add_spec (x := cur2) (y := 1#usize) (by scalar_tac))
        have hi4v' : i4.val = c2 + 1 := by have h1 : i4.val = cur2.val + 1 := hi4v; omega
        rw [hcur2v] at hout3v
        obtain ⟨s, back1, hmut1, hsv, hback1⟩ := DhcpValues.range_index_mut out3 i4 dhcp.FILE_AT (by omega) (by omega)
        obtain ⟨s1, hs1, hs1v⟩ := slice_fill_ok s 0#u8
        have hslen : s.val.length = 107 - c2 := by rw [hsv, DhcpValues.slice_length _ _ _ (by omega)]; omega
        obtain ⟨out2, ho2_eq⟩ : ∃ x, x = back1 s1 := ⟨_, rfl⟩
        have ho2v : out2.val = out3.val.take (c2 + 1) ++ List.replicate (107 - c2) 0#u8 ++ out3.val.drop 108 := by
          have h1 := hback1 s1; rw [← ho2_eq, hs1v, hslen, hi4v'] at h1
          rw [h1, setSlice_eq_append _ _ (c2 + 1) (by rw [List.length_replicate]; omega), List.length_replicate]
          have : c2 + 1 + (107 - c2) = 108 := by omega
          rw [this]
        have hl2 : out2.val.length = out.val.length := by
          rw [ho2v, List.length_append, List.length_append, List.length_take, List.length_replicate, List.length_drop]; omega
        have hev_s : (do
            let i3 ← Array.index_usize cursors 2#usize
            let out3 ← Slice.update out1 i3 255#u8
            let i4 ← i3 + 1#usize
            let (s, back1) ← core.slice.index.Slice.index_mut
              (core.slice.index.SliceIndexRangeUsizeSlice U8) out3 { start := i4, «end» := dhcp.FILE_AT }
            let s1 ← core.slice.Slice.fill core.clone.CloneU8 s 0#u8
            ok (back1 s1)) = ok out2 := by
          rw [hidx2, bind_ok, hout3, bind_ok, hi4, bind_ok, hmut1, bind_ok]
          exact (by rw [hs1, bind_ok, ← ho2_eq] :
            (do let s1 ← core.slice.Slice.fill core.clone.CloneU8 s 0#u8; ok (back1 s1)) = ok out2)
        refine ⟨out2, by simp only [↓reduceIte, hev_s],
          hl2, fun _ => ?_, ?_⟩
        · apply List.ext_getElem
          · simp [DhcpValues.slice_length out2.val c2 108 (by omega)]; omega
          · intro j hj1 hj2
            simp only [List.getElem_map, List.slice, List.getElem_take, List.getElem_drop]
            simp only [List.length_cons, List.length_replicate] at hj2
            cases j with
            | zero =>
              simp only [Nat.add_zero, List.getElem_cons_zero]
              have : out2.val[c2]'(by omega) = 255#u8 := by
                rw [← getElem!_pos out2.val c2 (by omega), ho2v,
                  getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_replicate, List.length_drop]; omega),
                  List.getElem_append_left (by rw [List.length_append, List.length_take, List.length_replicate]; omega),
                  List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take,
                  ← getElem!_pos out3.val c2 (by omega), hout3v,
                  getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_self]
              rw [this]; rfl
            | succ m =>
              simp only [List.getElem_cons_succ, List.getElem_replicate]
              have : out2.val[c2 + (m + 1)]'(by omega) = 0#u8 := by
                rw [← getElem!_pos out2.val (c2 + (m + 1)) (by omega), ho2v,
                  getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_replicate, List.length_drop]; omega),
                  List.getElem_append_left (by rw [List.length_append, List.length_take, List.length_replicate]; omega),
                  List.getElem_append_right (by rw [List.length_take]; omega), List.getElem_replicate]
              rw [this]; rfl
        · intro j hj hcond
          rcases hcond with hlt | hge | hf
          · rw [ho2v, getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_replicate, List.length_drop]; omega),
              List.getElem_append_left (by rw [List.length_append, List.length_take, List.length_replicate]; omega),
              List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take,
              ← getElem!_pos out3.val j (by omega), hout3v,
              getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_ne (by omega), ← getElem!_pos out1.val j (by omega)]
          · rw [ho2v, getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_replicate, List.length_drop]; omega),
              List.getElem_append_right (by rw [List.length_append, List.length_take, List.length_replicate]; omega)]
            simp only [List.length_append, List.length_take, List.length_replicate,
              Nat.min_eq_left (by omega : c2 + 1 ≤ out3.val.length), List.getElem_drop]
            have heq : 108 + (j - (c2 + 1 + (107 - c2))) = j := by omega
            simp only [heq]
            rw [← getElem!_pos out3.val j (by omega), hout3v,
              getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_ne (by omega), ← getElem!_pos out1.val j (by omega)]
          · cases hf
    obtain ⟨out2, hout2, hl2, hs2, hpres2⟩ := hstep_s
    obtain ⟨len, hlen, hlenv⟩ := Library.ok_of_spec (Usize.add_spec (x := cur0) (y := 1#usize) (by scalar_tac))
    have hlenv' : len.val = c0 + 1 := by simpa [hcur0v] using hlenv
    have hev : (do
        let out1 ←
          if Dhcp.usesFile (ovOf ov) = true then do
              let i3 ← Array.index_usize cursors 1#usize
              let out3 ← Slice.update (back0 255#u8) i3 255#u8
              let i4 ← i3 + 1#usize
              let (s, back1) ← core.slice.index.Slice.index_mut
                (core.slice.index.SliceIndexRangeUsizeSlice U8) out3 { start := i4, «end» := dhcp.OPTIONS_AT }
              let s1 ← core.slice.Slice.fill core.clone.CloneU8 s 0#u8
              ok (back1 s1)
           else ok (back0 255#u8)
        let b1 ← dhcp.Overload.sname ov
        let out2 ←
          if b1 = true then do
              let i3 ← Array.index_usize cursors 2#usize
              let out3 ← Slice.update out1 i3 255#u8
              let i4 ← i3 + 1#usize
              let (s, back1) ← core.slice.index.Slice.index_mut
                (core.slice.index.SliceIndexRangeUsizeSlice U8) out3 { start := i4, «end» := dhcp.FILE_AT }
              let s1 ← core.slice.Slice.fill core.clone.CloneU8 s 0#u8
              ok (back1 s1)
           else ok out1
        let i3 ← cur0 + 1#usize
        ok ((core.result.Result.Ok i3 : core.result.Result Usize dhcp.EncodeError), out2)) =
        ok ((.Ok len : core.result.Result Usize dhcp.EncodeError), out2) := by
      rw [← ho0_eq, hout1, bind_ok, overload_sname_spec, bind_ok, hout2, bind_ok, hlen, bind_ok]
    refine ⟨.Ok len, out2, hev, hl2, by simp only [hcosts0]; omega, by simp only [hcosts0]; omega,
      by simp only [hcosts0]; omega, by simp only [hcosts0]; omega, ?_, ?_, ?_, ?_⟩
    · rw [hareas0]; simp only [List.flatMap_nil, List.nil_append]
      apply List.ext_getElem
      · simp [DhcpValues.slice_length out2.val c0 len.val (by omega)]; omega
      · intro j hj1 hj2
        simp only [List.length_singleton] at hj2
        have hj0 : j = 0 := by omega
        subst hj0
        simp only [List.getElem_map, List.slice, List.getElem_take, List.getElem_drop, Nat.add_zero]
        have : out2.val[c0]'(by omega) = 255#u8 := by
          rw [← getElem!_pos out2.val c0 (by omega), hpres2 c0 (by omega) (by omega),
            hpres1 c0 (by omega) (by omega), ho0v,
            getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_self]
        rw [this]; rfl
    · intro hfu
      rw [hareas0, hcosts0]; simp only [Nat.add_zero, List.flatMap_nil, List.nil_append]
      have hsame : out2.val.slice c1 236 = out1.val.slice c1 236 := by
        apply slice_eq_of_getElem _ _ c1 236 (by omega) (by omega)
        intro j hj1 hj2
        rw [← getElem!_pos out2.val j (by omega), ← getElem!_pos out1.val j (by omega)]
        exact hpres2 j (by omega) (by omega)
      rw [hsame]; exact hf1 hfu
    · intro hsu
      rw [hareas0, hcosts0]; simp only [Nat.add_zero, List.flatMap_nil, List.nil_append]
      exact hs2 hsu
    · intro j hj hcond
      have hne0 : j ≠ c0 := by rcases hcond with h | h | h | h | h | h | h <;> omega
      have h1 : out2.val[j]! = out1.val[j]! := by
        apply hpres2 j hj
        rcases hcond with h | h | h | h | h | h | h
        · exact Or.inl (by omega)
        · exact Or.inl h.2
        · exact Or.inr (Or.inr h.2.2)
        · exact Or.inr (Or.inl h.1)
        · exact Or.inr (Or.inl h.1)
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inl (by omega))
      have h2 : out1.val[j]! = out0.val[j]! := by
        apply hpres1 j hj
        rcases hcond with h | h | h | h | h | h | h
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
        · exact Or.inl h.2
        · exact Or.inr (Or.inr h.2.2)
        · exact Or.inr (Or.inl h.1)
        · exact Or.inr (Or.inl (by omega))
      rw [h1, h2, ho0v, getElem!_pos _ _ (by rw [List.length_set]; omega),
        List.getElem_set_ne hne0.symm, ← getElem!_pos out.val j hj]
  | succ k ih =>
    intro out cursors i hk hi hlim hc0 hc1 hc2 hno_f hno_s c0 c1 c2 costs areas
    have hlt : i.val < options.val.length := by omega
    have hlt_u : i < Slice.len options := hlt
    set e := options.val[i.val]'hlt
    rw [dhcp.emit_allocated_loop]
    simp only [hlt_u, ↓reduceIte, slice_idx options i hlt, bind_ok]
    obtain ⟨i6, hi6, hi6v⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hi6v' : i6.val = i.val + 1 := by simpa using hi6v
    by_cases h52 : e.code = 52#u8
    · have hcosts_eq : costs = allocatedCosts options af as_ (i.val + 1) := by
        simp [costs, allocatedCosts_step options af as_ i.val hlt, e, h52]
      have hareas_eq : areas = allocatedAreas options values af as_ (i.val + 1) := by
        simp [areas, allocatedAreas_step options values af as_ i.val hlt, e, h52]
      have h52f : (e.code != 52#u8) = false := bne_eq_false_iff_eq.mpr h52
      dsimp only [e] at h52f
      rw [h52f]
      simp only [Bool.false_eq_true, ↓reduceIte, hi6, bind_ok]
      obtain ⟨r, out', hrec, hl', hpost⟩ := ih out cursors i6 (by omega) (by omega) hlim hc0 hc1 hc2
        (fun h j hj hge => hno_f h j hj (by omega)) (fun h j hj hge => hno_s h j hj (by omega))
      rw [hrec]
      refine ⟨r, out', rfl, hl', ?_⟩
      simpa [hi6v', ← hcosts_eq, ← hareas_eq] using hpost
    · have h52b : (e.code != 52#u8) = true := bne_iff_ne.mpr h52
      dsimp only [e] at h52b
      rw [h52b]
      simp only [↓reduceIte]
      have hi256 : i.val < 256 := by omega
      rw [array_idx af i (by simp; omega), bind_ok, lift, bind_ok,
        array_idx as_ i (by simp; omega), bind_ok, lift, bind_ok]
      set afi : U8 := af.val[i.val]'(by rw [af.property]; simp; omega)
      set asi : U8 := as_.val[i.val]'(by rw [as_.property]; simp; omega)
      set fi : Usize := UScalar.cast .Usize afi
      set si : Usize := UScalar.cast .Usize asi
      have hfiv : fi.val = afi.val := cast_val afi
      have hsiv : si.val = asi.val := cast_val asi
      have hfi_get : af.val.getD i.val 0#u8 = afi := getD_eq af.val i.val (by rw [af.property]; simp; omega)
      have hsi_get : as_.val.getD i.val 0#u8 = asi := getD_eq as_.val i.val (by rw [as_.property]; simp; omega)
      have hcosts_step : costs =
          (allocOptCost e.len.val fi.val si.val + (allocatedCosts options af as_ (i.val + 1)).1,
           allocFileCost e.len.val fi.val si.val + (allocatedCosts options af as_ (i.val + 1)).2.1,
           allocSnameCost e.len.val fi.val si.val + (allocatedCosts options af as_ (i.val + 1)).2.2) := by
        simp only [costs, allocatedCosts_step options af as_ i.val hlt, h52b, ↓reduceIte, e, hfi_get, hsi_get, hfiv, hsiv]
      have hareas_step : areas =
          (allocOptInsts (ofW e.code) (entryBytes e values) fi.val si.val ++ (allocatedAreas options values af as_ (i.val + 1)).1,
           allocFileInsts (ofW e.code) (entryBytes e values) fi.val si.val ++ (allocatedAreas options values af as_ (i.val + 1)).2.1,
           allocSnameInsts (ofW e.code) (entryBytes e values) fi.val si.val ++ (allocatedAreas options values af as_ (i.val + 1)).2.2) := by
        simp only [areas, allocatedAreas_step options values af as_ i.val hlt, h52b, ↓reduceIte, e, hfi_get, hsi_get, hfiv, hsiv]
      obtain ⟨r1, cur1, out1, h1, hl1, hpost1⟩ :=
        emit_one_allocated_spec e values out fi si cursors limit (hbounds i.val hlt) (helen i.val hlt)
          (by have := u8_lt afi; omega) (by have := u8_lt asi; omega) hlim hc0 hc1 hc2
      dsimp only [e] at h1
      simp only [h1, bind_ok]
      cases r1 with
      | Err err =>
        have hev : (do
            let cf ← core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Err err : core.result.Result Unit dhcp.EncodeError)
            match cf with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let i6 ← i + 1#usize
              dhcp.emit_allocated_loop options values af as_ out1 limit cur1 ov i6
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Usize
                (core.convert.FromSame dhcp.EncodeError) residual
              ok (r1, out1)) = ok (.Err err, out1) := by
          simp only [Library.result_branch_err, bind_ok, Library.result_residual_same]
        refine ⟨.Err err, out1, hev, hl1, fun hfit => hpost1 ⟨by simp only [hcosts_step] at hfit; omega,
          by simp only [hcosts_step] at hfit; omega, by simp only [hcosts_step] at hfit; omega⟩⟩
      | Ok u =>
        cases u
        obtain ⟨hfit0, hfit1, hfit2, hc1_0, hc1_1, hc1_2, hbo1, hbf1, hbs1, hpres1⟩ := hpost1
        set oc := allocOptCost e.len.val fi.val si.val
        set fc := allocFileCost e.len.val fi.val si.val
        set sc := allocSnameCost e.len.val fi.val si.val
        have hfc0_of_nof : Dhcp.usesFile (ovOf ov) = false → fc = 0 := by
          intro hnf
          have hlt2 := hno_f hnf i.val hlt (le_refl _) h52
          rw [hfi_get] at hlt2
          have : ¬ 2 ≤ fi.val := by omega
          simp [fc, allocFileCost, this]
        have hsc0_of_nos : Dhcp.usesSname (ovOf ov) = false → sc = 0 := by
          intro hns
          have hlt2 := hno_s hns i.val hlt (le_refl _) h52
          rw [hsi_get] at hlt2
          have : ¬ 2 ≤ si.val := by omega
          simp [sc, allocSnameCost, this]
        obtain ⟨r2, out2, hrec, hl2, hpost2⟩ := ih out1 cur1 i6 (by omega) (by omega)
          ⟨hlim.1, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          (fun h j hj hge => hno_f h j hj (by omega)) (fun h j hj hge => hno_s h j hj (by omega))
        have hev : (do
            let cf ← core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok () : core.result.Result Unit dhcp.EncodeError)
            match cf with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let i6 ← i + 1#usize
              dhcp.emit_allocated_loop options values af as_ out1 limit cur1 ov i6
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Usize
                (core.convert.FromSame dhcp.EncodeError) residual
              ok (r1, out1)) = ok (r2, out2) := by
          simp only [Library.result_branch_ok, bind_ok, hi6, hrec]
        refine ⟨r2, out2, hev, by omega, ?_⟩
        cases r2 with
        | Err err =>
          intro hfit
          apply hpost2
          simp only [hcosts_step] at hfit
          simp only [hi6v', hc1_0, hc1_1, hc1_2]
          exact ⟨by omega, by omega, by omega⟩
        | Ok len =>
          simp only [hi6v', hc1_0, hc1_1, hc1_2] at hpost2
          obtain ⟨hr0, hr1, hr2, hlenv, hbo2, hbf2, hbs2, hpres2⟩ := hpost2
          simp only [hcosts_step, hareas_step]
          refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
          · -- options slice
            have hsplit : out2.val.slice c0 len.val = out2.val.slice c0 (c0 + oc) ++ out2.val.slice (c0 + oc) len.val := by
              apply List.ext_getElem
              · rw [List.length_append, DhcpValues.slice_length _ _ _ (by omega),
                  DhcpValues.slice_length _ _ _ (by omega), DhcpValues.slice_length _ _ _ (by omega)]; omega
              · intro j hj1 hj2
                rw [DhcpValues.slice_length _ _ _ (by omega)] at hj1
                by_cases hj : j < oc
                · rw [List.getElem_append_left (by rw [DhcpValues.slice_length _ _ _ (by omega)]; omega)]
                  simp [List.slice]
                · rw [List.getElem_append_right (by rw [DhcpValues.slice_length _ _ _ (by omega)]; omega)]
                  simp only [List.slice, List.getElem_take, List.getElem_drop]
                  have hidx : c0 + j = c0 + oc + (j - (out2.val.slice c0 (c0 + oc)).length) := by
                    rw [DhcpValues.slice_length _ _ _ (by omega)]; omega
                  simp only [hidx]; rfl
            have hsame : out2.val.slice c0 (c0 + oc) = out1.val.slice c0 (c0 + oc) := by
              apply slice_eq_of_getElem _ _ c0 (c0 + oc) (by omega) (by omega)
              intro j hj1 hj2
              rw [← getElem!_pos out2.val j (by omega), ← getElem!_pos out1.val j (by omega)]
              exact hpres2 j (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, hj2⟩))))))
            rw [hsplit, List.map_append, hsame, hbo1, hbo2, List.flatMap_append, List.append_assoc]
          · -- file slice
            intro hfu
            have hsplit : out2.val.slice c1 236 = out2.val.slice c1 (c1 + fc) ++ out2.val.slice (c1 + fc) 236 := by
              apply List.ext_getElem
              · rw [List.length_append, DhcpValues.slice_length _ _ _ (by omega),
                  DhcpValues.slice_length _ _ _ (by omega), DhcpValues.slice_length _ _ _ (by omega)]; omega
              · intro j hj1 hj2
                rw [DhcpValues.slice_length _ _ _ (by omega)] at hj1
                by_cases hj : j < fc
                · rw [List.getElem_append_left (by rw [DhcpValues.slice_length _ _ _ (by omega)]; omega)]
                  simp [List.slice]
                · rw [List.getElem_append_right (by rw [DhcpValues.slice_length _ _ _ (by omega)]; omega)]
                  simp only [List.slice, List.getElem_take, List.getElem_drop]
                  have hidx : c1 + j = c1 + fc + (j - (out2.val.slice c1 (c1 + fc)).length) := by
                    rw [DhcpValues.slice_length _ _ _ (by omega)]; omega
                  simp only [hidx]; rfl
            have hsame : out2.val.slice c1 (c1 + fc) = out1.val.slice c1 (c1 + fc) := by
              apply slice_eq_of_getElem _ _ c1 (c1 + fc) (by omega) (by omega)
              intro j hj1 hj2
              rw [← getElem!_pos out2.val j (by omega), ← getElem!_pos out1.val j (by omega)]
              exact hpres2 j (by omega) (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, hj2⟩))))
            rw [hsplit, List.map_append, hsame, hbf1, hbf2 hfu, List.flatMap_append, List.append_assoc]
            have : 235 - (c1 + fc + (allocatedCosts options af as_ (i.val + 1)).2.1) =
                235 - (c1 + (fc + (allocatedCosts options af as_ (i.val + 1)).2.1)) := by omega
            rw [this]
          · -- sname slice
            intro hsu
            have hsplit : out2.val.slice c2 108 = out2.val.slice c2 (c2 + sc) ++ out2.val.slice (c2 + sc) 108 := by
              apply List.ext_getElem
              · rw [List.length_append, DhcpValues.slice_length _ _ _ (by omega),
                  DhcpValues.slice_length _ _ _ (by omega), DhcpValues.slice_length _ _ _ (by omega)]; omega
              · intro j hj1 hj2
                rw [DhcpValues.slice_length _ _ _ (by omega)] at hj1
                by_cases hj : j < sc
                · rw [List.getElem_append_left (by rw [DhcpValues.slice_length _ _ _ (by omega)]; omega)]
                  simp [List.slice]
                · rw [List.getElem_append_right (by rw [DhcpValues.slice_length _ _ _ (by omega)]; omega)]
                  simp only [List.slice, List.getElem_take, List.getElem_drop]
                  have hidx : c2 + j = c2 + sc + (j - (out2.val.slice c2 (c2 + sc)).length) := by
                    rw [DhcpValues.slice_length _ _ _ (by omega)]; omega
                  simp only [hidx]; rfl
            have hsame : out2.val.slice c2 (c2 + sc) = out1.val.slice c2 (c2 + sc) := by
              apply slice_eq_of_getElem _ _ c2 (c2 + sc) (by omega) (by omega)
              intro j hj1 hj2
              rw [← getElem!_pos out2.val j (by omega), ← getElem!_pos out1.val j (by omega)]
              exact hpres2 j (by omega) (Or.inr (Or.inl ⟨by omega, hj2⟩))
            rw [hsplit, List.map_append, hsame, hbs1, hbs2 hsu, List.flatMap_append, List.append_assoc]
            have : 107 - (c2 + sc + (allocatedCosts options af as_ (i.val + 1)).2.2) =
                107 - (c2 + (sc + (allocatedCosts options af as_ (i.val + 1)).2.2)) := by omega
            rw [this]
          · -- preservation outside
            intro j hj hcond
            have h1 : out2.val[j]! = out1.val[j]! := by
              apply hpres2 j (by omega)
              rcases hcond with h | h | h | h | h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl ⟨h.1, by omega⟩)
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, by omega⟩)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, by omega⟩)))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
            rw [h1]
            apply hpres1 j hj
            · rcases hcond with h | h | h | h | h | h | h <;> omega
            · rcases hcond with h | h | h | h | h | h | h
              · omega
              · omega
              · omega
              · omega
              · have := hfc0_of_nof h.2.2; omega
              · omega
              · omega
            · rcases hcond with h | h | h | h | h | h | h
              · omega
              · omega
              · have := hsc0_of_nos h.2.2; omega
              · omega
              · omega
              · omega
              · omega

theorem emit_allocated_spec (fixed : dhcp.Fixed)
    (options : Slice dhcp.OptionEntry) (values out : Slice U8)
    (af as_ : Array U8 256#usize)
    (hopt_len : options.val.length ≤ 256)
    (hbounds : ∀ j (hj : j < options.val.length),
      options.val[j].start.val + options.val[j].len.val ≤ values.val.length)
    (helen : ∀ j (hj : j < options.val.length), options.val[j].len.val ≤ 65507)
    (hroom : (if Dhcp.usesFile (ovOf fixed.overload) || Dhcp.usesSname (ovOf fixed.overload) then 244 else 241) ≤ out.val.length)
    (hno_f : Dhcp.usesFile (ovOf fixed.overload) = false → ∀ j (hj : j < options.val.length),
      options.val[j].code ≠ 52#u8 → (af.val.getD j 0#u8).val < 2)
    (hno_s : Dhcp.usesSname (ovOf fixed.overload) = false → ∀ j (hj : j < options.val.length),
      options.val[j].code ≠ 52#u8 → (as_.val.getD j 0#u8).val < 2) :
    let lim := min out.val.length 65507
    let base := if Dhcp.usesFile (ovOf fixed.overload) || Dhcp.usesSname (ovOf fixed.overload) then 243 else 240
    let ovInst : List (UInt8 × Dhcp.Bytes) :=
      match ovOf fixed.overload with
      | none => [] | some .file => [(52, [1])] | some .sname => [(52, [2])] | some .both => [(52, [3])]
    let costs := allocatedCosts options af as_ 0
    let areas := allocatedAreas options values af as_ 0
    ∃ r out',
      dhcp.emit_allocated fixed options values af as_ out = ok (r, out') ∧
      out'.val.length = out.val.length ∧
      match r with
      | .Ok len =>
        base + costs.1 ≤ lim - 1 ∧ costs.2.1 ≤ 127 ∧ costs.2.2 ≤ 63 ∧
        len.val = base + costs.1 + 1 ∧
        (out'.val.slice 240 len.val).map ofW =
          (ovInst ++ areas.1).flatMap (fun p => tlvBytes p.1 p.2) ++ [255] ∧
        (Dhcp.usesFile (ovOf fixed.overload) = true →
          (out'.val.slice 108 236).map ofW =
            areas.2.1.flatMap (fun p => tlvBytes p.1 p.2) ++ (255 :: List.replicate (127 - costs.2.1) 0)) ∧
        (Dhcp.usesSname (ovOf fixed.overload) = true →
          (out'.val.slice 44 108).map ofW =
            areas.2.2.flatMap (fun p => tlvBytes p.1 p.2) ++ (255 :: List.replicate (63 - costs.2.2) 0)) ∧
        (∀ j (_ : j < out.val.length),
          j < 44 ∨ (44 ≤ j ∧ j < 108 ∧ Dhcp.usesSname (ovOf fixed.overload) = false) ∨
          (108 ≤ j ∧ j < 236 ∧ Dhcp.usesFile (ovOf fixed.overload) = false) ∨
          (236 ≤ j ∧ j < 240) ∨ len.val ≤ j →
          out'.val[j]! = out.val[j]!)
      | .Err _ => ¬ (base + costs.1 ≤ lim - 1 ∧ costs.2.1 ≤ 127 ∧ costs.2.2 ≤ 63) := by
  intro lim base ovInst costs areas
  unfold dhcp.emit_allocated
  have hmax65 : dhcp.MAX_MESSAGE.val = 65507 := by simp [dhcp.MAX_MESSAGE]
  have hmin240 : dhcp.MIN_MESSAGE.val = 240 := by simp [dhcp.MIN_MESSAGE]
  have hfi108 : dhcp.FILE_AT.val = 108 := by simp [dhcp.FILE_AT]
  have hsn44 : dhcp.SNAME_AT.val = 44 := by simp [dhcp.SNAME_AT]
  set limit : Usize := if Slice.len out > dhcp.MAX_MESSAGE then dhcp.MAX_MESSAGE else Slice.len out
  have hlim_eval : (if Slice.len out > dhcp.MAX_MESSAGE then ok dhcp.MAX_MESSAGE else ok (Slice.len out)) = ok limit := by
    by_cases h : Slice.len out > dhcp.MAX_MESSAGE <;> simp [limit, h]
  have hlimv : limit.val = lim := by
    by_cases h : Slice.len out > dhcp.MAX_MESSAGE
    · have h1 : 65507 < out.val.length := by
        have := (UScalar.lt_equiv _ _).mp h; rw [hmax65] at this; exact this
      simp [limit, h, hmax65, lim]; omega
    · have h1 : out.val.length ≤ 65507 := by
        have : ¬ dhcp.MAX_MESSAGE.val < out.val.length := fun hc => h ((UScalar.lt_equiv _ _).mpr hc); omega
      simp [limit, h, lim]; omega
  dsimp only
  rw [hlim_eval, bind_ok, overload_file_spec, bind_ok, overload_sname_spec, bind_ok]
  cases hov : fixed.overload with
  | None =>
    have hb_false : (Dhcp.usesFile (ovOf dhcp.Overload.None) || Dhcp.usesSname (ovOf dhcp.Overload.None)) = false := rfl
    simp only [hb_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
    set initCur : Array Usize 3#usize := Array.make 3#usize [dhcp.MIN_MESSAGE, dhcp.FILE_AT, dhcp.SNAME_AT]
    have hc0 : (initCur.val[0]'(by rw [initCur.property]; simp)).val = 240 := hmin240
    have hc1 : (initCur.val[1]'(by rw [initCur.property]; simp)).val = 108 := hfi108
    have hc2 : (initCur.val[2]'(by rw [initCur.property]; simp)).val = 44 := hsn44
    have hbase : base = 240 := by simp [base, hov, ovOf, Dhcp.usesFile, Dhcp.usesSname]
    have hovI : ovInst = [] := by simp [ovInst, hov, ovOf]
    have hroom241 : 241 ≤ out.val.length := by simp [hov, ovOf, Dhcp.usesFile, Dhcp.usesSname] at hroom; omega
    obtain ⟨r, out', hloop, hl', hpost⟩ :=
      emit_allocated_loop_spec options values af as_ limit .None hopt_len hbounds helen
        options.val.length out initCur 0#usize (by simp) (by simp)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        (fun _ j hj _ => hno_f (by simp [hov, ovOf, Dhcp.usesFile]) j hj)
        (fun _ j hj _ => hno_s (by simp [hov, ovOf, Dhcp.usesSname]) j hj)
    have hcosts0 : allocatedCosts options af as_ (0#usize).val = costs := rfl
    have hareas0 : allocatedAreas options values af as_ (0#usize).val = areas := rfl
    refine ⟨r, out', hloop, hl', ?_⟩
    cases r with
    | Err _ =>
      intro hfit; apply hpost
      simp only [hc0, hc1, hc2, hlimv, hcosts0]; exact ⟨by omega, by omega, by omega⟩
    | Ok len =>
      simp only [hc0, hc1, hc2, hlimv, hcosts0, hareas0] at hpost
      obtain ⟨h0, h1, h2, hlenv, hbo, hbf, hbs, hpres⟩ := hpost
      refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
      · simpa [hovI] using hbo
      · intro h; simp [ovOf, Dhcp.usesFile] at h
      · intro h; simp [ovOf, Dhcp.usesSname] at h
      · intro j hj hcond
        apply hpres j hj
        rcases hcond with h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  | File | Sname | Both =>
    all_goals
      have hb_true : (Dhcp.usesFile (ovOf fixed.overload) || Dhcp.usesSname (ovOf fixed.overload)) = true := by
        rw [hov]; rfl
      have hbase : base = 243 := by simp [base, hb_true]
      have hroom244 : 244 ≤ out.val.length := by simpa [hb_true] using hroom
      rw [hov] at hb_true
      simp only [hb_true, ↓reduceIte, overload_octet_spec, bind_ok]
      set ovByte : U8 := match fixed.overload with | .None => 0#u8 | .File => 1#u8 | .Sname => 2#u8 | .Both => 3#u8
      set initCur0 : Array Usize 3#usize := Array.make 3#usize [dhcp.MIN_MESSAGE, dhcp.FILE_AT, dhcp.SNAME_AT]
      rw [array_idx initCur0 0#usize (by simp), bind_ok, lift, bind_ok]
      have hinit0 : initCur0.val[(0#usize).val]'(by rw [initCur0.property]; simp) = dhcp.MIN_MESSAGE := rfl
      rw [hinit0]
      set ovSl := Array.to_slice (Array.make 1#usize [ovByte])
      have hovSl_len : ovSl.val.length = 1 := by simp [ovSl]
      obtain ⟨i3, out2, htlv, hi3v, hl2, hbytes2, hpres2⟩ :=
        write_tlv_spec out dhcp.MIN_MESSAGE 52#u8 ovSl (by rw [hovSl_len]; omega) (by rw [hmin240, hovSl_len]; omega)
      have hi3v' : i3.val = 243 := by omega
      obtain ⟨cur1, hcur1, hcur1v⟩ := array_update_ok initCur0 0#usize i3 (by simp)
      simp only [ovSl, ovByte, hov] at htlv
      have hstep : (do
          let (i3', out2') ← dhcp.write_tlv out dhcp.MIN_MESSAGE 52#u8 (Array.make 1#usize [ovByte]).to_slice
          let a ← initCur0.update 0#usize i3'
          ok (out2', a)) = ok (out2, cur1) := by
        simp only [ovByte, hov]
        rw [htlv, bind_ok]
        exact (by rw [hcur1, bind_ok] : (do let a ← initCur0.update 0#usize i3; ok (out2, a)) = ok (out2, cur1))
      simp only [ovByte, hov] at hstep
      rw [hstep, bind_ok]
      have hcur1v' : cur1.val = initCur0.val.set 0 i3 := hcur1v
      have hc1_0 : (cur1.val[0]'(by rw [cur1.property]; simp)).val = 243 := by
        simp only [hcur1v', List.getElem_set_self]; exact hi3v'
      have hc1_1 : (cur1.val[1]'(by rw [cur1.property]; simp)).val = 108 := by
        simp only [hcur1v', List.getElem_set_ne (by decide : (0 : Nat) ≠ 1)]; exact hfi108
      have hc1_2 : (cur1.val[2]'(by rw [cur1.property]; simp)).val = 44 := by
        simp only [hcur1v', List.getElem_set_ne (by decide : (0 : Nat) ≠ 2)]; exact hsn44
      obtain ⟨r, out', hloop, hl', hpost⟩ :=
        emit_allocated_loop_spec options values af as_ limit _ hopt_len hbounds helen
          options.val.length out2 cur1 0#usize (by simp) (by simp)
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          (fun h j hj _ => hno_f (by simpa [hov] using h) j hj)
          (fun h j hj _ => hno_s (by simpa [hov] using h) j hj)
      have hcosts0 : allocatedCosts options af as_ (0#usize).val = costs := rfl
      have hareas0 : allocatedAreas options values af as_ (0#usize).val = areas := rfl
      refine ⟨r, out', hloop, by omega, ?_⟩
      cases r with
      | Err _ =>
        intro hfit; apply hpost
        simp only [hc1_0, hc1_1, hc1_2, hlimv, hcosts0]; exact ⟨by omega, by omega, by omega⟩
      | Ok len =>
        simp only [hc1_0, hc1_1, hc1_2, hlimv, hcosts0, hareas0] at hpost
        obtain ⟨h0, h1, h2, hlenv, hbo, hbf, hbs, hpres⟩ := hpost
        refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
        · have hsplit : out'.val.slice 240 len.val = out'.val.slice 240 243 ++ out'.val.slice 243 len.val := by
            apply List.ext_getElem
            · rw [List.length_append, DhcpValues.slice_length _ _ _ (by omega),
                DhcpValues.slice_length _ _ _ (by omega), DhcpValues.slice_length _ _ _ (by omega)]; omega
            · intro j hj1 hj2
              rw [DhcpValues.slice_length _ _ _ (by omega)] at hj1
              by_cases hj : j < 3
              · rw [List.getElem_append_left (by rw [DhcpValues.slice_length _ _ _ (by omega)]; omega)]
                simp [List.slice]
              · rw [List.getElem_append_right (by rw [DhcpValues.slice_length _ _ _ (by omega)]; omega)]
                simp only [List.slice, List.getElem_take, List.getElem_drop]
                have hidx : 240 + j = 243 + (j - (out'.val.slice 240 243).length) := by
                  rw [DhcpValues.slice_length _ _ _ (by omega)]; omega
                simp only [hidx]; rfl
          have hsame : out'.val.slice 240 243 = out2.val.slice 240 243 := by
            apply slice_eq_of_getElem _ _ 240 243 (by omega) (by omega)
            intro j hj1 hj2
            rw [← getElem!_pos out'.val j (by omega), ← getElem!_pos out2.val j (by omega)]
            exact hpres j (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, hj2⟩))))))
          have hslice2 : out2.val.slice 240 243 = out2.val.slice dhcp.MIN_MESSAGE.val i3.val := by
            rw [hmin240, hi3v']
          have hov_eq : tlvBytes (ofW 52#u8) (wire ovSl) = ovInst.flatMap (fun p => tlvBytes p.1 p.2) := by
            simp [ovInst, ovSl, ovByte, hov, ovOf, wire]; rfl
          rw [hsplit, List.map_append, hsame, hslice2, hbytes2, hbo, List.flatMap_append, List.append_assoc, hov_eq]
        · intro hfu
          have := hbf hfu
          have heq : 235 - (108 + costs.2.1) = 127 - costs.2.1 := by omega
          simpa [heq] using this
        · intro hsu
          have := hbs hsu
          have heq : 107 - (44 + costs.2.2) = 63 - costs.2.2 := by omega
          simpa [heq] using this
        · intro j hj hcond
          have h1 : out'.val[j]! = out2.val[j]! := by
            apply hpres j (by omega)
            rcases hcond with h | h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, by omega⟩)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
          rw [h1]
          apply hpres2 j hj
          rcases hcond with h | h | h | h | h <;> omega


end DhcpEncode
