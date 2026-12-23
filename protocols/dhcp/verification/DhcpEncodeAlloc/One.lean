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
  have hfi_at : dhcp.FILE_AT.val = 108 := DhcpRead.file_val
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
  have hop_at : dhcp.OPTIONS_AT.val = 236 := DhcpRead.options_val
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


namespace DhcpEncodeAllocInternal
theorem allocatedCosts_step (options : Slice dhcp.OptionEntry)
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


end DhcpEncodeAllocInternal
open DhcpEncodeAllocInternal

theorem emit_one_allocated_preserves_243
    (e : dhcp.OptionEntry) (values : Slice U8) (fi si : Usize)
    (cur : Array Usize 3#usize) (lim : Usize) (buf : Slice U8)
    (cur1 : Array Usize 3#usize) (buf1 : Slice U8)
    (hlim : lim.val = 243) (hbl : buf.val.length = 243)
    (hc0 : 243 ≤ (cur.val[0]'(by rw [cur.property]; simp)).val)
    (h1 : dhcp.emit_one_allocated e values fi si cur lim buf = ok (.Ok (), cur1, buf1)) :
    buf1.val.length = 243 ∧ 243 ≤ (cur1.val[0]'(by rw [cur1.property]; simp)).val := by
  unfold dhcp.emit_one_allocated at h1
  obtain ⟨_, -, h1⟩ := bind_eq_ok h1
  obtain ⟨val, -, h1⟩ := bind_eq_ok h1
  obtain ⟨_, -, h1⟩ := bind_eq_ok h1
  obtain ⟨_, -, h1⟩ := bind_eq_ok h1
  obtain ⟨df, -, h1⟩ := bind_eq_ok h1
  obtain ⟨rem1, -, h1⟩ := bind_eq_ok h1
  obtain ⟨ds, -, h1⟩ := bind_eq_ok h1
  obtain ⟨ol, -, h1⟩ := bind_eq_ok h1
  split at h1
  · obtain ⟨need, -, h1⟩ := bind_eq_ok h1
    obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (Usize.sub_spec (x := lim) (y := 1#usize) (by change 1 ≤ lim.val; omega))
    have hi2v' : i2.val = 242 := by have h := hi2v.1; change i2.val = lim.val - 1 at h; omega
    rw [hi2, bind_ok, array_idx cur 0#usize (by simp), bind_ok] at h1
    obtain ⟨_, hsub, -⟩ := bind_eq_ok h1
    set c0 := cur.val[(0#usize).val]'(by rw [cur.property]; simp)
    have hc0_eq : c0.val = (cur.val[0]'(by rw [cur.property]; simp)).val := rfl
    have hlt_sub : i2.val < c0.val := by omega
    simp only [HSub.hSub, UScalar.sub, hlt_sub, ↓reduceIte] at hsub
    exact absurd hsub (fail_ne_ok _ _)
  · have hs_step : ∀ (P : Prop) [Decidable P] (b0 : Slice U8) (c0 : Array Usize 3#usize) (off : Usize),
        b0.val.length = 243 → 243 ≤ (c0.val[0]'(by rw [c0.property]; simp)).val →
        (if P then do
           let i8 ← ds + 2#usize
           let i9 ← dhcp.FILE_AT - 1#usize
           let i10 ← Array.index_usize c0 2#usize
           let i11 ← i9 - i10
           if i8 > i11 then ok ((core.result.Result.Err dhcp.EncodeError.NoRoom : core.result.Result Unit dhcp.EncodeError), c0, b0)
           else do
             let s2 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) val { start := off, «end» := e.len }
             let (i12, b_2) ← dhcp.write_tlv b0 i10 e.code s2
             let c_2 ← Array.update c0 2#usize i12
             ok ((core.result.Result.Ok () : core.result.Result Unit dhcp.EncodeError), c_2, b_2)
         else ok ((core.result.Result.Ok () : core.result.Result Unit dhcp.EncodeError), c0, b0)) =
          ok ((core.result.Result.Ok () : core.result.Result Unit dhcp.EncodeError), cur1, buf1) →
        buf1.val.length = 243 ∧ 243 ≤ (cur1.val[0]'(by rw [cur1.property]; simp)).val := by
      intro P _ b0 c0 off hb0 hc0' hs_h
      split at hs_h
      · obtain ⟨_, -, hs_h⟩ := bind_eq_ok hs_h
        obtain ⟨_, -, hs_h⟩ := bind_eq_ok hs_h
        rw [array_idx c0 2#usize (by simp), bind_ok] at hs_h
        obtain ⟨_, -, hs_h⟩ := bind_eq_ok hs_h
        split at hs_h
        · simp only [Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at hs_h
        · obtain ⟨s2, -, hs_h⟩ := bind_eq_ok hs_h
          obtain ⟨⟨i12, b_2⟩, ht2, hs_h⟩ := bind_eq_ok hs_h
          have hlb2 := (write_tlv_of_ok _ _ _ _ _ _ ht2).2
          obtain ⟨c_2, hc_2, hc_2v⟩ := array_update_ok c0 2#usize i12 (by simp)
          simp only [uncurry_apply_pair] at hs_h
          rw [hc_2, bind_ok, Result.ok.injEq, Prod.mk.injEq] at hs_h
          obtain ⟨-, rfl, rfl⟩ := hs_h
          refine ⟨by omega, ?_⟩
          simp only [hc_2v, List.getElem_set_ne (by show (2#usize).val ≠ 0; decide)]; exact hc0'
      · rw [Result.ok.injEq, Prod.mk.injEq] at hs_h
        obtain ⟨-, rfl, rfl⟩ := hs_h; exact ⟨hb0, hc0'⟩
    split at h1
    · obtain ⟨_, -, h1⟩ := bind_eq_ok h1
      obtain ⟨_, -, h1⟩ := bind_eq_ok h1
      rw [array_idx cur 1#usize (by simp), bind_ok] at h1
      obtain ⟨_, -, h1⟩ := bind_eq_ok h1
      split at h1
      · simp only [Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at h1
      · obtain ⟨i6', -, h1⟩ := bind_eq_ok h1
        obtain ⟨s, -, h1⟩ := bind_eq_ok h1
        obtain ⟨⟨i7, b_1⟩, ht1, h1⟩ := bind_eq_ok h1
        have hlb1 := (write_tlv_of_ok _ _ _ _ _ _ ht1).2
        obtain ⟨_, bk1, hmut1, -, hbk1⟩ := array_index_mut_ok cur 1#usize (by simp)
        simp only [uncurry_apply_pair, hmut1, bind_ok] at h1
        exact hs_step _ b_1 (bk1 i7) i6' (by omega)
          (by simp only [hbk1, List.getElem_set_ne (by show (1#usize).val ≠ 0; decide)]; exact hc0) h1
    · split at h1
      · obtain ⟨_, -, h1⟩ := bind_eq_ok h1
        obtain ⟨_, -, h1⟩ := bind_eq_ok h1
        rw [array_idx cur 2#usize (by simp), bind_ok] at h1
        obtain ⟨_, -, h1⟩ := bind_eq_ok h1
        split at h1
        · simp only [Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at h1
        · obtain ⟨i6', -, h1⟩ := bind_eq_ok h1
          obtain ⟨s2, -, h1⟩ := bind_eq_ok h1
          obtain ⟨⟨i7, b_2⟩, ht2, h1⟩ := bind_eq_ok h1
          have hlb2 := (write_tlv_of_ok _ _ _ _ _ _ ht2).2
          obtain ⟨c_2, hc_2, hc_2v⟩ := array_update_ok cur 2#usize i7 (by simp)
          simp only [uncurry_apply_pair] at h1
          rw [hc_2, bind_ok, Result.ok.injEq, Prod.mk.injEq] at h1
          obtain ⟨-, rfl, rfl⟩ := h1
          refine ⟨by omega, ?_⟩
          simp only [hc_2v, List.getElem_set_ne (by show (2#usize).val ≠ 0; decide)]; exact hc0
      · rw [Result.ok.injEq, Prod.mk.injEq] at h1
        obtain ⟨-, rfl, rfl⟩ := h1; exact ⟨hbl, hc0⟩

end DhcpEncode
