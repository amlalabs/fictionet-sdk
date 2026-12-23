import DhcpEncodeAlloc.One

open Aeneas Aeneas.Std Result
open fictionet_proto_dhcp DhcpArea DhcpSpecFacts DhcpRead DhcpDecode DhcpOptionKind

namespace DhcpEncode

open DhcpEncodeAllocInternal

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
    have hop_at : dhcp.OPTIONS_AT.val = 236 := DhcpRead.options_val
    have hfi_at : dhcp.FILE_AT.val = 108 := DhcpRead.file_val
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
  have hmax65 : dhcp.MAX_MESSAGE.val = 65507 := DhcpRead.max_val
  have hmin240 : dhcp.MIN_MESSAGE.val = 240 := DhcpRead.min_val
  have hfi108 : dhcp.FILE_AT.val = 108 := DhcpRead.file_val
  have hsn44 : dhcp.SNAME_AT.val = 44 := DhcpRead.sname_val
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

theorem emit_allocated_room244
    (fixed : dhcp.Fixed) (options : Slice dhcp.OptionEntry) (values out1 out2 : Slice U8)
    (af1 as1 : Array U8 256#usize) (alen : Usize)
    (hov_ne : fixed.overload ≠ .None)
    (hopt_le : options.val.length ≤ 254)
    (hge240 : 240 ≤ out1.val.length)
    (hea : dhcp.emit_allocated fixed options values af1 as1 out1 = ok (.Ok alen, out2)) :
    244 ≤ out1.val.length := by
  by_contra hlt244
  have hmax65 : dhcp.MAX_MESSAGE.val = 65507 := DhcpRead.max_val
  have hmin240 : dhcp.MIN_MESSAGE.val = 240 := DhcpRead.min_val
  unfold dhcp.emit_allocated at hea
  have hlim1 : (if Slice.len out1 > dhcp.MAX_MESSAGE then ok dhcp.MAX_MESSAGE else ok (Slice.len out1)) = ok (Slice.len out1) := by
    have : ¬ Slice.len out1 > dhcp.MAX_MESSAGE := by
      change ¬ dhcp.MAX_MESSAGE.val < out1.val.length; omega
    simp [this]
  have hb_true : (Dhcp.usesFile (ovOf fixed.overload) || Dhcp.usesSname (ovOf fixed.overload)) = true := by
    cases hov : fixed.overload with
    | None => exact absurd hov hov_ne
    | File => rfl | Sname => rfl | Both => rfl
  dsimp only at hea
  rw [hlim1, bind_ok, overload_file_spec, bind_ok, overload_sname_spec, bind_ok, hb_true] at hea
  simp only [↓reduceIte, overload_octet_spec, bind_ok] at hea
  set initCur0 : Array Usize 3#usize := Array.make 3#usize [dhcp.MIN_MESSAGE, dhcp.FILE_AT, dhcp.SNAME_AT]
  have hinit0 : initCur0.val[(0#usize).val]'(by simp [initCur0]) = dhcp.MIN_MESSAGE := rfl
  rw [array_idx initCur0 0#usize (by simp), bind_ok, hinit0, lift, bind_ok] at hea
  obtain ⟨⟨out2_a, cur1⟩, hsub, hlp⟩ := bind_eq_ok hea
  obtain ⟨⟨i3, out2'⟩, htlv, hsub⟩ := bind_eq_ok hsub
  have ⟨hroom243, hl2⟩ := write_tlv_of_ok _ _ _ _ _ _ htlv
  have hlen243 : out1.val.length = 243 := by simp [hmin240] at hroom243; omega
  have hi3v : i3.val = 243 := by
    have hch_pos : ∀ (ch : Slice U8), ch.val.length = 1 →
        dhcp.write_tlv out1 dhcp.MIN_MESSAGE 52#u8 ch = ok (i3, out2') → i3.val = 243 := by
      intro ch hchl ht
      obtain ⟨i3', out2'', htlv_sp, hi3'v, -, -, -⟩ :=
        write_tlv_spec out1 dhcp.MIN_MESSAGE 52#u8 ch (by omega) (by rw [hmin240]; omega)
      rw [htlv_sp, Result.ok.injEq, Prod.mk.injEq] at ht
      rw [← ht.1]; omega
    exact hch_pos _ (by simp) htlv
  obtain ⟨cur1', hcur1, hcur1v⟩ := array_update_ok initCur0 0#usize i3 (by simp)
  simp only [uncurry_apply_pair] at hsub hlp
  rw [hcur1, bind_ok, Result.ok.injEq, Prod.mk.injEq] at hsub
  obtain ⟨rfl, rfl⟩ := hsub
  have hcur_mono : ∀ (k : Nat) (buf : Slice U8) (cur : Array Usize 3#usize) (i : Usize) r' out'',
      options.val.length - i.val = k → i.val ≤ options.val.length →
      buf.val.length = 243 → 243 ≤ (cur.val[0]'(by rw [cur.property]; simp)).val →
      dhcp.emit_allocated_loop options values af1 as1 buf (Slice.len out1) cur fixed.overload i = ok (r', out'') →
      ∃ e, r' = .Err e := by
    intro k; induction k with
    | zero =>
      intro buf cur i r' out'' hk hi hbl hc0 hlp
      rw [dhcp.emit_allocated_loop] at hlp
      have hnot : ¬ (i < Slice.len options) := by change ¬ (i.val < options.val.length); omega
      simp only [hnot, ↓reduceIte, array_idx cur 0#usize (by simp), bind_ok] at hlp
      obtain ⟨_, hm, -⟩ := bind_eq_ok hlp
      set c0 := cur.val[(0#usize).val]'(by rw [cur.property]; simp)
      have hc0_eq : c0.val = (cur.val[0]'(by rw [cur.property]; simp)).val := rfl
      have hnone : buf[c0]? = none := List.getElem?_eq_none (by omega)
      simp only [Slice.index_mut_usize, Slice.index_usize, hnone] at hm
      obtain ⟨_, hfail, -⟩ := bind_eq_ok hm
      exact absurd hfail (fail_ne_ok _ _)
    | succ k ih =>
      intro buf cur i r' out'' hk hi hbl hc0 hlp
      have hlt : i.val < options.val.length := by omega
      have hlt_u : i < Slice.len options := hlt
      rw [dhcp.emit_allocated_loop] at hlp
      simp only [hlt_u, ↓reduceIte, slice_idx options i hlt, bind_ok] at hlp
      split at hlp
      · rw [array_idx af1 i (by simp; omega), bind_ok, lift, bind_ok,
          array_idx as1 i (by simp; omega), bind_ok, lift, bind_ok] at hlp
        obtain ⟨⟨r1, cur1, buf1⟩, h1, hlp⟩ := bind_eq_ok hlp
        simp only [uncurry_apply_pair] at hlp
        cases r1 with
        | Err e =>
          simp only [Library.result_branch_err, bind_ok, Library.result_residual_same,
            Result.ok.injEq, Prod.mk.injEq] at hlp
          exact ⟨e, hlp.1.symm⟩
        | Ok u =>
          cases u
          simp only [Library.result_branch_ok, bind_ok] at hlp
          obtain ⟨i6, hi6, hi6v⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
          have hi6v' : i6.val = i.val + 1 := by simpa using hi6v
          rw [hi6, bind_ok] at hlp
          have hmono1 := emit_one_allocated_preserves_243 _ _ _ _ _ _ _ _ _
            (by simpa using hlen243) hbl hc0 h1
          exact ih buf1 cur1 i6 r' out'' (by omega) (by omega) hmono1.1 hmono1.2 hlp
      · obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        have hi2v' : i2.val = i.val + 1 := by simpa using hi2v
        rw [hi2, bind_ok] at hlp
        exact ih buf cur i2 r' out'' (by omega) (by omega) hbl hc0 hlp
  have h0u : (0#usize).val = 0 := rfl
  have ⟨e, he⟩ := hcur_mono options.val.length out2' cur1' 0#usize (.Ok alen) out2 (by simp) (by simp)
    (by omega) (by simp only [hcur1v, h0u, List.getElem_set_self]; omega) hlp
  cases he

end DhcpEncode
