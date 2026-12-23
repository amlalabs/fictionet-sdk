import DhcpEncodeBase.Prefix

open Aeneas Aeneas.Std Result
open fictionet_proto_dhcp DhcpArea DhcpSpecFacts DhcpRead DhcpDecode DhcpOptionKind

namespace DhcpEncode

open DhcpEncodeBaseInternal

theorem write_header_bytes_spec (fixed : dhcp.Fixed) (sname file out : Slice U8)
    (hlen : 240 ≤ out.val.length)
    (hsname : Dhcp.usesSname (ovOf fixed.overload) = false → sname.val.length ≤ 63)
    (hfile : Dhcp.usesFile (ovOf fixed.overload) = false → file.val.length ≤ 127) :
    ∃ out', dhcp.write_header_bytes fixed sname file out = ok out' ∧
      out'.val.length = out.val.length ∧
      HeaderWritten fixed sname file out'.val ∧
      (∀ j (_ : j < out.val.length), 240 ≤ j → out'.val[j]! = out.val[j]!) := by
  obtain ⟨o11, ho11_eval, hl11', hhdr11, hpres11⟩ := write_header_prefix28 fixed.header out hlen
  have hch_at : dhcp.CHADDR_AT.val = 28 := DhcpRead.chaddr_val
  have hsn_at : dhcp.SNAME_AT.val = 44 := DhcpRead.sname_val
  have hfi_at : dhcp.FILE_AT.val = 108 := DhcpRead.file_val
  have hop_at : dhcp.OPTIONS_AT.val = 236 := DhcpRead.options_val
  obtain ⟨s, back, hmut, hsv, hback⟩ :=
    DhcpValues.range_index_mut o11 dhcp.CHADDR_AT dhcp.SNAME_AT (by omega) (by omega)
  have hs_len : s.val.length = (Array.to_slice fixed.chaddr).val.length := by
    rw [hsv, DhcpValues.slice_length _ _ _ (by omega), Array.val_to_slice, fixed.chaddr.property]
    simp [hch_at, hsn_at]
  have hcopy := copy_from_slice_ok s (Array.to_slice fixed.chaddr) hs_len
  obtain ⟨o12, ho12_eq⟩ : ∃ x, x = back (Array.to_slice fixed.chaddr) := ⟨_, rfl⟩
  have ho12v : o12.val = o11.val.take 28 ++ fixed.chaddr.val ++ o11.val.drop 44 := by
    have h1 := hback (Array.to_slice fixed.chaddr)
    rw [← ho12_eq, Array.val_to_slice, hch_at] at h1
    rw [h1, setSlice_eq_append _ _ 28 (by rw [fixed.chaddr.property]; simp; omega)]
    rw [fixed.chaddr.property]; simp
  have hl12 : o12.val.length = out.val.length := by
    rw [ho12v, List.length_append, List.length_append, List.length_take, List.length_drop,
      fixed.chaddr.property]; simp; omega
  obtain ⟨s3, back1, hmut1, hs3v, hback1⟩ :=
    DhcpValues.range_index_mut o12 dhcp.SNAME_AT dhcp.OPTIONS_AT (by omega) (by omega)
  obtain ⟨s4, hs4, hs4v⟩ := slice_fill_ok s3 0#u8
  have hs3_len : s3.val.length = 192 := by
    rw [hs3v, DhcpValues.slice_length _ _ _ (by omega)]; omega
  obtain ⟨o12z, ho12z_eq⟩ : ∃ x, x = back1 s4 := ⟨_, rfl⟩
  have ho12zv : o12z.val = o12.val.take 44 ++ List.replicate 192 0#u8 ++ o12.val.drop 236 := by
    have h1 := hback1 s4
    rw [← ho12z_eq, hs4v, hs3_len, hsn_at] at h1
    rw [h1, setSlice_eq_append _ _ 44 (by rw [List.length_replicate]; omega), List.length_replicate]
  have hl12z : o12z.val.length = out.val.length := by
    rw [ho12zv, List.length_append, List.length_append, List.length_take, List.length_replicate,
      List.length_drop]; omega
  have ho12z_zero : ∀ p q, 44 ≤ p → p ≤ q → q ≤ 236 →
      o12z.val.slice p q = List.replicate (q - p) 0#u8 := by
    intro p q hp hpq hq
    apply List.ext_getElem
    · rw [DhcpValues.slice_length _ _ _ (by omega), List.length_replicate]
    · intro j hj1 hj2
      rw [List.length_replicate] at hj2
      simp only [List.slice, List.getElem_take, List.getElem_drop, List.getElem_replicate]
      rw [← getElem!_pos _ _ (by omega), ho12zv,
        getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_replicate, List.length_drop]; omega),
        List.getElem_append_left (by rw [List.length_append, List.length_take, List.length_replicate]; omega),
        List.getElem_append_right (by rw [List.length_take]; omega),
        List.getElem_replicate]
  -- sname branch
  have hstep_sn : ∃ o13,
      (if Dhcp.usesSname (ovOf fixed.overload) = true then ok o12z
       else do
         let i := Slice.len sname
         let i1 ← dhcp.SNAME_AT + i
         let (s5, back2) ← core.slice.index.Slice.index_mut
           (core.slice.index.SliceIndexRangeUsizeSlice U8) o12z
           { start := dhcp.SNAME_AT, «end» := i1 }
         let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s5 sname
         ok (back2 s6)) = ok o13 ∧
      o13.val.length = out.val.length ∧
      o13.val.take 44 = o12z.val.take 44 ∧
      o13.val.drop 108 = o12z.val.drop 108 ∧
      (Dhcp.usesSname (ovOf fixed.overload) = false →
        o13.val.slice 44 108 = sname.val ++ List.replicate (64 - sname.val.length) 0#u8) := by
    cases hsu : Dhcp.usesSname (ovOf fixed.overload) with
    | true => exact ⟨o12z, rfl, hl12z, rfl, rfl, fun h => by cases h⟩
    | false =>
      have hsn_le := hsname hsu
      have hzero_sn : o12z.val.slice (44 + sname.val.length) 108 =
          List.replicate (108 - 44 - sname.val.length) 0#u8 := by
        have hz := ho12z_zero (44 + sname.val.length) 108 (by omega) (by omega) (by omega)
        have hsub : 108 - (44 + sname.val.length) = 108 - 44 - sname.val.length := by omega
        rwa [hsub] at hz
      obtain ⟨o13, ho13, hl13, hpre, hsuf, hsl⟩ := copy_text_field_step o12z sname dhcp.SNAME_AT 108
        (by omega) (by omega) (by rw [hsn_at]; exact hzero_sn)
      rw [hsn_at] at hpre hsl
      exact ⟨o13, by simpa only [Bool.false_eq_true, ↓reduceIte] using ho13,
        by omega, hpre, hsuf, fun _ => hsl⟩
  obtain ⟨o13, ho13, hl13, ho13_pre, ho13_suf, ho13_sn⟩ := hstep_sn
  -- file branch
  have hstep_fi : ∃ o14,
      (if Dhcp.usesFile (ovOf fixed.overload) = true then ok o13
       else do
         let i := Slice.len file
         let i1 ← dhcp.FILE_AT + i
         let (s5, back2) ← core.slice.index.Slice.index_mut
           (core.slice.index.SliceIndexRangeUsizeSlice U8) o13
           { start := dhcp.FILE_AT, «end» := i1 }
         let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s5 file
         ok (back2 s6)) = ok o14 ∧
      o14.val.length = out.val.length ∧
      o14.val.take 108 = o13.val.take 108 ∧
      o14.val.drop 236 = o13.val.drop 236 ∧
      (Dhcp.usesFile (ovOf fixed.overload) = false →
        o14.val.slice 108 236 = file.val ++ List.replicate (128 - file.val.length) 0#u8) := by
    cases hfu : Dhcp.usesFile (ovOf fixed.overload) with
    | true => exact ⟨o13, rfl, hl13, rfl, rfl, fun h => by cases h⟩
    | false =>
      have hfi_le := hfile hfu
      have hzero_fi : o13.val.slice (108 + file.val.length) 236 =
          List.replicate (128 - file.val.length) 0#u8 := by
        have hsame : o13.val.slice (108 + file.val.length) 236 =
            o12z.val.slice (108 + file.val.length) 236 := by
          simp only [List.slice]
          have h1 : o13.val.drop (108 + file.val.length) = (o13.val.drop 108).drop file.val.length := by
            rw [List.drop_drop]
          have h2 : o12z.val.drop (108 + file.val.length) = (o12z.val.drop 108).drop file.val.length := by
            rw [List.drop_drop]
          rw [h1, h2, ho13_suf]
        rw [hsame]
        have hz := ho12z_zero (108 + file.val.length) 236 (by omega) (by omega) (by omega)
        have hsub : 236 - (108 + file.val.length) = 128 - file.val.length := by omega
        rwa [hsub] at hz
      obtain ⟨o14, ho14, hl14, hpre, hsuf, hsl⟩ := copy_text_field_step o13 file dhcp.FILE_AT 236
        (by omega) (by omega) (by rw [hfi_at]; exact hzero_fi)
      rw [hfi_at] at hpre hsl
      exact ⟨o14, by simpa only [Bool.false_eq_true, ↓reduceIte] using ho14,
        by omega, hpre, hsuf, fun _ => hsl⟩
  obtain ⟨o14, ho14, hl14, ho14_pre, ho14_suf, ho14_fi⟩ := hstep_fi
  obtain ⟨o18, hck_eval, hl18, hck_slice, hck_pre_sl, hck_pres⟩ := write_cookie_step o14 (by omega)
  have heval : dhcp.write_header_bytes fixed sname file out = ok o18 := by
    unfold dhcp.write_header_bytes
    obtain ⟨o1, ho1, hrest⟩ := bind_eq_ok ho11_eval
    obtain ⟨o2, ho2, hrest⟩ := bind_eq_ok hrest
    obtain ⟨o3, ho3, hrest⟩ := bind_eq_ok hrest
    obtain ⟨o4, ho4, hrest⟩ := bind_eq_ok hrest
    obtain ⟨o5, ho5, hrest⟩ := bind_eq_ok hrest
    obtain ⟨o6, ho6, hrest⟩ := bind_eq_ok hrest
    obtain ⟨o7, ho7, hrest⟩ := bind_eq_ok hrest
    obtain ⟨o8, ho8, hrest⟩ := bind_eq_ok hrest
    obtain ⟨o9, ho9, hrest⟩ := bind_eq_ok hrest
    obtain ⟨o10, ho10, ho11⟩ := bind_eq_ok hrest
    rw [ho1, bind_ok, ho2, bind_ok, ho3, bind_ok, ho4, bind_ok, ho5, bind_ok,
      ho6, bind_ok, ho7, bind_ok, ho8, bind_ok, ho9, bind_ok, ho10, bind_ok, ho11, bind_ok]
    simp only [Slice.index_mut_SliceIndexRangeUsizeSliceInst] at hmut hmut1 ho13 ho14 ⊢
    simp [hmut, lift, hcopy, ← ho12_eq, hmut1, hs4, overload_sname_spec,
      ← ho12z_eq, ho13, overload_file_spec, ho14, hck_eval]
  rw [heval]
  have htake_eq : ∀ (l1 l2 : List U8) (k j : Nat), j < k → (hl1 : j < l1.length) → (hl2 : j < l2.length) →
      l1.take k = l2.take k → l1[j]'hl1 = l2[j]'hl2 := by
    intro l1 l2 k j hjk hl1 hl2 htk
    have := congrArg (fun l => l[j]?) htk
    rw [List.getElem?_take_of_lt hjk, List.getElem?_take_of_lt hjk,
      List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2, Option.some.injEq] at this
    exact this
  have hpre28 : ∀ j (_ : j < 28), o18.val[j]! = o11.val[j]! := by
    intro j hj
    have h18 : o18.val[j]! = o14.val[j]! := hck_pres j (by omega) (Or.inl (by omega))
    have h14 : o14.val[j]! = o13.val[j]! := by
      rw [getElem!_pos o14.val j (by omega), getElem!_pos o13.val j (by omega)]
      exact htake_eq o14.val o13.val 108 j (by omega) (by omega) (by omega) ho14_pre
    have h13 : o13.val[j]! = o12z.val[j]! := by
      rw [getElem!_pos o13.val j (by omega), getElem!_pos o12z.val j (by omega)]
      exact htake_eq o13.val o12z.val 44 j (by omega) (by omega) (by omega) ho13_pre
    rw [h18, h14, h13, ho12zv,
      getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_replicate, List.length_drop]; omega),
      List.getElem_append_left (by rw [List.length_append, List.length_take, List.length_replicate]; omega),
      List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take,
      ← getElem!_pos o12.val j (by omega), ho12v,
      getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_drop, fixed.chaddr.property]; simp; omega),
      List.getElem_append_left (by rw [List.length_append, List.length_take, fixed.chaddr.property]; simp; omega),
      List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take,
      ← getElem!_pos o11.val j (by omega)]
  refine ⟨o18, rfl, by omega, ⟨by omega, ?_, ?_, ?_, ?_, hck_slice⟩, ?_⟩
  · exact headerIs_of_agree28 fixed.header o18.val o11.val (by omega) (by omega) hpre28 hhdr11
  · -- chaddr
    rw [hck_pre_sl 28 44 (by omega)]
    have h1 : o14.val.slice 28 44 = o12.val.slice 28 44 := by
      apply slice_eq_of_getElem _ _ 28 44 (by omega) (by omega)
      intro j hj1 hj2
      have ha : o14.val[j]'(by omega) = o13.val[j]'(by omega) :=
        htake_eq o14.val o13.val 108 j (by omega) (by omega) (by omega) ho14_pre
      have hb : o13.val[j]'(by omega) = o12z.val[j]'(by omega) :=
        htake_eq o13.val o12z.val 44 j (by omega) (by omega) (by omega) ho13_pre
      rw [ha, hb, ← getElem!_pos _ _ (by omega), ho12zv,
        getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_replicate, List.length_drop]; omega),
        List.getElem_append_left (by rw [List.length_append, List.length_take, List.length_replicate]; omega),
        List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take]
    rw [h1, ho12v]
    have hm := slice_append_mid (o11.val.take 28) fixed.chaddr.val (o11.val.drop 44)
    have hlt28 : (o11.val.take 28).length = 28 := by rw [List.length_take]; omega
    have hch16 : fixed.chaddr.val.length = 16 := fixed.chaddr.property
    simpa only [hlt28, hch16] using hm
  · -- sname_text
    intro hov
    have hsf : Dhcp.usesSname (ovOf fixed.overload) = false := by
      rcases hov with h | h <;> rw [h] <;> rfl
    rw [hck_pre_sl 44 108 (by omega)]
    have h1 : o14.val.slice 44 108 = o13.val.slice 44 108 := by
      apply slice_eq_of_getElem _ _ 44 108 (by omega) (by omega)
      intro j hj1 hj2
      exact htake_eq o14.val o13.val 108 j (by omega) (by omega) (by omega) ho14_pre
    rw [h1]; exact ho13_sn hsf
  · -- file_text
    intro hov
    have hff : Dhcp.usesFile (ovOf fixed.overload) = false := by
      rcases hov with h | h <;> rw [h] <;> rfl
    rw [hck_pre_sl 108 236 (by omega)]
    exact ho14_fi hff
  · -- tail preserved for j ≥ 240
    intro j hj hge
    have h18 : o18.val[j]! = o14.val[j]! := hck_pres j (by omega) (Or.inr hge)
    have h14 : o14.val[j]! = o13.val[j]! := by
      have := congrArg (fun l => l[j - 236]?) ho14_suf
      rw [List.getElem?_drop, List.getElem?_drop,
        List.getElem?_eq_getElem (by omega : 236 + (j - 236) < o14.val.length),
        List.getElem?_eq_getElem (by omega : 236 + (j - 236) < o13.val.length),
        Option.some.injEq] at this
      have heq : 236 + (j - 236) = j := by omega
      rw [getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega)]
      simpa only [heq] using this
    have h13 : o13.val[j]! = o12z.val[j]! := by
      have := congrArg (fun l => l[j - 108]?) ho13_suf
      rw [List.getElem?_drop, List.getElem?_drop,
        List.getElem?_eq_getElem (by omega : 108 + (j - 108) < o13.val.length),
        List.getElem?_eq_getElem (by omega : 108 + (j - 108) < o12z.val.length),
        Option.some.injEq] at this
      have heq : 108 + (j - 108) = j := by omega
      rw [getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega)]
      simpa only [heq] using this
    have h12z : o12z.val[j]! = o12.val[j]! := by
      rw [ho12zv, getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_replicate, List.length_drop]; omega),
        List.getElem_append_right (by rw [List.length_append, List.length_take, List.length_replicate]; omega)]
      simp only [List.length_append, List.length_take, List.length_replicate,
        Nat.min_eq_left (by omega : 44 ≤ o12.val.length), List.getElem_drop]
      have heq : 236 + (j - (44 + 192)) = j := by omega
      simp only [heq]
      rw [← getElem!_pos o12.val j (by omega)]
    have h12 : o12.val[j]! = o11.val[j]! := by
      rw [ho12v, getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_drop, fixed.chaddr.property]; simp; omega),
        List.getElem_append_right (by rw [List.length_append, List.length_take, fixed.chaddr.property]; simp; omega)]
      simp only [List.length_append, List.length_take, fixed.chaddr.property,
        Nat.min_eq_left (by omega : 28 ≤ o11.val.length), List.getElem_drop]
      have heq : 44 + (j - (28 + (16#usize : Usize).val)) = j := by
        change 44 + (j - (28 + 16)) = j; omega
      simp only [heq]
      rw [← getElem!_pos o11.val j (by omega)]
    rw [h18, h14, h13, h12z, h12, hpres11 j hj (by omega)]

/-- Preconditions checked by `write_fixed`. -/
structure FixedInputsOk (fixed : dhcp.Fixed) (sname file out : Slice U8) : Prop where
  room : 240 ≤ out.val.length
  op : fixed.header.op.val = 1 ∨ fixed.header.op.val = 2
  hlen : fixed.header.hlen.val ≤ 16
  sname : Dhcp.usesSname (ovOf fixed.overload) = false → sname.val.length ≤ 63 ∧ 0 ∉ wire sname
  file : Dhcp.usesFile (ovOf fixed.overload) = false → file.val.length ≤ 127 ∧ 0 ∉ wire file

theorem write_fixed_spec (fixed : dhcp.Fixed) (sname file out : Slice U8) :
    ∃ r out', dhcp.write_fixed fixed sname file out = ok (r, out') ∧
      out'.val.length = out.val.length ∧
      match r with
      | .Ok () => FixedInputsOk fixed sname file out ∧
          HeaderWritten fixed sname file out'.val ∧
          (∀ j (_ : j < out.val.length), 240 ≤ j → out'.val[j]! = out.val[j]!)
      | .Err _ => ¬ FixedInputsOk fixed sname file out := by
  unfold dhcp.write_fixed
  have hmin : dhcp.MIN_MESSAGE.val = 240 := DhcpRead.min_val
  by_cases h1 : Slice.len out < dhcp.MIN_MESSAGE
  · have hlt : out.val.length < 240 := by
      have := (UScalar.lt_equiv _ _).mp h1; rw [hmin] at this; exact this
    simp only [h1, ↓reduceIte]
    exact ⟨_, out, rfl, rfl, fun hf => by have := hf.room; omega⟩
  have hroom : 240 ≤ out.val.length := by
    have : ¬ out.val.length < dhcp.MIN_MESSAGE.val := fun h => h1 ((UScalar.lt_equiv _ _).mpr h)
    omega
  simp only [h1, ↓reduceIte, known_op_spec, bind_ok]
  by_cases hop : fixed.header.op.val = 1 ∨ fixed.header.op.val = 2
  · simp only [hop, decide_true, ↓reduceIte]
    by_cases hh : fixed.header.hlen > 16#u8
    · have hgt : 16 < fixed.header.hlen.val := hh
      simp only [hh, ↓reduceIte]
      exact ⟨_, out, rfl, rfl, fun hf => by have := hf.hlen; omega⟩
    have hhle : fixed.header.hlen.val ≤ 16 := by
      have : ¬ 16 < fixed.header.hlen.val := hh; omega
    simp only [hh, ↓reduceIte, overload_sname_spec, bind_ok]
    cases hsu : Dhcp.usesSname (ovOf fixed.overload) with
    | true =>
      simp only [↓reduceIte, overload_file_spec, bind_ok]
      cases hfu : Dhcp.usesFile (ovOf fixed.overload) with
      | true =>
        simp only [↓reduceIte]
        obtain ⟨out', hout', hlen', hhdr, htail⟩ := write_header_bytes_spec fixed sname file out hroom
          (fun h => by rw [hsu] at h; cases h) (fun h => by rw [hfu] at h; cases h)
        rw [hout', bind_ok]
        exact ⟨_, out', rfl, hlen', ⟨hroom, hop, hhle, (fun h => by rw [hsu] at h; cases h),
          (fun h => by rw [hfu] at h; cases h)⟩, hhdr, htail⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hfl : Slice.len file > 127#usize
        · have hgt : 127 < file.val.length := hfl
          simp only [hfl, ↓reduceIte]
          exact ⟨_, out, rfl, rfl, fun hf => by have := (hf.file hfu).1; omega⟩
        have hfle : file.val.length ≤ 127 := by
          have : ¬ 127 < file.val.length := hfl; omega
        simp only [hfl, ↓reduceIte, no_nul_spec, bind_ok]
        by_cases hfn : 0 ∉ wire file
        · simp only [decide_eq_true hfn, ↓reduceIte]
          obtain ⟨out', hout', hlen', hhdr, htail⟩ := write_header_bytes_spec fixed sname file out hroom
            (fun h => by rw [hsu] at h; cases h) (fun _ => hfle)
          rw [hout', bind_ok]
          exact ⟨_, out', rfl, hlen', ⟨hroom, hop, hhle, (fun h => by rw [hsu] at h; cases h),
            (fun _ => ⟨hfle, hfn⟩)⟩, hhdr, htail⟩
        · simp only [decide_eq_false hfn, Bool.false_eq_true, ↓reduceIte]
          exact ⟨_, out, rfl, rfl, fun hf => hfn (hf.file hfu).2⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hsl : Slice.len sname > 63#usize
      · have hgt : 63 < sname.val.length := hsl
        simp only [hsl, ↓reduceIte]
        exact ⟨_, out, rfl, rfl, fun hf => by have := (hf.sname hsu).1; omega⟩
      have hsle : sname.val.length ≤ 63 := by
        have : ¬ 63 < sname.val.length := hsl; omega
      simp only [hsl, ↓reduceIte, no_nul_spec, bind_ok]
      by_cases hsn : 0 ∉ wire sname
      · simp only [decide_eq_true hsn, ↓reduceIte, overload_file_spec, bind_ok]
        cases hfu : Dhcp.usesFile (ovOf fixed.overload) with
        | true =>
          simp only [↓reduceIte]
          obtain ⟨out', hout', hlen', hhdr, htail⟩ := write_header_bytes_spec fixed sname file out hroom
            (fun _ => hsle) (fun h => by rw [hfu] at h; cases h)
          rw [hout', bind_ok]
          exact ⟨_, out', rfl, hlen', ⟨hroom, hop, hhle, (fun _ => ⟨hsle, hsn⟩),
            (fun h => by rw [hfu] at h; cases h)⟩, hhdr, htail⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hfl : Slice.len file > 127#usize
          · have hgt : 127 < file.val.length := hfl
            simp only [hfl, ↓reduceIte]
            exact ⟨_, out, rfl, rfl, fun hf => by have := (hf.file hfu).1; omega⟩
          have hfle : file.val.length ≤ 127 := by
            have : ¬ 127 < file.val.length := hfl; omega
          simp only [hfl, ↓reduceIte]
          by_cases hfn : 0 ∉ wire file
          · simp only [decide_eq_true hfn, ↓reduceIte]
            obtain ⟨out', hout', hlen', hhdr, htail⟩ := write_header_bytes_spec fixed sname file out hroom
              (fun _ => hsle) (fun _ => hfle)
            rw [hout', bind_ok]
            exact ⟨_, out', rfl, hlen', ⟨hroom, hop, hhle, (fun _ => ⟨hsle, hsn⟩),
              (fun _ => ⟨hfle, hfn⟩)⟩, hhdr, htail⟩
          · simp only [decide_eq_false hfn, Bool.false_eq_true, ↓reduceIte]
            exact ⟨_, out, rfl, rfl, fun hf => hfn (hf.file hfu).2⟩
      · simp only [decide_eq_false hsn, Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, out, rfl, rfl, fun hf => hsn (hf.sname hsu).2⟩
  · simp only [hop, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, out, rfl, rfl, fun hf => hop hf.op⟩

/-! ## TLV and chunk encoding + scan properties -/

theorem min_tlv_cost_spec (len : Usize) (h : minTlvCost len.val ≤ Usize.max) :
    ∃ r, dhcp.min_tlv_cost len = ok r ∧ r.val = minTlvCost len.val := by
  unfold dhcp.min_tlv_cost minTlvCost
  by_cases h0 : len = 0#usize
  · simp only [h0, ↓reduceIte]
    exact ⟨2#usize, rfl, by simp⟩
  · have hpos : 0 < len.val := by
      have : len.val ≠ 0 := fun he => h0 ((usize_eq_iff _ _).mpr he); omega
    have hne0 : ¬ len.val = 0 := by omega
    simp only [h0, hne0, ↓reduceIte]
    unfold minTlvCost at h
    simp only [hne0, ↓reduceIte] at h
    obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec (Usize.sub_spec (x := len) (y := 1#usize) (by change 1 ≤ len.val; omega))
    have hiv' : i.val = len.val - 1 := by have h1 := hiv.1; change i.val = len.val - 1 at h1; exact h1
    obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.div_spec (x := i) (y := 255#usize) (by decide))
    have hi1v' : i1.val = (len.val - 1) / 255 := by
      have h1 : i1.val = i.val / 255 := hi1v; omega
    obtain ⟨ch, hch, hchv⟩ := Library.ok_of_spec (Usize.add_spec (x := i1) (y := 1#usize) (by scalar_tac))
    have hchv' : ch.val = (len.val - 1) / 255 + 1 := by simpa [hi1v'] using hchv
    obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (Usize.mul_spec (x := 2#usize) (y := ch) (by scalar_tac))
    have hi2v' : i2.val = 2 * ((len.val - 1) / 255 + 1) := by simpa [hchv'] using hi2v
    obtain ⟨r, hr, hrv⟩ := Library.ok_of_spec (Usize.add_spec (x := len) (y := i2) (by scalar_tac))
    rw [hi, bind_ok, hi1, bind_ok, hch, bind_ok, hi2, bind_ok, hr]
    exact ⟨r, rfl, by simpa [hi2v'] using hrv⟩

/-- Wire bytes of a single TLV option (for `chunk.length ≤ 255`). -/
def tlvBytes (code : UInt8) (chunk : Dhcp.Bytes) : Dhcp.Bytes :=
  code :: UInt8.ofNat chunk.length :: chunk

theorem tlvBytes_length (code : UInt8) (chunk : Dhcp.Bytes) :
    (tlvBytes code chunk).length = chunk.length + 2 := by
  simp [tlvBytes]

theorem scan_tlv_append (code : UInt8) (chunk tail : Dhcp.Bytes)
    (h0 : code ≠ 0) (h255 : code ≠ 255) (hle : chunk.length ≤ 255) :
    Dhcp.scan (tlvBytes code chunk ++ tail) =
      ⟨(code, chunk) :: (Dhcp.scan tail).insts, (Dhcp.scan tail).stop⟩ := by
  unfold tlvBytes
  simp only [List.cons_append]
  rw [scan_option code (UInt8.ofNat chunk.length) (chunk ++ tail) h0 h255]
  have hlen : (UInt8.ofNat chunk.length).toNat = chunk.length := by
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hle' : chunk.length ≤ (chunk ++ tail).length := by simp
  simp only [hlen, hle', ↓reduceIte, List.take_left, List.drop_left]

/-- Split a non-empty value into chunks of at most 255 bytes (RFC 3396). -/
def splitChunks : Dhcp.Bytes → List Dhcp.Bytes
  | [] => []
  | b :: rest =>
    let v := b :: rest
    v.take 255 :: splitChunks (v.drop 255)
termination_by l => l.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

/-- Instances emitted by `write_chunks` for `(code, v)`. -/
def chunksInsts (code : UInt8) (v : Dhcp.Bytes) : List (UInt8 × Dhcp.Bytes) :=
  if v.isEmpty then [(code, [])]
  else (splitChunks v).map (fun c => (code, c))

/-- Wire bytes emitted by `write_chunks` for `(code, v)`. -/
def chunksBytes (code : UInt8) (v : Dhcp.Bytes) : Dhcp.Bytes :=
  (chunksInsts code v).flatMap (fun p => tlvBytes p.1 p.2)

theorem splitChunks_props (v : Dhcp.Bytes) :
    (∀ c ∈ splitChunks v, c.length ≤ 255) ∧
    (splitChunks v).flatten = v ∧
    (v ≠ [] → (splitChunks v).length = (v.length - 1) / 255 + 1) ∧
    (splitChunks v).length ≤ (v.length + 254) / 255 := by
  induction hn : v.length using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    cases v with
    | nil => simp [splitChunks]
    | cons b rest =>
      have hdrop_lt : ((b :: rest).drop 255).length < n := by
        rw [List.length_drop, ← hn]; simp
      obtain ⟨ih_le, ih_flat, ih_len, ih_ub⟩ := ih _ hdrop_lt _ rfl
      rw [splitChunks]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro c hc
        simp only [List.mem_cons] at hc
        rcases hc with rfl | hmem
        · simp
        · exact ih_le c hmem
      · simp only [List.flatten_cons, ih_flat, List.take_append_drop]
      · intro _
        simp only [List.length_cons]
        by_cases hle : (b :: rest).length ≤ 255
        · have hdrop : (b :: rest).drop 255 = [] := List.drop_eq_nil_of_le hle
          rw [hdrop, splitChunks]; simp; omega
        · have hne : (b :: rest).drop 255 ≠ [] := by
            intro he
            have := congrArg List.length he
            rw [List.length_drop, List.length_nil] at this; omega
          rw [ih_len hne, List.length_drop, hn]
          omega
      · simp only [List.length_cons]
        have hdl : ((b :: rest).drop 255).length = n - 255 := by rw [List.length_drop, hn]
        rw [hdl] at ih_ub
        omega

theorem splitChunks_short (v : Dhcp.Bytes) (hne : v ≠ []) (hle : v.length ≤ 255) :
    splitChunks v = [v] := by
  cases v with
  | nil => exact absurd rfl hne
  | cons b rest =>
    rw [splitChunks]
    have htake : (b :: rest).take 255 = b :: rest := List.take_of_length_le hle
    have hdrop : (b :: rest).drop 255 = [] := List.drop_eq_nil_of_le hle
    rw [htake, hdrop, splitChunks]

theorem chunksInsts_short (code : UInt8) (v : Dhcp.Bytes) (hle : v.length ≤ 255) :
    chunksInsts code v = [(code, v)] := by
  cases v with
  | nil => simp [chunksInsts]
  | cons b rest =>
    simp only [chunksInsts, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    rw [splitChunks_short _ (by simp) hle]
    rfl

theorem chunksInsts_nonempty (code : UInt8) (v : Dhcp.Bytes) :
    chunksInsts code v ≠ [] := by
  cases v with
  | nil => simp [chunksInsts]
  | cons b rest =>
    simp [chunksInsts, splitChunks]

theorem chunksInsts_codes (code : UInt8) (v : Dhcp.Bytes) :
    ∀ p ∈ chunksInsts code v, p.1 = code ∧ p.2.length ≤ 255 := by
  cases v with
  | nil => simp [chunksInsts]
  | cons b rest =>
    intro p hp
    simp only [chunksInsts, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.mem_map] at hp
    obtain ⟨c, hc, rfl⟩ := hp
    exact ⟨rfl, (splitChunks_props (b :: rest)).1 c hc⟩

theorem chunksBytes_length (code : UInt8) (v : Dhcp.Bytes) :
    (chunksBytes code v).length = minTlvCost v.length := by
  cases v with
  | nil => simp [chunksBytes, chunksInsts, tlvBytes, minTlvCost]
  | cons b rest =>
    have hprops := splitChunks_props (b :: rest)
    have hflat_len : ((splitChunks (b :: rest)).map List.length).sum = (b :: rest).length := by
      rw [← List.length_flatten, hprops.2.1]
    have hsum : ∀ cs : List Dhcp.Bytes,
        (cs.flatMap (fun c => tlvBytes code c)).length = (cs.map List.length).sum + 2 * cs.length := by
      intro cs
      induction cs with
      | nil => simp
      | cons c cs ih =>
        simp only [List.flatMap_cons, List.length_append, tlvBytes_length, ih,
          List.map_cons, List.sum_cons, List.length_cons]
        omega
    unfold chunksBytes chunksInsts minTlvCost
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.flatMap_map,
      List.length_cons, Nat.add_one_ne_zero]
    change ((splitChunks (b :: rest)).flatMap (fun c => tlvBytes code c)).length = _
    rw [hsum, hflat_len, hprops.2.2.1 (by simp)]
    simp

theorem scan_insts_flatMap_append (insts : List (UInt8 × Dhcp.Bytes)) (tail : Dhcp.Bytes)
    (hok : ∀ p ∈ insts, p.1 ≠ 0 ∧ p.1 ≠ 255 ∧ p.2.length ≤ 255) :
    Dhcp.scan (insts.flatMap (fun p => tlvBytes p.1 p.2) ++ tail) =
      ⟨insts ++ (Dhcp.scan tail).insts, (Dhcp.scan tail).stop⟩ := by
  induction insts with
  | nil => simp
  | cons p rest ih =>
    obtain ⟨c, v⟩ := p
    have hp := hok (c, v) (by simp)
    have hrest : ∀ q ∈ rest, q.1 ≠ 0 ∧ q.1 ≠ 255 ∧ q.2.length ≤ 255 :=
      fun q hq => hok q (by simp [hq])
    simp only [List.flatMap_cons, List.append_assoc]
    rw [scan_tlv_append c v _ hp.1 hp.2.1 hp.2.2, ih hrest]
    rfl

theorem scan_chunks_append (code : UInt8) (v tail : Dhcp.Bytes)
    (h0 : code ≠ 0) (h255 : code ≠ 255) :
    Dhcp.scan (chunksBytes code v ++ tail) =
      ⟨chunksInsts code v ++ (Dhcp.scan tail).insts, (Dhcp.scan tail).stop⟩ := by
  apply scan_insts_flatMap_append
  intro p hp
  have h1 := chunksInsts_codes code v p hp
  exact ⟨h1.1 ▸ h0, h1.1 ▸ h255, h1.2⟩

theorem collect_chunksInsts (code c : UInt8) (v : Dhcp.Bytes) :
    Dhcp.collect (chunksInsts code v) c = if c = code then some v else none := by
  cases v with
  | nil =>
    simp only [chunksInsts, List.isEmpty_nil, ↓reduceIte, collect_cons, collect_nil, joinO_none_right]
    by_cases h : code = c
    · subst h; simp
    · have h' : c ≠ code := fun he => h he.symm
      simp [h, h']
  | cons b rest =>
    set v := b :: rest
    have hne : splitChunks v ≠ [] := by simp [splitChunks, v]
    have hflat := (splitChunks_props v).2.1
    rw [collect_eq]
    by_cases h : c = code
    · subst h
      have hfilt : (chunksInsts c v).filter (fun p => p.1 == c) = chunksInsts c v := by
        apply List.filter_eq_self.mpr
        intro p hp; simp [(chunksInsts_codes c v p hp).1]
      rw [hfilt]
      simp only [chunksInsts, v, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.map_map]
      have hmap : (Prod.snd ∘ fun x : Dhcp.Bytes => (c, x)) = id := rfl
      rw [hmap, List.map_id, joinAll_eq _ hne]
      congr 1
      have hfold : ∀ cs : List Dhcp.Bytes, cs.foldr (fun x acc => x ++ acc) [] = cs.flatten := by
        intro cs; induction cs with | nil => rfl | cons x xs ih => simp [ih]
      rw [hfold, hflat]
    · have hfilt : (chunksInsts code v).filter (fun p => p.1 == c) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro p hp
        simp only [beq_iff_eq]
        rw [(chunksInsts_codes code v p hp).1]
        exact fun he => h he.symm
      simp [h, hfilt, joinAll]

theorem write_tlv_spec (out : Slice U8) (pos : Usize) (code : U8) (chunk : Slice U8)
    (hle : chunk.val.length ≤ 255) (hroom : pos.val + 2 + chunk.val.length ≤ out.val.length) :
    ∃ pos' out', dhcp.write_tlv out pos code chunk = ok (pos', out') ∧
      pos'.val = pos.val + 2 + chunk.val.length ∧
      out'.val.length = out.val.length ∧
      (out'.val.slice pos.val pos'.val).map ofW = tlvBytes (ofW code) (wire chunk) ∧
      (∀ j (_ : j < out.val.length), j < pos.val ∨ pos'.val ≤ j →
        out'.val[j]! = out.val[j]!) := by
  obtain ⟨o1, ho1, ho1v⟩ := slice_update_ok out pos code (by omega)
  have hl1 : o1.val.length = out.val.length := by rw [ho1v, List.length_set]
  obtain ⟨p1, hp1, hp1v⟩ := Library.ok_of_spec (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
  have hp1v' : p1.val = pos.val + 1 := by simpa using hp1v
  obtain ⟨o2, ho2, ho2v⟩ := slice_update_ok o1 p1 (UScalar.cast .U8 (Slice.len chunk)) (by omega)
  have hl2 : o2.val.length = out.val.length := by rw [ho2v, List.length_set, hl1]
  obtain ⟨p2, hp2, hp2v⟩ := Library.ok_of_spec (Usize.add_spec (x := pos) (y := 2#usize) (by scalar_tac))
  have hp2v' : p2.val = pos.val + 2 := by simpa using hp2v
  obtain ⟨p3, hp3, hp3v⟩ := Library.ok_of_spec (Usize.add_spec (x := p2) (y := Slice.len chunk) (by scalar_tac))
  have hp3v' : p3.val = pos.val + 2 + chunk.val.length := by
    have h1 : p3.val = p2.val + chunk.val.length := hp3v; omega
  obtain ⟨s, back, hmut, hsv, hback⟩ :=
    DhcpValues.range_index_mut o2 p2 p3 (by omega) (by omega)
  have hs_len : s.val.length = chunk.val.length := by
    rw [hsv, DhcpValues.slice_length _ _ _ (by omega)]; omega
  have hcp := copy_from_slice_ok s chunk hs_len
  obtain ⟨o3, ho3_eq⟩ : ∃ x, x = back chunk := ⟨_, rfl⟩
  have ho3v : o3.val = o2.val.take p2.val ++ chunk.val ++ o2.val.drop p3.val := by
    have h1 := hback chunk; rw [← ho3_eq] at h1
    rw [h1, setSlice_eq_append _ _ p2.val (by omega)]
    have : p2.val + chunk.val.length = p3.val := by omega
    rw [this]
  have hl3 : o3.val.length = out.val.length := by
    rw [ho3v, List.length_append, List.length_append, List.length_take, List.length_drop]; omega
  have heval : dhcp.write_tlv out pos code chunk = ok (p3, o3) := by
    unfold dhcp.write_tlv
    simp only [Slice.index_mut_SliceIndexRangeUsizeSliceInst] at hmut
    simp [ho1, hp1, lift, ho2, hp2, hp3, hmut, hcp, ← ho3_eq]
  rw [heval]
  refine ⟨p3, o3, rfl, hp3v', hl3, ?_, ?_⟩
  · -- slice matches tlvBytes
    have hcast : ofW (UScalar.cast .U8 (Slice.len chunk)) = UInt8.ofNat chunk.val.length := by
      apply UInt8.toNat.inj
      show (UScalar.cast .U8 (Slice.len chunk) : U8).val = (UInt8.ofNat chunk.val.length).toNat
      rw [UScalar.cast_val_eq, UInt8.toNat_ofNat']
      simp [UScalarTy.numBits]
    apply List.ext_getElem
    · rw [List.length_map, DhcpValues.slice_length _ _ _ (by omega), tlvBytes_length, wire_length]; omega
    · intro j hj1 hj2
      simp only [List.getElem_map, List.slice, List.getElem_take, List.getElem_drop]
      simp only [List.length_map] at hj1
      rw [DhcpValues.slice_length _ _ _ (by omega)] at hj1
      rcases j with _ | _ | k
      · have h0 : o3.val[pos.val + 0]'(by omega) = code := by
          rw [← getElem!_pos o3.val (pos.val + 0) (by omega), Nat.add_zero, ho3v,
            getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_drop]; omega),
            List.getElem_append_left (by rw [List.length_append, List.length_take]; omega),
            List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take,
            ← getElem!_pos o2.val pos.val (by omega), ho2v, getElem!_pos _ _ (by rw [List.length_set]; omega),
            List.getElem_set_ne (by omega), ← getElem!_pos o1.val pos.val (by omega),
            ho1v, getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_self]
        rw [h0]; rfl
      · have h1 : o3.val[pos.val + 1]'(by omega) = UScalar.cast .U8 (Slice.len chunk) := by
          rw [← getElem!_pos o3.val (pos.val + 1) (by omega), ho3v,
            getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_drop]; omega),
            List.getElem_append_left (by rw [List.length_append, List.length_take]; omega),
            List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take,
            ← getElem!_pos o2.val (pos.val + 1) (by omega), ho2v, ← hp1v',
            getElem!_pos _ _ (by rw [List.length_set]; omega), List.getElem_set_self]
        rw [h1, hcast]; simp [tlvBytes, wire]
      · have h2 : o3.val[pos.val + (k + 2)]'(by omega) = chunk.val[k]'(by omega) := by
          rw [← getElem!_pos o3.val (pos.val + (k + 2)) (by omega), ho3v,
            getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_drop]; omega),
            List.getElem_append_left (by rw [List.length_append, List.length_take]; omega),
            List.getElem_append_right (by rw [List.length_take]; omega)]
          simp only [List.length_take, Nat.min_eq_left (by omega : p2.val ≤ o2.val.length)]
          congr 1; omega
        rw [h2]; simp [tlvBytes, wire]
  · intro j hj hout
    rcases hout with hlt | hge
    · rw [ho3v, getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_drop]; omega),
        List.getElem_append_left (by rw [List.length_append, List.length_take]; omega),
        List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take,
        ← getElem!_pos o2.val j (by omega), ho2v, getElem!_pos _ _ (by rw [List.length_set]; omega),
        List.getElem_set_ne (by omega), ← getElem!_pos o1.val j (by omega),
        ho1v, getElem!_pos _ _ (by rw [List.length_set]; omega),
        List.getElem_set_ne (by omega), ← getElem!_pos out.val j hj]
    · rw [ho3v, getElem!_pos _ _ (by rw [List.length_append, List.length_append, List.length_take, List.length_drop]; omega),
        List.getElem_append_right (by rw [List.length_append, List.length_take]; omega)]
      simp only [List.length_append, List.length_take, Nat.min_eq_left (by omega : p2.val ≤ o2.val.length),
        List.getElem_drop]
      have heq : p3.val + (j - (p2.val + chunk.val.length)) = j := by omega
      rw [← getElem!_pos o2.val _ (by omega), heq, ho2v, getElem!_pos _ _ (by rw [List.length_set]; omega),
        List.getElem_set_ne (by omega), ← getElem!_pos o1.val j (by omega),
        ho1v, getElem!_pos _ _ (by rw [List.length_set]; omega),
        List.getElem_set_ne (by omega), ← getElem!_pos out.val j hj]

private theorem write_chunks_loop_spec (code : U8) (value : Slice U8) :
    ∀ k (out : Slice U8) (pos at_ : Usize),
      value.val.length - at_.val = k →
      at_.val ≤ value.val.length →
      pos.val + (if at_.val = value.val.length then 0 else minTlvCost (value.val.length - at_.val)) ≤ out.val.length →
      ∃ pos' out', dhcp.write_chunks_loop out pos code value at_ = ok (pos', out') ∧
        pos'.val = pos.val + (if at_.val = value.val.length then 0 else minTlvCost (value.val.length - at_.val)) ∧
        out'.val.length = out.val.length ∧
        (out'.val.slice pos.val pos'.val).map ofW =
          (splitChunks ((value.val.drop at_.val).map ofW)).flatMap (fun c => tlvBytes (ofW code) c) ∧
        (∀ j (_ : j < out.val.length), j < pos.val ∨ pos'.val ≤ j →
          out'.val[j]! = out.val[j]!) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro out pos at_ hk hat hroom
    cases k with
    | zero =>
      rw [dhcp.write_chunks_loop]
      have hnot : ¬ (at_ < Slice.len value) := by change ¬ (at_.val < value.val.length); omega
      have heq : at_.val = value.val.length := by omega
      simp only [hnot, ↓reduceIte, heq]
      refine ⟨pos, out, rfl, by omega, rfl, ?_, fun _ _ _ => rfl⟩
      simp [splitChunks, List.slice]
    | succ k' =>
      have hlt : at_.val < value.val.length := by omega
      have hlt_u : at_ < Slice.len value := hlt
      have hne : at_.val ≠ value.val.length := by omega
      simp only [hne, ↓reduceIte] at hroom ⊢
      rw [dhcp.write_chunks_loop]
      simp only [hlt_u, ↓reduceIte]
      obtain ⟨rem, hrem, hremv⟩ := Library.ok_of_spec
        (Usize.sub_spec (x := Slice.len value) (y := at_) (by change at_.val ≤ value.val.length; omega))
      have hremv' : rem.val = value.val.length - at_.val := by
        have h1 := hremv.1; change rem.val = value.val.length - at_.val at h1; exact h1
      rw [hrem, bind_ok]
      set take : Usize := if rem < 255#usize then rem else 255#usize
      have htake_eval : (if rem < 255#usize then ok rem else ok 255#usize) = ok take := by
        by_cases h : rem < 255#usize <;> simp [take, h]
      have htake_val : take.val = min (value.val.length - at_.val) 255 := by
        by_cases h : rem < 255#usize
        · have h1 : rem.val < 255 := h; simp [take, h]; omega
        · have h1 : ¬ rem.val < 255 := h; simp [take, h]; omega
      rw [htake_eval, bind_ok]
      obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := take) (by scalar_tac))
      have hi2v' : i2.val = at_.val + take.val := by simpa using hi2v
      rw [hi2, bind_ok]
      obtain ⟨s, hs, hsv⟩ := DhcpValues.range_index value at_ i2 (by omega) (by omega)
      rw [hs, bind_ok]
      have hs_len : s.val.length = take.val := by
        rw [hsv, DhcpValues.slice_length _ _ _ (by omega)]; omega
      have hcost_step :
          minTlvCost (value.val.length - at_.val) =
            take.val + 2 + (if i2.val = value.val.length then 0 else minTlvCost (value.val.length - i2.val)) := by
        unfold minTlvCost
        by_cases hdone : i2.val = value.val.length
        · simp only [hdone, ↓reduceIte]
          have : value.val.length - at_.val ≤ 255 := by omega
          have : value.val.length - at_.val ≠ 0 := by omega
          simp [this]; omega
        · simp only [hdone, ↓reduceIte]
          have hgt : 255 < value.val.length - at_.val := by omega
          have h1 : value.val.length - at_.val ≠ 0 := by omega
          have h2 : value.val.length - i2.val ≠ 0 := by omega
          have h3 : take.val = 255 := by omega
          simp [h1, h2]; omega
      obtain ⟨pos1, out1, htlv, hpos1v, hl1, htlv_bytes, htlv_pres⟩ :=
        write_tlv_spec out pos code s (by omega) (by omega)
      have hk2 : value.val.length - i2.val < k' + 1 := by omega
      obtain ⟨pos2, out2, hrec, hpos2v, hl2, hrec_bytes, hrec_pres⟩ :=
        ih (value.val.length - i2.val) hk2 out1 pos1 i2 rfl (by omega) (by omega)
      have heval : (do
          let (pos1, out1) ← dhcp.write_tlv out pos code s
          dhcp.write_chunks_loop out1 pos1 code value i2) = ok (pos2, out2) := by
        simp [htlv, hrec]
      rw [heval]
      refine ⟨pos2, out2, rfl, by omega, by omega, ?_, ?_⟩
      · -- combined slice matches splitChunks
        have hdrop_ne : (value.val.drop at_.val).map ofW ≠ [] := by
          intro h
          have := congrArg List.length h
          simp at this; omega
        have hsplit : splitChunks ((value.val.drop at_.val).map ofW) =
            wire s :: splitChunks ((value.val.drop i2.val).map ofW) := by
          cases hd : (value.val.drop at_.val).map ofW with
          | nil => exact absurd hd hdrop_ne
          | cons b rest =>
            rw [splitChunks, ← hd]
            congr 1
            · rw [wire, hsv, List.slice, ← List.map_take]
              congr 1; simp [hi2v', htake_val]; omega
            · congr 1
              rw [← List.map_drop, List.drop_drop]
              by_cases hle255 : value.val.length - at_.val ≤ 255
              · have h1 : at_.val + 255 ≥ value.val.length := by omega
                have h2 : i2.val = value.val.length := by omega
                rw [List.drop_eq_nil_of_le h1, h2, List.drop_eq_nil_of_le (le_refl _)]
              · have : i2.val = at_.val + 255 := by omega
                rw [this]
        rw [hsplit, List.flatMap_cons, ← hrec_bytes, ← htlv_bytes]
        have hsplit_slice : out2.val.slice pos.val pos2.val =
            out2.val.slice pos.val pos1.val ++ out2.val.slice pos1.val pos2.val := by
          apply List.ext_getElem
          · rw [List.length_append, DhcpValues.slice_length _ _ _ (by omega),
              DhcpValues.slice_length _ _ _ (by omega), DhcpValues.slice_length _ _ _ (by omega)]
            omega
          · intro j hj1 hj2
            rw [DhcpValues.slice_length _ _ _ (by omega)] at hj1
            by_cases hj : j < pos1.val - pos.val
            · rw [List.getElem_append_left (by rw [DhcpValues.slice_length _ _ _ (by omega)]; exact hj)]
              simp [List.slice]
            · rw [List.getElem_append_right (by rw [DhcpValues.slice_length _ _ _ (by omega)]; omega)]
              simp only [List.slice, List.getElem_take, List.getElem_drop, List.length_take,
                List.length_drop]
              congr 1; omega
        rw [hsplit_slice, List.map_append]
        congr 1; congr 1
        apply slice_eq_of_getElem _ _ pos.val pos1.val (by omega) (by omega)
        intro j hj1 hj2
        rw [← getElem!_pos _ _ (by omega), ← getElem!_pos _ _ (by omega)]
        exact hrec_pres j (by omega) (Or.inl hj2)
      · intro j hj hout
        rw [hrec_pres j (by omega) (by omega), htlv_pres j hj (by omega)]

theorem write_chunks_spec (out : Slice U8) (pos : Usize) (code : U8) (value : Slice U8)
    (hroom : pos.val + minTlvCost value.val.length ≤ out.val.length) :
    ∃ pos' out', dhcp.write_chunks out pos code value = ok (pos', out') ∧
      pos'.val = pos.val + minTlvCost value.val.length ∧
      out'.val.length = out.val.length ∧
      (out'.val.slice pos.val pos'.val).map ofW = chunksBytes (ofW code) (wire value) ∧
      (∀ j (_ : j < out.val.length), j < pos.val ∨ pos'.val ≤ j →
        out'.val[j]! = out.val[j]!) := by
  unfold dhcp.write_chunks
  have hisempty : core.slice.Slice.is_empty value = ok (decide (value.val.length = 0)) := by
    simp [core.slice.Slice.is_empty]
  rw [hisempty, bind_ok]
  by_cases h0 : value.val.length = 0
  · simp only [h0, decide_true, ↓reduceIte, lift, bind_ok]
    have hmt : minTlvCost value.val.length = 2 := by rw [h0]; rfl
    have hnil : value.val = [] := List.eq_nil_of_length_eq_zero h0
    set emptySl := Array.to_slice (Std.Array.empty U8)
    have hemp : emptySl.val = [] := by simp [emptySl, Std.Array.empty]
    obtain ⟨pos', out', htlv, hposv, hl', hbytes, hpres⟩ :=
      write_tlv_spec out pos code emptySl (by rw [hemp]; simp) (by rw [hemp]; simp; omega)
    rw [htlv]
    refine ⟨pos', out', rfl, by rw [hemp] at hposv; simp at hposv; simp only [minTlvCost, ↓reduceIte]; omega, hl', ?_, hpres⟩
    rw [hbytes]
    simp [chunksBytes, chunksInsts, wire, hnil, hemp]
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    have h0v : (0#usize).val = 0 := rfl
    have hne0 : (0 : Nat) ≠ value.val.length := Ne.symm h0
    obtain ⟨pos', out', hloop, hposv, hl', hbytes, hpres⟩ :=
      write_chunks_loop_spec code value value.val.length out pos 0#usize (by simp) (by simp)
        (by rw [h0v]; simp only [hne0, ↓reduceIte, Nat.sub_zero]; exact hroom)
    rw [hloop]
    rw [h0v] at hposv hbytes
    simp only [hne0, ↓reduceIte, Nat.sub_zero, List.drop_zero] at hposv hbytes
    refine ⟨pos', out', rfl, hposv, hl', ?_, hpres⟩
    rw [hbytes]
    have hne_val : value.val ≠ [] := fun hn => h0 (by rw [hn]; rfl)
    unfold chunksBytes chunksInsts wire
    have hise : (value.val.map ofW).isEmpty = false := by
      cases hv : value.val with
      | nil => exact absurd hv hne_val
      | cons _ _ => rfl
    rw [hise]
    simp only [Bool.false_eq_true, ↓reduceIte, List.flatMap_map]

theorem min_tlv_cost_of_ok (len cost : Usize) (h : dhcp.min_tlv_cost len = ok cost) :
    cost.val = minTlvCost len.val := by
  unfold dhcp.min_tlv_cost at h
  by_cases h0 : len = 0#usize
  · simp only [h0, ↓reduceIte, Result.ok.injEq] at h
    subst h
    have hv0 : len.val = 0 := by rw [h0]; rfl
    simp [hv0, minTlvCost]
  · have hne0 : len.val ≠ 0 := fun he => h0 ((usize_eq_iff _ _).mpr he)
    simp only [h0, ↓reduceIte] at h
    obtain ⟨i, hsub, h⟩ := bind_eq_ok h
    have hiv : i.val = len.val - 1 := by
      obtain ⟨i', hi', hi'v⟩ := Library.ok_of_spec (Usize.sub_spec (x := len) (y := 1#usize) (by change 1 ≤ len.val; omega))
      rw [hi', Result.ok.injEq] at hsub; subst hsub
      exact hi'v.1
    obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.div_spec (x := i) (y := 255#usize) (by decide))
    rw [hi1, bind_ok] at h
    have hi1v' : i1.val = (len.val - 1) / 255 := by
      have h1 : i1.val = i.val / 255 := hi1v; omega
    obtain ⟨ch, hch, h⟩ := bind_eq_ok h
    have hchv : ch.val = i1.val + 1 := by simpa using usize_add_of_ok hch
    obtain ⟨i2, hmul, h⟩ := bind_eq_ok h
    have hi2v : i2.val = 2 * ch.val := by simpa using usize_mul_of_ok hmul
    have hcv : cost.val = len.val + i2.val := usize_add_of_ok h
    simp only [minTlvCost, hne0, ↓reduceIte]
    omega

theorem write_tlv_of_ok (b : Slice U8) (p : Usize) (c : U8) (ch : Slice U8)
    (p' : Usize) (b' : Slice U8) (ht : dhcp.write_tlv b p c ch = ok (p', b')) :
    p.val + 2 + ch.val.length ≤ b.val.length ∧ b'.val.length = b.val.length := by
  unfold dhcp.write_tlv at ht
  obtain ⟨b1, hu1, ht⟩ := bind_eq_ok ht
  have ⟨hp0, hl_1⟩ : p.val < b.val.length ∧ b1.val.length = b.val.length := by
    unfold Slice.update at hu1; split at hu1
    · exact absurd hu1 (fail_ne_ok _ _)
    · rename_i hget
      rw [Result.ok.injEq] at hu1; subst hu1
      have hlt : p.val < b.val.length := by
        by_contra hge
        have hnone : b.val[p.val]? = none := List.getElem?_eq_none (by omega)
        rw [hnone] at hget; cases hget
      exact ⟨hlt, by simp⟩
  obtain ⟨q1, hq1, ht⟩ := bind_eq_ok ht
  have hq1v : q1.val = p.val + 1 := by simpa using usize_add_of_ok hq1
  simp only [lift, bind_ok] at ht
  obtain ⟨b2, hu2, ht⟩ := bind_eq_ok ht
  have ⟨hp1, hl_2⟩ : q1.val < b1.val.length ∧ b2.val.length = b1.val.length := by
    unfold Slice.update at hu2; split at hu2
    · exact absurd hu2 (fail_ne_ok _ _)
    · rename_i hget
      rw [Result.ok.injEq] at hu2; subst hu2
      have hlt : q1.val < b1.val.length := by
        by_contra hge
        have hnone : b1.val[q1.val]? = none := List.getElem?_eq_none (by omega)
        rw [hnone] at hget; cases hget
      exact ⟨hlt, by simp⟩
  obtain ⟨q2, hq2, ht⟩ := bind_eq_ok ht
  have hq2v : q2.val = p.val + 2 := by simpa using usize_add_of_ok hq2
  obtain ⟨q3, hq3, ht⟩ := bind_eq_ok ht
  have hq3v : q3.val = q2.val + ch.val.length := by simpa using usize_add_of_ok hq3
  obtain ⟨⟨s, bk⟩, hm, ht⟩ := bind_eq_ok ht
  obtain ⟨s1, -, ht⟩ := bind_eq_ok ht
  obtain ⟨_, -, ht⟩ := bind_eq_ok ht
  rw [Result.ok.injEq, Prod.mk.injEq] at ht
  obtain ⟨-, rfl⟩ := ht
  simp only [core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice.index_mut] at hm
  split at hm
  · rename_i hcond
    rw [Result.ok.injEq, Prod.mk.injEq] at hm
    obtain ⟨-, rfl⟩ := hm
    have hb2len : b2.length = b2.val.length := rfl
    exact ⟨by omega, by simp [List.length_setSlice!, hl_2, hl_1]⟩
  · exact absurd hm (fail_ne_ok _ _)

end DhcpEncode
