import IpLayer.Step.V4.Route

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV4

open scoped Classical

private theorem wr_after_set (l w : List U8) (k : Nat) (x : U8)
    (hk : w.length = k) (hle : k + 1 ≤ l.length) :
    (w ++ l.drop k).set k x = (w ++ [x]) ++ l.drop (k + 1) := by
  have hlt : k < (w ++ l.drop k).length := by simp [hk]; omega
  apply List.ext_getElem
  · simp [List.length_set, hk]; omega
  · intro j hj1 hj2
    by_cases h1 : j < k
    · rw [List.getElem_set_ne (by omega), List.getElem_append_left (by omega),
        List.getElem_append_left (by simp [hk]; omega), List.getElem_append_left (by omega)]
    · by_cases h2 : j = k
      · subst h2
        rw [List.getElem_set_self, List.getElem_append_left (by simp [hk]),
          List.getElem_append_right (by omega)]
        simp [hk]
      · rw [List.getElem_set_ne (by omega), List.getElem_append_right (by omega),
          List.getElem_append_right (by simp [hk]; omega), List.getElem_drop, List.getElem_drop]
        congr 1; simp [hk]; omega

private theorem step_bind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (do let y ← x; f y) = r := by
  rw [hx, bind_ok, hf]

private theorem wr_after_slice (l w v : List U8) (k m : Nat)
    (hk : w.length = k) (hm : k + v.length = m) (hle : m ≤ l.length) :
    (w ++ l.drop k).setSlice! k v = (w ++ v) ++ l.drop m := by
  have hlen_l : (w ++ l.drop k).length = l.length := by simp [hk]; omega
  have hmin : min v.length ((w ++ l.drop k).length - k) = v.length := Nat.min_eq_left (by omega)
  unfold List.setSlice!; dsimp only
  rw [hmin, ← hk, List.take_left, List.take_of_length_le (Nat.le_refl _),
    List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append,
    List.drop_drop, show w.length + (w.length + v.length - w.length) = m by omega]

private def writeRoutedEchoHdrK {α : Type} (out3 : Slice U8) (hdr_len i total : Usize)
    (hop_limit : U8) (from_ : U32) (route : v4.ReturnRoute)
    (cont : Slice U8 → Result α) : Result α := do
  let i8 ← hdr_len / 4#usize
  let ihl ← lift (UScalar.cast .U8 i8)
  let i9 ← lift (64#u8 ||| ihl)
  let out4 ← Slice.update out3 0#usize i9
  let out5 ← Slice.update out4 1#usize 0#u8
  let (s7, index_mut_back4) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out5
      { start := 2#usize, «end» := 4#usize }
  let i10 ← lift (UScalar.cast .U16 total)
  let a ← lift (core.num.U16.to_be_bytes i10)
  let s8 ← lift (Array.to_slice a)
  let s9 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s7 s8
  let out6 := index_mut_back4 s9
  let (s10, index_mut_back5) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out6
      { start := 4#usize, «end» := 6#usize }
  let a1 ← lift (core.num.U16.to_be_bytes 0#u16)
  let s11 ← lift (Array.to_slice a1)
  let s12 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s10 s11
  let out7 := index_mut_back5 s12
  let (s13, index_mut_back6) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out7
      { start := 6#usize, «end» := 8#usize }
  let a2 ← lift (core.num.U16.to_be_bytes 16384#u16)
  let s14 ← lift (Array.to_slice a2)
  let s15 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s13 s14
  let out8 := index_mut_back6 s15
  let out9 ← Slice.update out8 8#usize hop_limit
  let out10 ← Slice.update out9 9#usize v4.ICMP
  let (s16, index_mut_back7) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out10
      { start := 10#usize, «end» := 12#usize }
  let a3 ← lift (core.num.U16.to_be_bytes 0#u16)
  let s17 ← lift (Array.to_slice a3)
  let s18 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s16 s17
  let out11 := index_mut_back7 s18
  let (s19, index_mut_back8) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out11
      { start := 12#usize, «end» := 16#usize }
  let a4 ← lift (core.num.U32.to_be_bytes from_)
  let s20 ← lift (Array.to_slice a4)
  let s21 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s19 s20
  let out12 := index_mut_back8 s21
  let (s22, index_mut_back9) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out12
      { start := 16#usize, «end» := 20#usize }
  let a5 ← lift (core.num.U32.to_be_bytes route.dst)
  let s23 ← lift (Array.to_slice a5)
  let s24 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s22 s23
  let out13 := index_mut_back9 s24
  let out14 ← Slice.update out13 20#usize route.opt_kind
  let i11 ← 3#usize + i
  let i12 ← lift (UScalar.cast .U8 i11)
  let out15 ← Slice.update out14 21#usize i12
  let s25 ← Slice.update out15 22#usize 4#u8
  let out16 ← v4.send_echo_with_route_loop route.hops route.count s25 0#usize
  let i13 ← route.count * 4#usize
  let i14 ← 23#usize + i13
  let out17 ← Slice.update out16 i14 0#u8
  let s26 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) out17
      { «end» := hdr_len }
  let csum ← fictionet_codec.checksum.internet s26
  let (s27, index_mut_back10) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out17
      { start := 10#usize, «end» := 12#usize }
  let a6 ← lift (core.num.U16.to_be_bytes csum)
  let s28 ← lift (Array.to_slice a6)
  let s29 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s27 s28
  cont (index_mut_back10 s29)

private theorem writeRoutedEchoHdr_spec (out3 : Slice U8) (hl_u i_c4 totU : Usize)
    (hop_limit : U8) (from_ : U32) (route : v4.ReturnRoute) (s6 : Slice U8)
    (hk_sr : route.opt_kind = 131#u8 ∨ route.opt_kind = 137#u8)
    (hcnt_pos : 1 ≤ route.count.val) (hcnt_le9 : route.count.val ≤ 9)
    (hi_c4 : route.count * 4#usize = ok i_c4)
    (hi_c4v : i_c4.val = route.count.val * 4)
    (hhl_eq : hl_u.val = 20 + (4 + route.count.val * 4))
    (hout3_len : out3.length = totU.val)
    (htot_eq : totU.val = hl_u.val + s6.length)
    (htot_le : totU.val ≤ 65535)
    (hout3_drop_hl : out3.val.drop hl_u.val = s6.val) :
    ∃ out18 dg, (∀ {α : Type} (cont : Slice U8 → Result α),
        writeRoutedEchoHdrK out3 hl_u i_c4 totU hop_limit from_ route cont = cont out18) ∧
      out18.length = totU.val ∧
      Ipv4Encodes dg (wire out18.val) ∧
      ipv4Meaning (wire out18.val) false true = some dg ∧
      dg.header.ihl.toNat = hl_u.val / 4 ∧
      dg.header.totalLength.toNat = totU.val ∧
      dg.header.tos.toNat = 0 ∧ dg.header.df = true ∧ dg.header.mf = false ∧
      dg.header.fragmentOffset.toNat = 0 ∧
      dg.header.ttl.toNat = hop_limit.val ∧ dg.header.protocol.toNat = 1 ∧
      dg.header.src = from_.bv ∧ dg.header.dst = route.dst.bv ∧
      dg.payload = wire s6.val ∧
      (if route.opt_kind = 131#u8
       then Ipv4Option.looseSourceRoute 4 ((route.hops.val.take route.count.val).map UScalar.bv)
       else Ipv4Option.strictSourceRoute 4 ((route.hops.val.take route.count.val).map UScalar.bv)) ∈ dg.header.options ∧
      byteAt (wire out18.val) 0 = 64 + hl_u.val / 4 ∧
      source4 (wire out18.val) = natBytes 4 from_.val ∧
      destination4 (wire out18.val) = natBytes 4 route.dst.val ∧
      v4Tos (wire out18.val) = 0 := by
  have hicmp_n : v4.ICMP = 1#u8 := by unfold v4.ICMP; rfl
  let hdr_len := 20 + (4 + route.count.val * 4)
  have hhl_eq' : hl_u.val = hdr_len := hhl_eq
  obtain ⟨ihl_us, hihl_us, hihl_usv⟩ := ok_of_spec (Usize.div_spec (x := hl_u) (y := 4#usize) (by decide))
  let ihl8 : U8 := UScalar.cast .U8 ihl_us
  have hihl8v : ihl8.val = hdr_len / 4 := by
    rw [UScalar.cast_val_eq, hihl_usv, hhl_eq']
    change (hdr_len / 4) % 256 = hdr_len / 4
    exact Nat.mod_eq_of_lt (by dsimp only [hdr_len]; omega)
  let z0 : U8 := 64#u8 ||| ihl8
  have hz0v : z0.val = 64 + hdr_len / 4 := by
    have := Ipv4Decode.lor_eq_add 64 ihl8.val 4 (by decide) (by rw [hihl8v]; dsimp only [hdr_len]; omega)
    simpa [z0, UScalar.val_or, hihl8v] using this
  have hwr_step : ∀ (sl : Slice U8) (a b : Usize) (bs : Slice U8)
      (h1 : a.val ≤ b.val) (h2 : b.val ≤ sl.length) (h3 : bs.length = b.val - a.val),
      ∃ s bk s' out', out' = bk s' ∧
        core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) sl
          { start := a, «end» := b } = ok (s, bk) ∧
        core.slice.Slice.copy_from_slice core.marker.CopyU8 s bs = ok s' ∧
        out'.val = sl.val.setSlice! a.val bs.val ∧ out'.length = sl.length := by
    intro sl a b bs h1 h2 h3
    obtain ⟨⟨s, bk⟩, hm, _, hsl, hbk⟩ := ok_of_spec (show
        core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) sl
          { start := a, «end» := b } ⦃ r =>
          r.1.val = sl.val.slice a.val b.val ∧ r.1.length = b.val - a.val ∧
          ∀ t, (r.2 t).val = sl.val.setSlice! a.val t.val ⦄ by
      step as ⟨s, hs, hsl, hbk⟩; exact ⟨hs, hsl, fun t => by rw [hbk t, Slice.setSlice!_val]⟩)
    dsimp only at hsl
    have hlen_eq : s.length = bs.length := by omega
    obtain ⟨s', hc, hcv⟩ := ok_of_spec (show
        core.slice.Slice.copy_from_slice core.marker.CopyU8 s bs ⦃ r => r.val = bs.val ⦄ by
      step as ⟨r, hr⟩; exact congrArg Slice.val hr)
    exact ⟨s, bk, s', bk s', rfl, hm, hc, by rw [hbk, hcv], by show (bk s').val.length = sl.val.length; rw [hbk, List.length_setSlice!]⟩
  have hset_step : ∀ (sl : Slice U8) (k : Usize) (v : U8), k.val < sl.length →
      ∃ sl', Slice.update sl k v = ok sl' ∧ sl'.val = sl.val.set k.val v ∧ sl'.length = sl.length := by
    intro sl k v hk
    obtain ⟨sl', hop, heq⟩ := ok_of_spec (Slice.update_spec sl k v hk)
    have hv : sl'.val = sl.val.set k.val v := heq ▸ Slice.set_val_eq sl k v
    exact ⟨sl', hop, hv, by show sl'.val.length = sl.val.length; rw [hv, List.length_set]⟩
  have htot_ge28 : 28 ≤ totU.val := by dsimp only [hdr_len] at hhl_eq'; omega
  have hlen_u16 : ∀ x : U16, (Array.to_slice (core.num.U16.to_be_bytes x)).length = 2 :=
    fun x => by simp [Slice.length, Array.to_slice]
  have hlen_u32 : ∀ x : U32, (Array.to_slice (core.num.U32.to_be_bytes x)).length = 4 :=
    fun x => by simp [Slice.length, Array.to_slice]
  obtain ⟨out4, hout4, hout4v, hlen4⟩ := hset_step out3 0#usize z0 (by show 0 < out3.length; omega)
  obtain ⟨out5, hout5, hout5v, hlen5⟩ := hset_step out4 1#usize 0#u8 (by show 1 < out4.length; omega)
  let tot16 : U16 := UScalar.cast .U16 totU
  have htot16v : tot16.val = totU.val := by
    rw [UScalar.cast_val_eq]; change totU.val % 65536 = totU.val; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨_, bk6, s6', out6, rfl, hm6, hc6, hout6v, hlen6'⟩ := hwr_step out5 2#usize 4#usize (Array.to_slice (core.num.U16.to_be_bytes tot16)) (by decide) (by show 4 ≤ out5.length; omega) (hlen_u16 tot16)
  obtain ⟨_, bk7, s7', out7, rfl, hm7, hc7, hout7v, hlen7'⟩ := hwr_step (bk6 s6') 4#usize 6#usize (Array.to_slice (core.num.U16.to_be_bytes 0#u16)) (by decide) (by show 6 ≤ (bk6 s6').length; omega) (hlen_u16 0#u16)
  obtain ⟨_, bk8, s8', out8, rfl, hm8, hc8, hout8v, hlen8'⟩ := hwr_step (bk7 s7') 6#usize 8#usize (Array.to_slice (core.num.U16.to_be_bytes 16384#u16)) (by decide) (by show 8 ≤ (bk7 s7').length; omega) (hlen_u16 16384#u16)
  obtain ⟨out9, hout9, hout9v, hlen9'⟩ := hset_step (bk8 s8') 8#usize hop_limit (by show 8 < (bk8 s8').length; omega)
  obtain ⟨out10, hout10, hout10v, hlen10'⟩ := hset_step out9 9#usize v4.ICMP (by show 9 < out9.length; omega)
  obtain ⟨_, bk11, s11', out11, rfl, hm11, hc11, hout11v, hlen11'⟩ := hwr_step out10 10#usize 12#usize (Array.to_slice (core.num.U16.to_be_bytes 0#u16)) (by decide) (by show 12 ≤ out10.length; omega) (hlen_u16 0#u16)
  obtain ⟨_, bk12, s12', out12, rfl, hm12, hc12, hout12v, hlen12'⟩ := hwr_step (bk11 s11') 12#usize 16#usize (Array.to_slice (core.num.U32.to_be_bytes from_)) (by decide) (by show 16 ≤ (bk11 s11').length; omega) (hlen_u32 from_)
  obtain ⟨_, bk13, s13', out13, rfl, hm13, hc13, hout13v, hlen13'⟩ := hwr_step (bk12 s12') 16#usize 20#usize (Array.to_slice (core.num.U32.to_be_bytes route.dst)) (by decide) (by show 20 ≤ (bk12 s12').length; omega) (hlen_u32 route.dst)
  have hlen13 : (bk13 s13').length = totU.val := by omega
  obtain ⟨out14, hout14, hout14v, hlen14⟩ := hset_step (bk13 s13') 20#usize route.opt_kind (by show 20 < (bk13 s13').length; omega)
  obtain ⟨i11, hi11, hi11v⟩ := ok_of_spec (Usize.add_spec (x := 3#usize) (y := i_c4) (by
    have : (3#usize).val + i_c4.val ≤ 39 := by rw [hi_c4v]; change 3 + route.count.val * 4 ≤ 39; omega
    scalar_tac))
  let opt_len8 : U8 := UScalar.cast .U8 i11
  have h9_r : route.hops.val.length = 9 := route.hops.property.trans (by rfl)
  have hopt_len8_eq : opt_len8 = UScalar.ofNat (3 + (route.hops.val.take route.count.val).length * 4) (by rw [List.length_take, h9_r]; change 3 + min route.count.val 9 * 4 ≤ 255; omega) := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, hi11v, hi_c4v]
    change (3 + route.count.val * 4) % 256 = 3 + (route.hops.val.take route.count.val).length * 4
    rw [List.length_take, h9_r, Nat.min_eq_left hcnt_le9]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨out15, hout15, hout15v, hlen15⟩ := hset_step out14 21#usize opt_len8 (by show 21 < out14.length; omega)
  obtain ⟨s25, hs25, hs25v, hlen25⟩ := hset_step out15 22#usize 4#u8 (by show 22 < out15.length; omega)
  obtain ⟨out16, hout16, hlen16, htk16, hdr16, hsl16⟩ := ok_of_spec
    (send_echo_with_route_loop_spec route.hops route.count hcnt_le9 route.count.val 0#usize s25 (by simp) (by dsimp only [hdr_len] at hhl_eq'; omega))
  obtain ⟨i14, hi14, hi14v⟩ := ok_of_spec (Usize.add_spec (x := 23#usize) (y := i_c4) (by
    have : (23#usize).val + i_c4.val ≤ 59 := by rw [hi_c4v]; change 23 + route.count.val * 4 ≤ 59; omega
    scalar_tac))
  have hi14_eq : i14.val = 23 + route.count.val * 4 := by
    rw [hi14v, hi_c4v]; change 23 + route.count.val * 4 = _; rfl
  obtain ⟨out17, hout17, hout17v, hlen17'⟩ := hset_step out16 i14 0#u8 (by rw [hi14_eq, hlen16, hlen25, hlen15, hlen14, hlen13]; dsimp only [hdr_len] at hhl_eq'; omega)
  have hlen17 : out17.length = totU.val := by omega
  let hops_l : List U32 := route.hops.val.take route.count.val
  have hhops_len : hops_l.length = route.count.val := by simp [hops_l, h9_r, hcnt_le9]
  let O : List U8 := [route.opt_kind, UScalar.ofNat (3 + hops_l.length * 4) (by change 3 + hops_l.length * 4 ≤ 255; omega), 4#u8] ++ routeHopsBytes hops_l ++ [0#u8]
  have hOlen : O.length = 4 + route.count.val * 4 := by simp [O, routeHopsBytes_len, hhops_len]; omega
  let z2 : U8 := Wire.byte (totU.val / 256)
  let z3 : U8 := Wire.byte totU.val
  have htot_be : (core.num.U16.to_be_bytes tot16).val = [z2, z3] := by
    rw [Ipv4Write.u16_to_be_bytes, Ipv4Write.be2_eq, htot16v]
  have h0_be : (core.num.U16.to_be_bytes 0#u16).val = [0#u8, 0#u8] := by
    rw [Ipv4Write.u16_to_be_bytes, Ipv4Write.be2_eq]; decide
  have hdf_be : (core.num.U16.to_be_bytes 16384#u16).val = [64#u8, 0#u8] := by
    rw [Ipv4Write.u16_to_be_bytes, Ipv4Write.be2_eq]; decide
  let H0 : List U8 := Ipv4Encode.hdrList z0 0#u8 z2 z3 0#u8 0#u8 64#u8 0#u8 hop_limit 1#u8 0#u8 0#u8
    (core.num.U32.to_be_bytes from_).val (core.num.U32.to_be_bytes route.dst).val O
  have hH0_len : H0.length = hdr_len := by simp [H0, Ipv4Encode.hdrList, hOlen, hdr_len]; omega
  have hout17_eq : out17.val = H0 ++ s6.val := by
    let pre23 : List U8 :=
      [z0, 0#u8, z2, z3, 0#u8, 0#u8, 64#u8, 0#u8, hop_limit, 1#u8, 0#u8, 0#u8] ++
      (core.num.U32.to_be_bytes from_).val ++ (core.num.U32.to_be_bytes route.dst).val ++
      [route.opt_kind, opt_len8, 4#u8]
    have hpre23_len : pre23.length = 23 := by simp [pre23]
    have hs25_eq : s25.val = pre23 ++ out3.val.drop 23 := by
      rw [hs25v, hout15v, hout14v, hout13v, hout12v, hout11v, hout10v, hout9v, hout8v, hout7v, hout6v, hout5v, hout4v]
      simp only [Array.to_slice, Slice.from_val]
      rw [htot_be, h0_be, hdf_be, hicmp_n]
      have hlen3 : out3.val.length = totU.val := hout3_len
      have hf4 : (core.num.U32.to_be_bytes from_).val.length = 4 := by simp
      have hd4 : (core.num.U32.to_be_bytes route.dst).val.length = 4 := by simp
      change (((((((((((((out3.val.set 0 z0).set 1 0#u8).setSlice! 2 [z2, z3]).setSlice! 4 [0#u8, 0#u8]).setSlice! 6 [64#u8, 0#u8]).set 8 hop_limit).set 9 1#u8).setSlice! 10 [0#u8, 0#u8]).setSlice! 12 (core.num.U32.to_be_bytes from_).val).setSlice! 16 (core.num.U32.to_be_bytes route.dst).val).set 20 route.opt_kind).set 21 opt_len8).set 22 4#u8) = _
      have h0 : out3.val = [] ++ out3.val.drop 0 := by simp
      conv_lhs => rw [h0]
      rw [wr_after_set _ _ 0 z0 rfl (by omega)]
      rw [wr_after_set _ _ 1 0#u8 rfl (by omega)]
      rw [wr_after_slice _ _ [z2, z3] 2 4 rfl rfl (by omega)]
      rw [wr_after_slice _ _ [0#u8, 0#u8] 4 6 rfl rfl (by omega)]
      rw [wr_after_slice _ _ [64#u8, 0#u8] 6 8 rfl rfl (by omega)]
      rw [wr_after_set _ _ 8 hop_limit rfl (by omega)]
      rw [wr_after_set _ _ 9 1#u8 rfl (by omega)]
      rw [wr_after_slice _ _ [0#u8, 0#u8] 10 12 rfl rfl (by omega)]
      rw [wr_after_slice _ _ (core.num.U32.to_be_bytes from_).val 12 16 rfl (by simp [hf4]) (by omega)]
      rw [wr_after_slice _ _ (core.num.U32.to_be_bytes route.dst).val 16 20 (by simp [hf4]) (by simp [hd4]) (by omega)]
      rw [wr_after_set _ _ 20 route.opt_kind (by simp [hf4, hd4]) (by omega)]
      rw [wr_after_set _ _ 21 opt_len8 (by simp [hf4, hd4]) (by omega)]
      rw [wr_after_set _ _ 22 4#u8 (by simp [hf4, hd4]) (by omega)]
      simp [pre23, List.append_assoc]
    have hs25_tk23 : s25.val.take 23 = pre23 := by
      rw [hs25_eq, ← hpre23_len, List.take_left]
    have hs25_drop_hl : s25.val.drop hdr_len = s6.val := by
      rw [hs25_eq, List.drop_append,
        List.drop_eq_nil_of_le (by rw [hpre23_len]; dsimp only [hdr_len]; omega),
        List.nil_append, hpre23_len, List.drop_drop,
        show 23 + (hdr_len - 23) = hl_u.val by dsimp only [hdr_len] at hhl_eq' ⊢; omega,
        hout3_drop_hl]
    have h16_tk : out16.val.take (23 + route.count.val * 4) = pre23 ++ routeHopsBytes hops_l := by
      have hsp : out16.val.take (23 + route.count.val * 4) =
          out16.val.take 23 ++ out16.val.slice 23 (23 + route.count.val * 4) := by
        unfold List.slice
        have : out16.val.take (23 + route.count.val * 4) =
            (out16.val.take (23 + route.count.val * 4)).take 23 ++
            (out16.val.take (23 + route.count.val * 4)).drop 23 := (List.take_append_drop _ _).symm
        rw [this, List.take_take, Nat.min_eq_left (by omega), List.drop_take]
      rw [hsp, show out16.val.take 23 = s25.val.take 23 from by simpa using htk16, hs25_tk23]
      simpa [hops_l] using hsl16
    have h16_dr : out16.val.drop hdr_len = s6.val := by
      have h1 : hdr_len = (23 + route.count.val * 4) + 1 := by dsimp only [hdr_len]; omega
      rw [h1, ← List.drop_drop, hdr16, List.drop_drop, ← h1, hs25_drop_hl]
    have h17_eq : out17.val = out16.val.take (23 + route.count.val * 4) ++ [0#u8] ++ out16.val.drop hdr_len := by
      rw [hout17v, hi14_eq]
      have hlt16 : 23 + route.count.val * 4 < out16.val.length := by
        show _ < out16.length; dsimp only [hdr_len] at hhl_eq'; omega
      apply List.ext_getElem
      · simp [List.length_set]; dsimp only [hdr_len]; omega
      · intro j hj1 hj2
        have hlen16' : out16.val.length = totU.val := by show out16.length = _; omega
        have hidx_pos : 23 + route.count.val * 4 = hdr_len - 1 := by dsimp only [hdr_len]; omega
        by_cases hlt : j < 23 + route.count.val * 4
        · rw [List.getElem_set_ne (by omega), List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega), List.getElem_take]
        · by_cases heq : j = 23 + route.count.val * 4
          · subst heq
            rw [List.getElem_set_self, List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp)]
            simp [Nat.min_eq_left (Nat.le_of_lt hlt16)]
          · rw [List.getElem_set_ne (by omega), List.getElem_append_right (by simp; omega), List.getElem_drop]
            congr 1; simp [Nat.min_eq_left (Nat.le_of_lt hlt16)]; dsimp only [hdr_len]; omega
    rw [h17_eq, h16_tk, h16_dr]
    simp [pre23, H0, Ipv4Encode.hdrList, O, hopt_len8_eq, List.append_assoc, hhops_len, Nat.min_eq_left hcnt_le9]
  obtain ⟨s26, hs26, hs26v, _⟩ := ok_of_spec (show
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) out17
        { «end» := hl_u } ⦃ sl => sl.val = out17.val.slice 0 hl_u.val ∧ sl.length = hl_u.val ⦄ by
    step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
  have hs26_eq : s26.val = H0 := by
    rw [hs26v, hout17_eq, List.slice, List.drop_zero, Nat.sub_zero, hhl_eq', ← hH0_len, List.take_left]
  obtain ⟨csum, hcsum, hcsum_v⟩ := ok_of_spec (CodecMeaning.internet_spec s26)
  rw [hs26_eq] at hcsum_v
  obtain ⟨_, bk18, s18', _, rfl, hm18, hc18, hout18v, hlen18⟩ := hwr_step out17 10#usize 12#usize
    (Array.to_slice (core.num.U16.to_be_bytes csum)) (by decide) (by show 12 ≤ out17.length; omega) (hlen_u16 csum)
  let out18 := bk18 s18'
  let c0 : U8 := Wire.byte (csum.val / 256)
  let c1 : U8 := Wire.byte csum.val
  have hcsum_be : (core.num.U16.to_be_bytes csum).val = [c0, c1] := by
    rw [Ipv4Write.u16_to_be_bytes, Ipv4Write.be2_eq]
  let H1 : List U8 := Ipv4Encode.hdrList z0 0#u8 z2 z3 0#u8 0#u8 64#u8 0#u8 hop_limit 1#u8 c0 c1
    (core.num.U32.to_be_bytes from_).val (core.num.U32.to_be_bytes route.dst).val O
  have hout18_eq : out18.val = H1 ++ s6.val := by
    rw [hout18v, hout17_eq]; simp only [Array.to_slice, Slice.from_val]; rw [hcsum_be]
    change (H0 ++ s6.val).setSlice! 10 [c0, c1] = H1 ++ s6.val
    rw [Ipv4Write.setSlice_wr _ _ _ (by simp [hH0_len]; dsimp only [hdr_len]; omega)]
    simp only [H0, H1, Ipv4Encode.hdrList, List.cons_append, List.nil_append, Ipv4Write.wr]
    rfl
  obtain ⟨dg, henc4, hmean_f, hihl4, htl4, htos4, _, hdf4, hmf4, hfo4, httl4, hpr4, hsrc4, hdst4, hpay4, hopt_mem⟩ :=
    routeOpts_frame_and_encodes route.opt_kind hk_sr hops_l (by rw [hhops_len]; exact hcnt_pos)
      (by rw [hhops_len]; exact hcnt_le9) z0 z2 z3 hop_limit c0 c1
      (core.num.U32.to_be_bytes from_).val (core.num.U32.to_be_bytes route.dst).val s6.val
      (by simp) (by simp) O rfl (by rw [hOlen]; exact hz0v)
      (by simp only [z2, z3, Wire.byte_val, hOlen]; show totU.val / 256 % 256 * 256 + totU.val % 256 = 20 + (4 + route.count.val * 4) + s6.length
          dsimp only [hdr_len] at hhl_eq'; omega)
      (by simp only [c0, c1, Wire.byte_val]; have := u16_lt csum; rw [← hcsum_v]; omega)
  have hwire18 : wire out18.val = wire H1 ++ wire s6.val := by rw [hout18_eq, wire_append]
  rw [← hwire18] at henc4 hmean_f
  have hbe_from : beNat (wire (core.num.U32.to_be_bytes from_).val) 0 4 = from_.val := by
    rw [u32_to_be_bytes_wire, beNat_natBytes]; exact Nat.mod_eq_of_lt (u32_lt from_)
  have hbe_dst : beNat (wire (core.num.U32.to_be_bytes route.dst).val) 0 4 = route.dst.val := by
    rw [u32_to_be_bytes_wire, beNat_natBytes]; exact Nat.mod_eq_of_lt (u32_lt route.dst)
  have hrun : ∀ {α : Type} (cont : Slice U8 → Result α),
      writeRoutedEchoHdrK out3 hl_u i_c4 totU hop_limit from_ route cont = cont (bk18 s18') := by
    intro α cont
    unfold writeRoutedEchoHdrK
    dsimp only [tot16] at hc6
    dsimp only [opt_len8] at hout15
    refine step_bind hihl_us ?_
    refine step_bind (a := UScalar.cast .U8 ihl_us) rfl ?_
    refine step_bind (a := z0) rfl ?_
    refine step_bind hout4 ?_
    refine step_bind hout5 ?_
    refine step_bind hm6 ?_
    refine step_bind (a := UScalar.cast .U16 totU) rfl ?_
    refine step_bind (a := core.num.U16.to_be_bytes (UScalar.cast .U16 totU)) rfl ?_
    refine step_bind (a := (core.num.U16.to_be_bytes (UScalar.cast .U16 totU)).to_slice) rfl ?_
    refine step_bind hc6 ?_
    refine step_bind hm7 ?_
    refine step_bind (a := core.num.U16.to_be_bytes 0#u16) rfl ?_
    refine step_bind (a := (core.num.U16.to_be_bytes 0#u16).to_slice) rfl ?_
    refine step_bind hc7 ?_
    refine step_bind hm8 ?_
    refine step_bind (a := core.num.U16.to_be_bytes 16384#u16) rfl ?_
    refine step_bind (a := (core.num.U16.to_be_bytes 16384#u16).to_slice) rfl ?_
    refine step_bind hc8 ?_
    refine step_bind hout9 ?_
    refine step_bind hout10 ?_
    refine step_bind hm11 ?_
    refine step_bind (a := core.num.U16.to_be_bytes 0#u16) rfl ?_
    refine step_bind (a := (core.num.U16.to_be_bytes 0#u16).to_slice) rfl ?_
    refine step_bind hc11 ?_
    refine step_bind hm12 ?_
    refine step_bind (a := core.num.U32.to_be_bytes from_) rfl ?_
    refine step_bind (a := (core.num.U32.to_be_bytes from_).to_slice) rfl ?_
    refine step_bind hc12 ?_
    refine step_bind hm13 ?_
    refine step_bind (a := core.num.U32.to_be_bytes route.dst) rfl ?_
    refine step_bind (a := (core.num.U32.to_be_bytes route.dst).to_slice) rfl ?_
    refine step_bind hc13 ?_
    refine step_bind hout14 ?_
    refine step_bind hi11 ?_
    refine step_bind (a := UScalar.cast .U8 i11) rfl ?_
    refine step_bind hout15 ?_
    refine step_bind hs25 ?_
    refine step_bind hout16 ?_
    refine step_bind hi_c4 ?_
    refine step_bind hi14 ?_
    refine step_bind hout17 ?_
    refine step_bind hs26 ?_
    refine step_bind hcsum ?_
    refine step_bind hm18 ?_
    refine step_bind (a := core.num.U16.to_be_bytes csum) rfl ?_
    refine step_bind (a := (core.num.U16.to_be_bytes csum).to_slice) rfl ?_
    refine step_bind hc18 ?_
    rfl
  have hb0 : byteAt (wire out18.val) 0 = 64 + hl_u.val / 4 := by
    rw [hout18_eq]; simp [H1, Ipv4Encode.hdrList, byteAt, wire, hz0v, hhl_eq']
  have hsrc_w : source4 (wire out18.val) = natBytes 4 from_.val := by
    rw [hout18_eq]; unfold source4 slice
    simp only [H1, Ipv4Encode.hdrList, List.cons_append, List.nil_append, wire, List.map_append, List.map_cons, List.append_assoc]
    rw [List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons,
        List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons,
        List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_zero]
    have h4 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) (core.num.U32.to_be_bytes from_).val).length = 4 := by simp
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    exact u32_to_be_bytes_wire from_
  have hdst_w : destination4 (wire out18.val) = natBytes 4 route.dst.val := by
    rw [hout18_eq]; unfold destination4 slice
    simp only [H1, Ipv4Encode.hdrList, List.cons_append, List.nil_append, wire, List.map_append, List.map_cons, List.append_assoc]
    rw [List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons,
        List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons,
        List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons]
    have h4 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) (core.num.U32.to_be_bytes from_).val).length = 4 := by simp
    have h4' : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) (core.num.U32.to_be_bytes route.dst).val).length = 4 := by simp
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, h4, show (4 : Nat) - 4 = 0 from rfl, List.drop_zero]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    exact u32_to_be_bytes_wire route.dst
  have htos_w : v4Tos (wire out18.val) = 0 := by
    rw [hout18_eq]; simp [H1, Ipv4Encode.hdrList, v4Tos, byteAt, wire]
  exact ⟨out18, dg, hrun, hlen18.trans hlen17, henc4, hmean_f, by rw [hihl4, hOlen, hhl_eq'],
    by rw [htl4, hOlen]; show 20 + (4 + route.count.val * 4) + s6.length = totU.val; omega,
    htos4, hdf4, hmf4, hfo4, httl4, hpr4,
    BitVec.eq_of_toNat_eq (by rw [hsrc4, hbe_from]; rfl),
    BitVec.eq_of_toNat_eq (by rw [hdst4, hbe_dst]; rfl),
    hpay4, hopt_mem, hb0, hsrc_w, hdst_w, htos_w⟩

private theorem echo_nibble4 (hl c : Nat) (h : hl = 20 + (4 + c * 4)) (hc : c ≤ 9) :
    (64 + hl / 4) / 16 = 4 := by omega

/-- `v4.send_echo_with_route` up to the reply slot: with the slot taken and the ring full, it
gives the slot back and returns the host with the ring as `back none` leaves it. -/
private theorem send_echo_with_route_full_run {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb) (h : Host M A4 A6 R4 R6 Sl Re Ms Mb)
    (from_ : U32) (route : v4.ReturnRoute) (request : fictionet_proto_ip.icmp.Echo) (data : Slice U8)
    {i_c4 opt_len hl_u mtu_cap capU hl8 i4 roomU totU : Usize}
    {hop : fictionet_core.addresses.Address} {pay : Slice U8}
    {slot_back : Option (Slice U8) → icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb}
    (hi_c4 : route.count * 4#usize = ok i_c4) (hopt_len : 4#usize + i_c4 = ok opt_len)
    (hhl_u : v4.HEADER + opt_len = ok hl_u)
    (hohop : Host.next_hop4_for mem h from_ route.dst 0#u8 = ok (some hop))
    (hmtu_cap : UScalar.cast .Usize h.payload_max.1 + v4.HEADER = ok mtu_cap)
    (hcap_op : (if mtu_cap < h.icmp.size then ok mtu_cap else ok h.icmp.size) = ok capU)
    (hhl8 : hl_u + 8#usize = ok hl8) (hnot_lt_hl8 : ¬ (capU < hl8))
    (hi4 : capU - hl_u = ok i4) (hroomU : i4 - 8#usize = ok roomU)
    (hpay_op : (if Slice.len data > roomU then
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) data { «end» := roomU }
       else ok data) = ok pay)
    (htotU : hl8 + Slice.len pay = ok totU)
    (hslot_op : icmp.Icmp.slot mem h.icmp = ok (none, slot_back)) :
    v4.send_echo_with_route mem h from_ route request data =
      ok { h with icmp := slot_back none } := by
  unfold v4.send_echo_with_route
  refine step_bind hi_c4 ?_
  refine step_bind hopt_len ?_
  refine step_bind hhl_u ?_
  refine step_bind hohop ?_
  have hmtu_cap' : UScalar.cast .Usize h.payload_max.1 + v4.HEADER = ok mtu_cap := hmtu_cap
  cases hpm : h.payload_max with
  | mk p4 p6 =>
    rw [hpm] at hmtu_cap'
    dsimp only at hmtu_cap'
    refine step_bind (a := UScalar.cast .Usize p4) rfl ?_
    refine step_bind hmtu_cap' ?_
    refine step_bind hcap_op ?_
    refine step_bind hhl8 ?_
    refine Eq.trans (ite_eq_right_iff.mpr (fun h => absurd h hnot_lt_hl8)) ?_
    refine step_bind hi4 ?_
    refine step_bind hroomU ?_
    refine step_bind hpay_op ?_
    refine step_bind htotU ?_
    refine step_bind hslot_op ?_
    rfl

/-- `v4.send_echo_with_route` with a reply slot: it writes the reply into the slot and pushes it
onto the ring, given each step's result. -/
private theorem send_echo_with_route_push_run {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb) (h : Host M A4 A6 R4 R6 Sl Re Ms Mb)
    (from_ : U32) (route : v4.ReturnRoute) (request : fictionet_proto_ip.icmp.Echo) (data : Slice U8)
    {i_c4 opt_len hl_u mtu_cap capU hl8 i4 roomU totU nw : Usize}
    {hop : fictionet_core.addresses.Address}
    {pay place out0 s_pay s_pay1 s2 s3 s5 s6 out18 : Slice U8} {ok_s : Bool}
    {slot_back : Option (Slice U8) → icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb}
    {back0 back1 back2 back3 : Slice U8 → Slice U8} {icmp' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb}
    (hi_c4 : route.count * 4#usize = ok i_c4) (hopt_len : 4#usize + i_c4 = ok opt_len)
    (hhl_u : v4.HEADER + opt_len = ok hl_u)
    (hohop : Host.next_hop4_for mem h from_ route.dst 0#u8 = ok (some hop))
    (hmtu_cap : UScalar.cast .Usize h.payload_max.1 + v4.HEADER = ok mtu_cap)
    (hcap_op : (if mtu_cap < h.icmp.size then ok mtu_cap else ok h.icmp.size) = ok capU)
    (hhl8 : hl_u + 8#usize = ok hl8) (hnot_lt_hl8 : ¬ (capU < hl8))
    (hi4 : capU - hl_u = ok i4) (hroomU : i4 - 8#usize = ok roomU)
    (hpay_op : (if Slice.len data > roomU then
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) data { «end» := roomU }
       else ok data) = ok pay)
    (htotU : hl8 + Slice.len pay = ok totU)
    (hslot_op : icmp.Icmp.slot mem h.icmp = ok (some place, slot_back))
    (hnot_gt_pl : ¬ (totU > Slice.len place))
    (hmut0 : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8) place
        { «end» := totU } = ok (out0, back0))
    (hmut1 : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8) out0
        { start := hl8 } = ok (s_pay, back1))
    (hcopy1 : core.slice.Slice.copy_from_slice core.marker.CopyU8 s_pay pay = ok s_pay1)
    (hmut2 : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
        (back1 s_pay1) { start := hl_u } = ok (s2, back2))
    (hiw : fictionet_proto_ip.icmp.write { checksum := 0#u16, message := .V4EchoReply request } s2 =
        ok (core.result.Result.Ok nw, s3))
    (hnw8 : nw.val = 8)
    (hmut3 : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
        (back2 s3) { start := hl_u } = ok (s5, back3))
    (hseal_s5 : fictionet_proto_ip.icmp.seal4 s5 = ok (ok_s, s6))
    (hhdr_run : ∀ {α : Type} (cont : Slice U8 → Result α),
        writeRoutedEchoHdrK (back3 s6) hl_u i_c4 totU h.config.hop_limit from_ route cont = cont out18)
    (hpush : icmp.Icmp.push mem (slot_back (some (back0 out18))) totU hop = ok icmp') :
    v4.send_echo_with_route mem h from_ route request data = ok { h with icmp := icmp' } := by
  unfold v4.send_echo_with_route
  refine step_bind hi_c4 ?_
  refine step_bind hopt_len ?_
  refine step_bind hhl_u ?_
  refine step_bind hohop ?_
  have hmtu_cap' : UScalar.cast .Usize h.payload_max.1 + v4.HEADER = ok mtu_cap := hmtu_cap
  cases hpm : h.payload_max with
  | mk p4 p6 =>
    rw [hpm] at hmtu_cap'
    dsimp only at hmtu_cap'
    refine step_bind (a := UScalar.cast .Usize p4) rfl ?_
    refine step_bind hmtu_cap' ?_
    refine step_bind hcap_op ?_
    refine step_bind hhl8 ?_
    refine Eq.trans (ite_eq_right_iff.mpr (fun h => absurd h hnot_lt_hl8)) ?_
    refine step_bind hi4 ?_
    refine step_bind hroomU ?_
    refine step_bind hpay_op ?_
    refine step_bind htotU ?_
    refine step_bind hslot_op ?_
    refine Eq.trans (ite_eq_right_iff.mpr (fun h => absurd h hnot_gt_pl)) ?_
    refine step_bind hmut0 ?_
    refine step_bind hmut1 ?_
    refine step_bind hcopy1 ?_
    refine step_bind hmut2 ?_
    refine step_bind hiw ?_
    refine step_bind (a := (true, s3)) (by
      change (do let b1 ← (match nw.val with | 8 => ok true | _ => ok false); ok (b1, s3)) = ok (true, s3)
      rw [hnw8]; exact bind_ok true _) ?_
    refine Eq.trans (ite_eq_left_iff.mpr (fun h => absurd rfl h)) ?_
    refine step_bind hmut3 ?_
    refine step_bind hseal_s5 ?_
    have hstep := hhdr_run (fun out18' => do
      let i16 ← icmp.Icmp.push mem (slot_back (some (back0 out18'))) totU hop
      ok { h with icmp := i16, payload_max := (p4, p6) })
    refine Eq.trans hstep ?_
    refine step_bind hpush ?_
    rw [← hpm]

theorem send_echo_with_route_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hcnt_pos : 0 < s.host.icmp.count.val)
    (from_ : U32) (route : v4.ReturnRoute)
    (hk_sr : route.opt_kind = 131#u8 ∨ route.opt_kind = 137#u8)
    (hcnt_pos : 1 ≤ route.count.val) (hcnt_le9 : route.count.val ≤ 9)
    (request : fictionet_proto_ip.icmp.Echo) (data : Slice U8) :
    let hdr_len := 20 + (4 + route.count.val * 4)
    let room := c.mtu.val - hdr_len - 8
    ∃ h', v4.send_echo_with_route mem s.host from_ route request data = ok h' ∧
      h'.limit.last = s.host.limit.last ∧ h'.now = s.host.now ∧
      ((hop4For c e4 (redirOf s.host) from_ route.dst 0#u8 = none ∧ h' = s.host) ∨
       (s.host.icmp.len.val = s.host.icmp.count.val ∧ h' = s.host) ∨
       (∃ nh f out pay_w,
          hop4For c e4 (redirOf s.host) from_ route.dst 0#u8 = some nh ∧
          f.bytes.length ≤ c.mtu.val ∧
          f.nextHop = natBytes 4 nh.val ∧
          Carries4 out f ∧ Ipv4Whole out ∧
          out.header.ihl.toNat = hdr_len / 4 ∧
          out.header.tos.toNat = 0 ∧
          out.header.totalLength.toNat = hdr_len + 8 + pay_w.length ∧
          out.header.ttl.toNat = c.hop_limit.val ∧
          out.header.protocol.toNat = 1 ∧
          out.header.src = from_.bv ∧ out.header.dst = route.dst.bv ∧
          Icmp4Encodes (.echoReply 0 request.identifier.bv request.sequence.bv pay_w) out.payload ∧
          (if data.length ≤ room then pay_w = wire data.val
           else pay_w <+: wire data.val ∧ pay_w.length = room) ∧
          (if route.opt_kind = 131#u8
           then Ipv4Option.looseSourceRoute 4 ((route.hops.val.take route.count.val).map UScalar.bv)
           else Ipv4Option.strictSourceRoute 4 ((route.hops.val.take route.count.val).map UScalar.bv)) ∈ out.header.options ∧
          OwedFrameOk c e4 e6 g4 g6 (redirOf s.host) f ∧
          IpInv mem c e4 e6 g4 g6 { s with host := h' } (q.owe q.paths (some f)))) := by
  intro hdr_len room
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  have hmtu := hostOf_mtu4_ge_576 hinv.cfgOk
  have hicmp_sz := hinv.icmpSize
  have hhdr4 : v4.HEADER = 20#usize := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  have hicmp_n : v4.ICMP = 1#u8 := by unfold v4.ICMP; rfl
  obtain ⟨i_c4, hi_c4, hi_c4v⟩ := ok_of_spec (Usize.mul_spec (x := route.count) (y := 4#usize) (by scalar_tac))
  obtain ⟨opt_len, hopt_len, hopt_lenv⟩ := ok_of_spec (Usize.add_spec (x := 4#usize) (y := i_c4) (by scalar_tac))
  obtain ⟨hl_u, hhl_u, hhl_uv⟩ := ok_of_spec (Usize.add_spec (x := v4.HEADER) (y := opt_len) (by scalar_tac))
  have hhl_eq : hl_u.val = hdr_len := by dsimp only [hdr_len]; rw [hhl_uv, hopt_lenv, hi_c4v, hhdr4]; rfl
  obtain ⟨ohop, hohop, hohop_eq⟩ := ok_of_spec
    (next_hop4_for_spec mem s.host s4 hs4 hs4le hinv.defaults.2.1 from_ route.dst 0#u8)
  rw [hinv.cfgEq, hs4eq] at hohop_eq
  cases hhop_case : hop4For c e4 (redirOf s.host) from_ route.dst 0#u8 with
  | none =>
    rw [hhop_case] at hohop_eq; subst hohop_eq
    refine ⟨s.host, ?_, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
    unfold v4.send_echo_with_route
    simp only [hi_c4, hopt_len, hhl_u, hohop, bind_ok]; rfl
  | some nh =>
    rw [hhop_case] at hohop_eq; subst hohop_eq
    have hpmax1 : (UScalar.cast .Usize s.host.payload_max.1 : Usize).val = c.mtu.val - 20 := by
      rw [UScalar.cast_val_eq, hinv.pmax.1]
      have hnb : 65536 ≤ 2 ^ UScalarTy.Usize.numBits := by
        cases System.Platform.numBits_eq with
        | inl h => simp [UScalarTy.numBits, h]
        | inr h => simp [UScalarTy.numBits, h]
      exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨mtu_cap, hmtu_cap, hmtu_capv⟩ := ok_of_spec
      (Usize.add_spec (x := UScalar.cast .Usize s.host.payload_max.1) (y := v4.HEADER) (by scalar_tac))
    have hmtu_cap_eq : mtu_cap.val = c.mtu.val := by rw [hmtu_capv, hpmax1, hhdr4]; change c.mtu.val - 20 + 20 = c.mtu.val; omega
    let capU : Usize := if mtu_cap < s.host.icmp.size then mtu_cap else s.host.icmp.size
    have hcap_op : (if mtu_cap < s.host.icmp.size then ok mtu_cap else ok s.host.icmp.size) = ok capU := by
      dsimp only [capU]; split_ifs <;> rfl
    have hcap_eq : capU.val = c.mtu.val := by
      dsimp only [capU]; split_ifs with hlt
      · exact hmtu_cap_eq
      · have : s.host.icmp.size.val ≤ mtu_cap.val := by scalar_tac
        omega
    obtain ⟨hl8, hhl8, hhl8v⟩ := ok_of_spec (Usize.add_spec (x := hl_u) (y := 8#usize) (by scalar_tac))
    have hnot_lt_hl8 : ¬ (capU < hl8) := by
      show ¬ (capU.val < hl8.val); rw [hcap_eq, hhl8v, hhl_eq]; dsimp only [hdr_len]; change ¬ (c.mtu.val < (20 + (4 + route.count.val * 4)) + 8); omega
    obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (Usize.sub_spec (x := capU) (y := hl_u) (by rw [hcap_eq, hhl_eq]; dsimp only [hdr_len]; omega))
    obtain ⟨roomU, hroomU, hroomUv⟩ := ok_of_spec (Usize.sub_spec (x := i4) (y := 8#usize) (by rw [hi4v.1, hcap_eq, hhl_eq]; dsimp only [hdr_len]; change 8 ≤ c.mtu.val - (20 + (4 + route.count.val * 4)); omega))
    have hroom_eq : roomU.val = room := by dsimp only [room, hdr_len] at hhl_eq ⊢; rw [hroomUv.1, hi4v.1, hcap_eq, hhl_eq]; rfl
    obtain ⟨pay, hpay_op, hpay_le, hpay_rel⟩ :
        ∃ pay : Slice U8,
          (if Slice.len data > roomU then
            core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) data { «end» := roomU }
           else ok data) = ok pay ∧
          pay.length ≤ room ∧
          (if data.length ≤ room then wire pay.val = wire data.val
           else wire pay.val <+: wire data.val ∧ pay.length = room) := by
      by_cases hgt : Slice.len data > roomU
      · have hgt' : room < data.length := by
          have : roomU.val < (Slice.len data).val := hgt
          simpa [Slice.len, Slice.length, hroom_eq] using this
        obtain ⟨d1, hd1, hd1_eq, hd1_len⟩ := ok_of_spec (show
            core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) data
              { «end» := roomU } ⦃ sl => sl.val = data.val.slice 0 roomU.val ∧ sl.length = roomU.val ⦄ by
          step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
        refine ⟨d1, by simp only [hgt, ↓reduceIte, hd1], by omega, ?_⟩
        simp only [show ¬ data.length ≤ room by omega, ↓reduceIte]
        refine ⟨?_, by omega⟩
        rw [hd1_eq, List.slice, List.drop_zero, wire_take]; exact List.take_prefix _ _
      · have hle' : data.length ≤ room := by
          have : ¬ (roomU.val < (Slice.len data).val) := hgt
          change ¬ roomU.val < data.length at this; omega
        exact ⟨data, by simp only [hgt, ↓reduceIte], hle', by simp only [hle', ↓reduceIte]⟩
    obtain ⟨totU, htotU, htotUv⟩ := ok_of_spec (Usize.add_spec (x := hl8) (y := Slice.len pay) (by
      have hmtu_hi := (hostOf_mtu4_ge_576 hinv.cfgOk).2
      have hplen_val : (Slice.len pay).val = pay.length := rfl
      have : hl8.val + (Slice.len pay).val ≤ 65535 := by
        rw [hhl8v, hhl_eq, hplen_val]; dsimp only [room, hdr_len] at hpay_le ⊢; omega
      scalar_tac))
    have htot_eq : totU.val = hdr_len + 8 + pay.length := by
      rw [htotUv, hhl8v, hhl_eq]; rfl
    have htot_le_mtu : totU.val ≤ c.mtu.val := by rw [htot_eq]; dsimp only [room, hdr_len] at hpay_le ⊢; omega
    by_cases hfull : s.host.icmp.len.val = s.host.icmp.count.val
    · obtain ⟨slot_back, hslot_op, hback_eq⟩ :=
        IpLayerQueue.slot_full mem s.host.icmp q.owed hinv.owed hinv.icmpCountHalf hfull
      refine ⟨s.host, ?_, rfl, rfl, Or.inr (Or.inl ⟨hfull, rfl⟩)⟩
      rw [send_echo_with_route_full_run mem s.host from_ route request data hi_c4 hopt_len hhl_u hohop
        hmtu_cap hcap_op hhl8 hnot_lt_hl8 hi4 hroomU hpay_op htotU hslot_op, hback_eq]
    · have hlt_cnt : s.host.icmp.len.val < s.host.icmp.count.val := by
        have := hinv.owed.2.2.1; omega
      obtain ⟨place, slot_back, hslot_op, hplen, hback_all⟩ :=
        IpLayerQueue.slot_push mem hinv.memLaws s.host.icmp q.owed hinv.owed hinv.icmpCountHalf hlt_cnt
      have hnot_gt_pl : ¬ (totU > Slice.len place) := by
        show ¬ (totU.val > place.length); omega
      obtain ⟨⟨out0, back0⟩, hmut0, _, hout0_len, hback0⟩ := ok_of_spec (show
          core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8) place
            { «end» := totU } ⦃ r =>
            r.1.val = place.val.slice 0 totU.val ∧ r.1.length = totU.val ∧
            ∀ s', (r.2 s').val = place.val.setSlice! 0 s'.val ⦄ by
        step as ⟨s', hs', hsl', hbk⟩; exact ⟨hs', hsl', fun t => hbk t⟩)
      obtain ⟨⟨s_pay, back1⟩, hmut1, _, hs_pay_len, hback1⟩ := ok_of_spec (show
          core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8) out0
            { start := hl8 } ⦃ r =>
            r.1.val = out0.val.drop hl8.val ∧ r.1.length = out0.length - hl8.val ∧
            ∀ s', (r.2 s').val = out0.val.setSlice! hl8.val s'.val ⦄ by
        step as ⟨s', hs', hsl', hbk⟩; exact ⟨hs', hsl', fun t => hbk t⟩)
      have hsp_eq_pay : s_pay.length = pay.length := by
        rw [hs_pay_len, hout0_len, htot_eq, hhl8v, hhl_eq]; omega
      obtain ⟨s_pay1, hcopy1, hs_pay1_v⟩ := ok_of_spec (show
          core.slice.Slice.copy_from_slice core.marker.CopyU8 s_pay pay ⦃ r => r.val = pay.val ⦄ by
        step as ⟨r, hr⟩; exact congrArg Slice.val hr)
      let out1 := back1 s_pay1
      have hout1_len : out1.length = totU.val := by
        show out1.val.length = totU.val; rw [hback1, List.length_setSlice!]; exact hout0_len
      have hout1_drop_hl8 : out1.val.drop hl8.val = pay.val := by
        rw [hback1, hs_pay1_v]
        have h1 : pay.val.length = totU.val - hl8.val := by simp [Slice.length] at htotUv ⊢; omega
        have h2 : out0.val.length = totU.val := hout0_len
        rw [drop_setSlice_same _ _ _ (by omega), List.drop_eq_nil_of_le (by omega), List.append_nil]
      obtain ⟨⟨s2, back2⟩, hmut2, hs2_v, hs2_len, hback2⟩ := ok_of_spec (show
          core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8) out1
            { start := hl_u } ⦃ r =>
            r.1.val = out1.val.drop hl_u.val ∧ r.1.length = out1.length - hl_u.val ∧
            ∀ s', (r.2 s').val = out1.val.setSlice! hl_u.val s'.val ⦄ by
        step as ⟨s', hs', hsl', hbk⟩; exact ⟨hs', hsl', fun t => hbk t⟩)
      have hs2_len_eq : s2.length = 8 + pay.length := by rw [hs2_len, hout1_len, htot_eq, hhl_eq]; omega
      have hs2_drop8 : s2.val.drop 8 = pay.val := by
        rw [hs2_v, List.drop_drop, show hl_u.val + 8 = hl8.val by omega, hout1_drop_hl8]
      obtain ⟨⟨r_w, s3⟩, hiw, hwrite_ok⟩ := ok_of_spec
        (IcmpWrite.write_ok_cases { checksum := 0#u16, message := .V4EchoReply request } s2)
      have hr_w_ok : ∃ nw : Usize, r_w = .Ok nw ∧ nw.val = 8 ∧ s3.length = s2.length := by
        cases r_w with
        | Ok nw =>
          obtain ⟨_, _, _, _, _, _, _, hnf, _, hs3l, _⟩ := hwrite_ok
          refine ⟨nw, rfl, ?_, hs3l⟩
          simp [IcmpWrite.fieldsOf, Wire.beBytes] at hnf; exact hnf
        | Err err =>
          exfalso
          obtain ⟨o', ho'⟩ := v4_icmp_write_ok (.V4EchoReply request) s2 (by omega) trivial
          rw [ho'] at hiw
          have heq : (core.result.Result.Ok 8#usize, o') = (core.result.Result.Err err, s3) := by
            simpa only [Result.ok.injEq] using hiw
          exact absurd (Prod.mk.inj heq).1 (fun h => by cases h)
      obtain ⟨nw, rfl, hnw8, hs3_len⟩ := hr_w_ok
      obtain ⟨⟨ok_s, s6⟩, hseal, _, _, _⟩ := ok_of_spec (IcmpChecksum.icmp4_seal s3)
      have hws := IcmpWrite.icmp4_write_seal { checksum := 0#u16, message := .V4EchoReply request } s2 trivial
      rw [hiw, bind_ok] at hws
      change (do let (ok', o') ← fictionet_proto_ip.icmp.seal4 s3; ok (core.result.Result.Ok (nw, ok'), o')) ⦃ _ ⦄ at hws
      rw [hseal, bind_ok] at hws
      change ok (core.result.Result.Ok (nw, ok_s), s6) ⦃ _ ⦄ at hws
      rw [WP.spec_ok] at hws
      obtain ⟨_, hlen6, _, henc_i⟩ := hws
      -- Match `s3` with `s5 = out2[hl_u..]`:
      let out2 := back2 s3
      have hout2_len : out2.length = totU.val := by
        show out2.val.length = totU.val; rw [hback2, List.length_setSlice!]; exact hout1_len
      obtain ⟨⟨s5, back3⟩, hmut3, hs5_v, _, hback3⟩ := ok_of_spec (show
          core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8) out2
            { start := hl_u } ⦃ r =>
            r.1.val = out2.val.drop hl_u.val ∧ r.1.length = out2.length - hl_u.val ∧
            ∀ s', (r.2 s').val = out2.val.setSlice! hl_u.val s'.val ⦄ by
        step as ⟨s', hs', hsl', hbk⟩; exact ⟨hs', hsl', fun t => hbk t⟩)
      have hs5_is_s3 : s5 = s3 := by
        apply Slice.ext s5 s3
        rw [hs5_v, hback2]
        have h1 : s3.val.length = totU.val - hl_u.val := by show s3.length = _; rw [hs3_len, hs2_len_eq]; omega
        have h2 : out1.val.length = totU.val := hout1_len
        rw [drop_setSlice_same _ _ _ (by omega), List.drop_eq_nil_of_le (by omega), List.append_nil]
      have hseal_s5 : fictionet_proto_ip.icmp.seal4 s5 = ok (ok_s, s6) := by
        rw [hs5_is_s3]; exact hseal
      -- Now step through the IPv4 header + route option writes on `out3 = back3 s6`!
      let out3 := back3 s6
      have hout3_len : out3.length = totU.val := by
        show out3.val.length = totU.val; rw [hback3, List.length_setSlice!]; exact hout2_len
      have hout3_drop_hl : out3.val.drop hl_u.val = s6.val := by
        rw [hback3]
        have h1 : s6.val.length = totU.val - hl_u.val := by
          show s6.length = _; rw [hlen6, hs2_len_eq, htot_eq, hhl_eq]; omega
        have h2 : out2.val.length = totU.val := hout2_len
        rw [drop_setSlice_same _ _ _ (by omega), List.drop_eq_nil_of_le (by omega), List.append_nil]
      obtain ⟨out18, dg, hhdr_run, hlen18, henc4, hmean_f, hihl4, htl4, htos4, hdf4, hmf4, hfo4,
          httl4, hpr4, hsrc4, hdst4, hpay4, hopt_mem, hb0_18, hsrc_18, hdst_18, htos_18⟩ :=
        writeRoutedEchoHdr_spec out3 hl_u i_c4 totU s.host.config.hop_limit from_ route s6
          hk_sr hcnt_pos hcnt_le9 hi_c4 hi_c4v hhl_eq hout3_len
          (by rw [hlen6, hs2_len_eq, htot_eq, hhl_eq]; omega)
          (by have := (hostOf_mtu4_ge_576 hinv.cfgOk).2; omega) hout3_drop_hl
      -- Push onto `host.icmp`:
      let place1 := back0 out18
      have hplace1_len : place1.length = s.host.icmp.size.val := by
        show place1.val.length = _; rw [hback0, List.length_setSlice!]; exact hplen
      have hplace1_take : place1.val.take totU.val = out18.val := by
        rw [hback0]
        have hl18 : out18.val.length = totU.val := hlen18
        unfold List.setSlice!
        have hle_p : totU.val ≤ place.val.length := by show totU.val ≤ place.length; omega
        simp only [Nat.zero_add, Nat.sub_zero, List.take_zero, List.nil_append, hl18, Nat.min_eq_left hle_p]
        rw [List.take_append_of_le_length (by simp [hl18]), List.take_take, Nat.min_self,
          List.take_of_length_le (by rw [hl18])]
      obtain ⟨_, _, _, _, _, hpush_fn⟩ := hback_all place1 hplace1_len
      obtain ⟨icmp', hpush, howes', hcnt_eq', hsz_eq'⟩ := hpush_fn totU
        (.V4 (core.num.U32.to_be_bytes nh)) (by omega)
      have hrun_eq : v4.send_echo_with_route mem s.host from_ route request data =
          ok { s.host with icmp := icmp' } :=
        send_echo_with_route_push_run mem s.host from_ route request data hi_c4 hopt_len hhl_u hohop
          hmtu_cap hcap_op hhl8 hnot_lt_hl8 hi4 hroomU hpay_op htotU hslot_op hnot_gt_pl hmut0 hmut1
          hcopy1 hmut2 hiw hnw8 hmut3 hseal_s5 hhdr_run hpush
      have hf_eq : (⟨addrOf (.V4 (core.num.U32.to_be_bytes nh)), wire (place1.val.take totU.val), 0⟩ : StackBoundary.Frame) =
          ⟨natBytes 4 nh.val, wire out18.val, 0⟩ := by
        simp [addrOf, u32_to_be_bytes_wire, hplace1_take]
      rw [hf_eq] at howes'
      have hd8 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) s2.val).drop 8 = wire pay.val := by
        rw [← List.map_drop, hs2_drop8]; rfl
      clear hmut0 hback0 hmut1 hback1 hcopy1 hmut2 hback2 hiw hseal hmut3 hback3 hseal_s5
        hhdr_run hpush hslot_op hback_all hplace1_len hplace1_take hf_eq hwrite_ok
        hs5_is_s3 hs5_v hs2_v hout1_drop_hl8 hs2_drop8 hsp_eq_pay hout3_drop_hl
      let f : StackBoundary.Frame := ⟨natBytes 4 nh.val, wire out18.val, 0⟩
      have hf_len : f.bytes.length = totU.val := by dsimp only [f]; rw [wire_length]; exact hlen18
      have hnot6 : ¬ (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) := by
        rintro ⟨_, h6⟩; rw [show byteAt f.bytes 0 = 64 + hl_u.val / 4 from hb0_18, hhl_eq] at h6
        dsimp only [hdr_len] at h6; omega
      have hkey4_f : Whole.key4 f.bytes = ⟨false, natBytes 4 from_.val, natBytes 4 route.dst.val, 0⟩ := by
        simp [Whole.key4, f, hsrc_18, hdst_18, htos_18]
      have howed_f : OwedFrameOk c e4 e6 g4 g6 (redirOf s.host) f := by
        unfold OwedFrameOk
        have hdec : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = false := decide_eq_false hnot6
        refine ⟨hf_len.le.trans htot_le_mtu, rfl,
          fun _ => ⟨⟨dg, hmean_f, hdf4, hmf4, hfo4⟩, by rw [show byteAt f.bytes 0 = 64 + hl_u.val / 4 from hb0_18]; exact echo_nibble4 _ _ (by rw [hhl_eq]) hcnt_le9⟩, fun st hst => ?_⟩
        rw [hdec]; simp only [Bool.false_eq_true, ↓reduceIte, hkey4_f]
        have hfh := firstHop4_of_hop4For c e4 e6 g4 g6 (redirOf s.host) st hst from_ route.dst 0#u8
        rw [hhop_case] at hfh; exact hfh
      have hinv' : IpInv mem c e4 e6 g4 g6 { s with host := { s.host with icmp := icmp' } }
          (q.owe q.paths (some f)) :=
        { memLaws := hinv.memLaws, cfgEq := hinv.cfgEq, cfgOk := hinv.cfgOk,
          pmax := hinv.pmax, addr4 := hinv.addr4, addr6 := hinv.addr6,
          groups4 := hinv.groups4, groups6 := hinv.groups6,
          last4 := hinv.last4, last4Redir := hinv.last4Redir, last6 := hinv.last6,
          reasm := hinv.reasm, reasmV4Ok := hinv.reasmV4Ok,
          owed := howes',
          icmpCountHalf := by rw [hcnt_eq']; exact hinv.icmpCountHalf,
          icmpSize := by rw [hsz_eq']; exact hinv.icmpSize,
          owedOk := by
            intro fr hfr
            simp only [State.owe, Option.toList_some, List.mem_append, List.mem_singleton] at hfr
            rcases hfr with hm | rfl
            · exact hinv.owedOk fr hm
            · exact howed_f
          limit := hinv.limit, limit4 := hinv.limit4, limitNow := hinv.limitNow, paths := hinv.paths,
          sent4Atomic := hinv.sent4Atomic, heldNone := hinv.heldNone, holdNone := hinv.holdNone, defaults := hinv.defaults, frozen := hinv.frozen_of rfl rfl rfl hcnt_eq' rfl, sound := hinv.sound, v4Live := hinv.v4Live, pmtu := hinv.pmtu, pmtu4 := hinv.pmtu4, acquiring4 := hinv.acquiring4 }
      have hx_enc : Icmp4Encodes (.echoReply 0 request.identifier.bv request.sequence.bv (wire pay.val)) dg.payload := by
        rw [hpay4]
        have hbv16 : ∀ u : U16, BitVec.ofNat 16 u.val = u.bv := fun u =>
          BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt (u16_lt u)])
        simpa [wire, hd8, hbv16] using henc_i
      refine ⟨{ s.host with icmp := icmp' }, hrun_eq, rfl, rfl, Or.inr (Or.inr ⟨nh, f, dg, wire pay.val, rfl,
        hf_len.le.trans htot_le_mtu, rfl, ⟨henc4, by rw [htos4]⟩, ⟨hfo4, hmf4⟩, by rw [hihl4, hhl_eq],
        htos4, by rw [htl4, htot_eq, wire_length],
        by rw [httl4, hinv.cfgEq], hpr4, hsrc4, hdst4,
        hx_enc, by simpa [wire_length] using hpay_rel, hopt_mem, howed_f, hinv'⟩)⟩

/-- Unconditional IPv4 ICMP Echo Request handler (`v4.echo`), covering both direct
and source-routed Echo Replies, forbidden reply targets, and no-route cases. -/
theorem v4_echo_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hcnt_pos : 0 < s.host.icmp.count.val)
    (h : fictionet_proto_ip.ipv4.Header) (req : fictionet_proto_ip.icmp.Echo) (p : Slice U8)
    (w : List UInt8) (hw_eq : w = wire p.val)
    (hw : WellFormed4 w) (hwh : Whole4 w) (hclean : Clean4 w) (hp1 : v4Protocol w = 1)
    (link : StackBoundary.LinkCast) (hnl_b : link ≠ .broadcast)
    (haddr : Addressed4 (hostOf c e4 e6 g4 g6) w link)
    (hloc_d : IsLocal4 e4 h.destination)
    (hhl : h.header_len.val = v4HeaderLen w) (htl : h.total_len.val = v4TotalLength w)
    (hsrc : h.source.val = v4Src w) (hdst : h.destination.val = v4Dst w)
    (d_m : Ipv4Datagram) (hdm : ipv4Meaning w = some d_m) (hdm_pay : d_m.payload = payload4 w)
    (h8 : 8 ≤ (payload4 w).length) (hcv : ChecksumVerifies (payload4 w))
    (ht8 : byteAt (payload4 w) 0 = 8) (hc0 : byteAt (payload4 w) 1 = 0)
    (hmean_echo : icmp4Meaning (payload4 w) = some (.echo 0 req.identifier.bv req.sequence.bv ((payload4 w).drop 8)))
    (t : Nat) :
    ∃ h', v4.echo mem s.host h req p = ok h' ∧
      h'.limit.last = s.host.limit.last ∧ h'.now = s.host.now ∧
      ((s.host.icmp.len.val = s.host.icmp.count.val ∧ IpInv mem c e4 e6 g4 g6 { s with host := h' } q) ∨
       (∃ act owe,
          Answer4 (hostOf c e4 e6 g4 g6) ipChoices t q.paths w link act owe q.paths ∧
          IpInv mem c e4 e6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe })) := by
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  have hmtu := hostOf_mtu4_ge_576 hinv.cfgOk
  have hicmp_sz := hinv.icmpSize
  have hhdr4 : v4.HEADER = 20#usize := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  obtain ⟨spec_c, hspec_c, hown_c, hdst_c⟩ :=
    specDest_choice c e4 e6 g4 g6 hinv.cfgOk w hw.1 link haddr d_m hdm
  have hia : IcmpAccepted4 (hostOf c e4 e6 g4 g6) w link :=
    ⟨⟨hw, hwh, haddr, hclean⟩, hp1, fun _ => ⟨hcv, h8, Or.inr (Or.inr (Or.inl ht8))⟩⟩
  have hno_err : ∀ e, ¬ Icmp4HasError d_m.payload e := by
    intro e he; rw [hdm_pay] at he
    cases e with
    | truncated =>
      unfold Icmp4HasError icmpType at he; rw [ht8] at he
      rw [show icmp4MinLength 8 = 8 by decide] at he
      omega
    | badChecksum => exact he.2 hcv
    | trailingOctets => unfold Icmp4HasError icmp4FixedLength icmpType at he; rw [ht8] at he; simp at he
    | undefinedCode => unfold Icmp4HasError icmpType icmpCode icmp4CodeZeroTypes at he; rw [ht8, hc0] at he; simp at he
    | shortQuote => unfold Icmp4HasError icmpType at he; rw [ht8] at he; simp at he
  have hdst_nb : destination4 w = natBytes 4 h.destination.val := by
    have h4 : (destination4 w).length = 4 := by simp [destination4, slice]; have := hw.1; omega
    rw [← natBytes_addr4 _ h4]; congr 1; simp only [addr4, BitVec.toNat_ofNat]
    have hbe : beNat (destination4 w) 0 4 = h.destination.val := by
      rw [hdst]; unfold destination4 v4Dst be32
      simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp [List.getElem?_take, List.getElem?_drop]
    rw [hbe, Nat.mod_eq_of_lt (u32_lt h.destination)]
  have hsrc_dm : d_m.header.src = h.source.bv := by
    unfold ipv4Meaning at hdm; dsimp only at hdm
    split at hdm
    · split at hdm
      · cases hdm; exact BitVec.eq_of_toNat_eq (by simp [← hsrc, Nat.mod_eq_of_lt (u32_lt h.source)])
      · cases hdm
    · cases hdm
  obtain ⟨hnb_d, hlt14_d, hne0_d, hne127_d⟩ := local4_facts c e4 e6 g4 g6 hinv.cfgOk h.destination hloc_d
  have hspec_eq : spec_c = some (destination4 w) := by
    have hbf : broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 w) = false :=
      Bool.eq_false_iff.mpr (by rw [ne_eq, hdst_nb, broadcastTo4_hostOf_iff]; exact hnb_d)
    have hmf_d : multicast4 (destination4 w) = false :=
      Bool.eq_false_iff.mpr (by rw [ne_eq, hdst_nb, multicast4_natBytes]; omega)
    unfold SpecDest at hspec_c
    simp only [Bool.false_eq_true, ↓reduceIte, hbf, hmf_d, Bool.or_self] at hspec_c
    exact hspec_c
  have hspec_bv : addr4 (spec_c.getD []) = h.destination.bv := by
    rw [hspec_eq]; simp only [Option.getD_some]; rw [hdst_nb, addr4_natBytes h.destination]
  -- Helper: build `Answer4 ... .discard []` from a discard reason:
  have hdisc_ans : (v4IsThisNetwork d_m.header.src ∨ v4ReplyTargetForbidden (hostAddresses (hostOf c e4 e6 g4 g6)) (v4ReplyTarget d_m)) →
      ∃ act owe, Answer4 (hostOf c e4 e6 g4 g6) ipChoices t q.paths w link act owe q.paths ∧
        IpInv mem c e4 e6 g4 g6 { s with host := s.host } { q with owed := q.owed ++ owe } := by
    intro hwhy
    refine ⟨.discard, [], ⟨fun _ => ⟨d_m, hdm, fun _ =>
      ⟨.echo 0 req.identifier.bv req.sequence.bv ((payload4 w).drop 8), spec_c,
        by rw [hdm_pay]; exact hmean_echo, hspec_c, false, none, none, 0, 0,
        ⟨hown_c, hdst_c, by rw [hdm_pay]; exact hmean_echo, Or.inr ⟨rfl, Or.inr hwhy⟩⟩, rfl, rfl⟩,
      fun ⟨e, he⟩ => False.elim (hno_err e he)⟩, fun h => absurd hia h⟩,
      by have : { q with owed := q.owed ++ [] } = q := by cases q; simp
         rw [this]; exact hinv⟩
  -- Helper: given a target `tgt : U32` not forbidden, build `Ipv4HostMaySend` + `¬ directedBroadcast`:
  have hmay_send_of : ∀ (tgt : U32) (out : Ipv4Datagram),
      ¬ v4ReplyTargetForbidden (hostAddresses (hostOf c e4 e6 g4 g6)) tgt.bv →
      out.header.ttl.toNat = c.hop_limit.val →
      out.header.src = h.destination.bv → out.header.dst = tgt.bv →
      Ipv4HostMaySend (hostAddresses (hostOf c e4 e6 g4 g6)) false true false out ∧
      ¬ (hostAddresses (hostOf c e4 e6 g4 g6)).directedBroadcast out.header.dst ∧
      ¬ v4IsThisNetwork out.header.dst ∧ ¬ v4IsLoopback out.header.dst ∧
      ¬ v4IsLimitedBroadcast out.header.dst ∧ ¬ v4IsMulticast out.header.dst ∧ ¬ v4IsClassE out.header.dst := by
    intro tgt out hnf httl_o hsrc_o hdst_o
    unfold v4ReplyTargetForbidden at hnf; push Not at hnf
    obtain ⟨h0t, h127t, hlimt, hdirt, hmct, hcet⟩ := hnf
    refine ⟨⟨by rw [httl_o]; have := hinv.cfgOk.2.2.1; omega,
      Or.inl ⟨by rw [hsrc_o]; show (hostOf c e4 e6 g4 g6).local4 (natBytes 4 h.destination.val) = true
                 rw [local4_hostOf_iff]; exact hloc_d,
        by unfold v4IsThisNetwork; rw [hsrc_o]; change ¬ h.destination.val / 2 ^ 24 = 0; omega,
        by unfold v4IsLimitedBroadcast; rw [hsrc_o]; intro e; exact hnb_d (Or.inl (by simpa using e)),
        by rw [hsrc_o]; show ¬ (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 h.destination.val) = true
           rw [broadcast4_hostOf_iff]; intro h1; exact hnb_d (Or.inr (Or.inr h1)),
        by unfold v4IsMulticast; rw [hsrc_o]; change ¬ h.destination.val / 2 ^ 28 = 14; omega⟩,
      by rw [hdst_o]; exact h0t,
      fun _ => ⟨by unfold v4IsLoopback; rw [hsrc_o]; change ¬ h.destination.val / 2 ^ 24 = 127; omega,
        by rw [hdst_o]; exact h127t⟩,
      fun hc => by cases hc⟩,
      by rw [hdst_o]; exact hdirt,
      by rw [hdst_o]; exact h0t, by rw [hdst_o]; exact h127t,
      by rw [hdst_o]; exact hlimt, by rw [hdst_o]; exact hmct, by rw [hdst_o]; exact hcet⟩
  obtain ⟨s24, hs24, hs24v⟩ := ok_of_spec (show h.source >>> 24#i32 ⦃ r => r.val = h.source.val / 2 ^ 24 ⦄ by
    step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
  by_cases hs0 : s24 = 0#u32
  · refine ⟨s.host, by unfold v4.echo; simp [hs24, hs0], rfl, rfl, Or.inr ?_⟩
    apply hdisc_ans; left
    unfold v4IsThisNetwork; rw [hsrc_dm]
    have : h.source.val / 2 ^ 24 = 0 := by rw [← hs24v, hs0]; rfl
    exact this
  have hsnz : h.source.val / 2 ^ 24 ≠ 0 := fun e => hs0 (UScalar.eq_of_val_eq (by rw [hs24v, e]; rfl))
  have hnsrc0 : ¬ v4IsThisNetwork d_m.header.src := by
    unfold v4IsThisNetwork; rw [hsrc_dm]; exact hsnz
  -- Slice `data = p[h.header_len + 8 .. h.total_len]`:
  have hhl_tl := hw.2.2.2.1
  have htl_le := hw.2.2.2.2.1
  have hhl60 : h.header_len.val ≤ 60 := by
    rw [hhl]; unfold v4HeaderLen; have : v4Ihl w < 16 := by unfold v4Ihl; omega
    omega
  have hpay_len : (payload4 w).length = v4TotalLength w - v4HeaderLen w := by
    unfold payload4 slice; simp only [List.length_take, List.length_drop]; unfold v4HeaderLen at hhl_tl ⊢; omega
  have hhl8_le : h.header_len.val + 8 ≤ h.total_len.val := by omega
  have hpl_ge : h.total_len.val ≤ p.length := by
    have hp_len : p.length = w.length := by rw [hw_eq, wire_length]
    omega
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := h.header_len) (y := 8#usize) (by scalar_tac))
  obtain ⟨data, hdata, hdata_eq, hdata_len⟩ := ok_of_spec (show
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) p
        { start := i1, «end» := h.total_len } ⦃ sl =>
        sl.val = p.val.slice i1.val h.total_len.val ∧ sl.length = h.total_len.val - i1.val ⦄ by
    step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
  have hdata_w : wire data.val = (payload4 w).drop 8 := by
    rw [hdata_eq, hi1v, hw_eq, hhl, htl]; unfold payload4 slice v4HeaderLen
    unfold v4HeaderLen at hhl_tl hhl
    simp only [List.slice, wire_take, wire_drop, List.drop_drop, List.drop_take]
    rw [← hw_eq]; congr 1
  have hdl_eq : ((payload4 w).drop 8).length = data.length := by rw [← hdata_w, wire_length]
  -- Helper for the direct reply path (used both when `header_len = 20` and when `reverse_source_route = none`):
  have hdirect_path :
      v4ReplyTarget d_m = h.source.bv →
      (∀ out : Ipv4Datagram, out.header.dst = h.source.bv → ReturnRouteRule d_m out) →
      ∃ h', (do
        let b ← v4.reply_target_forbidden mem s.host h.source
        if b then ok s.host
        else
          let slot ← lift (core.num.Usize.saturating_sub s.host.icmp.size v4.HEADER)
          let (i2, _) := s.host.payload_max
          let max ← lift (UScalar.cast .Usize i2)
          let most ← if max < slot then ok max else ok slot
          let room ← lift (core.num.Usize.saturating_sub most 8#usize)
          let data1 ← if Slice.len data > room then
              core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) data { «end» := room }
            else ok data
          v4.send mem s.host (h.destination, h.source) (.V4EchoReply req) data1) = ok h' ∧
      h'.limit.last = s.host.limit.last ∧ h'.now = s.host.now ∧
      ((s.host.icmp.len.val = s.host.icmp.count.val ∧ IpInv mem c e4 e6 g4 g6 { s with host := h' } q) ∨
       (∃ act owe,
          Answer4 (hostOf c e4 e6 g4 g6) ipChoices t q.paths w link act owe q.paths ∧
          IpInv mem c e4 e6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe })) := by
    intro hrt_src hrrr_src
    obtain ⟨bforb, hbforb, hbforb_iff⟩ := ok_of_spec
      (reply_target_forbidden_spec mem c e4 e6 g4 g6 s.host s4 hs4 hs4le hs4eq h.source)
    cases bforb with
    | true =>
      refine ⟨s.host, by simp [hbforb], rfl, rfl, Or.inr ?_⟩
      apply hdisc_ans; right; rw [hrt_src]; exact hbforb_iff.mp rfl
    | false =>
      have hnf : ¬ v4ReplyTargetForbidden (hostAddresses (hostOf c e4 e6 g4 g6)) h.source.bv :=
        fun hf => by have := hbforb_iff.mpr hf; cases this
      let slotU : Usize := core.num.Usize.saturating_sub s.host.icmp.size v4.HEADER
      have hslot_val : slotU.val = s.host.icmp.size.val - 20 := by
        rw [CodecMeaning.usize_sat_sub_val, hhdr4]; rfl
      let maxU : Usize := UScalar.cast .Usize s.host.payload_max.1
      have hmax_val : maxU.val = c.mtu.val - 20 := by
        rw [UScalar.cast_val_eq, hinv.pmax.1]
        have hnb : 65536 ≤ 2 ^ UScalarTy.Usize.numBits := by
          cases System.Platform.numBits_eq with
          | inl h => simp [UScalarTy.numBits, h]
          | inr h => simp [UScalarTy.numBits, h]
        exact Nat.mod_eq_of_lt (by omega)
      let mostU : Usize := if maxU < slotU then maxU else slotU
      have hmost_op : (if maxU < slotU then ok maxU else ok slotU) = ok mostU := by
        dsimp only [mostU]; split_ifs <;> rfl
      have hmost_val : mostU.val = c.mtu.val - 20 := by
        dsimp only [mostU]; split_ifs with hlt
        · exact hmax_val
        · have : slotU.val ≤ maxU.val := by scalar_tac
          omega
      let roomU : Usize := core.num.Usize.saturating_sub mostU 8#usize
      have hroom_val : roomU.val = c.mtu.val - 28 := by
        rw [CodecMeaning.usize_sat_sub_val, hmost_val]; change (c.mtu.val - 20) - 8 = c.mtu.val - 28; omega
      obtain ⟨data1, hdata1_op, hdata1_le, hdata1_rel⟩ :
          ∃ data1 : Slice U8,
            (if Slice.len data > roomU then
              core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) data { «end» := roomU }
             else ok data) = ok data1 ∧
            data1.length ≤ c.mtu.val - 28 ∧
            (if data.length ≤ c.mtu.val - 28 then wire data1.val = wire data.val
             else wire data1.val <+: wire data.val ∧ data1.length = c.mtu.val - 28) := by
        by_cases hgt : Slice.len data > roomU
        · have hgt' : c.mtu.val - 28 < data.length := by
            have : roomU.val < (Slice.len data).val := hgt
            simpa [Slice.len, Slice.length, hroom_val] using this
          obtain ⟨d1, hd1, hd1_eq, hd1_len⟩ := ok_of_spec (show
              core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) data
                { «end» := roomU } ⦃ sl => sl.val = data.val.slice 0 roomU.val ∧ sl.length = roomU.val ⦄ by
            step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
          refine ⟨d1, by simp only [hgt, ↓reduceIte, hd1], by omega, ?_⟩
          simp only [show ¬ data.length ≤ c.mtu.val - 28 by omega, ↓reduceIte]
          refine ⟨?_, by omega⟩
          rw [hd1_eq, List.slice, List.drop_zero, wire_take]; exact List.take_prefix _ _
        · have hle' : data.length ≤ c.mtu.val - 28 := by
            have : ¬ (roomU.val < (Slice.len data).val) := hgt
            change ¬ roomU.val < data.length at this; omega
          exact ⟨data, by simp only [hgt, ↓reduceIte], hle', by simp only [hle', ↓reduceIte]⟩
      obtain ⟨h', hv4s, _, _, _, _, _, _, _, hlim', _, hnow', _, _, _, _, _, _, _, _, _, _, _, _, hsend_res⟩ :=
        v4_send_spec mem c e4 e6 g4 g6 s q hinv h.destination h.source (.V4EchoReply req) data1
          (.echoReply 0 req.identifier.bv req.sequence.bv (wire data1.val)) rfl trivial
          (by have : data1.length ≤ 65535 := by omega
              have : (65563 : Nat) ≤ Usize.max := by scalar_tac
              omega)
      have hdir_run : (do
          let b ← v4.reply_target_forbidden mem s.host h.source
          if b then ok s.host
          else
            let slot ← lift (core.num.Usize.saturating_sub s.host.icmp.size v4.HEADER)
            let (i2, _) := s.host.payload_max
            let max ← lift (UScalar.cast .Usize i2)
            let most ← if max < slot then ok max else ok slot
            let room ← lift (core.num.Usize.saturating_sub most 8#usize)
            let data1 ← if Slice.len data > room then
                core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) data { «end» := room }
              else ok data
            v4.send mem s.host (h.destination, h.source) (.V4EchoReply req) data1) = ok h' := by
        rw [hbforb, bind_ok]
        simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
        cases hpm : s.host.payload_max with
        | mk p4 p6 =>
          have hmost_op' : (if (UScalar.cast .Usize p4 : Usize) < slotU then ok (UScalar.cast .Usize p4 : Usize) else ok slotU) = ok mostU := by
            simpa [maxU, hpm] using hmost_op
          change (do
            let most ← if (UScalar.cast .Usize p4 : Usize) < slotU then ok (UScalar.cast .Usize p4 : Usize) else ok slotU
            let data1 ← if Slice.len data > core.num.Usize.saturating_sub most 8#usize then
                core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) data
                  { «end» := core.num.Usize.saturating_sub most 8#usize }
              else ok data
            v4.send mem s.host (h.destination, h.source) (.V4EchoReply req) data1) = ok h'
          rw [hmost_op', bind_ok, hdata1_op, bind_ok, hv4s]
      rcases hsend_res with ⟨hfail, hinv'⟩ |
        ⟨nh, f, out, _, _, _, hcar, hwhole_o, hihl_o, htos_o, htot_o, _, _, _, _, httl_o, hpr_o,
         hsrc_o, hdst_o, _, hx_o, _, hf_len, _, _, hinv'⟩
      · rcases hfail with hgt_mtu | hnone | hfull
        · omega
        · -- `hop4For = none`: exhibit pure witness `out` via `direct_echo_reply_witness`!
          obtain ⟨out, bout, henc_w, hwh_w, hihl_w, htl_w, htos_w, httl_w, hpr_w, hsrc_w, hdst_w, hx_w⟩ :=
            direct_echo_reply_witness h.destination h.source c.hop_limit req.identifier.bv req.sequence.bv (wire data1.val)
              (by rw [wire_length]; show 28 + data1.length ≤ 65535; omega)
          obtain ⟨hmay_w, hndir_w, h0w, h127w, hlimw, hmcw, hcew⟩ :=
            hmay_send_of h.source out hnf httl_w hsrc_w hdst_w
          have hrep_w : EchoReplyFor (addr4 (spec_c.getD []))
              (some (min (hostOf c e4 e6 g4 g6).mtu4 (q.paths.sendLimit (hostOf c e4 e6 g4 g6) (key4Datagram out)))) d_m out := by
            rw [sendLimit_hostOf c e4 e6 g4 g6 q.paths]
            simp only [show (key4Datagram out).ipv6 = false from rfl, Bool.false_eq_true, ↓reduceIte, hostOf, RfcFormIpReading.ipHostOf, min_self]
            refine ⟨⟨bout, henc_w⟩, hwh_w, by rw [httl_w]; exact hinv.cfgOk.2.2.1,
              hnsrc0, h0w, h127w, hlimw, hmcw, hcew,
              0, req.identifier.bv, req.sequence.bv, (payload4 w).drop 8, wire data1.val,
              by rw [hdm_pay]; exact hmean_echo, by rw [hsrc_w, hspec_bv], hpr_w, hx_w, ?_, hrrr_src out hdst_w⟩
            rw [hihl_w, hdl_eq]
            by_cases hle : data.length ≤ c.mtu.val - 28
            · simp only [show 5 * 4 + 8 + data.length ≤ c.mtu.val by omega, ↓reduceIte]
              simp only [hle, ↓reduceIte] at hdata1_rel; rw [hdata1_rel, hdata_w]
            · simp only [show ¬ 5 * 4 + 8 + data.length ≤ c.mtu.val by omega, ↓reduceIte]
              simp only [hle, ↓reduceIte] at hdata1_rel
              exact ⟨by rw [← hdata_w]; exact hdata1_rel.1, by rw [htl_w, wire_length]; change 28 + data1.length = _; omega⟩
          have hnofh : ¬ ∃ hop, FirstHop (hostOf c e4 e6 g4 g6) q.paths (key4Datagram out) hop := by
            have hk_eq : key4Datagram out = ⟨false, natBytes 4 h.destination.val, natBytes 4 h.source.val, 0⟩ := by
              unfold key4Datagram; rw [hsrc_w, hdst_w, htos_w]; rfl
            rw [hk_eq]
            have hfh := firstHop4_of_hop4For c e4 e6 g4 g6 (redirOf s.host) q.paths hinv.paths h.destination h.source 0#u8
            rw [hnone] at hfh; exact hfh
          refine ⟨h', hdir_run, congrArg icmp.Limit.last hlim', hnow', Or.inr ⟨.reply out, [], ?_, ?_⟩⟩
          · exact ⟨fun _ => ⟨d_m, hdm, fun _ =>
              ⟨.echo 0 req.identifier.bv req.sequence.bv ((payload4 w).drop 8), spec_c,
                by rw [hdm_pay]; exact hmean_echo, hspec_c, false, none, none, 0, 0,
                ⟨hown_c, hdst_c, by rw [hdm_pay]; exact hmean_echo,
                  Or.inl ⟨out, rfl, hmay_w, hndir_w, hrep_w⟩⟩,
                Or.inr ⟨rfl, hnofh⟩, rfl⟩,
              fun ⟨e, he⟩ => False.elim (hno_err e he)⟩, fun h => absurd hia h⟩
          · have : { q with owed := q.owed ++ [] } = q := by cases q; simp
            rw [this]; exact hinv'
        · -- Queue full: nothing is queued.
          exact ⟨h', hdir_run, congrArg icmp.Limit.last hlim', hnow', Or.inl ⟨hfull, hinv'⟩⟩
      · -- Reply frame `f` queued!
        obtain ⟨hmay_o, hndir_o, h0o, h127o, hlimo, hmco, hceo⟩ :=
          hmay_send_of h.source out hnf httl_o hsrc_o hdst_o
        have hrep_o : EchoReplyFor (addr4 (spec_c.getD []))
            (some (min (hostOf c e4 e6 g4 g6).mtu4 (q.paths.sendLimit (hostOf c e4 e6 g4 g6) (key4Datagram out)))) d_m out := by
          rw [sendLimit_hostOf c e4 e6 g4 g6 q.paths]
          simp only [show (key4Datagram out).ipv6 = false from rfl, Bool.false_eq_true, ↓reduceIte, hostOf, RfcFormIpReading.ipHostOf, min_self]
          refine ⟨⟨f.bytes, hcar.1⟩, hwhole_o, by rw [httl_o]; exact hinv.cfgOk.2.2.1,
            hnsrc0, h0o, h127o, hlimo, hmco, hceo,
            0, req.identifier.bv, req.sequence.bv, (payload4 w).drop 8, wire data1.val,
            by rw [hdm_pay]; exact hmean_echo, by rw [hsrc_o, hspec_bv], hpr_o, hx_o, ?_, hrrr_src out hdst_o⟩
          rw [hihl_o, hdl_eq]
          by_cases hle : data.length ≤ c.mtu.val - 28
          · simp only [show 5 * 4 + 8 + data.length ≤ c.mtu.val by omega, ↓reduceIte]
            simp only [hle, ↓reduceIte] at hdata1_rel; rw [hdata1_rel, hdata_w]
          · simp only [show ¬ 5 * 4 + 8 + data.length ≤ c.mtu.val by omega, ↓reduceIte]
            simp only [hle, ↓reduceIte] at hdata1_rel
            exact ⟨by rw [← hdata_w]; exact hdata1_rel.1, by rw [htot_o, hdata1_rel.2]; omega⟩
        refine ⟨h', hdir_run, congrArg icmp.Limit.last hlim', hnow', Or.inr ⟨.reply out, [f], ?_, hinv'⟩⟩
        exact ⟨fun _ => ⟨d_m, hdm, fun _ =>
          ⟨.echo 0 req.identifier.bv req.sequence.bv ((payload4 w).drop 8), spec_c,
            by rw [hdm_pay]; exact hmean_echo, hspec_c, false, none, none, 0, 0,
            ⟨hown_c, hdst_c, by rw [hdm_pay]; exact hmean_echo,
              Or.inl ⟨out, rfl, hmay_o, hndir_o, hrep_o⟩⟩,
            Or.inl ⟨Or.inl ⟨f, rfl, hcar, by
              rw [sendLimit_hostOf c e4 e6 g4 g6 q.paths]
              simp only [show (key4Datagram out).ipv6 = false from rfl, Bool.false_eq_true, ↓reduceIte, hostOf, RfcFormIpReading.ipHostOf, min_self]
              omega⟩, fun h => by cases h⟩, rfl⟩,
          fun ⟨e, he⟩ => False.elim (hno_err e he)⟩, fun h => absurd hia h⟩
  -- Now dispatch `h.header_len > 20` vs `h.header_len = 20`:
  by_cases hgt20 : h.header_len > v4.HEADER
  · have hhl_le_p : h.header_len.val ≤ p.length := by omega
    have h20 : (v4.HEADER).val = 20 := by rw [hhdr4]; rfl
    have h20_le : 20 ≤ h.header_len.val := by
      rw [hhl]; unfold v4HeaderLen; have := hw.2.2.1; omega
    obtain ⟨opts, hopts, hopts_eq, hopts_len⟩ := ok_of_spec (show
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) p
          { start := v4.HEADER, «end» := h.header_len } ⦃ sl =>
          sl.val = p.val.slice 20 h.header_len.val ∧ sl.length = h.header_len.val - 20 ⦄ by
      rw [hhdr4]; step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
    have hopts_w : wire opts.val = slice w 20 (v4HeaderLen w - 20) := by
      rw [hopts_eq, hhl]; unfold slice List.slice; rw [wire_take, wire_drop, ← hw_eq]
    obtain ⟨orsr, horsr, hrsr_spec⟩ := ok_of_spec
      (reverse_source_route_spec w hw hclean d_m hdm h.source hsrc opts hopts_w)
    cases orsr with
    | none =>
      obtain ⟨hrt_src, hrrr_src⟩ := hrsr_spec
      obtain ⟨h', hdir_run, hlim', hnow', hres⟩ := hdirect_path hrt_src hrrr_src
      refine ⟨h', ?_, hlim', hnow', hres⟩
      unfold v4.echo; simp only [hs24, hs0, hi1, hdata, hgt20, hopts, horsr, ↓reduceIte, bind_ok]
      exact hdir_run
    | some rtuple =>
      rcases rtuple with ⟨opt_kind, dst, hops, cnt⟩
      obtain ⟨hk_sr, hcnt_pos_r, hcnt_le9_r, hrt_dst, hrrr_dst⟩ := hrsr_spec
      obtain ⟨bforb, hbforb, hbforb_iff⟩ := ok_of_spec
        (reply_target_forbidden_spec mem c e4 e6 g4 g6 s.host s4 hs4 hs4le hs4eq dst)
      cases bforb with
      | true =>
        refine ⟨s.host, ?_, rfl, rfl, Or.inr ?_⟩
        · unfold v4.echo; simp only [hs24, hs0, hi1, hdata, hgt20, hopts, horsr, ↓reduceIte, bind_ok]
          change (do let b ← v4.reply_target_forbidden mem s.host dst; if b = true then ok s.host else _) = ok s.host
          simp only [hbforb, ↓reduceIte, bind_ok]
        · apply hdisc_ans; right; rw [hrt_dst]; exact hbforb_iff.mp rfl
      | false =>
        have hnf : ¬ v4ReplyTargetForbidden (hostAddresses (hostOf c e4 e6 g4 g6)) dst.bv :=
          fun hf => by have := hbforb_iff.mpr hf; cases this
        let route : v4.ReturnRoute := { opt_kind := opt_kind, dst := dst, hops := hops, count := cnt }
        obtain ⟨h', hsend_r, hlim', hnow', hres_r⟩ :=
          send_echo_with_route_spec mem c e4 e6 g4 g6 s q hinv hcnt_pos h.destination route
            hk_sr hcnt_pos_r hcnt_le9_r req data
        have hecho_run : v4.echo mem s.host h req p = ok h' := by
          unfold v4.echo
          simp only [hs24, hs0, hi1, hdata, hgt20, hopts, horsr, ↓reduceIte, bind_ok]
          change (do let b ← v4.reply_target_forbidden mem s.host dst; if b = true then ok s.host else v4.send_echo_with_route mem s.host h.destination route req data) = ok h'
          simp only [hbforb, Bool.false_eq_true, ↓reduceIte, bind_ok]
          exact hsend_r
        let hdr_len := 20 + (4 + cnt.val * 4)
        let room := c.mtu.val - hdr_len - 8
        rcases hres_r with ⟨hnone, rfl⟩ | ⟨hfull, rfl⟩ |
          ⟨nh, f, out, pay_w, _, hfle, _, hcar, hwh_o, hihl_o, htos_o, htot_o, httl_o, hpr_o,
           hsrc_o, hdst_o, hx_o, hpay_rel, hopt_mem, _, hinv'⟩
        · -- `hop4For = none`: exhibit pure witness `out` via `route_echo_reply_witness`!
          let pay_w : Bytes := (wire data.val).take room
          have hpay_len_w : pay_w.length ≤ room := by simp [pay_w]
          have h9_hops : hops.val.length = 9 := hops.property.trans (by rfl)
          obtain ⟨out, bout, henc_w, hwh_w, hihl_w, htl_w, htos_w, httl_w, hpr_w, hsrc_w, hdst_w, hx_w, hopt_w⟩ :=
            route_echo_reply_witness h.destination opt_kind hk_sr dst (hops.val.take cnt.val)
              (by rw [List.length_take, h9_hops, Nat.min_eq_left hcnt_le9_r]; exact hcnt_pos_r)
              (by rw [List.length_take, h9_hops, Nat.min_eq_left hcnt_le9_r]; exact hcnt_le9_r)
              c.hop_limit req.identifier.bv req.sequence.bv pay_w
              (by rw [List.length_take, h9_hops, Nat.min_eq_left hcnt_le9_r]; omega)
          obtain ⟨hmay_w, hndir_w, h0w, h127w, hlimw, hmcw, hcew⟩ :=
            hmay_send_of dst out hnf httl_w hsrc_w hdst_w
          have hihl_mul : out.header.ihl.toNat * 4 = hdr_len := by
            rw [hihl_w, List.length_take, h9_hops, Nat.min_eq_left hcnt_le9_r]; dsimp only [hdr_len]; omega
          have hrep_w : EchoReplyFor (addr4 (spec_c.getD []))
              (some (min (hostOf c e4 e6 g4 g6).mtu4 (q.paths.sendLimit (hostOf c e4 e6 g4 g6) (key4Datagram out)))) d_m out := by
            rw [sendLimit_hostOf c e4 e6 g4 g6 q.paths]
            simp only [show (key4Datagram out).ipv6 = false from rfl, Bool.false_eq_true, ↓reduceIte, hostOf, RfcFormIpReading.ipHostOf, min_self]
            refine ⟨⟨bout, henc_w⟩, hwh_w, by rw [httl_w]; have := hinv.cfgOk.2.2.1; omega,
              hnsrc0, h0w, h127w, hlimw, hmcw, hcew,
              0, req.identifier.bv, req.sequence.bv, (payload4 w).drop 8, pay_w,
              by rw [hdm_pay]; exact hmean_echo, by rw [hsrc_w, hspec_bv], hpr_w, hx_w, ?_, hrrr_dst out hdst_w hopt_w⟩
            rw [hihl_mul, hdl_eq]
            by_cases hle : data.length ≤ room
            · simp only [show hdr_len + 8 + data.length ≤ c.mtu.val by dsimp only [room, hdr_len] at hle ⊢; omega, ↓reduceIte]
              dsimp only [pay_w]; rw [List.take_of_length_le (by rw [wire_length]; exact hle), hdata_w]
            · simp only [show ¬ hdr_len + 8 + data.length ≤ c.mtu.val by dsimp only [room, hdr_len] at hle ⊢; omega, ↓reduceIte]
              refine ⟨by dsimp only [pay_w]; rw [← hdata_w]; exact List.take_prefix _ _, ?_⟩
              rw [htl_w, List.length_take, h9_hops, Nat.min_eq_left hcnt_le9_r]
              simp only [pay_w, List.length_take, wire_length]
              have hmin_r : min room data.length = room := Nat.min_eq_left (by omega)
              rw [hmin_r]; dsimp only [room, hdr_len]; omega
          have hnofh : ¬ ∃ hop, FirstHop (hostOf c e4 e6 g4 g6) q.paths (key4Datagram out) hop := by
            have hk_eq : key4Datagram out = ⟨false, natBytes 4 h.destination.val, natBytes 4 dst.val, 0⟩ := by
              unfold key4Datagram; rw [hsrc_w, hdst_w, htos_w]; rfl
            rw [hk_eq]
            have hfh := firstHop4_of_hop4For c e4 e6 g4 g6 (redirOf s.host) q.paths hinv.paths h.destination dst 0#u8
            rw [hnone] at hfh; exact hfh
          refine ⟨s.host, hecho_run, hlim', hnow', Or.inr ⟨.reply out, [], ?_, ?_⟩⟩
          · exact ⟨fun _ => ⟨d_m, hdm, fun _ =>
              ⟨.echo 0 req.identifier.bv req.sequence.bv ((payload4 w).drop 8), spec_c,
                by rw [hdm_pay]; exact hmean_echo, hspec_c, false, none, none, 0, 0,
                ⟨hown_c, hdst_c, by rw [hdm_pay]; exact hmean_echo,
                  Or.inl ⟨out, rfl, hmay_w, hndir_w, hrep_w⟩⟩,
                Or.inr ⟨rfl, hnofh⟩, rfl⟩,
              fun ⟨e, he⟩ => False.elim (hno_err e he)⟩, fun h => absurd hia h⟩
          · have : { q with owed := q.owed ++ [] } = q := by cases q; simp
            rw [this]; exact hinv
        · exact ⟨s.host, hecho_run, hlim', hnow', Or.inl ⟨hfull, hinv⟩⟩
        · -- Source-routed reply frame `f` queued!
          obtain ⟨hmay_o, hndir_o, h0o, h127o, hlimo, hmco, hceo⟩ :=
            hmay_send_of dst out hnf httl_o hsrc_o hdst_o
          have hihl_mul : out.header.ihl.toNat * 4 = hdr_len := by
            rw [hihl_o]; dsimp only [route, hdr_len]; omega
          have hrep_o : EchoReplyFor (addr4 (spec_c.getD []))
              (some (min (hostOf c e4 e6 g4 g6).mtu4 (q.paths.sendLimit (hostOf c e4 e6 g4 g6) (key4Datagram out)))) d_m out := by
            rw [sendLimit_hostOf c e4 e6 g4 g6 q.paths]
            simp only [show (key4Datagram out).ipv6 = false from rfl, Bool.false_eq_true, ↓reduceIte, hostOf, RfcFormIpReading.ipHostOf, min_self]
            refine ⟨⟨f.bytes, hcar.1⟩, hwh_o, by rw [httl_o]; have := hinv.cfgOk.2.2.1; omega,
              hnsrc0, h0o, h127o, hlimo, hmco, hceo,
              0, req.identifier.bv, req.sequence.bv, (payload4 w).drop 8, pay_w,
              by rw [hdm_pay]; exact hmean_echo, by rw [hsrc_o, hspec_bv], hpr_o, hx_o, ?_, hrrr_dst out hdst_o hopt_mem⟩
            rw [hihl_mul, hdl_eq]
            by_cases hle : data.length ≤ room
            · simp only [show hdr_len + 8 + data.length ≤ c.mtu.val by dsimp only [room, hdr_len] at hle ⊢; omega, ↓reduceIte]
              have hle' : data.length ≤ c.mtu.val - (20 + (4 + route.count.val * 4)) - 8 := hle
              simp only [hle', ↓reduceIte] at hpay_rel; rw [hpay_rel, hdata_w]
            · simp only [show ¬ hdr_len + 8 + data.length ≤ c.mtu.val by dsimp only [room, hdr_len] at hle ⊢; omega, ↓reduceIte]
              have hle' : ¬ data.length ≤ c.mtu.val - (20 + (4 + route.count.val * 4)) - 8 := hle
              simp only [hle', ↓reduceIte] at hpay_rel
              exact ⟨by rw [← hdata_w]; exact hpay_rel.1, by rw [htot_o, hpay_rel.2]; dsimp only [route, room, hdr_len]; omega⟩
          refine ⟨h', hecho_run, hlim', hnow', Or.inr ⟨.reply out, [f], ?_, hinv'⟩⟩
          exact ⟨fun _ => ⟨d_m, hdm, fun _ =>
            ⟨.echo 0 req.identifier.bv req.sequence.bv ((payload4 w).drop 8), spec_c,
              by rw [hdm_pay]; exact hmean_echo, hspec_c, false, none, none, 0, 0,
              ⟨hown_c, hdst_c, by rw [hdm_pay]; exact hmean_echo,
                Or.inl ⟨out, rfl, hmay_o, hndir_o, hrep_o⟩⟩,
              Or.inl ⟨Or.inl ⟨f, rfl, hcar, by
                rw [sendLimit_hostOf c e4 e6 g4 g6 q.paths]
                simp only [show (key4Datagram out).ipv6 = false from rfl, Bool.false_eq_true, ↓reduceIte, hostOf, RfcFormIpReading.ipHostOf, min_self]
                exact hfle⟩, fun h => by cases h⟩, rfl⟩,
            fun ⟨e, he⟩ => False.elim (hno_err e he)⟩, fun h => absurd hia h⟩
  · -- `h.header_len = 20`: no IPv4 options at all!
    have hhl20 : v4HeaderLen w = 20 := by
      have : h.header_len.val ≤ 20 := by
        have : ¬ (20 < h.header_len.val) := by intro hc; exact hgt20 (by rw [hhdr4]; scalar_tac)
        omega
      have : 20 ≤ v4HeaderLen w := by unfold v4HeaderLen; have := hw.2.2.1; omega
      omega
    have hno_opts : d_m.header.options = [] := by
      unfold ipv4Meaning at hdm; dsimp only at hdm
      rw [hhl20] at hdm
      simp only [Nat.sub_self, slice, List.take_zero, frameIpv4Options, interpretAll] at hdm
      split at hdm
      · injection hdm with hd; subst hd; rfl
      · cases hdm
    have hrt_src : v4ReplyTarget d_m = h.source.bv := by unfold v4ReplyTarget; rw [hno_opts, hsrc_dm]; rfl
    have hrrr_src : ∀ out : Ipv4Datagram, out.header.dst = h.source.bv → ReturnRouteRule d_m out := by
      intro out hout; unfold ReturnRouteRule; rw [hno_opts, hsrc_dm]; exact hout
    obtain ⟨h', hdir_run, hlim', hnow', hres⟩ := hdirect_path hrt_src hrrr_src
    refine ⟨h', ?_, hlim', hnow', hres⟩
    unfold v4.echo; simp only [hs24, hs0, hi1, hdata, hgt20, ↓reduceIte, bind_ok]
    exact hdir_run


end IpLayerV4
