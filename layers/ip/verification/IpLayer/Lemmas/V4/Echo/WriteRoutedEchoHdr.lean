import IpLayer.Lemmas.Send.Ipv4BuiltOfWrite
import IpLayer.Lemmas.V4.Base.V4IcmpWriteOk
import IpLayer.Lemmas.V4.Route.SendEchoWithRouteLoop
import IpLayer.Lemmas.WireMut
import IpLayer.Lemmas.SpecFields.Write4

/-! # IP layer proofs: V4 Echo

This file: `wr_after_set`, `step_bind`, `wr_after_slice`, `writeRoutedEchoHdrK`, `writeRoutedEchoHdr_spec`, `echo_nibble4`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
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

/-- The IPv4 header with a return source route that `writeRoutedEchoHdrK` writes over `out3`,
leaving `out18`, which encodes the datagram `dg` carrying the ICMP message `s6`. -/
private structure RoutedEchoHdr (out3 : Slice U8) (hl_u i_c4 totU : Usize)
    (hop_limit : U8) (from_ : U32) (route : v4.ReturnRoute) (s6 : Slice U8)
    (out18 : Slice U8) (dg : Ipv4Datagram) : Prop where
  writes : (∀ {α : Type} (cont : Slice U8 → Result α),
    writeRoutedEchoHdrK out3 hl_u i_c4 totU hop_limit from_ route cont = cont out18)
  bytes_length : out18.length = totU.val
  encodes : Ipv4Encodes dg (wire out18.val)
  meaning : ipv4Meaning (wire out18.val) false true = some dg
  header_ihl : dg.header.ihl.toNat = hl_u.val / 4
  header_total_length : dg.header.totalLength.toNat = totU.val
  header_tos : dg.header.tos.toNat = 0
  header_df : dg.header.df = true
  header_mf : dg.header.mf = false
  header_fragment_offset : dg.header.fragmentOffset.toNat = 0
  header_ttl : dg.header.ttl.toNat = hop_limit.val
  header_protocol : dg.header.protocol.toNat = 1
  header_src : dg.header.src = from_.bv
  header_dst : dg.header.dst = route.dst.bv
  payload : dg.payload = wire s6.val
  route_option : (if route.opt_kind = 131#u8
      then Ipv4Option.looseSourceRoute 4 ((route.hops.val.take route.count.val).map UScalar.bv)
      else Ipv4Option.strictSourceRoute 4 ((route.hops.val.take route.count.val).map UScalar.bv)) ∈ dg.header.options
  first_byte : byteAt (wire out18.val) 0 = 64 + hl_u.val / 4
  source_bytes : source4 (wire out18.val) = natBytes 4 from_.val
  destination_bytes : destination4 (wire out18.val) = natBytes 4 route.dst.val
  tos_byte : v4Tos (wire out18.val) = 0

/-- What `v4.send_echo_with_route_loop` writes from hop `k`, by name. -/
private structure RouteLoopOut (a : Std.Array U32 9#usize) (cnt k : Usize) (out out' : Slice U8) :
    Prop where
  length_eq : out'.length = out.length
  head_kept : out'.val.take (23 + k.val * 4) = out.val.take (23 + k.val * 4)
  tail_kept : out'.val.drop (23 + cnt.val * 4) = out.val.drop (23 + cnt.val * 4)
  hops_written : out'.val.slice (23 + k.val * 4) (23 + cnt.val * 4) =
    routeHopsBytes ((a.val.take cnt.val).drop k.val)

/-- `send_echo_with_route_loop_spec`, read by name. -/
private theorem route_loop_ok (a : Std.Array U32 9#usize) (cnt : Usize) (hcnt : cnt.val ≤ 9)
    (n : Nat) (k : Usize) (out : Slice U8) (hn : cnt.val - k.val ≤ n)
    (hlen : 23 + cnt.val * 4 ≤ out.length) :
    ∃ out', v4.send_echo_with_route_loop a cnt out k = ok out' ∧ RouteLoopOut a cnt k out out' := by
  obtain ⟨out', run, x_length_eq, x_head_kept, x_tail_kept, x_hops_written⟩ :=
    ok_of_spec (send_echo_with_route_loop_spec a cnt hcnt n k out hn hlen)
  exact ⟨out', run, x_length_eq, x_head_kept, x_tail_kept, x_hops_written⟩

/-- Writing `bs` into the window `sl[a..b]`: the window and its write-back `w`, the copied
window `s'` and the written slice `out'`, by name. -/
private structure WindowWrite (sl : Slice U8) (a b : Usize) (bs : Slice U8)
    (w : Slice U8 × (Slice U8 → Slice U8)) (s' out' : Slice U8) : Prop where
  out_eq : out' = w.2 s'
  index_mut : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) sl
    { start := a, «end» := b } = ok w
  copy : core.slice.Slice.copy_from_slice core.marker.CopyU8 w.1 bs = ok s'
  val_eq : out'.val = sl.val.setSlice! a.val bs.val
  length_eq : out'.length = sl.length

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
    ∃ out18 dg, RoutedEchoHdr out3 hl_u i_c4 totU hop_limit from_ route s6 out18 dg := by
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
      ∃ w s' out', WindowWrite sl a b bs w s' out' := by
    intro sl a b bs h1 h2 h3
    obtain ⟨s, bk, hm, hwin_s⟩ := slice_range_mut_ok sl { start := a, «end» := b } h1 h2
    have hsl : s.length = b.val - a.val := hwin_s.length_eq
    have hbk : ∀ t, (bk t).val = sl.val.setSlice! a.val t.val := hwin_s.back_eq
    have hlen_eq : s.length = bs.length := by omega
    obtain ⟨s', hc, hcv⟩ := ok_of_spec (show
        core.slice.Slice.copy_from_slice core.marker.CopyU8 s bs ⦃ r => r.val = bs.val ⦄ by
      step as ⟨r, hr⟩; exact congrArg Slice.val hr)
    exact ⟨(s, bk), s', bk s', {
      out_eq := rfl, index_mut := hm, copy := hc, val_eq := by rw [hbk, hcv]
      length_eq := by show (bk s').val.length = sl.val.length; rw [hbk, List.length_setSlice!] }⟩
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
  obtain ⟨⟨_, bk6⟩, s6', out6, hww_bk6⟩ := hwr_step out5 2#usize 4#usize (Array.to_slice (core.num.U16.to_be_bytes tot16)) (by decide) (by show 4 ≤ out5.length; omega) (hlen_u16 tot16)
  obtain rfl : out6 = bk6 s6' := hww_bk6.out_eq
  have hm6 := hww_bk6.index_mut
  have hc6 := hww_bk6.copy
  have hout6v := hww_bk6.val_eq
  have hlen6' := hww_bk6.length_eq
  obtain ⟨⟨_, bk7⟩, s7', out7, hww_bk7⟩ := hwr_step (bk6 s6') 4#usize 6#usize (Array.to_slice (core.num.U16.to_be_bytes 0#u16)) (by decide) (by show 6 ≤ (bk6 s6').length; omega) (hlen_u16 0#u16)
  obtain rfl : out7 = bk7 s7' := hww_bk7.out_eq
  have hm7 := hww_bk7.index_mut
  have hc7 := hww_bk7.copy
  have hout7v := hww_bk7.val_eq
  have hlen7' := hww_bk7.length_eq
  obtain ⟨⟨_, bk8⟩, s8', out8, hww_bk8⟩ := hwr_step (bk7 s7') 6#usize 8#usize (Array.to_slice (core.num.U16.to_be_bytes 16384#u16)) (by decide) (by show 8 ≤ (bk7 s7').length; omega) (hlen_u16 16384#u16)
  obtain rfl : out8 = bk8 s8' := hww_bk8.out_eq
  have hm8 := hww_bk8.index_mut
  have hc8 := hww_bk8.copy
  have hout8v := hww_bk8.val_eq
  have hlen8' := hww_bk8.length_eq
  obtain ⟨out9, hout9, hout9v, hlen9'⟩ := hset_step (bk8 s8') 8#usize hop_limit (by show 8 < (bk8 s8').length; omega)
  obtain ⟨out10, hout10, hout10v, hlen10'⟩ := hset_step out9 9#usize v4.ICMP (by show 9 < out9.length; omega)
  obtain ⟨⟨_, bk11⟩, s11', out11, hww_bk11⟩ := hwr_step out10 10#usize 12#usize (Array.to_slice (core.num.U16.to_be_bytes 0#u16)) (by decide) (by show 12 ≤ out10.length; omega) (hlen_u16 0#u16)
  obtain rfl : out11 = bk11 s11' := hww_bk11.out_eq
  have hm11 := hww_bk11.index_mut
  have hc11 := hww_bk11.copy
  have hout11v := hww_bk11.val_eq
  have hlen11' := hww_bk11.length_eq
  obtain ⟨⟨_, bk12⟩, s12', out12, hww_bk12⟩ := hwr_step (bk11 s11') 12#usize 16#usize (Array.to_slice (core.num.U32.to_be_bytes from_)) (by decide) (by show 16 ≤ (bk11 s11').length; omega) (hlen_u32 from_)
  obtain rfl : out12 = bk12 s12' := hww_bk12.out_eq
  have hm12 := hww_bk12.index_mut
  have hc12 := hww_bk12.copy
  have hout12v := hww_bk12.val_eq
  have hlen12' := hww_bk12.length_eq
  obtain ⟨⟨_, bk13⟩, s13', out13, hww_bk13⟩ := hwr_step (bk12 s12') 16#usize 20#usize (Array.to_slice (core.num.U32.to_be_bytes route.dst)) (by decide) (by show 20 ≤ (bk12 s12').length; omega) (hlen_u32 route.dst)
  obtain rfl : out13 = bk13 s13' := hww_bk13.out_eq
  have hm13 := hww_bk13.index_mut
  have hc13 := hww_bk13.copy
  have hout13v := hww_bk13.val_eq
  have hlen13' := hww_bk13.length_eq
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
  obtain ⟨out16, hout16, hloop16⟩ := route_loop_ok route.hops route.count hcnt_le9 route.count.val 0#usize s25 (by simp) (by dsimp only [hdr_len] at hhl_eq'; omega)
  have hlen16 := hloop16.length_eq
  have htk16 := hloop16.head_kept
  have hdr16 := hloop16.tail_kept
  have hsl16 := hloop16.hops_written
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
  obtain ⟨⟨_, bk18⟩, s18', out_bk18, hww_bk18⟩ := hwr_step out17 10#usize 12#usize
    (Array.to_slice (core.num.U16.to_be_bytes csum)) (by decide) (by show 12 ≤ out17.length; omega) (hlen_u16 csum)
  obtain rfl : out_bk18 = bk18 s18' := hww_bk18.out_eq
  have hm18 := hww_bk18.index_mut
  have hc18 := hww_bk18.copy
  have hout18v := hww_bk18.val_eq
  have hlen18 := hww_bk18.length_eq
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
  obtain ⟨dg, hroute_enc⟩ :=
    routeOpts_frame_and_encodes route.opt_kind hk_sr hops_l (by rw [hhops_len]; exact hcnt_pos)
      (by rw [hhops_len]; exact hcnt_le9) z0 z2 z3 hop_limit c0 c1
      (core.num.U32.to_be_bytes from_).val (core.num.U32.to_be_bytes route.dst).val s6.val
      (by simp) (by simp) O rfl (by rw [hOlen]; exact hz0v)
      (by simp only [z2, z3, Wire.byte_val, hOlen]; show totU.val / 256 % 256 * 256 + totU.val % 256 = 20 + (4 + route.count.val * 4) + s6.length
          dsimp only [hdr_len] at hhl_eq'; omega)
      (by simp only [c0, c1, Wire.byte_val]; have := u16_lt csum; rw [← hcsum_v]; omega)
  have henc4 := hroute_enc.encodes
  have hmean_f := hroute_enc.meaning
  have hihl4 := hroute_enc.header_ihl
  have htl4 := hroute_enc.header_total_length
  have htos4 := hroute_enc.header_tos
  have hdf4 := hroute_enc.header_df
  have hmf4 := hroute_enc.header_mf
  have hfo4 := hroute_enc.header_fragment_offset
  have httl4 := hroute_enc.header_ttl
  have hpr4 := hroute_enc.header_protocol
  have hsrc4 := hroute_enc.header_src
  have hdst4 := hroute_enc.header_dst
  have hpay4 := hroute_enc.payload
  have hopt_mem := hroute_enc.route_option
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
  exact ⟨out18, dg, {
    writes := hrun,
    bytes_length := hlen18.trans hlen17,
    encodes := henc4,
    meaning := hmean_f,
    header_ihl := by rw [hihl4, hOlen, hhl_eq'],
    header_total_length := by rw [htl4, hOlen]; show 20 + (4 + route.count.val * 4) + s6.length = totU.val; omega,
    header_tos := htos4,
    header_df := hdf4,
    header_mf := hmf4,
    header_fragment_offset := hfo4,
    header_ttl := httl4,
    header_protocol := hpr4,
    header_src := BitVec.eq_of_toNat_eq (by rw [hsrc4, hbe_from]; rfl),
    header_dst := BitVec.eq_of_toNat_eq (by rw [hdst4, hbe_dst]; rfl),
    payload := hpay4,
    route_option := hopt_mem,
    first_byte := hb0,
    source_bytes := hsrc_w,
    destination_bytes := hdst_w,
    tos_byte := htos_w }⟩

private theorem echo_nibble4 (hl c : Nat) (h : hl = 20 + (4 + c * 4)) (hc : c ≤ 9) :
    (64 + hl / 4) / 16 = 4 := by omega

/-- `v4.send_echo_with_route` up to the reply slot: with the slot taken and the ring full, it
gives the slot back and returns the host with the ring as `back none` leaves it. -/
private theorem send_echo_with_route_full_run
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
private theorem send_echo_with_route_push_run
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

/-- What `v4.send_echo_with_route` queued: the frame `f` carrying the Echo Reply `out` with
data `pay_w` for the next hop `nh`, and the invariant after it, with its witnesses, by name. -/
structure RouteEchoQueued
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (from_ : U32) (route : v4.ReturnRoute) (request : fictionet_proto_ip.icmp.Echo) (data : Slice U8)
    (hdr_len room : Nat) (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb) : Type where
  nh : U32
  f : StackBoundary.Frame
  out : Ipv4Datagram
  pay_w : Bytes
  hop : hop4For c e4 (redirOf s.host) from_ route.dst 0#u8 = some nh
  fits : f.bytes.length ≤ c.mtu.val
  next_hop_eq : f.nextHop = natBytes 4 nh.val
  carries : Carries4 out f
  whole : Ipv4Whole out
  ihl_eq : out.header.ihl.toNat = hdr_len / 4
  tos_zero : out.header.tos.toNat = 0
  total_length_eq : out.header.totalLength.toNat = hdr_len + 8 + pay_w.length
  ttl_eq : out.header.ttl.toNat = c.hop_limit.val
  protocol_icmp : out.header.protocol.toNat = 1
  src_eq : out.header.src = from_.bv
  dst_eq : out.header.dst = route.dst.bv
  payload_encodes : Icmp4Encodes (.echoReply 0 request.identifier.bv request.sequence.bv pay_w) out.payload
  data_fits : (if data.length ≤ room then pay_w = wire data.val
               else pay_w <+: wire data.val ∧ pay_w.length = room)
  route_option : (if route.opt_kind = 131#u8
       then Ipv4Option.looseSourceRoute 4 ((route.hops.val.take route.count.val).map UScalar.bv)
       else Ipv4Option.strictSourceRoute 4 ((route.hops.val.take route.count.val).map UScalar.bv)) ∈ out.header.options
  owed_ok : OwedFrameOk c e4 e6 g4 g6 (redirOf s.host) f
  inv : IpInv mem c e4 e6 g4 g6 { s with host := h' } (q.owe q.paths (some f))

/-- What `v4.send_echo_with_route` does: an ICMPv4 Echo Reply to `route.dst` through the reversed
source route, with an IP header of `hdr_len` octets and at most `room` octets of data. -/
structure RouteEchoPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (from_ : U32) (route : v4.ReturnRoute) (request : fictionet_proto_ip.icmp.Echo) (data : Slice U8)
    (hdr_len room : Nat) (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb) : Prop where
  run : v4.send_echo_with_route mem s.host from_ route request data = ok h'
  limit_last : h'.limit.last = s.host.limit.last
  now_kept : h'.now = s.host.now
  outcome : (hop4For c e4 (redirOf s.host) from_ route.dst 0#u8 = none ∧ h' = s.host) ∨
   (s.host.icmp.len.val = s.host.icmp.count.val ∧ h' = s.host) ∨
   Nonempty (RouteEchoQueued mem c e4 e6 g4 g6 s q from_ route request data hdr_len room h')

theorem send_echo_with_route_spec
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
    ∃ h', RouteEchoPost mem c e4 e6 g4 g6 s q from_ route request data hdr_len room h' := by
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
    refine ⟨s.host, {
      run := ?_,
      limit_last := rfl,
      now_kept := rfl,
      outcome := Or.inl ⟨hhop_case, rfl⟩ }⟩
    unfold v4.send_echo_with_route
    simp only [hi_c4, hopt_len, hhl_u, hohop, bind_ok]; rfl
  | some nh =>
    rw [hhop_case] at hohop_eq; subst hohop_eq
    have hpmax1 : (UScalar.cast .Usize s.host.payload_max.1 : Usize).val = c.mtu.val - 20 := by
      rw [UScalar.cast_val_eq, hinv.pmax.payload4]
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
      refine ⟨s.host, {
        run := ?_,
        limit_last := rfl,
        now_kept := rfl,
        outcome := Or.inr (Or.inl ⟨hfull, rfl⟩) }⟩
      rw [send_echo_with_route_full_run mem s.host from_ route request data hi_c4 hopt_len hhl_u hohop
        hmtu_cap hcap_op hhl8 hnot_lt_hl8 hi4 hroomU hpay_op htotU hslot_op, hback_eq]
    · have hlt_cnt : s.host.icmp.len.val < s.host.icmp.count.val := by
        have := hinv.owed.len_le; omega
      obtain ⟨place, slot_back, hslotPost⟩ :=
        IpLayerQueue.slot_push mem hinv.memLaws s.host.icmp q.owed hinv.owed hinv.icmpCountHalf hlt_cnt
      have hslot_op := hslotPost.run; have hplen := hslotPost.slot_length
      have hback_all := hslotPost.write_back
      have hnot_gt_pl : ¬ (totU > Slice.len place) := by
        show ¬ (totU.val > place.length); omega
      obtain ⟨out0, back0, hmut0, hwin_out0⟩ := slice_to_mut_ok place { «end» := totU }
        (by dsimp only; scalar_tac)
      have hout0_len : out0.length = totU.val := hwin_out0.length_eq
      have hback0 : ∀ s', (back0 s').val = place.val.setSlice! 0 s'.val := hwin_out0.back_eq
      obtain ⟨s_pay, back1, hmut1, hwin_s_pay⟩ := slice_from_mut_ok out0 { start := hl8 }
        (by dsimp only; scalar_tac)
      have hs_pay_len : s_pay.length = out0.length - hl8.val := hwin_s_pay.length_eq
      have hback1 : ∀ s', (back1 s').val = out0.val.setSlice! hl8.val s'.val := hwin_s_pay.back_eq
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
      obtain ⟨s2, back2, hmut2, hwin_s2⟩ := slice_from_mut_ok out1 { start := hl_u }
        (by show hl_u.val ≤ out1.length; rw [hout1_len]; omega)
      have hs2_v : s2.val = out1.val.drop hl_u.val := hwin_s2.val_eq
      have hs2_len : s2.length = out1.length - hl_u.val := hwin_s2.length_eq
      have hback2 : ∀ s', (back2 s').val = out1.val.setSlice! hl_u.val s'.val := hwin_s2.back_eq
      have hs2_len_eq : s2.length = 8 + pay.length := by rw [hs2_len, hout1_len, htot_eq, hhl_eq]; omega
      have hs2_drop8 : s2.val.drop 8 = pay.val := by
        rw [hs2_v, List.drop_drop, show hl_u.val + 8 = hl8.val by omega, hout1_drop_hl8]
      obtain ⟨⟨r_w, s3⟩, hiw, hwrite_ok⟩ := ok_of_spec
        (IcmpWrite.write_ok_cases { checksum := 0#u16, message := .V4EchoReply request } s2)
      have hr_w_ok : ∃ nw : Usize, r_w = .Ok nw ∧ nw.val = 8 ∧ s3.length = s2.length := by
        cases r_w with
        | Ok nw =>
          obtain ⟨_, _, _, hwr⟩ := IcmpWrite.written _ s2 hiw
          have hnf := hwr.length_eq_fields
          have hs3l := hwr.length_eq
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
      obtain ⟨ok_s, s6, hseal, _⟩ := IcmpChecksum.sealed4 s3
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
      obtain ⟨s5, back3, hmut3, hwin_s5⟩ := slice_from_mut_ok out2 { start := hl_u }
        (by show hl_u.val ≤ out2.length; rw [hout2_len]; omega)
      have hs5_v : s5.val = out2.val.drop hl_u.val := hwin_s5.val_eq
      have hback3 : ∀ s', (back3 s').val = out2.val.setSlice! hl_u.val s'.val := hwin_s5.back_eq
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
      obtain ⟨out18, dg, hhdr⟩ :=
        writeRoutedEchoHdr_spec out3 hl_u i_c4 totU s.host.config.hop_limit from_ route s6
          hk_sr hcnt_pos hcnt_le9 hi_c4 hi_c4v hhl_eq hout3_len
          (by rw [hlen6, hs2_len_eq, htot_eq, hhl_eq]; omega)
          (by have := (hostOf_mtu4_ge_576 hinv.cfgOk).2; omega) hout3_drop_hl
      have hlen18 := hhdr.bytes_length
      have henc4 := hhdr.encodes
      have hmean_f := hhdr.meaning
      have hihl4 := hhdr.header_ihl
      have htl4 := hhdr.header_total_length
      have htos4 := hhdr.header_tos
      have hdf4 := hhdr.header_df
      have hmf4 := hhdr.header_mf
      have hfo4 := hhdr.header_fragment_offset
      have httl4 := hhdr.header_ttl
      have hpr4 := hhdr.header_protocol
      have hsrc4 := hhdr.header_src
      have hdst4 := hhdr.header_dst
      have hpay4 := hhdr.payload
      have hopt_mem := hhdr.route_option
      have hb0_18 := hhdr.first_byte
      have hsrc_18 := hhdr.source_bytes
      have hdst_18 := hhdr.destination_bytes
      have htos_18 := hhdr.tos_byte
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
          hcopy1 hmut2 hiw hnw8 hmut3 hseal_s5 hhdr.writes hpush
      have hf_eq : (⟨addrOf (.V4 (core.num.U32.to_be_bytes nh)), wire (place1.val.take totU.val), 0⟩ : StackBoundary.Frame) =
          ⟨natBytes 4 nh.val, wire out18.val, 0⟩ := by
        simp [addrOf, u32_to_be_bytes_wire, hplace1_take]
      rw [hf_eq] at howes'
      have hd8 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) s2.val).drop 8 = wire pay.val := by
        rw [← List.map_drop, hs2_drop8]; rfl
      clear hmut0 hback0 hmut1 hback1 hcopy1 hmut2 hback2 hiw hseal hmut3 hback3 hseal_s5
        hhdr hpush hslot_op hback_all hplace1_len hplace1_take hf_eq hwrite_ok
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
          pmax := hinv.pmax.frame rfl rfl rfl, addr4 := hinv.addr4, addr6 := hinv.addr6,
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
      refine ⟨{ s.host with icmp := icmp' }, {
        run := hrun_eq,
        limit_last := rfl,
        now_kept := rfl,
        outcome := Or.inr (Or.inr ⟨{
          nh := nh, f := f, out := dg, pay_w := wire pay.val, hop := hhop_case, fits := hf_len.le.trans htot_le_mtu, next_hop_eq := rfl,
          carries := ⟨henc4, by rw [htos4]⟩, whole := ⟨hfo4, hmf4⟩,
          ihl_eq := by rw [hihl4, hhl_eq], tos_zero := htos4,
          total_length_eq := by rw [htl4, htot_eq, wire_length],
          ttl_eq := by rw [httl4, hinv.cfgEq], protocol_icmp := hpr4, src_eq := hsrc4,
          dst_eq := hdst4, payload_encodes := hx_enc,
          data_fits := by simpa [wire_length] using hpay_rel, route_option := hopt_mem,
          owed_ok := howed_f, inv := hinv' }⟩) }⟩

end IpLayerV4
