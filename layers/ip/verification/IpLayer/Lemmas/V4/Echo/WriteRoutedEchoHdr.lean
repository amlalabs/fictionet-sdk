import IpLayer.Lemmas.Send.Ipv4BuiltOfWrite
import IpLayer.Lemmas.V4.Base.V4IcmpWriteOk
import IpLayer.Lemmas.V4.Route.SendEchoWithRouteLoop
import IpLayer.Lemmas.WireMut
import IpLayer.Lemmas.SpecFields.Write4

/-! # Writing the IPv4 header of an Echo Reply that carries a return route

This file: `writeRoutedEchoHdrK`, `RoutedEchoHdr`, `writeRoutedEchoHdr_spec`, and the small
lemmas they use. -/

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

def writeRoutedEchoHdrK {α : Type} (out3 : Slice U8) (hdr_len i total : Usize)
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
structure RoutedEchoHdr (out3 : Slice U8) (hl_u i_c4 totU : Usize)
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

theorem writeRoutedEchoHdr_spec (out3 : Slice U8) (hl_u i_c4 totU : Usize)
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

end IpLayerV4
