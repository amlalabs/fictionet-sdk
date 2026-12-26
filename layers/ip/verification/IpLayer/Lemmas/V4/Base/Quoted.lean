import IpLayer.Lemmas.V4.Base.Datagram
import IpLayer.Effect.Constants
import Ipv4Encode.Constants

/-! # IP layer proofs: V4 Base (`v4.quoted`)

This file: `QuotedUp`, `quoted_spec` (re-exporting `Datagram`). -/

open Aeneas Aeneas.Std Result IpLayerQuotedCarrier
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-! ## `v4.quoted` -/

/-- What `v4.quoted` hands up for the quote `q` of the ICMP error `w`: the quoted protocol
`pr`, the specific destination `spec` and the errored record `te`, by name. -/
structure QuotedUp (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32)
    (g6 : List U128) (w q : List UInt8)
    (up : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)))
    (pr : Nat) (spec : Option (List UInt8))
    (te : fictionet_interface_datagrams.Errored (Slice U8)) : Prop where
  delivered : deliveredQuotedProtocol4 q = some pr
  not_icmp : pr ≠ 1
  spec_dest : SpecDest (hostOf c e4 e6 g4 g6) false (destination4 w) spec
  up_eq : (∃ pr8 : U8, pr8.val = pr ∧ up = .Upward (.Error pr8 te))
  read : ReadUp4 up (.upward (.error pr (error4 w spec q)))

theorem quoted_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (hok : ConfigOk c e4 e6 g4 g6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : fictionet_proto_ip.ipv4.Header) (arrived : v4.Arrived) (d : Slice U8)
    (table : arrived.cast ≠ .Ours → ∃ s4, mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok s4 ∧
      host.v4_len.val ≤ s4.length ∧ s4.val.take host.v4_len.val = e4)
    (w : List UInt8) (hw_eq : w = wire d.val)
    (hw : WellFormed4 w)
    (hhl : h.header_len.val = v4HeaderLen w) (htl : h.total_len.val = v4TotalLength w)
    (httl : h.ttl.val = v4Ttl w) (hsrc : h.source.val = v4Src w) (hdst : h.destination.val = v4Dst w)
    (h8 : 8 ≤ (payload4 w).length)
    (hcast_ne : arrived.cast ≠ .Not)
    (haddr : Addressed4 (hostOf c e4 e6 g4 g6) w (castOf arrived.link))
    (hours : arrived.cast = .Ours ↔
      Addressed4 (hostOf c e4 e6 g4 g6) w (castOf arrived.link) ∧ IsLocal4 e4 h.destination ∧ arrived.link ≠ .Broadcast)
    (hbc : arrived.cast = .Broadcast ↔
      Addressed4 (hostOf c e4 e6 g4 g6) w (castOf arrived.link) ∧ IsBcast4 e4 h.destination ∧ ¬ IsLocal4 e4 h.destination) :
    v4.quoted mem host h arrived d ⦃ r =>
      let q := (payload4 w).drop 8
      match r with
      | none => ∀ pr, deliveredQuotedProtocol4 q = some pr → pr = 1
      | some up => ∃ pr spec te, QuotedUp c e4 e6 g4 g6 w q up pr spec te ⦄ := by
  have hgroup4_mc : ∀ x, IsGroup4 g4 x → x.val / 2 ^ 28 = 14 := by
    intro x hx; rcases hx with h1 | h2
    · omega
    · exact (hok.groups4_ok x h2).1
  have hdl : d.length = w.length := by rw [hw_eq, wire_length]
  have hhl_tl : v4HeaderLen w ≤ v4TotalLength w := hw.fields.header_le_total
  have htl_d : v4TotalLength w ≤ w.length := hw.fields.total_le_len
  have hpay_len : (payload4 w).length = v4TotalLength w - v4HeaderLen w := by
    unfold payload4 slice; simp; unfold v4HeaderLen at hhl_tl ⊢; omega
  have hhl8_le : h.header_len.val + 8 ≤ h.total_len.val := by omega
  have hhl60 : h.header_len.val ≤ 60 := by
    rw [hhl]; unfold v4HeaderLen; have : v4Ihl w < 16 := (by unfold v4Ihl; omega); omega
  unfold v4.quoted
  step as ⟨i8, hi8⟩
  obtain ⟨qs, hqs, hqs_eq, hqs_len⟩ := ok_of_spec (show
      core.slice.index.SliceIndexRangeUsizeSlice.index
        { start := i8, «end» := h.total_len } d ⦃ s =>
        s.val = d.val.slice i8.val h.total_len.val ∧
        s.length = h.total_len.val - i8.val ⦄ by
    step as ⟨s, hs, hsl⟩; exact ⟨hs, hsl⟩)
  rw [hqs, bind_ok]
  have hqs_w : wire qs.val = (payload4 w).drop 8 := by
    rw [hqs_eq, hw_eq, hi8, hhl, htl]
    unfold payload4 slice v4HeaderLen
    unfold v4HeaderLen at hhl_tl hhl
    simp only [List.slice, wire_take, wire_drop, List.drop_drop, List.drop_take]
    rw [← hw_eq]; congr 1
  have hqs_wlen : ((payload4 w).drop 8).length = qs.length := by rw [← hqs_w, wire_length]
  by_cases hlt20 : Slice.len qs < 20#usize
  · simp only [hlt20, ↓reduceIte, WP.spec_ok]
    intro pr hqp
    replace hqp := delivered4_some hqp
    have hq20 : ((payload4 w).drop 8).length < 20 := by
      have : qs.length < 20 := by scalar_tac
      omega
    unfold quotedProtocol at hqp
    split_ifs at hqp with hc
    · omega
  simp only [hlt20, ↓reduceIte]
  have hq20 : 20 ≤ qs.length := by scalar_tac
  step with Slice.index_usize_spec qs 0#usize (by scalar_tac) as ⟨b0, hb0⟩
  have hb0_w : byteAt ((payload4 w).drop 8) 0 = b0.val := by
    rw [← hqs_w, byteAt_wire qs.val 0 (by simpa [Slice.length] using (by omega : 0 < qs.length)), hb0]
  step as ⟨ver, hver, _⟩
  have hver_w : ver.val = v4Version ((payload4 w).drop 8) := by
    rw [hver, Nat.shiftRight_eq_div_pow]; unfold v4Version; rw [hb0_w]
  simp only [lift, bind_ok]
  have hihl_w : (UScalar.cast .Usize (b0 &&& 15#u8) : Usize).val = v4Ihl ((payload4 w).drop 8) := by
    rw [U8.cast_Usize_val_eq, UScalar.val_and, show (15#u8 : U8).val = 2 ^ 4 - 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod]; unfold v4Ihl; rw [hb0_w]
  by_cases hbad_vh : ((ver != 4#u8) || (UScalar.cast .Usize (b0 &&& 15#u8) < 5#usize)) = true
  · simp only [hbad_vh, ↓reduceIte, WP.spec_ok]
    intro pr hqp
    replace hqp := delivered4_some hqp
    unfold quotedProtocol at hqp
    split_ifs at hqp with hc
    · exfalso
      rw [Bool.or_eq_true] at hbad_vh
      rcases hbad_vh with hv | hi
      · have hne : ver.val ≠ 4 := by
          intro he; have : ver = 4#u8 := UScalar.eq_of_val_eq he; simp [this] at hv
        exact hne (hver_w.trans hc.2.1)
      · have hlt5 : (UScalar.cast .Usize (b0 &&& 15#u8) : Usize).val < 5 := by scalar_tac
        rw [hihl_w] at hlt5; omega
  simp only [hbad_vh, Bool.false_eq_true, ↓reduceIte]
  rw [Bool.or_eq_true, not_or] at hbad_vh
  have hv4_q : v4Version ((payload4 w).drop 8) = 4 := by
    have : ver = 4#u8 := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hbad_vh.1)
    rw [← hver_w, this]; rfl
  have hihl5_q : 5 ≤ v4Ihl ((payload4 w).drop 8) := by
    have : ¬ (UScalar.cast .Usize (b0 &&& 15#u8) : Usize).val < 5 := by
      intro hlt; exact hbad_vh.2 (by scalar_tac)
    rw [← hihl_w]; omega
  step with Slice.index_usize_spec qs 9#usize (by scalar_tac) as ⟨proto, hproto⟩
  have hproto_w : v4Protocol ((payload4 w).drop 8) = proto.val := by
    unfold v4Protocol
    rw [← hqs_w, byteAt_wire qs.val 9 (by simpa [Slice.length] using (by omega : 9 < qs.length)), hproto]
  have hqp : quotedProtocol ((payload4 w).drop 8) = some proto.val := by
    unfold quotedProtocol
    have hc : ((payload4 w).drop 8).length ≥ 20 ∧ v4Version ((payload4 w).drop 8) = 4 ∧
        v4Ihl ((payload4 w).drop 8) ≥ 5 := ⟨by omega, hv4_q, hihl5_q⟩
    simp only [hc, and_self, ↓reduceIte, hproto_w]
  have hicmp_n : v4.ICMP = 1#u8 := IpEffect.v4_ICMP_eq
  by_cases hp1 : proto = v4.ICMP
  · simp only [hp1, ↓reduceIte, WP.spec_ok]
    intro pr hqp'
    replace hqp' := delivered4_some hqp'
    rw [hqp] at hqp'; injection hqp' with hpr
    rw [← hpr, hp1, hicmp_n]; rfl
  simp only [hp1, ↓reduceIte]
  have hp1_ne : proto.val ≠ 1 := fun he => hp1 (UScalar.eq_of_val_eq (by rw [he, hicmp_n]; rfl))
  have hihl_lt16 : (UScalar.cast .Usize (b0 &&& 15#u8) : Usize).val < 16 := by
    rw [hihl_w]; unfold v4Ihl; have := Ipv4Decode.byteAt_lt ((payload4 w).drop 8) 0; omega
  obtain ⟨raw_hdr, hraw_op, hraw_v⟩ := ok_of_spec (Usize.mul_spec (x := UScalar.cast .Usize (b0 &&& 15#u8)) (y := 4#usize) (by scalar_tac))
  rw [hraw_op, bind_ok]
  have hraw_eq : raw_hdr.val = v4Ihl ((payload4 w).drop 8) * 4 := by
    rw [hraw_v, hihl_w]; rfl
  let hdrU : Usize := if raw_hdr < Slice.len qs then raw_hdr else Slice.len qs
  have hhdr_op : (if raw_hdr < Slice.len qs then ok raw_hdr else ok (Slice.len qs)) = ok hdrU := by
    dsimp only [hdrU]; split_ifs <;> rfl
  have hhdr_v : hdrU.val = min (v4Ihl ((payload4 w).drop 8) * 4) ((payload4 w).drop 8).length := by
    dsimp only [hdrU]; split_ifs with hlt
    · have : raw_hdr.val < qs.length := by scalar_tac
      omega
    · have : qs.length ≤ raw_hdr.val := by scalar_tac
      have hlen_qs : (Slice.len qs).val = qs.length := rfl
      omega
  rw [hhdr_op, bind_ok]
  have h20 : 20 ≤ w.length := hw.fields.len_ge_20
  have hhl_ge20 : 20 ≤ h.header_len.val := by
    rw [hhl]; unfold v4HeaderLen; have := hw.fields.ihl_ge_5; omega
  have htl_lt : h.total_len.val < 65536 := by
    rw [htl]; unfold v4TotalLength be16; exact beNat_lt w 2 2
  have hi2_le : i8.val + hdrU.val ≤ h.total_len.val := by omega
  obtain ⟨hs_pkt, hpkt_op, hpkt_eq, hpkt_len⟩ := ok_of_spec (show
      core.slice.index.SliceIndexRangeToUsizeSlice.index
        { «end» := h.total_len } d ⦃ s => s.val = d.val.slice 0 h.total_len.val ∧ s.length = h.total_len.val ⦄ by
    step as ⟨s, hs, hsl⟩; exact ⟨hs, hsl⟩)
  obtain ⟨i2, hi2_op, hi2_v⟩ := ok_of_spec (Usize.add_spec (x := i8) (y := hdrU) (by scalar_tac))
  have hcast_u32 : ∀ (u : Usize), u.val < 65536 → (UScalar.cast .U32 u : U32).val = u.val := by
    intro u hu
    rw [UScalar.cast_val_eq]
    have : (65536 : Nat) ≤ 2 ^ UScalarTy.U32.numBits := by decide
    exact Nat.mod_eq_of_lt (by omega)
  have hi1_v : (UScalar.cast .U32 h.header_len : U32).val = h.header_len.val := hcast_u32 h.header_len (by omega)
  have hi3_v : (UScalar.cast .U32 i2 : U32).val = i2.val := hcast_u32 i2 (by omega)
  have hi4_v : (UScalar.cast .U32 h.total_len : U32).val = h.total_len.val := hcast_u32 h.total_len htl_lt
  have hpkt_w : wire hs_pkt.val = w.take h.total_len.val := by
    rw [hpkt_eq, hw_eq]; unfold List.slice; rw [List.drop_zero, Nat.sub_zero, wire_take]
  have hdst_nb : destination4 w = natBytes 4 h.destination.val := by
    have h4 : (destination4 w).length = 4 := by simp [destination4, slice]; omega
    rw [← natBytes_addr4 (destination4 w) h4]; congr 1; simp only [addr4, BitVec.toNat_ofNat]
    have hbe : beNat (destination4 w) 0 4 = h.destination.val := by
      rw [hdst]; unfold destination4 v4Dst be32
      simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp [List.getElem?_take, List.getElem?_drop]
    rw [hbe, Nat.mod_eq_of_lt (u32_lt h.destination)]
  obtain ⟨sp, hsp_eval, hsp_ok⟩ :
      ∃ sp : fictionet_interface_datagrams.Specific,
        (do
          let b ← match arrived.cast with | .Ours => ok true | _ => ok false
          v4.specific mem host b) = ok sp ∧
        SpecDest (hostOf c e4 e6 g4 g6) false (destination4 w) (specOf (destination4 w) sp) := by
    cases hcc : arrived.cast with
    | Not => exact absurd hcc hcast_ne
    | Ours =>
      obtain ⟨_, hloc, _⟩ := hours.mp hcc
      obtain ⟨hnb, hlt14, _, _⟩ := local4_facts c e4 e6 g4 g6 hok h.destination hloc
      refine ⟨.Destination, by unfold v4.specific; simp, ?_⟩
      unfold SpecDest specOf
      rw [hdst_nb]
      have hbf : broadcastTo4 (hostOf c e4 e6 g4 g6) (natBytes 4 h.destination.val) = false :=
        Bool.eq_false_iff.mpr (by rw [ne_eq, broadcastTo4_hostOf_iff]; exact hnb)
      have hmf : multicast4 (natBytes 4 h.destination.val) = false :=
        Bool.eq_false_iff.mpr (by rw [ne_eq, multicast4_natBytes]; omega)
      simp [hbf, hmf]
    | Broadcast | Multicast | Acquiring =>
      obtain ⟨s4, hs4, hs4le, hs4eq⟩ := table (by rw [hcc]; nofun)
      have hbm : (broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 w) || multicast4 (destination4 w)) = true := by
        rw [hdst_nb, Bool.or_eq_true, broadcastTo4_hostOf_iff, multicast4_natBytes]
        first
        | exact Or.inl (hbc.mp hcc).2.1
        | (have hd_dest := haddr.1
           rw [hdst_nb, destined4_hostOf_iff c e4 e6 g4 g6 hok] at hd_dest
           have hnl : ¬ IsLocal4 e4 h.destination := by
             intro hl; by_cases hlb : arrived.link = .Broadcast
             · have hlt := local4_facts c e4 e6 g4 g6 hok h.destination hl
               have := haddr.2.2 (by rw [hlb]; rfl)
               rw [hdst_nb, Bool.or_eq_true, broadcastTo4_hostOf_iff, multicast4_natBytes] at this
               rcases this with h1 | h2 <;> [exact hlt.1 h1; omega]
             · have := hours.mpr ⟨haddr, hl, hlb⟩; rw [hcc] at this; cases this
           have hnb : ¬ IsBcast4 e4 h.destination := by
             intro hb; have := hbc.mpr ⟨haddr, hb, hnl⟩; rw [hcc] at this; cases this
           rcases hd_dest.2 with hl | hb | hm
           · exact absurd hl hnl
           · exact absurd hb hnb
           · right; exact hgroup4_mc h.destination hm)
      by_cases hlen0 : host.v4_len > 0#usize
      · have h0lt : 0 < s4.length := by scalar_tac
        obtain ⟨e0, he0, he0v⟩ := ok_of_spec (Slice.index_usize_spec s4 0#usize h0lt)
        refine ⟨.Own4 (core.num.U32.to_be_bytes e0.address),
          by unfold v4.specific; simp [hlen0, hs4, he0, lift], ?_⟩
        unfold SpecDest specOf
        simp only [Bool.false_eq_true, ↓reduceIte, hbm, u32_to_be_bytes_wire]
        refine ⟨fun a ha => ?_, fun h => by cases h⟩
        injection ha with ha; subst ha
        rw [local4_hostOf_iff]
        refine ⟨e0, ?_, rfl⟩
        rw [← hs4eq]
        have h0t : 0 < (s4.val.take host.v4_len.val).length := by simp [Slice.length] at hs4le ⊢; scalar_tac
        have hmem := List.getElem_mem h0t
        simpa [he0v, getElem!_pos, List.getElem_take, h0lt] using hmem
      · refine ⟨.Unknown, by unfold v4.specific; simp [hlen0], ?_⟩
        unfold SpecDest specOf
        simp only [Bool.false_eq_true, ↓reduceIte, hbm]
        refine ⟨(fun _ h => by cases h), fun _ a => ?_⟩
        have he4_nil : e4 = [] := by
          have hz : host.v4_len.val = 0 := by scalar_tac
          rw [← hs4eq, hz]; simp
        simp [hostOf, RfcFormIpReading.ipHostOf, he4_nil]
  have hsrc_w' : source4 (wire hs_pkt.val) = source4 w := by
    rw [hpkt_w]; unfold source4 slice; rw [List.drop_take, List.take_take]; congr 1; omega
  have hdst_w' : destination4 (wire hs_pkt.val) = destination4 w := by
    rw [hpkt_w]; unfold destination4 slice; rw [List.drop_take, List.take_take]; congr 1; omega
  have hb0_w' : byteAt (wire hs_pkt.val) 0 / 16 = 4 := by
    rw [hpkt_w]; unfold byteAt; rw [List.getElem?_take_of_lt (by omega)]; exact hw.fields.version_4
  have hhdr_w' : slice (wire hs_pkt.val) 0 h.header_len.val = header4 w := by
    rw [hpkt_w]; unfold header4 slice; rw [List.drop_zero, List.take_take, hhl]
    unfold v4HeaderLen at hhl_tl ⊢; congr 1; omega
  have hpay_w' : slice (wire hs_pkt.val) h.header_len.val (h.total_len.val - h.header_len.val) = payload4 w := by
    rw [hpkt_w]; unfold payload4 slice; rw [List.drop_take, List.take_take, hhl, htl]
    unfold v4HeaderLen at hhl_tl ⊢; congr 1; omega
  have hpkt_wlen : (wire hs_pkt.val).length = h.total_len.val := by rw [wire_length]; exact hpkt_len
  have hpay_drop : (wire hs_pkt.val).drop h.header_len.val = payload4 w := by
    rw [← hpay_w']; unfold slice; rw [List.take_of_length_le (by rw [List.length_drop, hpkt_wlen])]
  have hoh_w' : slice (wire hs_pkt.val) (h.header_len.val + 8) (i2.val - (h.header_len.val + 8)) =
      ((payload4 w).drop 8).take (v4Ihl ((payload4 w).drop 8) * 4) := by
    have hlen_sub : i2.val - (h.header_len.val + 8) = min (v4Ihl ((payload4 w).drop 8) * 4) ((payload4 w).drop 8).length := by
      rw [hi2_v, hi8, hhdr_v]; omega
    unfold slice
    rw [hlen_sub, ← List.drop_drop, hpay_drop]
    by_cases hle : v4Ihl ((payload4 w).drop 8) * 4 ≤ ((payload4 w).drop 8).length
    · rw [Nat.min_eq_left hle]
    · rw [Nat.min_eq_right (by omega), List.take_of_length_le (le_refl _), List.take_of_length_le (by omega)]
  have hqd_w' : slice (wire hs_pkt.val) i2.val (h.total_len.val - i2.val) =
      ((payload4 w).drop 8).drop (v4Ihl ((payload4 w).drop 8) * 4) := by
    have hi2_eq : i2.val = h.header_len.val + 8 + min (v4Ihl ((payload4 w).drop 8) * 4) ((payload4 w).drop 8).length := by
      rw [hi2_v, hi8, hhdr_v]
    unfold slice
    rw [List.take_of_length_le (by rw [List.length_drop, hpkt_wlen]), hi2_eq, ← List.drop_drop, ← List.drop_drop, hpay_drop]
    by_cases hle : v4Ihl ((payload4 w).drop 8) * 4 ≤ ((payload4 w).drop 8).length
    · rw [Nat.min_eq_left hle]
    · rw [Nat.min_eq_right (by omega), List.drop_of_length_le (le_refl _), List.drop_of_length_le (by omega)]
  obtain ⟨q12, read12, q12_value⟩ := Library.ok_of_spec (Slice.index_usize_spec qs 12#usize (by scalar_tac))
  obtain ⟨q13, read13, q13_value⟩ := Library.ok_of_spec (Slice.index_usize_spec qs 13#usize (by scalar_tac))
  obtain ⟨q14, read14, q14_value⟩ := Library.ok_of_spec (Slice.index_usize_spec qs 14#usize (by scalar_tac))
  obtain ⟨q15, read15, q15_value⟩ := Library.ok_of_spec (Slice.index_usize_spec qs 15#usize (by scalar_tac))
  obtain ⟨q16, read16, q16_value⟩ := Library.ok_of_spec (Slice.index_usize_spec qs 16#usize (by scalar_tac))
  obtain ⟨q17, read17, q17_value⟩ := Library.ok_of_spec (Slice.index_usize_spec qs 17#usize (by scalar_tac))
  obtain ⟨q18, read18, q18_value⟩ := Library.ok_of_spec (Slice.index_usize_spec qs 18#usize (by scalar_tac))
  obtain ⟨q19, read19, q19_value⟩ := Library.ok_of_spec (Slice.index_usize_spec qs 19#usize (by scalar_tac))
  obtain ⟨q2, read2, q2_value⟩ := Library.ok_of_spec (Slice.index_usize_spec qs 2#usize (by scalar_tac))
  obtain ⟨q3, read3, q3_value⟩ := Library.ok_of_spec (Slice.index_usize_spec qs 3#usize (by scalar_tac))
  obtain ⟨im, readIm⟩ := DatagramsEffect.icmp_message_fields_readable d h.header_len
  have hfinish : ∀ sp' : fictionet_interface_datagrams.Specific, sp' = sp →
      deliveredQuotedProtocol4 ((payload4 w).drop 8) = some proto.val →
      let te : fictionet_interface_datagrams.Errored (Slice U8) :=
        { packet := hs_pkt,
          control_endpoints := .V4 h.source h.destination,
          quoted_endpoints := .V4 (core.num.U32.from_be_bytes (Array.make 4#usize [q12, q13, q14, q15]))
            (core.num.U32.from_be_bytes (Array.make 4#usize [q16, q17, q18, q19])),
          quoted_ip_len := core.num.U16.from_be_bytes (Array.make 2#usize [q2, q3]),
          quoted_header_len := UScalar.cast .U16 raw_hdr,
          icmp := im,
          start := UScalar.cast .U32 h.header_len,
          upper := UScalar.cast .U32 i2,
          «end» := UScalar.cast .U32 h.total_len,
          protocol := proto,
          hop_limit := h.ttl,
          fragment_header := false,
          specific := sp' }
      let up : fictionet_interface_datagrams.Up
          (fictionet_interface_datagrams.Datagram (Slice U8))
          (fictionet_interface_datagrams.Errored (Slice U8)) :=
        .Upward (.Error proto te)
      (∃ pr spec te', QuotedUp c e4 e6 g4 g6 w ((payload4 w).drop 8) up pr spec te') := by
    intro sp' hsp' hdq
    subst hsp'
    refine ⟨proto.val, specOf (destination4 w) sp', _, {
      delivered := hdq, not_icmp := hp1_ne, spec_dest := hsp_ok, up_eq := ⟨proto, rfl, rfl⟩,
      read := ⟨rfl, ReadError4Fields.spec ?_⟩ }⟩
    refine {
      start_ge_20 := ?_, upper_ge := ?_, upper_le_end := ?_, end_eq_length := ?_,
      version_4 := ?_, not_ipv6 := ?_, source_eq := ?_, destination_eq := ?_,
      hop_limit_eq := ?_, fragment_header_eq := ?_, header_eq := ?_, spec_dest_eq := ?_,
      bytes_eq := ?_, protocol_eq := ?_, original_header_eq := ?_, quoted_eq := ?_,
      message_eq := ?_, coherent := ?carrierProof, wire := ?wireProof }
    case wireProof =>
      have len20 : 20 ≤ w.length := hw.fields.len_ge_20
      have qeq : (wire hs_pkt.val).drop (h.header_len.val + 8) = wire qs.val := by
        rw [hqs_w, ← hpay_drop, List.drop_drop]
      have fits : h.header_len.val + 8 ≤ d.length := by omega
      obtain ⟨kind, code, rest⟩ := IpLayerWireFacts.icmp_read_fields_wire d h.header_len im readIm fits
      have dWire : wire hs_pkt.val = (wire d.val).take h.total_len.val := by rw [hpkt_w, hw_eq]
      unfold RfcFormIpReading.ipErroredWire
      simp only [IpLayerWireFacts.ipWire_eq, hi1_v, hi3_v, hi4_v, qeq]
      have total : 0 < h.total_len.val := by omega
      refine ⟨?_, ?_, ?_, hpkt_wlen.symm, hb0_w', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [kind, dWire, IpLayerWireFacts.byteAt_take _ _ _ (by omega)]
      · rw [code, dWire, IpLayerWireFacts.byteAt_take _ _ _ (by omega)]
      · rw [rest, dWire, IpLayerWireFacts.slice_take _ _ _ _ (by omega)]
      · rw [hhl]
        unfold v4HeaderLen v4Ihl
        rw [hpkt_w, IpLayerWireFacts.byteAt_take _ _ _ total]
      · rw [hsrc_w']
        exact IpLayerWireFacts.source4_natBytes w len20 h.source hsrc
      · rw [hdst_w']
        exact IpLayerWireFacts.destination4_natBytes w len20 h.destination hdst
      · have quoteLength : 20 ≤ qs.val.length := hq20
        unfold source4
        rw [u32_from_be_bytes_wire]
        unfold slice
        rw [← wire_drop, ← wire_take, IpLayerWireFacts.take4_drop qs.val 12 (by omega),
          q12_value, q13_value, q14_value, q15_value]
        rfl
      · have quoteLength : 20 ≤ qs.val.length := hq20
        unfold destination4
        rw [u32_from_be_bytes_wire]
        unfold slice
        rw [← wire_drop, ← wire_take, IpLayerWireFacts.take4_drop qs.val 16 (by omega),
          q16_value, q17_value, q18_value, q19_value]
        rfl
      · have quoteLength : 20 ≤ qs.val.length := hq20
        unfold v4TotalLength
        rw [q2_value, q3_value]
        exact IpLayerWireFacts.u16_octets_val qs 2 (by omega)
      · rw [hqs_w, UScalar.cast_val_eq, hraw_eq]
        unfold v4HeaderLen
        have small : v4Ihl ((payload4 w).drop 8) < 16 := by unfold v4Ihl; omega
        have room : (64 : Nat) ≤ 2 ^ UScalarTy.U16.numBits := by decide
        exact Nat.mod_eq_of_lt (by omega)
      · rw [hqs_w]
        exact hproto_w.symm
      · rw [hqs_w, hi2_v, hi8, hhdr_v]
        rfl
    case carrierProof =>
      apply IpLayerCoherent.reading_of_coherent
      apply DatagramsEffect.coherent_error_from_frame _ d qs
      · simpa only [hi4_v] using hpkt_eq
      · rw [hi1_v, hi4_v, ← hi8]; exact hqs_eq
      · refine DatagramsEffect.CoherentQuote.v4 rfl hq20 ?_ ?_
        · have quoteLength : 20 ≤ qs.val.length := hq20
          have octet12 : q12 = qs.val[12]'((by omega : 12 < qs.val.length)) := q12_value
          have octet13 : q13 = qs.val[13]'((by omega : 13 < qs.val.length)) := q13_value
          have octet14 : q14 = qs.val[14]'((by omega : 14 < qs.val.length)) := q14_value
          have octet15 : q15 = qs.val[15]'((by omega : 15 < qs.val.length)) := q15_value
          rw [octet12, octet13, octet14, octet15]
          exact quote_v4_address qs 12 (by omega)
        · have quoteLength : 20 ≤ qs.val.length := hq20
          have octet16 : q16 = qs.val[16]'((by omega : 16 < qs.val.length)) := q16_value
          have octet17 : q17 = qs.val[17]'((by omega : 17 < qs.val.length)) := q17_value
          have octet18 : q18 = qs.val[18]'((by omega : 18 < qs.val.length)) := q18_value
          have octet19 : q19 = qs.val[19]'((by omega : 19 < qs.val.length)) := q19_value
          rw [octet16, octet17, octet18, octet19]
          exact quote_v4_address qs 16 (by omega)
      · rw [hi1_v, hi3_v, hi2_v, hi8, hhdr_v]
        change 20 ≤ _
        omega
      · rw [hi1_v, hi3_v, hi2_v, hi8]; omega
      · rw [hi3_v, hi4_v, hi2_v]; exact hi2_le
      · rw [hi4_v, hpkt_len]
      · rw [hi1_v]
        exact DatagramsEffect.icmp_message_fields_read_kind d h.header_len im readIm
    all_goals
      (try unfold error4 control4)
      (try dsimp only)
      (try simp only [hi1_v, hi3_v, hi4_v, hpkt_len, hsrc_w', hdst_w', hhdr_w', hpay_w', hoh_w', hqd_w'])
    all_goals first | exact hhl_ge20 | omega
  have hp6 : (fictionet_proto_ip.ip.protocol.TCP : U8).val = 6 := by
    rw [ProtoIp.ip_protocol_TCP_eq]; rfl
  have hlq : (Slice.len qs).val = ((payload4 w).drop 8).length := by rw [hqs_wlen]; rfl
  have hhdr_le : hdrU.val ≤ (Slice.len qs).val := by rw [hlq, hhdr_v]; omega
  by_cases htcp : proto = fictionet_proto_ip.ip.protocol.TCP
  · have htcp' : (proto = fictionet_proto_ip.ip.protocol.TCP) = True := eq_true htcp
    simp only [htcp', ↓reduceIte]
    have hpv : proto.val = 6 := by rw [htcp, hp6]
    obtain ⟨i6, hi6_op, hi6_v, _⟩ := ok_of_spec (Usize.sub_spec (x := Slice.len qs) (y := hdrU) hhdr_le)
    rw [hi6_op, bind_ok]
    by_cases hlt8 : i6 < 8#usize
    · have hlt8' : (i6 < 8#usize) = True := eq_true hlt8
      simp only [hlt8', ↓reduceIte, WP.spec_ok]
      intro pr hdq
      rw [delivered4_tcp_short hqp hpv hlq hhdr_v hi6_v hlt8] at hdq
      cases hdq
    · have hlt8' : (i6 < 8#usize) = False := eq_false hlt8
      simp only [hlt8', ↓reduceIte]
      simp only [hpkt_op, bind_ok, read12, read13, read14, read15, read16, read17, read18, read19,
        read2, read3, readIm, hi2_op]
      have hdq := delivered4_tcp_long hqp hpv hlq hhdr_v hi6_v hlt8
      cases hcc : arrived.cast with
      | Not => exact absurd hcc hcast_ne
      | Ours | Broadcast | Multicast | Acquiring =>
        rw [hcc] at hsp_eval; simp only [bind_ok] at hsp_eval
        simp only [bind_ok, hsp_eval, WP.spec_ok]
        exact hfinish sp rfl hdq
  · have htcp' : (proto = fictionet_proto_ip.ip.protocol.TCP) = False := eq_false htcp
    simp only [htcp', ↓reduceIte]
    simp only [hpkt_op, bind_ok, read12, read13, read14, read15, read16, read17, read18, read19,
        read2, read3, readIm, hi2_op]
    have hdq := delivered4_not_tcp hqp (fun h6 => htcp (UScalar.eq_of_val_eq (by rw [h6, hp6])))
    cases hcc : arrived.cast with
    | Not => exact absurd hcc hcast_ne
    | Ours | Broadcast | Multicast | Acquiring =>
      rw [hcc] at hsp_eval; simp only [bind_ok] at hsp_eval
      simp only [bind_ok, hsp_eval, WP.spec_ok]
      exact hfinish sp rfl hdq

end IpLayerV4
