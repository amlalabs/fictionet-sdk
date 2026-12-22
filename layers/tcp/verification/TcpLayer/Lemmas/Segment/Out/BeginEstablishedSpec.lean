import CodecMeaning.Copy
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import TcpProtoSpec.Endpoint
import RttProofs
import TcpProtoSpec.Lookup
import Sockets.Spec.Core
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Segment.Out.BeginEstablishedTotal
import TcpLayer.Lemmas.Segment.Out.NativeBounds
import TcpLayer.Effect.Seq.Min64
import TcpSegmentRfc.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace TcpLayerSegmentOut

open TcpLayerAcceptable (sub0_spec ok_of_spec)
open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok mul_ok usize_lt cast_usize_u64
  cast_u64_usize)

set_option quotPrecheck false in
/-- The board of a table: its first `len` rows, each `(start, end)`. A
notation, so no statement mentions a definition of this package. -/
local notation "board⟦" rows ", " len "⟧" =>
  List.map
    (fun r : fictionet_layer_tcp.assemble.Run =>
      (UScalar.val (fictionet_layer_tcp.assemble.Run.start r),
        UScalar.val (fictionet_layer_tcp.assemble.Run.«end» r)))
    (List.take (UScalar.val len) (rows).val)

section plan
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Octets of the translation as the spec's octets. -/
local notation "⟪" l "⟫" => List.map (fun b : U8 => UInt8.ofNat (UScalar.val b)) l

/-- The IP layer of the translation as the spec's. -/
local notation "net⟦" n "⟧" => (match n with
  | fictionet_proto_tcp.segment.Network.V4 s d => TcpProtoSpec.Network.ipv4 (UScalar.bv s) (UScalar.bv d)
  | fictionet_proto_tcp.segment.Network.V6 s d => TcpProtoSpec.Network.ipv6 (UScalar.bv s) (UScalar.bv d))

/-- `segment.begin_established` satisfies the same postcondition as `segment.begin`
on an established segment's `Outgoing` record, given cached `base_sum` and `max_len`. -/
theorem begin_established_spec (net : fictionet_proto_tcp.segment.Network)
    (base_sum pc : U64) (max_len : Usize)
    (src dst : U16) (sq ack : U32) (fl : U8) (win : U16)
    (timestamps : Option (U32 × U32)) (header : Slice U8) (payload : Usize)
    (sum : fictionet_codec.checksum.Internet) (h2 : Slice U8)
    (hpc : fictionet_proto_tcp.segment.pseudo_const net = ok pc)
    (hbs : base_sum.val = pc.val + src.val + dst.val)
    (hml : fictionet_proto_tcp.segment.max_segment_len net = ok max_len)
    (h : fictionet_proto_tcp.segment.begin_established base_sum max_len src dst sq ack fl win
      timestamps header payload = ok (some sum, h2)) :
    let o : fictionet_proto_tcp.segment.Outgoing :=
      { source_port := src, destination_port := dst, sequence := sq, acknowledgment := ack,
        flags := fl, window := win, urgent := 0#u16, options := estSummary timestamps }
    TcpSegmentRfc.HlOut net o 0 payload.val (some (Slice.len header)) ∧
    h2.val = TcpSegmentRfc.hdrR o [] header.length ∧
    CodecMeaning.Holds sum
      (TcpSegmentRfc.pseudoBytes net (header.length + payload.val) ++ h2.val) := by
  intro o
  have hmlv : max_len.val = TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net) := by
    cases net <;> simp [fictionet_proto_tcp.segment.max_segment_len] at hml <;>
      rw [← hml] <;> simp [TcpSegmentRfc.netOf, TcpProtoSpec.maxSegmentLen]
  have hmx65 : max_len.val ≤ 65535 := by
    rw [hmlv]; cases net <;> simp [TcpSegmentRfc.netOf, TcpProtoSpec.maxSegmentLen]
  have hsp : src.val < 65536 := by clear h; scalar_tac
  have hdp : dst.val < 65536 := by clear h; scalar_tac
  have hsq : sq.val < 4294967296 := by clear h; scalar_tac
  have hak : ack.val < 4294967296 := by clear h; scalar_tac
  have hfl : fl.val < 256 := by clear h; scalar_tac
  have hwn : win.val < 65536 := by clear h; scalar_tac
  have hfrom16 : ∀ x : U16, (core.convert.num.FromU64U16.from x).val = x.val := fun x =>
    core.convert.num.FromU64U16.from_val_eq x
  have hfrom32 : ∀ x : U32, (core.convert.num.FromU64U32.from x).val = x.val := fun x =>
    core.convert.num.FromU64U32.from_val_eq x
  have hfrom8 : ∀ x : U8, (core.convert.num.FromU64U8.from x).val = x.val := fun x =>
    core.convert.num.FromU64U8.from_val_eq x
  unfold fictionet_proto_tcp.segment.begin_established at h
  obtain ⟨expected, hexp, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  have hexpv : expected.val = (if timestamps.isSome then 32 else 20) := by
    cases hts : timestamps <;> simp [hts, core.option.Option.is_some] at hexp ⊢ <;> rw [← hexp] <;> rfl
  have hexp_bound : expected.val = 20 ∨ expected.val = 32 := by
    cases hts : timestamps <;> simp [hts] at hexpv <;> [exact Or.inl hexpv; exact Or.inr hexpv]
  obtain ⟨hcond1, h'⟩ := ite_some_inv h; clear h; rename' h' => h
  have hlen_eq : header.length = expected.val := by
    have h1 : (Slice.len header != expected) = false := by
      cases hb : (Slice.len header != expected)
      · rfl
      · exfalso; apply hcond1; simp [hb]
    have h2' : Slice.len header = expected := by simpa using h1
    simpa [Slice.len_val] using congrArg UScalar.val h2'
  have hexp_le : expected.val ≤ max_len.val := by
    have h1 : ¬ max_len < expected := fun hlt => hcond1 (by simp [hlt])
    have := mt (TcpLayerArrive.uscalar_lt_iff max_len expected).mpr h1
    omega
  obtain ⟨i1, hi1, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  have hi1v : i1.val = max_len.val - expected.val := (sub_ok _ _ _ hi1).2
  obtain ⟨hcond2, h'⟩ := ite_some_inv h; clear h; rename' h' => h
  have hpay_le : expected.val + payload.val ≤ max_len.val := by
    have := mt (TcpLayerArrive.uscalar_lt_iff i1 payload).mpr hcond2
    omega
  have hob_len : (TcpSegmentRfc.optBytesR o.options).length =
      (if timestamps.isSome then 10 else 0) := by
    clear h
    cases timestamps with
    | none => simp [o, estSummary_optBytesR_none]
    | some p => obtain ⟨v, e⟩ := p; simp [o, estSummary_optBytesR_some, Wire.beBytes]
  have hhl_out : TcpSegmentRfc.HlOut net o 0 payload.val (some (Slice.len header)) := by
    clear h
    simp only [TcpSegmentRfc.HlOut, Slice.len_val, hlen_eq, hob_len, ← hmlv]
    cases hts : timestamps <;> simp only [hts, Option.isSome_none, Option.isSome_some,
        Bool.false_eq_true, ↓reduceIte] at hexpv ⊢ <;>
      refine ⟨estSummary_sack_len _, by omega, by omega, by omega⟩
  simp only [lift, bind_ok] at h
  obtain ⟨i3, hi3, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  obtain ⟨i5, hi5, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  obtain ⟨i6, hi6, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  obtain ⟨i8, hi8, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  obtain ⟨header1, hh1, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  obtain ⟨i10, hi10, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  obtain ⟨i11, hi11, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  obtain ⟨i13, hi13, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  obtain ⟨i14, hi14, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  obtain ⟨i16, hi16, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  obtain ⟨i17, hi17, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  obtain ⟨i19, hi19, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  obtain ⟨header2, hh2, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  obtain ⟨header3, hh3, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  obtain ⟨i20, hi20, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  obtain ⟨i22, hi22, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  obtain ⟨i24, hi24, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  obtain ⟨i26, hi26, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  obtain ⟨i28, hi28, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  obtain ⟨i30, hi30, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  obtain ⟨i31, hi31, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  obtain ⟨sum0, hsum0, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  obtain ⟨⟨header4, sum1⟩, hts_step, h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  obtain ⟨sum', hsum', h'⟩ := bind_ok_inv h; clear h; rename' h' => h
  obtain ⟨hs_eq, hh4_eq⟩ := Prod.mk.inj (ok_inj h)
  clear h
  obtain rfl := Option.some.inj hs_eq
  subst hh4_eq
  have hi11v : i11.val = expected.val / 4 := div4_usize_ok _ _ hi11
  have hh3_h20 : header3.val = TcpSegmentRfc.wr header.val 0 (TcpSegmentRfc.fixedHeader o expected.val) := by
    have hi3v : i3.val = src.val * 281474976710656 := by
      have := shl64_ok _ 48#i32 48 rfl (by decide) _ hi3; rw [hfrom16] at this; omega
    have hi5v : i5.val = dst.val * 4294967296 := by
      have := shl64_ok _ 32#i32 32 rfl (by decide) _ hi5; rw [hfrom16] at this; omega
    have hi8v : i8.val = src.val * 281474976710656 + dst.val * 4294967296 + sq.val := by
      rw [add_ok _ _ _ hi8, add_ok _ _ _ hi6, hi3v, hi5v, hfrom32]
    have hi10v : i10.val = ack.val * 4294967296 := by
      have := shl64_ok _ 32#i32 32 rfl (by decide) _ hi10; rw [hfrom32] at this; omega
    have hi13v : i13.val = expected.val / 4 * 268435456 := by
      have := shl64_ok _ 28#i32 28 rfl (by decide) _ hi13
      rw [cast_usize_u64, hi11v] at this
      rcases hexp_bound with e | e <;> rw [e] at this ⊢ <;> omega
    have hi16v : i16.val = fl.val * 65536 := by
      have := shl64_ok _ 16#i32 16 rfl (by decide) _ hi16; rw [hfrom8] at this; omega
    have hi19v : i19.val = ack.val * 4294967296 + expected.val / 4 * 268435456 + fl.val * 65536 + win.val := by
      rw [add_ok _ _ _ hi19, add_ok _ _ _ hi17, add_ok _ _ _ hi14, hi10v, hi13v, hi16v, hfrom16]
    have hh1_val : header1.val = TcpSegmentRfc.wr header.val 0 (Wire.beBytes 8 i8.val) := by
      obtain ⟨z, hz, hzv⟩ := ok_of_spec (TcpSegmentRfc.put64_spec header 0#usize i8 (by simp only [hlen_eq]; rcases hexp_bound with e | e <;> simp [e]))
      rw [hh1] at hz; rw [ok_inj hz]; exact hzv
    have hh1_len : header1.length = expected.val := by
      show header1.val.length = expected.val
      have hhl : header.val.length = expected.val := hlen_eq
      rw [hh1_val, TcpSegmentRfc.wr_length _ _ _ (by simp only [Wire.beBytes, List.length_cons, List.length_nil, hhl]; rcases hexp_bound with e | e <;> omega)]; exact hhl
    have hh2_val : header2.val = TcpSegmentRfc.wr header1.val 8 (Wire.beBytes 8 i19.val) := by
      obtain ⟨z, hz, hzv⟩ := ok_of_spec (TcpSegmentRfc.put64_spec header1 8#usize i19 (by simp only [hh1_len]; rcases hexp_bound with e | e <;> simp [e]))
      rw [hh2] at hz; rw [ok_inj hz]; exact hzv
    have hh2_len : header2.length = expected.val := by
      show header2.val.length = expected.val
      have hhl : header1.val.length = expected.val := hh1_len
      rw [hh2_val, TcpSegmentRfc.wr_length _ _ _ (by simp only [Wire.beBytes, List.length_cons, List.length_nil, hhl]; rcases hexp_bound with e | e <;> omega)]; exact hhl
    have hh3_val : header3.val = TcpSegmentRfc.wr header2.val 16 (Wire.beBytes 4 0) := by
      obtain ⟨z, hz, hzv⟩ := ok_of_spec (TcpSegmentRfc.put32_spec header2 16#usize 0#u32 (by simp only [hh2_len]; rcases hexp_bound with e | e <;> simp [e]))
      rw [hh3] at hz; rw [ok_inj hz]; exact hzv
    rw [hh3_val, hh2_val, hh1_val]
    exact est_fixed_bytes header.val o expected.val rfl hlen_eq hexp_bound i8.val i19.val hi8v hi19v
  have hi20v : i20.val = expected.val + payload.val := add_ok _ _ _ hi20
  have hi28v : i28.val = expected.val / 4 * 4096 := by
    have := shl64_ok _ 12#i32 12 rfl (by decide) _ hi28
    rw [cast_usize_u64, hi11v] at this
    rcases hexp_bound with e | e <;> rw [e] at this ⊢ <;> omega
  have hsum0v : sum0.val = pc.val + (expected.val + payload.val) +
      (src.val + dst.val + sq.val + ack.val + (expected.val / 4 * 4096 + fl.val) + win.val) := by
    rw [add_ok _ _ _ hsum0, add_ok _ _ _ hi31, add_ok _ _ _ hi30, add_ok _ _ _ hi26,
      add_ok _ _ _ hi24, add_ok _ _ _ hi22, hbs, cast_usize_u64, hi20v, hfrom32, hfrom32,
      hi28v, hfrom8, hfrom16]
    omega
  obtain ⟨ps, hps, hps_mod, hps_ge, hps_wge, _⟩ := ok_of_spec
    (TcpSegmentRfc.pseudo_sum_spec net i20 (by omega))
  have hps_val : ps.val = pc.val + (expected.val + payload.val) := by
    unfold fictionet_proto_tcp.segment.pseudo_sum at hps
    rw [hpc, bind_ok] at hps
    simp only [lift, bind_ok] at hps
    rw [add_ok _ _ _ hps, cast_usize_u64, hi20v]
  rw [hi20v] at hps_mod hps_wge
  rw [hps_val] at hps_mod hps_ge
  have hfix_mod := est_fixed_sum_mod o expected.val rfl hexp_bound
  have hW := TcpSegmentRfc.words16_hdrR net o [] (expected.val + payload.val) expected.val
  have hhdr_fin : header4.val = TcpSegmentRfc.hdrR o [] expected.val ∧
      sum1.val % 65535 = (Wire.words16 (TcpSegmentRfc.pseudoBytes net (expected.val + payload.val) ++
        TcpSegmentRfc.hdrR o [] expected.val)).sum % 65535 ∧
      6 ≤ sum1.val := by
    cases timestamps with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hts_step hexpv hW
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hts_step)
      have hhdr : header3.val = TcpSegmentRfc.hdrR o [] 20 := by
        rw [hh3_h20, hexpv]
        have hlen20 : header.val.length = 20 := hlen_eq.trans hexpv
        simp only [TcpSegmentRfc.wr, List.take_zero, List.nil_append, TcpSegmentRfc.fixedHeader_length,
          Nat.zero_add, List.drop_of_length_le (by omega : header.val.length ≤ 20), List.append_nil]
        simp [TcpSegmentRfc.hdrR, o, estSummary_optBytesR_none]
      refine ⟨by rw [hexpv]; exact hhdr, ?_, by omega⟩
      rw [hW, hsum0v]
      simp only [o, estSummary_optBytesR_none, TcpSegmentRfc.wt, Nat.add_zero]
      exact add_mod2 hps_mod hfix_mod
    | some p =>
      obtain ⟨val, echo⟩ := p
      simp only [Option.isSome_some, ↓reduceIte] at hts_step hexpv hW
      have hval_lt : val.val < 4294967296 := by have := val.hBounds; simpa using this
      have hecho_lt : echo.val < 4294967296 := by have := echo.hBounds; simpa using this
      obtain ⟨i33, hi33, hts'⟩ := bind_ok_inv hts_step; clear hts_step; rename' hts' => hts_step
      obtain ⟨i35, hi35, hts'⟩ := bind_ok_inv hts_step; clear hts_step; rename' hts' => hts_step
      obtain ⟨i36, hi36, hts'⟩ := bind_ok_inv hts_step; clear hts_step; rename' hts' => hts_step
      obtain ⟨i37, hi37, hts'⟩ := bind_ok_inv hts_step; clear hts_step; rename' hts' => hts_step
      obtain ⟨i39, hi39, hts'⟩ := bind_ok_inv hts_step; clear hts_step; rename' hts' => hts_step
      obtain ⟨header5, hh5, hts'⟩ := bind_ok_inv hts_step; clear hts_step; rename' hts' => hts_step
      obtain ⟨i41, hi41, hts'⟩ := bind_ok_inv hts_step; clear hts_step; rename' hts' => hts_step
      obtain ⟨header6, hh6, hts'⟩ := bind_ok_inv hts_step; clear hts_step; rename' hts' => hts_step
      obtain ⟨i43, hi43, hts'⟩ := bind_ok_inv hts_step; clear hts_step; rename' hts' => hts_step
      obtain ⟨i45, hi45, hts'⟩ := bind_ok_inv hts_step; clear hts_step; rename' hts' => hts_step
      obtain ⟨sum2, hsum2, hts'⟩ := bind_ok_inv hts_step; clear hts_step; rename' hts' => hts_step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hts_step)
      clear hts_step
      have hhead : fictionet_proto_tcp.segment.TIMESTAMPS_HEAD.val = 2058 := by
        simp [fictionet_proto_tcp.segment.TIMESTAMPS_HEAD_eq]
      have hhdr : header6.val = TcpSegmentRfc.hdrR o [] 32 := by
        have hi33v : i33.val = 2058 * 281474976710656 := by
          have := shl64_ok _ 48#i32 48 rfl (by decide) _ hi33; rw [hhead] at this; omega
        have hi35v : i35.val = val.val * 65536 := by
          have := shl64_ok _ 16#i32 16 rfl (by decide) _ hi35; rw [hfrom32] at this; omega
        have hi37v : i37.val = echo.val / 65536 := by
          have := shr32_ok _ 16#i32 16 rfl (by decide) _ hi37; simpa using this
        have hi39v : i39.val = 2058 * 281474976710656 + val.val * 65536 + echo.val / 65536 := by
          rw [add_ok _ _ _ hi39, add_ok _ _ _ hi36, hi33v, hi35v, hfrom32, hi37v]
        have hand_echo : (echo &&& 65535#u32).val = echo.val % 65536 := by
          rw [UScalar.val_and]; change echo.val &&& (2 ^ 16 - 1) = echo.val % 2 ^ 16
          exact Nat.and_two_pow_sub_one_eq_mod _ _
        have hi41v : i41.val = echo.val % 65536 * 65536 := by
          have := shl32_ok _ 16#i32 16 rfl (by decide) _ hi41; rw [hand_echo] at this; omega
        have hlen32 : header.val.length = 32 := hlen_eq.trans hexpv
        have hh3_len : header3.length = 32 := by
          show header3.val.length = 32
          rw [hh3_h20, TcpSegmentRfc.wr_length _ _ _ (by simp only [TcpSegmentRfc.fixedHeader_length, hlen32]; omega)]
          exact hlen32
        have hh5_val : header5.val = TcpSegmentRfc.wr header3.val 20 (Wire.beBytes 8 i39.val) := by
          obtain ⟨z, hz, hzv⟩ := ok_of_spec (TcpSegmentRfc.put64_spec header3 20#usize i39 (by simp [hh3_len]))
          rw [hh5] at hz; rw [ok_inj hz]; exact hzv
        have hh5_len : header5.length = 32 := by
          show header5.val.length = 32
          have h3l : header3.val.length = 32 := hh3_len
          rw [hh5_val, TcpSegmentRfc.wr_length _ _ _ (by simp [Wire.beBytes, h3l])]; exact h3l
        have hh6_val : header6.val = TcpSegmentRfc.wr header5.val 28 (Wire.beBytes 4 i41.val) := by
          obtain ⟨z, hz, hzv⟩ := ok_of_spec (TcpSegmentRfc.put32_spec header5 28#usize i41 (by simp [hh5_len]))
          rw [hh6] at hz; rw [ok_inj hz]; exact hzv
        rw [hh6_val, hh5_val, hh3_h20, hexpv]
        exact est_ts_bytes header.val o val echo rfl hlen32 i39.val i41.val hi39v hi41v
      have hsum2v : sum2.val = sum0.val + (2058 + val.val + echo.val) := by
        rw [add_ok _ _ _ hsum2, add_ok _ _ _ hi45, add_ok _ _ _ hi43, hhead, hfrom32, hfrom32]
      have hts_mod := est_ts_sum_mod val echo
      refine ⟨by rw [hexpv]; exact hhdr, ?_, by omega⟩
      rw [hW, hsum2v, hsum0v]
      simp only [o, TcpSegmentRfc.wt, Nat.add_zero]
      exact add_mod3 hps_mod hfix_mod hts_mod
  obtain ⟨hh4_hdr, hsum1_mod, hsum1_ge⟩ := hhdr_fin
  refine ⟨hhl_out, by rw [hlen_eq]; exact hh4_hdr, ?_⟩
  rw [hlen_eq, hh4_hdr]
  obtain ⟨t, ht, hth⟩ := ok_of_spec (CodecMeaning.holds_of_total sum1
    (TcpSegmentRfc.pseudoBytes net (expected.val + payload.val) ++ TcpSegmentRfc.hdrR o [] expected.val)
    (by rw [List.length_append, hdrR_length o [] expected.val (by
          cases hts : timestamps <;> simp only [hts, Option.isSome_none, Option.isSome_some,
            Bool.false_eq_true, ↓reduceIte] at hexpv hob_len <;> simp [hob_len, hexpv])]
        have := TcpSegmentRfc.pseudoBytes_even net (expected.val + payload.val)
        rcases hexp_bound with e | e <;> omega)
    (CodecMeaning.foldCarries_congr hsum1_mod (by rw [hW]; omega)))
  rw [hsum'] at ht
  rw [ok_inj ht]
  exact hth

end plan
end TcpLayerSegmentOut
