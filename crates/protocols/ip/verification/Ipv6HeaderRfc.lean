import FictionetProtoIpPz
import Ip.Facts.ProtoSpec

/-! # The IPv6 fixed header against RFC 8200 section 3

`ip::Ipv6::parse` (the `pz` reader of the forty-octet header) and
`ip::Ipv6::new` with the header's octets (`as_bytes`), each stated against
the field layout of `rfc/ip` (`v6Version`, `v6TrafficClass`, `v6FlowLabel`,
`v6PayloadLength`, `v6NextHeader`, `v6HopLimit`, `v6Src`, `v6Dst`) and its
receive rules (`Ipv6HasError`, `.truncated` and `.badVersion`).

The reader ends at the fixed header: the Payload Length bound on the packet
(the second half of `.truncated`) and the extension header chain are the
caller's. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip

namespace Ipv6HeaderRfc

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

/-- The spec's octet at a place inside the list is the translated byte. -/
theorem byteAt_wire (l : List U8) (i : Nat) (h : i < l.length) :
    byteAt (wire l) i = l[i]!.val := by
  simp [byteAt, List.getElem?_eq_getElem h, getElem!_pos l i h]

/-- `beNat` reads only its `n` octets. -/
theorem beNat_congr (b c : Bytes) (i j n : Nat)
    (h : ∀ k, k < n → byteAt b (i + k) = byteAt c (j + k)) : beNat b i n = beNat c j n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have prev := ih (fun k hk => h k (by omega))
    unfold beNat at prev ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_append, prev]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [h n (by omega)]

theorem beNat_two (b : Bytes) (i : Nat) :
    beNat b i 2 = byteAt b i * 256 + byteAt b (i + 1) := by
  simp [beNat, List.range_succ]

theorem beNat_four (b : Bytes) (i : Nat) :
    beNat b i 4 =
      ((byteAt b i * 256 + byteAt b (i + 1)) * 256 + byteAt b (i + 2)) * 256 + byteAt b (i + 3) := by
  simp [beNat, List.range_succ]

theorem u8_lt (x : U8) : x.val < 256 := by
  have := x.hBounds; simpa using this

/-- The first forty octets, read where `pz` puts them. -/
theorem head_get (s : Slice U8) (h : ¬ s.length < 40) (i : Nat) (hi : i < 40) :
    (Pz.headOf 40#usize s h).val[i]! = s.val[i]! := by
  rw [Pz.headOf_val]
  exact Pz.take_get _ _ _ hi

theorem long (s : Slice U8) (h : ¬ s.length < 40) : 40 ≤ s.val.length := by
  simp [Slice.length] at h; omega

theorem byteAt_lt (b : Bytes) (i : Nat) : byteAt b i < 256 := by
  unfold byteAt
  cases b[i]? with
  | none => simp
  | some x => simpa using x.toNat_lt

/-- A list of translated octets, read by the spec at a place inside it. -/
theorem byteAt_list (l : List U8) (i : Nat) (hi : i < l.length) :
    byteAt (wire l) i = (l[i]!).val := byteAt_wire l i hi

/-! ## The arithmetic of the first word -/

theorem version_of (w x0 x1 x2 x3 : Nat) (_h0 : x0 < 256) (_h1 : x1 < 256) (h2 : x2 < 256)
    (h3 : x3 < 256) (hw : w = ((x0 * 256 + x1) * 256 + x2) * 256 + x3) :
    w / 2 ^ 28 % 2 ^ 4 = x0 / 16 := by
  subst hw; norm_num; omega

theorem class_of (w x0 x1 x2 x3 : Nat) (_h0 : x0 < 256) (_h1 : x1 < 256) (h2 : x2 < 256)
    (h3 : x3 < 256) (hw : w = ((x0 * 256 + x1) * 256 + x2) * 256 + x3) :
    w / 2 ^ 20 % 2 ^ 8 = (x0 * 256 + x1) / 16 % 256 := by
  subst hw; norm_num; omega

theorem label_of (w x0 x1 x2 x3 : Nat) (hw : w = ((x0 * 256 + x1) * 256 + x2) * 256 + x3) :
    w / 2 ^ 0 % 2 ^ 20 = (((x0 * 256 + x1) * 256 + x2) * 256 + x3) % 2 ^ 20 := by
  subst hw; norm_num

theorem low_of (w x0 x1 x2 x3 : Nat) (h0 : x0 < 256) (h1 : x1 < 256) (h2 : x2 < 256)
    (h3 : x3 < 256) (hw : w = ((x0 * 256 + x1) * 256 + x2) * 256 + x3) :
    w < 1610612736 ↔ x0 / 16 < 6 := by
  subst hw; omega

theorem high_of (w x0 x1 x2 x3 : Nat) (h0 : x0 < 256) (h1 : x1 < 256) (h2 : x2 < 256)
    (h3 : x3 < 256) (hw : w = ((x0 * 256 + x1) * 256 + x2) * 256 + x3) :
    1879048192 ≤ w ↔ 7 ≤ x0 / 16 := by
  subst hw; omega

/-! ## The struct `pz` reads from forty octets -/

/-- The octets of `a`, as the spec reads `s`. -/
def Reads (s : Slice U8) (a : Std.Array U8 40#usize) : Prop :=
  ∀ i, i < 40 → (a.val[i]!).val = byteAt (wire s.val) i

theorem reads_head (s : Slice U8) (h : ¬ s.length < 40#usize.val) : Reads s (Pz.headOf 40#usize s h) := by
  intro i hi
  rw [head_get s h i hi, byteAt_wire _ _ (by have := long s h; omega)]

theorem prefix_val (s : Slice U8) (a : Std.Array U8 40#usize) (ha : Reads s a) :
    (core.num.U32.from_be_bytes (ip.Ipv6.ofBytes a).«prefix»).val =
      ((byteAt (wire s.val) 0 * 256 + byteAt (wire s.val) 1) * 256 + byteAt (wire s.val) 2) * 256 +
        byteAt (wire s.val) 3 := by
  simp only [ip.Ipv6.ofBytes]
  rw [Pz.be32_val, ha 0 (by omega), ha 1 (by omega), ha 2 (by omega), ha 3 (by omega)]

/-- The version check `validate` makes is the spec's version field. -/
theorem check_eq (s : Slice U8) (a : Std.Array U8 40#usize) (ha : Reads s a) :
    ip.Ipv6.check (ip.Ipv6.ofBytes a) =
      if v6Version (wire s.val) = 6 then .Ok () else .Err .Version := by
  have pv := prefix_val s a ha
  have lo := low_of _ _ _ _ _ (byteAt_lt _ 0) (byteAt_lt _ 1) (byteAt_lt _ 2) (byteAt_lt _ 3) pv
  have hi := high_of _ _ _ _ _ (byteAt_lt _ 0) (byteAt_lt _ 1) (byteAt_lt _ 2) (byteAt_lt _ 3) pv
  unfold ip.Ipv6.check v6Version
  generalize core.num.U32.from_be_bytes (ip.Ipv6.ofBytes a).«prefix» = w at lo hi
  by_cases low : w < 1610612736#u32
  · have : w.val < 1610612736 := low
    simp only [low, ↓reduceIte]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  · have : ¬ w.val < 1610612736 := low
    simp only [low, ↓reduceIte]
    by_cases high : w >= 1879048192#u32
    · have : 1879048192 ≤ w.val := high
      simp only [high, ↓reduceIte]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    · have : ¬ 1879048192 ≤ w.val := high
      simp only [high, ↓reduceIte]
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]

/-- The field a 16-octet address array holds, as the spec reads it. -/
theorem address (s : Slice U8) (a : Std.Array U8 40#usize) (ha : Reads s a) (start : Nat)
    (hs : start + 16 ≤ 40) (x : Std.Array U8 16#usize)
    (hx : ∀ k, k < 16 → x.val[k]! = a.val[start + k]!) :
    beNat (wire x.val) 0 16 = beNat (wire s.val) start 16 := by
  apply beNat_congr
  intro k hk
  have hlen : x.val.length = 16 := by simp
  rw [Nat.zero_add, byteAt_list _ _ (by omega), hx k hk, ha _ (by omega)]

/-- What the theorem says of an accepted header. -/
theorem accepted (cfg : Ipv6Config) (s : Slice U8) (a : Std.Array U8 40#usize) (ha : Reads s a)
    (hl : 40 ≤ s.val.length) (ver : v6Version (wire s.val) = 6) :
    ¬ Ipv6HasError cfg (wire s.val) .badVersion ∧ 40 ≤ (wire s.val).length ∧
    ip.Ipv6.version (ip.Ipv6.ofBytes a) ⦃ v => v.val = v6Version (wire s.val) ⦄ ∧
    ip.Ipv6.traffic_class (ip.Ipv6.ofBytes a) ⦃ tc => tc.val = v6TrafficClass (wire s.val) ⦄ ∧
    ip.Ipv6.flow_label (ip.Ipv6.ofBytes a) ⦃ fl => fl.val = v6FlowLabel (wire s.val) ⦄ ∧
    beNat (wire (ip.Ipv6.ofBytes a).payload_length.val) 0 2 = v6PayloadLength (wire s.val) ∧
    (ip.Ipv6.ofBytes a).next_header.val = v6NextHeader (wire s.val) ∧
    (ip.Ipv6.ofBytes a).hop_limit.val = v6HopLimit (wire s.val) ∧
    beNat (wire (ip.Ipv6.ofBytes a).source.val) 0 16 = v6Src (wire s.val) ∧
    beNat (wire (ip.Ipv6.ofBytes a).destination.val) 0 16 = v6Dst (wire s.val) := by
  have pv := prefix_val s a ha
  have l0 := byteAt_lt (wire s.val) 0
  have l1 := byteAt_lt (wire s.val) 1
  have l2 := byteAt_lt (wire s.val) 2
  have l3 := byteAt_lt (wire s.val) 3
  refine ⟨fun bad => bad.2 ver, by simpa using hl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply WP.spec_mono (ip.Ipv6.version_eq _)
    intro v hv
    rw [hv, version_of _ _ _ _ _ l0 l1 l2 l3 pv]
    rfl
  · apply WP.spec_mono (ip.Ipv6.traffic_class_eq _)
    intro v hv
    rw [hv, class_of _ _ _ _ _ l0 l1 l2 l3 pv]
    unfold v6TrafficClass be16
    rw [beNat_two, Nat.zero_add]
  · apply WP.spec_mono (ip.Ipv6.flow_label_eq _)
    intro v hv
    rw [hv, label_of _ _ _ _ _ pv]
    unfold v6FlowLabel be32
    rw [beNat_four, Nat.zero_add]
  · unfold v6PayloadLength be16
    rw [beNat_two, beNat_two, byteAt_list _ _ (by simp [ip.Ipv6.ofBytes]),
      byteAt_list _ _ (by simp [ip.Ipv6.ofBytes])]
    rw [← ha 4 (by omega), ← ha 5 (by omega)]
    rfl
  · unfold v6NextHeader
    rw [← ha 6 (by omega)]
    rfl
  · unfold v6HopLimit
    rw [← ha 7 (by omega)]
    rfl
  · exact address s a ha 8 (by omega) _ (fun k hk => by interval_cases k <;> rfl)
  · exact address s a ha 24 (by omega) _ (fun k hk => by interval_cases k <;> rfl)

/-- RFC 8200 section 3, receiving the fixed header: `Ipv6::parse` refuses
fewer than forty octets as cut (`.truncated`) and a version other than 6
(`.badVersion`); otherwise it accepts, and every field it gives is the field
the spec reads from those octets, with the octets after the header left. -/
theorem ipv6_header_decode (cfg : Ipv6Config) (s : Slice U8) :
    ip.Ipv6.parse s ⦃ r =>
      match r with
      | .Ok (h, rest) =>
        ¬ Ipv6HasError cfg (wire s.val) .badVersion ∧ 40 ≤ (wire s.val).length ∧
        ip.Ipv6.version h ⦃ v => v.val = v6Version (wire s.val) ⦄ ∧
        ip.Ipv6.traffic_class h ⦃ tc => tc.val = v6TrafficClass (wire s.val) ⦄ ∧
        ip.Ipv6.flow_label h ⦃ fl => fl.val = v6FlowLabel (wire s.val) ⦄ ∧
        beNat (wire h.payload_length.val) 0 2 = v6PayloadLength (wire s.val) ∧
        h.next_header.val = v6NextHeader (wire s.val) ∧
        h.hop_limit.val = v6HopLimit (wire s.val) ∧
        beNat (wire h.source.val) 0 16 = v6Src (wire s.val) ∧
        beNat (wire h.destination.val) 0 16 = v6Dst (wire s.val) ∧
        rest.val = s.val.drop 40
      | .Err e =>
        (e = .Cut ∧ (wire s.val).length < 40 ∧ Ipv6HasError cfg (wire s.val) .truncated) ∨
        (e = .Version ∧ 40 ≤ (wire s.val).length ∧ Ipv6HasError cfg (wire s.val) .badVersion) ⦄ := by
  rw [ip.Ipv6.parse_eq, WP.spec_ok]
  unfold Pz.parseOf
  by_cases short : s.length < 40#usize.val
  · rw [dite_eq_left_of_eq_true (eq_true short)]
    have : s.val.length < 40 := by simpa [Slice.length] using short
    refine Or.inl ⟨rfl, by simpa using this, ?_⟩
    unfold Ipv6HasError
    exact Or.inl (by simpa using this)
  rw [dite_eq_right_of_eq_false (eq_false short)]
  have hl := long s short
  rw [check_eq s _ (reads_head s _)]
  by_cases ver : v6Version (wire s.val) = 6
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ver)]
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := accepted cfg s _ (reads_head s _) hl ver
    exact ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, by simp [Slice.drop]⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false ver)]
    refine Or.inr ⟨rfl, by simpa using hl, ?_⟩
    exact ⟨by simp; omega, ver⟩

/-! ## Sending: `Ipv6::new` and the octets `as_bytes` gives -/

theorem shl20 (x : U32) : x <<< 20#i32 = ok ⟨x.bv.shiftLeft 20⟩ := by
  show UScalar.shiftLeft_IScalar x 20#i32 = _
  rfl

/-- The first word `new` builds: version 6, then the class, then the label. -/
theorem word_val (tc : U8) (fl : U32) (hfl : fl.val < 2 ^ 20) :
    ((1610612736#u32 ||| (⟨(UScalar.cast .U32 tc).bv.shiftLeft 20⟩ : U32)) ||| fl).val =
      1610612736 + tc.val * 2 ^ 20 + fl.val := by
  have htc := u8_lt tc
  have hcast : (UScalar.cast .U32 tc).val = tc.val := by
    rw [UScalar.cast_val_eq]; simp; omega
  have hshift : ((⟨(UScalar.cast .U32 tc).bv.shiftLeft 20⟩ : U32)).val = tc.val * 2 ^ 20 := by
    show ((UScalar.cast .U32 tc).bv.shiftLeft 20).toNat = _
    rw [BitVec.shiftLeft_eq, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have : (UScalar.cast .U32 tc).bv.toNat = tc.val := hcast
    rw [this]
    apply Nat.mod_eq_of_lt
    simp only [UScalarTy.U32_numBits_eq]
    omega
  rw [UScalar.val_or, UScalar.val_or, hshift]
  have c6 : (1610612736#u32 : U32).val = 6 <<< 28 := by rfl
  rw [c6, ← Nat.shiftLeft_add_eq_or_of_lt (by omega : tc.val * 2 ^ 20 < 2 ^ 28)]
  have : 6 <<< 28 + tc.val * 2 ^ 20 = (6 * 256 + tc.val) <<< 20 := by
    simp only [Nat.shiftLeft_eq]; ring
  rw [this, ← Nat.shiftLeft_add_eq_or_of_lt hfl, Nat.shiftLeft_eq]
  ring

/-- The four octets `to_be_bytes` writes. -/
theorem be32_bytes (w : U32) : ∃ a b c d : U8, (core.num.U32.to_be_bytes w).val = [a, b, c, d] ∧
    ((a.val * 256 + b.val) * 256 + c.val) * 256 + d.val = w.val := by
  have len := (core.num.U32.to_be_bytes w).property
  match hl : (core.num.U32.to_be_bytes w).val, len with
  | [a, b, c, d], _ =>
    refine ⟨a, b, c, d, rfl, ?_⟩
    have arr : core.num.U32.to_be_bytes w = Std.Array.make 4#usize [a, b, c, d] :=
      Std.Array.ext _ _ (by rw [hl]; rfl)
    rw [← Pz.be32_val, ← arr, Pz.be32_from_to]

theorem be16_bytes (w : U16) : ∃ a b : U8, (core.num.U16.to_be_bytes w).val = [a, b] ∧
    a.val * 256 + b.val = w.val := by
  have len := (core.num.U16.to_be_bytes w).property
  match hl : (core.num.U16.to_be_bytes w).val, len with
  | [a, b], _ =>
    refine ⟨a, b, rfl, ?_⟩
    have arr : core.num.U16.to_be_bytes w = Std.Array.make 2#usize [a, b] :=
      Std.Array.ext _ _ (by rw [hl]; rfl)
    rw [← Pz.be16_val, ← arr, Pz.be16_from_to]

theorem byteAt_append_left (p q : List U8) (i : Nat) (h : i < p.length) :
    byteAt (wire (p ++ q)) i = byteAt (wire p) i := by
  unfold byteAt
  rw [List.map_append, List.getElem?_append_left (by simpa using h)]

theorem byteAt_append_right (p q : List U8) (k : Nat) :
    byteAt (wire (p ++ q)) (p.length + k) = byteAt (wire q) k := by
  simp [byteAt, List.getElem?_append_right]

/-- RFC 8200 section 3, sending the fixed header: `Ipv6::new` refuses a flow
label wider than its 20 bits; otherwise the forty octets `as_bytes` gives
are version 6 and carry every field it was given where the spec reads it. -/
theorem ipv6_header_encode (tc : U8) (fl : U32) (pl : U16) (nh hl : U8)
    (src dst : Std.Array U8 16#usize) :
    ip.Ipv6.new tc fl pl nh hl src dst ⦃ r =>
      match r with
      | .Ok h =>
        fl.val < 2 ^ 20 ∧
        ip.Ipv6.Insts.Fictionet_pzIntoBytesArrayU840.as_bytes h ⦃ b =>
          (wire b.val).length = 40 ∧
          v6Version (wire b.val) = 6 ∧ v6TrafficClass (wire b.val) = tc.val ∧
          v6FlowLabel (wire b.val) = fl.val ∧ v6PayloadLength (wire b.val) = pl.val ∧
          v6NextHeader (wire b.val) = nh.val ∧ v6HopLimit (wire b.val) = hl.val ∧
          v6Src (wire b.val) = beNat (wire src.val) 0 16 ∧
          v6Dst (wire b.val) = beNat (wire dst.val) 0 16 ⦄
      | .Err e => e = .Length ∧ 2 ^ 20 ≤ fl.val ⦄ := by
  unfold ip.Ipv6.new
  by_cases big : fl > 1048575#u32
  · rw [ite_eq_left_of_eq_true _ _ (eq_true big), WP.spec_ok]
    have : 1048575 < fl.val := big
    exact ⟨rfl, by omega⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false big)]
  have hfl : fl.val < 2 ^ 20 := by have : ¬ 1048575 < fl.val := big; omega
  simp only [lift, bind_ok, shl20, Pz.u32_new, Pz.u16_new, WP.spec_ok]
  refine ⟨hfl, ?_⟩
  rw [ip.Ipv6.as_bytes_eq, WP.spec_ok, ip.Ipv6.toBytes_val]
  obtain ⟨a, b, c, d, hw, hv⟩ := be32_bytes ((1610612736#u32 |||
    (⟨(UScalar.cast .U32 tc).bv.shiftLeft 20⟩ : U32)) ||| fl)
  obtain ⟨p, q, hp, hpv⟩ := be16_bytes pl
  rw [word_val tc fl hfl] at hv
  simp only [ip.Ipv6.bytes, hw, hp]
  have la := u8_lt a
  have lb := u8_lt b
  have lc := u8_lt c
  have ld := u8_lt d
  have ltc := u8_lt tc
  have e0 : byteAt (wire ([a, b, c, d] ++ ([p, q] ++ ([nh] ++ ([hl] ++ (src.val ++ dst.val))))))
      0 = a.val := rfl
  have e1 : byteAt (wire ([a, b, c, d] ++ ([p, q] ++ ([nh] ++ ([hl] ++ (src.val ++ dst.val))))))
      1 = b.val := rfl
  have e2 : byteAt (wire ([a, b, c, d] ++ ([p, q] ++ ([nh] ++ ([hl] ++ (src.val ++ dst.val))))))
      2 = c.val := rfl
  have e3 : byteAt (wire ([a, b, c, d] ++ ([p, q] ++ ([nh] ++ ([hl] ++ (src.val ++ dst.val))))))
      3 = d.val := rfl
  have e4 : byteAt (wire ([a, b, c, d] ++ ([p, q] ++ ([nh] ++ ([hl] ++ (src.val ++ dst.val))))))
      4 = p.val := rfl
  have e5 : byteAt (wire ([a, b, c, d] ++ ([p, q] ++ ([nh] ++ ([hl] ++ (src.val ++ dst.val))))))
      5 = q.val := rfl
  have e6 : byteAt (wire ([a, b, c, d] ++ ([p, q] ++ ([nh] ++ ([hl] ++ (src.val ++ dst.val))))))
      6 = nh.val := rfl
  have e7 : byteAt (wire ([a, b, c, d] ++ ([p, q] ++ ([nh] ++ ([hl] ++ (src.val ++ dst.val))))))
      7 = hl.val := rfl
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold v6Version; rw [e0]; omega
  · unfold v6TrafficClass be16; rw [beNat_two, Nat.zero_add, e0, e1]; omega
  · unfold v6FlowLabel be32; rw [beNat_four, Nat.zero_add, e0, e1, e2, e3]; omega
  · unfold v6PayloadLength be16; rw [beNat_two, e4, e5]; omega
  · unfold v6NextHeader; rw [e6]
  · unfold v6HopLimit; rw [e7]
  · unfold v6Src
    apply beNat_congr
    intro k _
    have := byteAt_append_right [a, b, c, d, p, q, nh, hl] (src.val ++ dst.val) k
    have hs : src.val.length = 16 := by simp
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at this
    simp only [List.cons_append, List.nil_append, Nat.zero_add]
    rw [show 8 + k = 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + k by omega, this,
      byteAt_append_left _ _ _ (by omega)]
  · unfold v6Dst
    apply beNat_congr
    intro k _
    have := byteAt_append_right ([a, b, c, d, p, q, nh, hl] ++ src.val) dst.val k
    have hs : src.val.length = 16 := by simp
    simp only [List.cons_append, List.nil_append, List.length_cons, hs] at this
    simp only [List.cons_append, List.nil_append, Nat.zero_add]
    rw [show 24 + k = 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 16 + k by omega, this]

end Ipv6HeaderRfc
