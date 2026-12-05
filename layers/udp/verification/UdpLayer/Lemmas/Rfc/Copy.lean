import UdpLayer.Lemmas.Rfc.Prepare
import UdpLayer.Record.Clause.Proto

/-! # `emit`: the datagram written

`begin_copy_seal_rfc`: `datagram.begin`, `Internet.copy` and `datagram.seal`
(with the computed checksum) encode a UDP datagram exactly as `datagram.write`
does; `other_facts`: a source among the host's other addresses, as
`resolved` gives it. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerRfc

/-- The data's part `s2` of `out`, from octet `HEADER` on, and its writer
`imb`: what `index_mut` gives, by name. -/
structure TailOf (out s2 : Slice U8) (imb : Slice U8 → Slice U8) : Prop where
  /-- The call. -/
  call : core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut
    ({ start := HEADER } : core.ops.range.RangeFrom Usize) out = ok (s2, imb)
  /-- Its octets: `out`'s after the header. -/
  val : s2.val = out.val.drop HEADER.val
  /-- Its length. -/
  length : s2.length = out.length - HEADER.val
  /-- The writer puts a slice back after the header. -/
  back : ∀ s', (imb s').val = out.val.setSlice! HEADER.val s'.val

/-- `index_mut` from `HEADER` (Aeneas' `index_mut.step_spec`), read as `TailOf`. -/
theorem tail_of (out : Slice U8) (h : HEADER.val ≤ out.length) : ∃ s2 imb, TailOf out s2 imb := by
  obtain ⟨⟨s2, imb⟩, hc, h1, h2, h3⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec
      ({ start := HEADER } : core.ops.range.RangeFrom Usize) out h)
  exact ⟨s2, imb, { call := hc, val := h1, length := h2, back := h3 }⟩

/-- What `Internet::copy` gives, by name: the count `cnt`, the sum `sum1`
and the written slice `s3`. -/
structure CopyOut (sum0 : fictionet_codec.checksum.Internet) (src dst : Slice U8) (cnt : Usize)
    (sum1 : fictionet_codec.checksum.Internet) (s3 : Slice U8) : Prop where
  /-- The call. -/
  call : fictionet_codec.checksum.Internet.copy sum0 src dst = ok (cnt, sum1, s3)
  /-- It copied every octet of `src`. -/
  count : cnt.val = src.val.length
  /-- The sum takes the octets one at a time. -/
  sum : sum1 = src.val.foldl CodecMeaning.ibyte sum0
  /-- The written slice holds `src`'s octets. -/
  copied : s3.val = src.val

/-- `CodecMeaning.copy_spec`, read as `CopyOut`. -/
theorem copy_out (sum0 : fictionet_codec.checksum.Internet) (src dst : Slice U8)
    (h : src.val.length = dst.val.length) (hsz : src.val.length + 8 ≤ Usize.max) :
    ∃ cnt sum1 s3, CopyOut sum0 src dst cnt sum1 s3 := by
  obtain ⟨⟨cnt, sum1, s3⟩, hc, h1, h2, h3⟩ := ok_of_spec (CodecMeaning.copy_spec sum0 src dst h hsz)
  exact ⟨cnt, sum1, s3, { call := hc, count := h1, sum := h2, copied := h3 }⟩

/-- The values `begin`, `copy` and `seal` go through: the sums `sum0` and
`sum1`, the data's part `s2` of the output and its writer `imb`, the copied
part `s3`, the count `cnt` copied, and the output `out2`. -/
structure BeginCopySealData where
  /-- The sum after `begin`. -/
  sum0 : fictionet_codec.checksum.Internet
  /-- The sum after `copy`. -/
  sum1 : fictionet_codec.checksum.Internet
  /-- The data's part of the output. -/
  s2 : Slice U8
  /-- That part after `copy`. -/
  s3 : Slice U8
  /-- The output after `seal`. -/
  out2 : Slice U8
  /-- Writes the data's part back into the output. -/
  imb : Slice U8 → Slice U8
  /-- The count `copy` copied. -/
  cnt : Usize

/-- `begin`, the data's part of `out`, `copy` and `seal` with the computed
checksum, through the sums `sum0`, `sum1` and slices `s2`, `s3`, give `out2`:
the datagram `rfc/udp`'s `layout` makes, an allowed encoding. -/
structure BeginCopySeal (net : fictionet_proto_udp.datagram.Addresses) (A : Udp.IpAddrs)
    (src dst : Std.U16) (length : Usize) (d out : Slice U8)
    (sum0 sum1 : fictionet_codec.checksum.Internet) (s2 s3 out2 : Slice U8)
    (imb : Slice U8 → Slice U8) (cnt : Usize) : Prop where
  /-- `begin` sums the pseudo-header and header. -/
  begin_ok : fictionet_proto_udp.datagram.begin net src dst length = ok sum0
  /-- The data's part of `out`. -/
  tail_ok : core.slice.index.Slice.index_mut
    (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) out { start := HEADER } = ok (s2, imb)
  /-- `copy` writes the data and adds it to the sum. -/
  copy_ok : fictionet_codec.checksum.Internet.copy sum0 d s2 = ok (cnt, sum1, s3)
  /-- `seal` writes the header with the computed checksum. -/
  seal_ok : fictionet_proto_udp.datagram.seal src dst (UScalar.cast .U16 length)
    fictionet_proto_udp.datagram.Checksum.Computed sum1 (imb s3) = ok out2
  /-- The octets are `layout`'s, with the transmitted computed checksum. -/
  octets : octs out2.val = Udp.layout ⟨src.val, dst.val, octs d.val⟩
    (Udp.transmittedChecksum (Udp.computedChecksum A
      (Udp.layout ⟨src.val, dst.val, octs d.val⟩ 0)))
  /-- They are an allowed encoding. -/
  encodes : Udp.Encodes { addrs := A } ⟨src.val, dst.val, octs d.val⟩ (octs out2.val)

/-- Fused `datagram.begin` + `Internet.copy` + `datagram.seal` (with computed
checksum) encodes a UDP datagram identically to `datagram.write`. -/
theorem begin_copy_seal_rfc (net : fictionet_proto_udp.datagram.Addresses) (A : Udp.IpAddrs)
    (ha : match (generalizing := false) net, A with
      | .V4 s d, .v4 s' d' _ _ => octs s.val = s' ∧ octs d.val = d'
      | .V6 s d, .v6 s' d' _ _ => octs s.val = s' ∧ octs d.val = d'
      | _, _ => False)
    (src dst : Std.U16) (length : Usize) (d out : Slice U8)
    (hlen : length.val = 8 + d.length) (hout : out.length = length.val) (hmax : length.val ≤ 65535) :
    ∃ o : BeginCopySealData,
      BeginCopySeal net A src dst length d out o.sum0 o.sum1 o.s2 o.s3 o.out2 o.imb o.cnt := by
  have hHv : HEADER.val = 8 := by simp only [HEADER]; rfl
  have hmod : length.val % 65536 = length.val := Nat.mod_eq_of_lt (by omega)
  have hcast : (UScalar.cast UScalarTy.U16 length).val = length.val := by
    rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; omega
  obtain ⟨sum0, hbegin, hholds0⟩ := ok_of_spec (UdpDatagram.begin_spec net src dst length)
  rw [hmod] at hholds0
  obtain ⟨s2, imb, htail⟩ := tail_of out (by rw [hHv]; omega)
  have hs2 := htail.call
  have hs2l := htail.length
  have himb := htail.back
  have hs2eq : d.val.length = s2.val.length := by
    have : s2.val.length = out.length - HEADER.val := hs2l
    rw [this, hout, hlen, hHv]
    show d.length = 8 + d.length - 8
    omega
  have hsz : d.val.length + 8 ≤ Usize.max := by
    show d.length + 8 ≤ Usize.max
    have hmx : 65535 ≤ Usize.max := by
      rw [Usize.max_def]; rcases System.Platform.numBits_eq with e | e <;> simp [Usize.numBits, e]
    omega
  obtain ⟨cnt, sum1, s3, hco⟩ := copy_out sum0 d s2 hs2eq hsz
  have hcopy := hco.call
  have hsum1 := hco.sum
  have hs3v := hco.copied
  have hholds1 : CodecMeaning.Holds sum1
      (UdpDatagram.pseudoBytes net length.val ++ Wire.beBytes 2 src.val ++
        Wire.beBytes 2 dst.val ++ Wire.beBytes 2 length.val ++ [0#u8, 0#u8] ++ d.val) :=
    hsum1 ▸ CodecMeaning.holds_foldl d.val sum0 _ hholds0
  have himb_val : (imb s3).val = out.val.take 8 ++ d.val := by
    rw [himb, hs3v]
    simp only [List.setSlice!, hHv]
    have hl : out.val.length = 8 + d.val.length := by
      show out.length = 8 + d.length; omega
    simp [hl]
  have h8 : 8 ≤ (imb s3).length := by
    show 8 ≤ (imb s3).val.length
    rw [himb_val, List.length_append, List.length_take]
    have : 8 ≤ out.val.length := by show 8 ≤ out.length; omega
    omega
  have hdrop : (imb s3).val.drop 8 = d.val := by
    rw [himb_val]
    have ht : (out.val.take 8).length = 8 := by
      rw [List.length_take]
      have : 8 ≤ out.val.length := by show 8 ≤ out.length; omega
      omega
    exact List.drop_left' ht
  obtain ⟨out2, hseal, hout2⟩ := ok_of_spec
    (UdpDatagram.seal_spec src dst (UScalar.cast .U16 length) .Computed sum1 _
      (fun _ => hholds1) (imb s3) h8)
  rw [hcast, hdrop] at hout2
  have hlen8 : Udp.headerLen + (octs d.val).length = length.val := by
    simp only [List.length_map, Udp.headerLen]; show 8 + d.length = _; omega
  have hck : Wire.internetChecksum
      (UdpDatagram.pseudoBytes net length.val ++ Wire.beBytes 2 src.val ++
        Wire.beBytes 2 dst.val ++ Wire.beBytes 2 length.val ++ [0#u8, 0#u8] ++ d.val) =
      Udp.computedChecksum A (Udp.layout ⟨src.val, dst.val, octs d.val⟩ 0) := by
    unfold Udp.computedChecksum
    rw [UdpDatagram.toWire_append, UdpDatagram.pseudoBytes_spec net A ha, Udp.layout, hlen8]
    have hlay : Udp.beBytes 2 src.val ++ Udp.beBytes 2 dst.val ++
        Udp.beBytes 2 length.val ++ Udp.beBytes 2 0 ++ octs d.val =
        octs (Wire.beBytes 2 src.val ++ Wire.beBytes 2 dst.val ++
          Wire.beBytes 2 length.val ++ Wire.beBytes 2 0 ++ d.val) := by
      simp only [List.map_append, UdpDatagram.octs_be2]
    rw [hlay, UdpDatagram.zeroField_octs, List.length_map]
    have hll : (Wire.beBytes 2 src.val ++ Wire.beBytes 2 dst.val ++
        Wire.beBytes 2 length.val ++ Wire.beBytes 2 0 ++ d.val).length = length.val := by
      simp only [List.length_append, Wire.beBytes, List.length_cons, List.length_nil]
      show 2 + 2 + 2 + 2 + d.length = _; omega
    have htake : (Wire.beBytes 2 src.val ++ Wire.beBytes 2 dst.val ++
        Wire.beBytes 2 length.val ++ Wire.beBytes 2 0 ++ d.val).take 6 =
        Wire.beBytes 2 src.val ++ Wire.beBytes 2 dst.val ++ Wire.beBytes 2 length.val := by
      simp [Wire.beBytes]
    have hdrop' : (Wire.beBytes 2 src.val ++ Wire.beBytes 2 dst.val ++
        Wire.beBytes 2 length.val ++ Wire.beBytes 2 0 ++ d.val).drop 8 = d.val := by
      simp [Wire.beBytes]
    rw [hll, htake, hdrop']
    simp only [List.append_assoc]
  have hout_lay : octs out2.val = Udp.layout ⟨src.val, dst.val, octs d.val⟩
      (Udp.transmittedChecksum (Udp.computedChecksum A
        (Udp.layout ⟨src.val, dst.val, octs d.val⟩ 0))) := by
    rw [hout2, Udp.layout, hlen8, hck]
    simp only [List.map_append, UdpDatagram.octs_be2, List.append_assoc]
  have henc : Udp.Encodes { addrs := A } ⟨src.val, dst.val, octs d.val⟩ (octs out2.val) := by
    refine UdpClause.encodes_iff.mpr ⟨Udp.transmittedChecksum (Udp.computedChecksum A
        (Udp.layout ⟨src.val, dst.val, octs d.val⟩ 0)),
      { src_port := ?_, dst_port := ?_, length := by rw [hlen8]; exact hmax, octets := hout_lay,
        checksum := Or.inl ?_ }⟩
    · have := src.hBounds; simp only [UScalarTy.numBits] at this; omega
    · have := dst.hBounds; simp only [UScalarTy.numBits] at this; omega
    · rw [checksumAddrs_eq]
  exact ⟨{ sum0 := sum0, sum1 := sum1, s2 := s2, s3 := s3, out2 := out2, imb := imb, cnt := cnt }, {
    begin_ok := hbegin, tail_ok := hs2, copy_ok := hcopy, seal_ok := hseal,
    octets := hout_lay, encodes := henc }⟩

theorem toAddress_v4_not_zero (u : Std.Array U8 4#usize) (h : core.num.U32.from_be_bytes u ≠ 0#u32) :
    (toAddress (.V4 u)).zero = false := by
  cases hz : (toAddress (.V4 u)).zero
  · rfl
  · exfalso
    apply h
    apply UScalar.eq_of_val_eq
    rw [CodecMeaning.u32_from_be_bytes]
    have hall : ∀ b ∈ u.val, b = 0#u8 := by
      intro b hb
      have hmem : (⟨b.bv⟩ : UInt8) ∈ octs u.val := List.mem_map.2 ⟨b, hb, rfl⟩
      simp only [toAddress, Udp.Host.Address.zero, Udp.Host.Address.octets, List.all_eq_true,
        beq_iff_eq] at hz
      have h0 := hz _ hmem
      apply UScalar.eq_of_val_eq
      simpa [UInt8.toNat] using h0
    have hlist : u.val = List.replicate 4 0#u8 := List.eq_replicate_iff.2 ⟨u.property, hall⟩
    rw [hlist]; decide

theorem toAddress_v6_not_zero (u : Std.Array U8 16#usize)
    (h : core.num.U128.from_be_bytes u ≠ 0#u128) : (toAddress (.V6 u)).zero = false := by
  cases hz : (toAddress (.V6 u)).zero
  · rfl
  · exfalso
    apply h
    apply UScalar.eq_of_val_eq
    rw [CodecMeaning.u128_from_be_bytes]
    have hall : ∀ b ∈ u.val, b = 0#u8 := by
      intro b hb
      have hmem : (⟨b.bv⟩ : UInt8) ∈ octs u.val := List.mem_map.2 ⟨b, hb, rfl⟩
      simp only [toAddress, Udp.Host.Address.zero, Udp.Host.Address.octets, List.all_eq_true,
        beq_iff_eq] at hz
      have h0 := hz _ hmem
      apply UScalar.eq_of_val_eq
      simpa [UInt8.toNat] using h0
    have hlist : u.val = List.replicate 16 0#u8 := List.eq_replicate_iff.2 ⟨u.property, hall⟩
    rw [hlist]; decide

/-- What a source `x` among the host's other addresses (`OtherAddr`) is:
`l` itself, of the remote's family, one of the host's nonzero addresses, not
a group address and not the unspecified address. -/
structure OtherFacts (l r : fictionet_core.addresses.Address) (ad : memory.Addresses)
    (x : fictionet_core.addresses.Address) : Prop where
  /-- The source is `l`. -/
  eq : x = l
  /-- It is of the remote's family. -/
  same_ip : ∃ A, SameIp x r A
  /-- It is one of the host's addresses, nonzero. -/
  held : match (generalizing := false) x with
    | .V4 u => core.num.U32.from_be_bytes u ≠ 0#u32 ∧ core.num.U32.from_be_bytes u ∈ ad.v4.val
    | .V6 u => core.num.U128.from_be_bytes u ≠ 0#u128 ∧ core.num.U128.from_be_bytes u ∈ ad.v6.val
  /-- It is not a group address. -/
  not_group : (toAddress x).groupAddress = false
  /-- It is not the unspecified address. -/
  not_zero : (toAddress x).zero = false

/-- A source among the host's other addresses (`OtherAddr`), as `resolved`
gives it: itself, of the remote's family, nonzero, not a group address when
none of the host's addresses is one, and not an initialization send when the
host holds no IPv4 address of its own while the interface has none. -/
theorem other_facts (l r : fictionet_core.addresses.Address) (s4 : U32) (s6 : U128)
    (ad : memory.Addresses) (hoth : OtherAddr ad l r)
    (hg4 : ∀ x ∈ ad.v4.val, group4 x = ok false ∧ (s4 = 0#u32 → x = 0#u32))
    (hg6 : ∀ x ∈ ad.v6.val, group6 x = ok false)
    (x : fictionet_core.addresses.Address) (hx : resolved l s4 s6 = ok x) :
    OtherFacts l r ad x := by
  rcases l with u | u <;> rcases r with y | y <;> simp only [OtherAddr] at hoth
  · obtain ⟨hne, hmem⟩ := hoth
    unfold resolved at hx
    simp only [lift, bind_ok, hne, ↓reduceIte, Result.ok.injEq] at hx
    subst hx
    obtain ⟨hg, hz4⟩ := hg4 _ hmem
    refine {
      eq := rfl, same_ip := ⟨.v4 (octs u.val) (octs y.val) (by simp) (by simp), rfl, rfl⟩,
      held := ⟨hne, hmem⟩, not_group := ?_, not_zero := toAddress_v4_not_zero u hne }
    obtain ⟨g2, hg2, hg2v⟩ := group_spec (.V4 u)
    simp only [lift, bind_ok, hg, Result.ok.injEq] at hg2
    rw [← hg2v, ← hg2]
  · obtain ⟨hne, hmem⟩ := hoth
    unfold resolved at hx
    simp only [lift, bind_ok, hne, ↓reduceIte, Result.ok.injEq] at hx
    subst hx
    have hg := hg6 _ hmem
    refine {
      eq := rfl, same_ip := ⟨.v6 (octs u.val) (octs y.val) (by simp) (by simp), rfl, rfl⟩,
      held := ⟨hne, hmem⟩, not_group := ?_, not_zero := toAddress_v6_not_zero u hne }
    obtain ⟨g2, hg2, hg2v⟩ := group_spec (.V6 u)
    simp only [lift, bind_ok, hg, Result.ok.injEq] at hg2
    rw [← hg2v, ← hg2]

end UdpLayerRfc
