import Ipv4SendWalk
import Ipv4Write

/-! # The IPv4 header emitter refuses no encoding (RFC 791 3.1)

`Ipv4Encode.ipv4_header_encode` says what `ip::PutIpv4::new` builds: an
encoding (`Ipv4Encodes`). This file says when it builds one: for every
header whose options, fragment fields and data length are those of an
encoding (`ipv4_header_encode_complete`). The emitter takes the options as
octets in a backing slice, so the theorem names the octets of the encoding's
options area. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip

namespace Ipv4EncodeComplete

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

theorem byteAt_lt (b : Bytes) (i : Nat) : byteAt b i < 256 := Witness.byteAt_lt b i

/-- What the emitter needs, from an encoding whose options area its span
holds and whose data length and fragment fields it was given. -/
theorem accepts_of_encodes (h : ip.Ipv4) (backing : Slice U8) {d : Ipv4Datagram} {b : Bytes}
    (enc : Ipv4Encodes d b)
    (hs : h.options.start.val ≤ h.options.end.val)
    (he : h.options.end.val ≤ backing.val.length)
    (ho : (wire ((Wire.Span.mk h.options.start.val h.options.end.val).of backing.val)) =
      slice b 20 (v4HeaderLen b - 20))
    (hp : h.payload_length.val = v4TotalLength b - v4HeaderLen b)
    (hm : h.more_fragments = v4MF b)
    (hf : h.fragment_offset.val = v4FragmentOffset b) :
    Ipv4Encode.Accepts h backing := by
  have walk := Ipv4SendWalk.walk_of_encodes enc
  obtain ⟨valid, -, -, -, hmn⟩ := enc
  obtain ⟨l20, ihl5, hlt, tll, fe, -⟩ := Witness.meaning_parts hmn
  have trusted := Witness.valid_trusted valid
  have zero := Witness.padding_zero valid
  have hlen : ((Wire.Span.mk h.options.start.val h.options.end.val).of backing.val).length =
      v4HeaderLen b - 20 := by
    have := congrArg List.length ho
    rw [List.length_map] at this
    rw [this]
    simp only [slice, List.length_take, List.length_drop]
    omega
  have ihl16 : v4Ihl b < 16 := by unfold v4Ihl; omega
  have tl16 : v4TotalLength b < 65536 := by
    unfold v4TotalLength
    exact Witness.be16_lt b 2
  refine ⟨hs, he, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlen]; unfold v4HeaderLen; omega
  · rw [hlen]; unfold v4HeaderLen; omega
  · rw [hf]; unfold v4FragmentOffset; omega
  · intro mf
    rw [hp]
    apply Classical.byContradiction
    intro ne
    rw [hm] at mf
    exact valid .fragmentMisaligned ⟨trusted, hlt, mf, ne⟩
  · rw [hlen, hp]; unfold v4HeaderLen at *; omega
  · rw [ho]; exact fe
  · rw [ho]; exact zero
  · rw [ho]; exact walk

/-- RFC 791 3.1 and 3.2, RFC 1122 3.2.1.8, sending a header: `PutIpv4::new`
builds a header for every encoding (`Ipv4Encodes`) whose options area is the
octets its span holds, whose data is as long as the length it was given, and
whose More Fragments flag and Fragment Offset are the ones it was given. With
`Ipv4Encode.ipv4_header_encode`, the emitter builds exactly the encodings. -/
theorem ipv4_header_encode_complete (h : ip.Ipv4) (backing : Slice U8) :
    ip.PutIpv4.new h backing ⦃ r => ∀ (d : Ipv4Datagram) (b : Bytes), Ipv4Encodes d b →
      h.options.start.val ≤ h.options.end.val → h.options.end.val ≤ backing.val.length →
      (wire ((Wire.Span.mk h.options.start.val h.options.end.val).of backing.val)) =
        slice b 20 (v4HeaderLen b - 20) →
      h.payload_length.val = v4TotalLength b - v4HeaderLen b →
      h.more_fragments = v4MF b → h.fragment_offset.val = v4FragmentOffset b →
      ∃ put, r = .Ok put ⦄ := by
  apply WP.spec_mono (Ipv4Encode.new_spec h backing)
  intro r hr d b enc hs he ho hp hm hf
  exact hr.2 (accepts_of_encodes h backing enc hs he ho hp hm hf)

#print axioms ipv4_header_encode_complete

/-! ## An encoder of datagrams

`Ipv4EncoderContract` is stated for an encoder of datagrams. `PutIpv4::new`
takes a datagram's options as octets, so the encoder below hands it the
octets of the options area that RFC 791 3.1 gives a datagram's options: an
area as long as the IHL leaves, framed with zero padding, whose options are
the datagram's (`AreaFor`). Every other field it hands on as it is. An area
is fixed by the options (`Witness.area_unique`), so the choice is no choice.
A datagram with the reserved flag set, or whose IHL or Total Length do not
match its options and data, has no area and is refused. -/

/-- The octets of the options area of `d`. -/
def AreaFor (d : Ipv4Datagram) (a : Bytes) : Prop :=
  a.length ≤ 40 ∧ d.header.reservedFlag = false ∧
  d.header.ihl.toNat * 4 = 20 + a.length ∧
  d.header.totalLength.toNat = 20 + a.length + d.payload.length ∧
  (frameIpv4Options 20 a).error = none ∧
  (∀ k, k < (frameIpv4Options 20 a).padding.length →
    byteAt (frameIpv4Options 20 a).padding k = 0) ∧
  (interpretAll (frameIpv4Options 20 a).items true).map (List.map Prod.snd) =
    .ok d.header.options

/-- The header `PutIpv4::new` is given for `d` with options area `a`. -/
def hdr (d : Ipv4Datagram) (a : Bytes) : ip.Ipv4 :=
  { traffic_class := UScalar.mk d.header.tos
    payload_length := UScalar.mk (BitVec.ofNat 16 d.payload.length)
    identification := UScalar.mk d.header.identification
    dont_fragment := d.header.df
    more_fragments := d.header.mf
    fragment_offset := UScalar.mk (d.header.fragmentOffset.setWidth 16)
    ttl := UScalar.mk d.header.ttl
    protocol := UScalar.mk d.header.protocol
    source := Std.Array.make 4#usize (Wire.beBytes 4 d.header.src.toNat) (by simp)
    destination := Std.Array.make 4#usize (Wire.beBytes 4 d.header.dst.toNat) (by simp)
    options := { start := 0#usize, «end» := UScalar.mk (BitVec.ofNat _ a.length) } }

theorem area_len {d : Ipv4Datagram} {a : Bytes} (h : AreaFor d a) :
    (toWire a).length ≤ Usize.max := by
  have := h.1
  simp only [toWire, List.length_map]
  scalar_tac

open Classical in
/-- The encoder: `PutIpv4::new` on the fields of `d` and the octets of its
options area, then the data. -/
noncomputable def runEncode (d : Ipv4Datagram) : Result (Option Bytes) :=
  if hd : ∃ a : Bytes, AreaFor d a then do
    let r ← ip.PutIpv4.new (hdr d (Classical.choose hd))
      (Slice.from (toWire (Classical.choose hd)) (area_len (Classical.choose_spec hd)))
    match r with
    | .Ok put => ok (some ((wire (put.bytes.val.take put.length.val)) ++ d.payload))
    | .Err _ => ok none
  else ok none

theorem wire_toWire (a : Bytes) : (wire (toWire a)) = a := by
  simp [toWire, Function.comp_def]

theorem usize_val (n : Nat) (h : n ≤ 40) :
    (UScalar.mk (BitVec.ofNat UScalarTy.Usize.numBits n) : Usize).val = n := by
  show (BitVec.ofNat _ n).toNat = n
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  rcases System.Platform.numBits_eq with e | e <;>
    simp only [UScalarTy.Usize_numBits_eq, e] <;> omega

/-- Two areas of the same datagram are the same octets. -/
theorem area_eq {d : Ipv4Datagram} {a a' : Bytes} (h : AreaFor d a) (h' : AreaFor d a') :
    a = a' := by
  obtain ⟨-, -, i1, -, e1, z1, m1⟩ := h
  obtain ⟨-, -, i2, -, e2, z2, m2⟩ := h'
  cases r1 : interpretAll (frameIpv4Options 20 a).items true with
  | error e => rw [r1] at m1; cases m1
  | ok o1 =>
    cases r2 : interpretAll (frameIpv4Options 20 a').items true with
    | error e => rw [r2] at m2; cases m2
    | ok o2 =>
      rw [r1] at m1
      rw [r2] at m2
      simp only [Except.map, Except.ok.injEq] at m1 m2
      exact Witness.area_unique (by omega) e1 e2 r1 r2 (by rw [m1, m2]) z1 z2

/-- The options area of an encoding of `d` (up to the checksum) is an area
of `d`. -/
theorem area_of_encodes {d d' : Ipv4Datagram} {b : Bytes} (enc : Ipv4Encodes d' b)
    (same : d' = { d with header := { d.header with checksum := d'.header.checksum } }) :
    AreaFor d (slice b 20 (v4HeaderLen b - 20)) := by
  obtain ⟨valid, -, -, -, hm⟩ := enc
  obtain ⟨l20, ihl5, hlt, tll, fe, opts, iok, hd'⟩ := Witness.meaning_parts hm
  have trusted := Witness.valid_trusted valid
  rw [hd'] at same
  obtain ⟨d0, p0⟩ := d
  obtain ⟨ihl, tos, tl, ident, rf, df, mf, fo, ttl, pr, ck, src, dst, os⟩ := d0
  simp only [Ipv4Datagram.mk.injEq, Ipv4Header.mk.injEq] at same
  obtain ⟨⟨eihl, -, etl, -, erf, -, -, -, -, -, -, -, -, eos⟩, epay⟩ := same
  have ihl16 : v4Ihl b < 16 := by unfold v4Ihl; omega
  have tl16 : v4TotalLength b < 65536 := by unfold v4TotalLength; exact Witness.be16_lt b 2
  have slen : (slice b 20 (v4HeaderLen b - 20)).length = v4HeaderLen b - 20 := by
    simp only [slice, List.length_take, List.length_drop]; unfold v4HeaderLen at *; omega
  refine ⟨?_, ?_, ?_, ?_, fe, Witness.padding_zero valid, ?_⟩
  · rw [slen]; unfold v4HeaderLen; omega
  · show rf = false
    rw [← erf]
    cases hr : v4ReservedFlag b
    · rfl
    · exact absurd ⟨trusted, hr⟩ (valid .reservedFlag)
  · show ihl.toNat * 4 = _
    rw [← eihl, BitVec.toNat_ofNat, slen]; unfold v4HeaderLen at *; omega
  · show tl.toNat = _ + p0.length
    rw [← etl, ← epay, BitVec.toNat_ofNat, slen]
    simp only [slice, List.length_take, List.length_drop]
    unfold v4HeaderLen at *
    omega
  · rw [iok]
    show Except.ok (opts.map Prod.snd) = Except.ok os
    rw [eos]

/-- The encoder on a datagram with an options area. -/
theorem run_body (d : Ipv4Datagram) (a : Bytes) (ha : AreaFor d a)
    (hl : (toWire a).length ≤ Usize.max) :
    (do
      let r ← ip.PutIpv4.new (hdr d a) (Slice.from (toWire a) hl)
      match r with
      | .Ok put => ok (some ((wire (put.bytes.val.take put.length.val)) ++ d.payload))
      | .Err _ => ok none) ⦃ res =>
      (∀ b, res = some b → ∃ d', Ipv4Encodes d' b ∧
        d' = { d with header := { d.header with checksum := d'.header.checksum } }) ∧
      ((∃ b d', Ipv4Encodes d' b ∧
        d' = { d with header := { d.header with checksum := d'.header.checksum } }) →
        ∃ b, res = some b) ⦄ := by
  · obtain ⟨alen, rf, hihl, htl, fe, fp, hint⟩ := ha
    have hav : (UScalar.mk (BitVec.ofNat UScalarTy.Usize.numBits a.length) : Usize).val =
        a.length := usize_val _ alen
    have hO : (Wire.Span.mk (hdr d a).options.start.val (hdr d a).options.end.val).of
        (Slice.from (toWire a) hl).val = toWire a := by
      simp only [hdr, Slice.from_val, Wire.Span.of, Wire.Span.len]
      rw [hav]
      simp [toWire]
    apply WP.spec_bind (Ipv4Encode.new_spec _ _)
    intro r hr
    obtain ⟨built, acc⟩ := hr
    cases r with
    | Err e =>
      dsimp only
      rw [WP.spec_ok]
      refine ⟨fun b hb => (by cases hb), fun ⟨b, d', enc, same⟩ => ?_⟩
      exfalso
      have harea := area_of_encodes enc same
      have aeq := area_eq ⟨alen, rf, hihl, htl, fe, fp, hint⟩ harea
      have hm := enc.2.2.2.2
      obtain ⟨-, -, hlt, tll, -, opts, -, hd'⟩ := Witness.meaning_parts hm
      rw [hd'] at same
      obtain ⟨d0, p0⟩ := d
      simp only [Ipv4Datagram.mk.injEq, Ipv4Header.mk.injEq] at same
      obtain ⟨⟨-, -, -, -, -, -, emf, efo, -, -, -, -, -, -⟩, epay⟩ := same
      obtain ⟨put, hp⟩ := acc (accepts_of_encodes _ _ enc (by simp [hdr])
        (by simp [hdr, toWire]; exact le_of_eq hav) (by rw [hO, wire_toWire, aeq])
        (by
          simp only [hdr]
          show (BitVec.ofNat 16 p0.length).toNat = _
          rw [BitVec.toNat_ofNat, ← epay]
          simp only [slice, List.length_take, List.length_drop]
          have := Witness.be16_lt b 2
          unfold v4TotalLength at *
          omega)
        (by simp only [hdr]; rw [← emf])
        (by
          simp only [hdr]
          show (BitVec.setWidth 16 d0.fragmentOffset).toNat = _
          rw [BitVec.toNat_setWidth, ← efo, BitVec.toNat_ofNat]
          unfold v4FragmentOffset
          omega))
      cases hp
    | Ok put =>
      dsimp only
      rw [WP.spec_ok]
      refine ⟨fun b hb => ?_, fun _ => ⟨_, rfl⟩⟩
      simp only [Option.some.injEq] at hb
      subst hb
      obtain ⟨z0, z2, z3, z4, z5, z6, z7, c0, c1, O, hOv, hat, hlen, hbytes, hOl, hO4, h0, h2, h4,
        h6, hfrag, hmf, hc, fe', fp', hw⟩ := built put rfl
      rw [hO] at hOv
      subst hOv
      have plen : (hdr d a).payload_length.val = d.payload.length := by
        simp only [hdr]
        show (BitVec.ofNat 16 d.payload.length).toNat = _
        rw [BitVec.toNat_ofNat]
        have := d.header.totalLength.isLt
        omega
      have hs : (hdr d a).source.val.length = 4 := by simp
      have hdd : (hdr d a).destination.val.length = 4 := by simp
      obtain ⟨d0, enc0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, eihl, etl, eopts⟩ :=
        Ipv4Encode.encodes_of z0 (hdr d a).traffic_class z2 z3 z4 z5 z6 z7 (hdr d a).ttl
          (hdr d a).protocol c0 c1 (hdr d a).source.val (hdr d a).destination.val (toWire a)
          d.payload (hdr d a).dont_fragment (hdr d a).more_fragments (hdr d a).fragment_offset.val
          hs hdd hOl hO4 h0 (by rw [h2, plen]) h6 hfrag (fun m => by rw [← plen]; exact hmf m) hc
          fe' fp' hw
      rw [hbytes]
      refine ⟨d0, enc0, ?_⟩
      rw [wire_toWire] at eopts
      simp only [toWire, List.length_map] at eihl etl
      obtain ⟨dh, dp⟩ := d
      obtain ⟨ihl, tos, tl, ident, rsv, df, mf, fo, ttl, pr, ck, src, dst, os⟩ := dh
      obtain ⟨⟨ihl', tos', tl', ident', rsv', df', mf', fo', ttl', pr', ck', src', dst', os'⟩, dp'⟩ := d0
      simp only [hdr] at e1 e2 e4 e5 e6 e7 e8 e9 e10 h4
      simp only at rf hihl htl hint e3 e11 eihl etl eopts
      simp only [Ipv4Datagram.mk.injEq, Ipv4Header.mk.injEq]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, e4, e5, ?_, ?_, ?_, trivial, ?_, ?_, ?_⟩, e11⟩
      · apply BitVec.eq_of_toNat_eq; omega
      · apply BitVec.eq_of_toNat_eq; exact e1
      · apply BitVec.eq_of_toNat_eq; omega
      · apply BitVec.eq_of_toNat_eq; rw [e2, h4]; rfl
      · rw [e3, rf]
      · apply BitVec.eq_of_toNat_eq
        rw [e6]
        show (BitVec.setWidth 16 fo).toNat = _
        rw [BitVec.toNat_setWidth]
        have := fo.isLt
        omega
      · apply BitVec.eq_of_toNat_eq; exact e7
      · apply BitVec.eq_of_toNat_eq; exact e8
      · apply BitVec.eq_of_toNat_eq
        rw [e9]
        exact Ipv4Write.ip_beNat4 _ _ (by simp) src.isLt
      · apply BitVec.eq_of_toNat_eq
        rw [e10]
        exact Ipv4Write.ip_beNat4 _ _ (by simp) dst.isLt
      · rw [hint] at eopts
        simp only [Except.ok.injEq] at eopts
        exact eopts.symm

/-- What the encoder answers: an encoding of the datagram it was given (up to
the checksum, which it computes), and an answer for every datagram that has
one. -/
theorem run_spec (d : Ipv4Datagram) :
    runEncode d ⦃ res =>
      (∀ b, res = some b → ∃ d', Ipv4Encodes d' b ∧
        d' = { d with header := { d.header with checksum := d'.header.checksum } }) ∧
      ((∃ b d', Ipv4Encodes d' b ∧
        d' = { d with header := { d.header with checksum := d'.header.checksum } }) →
        ∃ b, res = some b) ⦄ := by
  unfold runEncode
  split
  · rename_i hd
    exact run_body d _ (Classical.choose_spec hd) _
  · rename_i hd
    rw [WP.spec_ok]
    refine ⟨fun b hb => (by cases hb), fun ⟨b, d', enc, same⟩ => ?_⟩
    exact absurd ⟨_, area_of_encodes enc same⟩ hd

open Classical in
/-- RFC 791 3.1 and 3.2, RFC 1122 3.2.1.8, sending a datagram: the encoder
that hands `PutIpv4::new` the fields of a datagram and the octets of its
options area, and follows the header it builds with the data, meets
`Ipv4EncoderContract`: every answer is an encoding of the datagram it was
given, the checksum computed (`Ipv4Encodes`), and every datagram that has an
encoding gets an answer. -/
theorem ipv4_encoder_contract :
    ∃ encode : Ipv4Datagram → Option Bytes, Ipv4EncoderContract encode ∧
      ∀ d : Ipv4Datagram,
        (if hd : ∃ a : Bytes, a.length ≤ 40 ∧ d.header.reservedFlag = false ∧
              d.header.ihl.toNat * 4 = 20 + a.length ∧
              d.header.totalLength.toNat = 20 + a.length + d.payload.length ∧
              (frameIpv4Options 20 a).error = none ∧
              (∀ k, k < (frameIpv4Options 20 a).padding.length →
                byteAt (frameIpv4Options 20 a).padding k = 0) ∧
              (interpretAll (frameIpv4Options 20 a).items true).map (List.map Prod.snd) =
                .ok d.header.options then do
            let r ← ip.PutIpv4.new
              { traffic_class := UScalar.mk d.header.tos
                payload_length := UScalar.mk (BitVec.ofNat 16 d.payload.length)
                identification := UScalar.mk d.header.identification
                dont_fragment := d.header.df
                more_fragments := d.header.mf
                fragment_offset := UScalar.mk (d.header.fragmentOffset.setWidth 16)
                ttl := UScalar.mk d.header.ttl
                protocol := UScalar.mk d.header.protocol
                source := Std.Array.make 4#usize (Wire.beBytes 4 d.header.src.toNat) (by simp)
                destination := Std.Array.make 4#usize (Wire.beBytes 4 d.header.dst.toNat) (by simp)
                options := ⟨0#usize, UScalar.mk (BitVec.ofNat _ (Classical.choose hd).length)⟩ }
              (Slice.from (toWire (Classical.choose hd)) (by
                have := (Classical.choose_spec hd).1
                simp only [toWire, List.length_map]
                scalar_tac))
            match r with
            | .Ok put => ok (some ((wire (put.bytes.val.take put.length.val)) ++ d.payload))
            | .Err _ => ok none
          else ok none) ⦃ res => res = encode d ⦄ := by
  have hex : ∀ d, ∃ res, runEncode d = ok res ∧
      (∀ b, res = some b → ∃ d', Ipv4Encodes d' b ∧
        d' = { d with header := { d.header with checksum := d'.header.checksum } }) ∧
      ((∃ b d', Ipv4Encodes d' b ∧
        d' = { d with header := { d.header with checksum := d'.header.checksum } }) →
        ∃ b, res = some b) :=
    fun d => Library.ok_of_spec (run_spec d)
  refine ⟨fun d => Classical.choose (hex d), ⟨fun d b hb => ?_, fun d h => ?_⟩, fun d => ?_⟩
  · exact (Classical.choose_spec (hex d)).2.1 b hb
  · exact (Classical.choose_spec (hex d)).2.2 h
  · have hr : runEncode d = ok (Classical.choose (hex d)) := (Classical.choose_spec (hex d)).1
    change runEncode d ⦃ res => res = Classical.choose (hex d) ⦄
    have key : ∀ m : Result (Option Bytes), m = ok (Classical.choose (hex d)) →
        m ⦃ res => res = Classical.choose (hex d) ⦄ := by
      intro m hm
      subst hm
      rw [WP.spec_ok]
    exact key _ hr

#print axioms ipv4_encoder_contract

end Ipv4EncodeComplete
