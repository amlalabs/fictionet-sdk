import UdpHeader

/-! # The UDP header against RFC 768

The top theorems of `crates/protocols/udp`, each stated as the translated Rust
(`FictionetProtoUdp`) meeting the UDP spec (`rfc/udp`, `UdpProtoSpec`)
directly. The maps between translated values and the spec's are written
inside each statement through the two notations below, which leave no
constant behind: a translated octet is the spec octet with the same bits,
and a translated header is the spec header of its four big-endian numbers.

* `parse_rfc`: `Header::parse` is the spec's `decodeHeader` on every slice,
  refusals included, and the rest is everything after the eight octets.
* `parse_rejects_rfc`: each refusal of `parse` is a discard the receive rules
  allow (`RejectAllowed`) whatever the context, and an accepted header is
  never one the header rules would discard.
* `read_rfc`: `pz_read` of eight octets is the spec's `parseHeader`.
* `write_rfc`: `pz_write` writes the spec's `headerBytes`.
* `encode_rfc`: `Header::new` and `pz_write` write the header of the spec's
  `layout`: before the data, with Length header plus data.
* `validate_rfc`: `validate` passes exactly the headers the spec says can be
  written (`Header.Writable`).
* `round_trip_rfc`: a writable header written by `pz_write` and read back by
  `parse` is the same header, and the rest is what follows it. -/

open Aeneas Aeneas.Std Result fictionet_proto_udp

namespace UdpRfc

set_option quotPrecheck false in
/-- The spec's octets for translated octets: the same bits. -/
local notation:max "octs " l:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) l

set_option quotPrecheck false in
/-- The spec's header for a translated header: its four fields read big-endian. -/
local notation:max "spec " h:max =>
  Udp.Header.mk (core.num.U16.from_be_bytes (udp.Header.source h)).val
    (core.num.U16.from_be_bytes (udp.Header.destination h)).val
    (core.num.U16.from_be_bytes (udp.Header.length h)).val
    (core.num.U16.from_be_bytes (udp.Header.checksum h)).val

/-- `parse` is the spec's `decodeHeader` on every slice (RFC 768 Format and
Fields): `Short` is the spec's `truncatedHeader`, `Length` its
`lengthBelowMinimum`, and an accepted header is the spec's header of the
first eight octets, with the octets after them as the rest. -/
theorem parse_rfc (s : Slice U8) :
    ∃ r, udp.Header.parse s = ok r ∧
      match r with
      | .Ok (h, rest) => Udp.decodeHeader (octs s.val) = .ok (spec h) ∧
          rest.val = s.val.drop Udp.headerLen
      | .Err e => Udp.decodeHeader (octs s.val) = .error (match e with
          | .Short => .truncatedHeader
          | .Length => .lengthBelowMinimum) := by
  obtain ⟨p⟩ := UdpHeader.parse_out s
  refine ⟨p.res, p.call, ?_⟩
  rcases hres : p.res with ⟨h, rest⟩ | e
  · have hm := p.spec; rw [hres] at hm; exact hm
  · have hm := p.spec; rw [hres] at hm; cases e <;> exact hm

/-- Each refusal of `parse` is a discard the receive rules allow, in every
receive context, and a header `parse` accepts is one the header rules never
discard: it is present and its Length is at least eight (RFC 768 Format and
Fields). -/
theorem parse_rejects_rfc (s : Slice U8) (ctx : Udp.RecvCtx) :
    ∃ r, udp.Header.parse s = ok r ∧
      match r with
      | .Ok _ => ¬ Udp.RejectAllowed ctx (octs s.val) .truncatedHeader ∧
          ¬ Udp.RejectAllowed ctx (octs s.val) .lengthBelowMinimum
      | .Err e => Udp.RejectAllowed ctx (octs s.val) (match e with
          | .Short => .truncatedHeader
          | .Length => .lengthBelowMinimum) := by
  obtain ⟨p⟩ := UdpHeader.parse_out s
  refine ⟨p.res, p.call, ?_⟩
  rcases hres : p.res with ⟨h, rest⟩ | e
  · have hm := p.spec; rw [hres] at hm; dsimp only at hm
    obtain ⟨hp, hl⟩ := (Udp.decodeHeader_ok _ _).1 hm.1
    refine ⟨fun ht => ?_, fun ⟨h', hp', hl'⟩ => ?_⟩
    · have ht' : Udp.parseHeader (octs s.val) = none := ht
      rw [hp] at ht'
      cases ht'
    · rw [hp] at hp'
      cases hp'
      omega
  · have hm := p.spec; rw [hres] at hm; dsimp only at hm
    cases e <;> exact Udp.decodeHeader_rejects _ _ hm ctx

/-- A translated 16-bit field's number, from its two octets: the spec's `be16`. -/
theorem num_make (x y : U8) :
    (core.num.U16.from_be_bytes (Std.Array.make 2#usize [x, y])).val =
      Udp.be16 ⟨x.bv⟩ ⟨y.bv⟩ := by
  rw [UdpHeader.num_val]
  rfl

/-- `pz_read` of eight octets is the spec's `parseHeader` of them, whatever
follows (RFC 768 Format: four 16-bit fields, most significant octet first). -/
theorem read_rfc (a : Std.Array U8 8#usize) (rest : List U8) :
    ∃ h, udp.Header.pz_read a = ok h ∧
      Udp.parseHeader (octs (a.val ++ rest)) = some (spec h) := by
  refine ⟨_, udp.Header.pz_read_eq a, ?_⟩
  have hl : a.val.length = 8 := by simp
  rw [ProtoUdpEffect.header_ofBytes_source, ProtoUdpEffect.header_ofBytes_destination,
    ProtoUdpEffect.header_ofBytes_length, ProtoUdpEffect.header_ofBytes_checksum]
  generalize a.val = l at hl ⊢
  match l, hl with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
    simp only [List.cons_append, List.nil_append, List.map_cons, Udp.parseHeader, num_make]
    rfl
  | [], h | [_], h | [_, _], h | [_, _, _], h | [_, _, _, _], h | [_, _, _, _, _], h
  | [_, _, _, _, _, _], h | [_, _, _, _, _, _, _], h
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, h => simp at h

/-- `pz_write` writes the spec's `headerBytes` of every header (RFC 768
Format). -/
theorem write_rfc (h : udp.Header) :
    ∃ a, udp.Header.pz_write h = ok a ∧ octs a.val = Udp.headerBytes (spec h) :=
  UdpHeader.header_done.2 h

private structure NewBytes (src dst len c : Std.U16) where
  header : udp.Header
  bytes : Std.Array U8 8#usize
  new_ok : udp.Header.new src dst len c = ok header
  write_ok : udp.Header.pz_write header = ok bytes
  wire_eq : octs bytes.val = Udp.headerBytes ⟨src.val, dst.val, len.val, c.val⟩

/-- The header `Header::new` makes of four numbers, written by `pz_write`, is
the spec's `headerBytes` of those numbers. -/
private def new_bytes (src dst len c : Std.U16) : NewBytes src dst len c where
  header := ProtoUdpEffect.headerNewValue src dst len c
  bytes := udp.Header.toBytes (ProtoUdpEffect.headerNewValue src dst len c)
  new_ok := UdpHeader.new_eq src dst len c
  write_ok := udp.Header.pz_write_eq _
  wire_eq := by
    show List.map UdpHeader.oct _ = _
    simp only [udp.Header.toBytes_val, ProtoUdpEffect.header_bytes_eq, ProtoUdpEffect.headerNewValue,
      List.map_append, UdpHeader.field_bytes, Pz.be16_from_to, Udp.headerBytes, List.append_assoc]

/-- `Header::new` then `pz_write` writes the spec's datagram header (RFC 768
Format and Fields): the header of four numbers is `headerBytes` of them, and
with Length the header plus the data, the header followed by the data is the
spec's `layout` of the datagram with that Checksum field. -/
theorem encode_rfc (src dst len c : Std.U16) (data : List U8)
    (hl : len.val = Udp.headerLen + data.length) :
    ∃ h a, udp.Header.new src dst len c = ok h ∧ udp.Header.pz_write h = ok a ∧
      octs a.val = Udp.headerBytes ⟨src.val, dst.val, len.val, c.val⟩ ∧
      octs (a.val ++ data) = Udp.layout ⟨src.val, dst.val, octs data⟩ c.val := by
  let nb := new_bytes src dst len c
  have hpost : udp.Header.pz_write nb.header = ok nb.bytes ∧
      octs nb.bytes.val = Udp.headerBytes ⟨src.val, dst.val, len.val, c.val⟩ ∧
      octs (nb.bytes.val ++ data) = Udp.layout ⟨src.val, dst.val, octs data⟩ c.val :=
    ⟨nb.write_ok, nb.wire_eq, by
      rw [List.map_append, nb.wire_eq, Udp.layout_eq, List.length_map, ← hl]⟩
  exact ⟨nb.header, nb.bytes, nb.new_ok, hpost⟩

/-- `validate` passes exactly the headers the spec says can be written: each
field fits 16 bits and Length is at least eight (RFC 768 Format and Fields). -/
theorem validate_rfc (h : udp.Header) :
    ∃ r, udp.Header.validate h = ok r ∧ (r = .Ok () ↔ Udp.Header.Writable (spec h)) := by
  refine ⟨_, udp.Header.validate_eq h, ?_⟩
  rw [ProtoUdpEffect.header_check_eq]
  unfold Udp.Header.Writable Udp.headerLen
  by_cases hlt : core.num.U16.from_be_bytes h.length < 8#u16
  · have h8 : (core.num.U16.from_be_bytes h.length).val < 8 := by scalar_tac
    simp only [hlt, ↓reduceIte, reduceCtorEq, false_iff]
    intro hw
    have h8' := hw.2.2.1
    omega
  · have h8 : 8 ≤ (core.num.U16.from_be_bytes h.length).val := by scalar_tac
    simp only [hlt, ↓reduceIte, true_iff]
    have htail : 8 ≤ (core.num.U16.from_be_bytes h.length).val ∧
        (core.num.U16.from_be_bytes h.length).val < 65536 ∧
        (core.num.U16.from_be_bytes h.checksum).val < 65536 :=
      ⟨h8, by scalar_tac, by scalar_tac⟩
    exact ⟨by scalar_tac, by scalar_tac, htail⟩

/-- A field's octets, from its number. -/
theorem val_of_num (x : fictionet_pz.byteorder.U16) :
    x.val = Wire.beBytes 2 (core.num.U16.from_be_bytes x).val := by
  rw [UdpHeader.num_val]
  have := Wire.beBytes_beNat x.val
  have h2 : x.val.length = 2 := by simp
  rw [h2] at this
  exact this.symm

/-- Two translated headers with the same spec header are the same. -/
theorem spec_inj (h h' : udp.Header) (e : spec h = spec h') : h = h' := by
  have field : ∀ x y : fictionet_pz.byteorder.U16,
      (core.num.U16.from_be_bytes x).val = (core.num.U16.from_be_bytes y).val → x = y :=
    fun x y hxy => Std.Array.ext _ _ (by rw [val_of_num x, val_of_num y, hxy])
  obtain ⟨s, d, l, c⟩ := h
  obtain ⟨s', d', l', c'⟩ := h'
  obtain ⟨e1, e2, e3, e4⟩ := Udp.Header.mk.inj e
  rw [field s s' e1, field d d' e2, field l l' e3, field c c' e4]

/-- What `pz_write` writes, `parse` reads back (RFC 768 Format and Fields):
for a header the spec says can be written, a slice that starts with the
header's octets gives the same header, and the rest after them. -/
theorem round_trip_rfc (h : udp.Header) (hw : Udp.Header.Writable (spec h))
    (a : Std.Array U8 8#usize) (ha : udp.Header.pz_write h = ok a) (s : Slice U8)
    (hs : s.val.take Udp.headerLen = a.val) :
    ∃ rest, udp.Header.parse s = ok (.Ok (h, rest)) ∧ rest.val = s.val.drop Udp.headerLen := by
  have hwrite : octs a.val = Udp.headerBytes (spec h) := by
    obtain ⟨a', ha', hm⟩ := write_rfc h
    rw [ha, Result.ok.injEq] at ha'
    subst ha'
    exact hm
  have hsplit : octs s.val = Udp.headerBytes (spec h) ++ octs (s.val.drop Udp.headerLen) := by
    rw [← hwrite, ← hs, ← List.map_append, List.take_append_drop]
  have hd : Udp.decodeHeader (octs s.val) = .ok (spec h) := by
    rw [hsplit]
    exact Udp.decodeHeader_headerBytes _ hw _
  obtain ⟨p⟩ := UdpHeader.parse_out s
  rcases hres : p.res with ⟨h', rest⟩ | e
  · have hm := p.spec; rw [hres] at hm; dsimp only at hm
    obtain ⟨hd', hrest⟩ := hm
    rw [hd, Except.ok.injEq] at hd'
    obtain rfl := spec_inj h h' hd'
    exact ⟨rest, hres ▸ p.call, hrest⟩
  · have hm := p.spec; rw [hres] at hm; dsimp only at hm
    cases e <;> (rw [hd] at hm; cases hm)

end UdpRfc
