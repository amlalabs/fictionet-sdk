import QuicProofs.Lemmas.PacketSplit

/-! # The first octet and the packet number offset of a packet read

* `packet_bits_rfc`: `Packet::read` reads a short header packet exactly
  when the Header Form bit is clear (`QuicSpec.IsLong`, RFC 9000 17.2 and
  17.3.1), and every packet of version 1 or 2 it reads, short or long, has
  the Fixed Bit set (`QuicSpec.FixedBit`, 17.2 and 17.3.1: "Packets
  containing a zero value for this bit are not valid packets in this
  version and MUST be discarded"). A Version Negotiation packet and a
  packet of a version it does not know are read whatever their Fixed Bit
  (17.2.1, RFC 8999 5.1).
* `packet_pn_rfc`: in every packet with a packet number `Packet::read`
  reads, the Packet Number field starts where RFC 9001 5.4.2 says it does
  (`QuicSpec.PnOffsetOf`), holds the truncated packet number it gives in
  the width it gives, and the payload it gives follows it.

A translated octet is the spec octet with the same bits (`octs`); the octets
of a span `sp` of the input are `span bytes sp`. Both are notations and leave
no constant behind. -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result fictionet_proto_quic QuicReaderFacts QuicFrameFacts
  QuicPacketFacts QuicPacketSplit

namespace QuicPacketBits

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

set_option quotPrecheck false in
local notation:max "octs " l:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) l

set_option quotPrecheck false in
local notation:max "span " bs:max sp:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8))
  (List.take (UScalar.val (fictionet_codec.parse.Span.«end» sp) -
      UScalar.val (fictionet_codec.parse.Span.start sp))
    (List.drop (UScalar.val (fictionet_codec.parse.Span.start sp)) (Slice.val bs)))

/-- The fields of a long header packet with a packet number, at the front of
any datagram it starts: the Header Form and Fixed Bit are set, and the Packet
Number field is at the offset of RFC 9001 5.4.2, followed by the payload. -/
theorem long_pn {v : QuicSpec.Version} {t : QuicSpec.LongType} {r : Nat}
    {dcid scid ts : QuicSpec.Bytes} {pnLen pn : Nat} {payload img : QuicSpec.Bytes} {pnOff : Nat}
    (h : QuicSpec.LongPnImage v t r dcid scid ts pnLen pn payload img pnOff)
    (ht : t ≠ .retry)
    (hts : if t = .initial then ∃ tl tlen token, QuicSpec.VarintEnc tlen tl ∧ token.length = tlen ∧
        ts = tl ++ token else ts = [])
    (cidLen : Nat) (more : QuicSpec.Bytes) :
    QuicSpec.IsLong (img ++ more) ∧ QuicSpec.FixedBit (img ++ more) ∧
      QuicSpec.PnOffsetOf cidLen (img ++ more) pnOff ∧
      ((img ++ more).drop pnOff).take pnLen = QuicSpec.beBytes pnLen pn ∧
      (img ++ more).drop (pnOff + pnLen) = payload ++ more := by
  obtain ⟨hr, hp1, hp4, hpn, hd, hs, hpl, lenEnc, henc, hoff, himg⟩ := h
  have hb0 := pn_byte0 v t r pnLen hr hp1 hp4
  have hbl := bits_lt v t
  generalize hB0 : UInt8.ofNat (0xC0 + 16 * t.bits v + 4 * r + (pnLen - 1)) = b0 at himg hb0 hoff
  have hbs : img ++ more = [b0] ++ QuicSpec.beBytes 4 v.wire ++ ([UInt8.ofNat dcid.length] ++ dcid ++
      [UInt8.ofNat scid.length] ++ scid ++ (ts ++ (lenEnc ++ (QuicSpec.beBytes pnLen pn ++
        payload ++ more)))) := by
    rw [himg]; simp [List.append_assoc]
  have hlv : QuicSpec.longVersion (img ++ more) = v.wire := by
    rw [hbs, longVersion_app _ _ (wire_lt v)]
  have hpre : QuicSpec.LongPrefix (img ++ more) v.wire dcid scid
      (ts ++ (lenEnc ++ (QuicSpec.beBytes pnLen pn ++ payload ++ more))) :=
    ⟨b0, by rw [hbs]; simp [List.append_assoc], by omega, by omega, wire_lt v⟩
  have hbyte : QuicSpec.byte0 (img ++ more) = 0xC0 + 16 * t.bits v + 4 * r + (pnLen - 1) := by
    rw [hbs, List.append_assoc, byte0_app, hb0]
  have hlong : QuicSpec.IsLong (img ++ more) := by
    unfold QuicSpec.IsLong; rw [hbyte]; omega
  have hfix : QuicSpec.FixedBit (img ++ more) := by
    unfold QuicSpec.FixedBit; rw [hbyte]; omega
  have hbits : QuicSpec.byte0 (img ++ more) / 16 % 4 = t.bits v := by rw [hbyte]; omega
  have hhdr : img ++ more = ([b0] ++ QuicSpec.beBytes 4 v.wire ++ [UInt8.ofNat dcid.length] ++
      dcid ++ [UInt8.ofNat scid.length] ++ scid ++ ts ++ lenEnc) ++
      (QuicSpec.beBytes pnLen pn ++ (payload ++ more)) := by
    rw [himg]; simp [List.append_assoc]
  have hdrop : (img ++ more).drop pnOff = QuicSpec.beBytes pnLen pn ++ (payload ++ more) := by
    rw [hhdr, hoff, List.drop_left' rfl]
  refine ⟨hlong, hfix, Or.inr ?_, ?_, ?_⟩
  · refine ⟨v, dcid, scid, ts ++ (lenEnc ++ (QuicSpec.beBytes pnLen pn ++ payload ++ more)), ts,
      lenEnc, pnLen + payload.length, QuicSpec.beBytes pnLen pn ++ payload ++ more, hlong,
      by rw [hlv, ofWire_wire], by rw [hbits, ofBits_bits]; exact ht, hpre,
      ?_, by simp [List.append_assoc], henc, ?_⟩
    · rw [hbits, ofBits_bits]
      split
      · rename_i hi
        simp only [hi, ↓reduceIte] at hts
        obtain ⟨tl, tlen, token, h1, h2, h3⟩ := hts
        exact ⟨tl, tlen, token, h1, h2, h3⟩
      · rename_i hi
        simp only [hi, ↓reduceIte] at hts
        exact hts
    · rw [hoff]
      simp only [QuicSpec.pnOffsetLong, List.length_append, List.length_singleton,
        beBytes_len]
      omega
  · rw [hdrop, List.take_left' (beBytes_len pnLen pn)]
  · rw [← List.drop_drop, hdrop, List.drop_left' (beBytes_len pnLen pn)]

/-- The first octet of a packet the reader takes whole: its Header Form and,
for the versions it knows, its Fixed Bit. -/
theorem fix_of_byte0 {bs : QuicSpec.Bytes} {b : Nat} (h : QuicSpec.byte0 bs = b) (hl : 192 ≤ b)
    (hh : b < 256) : QuicSpec.IsLong bs ∧ QuicSpec.FixedBit bs := by
  unfold QuicSpec.IsLong QuicSpec.FixedBit
  rw [h]
  omega

/-- RFC 9000 17.2 and 17.3.1: `Packet::read` reads a short header packet
exactly when the Header Form bit of the first octet is clear, and refuses
every short header packet, and every long header packet of version 1 or 2,
whose Fixed Bit is clear. -/
theorem packet_bits_rfc (bytes : Slice U8) (cidLen : Usize) :
    quic.Packet.read bytes cidLen ⦃ res =>
      match res with
      | .Ok (p, _) =>
          match p with
          | .Short .. => ¬ QuicSpec.IsLong (octs bytes.val) ∧ QuicSpec.FixedBit (octs bytes.val)
          | .VersionNegotiation .. | .OtherVersion .. => QuicSpec.IsLong (octs bytes.val)
          | _ => QuicSpec.IsLong (octs bytes.val) ∧ QuicSpec.FixedBit (octs bytes.val)
      | .Err _ => True ⦄ := by
  apply spec_mono (packet_took bytes cidLen)
  rintro res hres
  rcases res with ⟨p, n⟩ | e
  · obtain ⟨hle, hunb, hm⟩ := hres
    have hsplit : octs bytes.val = octs (bytes.val.take n.val) ++ octs (bytes.val.drop n.val) := by
      rw [← List.map_append, List.take_append_drop]
    have whole : Unbounded p → bytes.val.take n.val = bytes.val :=
      fun hu => List.take_of_length_le (by rw [hunb hu])
    cases p with
    | Short spin kp dcid number payload =>
      have ht := whole trivial
      obtain ⟨pnOff, hr, hp1, hp4, hpn, hdl, hd20, hpl, hoff, himg⟩ := hm
      rw [ht] at himg
      have hb0 : QuicSpec.byte0 (octs bytes.val) = 0x40 + 0x20 * spin.toNat + 8 * 0 +
          4 * kp.toNat + (number.len.val - 1) := by
        rw [himg, List.append_assoc, List.append_assoc, byte0_app, ofNat_toNat]
        cases spin <;> cases kp <;> (simp; try omega)
      unfold QuicSpec.IsLong QuicSpec.FixedBit
      rw [hb0]
      cases spin <;> cases kp <;> (simp; omega)
    | VersionNegotiation unused h versions =>
      have ht := whole trivial
      obtain ⟨hv0, vs, -, hu, hd255, hs255, -, -, himg⟩ := hm
      rw [ht] at himg
      have hb0 : QuicSpec.byte0 (octs bytes.val) = 0x80 + unused.val := by
        rw [himg]; simp only [List.append_assoc]; rw [byte0_app, ofNat_toNat _ (by omega)]
      show QuicSpec.IsLong (octs bytes.val)
      unfold QuicSpec.IsLong; rw [hb0]; omega
    | OtherVersion bits h data =>
      have ht := whole trivial
      obtain ⟨hv0, hk, hb, hb0, hp⟩ := hm
      rw [ht] at hb0
      show QuicSpec.IsLong (octs bytes.val)
      unfold QuicSpec.IsLong; rw [hb0]; omega
    | Retry unused h token tag =>
      have ht := whole trivial
      obtain ⟨v, hvw, hu, hd20, hs20, -, -, himg⟩ := hm
      rw [ht] at himg
      unfold QuicSpec.retryWithoutTag at himg
      have hbl := bits_lt v .retry
      have hb0 : QuicSpec.byte0 (octs bytes.val) = 0xC0 + 16 * QuicSpec.LongType.bits v .retry +
          unused.val := by
        rw [himg]; simp only [List.append_assoc]; rw [byte0_app, ofNat_toNat _ (by omega)]
      exact fix_of_byte0 hb0 (by omega) (by omega)
    | Initial h token l number payload =>
      obtain ⟨v, hvw, pnOff, tl, htl, hlp⟩ := hm
      have := long_pn hlp (by decide) (by simp only [↓reduceIte]; exact ⟨tl, _, _, htl, rfl, rfl⟩)
        cidLen.val (octs (bytes.val.drop n.val))
      rw [← hsplit] at this
      exact ⟨this.1, this.2.1⟩
    | ZeroRtt h l number payload =>
      obtain ⟨v, hvw, pnOff, hlp⟩ := hm
      have := long_pn hlp (by decide) (by simp) cidLen.val (octs (bytes.val.drop n.val))
      rw [← hsplit] at this
      exact ⟨this.1, this.2.1⟩
    | Handshake h l number payload =>
      obtain ⟨v, hvw, pnOff, hlp⟩ := hm
      have := long_pn hlp (by decide) (by simp) cidLen.val (octs (bytes.val.drop n.val))
      rw [← hsplit] at this
      exact ⟨this.1, this.2.1⟩
  · trivial

/-- RFC 9001 5.4.2 and RFC 9000 17: in every packet with a packet number that
`Packet::read` reads, the Packet Number field starts at the offset RFC 9001
5.4.2 gives (`1 + len(connection_id)` for a short header; after the Length
field for a long header), holds the truncated packet number `Packet::read`
gives, in the width it gives, and the payload it gives follows it. -/
theorem packet_pn_rfc (bytes : Slice U8) (cidLen : Usize) :
    quic.Packet.read bytes cidLen ⦃ res =>
      match res with
      | .Ok (p, _) =>
          match p with
          | .Initial _ _ _ number payload | .ZeroRtt _ _ number payload
          | .Handshake _ _ number payload | .Short _ _ _ number payload =>
              ∃ pnOff, QuicSpec.PnOffsetOf cidLen.val (octs bytes.val) pnOff ∧
                ((octs bytes.val).drop pnOff).take number.len.val =
                  QuicSpec.beBytes number.len.val number.value.val ∧
                ∃ more, (octs bytes.val).drop (pnOff + number.len.val) = span bytes payload ++ more
          | _ => True
      | .Err _ => True ⦄ := by
  apply spec_mono (packet_took bytes cidLen)
  rintro res hres
  rcases res with ⟨p, n⟩ | e
  · obtain ⟨hle, hunb, hm⟩ := hres
    have hsplit : octs bytes.val = octs (bytes.val.take n.val) ++ octs (bytes.val.drop n.val) := by
      rw [← List.map_append, List.take_append_drop]
    cases p with
    | Short spin kp dcid number payload =>
      have ht : bytes.val.take n.val = bytes.val := List.take_of_length_le (by rw [hunb trivial])
      obtain ⟨pnOff, hr, hp1, hp4, hpn, hdl, hd20, hpl, hoff, himg⟩ := hm
      rw [ht] at himg
      have hb0 : QuicSpec.byte0 (octs bytes.val) = 0x40 + 0x20 * spin.toNat + 8 * 0 +
          4 * kp.toNat + (number.len.val - 1) := by
        rw [himg, List.append_assoc, List.append_assoc, byte0_app, ofNat_toNat]
        cases spin <;> cases kp <;> (simp; try omega)
      have hnl : ¬ QuicSpec.IsLong (octs bytes.val) := by
        unfold QuicSpec.IsLong; rw [hb0]; cases spin <;> cases kp <;> (simp; try omega)
      generalize hD : octs (spanBytes bytes dcid) = d at himg hdl hoff
      have hdrop : (octs bytes.val).drop pnOff =
          QuicSpec.beBytes number.len.val number.value.val ++ octs (spanBytes bytes payload) := by
        rw [himg, hoff, List.append_assoc, List.append_assoc, List.singleton_append,
          ← List.drop_drop, List.drop_succ_cons,
          List.drop_zero, List.drop_left' rfl]
      refine ⟨pnOff, Or.inl ⟨hnl, by rw [hoff, hdl]⟩, ?_, [], ?_⟩
      · rw [hdrop, List.take_left' (beBytes_len _ _)]
      · rw [← List.drop_drop, hdrop, List.drop_left' (beBytes_len _ _), List.append_nil]
        rfl
    | Initial h token l number payload =>
      obtain ⟨v, hvw, pnOff, tl, htl, hlp⟩ := hm
      have := long_pn hlp (by decide) (by simp only [↓reduceIte]; exact ⟨tl, _, _, htl, rfl, rfl⟩)
        cidLen.val (octs (bytes.val.drop n.val))
      rw [← hsplit] at this
      exact ⟨pnOff, this.2.2.1, this.2.2.2.1, _, this.2.2.2.2⟩
    | ZeroRtt h l number payload =>
      obtain ⟨v, hvw, pnOff, hlp⟩ := hm
      have := long_pn hlp (by decide) (by simp) cidLen.val (octs (bytes.val.drop n.val))
      rw [← hsplit] at this
      exact ⟨pnOff, this.2.2.1, this.2.2.2.1, _, this.2.2.2.2⟩
    | Handshake h l number payload =>
      obtain ⟨v, hvw, pnOff, hlp⟩ := hm
      have := long_pn hlp (by decide) (by simp) cidLen.val (octs (bytes.val.drop n.val))
      rw [← hsplit] at this
      exact ⟨pnOff, this.2.2.1, this.2.2.2.1, _, this.2.2.2.2⟩
    | _ => trivial
  · trivial

/-- Neither version RFC 9000 and RFC 9369 define is reserved. -/
theorem not_reserved (v : QuicSpec.Version) : ¬ QuicSpec.ReservedVersion v.wire := by
  rintro ⟨-, h⟩
  have := h 0 (by decide)
  cases v <;> simp [QuicSpec.Version.wire] at this

theorem supported_wire (v : QuicSpec.Version) : QuicSpec.VersionSupported (fun _ => True) v.wire :=
  ⟨v, ofWire_wire v, trivial⟩

/-- RFC 9000 6, 15 and 17.2, RFC 9369 3: `Packet::read` reads a Version
Negotiation packet exactly for version 0, a packet of a defined version
(QUIC version 1 or 2, never a reserved one) as that version's packet, and
every other version as a packet of a version it does not know. -/
theorem packet_version_rfc (bytes : Slice U8) (cidLen : Usize) :
    quic.Packet.read bytes cidLen ⦃ res =>
      match res with
      | .Ok (p, _) =>
          match p with
          | .Short .. => True
          | .VersionNegotiation .. => QuicSpec.longVersion (octs bytes.val) = 0
          | .OtherVersion .. => QuicSpec.longVersion (octs bytes.val) ≠ 0 ∧
              ¬ QuicSpec.VersionSupported (fun _ => True) (QuicSpec.longVersion (octs bytes.val))
          | _ => QuicSpec.VersionSupported (fun _ => True) (QuicSpec.longVersion (octs bytes.val)) ∧
              ¬ QuicSpec.ReservedVersion (QuicSpec.longVersion (octs bytes.val))
      | .Err _ => True ⦄ := by
  apply spec_mono (packet_took bytes cidLen)
  rintro res hres
  rcases res with ⟨p, n⟩ | e
  · obtain ⟨hle, hunb, hm⟩ := hres
    have hsplit : octs bytes.val = octs (bytes.val.take n.val) ++ octs (bytes.val.drop n.val) := by
      rw [← List.map_append, List.take_append_drop]
    have whole : Unbounded p → bytes.val.take n.val = bytes.val :=
      fun hu => List.take_of_length_le (by rw [hunb hu])
    cases p with
    | Short spin kp dcid number payload => trivial
    | VersionNegotiation unused h versions =>
      have ht := whole trivial
      obtain ⟨hv0, vs, -, hu, hd255, hs255, -, -, himg⟩ := hm
      rw [ht] at himg
      have hpre : QuicSpec.LongPrefix (octs bytes.val) 0 (octs (spanBytes bytes h.dcid))
          (octs (spanBytes bytes h.scid)) (vs.flatMap (QuicSpec.beBytes 4)) :=
        ⟨UInt8.ofNat (0x80 + unused.val), by rw [himg], hd255, hs255, by decide⟩
      exact longVersion_of_prefix hpre
    | OtherVersion bits h data =>
      have ht := whole trivial
      obtain ⟨hv0, hk, hb, hb0, hp⟩ := hm
      rw [ht] at hp
      have hlv := longVersion_of_prefix hp
      refine ⟨by rw [hlv]; exact hv0, ?_⟩
      rintro ⟨v, hv, -⟩
      rw [hlv, ofWire_none _ (fun e => hk (Or.inl e)) (fun e => hk (Or.inr e))] at hv
      cases hv
    | Retry unused h token tag =>
      have ht := whole trivial
      obtain ⟨v, hvw, hu, hd20, hs20, -, -, himg⟩ := hm
      rw [ht] at himg
      unfold QuicSpec.retryWithoutTag at himg
      have hpre : QuicSpec.LongPrefix (octs bytes.val) v.wire (octs (spanBytes bytes h.dcid))
          (octs (spanBytes bytes h.scid)) (octs (spanBytes bytes token) ++
            octs (spanBytes bytes tag)) :=
        ⟨UInt8.ofNat (0xC0 + 16 * QuicSpec.LongType.bits v .retry + unused.val),
          by rw [himg]; simp only [List.append_assoc],
          le_trans hd20 (by norm_num), le_trans hs20 (by norm_num), wire_lt v⟩
      rw [longVersion_of_prefix hpre]
      exact ⟨supported_wire v, not_reserved v⟩
    | Initial h token l number payload =>
      obtain ⟨v, hvw, pnOff, tl, htl, hlp⟩ := hm
      obtain ⟨-, -, rest, hpre⟩ := first_of_long hlp (by decide)
        (by simp only [↓reduceIte]; exact ⟨tl, _, _, htl, rfl, rfl⟩) (octs (bytes.val.drop n.val))
      rw [← hsplit] at hpre
      rw [longVersion_of_prefix hpre]
      exact ⟨supported_wire v, not_reserved v⟩
    | ZeroRtt h l number payload =>
      obtain ⟨v, hvw, pnOff, hlp⟩ := hm
      obtain ⟨-, -, rest, hpre⟩ := first_of_long hlp (by decide) (by simp)
        (octs (bytes.val.drop n.val))
      rw [← hsplit] at hpre
      rw [longVersion_of_prefix hpre]
      exact ⟨supported_wire v, not_reserved v⟩
    | Handshake h l number payload =>
      obtain ⟨v, hvw, pnOff, hlp⟩ := hm
      obtain ⟨-, -, rest, hpre⟩ := first_of_long hlp (by decide) (by simp)
        (octs (bytes.val.drop n.val))
      rw [← hsplit] at hpre
      rw [longVersion_of_prefix hpre]
      exact ⟨supported_wire v, not_reserved v⟩
  · trivial

end QuicPacketBits
