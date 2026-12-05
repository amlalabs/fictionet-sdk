import QuicProofs.Lemmas.PacketFacts

/-! # Splitting a datagram: the first packet

* `packet_split_rfc`: the octets `Packet::read` takes from the front of a
  datagram are the first packet of the datagram as RFC 9000 12.2 splits it
  (`QuicSpec.FirstPacket`: a long header packet with a Length field ends
  where its Length says, any other packet runs to the end of the
  datagram), and the connection ID it reads is the datagram's Destination
  Connection ID (`QuicSpec.WireDcid`, RFC 9000 5.2). A Version Negotiation
  packet read is the spec's reading of the datagram
  (`QuicSpec.VnDecode`, 17.2.1).

A translated octet is the spec octet with the same bits (`octs`); the octets
of a span `sp` of the input are `span bytes sp`. Both are notations and leave
no constant behind. -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result fictionet_proto_quic QuicReaderFacts QuicFrameFacts
  QuicPacketFacts

namespace QuicPacketSplit

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false

set_option quotPrecheck false in
local notation:max "octs " l:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) l

set_option quotPrecheck false in
local notation:max "span " bs:max sp:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8))
  (List.take (UScalar.val (fictionet_codec.parse.Span.«end» sp) -
      UScalar.val (fictionet_codec.parse.Span.start sp))
    (List.drop (UScalar.val (fictionet_codec.parse.Span.start sp)) (Slice.val bs)))

/-! ## The spec's header fields of laid-out packets -/

theorem byte0_app (b : UInt8) (l : QuicSpec.Bytes) : QuicSpec.byte0 ([b] ++ l) = b.toNat := rfl

theorem ofNat_toNat (n : Nat) (h : n < 256) : (UInt8.ofNat n).toNat = n := by
  rw [UInt8.toNat_ofNat']; omega

theorem toWire_beBytes (k n : Nat) : QuicSpec.toWire (QuicSpec.beBytes k n) = Wire.beBytes k n := by
  simp only [QuicSpec.toWire, QuicSpec.beBytes, List.map_map]
  exact List.map_id _

theorem beBytes_len (k n : Nat) : (QuicSpec.beBytes k n).length = k := by
  simp only [QuicSpec.beBytes, List.length_map]
  induction k with
  | zero => rfl
  | succ k ih => simp [Wire.beBytes, ih]

theorem longVersion_app (b0 : UInt8) (v : Nat) (hv : v < 2 ^ 32) (rest : QuicSpec.Bytes) :
    QuicSpec.longVersion ([b0] ++ QuicSpec.beBytes 4 v ++ rest) = v := by
  unfold QuicSpec.longVersion QuicSpec.beNat
  rw [List.append_assoc, List.singleton_append, List.drop_succ_cons, List.drop_zero,
    List.take_left' (beBytes_len 4 v), toWire_beBytes, Wire.beNat_beBytes]
  exact Nat.mod_eq_of_lt (by simpa using hv)

theorem ofWire_wire (v : QuicSpec.Version) : QuicSpec.Version.ofWire? v.wire = some v := by
  cases v <;> rfl

theorem ofBits_bits (v : QuicSpec.Version) (t : QuicSpec.LongType) :
    QuicSpec.LongType.ofBits v (QuicSpec.LongType.bits v t) = t := by
  cases v <;> cases t <;> rfl

theorem bits_lt (v : QuicSpec.Version) (t : QuicSpec.LongType) : QuicSpec.LongType.bits v t < 4 := by
  cases v <;> cases t <;> decide

theorem wire_lt (v : QuicSpec.Version) : v.wire < 2 ^ 32 := by cases v <;> decide

theorem longPrefix_app {bs : QuicSpec.Bytes} {ver : Nat} {dcid scid rest : QuicSpec.Bytes}
    (h : QuicSpec.LongPrefix bs ver dcid scid rest) (more : QuicSpec.Bytes) :
    QuicSpec.LongPrefix (bs ++ more) ver dcid scid (rest ++ more) := by
  obtain ⟨b0, rfl, h1, h2, h3⟩ := h
  exact ⟨b0, by simp [List.append_assoc], h1, h2, h3⟩

/-- The first octet of a long header packet with a packet number. -/
theorem pn_byte0 (v : QuicSpec.Version) (t : QuicSpec.LongType) (r pnLen : Nat) (hr : r < 4)
    (h1 : 1 ≤ pnLen) (h4 : pnLen ≤ 4) :
    (UInt8.ofNat (0xC0 + 16 * t.bits v + 4 * r + (pnLen - 1))).toNat =
      0xC0 + 16 * t.bits v + 4 * r + (pnLen - 1) := by
  have := bits_lt v t
  exact ofNat_toNat _ (by omega)

theorem take_drop_split (P B more : QuicSpec.Bytes) (len : Nat) (h : len = B.length) :
    (P ++ B ++ more).take ((P ++ B ++ more).length - (B ++ more).length + len) = P ++ B ∧
      (B ++ more).drop len = more := by
  subst h
  refine ⟨?_, List.drop_left' rfl⟩
  rw [show (P ++ B ++ more).length - (B ++ more).length + B.length = (P ++ B).length by
    simp only [List.length_append]; omega]
  exact List.take_left' rfl

/-- A long header packet with a Length field is the first packet of any
datagram it starts (RFC 9000 12.2), and its fields after the Source
Connection ID are its long header's rest. -/
theorem first_of_long {v : QuicSpec.Version} {t : QuicSpec.LongType} {r : Nat}
    {dcid scid ts : QuicSpec.Bytes} {pnLen pn : Nat} {payload img : QuicSpec.Bytes} {pnOff : Nat}
    (h : QuicSpec.LongPnImage v t r dcid scid ts pnLen pn payload img pnOff)
    (ht : t ≠ .retry)
    (hts : if t = .initial then ∃ tl tlen token, QuicSpec.VarintEnc tlen tl ∧ token.length = tlen ∧
        ts = tl ++ token else ts = [])
    (more : QuicSpec.Bytes) :
    QuicSpec.FirstPacket (img ++ more) img more ∧ QuicSpec.IsLong (img ++ more) ∧
      ∃ rest, QuicSpec.LongPrefix (img ++ more) v.wire dcid scid rest := by
  obtain ⟨hr, hp1, hp4, hpn, hd, hs, hpl, lenEnc, henc, hoff, himg⟩ := h
  have hb0 := pn_byte0 v t r pnLen hr hp1 hp4
  have hbl := bits_lt v t
  generalize hB0 : UInt8.ofNat (0xC0 + 16 * t.bits v + 4 * r + (pnLen - 1)) = b0 at himg hb0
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
  have hbits : QuicSpec.byte0 (img ++ more) / 16 % 4 = t.bits v := by rw [hbyte]; omega
  refine ⟨Or.inr (Or.inr ?_), hlong, _, hpre⟩
  rw [hlv, hbits, ofWire_wire]
  have hsplit := take_drop_split ([b0] ++ QuicSpec.beBytes 4 v.wire ++ [UInt8.ofNat dcid.length] ++
      dcid ++ [UInt8.ofNat scid.length] ++ scid ++ ts ++ lenEnc) (QuicSpec.beBytes pnLen pn ++ payload)
    more (pnLen + payload.length) (by simp [beBytes_len])
  have himg' : img = [b0] ++ QuicSpec.beBytes 4 v.wire ++ [UInt8.ofNat dcid.length] ++
      dcid ++ [UInt8.ofNat scid.length] ++ scid ++ ts ++ lenEnc ++
      (QuicSpec.beBytes pnLen pn ++ payload) := by
    rw [himg]; simp [List.append_assoc]
  refine ⟨v, dcid, scid, ts ++ (lenEnc ++ (QuicSpec.beBytes pnLen pn ++ payload ++ more)),
    lenEnc ++ (QuicSpec.beBytes pnLen pn ++ payload ++ more), lenEnc, pnLen + payload.length,
    QuicSpec.beBytes pnLen pn ++ payload ++ more, hlong, rfl, by rw [ofBits_bits]; exact ht, hpre,
    ?_, rfl, henc, ?_, ?_, ?_⟩
  · rw [ofBits_bits]
    split
    · rename_i hi
      simp only [hi, ↓reduceIte] at hts
      obtain ⟨tl, tlen, token, h1, h2, h3⟩ := hts
      exact ⟨tl, tlen, token, h1, h2, by rw [h3]⟩
    · rename_i hi
      simp only [hi, ↓reduceIte] at hts
      rw [hts]; rfl
  · simp [beBytes_len]
  · rw [himg']
    have := hsplit.1
    simp only [List.append_assoc] at this ⊢
    exact this.symm
  · have := hsplit.2
    simp only [List.append_assoc] at this ⊢
    exact this.symm

theorem longVersion_of_prefix {bs : QuicSpec.Bytes} {ver : Nat} {d s r : QuicSpec.Bytes}
    (h : QuicSpec.LongPrefix bs ver d s r) : QuicSpec.longVersion bs = ver := by
  obtain ⟨b0, rfl, -, -, hv⟩ := h
  simp only [List.append_assoc]
  rw [← List.append_assoc [b0], longVersion_app _ _ hv]

theorem byte0_of_prefix {bs : QuicSpec.Bytes} {ver : Nat} {d s r : QuicSpec.Bytes}
    (h : QuicSpec.LongPrefix bs ver d s r) : ∃ b0 rest, bs = b0 :: rest ∧ QuicSpec.byte0 bs = b0.toNat := by
  obtain ⟨b0, rfl, -, -, -⟩ := h
  refine ⟨b0, QuicSpec.beBytes 4 ver ++ [UInt8.ofNat d.length] ++ d ++ [UInt8.ofNat s.length] ++ s ++ r,
    by simp [List.append_assoc], ?_⟩
  simp only [List.append_assoc]
  rfl

theorem ofWire_none (n : Nat) (h1 : n ≠ 1) (h2 : n ≠ 0x6b3343cf) : QuicSpec.Version.ofWire? n = none := by
  simp [QuicSpec.Version.ofWire?, h1, h2]

/-- RFC 9000 12.2 and 5.2: the octets `Packet::read` takes are the first
packet of the datagram, the rest is what follows it, and the connection ID
it reads is the datagram's Destination Connection ID. -/
theorem packet_split_rfc (bytes : Slice U8) (cidLen : Usize) :
    quic.Packet.read bytes cidLen ⦃ res =>
      match res with
      | .Ok (p, n) => QuicSpec.FirstPacket (octs bytes.val) (octs (bytes.val.take n.val))
            (octs (bytes.val.drop n.val)) ∧
          QuicSpec.WireDcid cidLen.val (octs bytes.val)
            (match p with
              | .VersionNegotiation _ h _ => span bytes h.dcid
              | .OtherVersion _ h _ => span bytes h.dcid
              | .Retry _ h _ _ => span bytes h.dcid
              | .Initial h _ _ _ _ => span bytes h.dcid
              | .ZeroRtt h _ _ _ => span bytes h.dcid
              | .Handshake h _ _ _ => span bytes h.dcid
              | .Short _ _ d _ _ => span bytes d)
      | .Err _ => True ⦄ := by
  apply spec_mono (packet_took bytes cidLen)
  rintro res hres
  rcases res with ⟨p, n⟩ | e
  · obtain ⟨hle, hunb, hm⟩ := hres
    have hsplit : octs bytes.val = octs (bytes.val.take n.val) ++ octs (bytes.val.drop n.val) := by
      rw [← List.map_append, List.take_append_drop]
    have whole : Unbounded p → bytes.val.take n.val = bytes.val ∧ bytes.val.drop n.val = [] :=
      fun hu => ⟨List.take_of_length_le (by rw [hunb hu]),
        List.drop_eq_nil_of_le (by rw [hunb hu])⟩
    cases p with
    | Short spin kp dcid number payload =>
      dsimp only
      obtain ⟨ht, hd⟩ := whole trivial
      obtain ⟨pnOff, hr, hp1, hp4, hpn, hdl, hd20, hpl, hoff, himg⟩ := hm
      rw [ht] at himg
      have hb0 : QuicSpec.byte0 (octs bytes.val) = 0x40 + 0x20 * spin.toNat + 8 * 0 +
          4 * kp.toNat + (number.len.val - 1) := by
        rw [himg, List.append_assoc, List.append_assoc, byte0_app, ofNat_toNat]
        cases spin <;> cases kp <;> (simp; try omega)
      have hnl : ¬ QuicSpec.IsLong (octs bytes.val) := by
        unfold QuicSpec.IsLong; rw [hb0]; cases spin <;> cases kp <;> (simp; try omega)
      refine ⟨Or.inl ⟨hnl, by rw [ht], by rw [hd]; rfl⟩, Or.inr ⟨hnl, ?_, ?_⟩⟩
      · rw [himg]; simp only [List.length_append, List.length_singleton, beBytes_len]; omega
      · rw [himg, List.append_assoc, List.append_assoc, List.singleton_append, List.drop_succ_cons,
          List.drop_zero, ← hdl, List.take_left' rfl]
        rfl
    | VersionNegotiation unused h versions =>
      dsimp only
      obtain ⟨ht, hd⟩ := whole trivial
      obtain ⟨hv0, vs, -, hu, hd255, hs255, -, -, himg⟩ := hm
      rw [ht] at himg
      have hb0 : QuicSpec.byte0 (octs bytes.val) = 0x80 + unused.val := by
        rw [himg]; simp only [List.append_assoc]; rw [byte0_app, ofNat_toNat _ (by omega)]
      have hlong : QuicSpec.IsLong (octs bytes.val) := by unfold QuicSpec.IsLong; rw [hb0]; omega
      have hpre : QuicSpec.LongPrefix (octs bytes.val) 0 (span bytes h.dcid) (span bytes h.scid)
          (vs.flatMap (QuicSpec.beBytes 4)) :=
        ⟨UInt8.ofNat (0x80 + unused.val), by rw [himg]; rfl, hd255, hs255, by decide⟩
      have hlv := longVersion_of_prefix hpre
      refine ⟨Or.inr (Or.inl ⟨hlong, Or.inl (by rw [hlv]; rfl), by rw [ht], by rw [hd]; rfl⟩),
        Or.inl ⟨hlong, _, _, by rw [hlv]; exact hpre⟩⟩
    | OtherVersion bits h data =>
      dsimp only
      obtain ⟨ht, hd⟩ := whole trivial
      obtain ⟨hv0, hk, hb, hb0, hp⟩ := hm
      rw [ht] at hb0 hp
      have hlong : QuicSpec.IsLong (octs bytes.val) := by unfold QuicSpec.IsLong; rw [hb0]; omega
      have hlv := longVersion_of_prefix hp
      refine ⟨Or.inr (Or.inl ⟨hlong, Or.inl ?_, by rw [ht], by rw [hd]; rfl⟩),
        Or.inl ⟨hlong, _, _, by rw [hlv]; exact hp⟩⟩
      rw [hlv]
      exact ofWire_none _ (fun e => hk (Or.inl e)) (fun e => hk (Or.inr e))
    | Retry unused h token tag =>
      dsimp only
      obtain ⟨ht, hd⟩ := whole trivial
      obtain ⟨v, hvw, hu, hd20, hs20, -, -, himg⟩ := hm
      rw [ht] at himg
      unfold QuicSpec.retryWithoutTag at himg
      have hbl := bits_lt v .retry
      have hb0 : QuicSpec.byte0 (octs bytes.val) = 0xC0 + 16 * QuicSpec.LongType.bits v .retry +
          unused.val := by
        rw [himg]; simp only [List.append_assoc]; rw [byte0_app, ofNat_toNat _ (by omega)]
      have hlong : QuicSpec.IsLong (octs bytes.val) := by unfold QuicSpec.IsLong; rw [hb0]; omega
      have hpre : QuicSpec.LongPrefix (octs bytes.val) v.wire (span bytes h.dcid)
          (span bytes h.scid) (span bytes token ++ span bytes tag) :=
        ⟨UInt8.ofNat (0xC0 + 16 * QuicSpec.LongType.bits v .retry + unused.val),
          by rw [himg]; simp only [List.append_assoc]; rfl,
          le_trans hd20 (by norm_num), le_trans hs20 (by norm_num), wire_lt v⟩
      have hlv := longVersion_of_prefix hpre
      have hbits : QuicSpec.byte0 (octs bytes.val) / 16 % 4 = QuicSpec.LongType.bits v .retry := by
        rw [hb0]; omega
      refine ⟨Or.inr (Or.inl ⟨hlong, Or.inr ⟨v, by rw [hlv, ofWire_wire], by rw [hbits,
        ofBits_bits]⟩, by rw [ht], by rw [hd]; rfl⟩), Or.inl ⟨hlong, _, _, by rw [hlv]; exact hpre⟩⟩
    | Initial h token l number payload =>
      dsimp only
      obtain ⟨v, hvw, pnOff, tl, htl, hlp⟩ := hm
      obtain ⟨hf, hlong, rest, hpre⟩ := first_of_long hlp (by decide)
        (by simp only [↓reduceIte]; exact ⟨tl, _, _, htl, rfl, rfl⟩) (octs (bytes.val.drop n.val))
      rw [← hsplit] at hf hlong hpre
      have hlv := longVersion_of_prefix hpre
      exact ⟨hf, Or.inl ⟨hlong, _, _, by rw [hlv]; exact hpre⟩⟩
    | ZeroRtt h l number payload =>
      dsimp only
      obtain ⟨v, hvw, pnOff, hlp⟩ := hm
      obtain ⟨hf, hlong, rest, hpre⟩ := first_of_long hlp (by decide)
        (by simp) (octs (bytes.val.drop n.val))
      rw [← hsplit] at hf hlong hpre
      have hlv := longVersion_of_prefix hpre
      exact ⟨hf, Or.inl ⟨hlong, _, _, by rw [hlv]; exact hpre⟩⟩
    | Handshake h l number payload =>
      dsimp only
      obtain ⟨v, hvw, pnOff, hlp⟩ := hm
      obtain ⟨hf, hlong, rest, hpre⟩ := first_of_long hlp (by decide)
        (by simp) (octs (bytes.val.drop n.val))
      rw [← hsplit] at hf hlong hpre
      have hlv := longVersion_of_prefix hpre
      exact ⟨hf, Or.inl ⟨hlong, _, _, by rw [hlv]; exact hpre⟩⟩
  · trivial

/-- RFC 9000 17.2.1: a Version Negotiation packet `Packet::read` reads is the
spec's Version Negotiation reading of the datagram. -/
theorem vn_decode_rfc (bytes : Slice U8) (cidLen : Usize) :
    quic.Packet.read bytes cidLen ⦃ res =>
      match res with
      | .Ok (.VersionNegotiation unused h versions, _) => ∃ vs : List Nat,
          vs.length = versions.count.val ∧
          QuicSpec.VnDecode (octs bytes.val)
            (.versionNegotiation unused.val (span bytes h.dcid) (span bytes h.scid) vs)
      | _ => True ⦄ := by
  apply spec_mono (packet_took bytes cidLen)
  rintro res hres
  rcases res with ⟨p, n⟩ | e
  · obtain ⟨hle, hunb, hm⟩ := hres
    cases p with
    | VersionNegotiation unused h versions =>
      have ht : bytes.val.take n.val = bytes.val := List.take_of_length_le (by rw [hunb trivial])
      obtain ⟨hv0, vs, hvl, himg⟩ := hm
      rw [ht] at himg
      obtain ⟨hu, hd255, hs255, hvlt, -, heq⟩ := himg
      have hb0 : QuicSpec.byte0 (octs bytes.val) = 0x80 + unused.val := by
        rw [heq]; simp only [List.append_assoc]; rw [byte0_app, ofNat_toNat _ (by omega)]
      have hpre : QuicSpec.LongPrefix (octs bytes.val) 0 (span bytes h.dcid) (span bytes h.scid)
          (vs.flatMap (QuicSpec.beBytes 4)) :=
        ⟨UInt8.ofNat (0x80 + unused.val), by rw [heq]; rfl, hd255, hs255, by decide⟩
      refine ⟨vs, hvl, by unfold QuicSpec.IsLong; rw [hb0]; omega, longVersion_of_prefix hpre, ?_⟩
      exact ⟨hu, hd255, hs255, hvlt, rfl, heq⟩
    | _ => trivial
  · trivial

end QuicPacketSplit
