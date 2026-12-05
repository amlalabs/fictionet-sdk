import QuicProofs.Effect.PacketRead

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

/-! ## Named views of the spec's packet-image predicates -/

structure LongPnProps (v : QuicSpec.Version) (t : QuicSpec.LongType) (r : Nat)
    (dcid scid ts : QuicSpec.Bytes) (pnLen pn : Nat) (payload bs : QuicSpec.Bytes)
    (pnOff : Nat) (lenEnc : QuicSpec.Bytes) : Prop where
  hr : r < 4
  hp1 : 1 ≤ pnLen
  hp4 : pnLen ≤ 4
  hpn : pn < 2 ^ (8 * pnLen)
  hd : dcid.length ≤ 20
  hs : scid.length ≤ 20
  hpl : 1 ≤ payload.length
  henc : QuicSpec.VarintEnc (pnLen + payload.length) lenEnc
  hoff : pnOff = ([UInt8.ofNat (0xC0 + 16 * t.bits v + 4 * r + (pnLen - 1))] ++
    QuicSpec.beBytes 4 v.wire ++ [UInt8.ofNat dcid.length] ++ dcid ++
    [UInt8.ofNat scid.length] ++ scid ++ ts ++ lenEnc).length
  himg : bs = ([UInt8.ofNat (0xC0 + 16 * t.bits v + 4 * r + (pnLen - 1))] ++
    QuicSpec.beBytes 4 v.wire ++ [UInt8.ofNat dcid.length] ++ dcid ++
    [UInt8.ofNat scid.length] ++ scid ++ ts ++ lenEnc) ++
    QuicSpec.beBytes pnLen pn ++ payload

theorem unpack_longPn {v : QuicSpec.Version} {t : QuicSpec.LongType} {r : Nat}
    {dcid scid ts : QuicSpec.Bytes} {pnLen pn : Nat} {payload bs : QuicSpec.Bytes} {pnOff : Nat}
    (h : QuicSpec.LongPnImage v t r dcid scid ts pnLen pn payload bs pnOff) :
    ∃ lenEnc, LongPnProps v t r dcid scid ts pnLen pn payload bs pnOff lenEnc := by
  unfold QuicSpec.LongPnImage at h
  have hr : r < 4 := by simp_all only
  have hp1 : 1 ≤ pnLen := by simp_all only
  have hp4 : pnLen ≤ 4 := by simp_all only
  have hpn : pn < 2 ^ (8 * pnLen) := by simp_all only
  have hd : dcid.length ≤ 20 := by simp_all only
  have hs : scid.length ≤ 20 := by simp_all only
  have hpl : 1 ≤ payload.length := by simp_all only
  have hex : ∃ lenEnc, QuicSpec.VarintEnc (pnLen + payload.length) lenEnc ∧
      let hdr : QuicSpec.Bytes :=
        [UInt8.ofNat (0xC0 + 16 * t.bits v + 4 * r + (pnLen - 1))] ++
        QuicSpec.beBytes 4 v.wire ++ [UInt8.ofNat dcid.length] ++ dcid ++
        [UInt8.ofNat scid.length] ++ scid ++ ts ++ lenEnc
      pnOff = hdr.length ∧ bs = hdr ++ QuicSpec.beBytes pnLen pn ++ payload := by
    simp_all only
  obtain ⟨lenEnc, henc, hoff, himg⟩ := hex
  exact ⟨lenEnc, LongPnProps.mk hr hp1 hp4 hpn hd hs hpl henc hoff himg⟩

structure ShortImgProps (cidLen : Nat) (spin kp : Bool) (r : Nat) (dcid : QuicSpec.Bytes)
    (pnLen pn : Nat) (payload bs : QuicSpec.Bytes) (pnOff : Nat) : Prop where
  hr : r < 4
  hp1 : 1 ≤ pnLen
  hp4 : pnLen ≤ 4
  hpn : pn < 2 ^ (8 * pnLen)
  hdl : dcid.length = cidLen
  hd20 : dcid.length ≤ 20
  hpl : 1 ≤ payload.length
  hoff : pnOff = 1 + dcid.length
  himg : bs = [UInt8.ofNat (0x40 + 0x20 * spin.toNat + 8 * r + 4 * kp.toNat + (pnLen - 1))] ++
    dcid ++ QuicSpec.beBytes pnLen pn ++ payload

theorem unpack_shortImg {cidLen : Nat} {spin kp : Bool} {r : Nat} {dcid : QuicSpec.Bytes}
    {pnLen pn : Nat} {payload bs : QuicSpec.Bytes} {pnOff : Nat}
    (h : QuicSpec.PacketImage cidLen (.oneRtt spin r kp dcid pnLen pn payload) bs pnOff) :
    ShortImgProps cidLen spin kp r dcid pnLen pn payload bs pnOff := by
  unfold QuicSpec.PacketImage at h
  dsimp only at h
  casesm* _ ∧ _
  exact ShortImgProps.mk (by assumption) (by assumption) (by assumption)
    (by assumption) (by assumption) (by assumption) (by assumption)
    (by assumption) (by assumption)

structure VnImgProps (unused : Nat) (dcid scid : QuicSpec.Bytes) (vs : List Nat)
    (bs : QuicSpec.Bytes) (pnOff : Nat) : Prop where
  hu : unused < 128
  hd255 : dcid.length ≤ 255
  hs255 : scid.length ≤ 255
  hvlt : ∀ x ∈ vs, x < 2 ^ 32
  hoff : pnOff = 0
  himg : bs = [UInt8.ofNat (0x80 + unused)] ++ QuicSpec.beBytes 4 0 ++
    [UInt8.ofNat dcid.length] ++ dcid ++ [UInt8.ofNat scid.length] ++ scid ++
    vs.flatMap (QuicSpec.beBytes 4)

theorem unpack_vnImg {cidLen unused : Nat} {dcid scid : QuicSpec.Bytes} {vs : List Nat}
    {bs : QuicSpec.Bytes} {pnOff : Nat}
    (h : QuicSpec.PacketImage cidLen (.versionNegotiation unused dcid scid vs) bs pnOff) :
    VnImgProps unused dcid scid vs bs pnOff := by
  unfold QuicSpec.PacketImage at h
  dsimp only at h
  casesm* _ ∧ _
  exact VnImgProps.mk (by assumption) (by assumption) (by assumption)
    (by assumption) (by assumption) (by assumption)

structure RetryImgProps (v : QuicSpec.Version) (unused : Nat)
    (dcid scid token tag bs : QuicSpec.Bytes) (pnOff : Nat) : Prop where
  hu : unused < 16
  hd20 : dcid.length ≤ 20
  hs20 : scid.length ≤ 20
  htag : tag.length = 16
  hoff : pnOff = 0
  himg : bs = QuicSpec.retryWithoutTag v unused dcid scid token ++ tag

theorem unpack_retryImg {cidLen unused : Nat} {v : QuicSpec.Version}
    {dcid scid token tag bs : QuicSpec.Bytes} {pnOff : Nat}
    (h : QuicSpec.PacketImage cidLen (.retry v unused dcid scid token tag) bs pnOff) :
    RetryImgProps v unused dcid scid token tag bs pnOff := by
  unfold QuicSpec.PacketImage at h
  dsimp only at h
  casesm* _ ∧ _
  exact RetryImgProps.mk (by assumption) (by assumption) (by assumption)
    (by assumption) (by assumption) (by assumption)

structure LongPrefixProps (bs : QuicSpec.Bytes) (ver : Nat) (dcid scid rest : QuicSpec.Bytes)
    (b0 : UInt8) : Prop where
  hbs : bs = [b0] ++ QuicSpec.beBytes 4 ver ++ [UInt8.ofNat dcid.length] ++ dcid ++
    [UInt8.ofNat scid.length] ++ scid ++ rest
  hd : dcid.length ≤ 255
  hs : scid.length ≤ 255
  hv : ver < 2 ^ 32

theorem unpack_longPrefix {bs : QuicSpec.Bytes} {ver : Nat} {dcid scid rest : QuicSpec.Bytes}
    (h : QuicSpec.LongPrefix bs ver dcid scid rest) :
    ∃ b0, LongPrefixProps bs ver dcid scid rest b0 := by
  obtain ⟨b0, hb⟩ := h
  exact ⟨b0, LongPrefixProps.mk hb.1 hb.2.1 hb.2.2.1 hb.2.2.2⟩

theorem mk_longPrefix {bs : QuicSpec.Bytes} {ver : Nat} {dcid scid rest : QuicSpec.Bytes}
    (b0 : UInt8)
    (hbs : bs = [b0] ++ QuicSpec.beBytes 4 ver ++ [UInt8.ofNat dcid.length] ++ dcid ++
      [UInt8.ofNat scid.length] ++ scid ++ rest)
    (hd : dcid.length ≤ 255) (hs : scid.length ≤ 255) (hv : ver < 2 ^ 32) :
    QuicSpec.LongPrefix bs ver dcid scid rest := by
  refine ⟨b0, ?_⟩
  exact ⟨hbs, hd, hs, hv⟩

/-- Named unpacking of an Initial packet's `PacketMeaning`. -/
structure InitialImageParts (bs : Slice U8) (cidLen : Nat) (img : QuicSpec.Bytes)
    (h : quic.LongFields) (token : quic.wire.Octets) (number : quic.PacketNumber)
    (payload : fictionet_codec.parse.Span) where
  v : QuicSpec.Version
  wireEq : v.wire = h.version.val
  pnOff : Nat
  tl : QuicSpec.Bytes
  tlEnc : QuicSpec.VarintEnc (octs (spanBytes bs token.data)).length tl
  longImg : QuicSpec.LongPnImage v .initial 0 (octs (spanBytes bs h.dcid))
    (octs (spanBytes bs h.scid)) (tl ++ octs (spanBytes bs token.data))
    number.len.val number.value.val (octs (spanBytes bs payload)) img pnOff

theorem unpack_initialImg {bs : Slice U8} {cidLen : Nat} {img : QuicSpec.Bytes}
    {h : quic.LongFields} {token : quic.wire.Octets} {l : quic.varint.VarInt}
    {number : quic.PacketNumber} {payload : fictionet_codec.parse.Span}
    (hm : PacketMeaning bs cidLen img (.Initial h token l number payload)) :
    Nonempty (InitialImageParts bs cidLen img h token number payload) := by
  unfold PacketMeaning QuicSpec.PacketImage at hm
  dsimp only at hm
  casesm* ∃ _, _
  casesm* _ ∧ _
  casesm* ∃ _, _
  casesm* _ ∧ _
  exact ⟨{
    v := _, wireEq := by assumption, pnOff := _, tl := _,
    tlEnc := by assumption, longImg := by assumption }⟩

theorem mk_initialToken {tl token : QuicSpec.Bytes} (htl : QuicSpec.VarintEnc token.length tl) :
    (if QuicSpec.LongType.initial = .initial then
        ∃ tl' tlen tok, QuicSpec.VarintEnc tlen tl' ∧ tok.length = tlen ∧
          tl ++ token = tl' ++ tok
      else tl ++ token = []) := by
  simp only [↓reduceIte]
  exists tl, token.length, token

private theorem mk_firstPacket_long {bs pkt rest : QuicSpec.Bytes}
    (v : QuicSpec.Version) (dcid scid after hdrRest lenEnc : QuicSpec.Bytes) (len : Nat)
    (body : QuicSpec.Bytes)
    (hlong : QuicSpec.IsLong bs)
    (hver : QuicSpec.Version.ofWire? (QuicSpec.longVersion bs) = some v)
    (ht : QuicSpec.LongType.ofBits v ((QuicSpec.byte0 bs / 16) % 4) ≠ .retry)
    (hpre : QuicSpec.LongPrefix bs v.wire dcid scid after)
    (htok : if QuicSpec.LongType.ofBits v ((QuicSpec.byte0 bs / 16) % 4) = .initial then
        ∃ tl tlen token, QuicSpec.VarintEnc tlen tl ∧ token.length = tlen ∧
          after = tl ++ token ++ hdrRest
      else after = hdrRest)
    (hhdr : hdrRest = lenEnc ++ body)
    (henc : QuicSpec.VarintEnc len lenEnc)
    (hle : len ≤ body.length)
    (hpkt : pkt = bs.take (bs.length - body.length + len))
    (hrest : rest = body.drop len) :
    QuicSpec.FirstPacket bs pkt rest := by
  right; right
  exists v, dcid, scid, after, hdrRest, lenEnc, len, body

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
  obtain ⟨b0, hp⟩ := unpack_longPrefix h
  exact mk_longPrefix b0 (by rw [hp.hbs]; simp [List.append_assoc]) hp.hd hp.hs hp.hv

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
  obtain ⟨lenEnc, lp⟩ := unpack_longPn h
  have himg := lp.himg
  have hb0 := pn_byte0 v t r pnLen lp.hr lp.hp1 lp.hp4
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
    mk_longPrefix b0 (by rw [hbs]; simp [List.append_assoc])
      (by have := lp.hd; omega) (by have := lp.hs; omega) (wire_lt v)
  have hbyte : QuicSpec.byte0 (img ++ more) = 0xC0 + 16 * t.bits v + 4 * r + (pnLen - 1) := by
    rw [hbs, List.append_assoc, byte0_app, hb0]
  have hlong : QuicSpec.IsLong (img ++ more) := by
    have := lp.hr; have := lp.hp1; have := lp.hp4; have := bits_lt v t
    unfold QuicSpec.IsLong; rw [hbyte]; omega
  have hbits : QuicSpec.byte0 (img ++ more) / 16 % 4 = t.bits v := by
    have := lp.hr; have := lp.hp1; have := lp.hp4; rw [hbyte]; omega
  have hsplit := take_drop_split ([b0] ++ QuicSpec.beBytes 4 v.wire ++ [UInt8.ofNat dcid.length] ++
      dcid ++ [UInt8.ofNat scid.length] ++ scid ++ ts ++ lenEnc) (QuicSpec.beBytes pnLen pn ++ payload)
    more (pnLen + payload.length) (by simp [beBytes_len])
  have himg' : img = [b0] ++ QuicSpec.beBytes 4 v.wire ++ [UInt8.ofNat dcid.length] ++
      dcid ++ [UInt8.ofNat scid.length] ++ scid ++ ts ++ lenEnc ++
      (QuicSpec.beBytes pnLen pn ++ payload) := by
    rw [himg]; simp [List.append_assoc]
  refine ⟨?_, hlong, _, hpre⟩
  refine mk_firstPacket_long v dcid scid
    (ts ++ (lenEnc ++ (QuicSpec.beBytes pnLen pn ++ payload ++ more)))
    (lenEnc ++ (QuicSpec.beBytes pnLen pn ++ payload ++ more))
    lenEnc (pnLen + payload.length) (QuicSpec.beBytes pnLen pn ++ payload ++ more)
    hlong (by rw [hlv, ofWire_wire]) (by rw [hbits, ofBits_bits]; exact ht) hpre
    ?_ rfl lp.henc (by simp [beBytes_len]) ?_ ?_
  · rw [hbits, ofBits_bits]
    split
    · rename_i hi
      simp only [hi, ↓reduceIte] at hts
      obtain ⟨tl, tlen, token, hrest⟩ := hts
      exists tl, tlen, token
      exact ⟨hrest.1, hrest.2.1, by rw [hrest.2.2]⟩
    · rename_i hi
      simp only [hi, ↓reduceIte] at hts
      rw [hts]; rfl
  · rw [himg']
    have := hsplit.1
    simp only [List.append_assoc] at this ⊢
    exact this.symm
  · have := hsplit.2
    simp only [List.append_assoc] at this ⊢
    exact this.symm

theorem longVersion_of_prefix {bs : QuicSpec.Bytes} {ver : Nat} {d s r : QuicSpec.Bytes}
    (h : QuicSpec.LongPrefix bs ver d s r) : QuicSpec.longVersion bs = ver := by
  obtain ⟨b0, hp⟩ := unpack_longPrefix h
  rw [hp.hbs]
  simp only [List.append_assoc]
  rw [← List.append_assoc [b0], longVersion_app _ _ hp.hv]

theorem byte0_of_prefix {bs : QuicSpec.Bytes} {ver : Nat} {d s r : QuicSpec.Bytes}
    (h : QuicSpec.LongPrefix bs ver d s r) : ∃ b0 rest, bs = b0 :: rest ∧ QuicSpec.byte0 bs = b0.toNat := by
  obtain ⟨b0, hp⟩ := unpack_longPrefix h
  rw [hp.hbs]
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
      obtain ⟨pnOff, himg_raw⟩ := hm
      have sp := unpack_shortImg himg_raw
      have himg := sp.himg
      rw [ht] at himg
      have hb0 : QuicSpec.byte0 (octs bytes.val) = 0x40 + 0x20 * spin.toNat + 8 * 0 +
          4 * kp.toNat + (number.len.val - 1) := by
        rw [himg, List.append_assoc, List.append_assoc, byte0_app, ofNat_toNat]
        have := sp.hp1; have := sp.hp4
        cases spin <;> cases kp <;> (simp; try omega)
      have hnl : ¬ QuicSpec.IsLong (octs bytes.val) := by
        unfold QuicSpec.IsLong; rw [hb0]; have := sp.hp1; have := sp.hp4
        cases spin <;> cases kp <;> (simp; try omega)
      refine ⟨Or.inl ⟨hnl, by rw [ht], by rw [hd]; rfl⟩, Or.inr ⟨hnl, ?_, ?_⟩⟩
      · rw [himg]; simp only [List.length_append, List.length_singleton, beBytes_len]
        have := sp.hdl; omega
      · rw [himg, List.append_assoc, List.append_assoc, List.singleton_append, List.drop_succ_cons,
          List.drop_zero, ← sp.hdl, List.take_left' rfl]
        rfl
    | VersionNegotiation unused h versions =>
      dsimp only
      obtain ⟨ht, hd⟩ := whole trivial
      obtain ⟨hv0, vs, -, himg_raw⟩ := hm
      have vp := unpack_vnImg himg_raw
      have himg := vp.himg
      rw [ht] at himg
      have hb0 : QuicSpec.byte0 (octs bytes.val) = 0x80 + unused.val := by
        rw [himg]; simp only [List.append_assoc]; rw [byte0_app, ofNat_toNat _ (by have := vp.hu; omega)]
      have hlong : QuicSpec.IsLong (octs bytes.val) := by
        have := vp.hu; unfold QuicSpec.IsLong; rw [hb0]; omega
      have hpre : QuicSpec.LongPrefix (octs bytes.val) 0 (span bytes h.dcid) (span bytes h.scid)
          (vs.flatMap (QuicSpec.beBytes 4)) :=
        mk_longPrefix (UInt8.ofNat (0x80 + unused.val)) (by rw [himg]; rfl) vp.hd255 vp.hs255 (by decide)
      have hlv := longVersion_of_prefix hpre
      refine ⟨?_, Or.inl ⟨hlong, _, _, by rw [hlv]; exact hpre⟩⟩
      right; left
      exact ⟨hlong, Or.inl (by rw [hlv]; rfl), by rw [ht], by rw [hd]; rfl⟩
    | OtherVersion bits h data =>
      dsimp only
      obtain ⟨ht, hd⟩ := whole trivial
      have hb0 := hm.byte0_eq
      have hp := hm.prefix_ok
      rw [ht] at hb0 hp
      have hlong : QuicSpec.IsLong (octs bytes.val) := by
        have := hm.bits_lt; unfold QuicSpec.IsLong; rw [hb0]; omega
      have hlv := longVersion_of_prefix hp
      refine ⟨?_, Or.inl ⟨hlong, _, _, by rw [hlv]; exact hp⟩⟩
      right; left
      refine ⟨hlong, Or.inl ?_, by rw [ht], by rw [hd]; rfl⟩
      rw [hlv]
      exact ofWire_none _ (fun e => hm.not_known (Or.inl e)) (fun e => hm.not_known (Or.inr e))
    | Retry unused h token tag =>
      dsimp only
      obtain ⟨ht, hd⟩ := whole trivial
      obtain ⟨v, hvw, himg_raw⟩ := hm
      have rp := unpack_retryImg himg_raw
      have himg := rp.himg
      rw [ht] at himg
      unfold QuicSpec.retryWithoutTag at himg
      have hbl := bits_lt v .retry
      have hb0 : QuicSpec.byte0 (octs bytes.val) = 0xC0 + 16 * QuicSpec.LongType.bits v .retry +
          unused.val := by
        rw [himg]; simp only [List.append_assoc]; rw [byte0_app, ofNat_toNat _ (by have := rp.hu; omega)]
      have hlong : QuicSpec.IsLong (octs bytes.val) := by
        have := rp.hu; unfold QuicSpec.IsLong; rw [hb0]; omega
      have hpre : QuicSpec.LongPrefix (octs bytes.val) v.wire (span bytes h.dcid)
          (span bytes h.scid) (span bytes token ++ span bytes tag) :=
        mk_longPrefix (UInt8.ofNat (0xC0 + 16 * QuicSpec.LongType.bits v .retry + unused.val))
          (by rw [himg]; simp only [List.append_assoc]; rfl)
          (le_trans rp.hd20 (by norm_num)) (le_trans rp.hs20 (by norm_num)) (wire_lt v)
      have hlv := longVersion_of_prefix hpre
      have hbits : QuicSpec.byte0 (octs bytes.val) / 16 % 4 = QuicSpec.LongType.bits v .retry := by
        have := rp.hu; rw [hb0]; omega
      refine ⟨?_, Or.inl ⟨hlong, _, _, by rw [hlv]; exact hpre⟩⟩
      right; left
      exact ⟨hlong, Or.inr ⟨v, by rw [hlv, ofWire_wire], by rw [hbits, ofBits_bits]⟩,
        by rw [ht], by rw [hd]; rfl⟩
    | Initial h token l number payload =>
      dsimp only
      obtain ⟨im⟩ := unpack_initialImg hm
      obtain ⟨hf, hlong, rest, hpre⟩ := first_of_long im.longImg (by decide)
        (mk_initialToken im.tlEnc) (octs (bytes.val.drop n.val))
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
      have vp := unpack_vnImg himg
      have hb0 : QuicSpec.byte0 (octs bytes.val) = 0x80 + unused.val := by
        rw [vp.himg]; simp only [List.append_assoc]; rw [byte0_app, ofNat_toNat _ (by have := vp.hu; omega)]
      have hpre : QuicSpec.LongPrefix (octs bytes.val) 0 (span bytes h.dcid) (span bytes h.scid)
          (vs.flatMap (QuicSpec.beBytes 4)) :=
        mk_longPrefix (UInt8.ofNat (0x80 + unused.val)) (by rw [vp.himg]; rfl) vp.hd255 vp.hs255 (by decide)
      refine ⟨vs, hvl, ?_⟩
      exact ⟨by have := vp.hu; unfold QuicSpec.IsLong; rw [hb0]; omega, longVersion_of_prefix hpre, himg⟩
    | _ => trivial
  · trivial

end QuicPacketSplit
