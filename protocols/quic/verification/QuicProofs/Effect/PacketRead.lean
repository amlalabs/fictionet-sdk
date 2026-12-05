import QuicProofs.Effect.PacketParts

/-! # Reading QUIC packets: full packet effect lemmas

What `Packet::read`, `Packet::read_long`, `Packet::read_short`, and
`Packet::read_unnumbered` (`src/quic.rs`) take from a reader's part, and
what the QUIC RFC spec says those octets encode (RFC 9000 section 17). -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result fictionet_proto_quic QuicReaderFacts QuicFrameFacts

namespace QuicPacketFacts

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

set_option quotPrecheck false in
local notation:max "octs " l:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) l

/-- Meaning of an `OtherVersion` packet. -/
structure OtherVersionMeaning (bs : Slice U8) (img : QuicSpec.Bytes)
    (bits : U8) (header : quic.LongFields) (data : fictionet_codec.parse.Span) : Prop where
  ver_ne_zero : header.version.val ≠ 0
  not_known : ¬ Known header.version.val
  bits_lt : bits.val < 128
  byte0_eq : QuicSpec.byte0 img = 0x80 + bits.val
  prefix_ok : QuicSpec.LongPrefix img header.version.val (octs (spanBytes bs header.dcid))
    (octs (spanBytes bs header.scid)) (octs (spanBytes bs data))

/-- The spec's reading of a translated packet whose octets are `img`, its
spans into `bs`; `cidLen` is the receiver's short header connection ID
length. -/
def PacketMeaning (bs : Slice U8) (cidLen : Nat) (img : QuicSpec.Bytes) : quic.Packet → Prop
  | .VersionNegotiation unused header versions => header.version.val = 0 ∧
      ∃ vs : List Nat, vs.length = versions.count.val ∧
        QuicSpec.PacketImage cidLen (.versionNegotiation unused.val
          (octs (spanBytes bs header.dcid)) (octs (spanBytes bs header.scid)) vs) img 0
  | .OtherVersion bits header data => OtherVersionMeaning bs img bits header data
  | .Retry unused header token tag => ∃ v : QuicSpec.Version, v.wire = header.version.val ∧
      QuicSpec.PacketImage cidLen (.retry v unused.val (octs (spanBytes bs header.dcid))
        (octs (spanBytes bs header.scid)) (octs (spanBytes bs token)) (octs (spanBytes bs tag)))
        img 0
  | .Initial header token _ number payload => ∃ v : QuicSpec.Version,
      v.wire = header.version.val ∧ ∃ pnOff, QuicSpec.PacketImage cidLen
        (.initial v 0 (octs (spanBytes bs header.dcid)) (octs (spanBytes bs header.scid))
          (octs (spanBytes bs token.data)) number.len.val number.value.val
          (octs (spanBytes bs payload))) img pnOff
  | .ZeroRtt header _ number payload => ∃ v : QuicSpec.Version,
      v.wire = header.version.val ∧ ∃ pnOff, QuicSpec.PacketImage cidLen
        (.zeroRtt v 0 (octs (spanBytes bs header.dcid)) (octs (spanBytes bs header.scid))
          number.len.val number.value.val (octs (spanBytes bs payload))) img pnOff
  | .Handshake header _ number payload => ∃ v : QuicSpec.Version,
      v.wire = header.version.val ∧ ∃ pnOff, QuicSpec.PacketImage cidLen
        (.handshake v 0 (octs (spanBytes bs header.dcid)) (octs (spanBytes bs header.scid))
          number.len.val number.value.val (octs (spanBytes bs payload))) img pnOff
  | .Short spin kp dcid number payload => ∃ pnOff, QuicSpec.PacketImage cidLen
      (.oneRtt spin 0 kp (octs (spanBytes bs dcid)) number.len.val number.value.val
        (octs (spanBytes bs payload))) img pnOff

/-- The packets with no Length field, which run to the end of the datagram
(RFC 9000 12.2). -/
def Unbounded : quic.Packet → Prop
  | .Initial .. | .ZeroRtt .. | .Handshake .. => False
  | _ => True

/-- Output facts of `Packet::read` helpers on a decoded packet. -/
structure PacketReadOk (r0 r' : quic.wire.Reader) (cidLen : Nat)
    (p : quic.Packet) (c : List U8) : Prop where
  took : Took r0 r' c
  unbounded_end : Unbounded p → r'.at = r0.end
  meaning : PacketMeaning r0.bytes cidLen (octs c) p

/-- What a packet read from `r0` meets. -/
abbrev PacketPost (r0 : quic.wire.Reader) (cidLen : Nat) :
    core.result.Result quic.Packet quic.Error × quic.wire.Reader → Prop
  | (.Ok p, r') => ∃ c, PacketReadOk r0 r' cidLen p c
  | (.Err _, _) => True

/-- Fields of a long header read up to the end of its Source Connection ID. -/
structure HeadOkFields (r0 r1 : quic.wire.Reader) (first : U8) (lf : quic.LongFields)
    (pre : List U8) (hp : HeadParts) : Prop where
  pre_eq : pre = first :: (hp.cv ++ (hp.l1 :: hp.d1) ++ (hp.l2 :: hp.d2))
  took : Took r0 r1 pre
  ver_octs : octs hp.cv = QuicSpec.beBytes 4 lf.version.val
  l1_eq : hp.l1.val = hp.d1.length
  d1_eq : hp.d1 = spanBytes r0.bytes lf.dcid
  l2_eq : hp.l2.val = hp.d2.length
  d2_eq : hp.d2 = spanBytes r0.bytes lf.scid
  known_le : Known lf.version.val → hp.d1.length ≤ 20 ∧ hp.d2.length ≤ 20
  long_bit : first.val / 128 = 1

/-- A long header read up to the end of its Source Connection ID. -/
def HeadOk (r0 r1 : quic.wire.Reader) (first : U8) (lf : quic.LongFields)
    (pre : List U8) : Prop :=
  ∃ hp : HeadParts, HeadOkFields r0 r1 first lf pre hp

theorem head_octs {first : U8} {cv d1 d2 : List U8} {l1 l2 : U8}
    (hl1 : l1.val = d1.length) (hl2 : l2.val = d2.length) :
    octs (first :: (cv ++ (l1 :: d1) ++ (l2 :: d2))) =
      [UInt8.ofNat first.val] ++ octs cv ++ [UInt8.ofNat (octs d1).length] ++ octs d1 ++
        [UInt8.ofNat (octs d2).length] ++ octs d2 := by
  simp [oct_ofNat, hl1, hl2]

theorem rest_len (r : quic.wire.Reader) (h : Ok' r) (sp : fictionet_codec.parse.Span)
    (hs : sp.start = r.at) (he : sp.end = r.end) :
    (spanBytes r.bytes sp).length = (core.num.Usize.saturating_sub sp.end sp.start).val := by
  rw [sat_sub_val]
  obtain ⟨h1, h2⟩ := h
  simp only [Slice.length] at h2
  simp only [spanBytes, List.length_take, List.length_drop, hs, he]
  omega

private theorem mk_vnImg {cidLen unused : Nat} {dcid scid : QuicSpec.Bytes} {vs : List Nat}
    {img : QuicSpec.Bytes} (hu : unused < 128) (hd : dcid.length ≤ 255) (hs : scid.length ≤ 255)
    (hv : ∀ x ∈ vs, x < 2 ^ 32)
    (himg : img = [UInt8.ofNat (0x80 + unused)] ++ QuicSpec.beBytes 4 0 ++
      [UInt8.ofNat dcid.length] ++ dcid ++ [UInt8.ofNat scid.length] ++ scid ++
      vs.flatMap (QuicSpec.beBytes 4)) :
    QuicSpec.PacketImage cidLen (.versionNegotiation unused dcid scid vs) img 0 := by
  refine ⟨hu, hd, hs, ?_⟩
  exact ⟨hv, rfl, himg⟩

private theorem mk_retryImg {cidLen unused : Nat} {v : QuicSpec.Version}
    {dcid scid token tag img : QuicSpec.Bytes}
    (hu : unused < 16) (hd : dcid.length ≤ 20) (hs : scid.length ≤ 20) (ht : tag.length = 16)
    (himg : img = QuicSpec.retryWithoutTag v unused dcid scid token ++ tag) :
    QuicSpec.PacketImage cidLen (.retry v unused dcid scid token tag) img 0 := by
  refine ⟨hu, hd, hs, ?_⟩
  exact ⟨ht, rfl, himg⟩

private theorem mk_longPnImage {v : QuicSpec.Version} {t : QuicSpec.LongType} {r : Nat}
    {dcid scid ts : QuicSpec.Bytes} {pnLen pn : Nat} {payload bs : QuicSpec.Bytes} {pnOff : Nat}
    (hr : r < 4) (hp1 : 1 ≤ pnLen) (hp4 : pnLen ≤ 4) (hpn : pn < 2 ^ (8 * pnLen))
    (hd : dcid.length ≤ 20) (hs : scid.length ≤ 20) (hpl : 1 ≤ payload.length)
    (lenEnc : QuicSpec.Bytes) (henc : QuicSpec.VarintEnc (pnLen + payload.length) lenEnc)
    (hoff : pnOff = ([UInt8.ofNat (0xC0 + 16 * t.bits v + 4 * r + (pnLen - 1))] ++
      QuicSpec.beBytes 4 v.wire ++ [UInt8.ofNat dcid.length] ++ dcid ++
      [UInt8.ofNat scid.length] ++ scid ++ ts ++ lenEnc).length)
    (himg : bs = ([UInt8.ofNat (0xC0 + 16 * t.bits v + 4 * r + (pnLen - 1))] ++
      QuicSpec.beBytes 4 v.wire ++ [UInt8.ofNat dcid.length] ++ dcid ++
      [UInt8.ofNat scid.length] ++ scid ++ ts ++ lenEnc) ++
      QuicSpec.beBytes pnLen pn ++ payload) :
    QuicSpec.LongPnImage v t r dcid scid ts pnLen pn payload bs pnOff := by
  refine ⟨hr, hp1, hp4, ?_⟩
  refine ⟨hpn, hd, hs, ?_⟩
  refine ⟨hpl, ?_⟩
  exact ⟨lenEnc, henc, hoff, himg⟩

private theorem mk_shortImg {cidLen : Nat} {spin kp : Bool} {dcid : QuicSpec.Bytes}
    {pnLen pn : Nat} {payload bs : QuicSpec.Bytes} {pnOff : Nat}
    (hp1 : 1 ≤ pnLen) (hp4 : pnLen ≤ 4) (hpn : pn < 2 ^ (8 * pnLen))
    (hdl : dcid.length = cidLen) (hd20 : dcid.length ≤ 20) (hpl : 1 ≤ payload.length)
    (hoff : pnOff = 1 + dcid.length)
    (himg : bs = [UInt8.ofNat (0x40 + 0x20 * spin.toNat + 8 * 0 + 4 * kp.toNat + (pnLen - 1))] ++
      dcid ++ QuicSpec.beBytes pnLen pn ++ payload) :
    QuicSpec.PacketImage cidLen (.oneRtt spin 0 kp dcid pnLen pn payload) bs pnOff := by
  refine ⟨by decide, hp1, hp4, ?_⟩
  refine ⟨hpn, hdl, hd20, ?_⟩
  exact ⟨hpl, hoff, himg⟩

/-- A Version Negotiation packet: the rest, a multiple of four octets, is the
supported versions. -/
theorem vn_took (r0 r1 : quic.wire.Reader) (first : U8) (lf : quic.LongFields) (pre : List U8)
    (cidLen : Nat) (h0 : Ok' r0) (hd : HeadOk r0 r1 first lf pre) (hv : lf.version.val = 0) :
    quic.Packet.read_unnumbered first .Negotiation lf r1 ⦃ res r' => PacketPost r0 cidLen (res, r') ⦄ := by
  obtain ⟨hp, hhf⟩ := hd
  have hpre := hhf.pre_eq
  subst hpre
  have t1 := hhf.took
  have h1 := took_ok h0 t1
  have hb1 := took_bytes_eq t1
  unfold quic.Packet.read_unnumbered
  step with rest_took r1 h1 as ⟨rest, r2, hrest⟩
  simp only [fictionet_codec.parse.Span.is_empty, bind_ok]
  split
  · rw [spec_ok]; exact trivial
  · rename_i hne
    simp only [fictionet_codec.parse.Span.len, core.num.Usize.is_multiple_of, UScalar.is_multiple_of,
      bind_ok]
    split
    · rename_i hm
      have hlr := rest_len r1 h1 rest hrest.start_eq hrest.end_eq
      simp only [beq_iff_eq] at hm
      step as ⟨q, hq, _⟩
      step as ⟨i2, hi2⟩
      simp only [list_new_eq, bind_ok]
      rw [spec_ok]
      obtain ⟨vs, hvl, hvlt, hvs⟩ := chunks4 (spanBytes r1.bytes rest) (by rw [hlr]; simpa using hm)
      have hf := bits8 first.val (u8_lt first)
      have hu : q.val = first.val % 128 := by
        rw [hq, UScalar.val_and]; have : (127#u8).val = 127 := by simp
        rw [this]; exact hf.m128
      refine ⟨_, PacketReadOk.mk (took_trans t1 hrest.took)
        (fun _ => by rw [hrest.at_end, took_end_eq t1]) ⟨hv, vs, ?_, ?_⟩⟩
      · rw [hi2]; rw [hlr] at hvl
        omega
      · refine mk_vnImg (by rw [hu]; omega) ?_ ?_ hvlt ?_
        · rw [← hhf.d1_eq, List.length_map, ← hhf.l1_eq]; have := u8_lt hp.l1; omega
        · rw [← hhf.d2_eq, List.length_map, ← hhf.l2_eq]; have := u8_lt hp.l2; omega
        · rw [List.map_append, head_octs hhf.l1_eq hhf.l2_eq, ← hhf.d1_eq, ← hhf.d2_eq,
            hhf.ver_octs, hv, hu, ← hvs]
          have : 0x80 + first.val % 128 = first.val := by
            have := u8_lt first; have := hhf.long_bit; omega
          rw [this]
    · rw [spec_ok]; exact trivial

/-- A long header of a version this code does not know: the rest is opaque. -/
theorem other_took (r0 r1 : quic.wire.Reader) (first : U8) (lf : quic.LongFields) (pre : List U8)
    (cidLen : Nat) (h0 : Ok' r0) (hd : HeadOk r0 r1 first lf pre) (hv0 : lf.version.val ≠ 0)
    (hk : ¬ Known lf.version.val) :
    quic.Packet.read_unnumbered first .Other lf r1 ⦃ res r' => PacketPost r0 cidLen (res, r') ⦄ := by
  obtain ⟨hp, hhf⟩ := hd
  have hpre := hhf.pre_eq
  subst hpre
  have t1 := hhf.took
  have h1 := took_ok h0 t1
  have hb1 := took_bytes_eq t1
  unfold quic.Packet.read_unnumbered
  step with rest_took r1 h1 as ⟨rest, r2, hrest⟩
  simp only [lift, bind_ok, spec_ok]
  have hf := bits8 first.val (u8_lt first)
  have hu : (first &&& 127#u8).val = first.val % 128 := by
    rw [UScalar.val_and]; have : (127#u8).val = 127 := by simp
    rw [this]; exact hf.m128
  refine ⟨_, PacketReadOk.mk (took_trans t1 hrest.took)
    (fun _ => by rw [hrest.at_end, took_end_eq t1])
    (OtherVersionMeaning.mk hv0 hk (by rw [hu]; omega) ?_ ?_)⟩
  · show (QuicSpec.byte0 ((⟨first.bv⟩ : UInt8) :: _)) = _
    rw [hu]; simp only [QuicSpec.byte0, List.headD_cons]
    show first.val = 0x80 + first.val % 128
    have := u8_lt first; have := hhf.long_bit; omega
  · exists UInt8.ofNat first.val
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.map_append, head_octs hhf.l1_eq hhf.l2_eq, ← hhf.d1_eq, ← hhf.d2_eq,
        hhf.ver_octs, ← hb1]
    · rw [← hhf.d1_eq, List.length_map, ← hhf.l1_eq]; have := u8_lt hp.l1; omega
    · rw [← hhf.d2_eq, List.length_map, ← hhf.l2_eq]; have := u8_lt hp.l2; omega
    · have := lf.version.hBounds; simpa using this


theorem known_of_wire (v : QuicSpec.Version) : Known v.wire := by
  cases v
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Two adjacent spans are the span from the first's start to the second's
end. -/
theorem span_split (bs : Slice U8) (a m b : Usize) (h1 : a.val ≤ m.val) (h2 : m.val ≤ b.val) :
    spanBytes bs (fictionet_codec.parse.Span.mk a m) ++
      spanBytes bs (fictionet_codec.parse.Span.mk m b) =
      spanBytes bs (fictionet_codec.parse.Span.mk a b) := by
  simp only [spanBytes]
  rw [show b.val - a.val = (m.val - a.val) + (b.val - m.val) by omega, List.take_add,
    List.drop_drop, show a.val + (m.val - a.val) = m.val by omega]

/-- A Retry packet: the rest is the token, then the 16-octet tag. -/
theorem retry_took (r0 r1 : quic.wire.Reader) (first : U8) (lf : quic.LongFields)
    (pre : List U8) (cidLen : Nat) (h0 : Ok' r0) (hd : HeadOk r0 r1 first lf pre)
    (v : QuicSpec.Version) (hvw : v.wire = lf.version.val)
    (hbits : first.val / 16 % 4 = QuicSpec.LongType.bits v .retry)
    (hfix : first.val / 64 % 2 = 1) :
    quic.Packet.read_unnumbered first .Retry lf r1 ⦃ res r' => PacketPost r0 cidLen (res, r') ⦄ := by
  obtain ⟨hp, hhf⟩ := hd
  have hpre := hhf.pre_eq
  subst hpre
  have t1 := hhf.took
  have h1 := took_ok h0 t1
  have hb1 := took_bytes_eq t1
  have hk := known_of_wire v
  rw [hvw] at hk
  obtain ⟨h20a, h20b⟩ := hhf.known_le hk
  unfold quic.Packet.read_unnumbered
  step with rest_took r1 h1 as ⟨rest, r2, hrest⟩
  have hlr := rest_len r1 h1 rest hrest.start_eq hrest.end_eq
  have hs := sat_sub_val rest.end rest.start
  simp only [fictionet_codec.parse.Span.len, bind_ok]
  split
  · rw [spec_ok]; exact trivial
  · rename_i hgt
    have hgt' : 16 < rest.end.val - rest.start.val := by
      simp only [quic.RETRY_TAG_LEN, UScalar.le_equiv, not_le] at hgt
      rw [hs] at hgt; simpa using hgt
    have h16 : quic.RETRY_TAG_LEN.val = 16 := by simp [quic.RETRY_TAG_LEN]
    have h16le : quic.RETRY_TAG_LEN.val ≤ rest.end.val := by omega
    step as ⟨split, hsplit⟩
    simp only [lift, bind_ok]
    rw [spec_ok]
    have hf := bits8 first.val (u8_lt first)
    have hu : (first &&& 15#u8).val = first.val % 16 := by
      rw [UScalar.val_and]; have : (15#u8).val = 15 := by simp
      rw [this]; exact hf.m16
    have hsv : split.val = rest.end.val - 16 := by rw [hsplit, h16]
    have hsp := span_split r1.bytes rest.start split rest.end (by omega) (by omega)
    have hok1 := h1
    obtain ⟨_, hend1⟩ := hok1
    refine ⟨_, PacketReadOk.mk (took_trans t1 hrest.took)
      (fun _ => by rw [hrest.at_end, took_end_eq t1]) ⟨v, hvw, ?_⟩⟩
    refine mk_retryImg (by rw [hu]; omega) (by rw [← hhf.d1_eq, List.length_map]; exact h20a)
      (by rw [← hhf.d2_eq, List.length_map]; exact h20b) ?_ ?_
    · rw [List.length_map]
      simp only [spanBytes, List.length_take, List.length_drop]
      rw [← hb1, hrest.end_eq]
      rw [hrest.end_eq] at hsv
      simp only [Slice.length] at hend1
      omega
    · simp only [QuicSpec.retryWithoutTag]
      rw [hu, List.map_append, head_octs hhf.l1_eq hhf.l2_eq, ← hhf.d1_eq, ← hhf.d2_eq,
        hhf.ver_octs, ← hvw, ← hb1]
      have hfirst : 0xC0 + 16 * QuicSpec.LongType.bits v .retry + first.val % 16 = first.val := by
        have := u8_lt first; have := hhf.long_bit; omega
      rw [hfirst]
      have hrest_eq : spanBytes r1.bytes rest =
          spanBytes r1.bytes (fictionet_codec.parse.Span.mk rest.start split) ++
          spanBytes r1.bytes (fictionet_codec.parse.Span.mk split rest.end) := by
        rw [hsp]
      rw [hrest_eq]
      simp [List.append_assoc]

/-- The header, packet number and payload of a long header packet with a
packet number, as the spec lays it out (RFC 9000 17.2, Figures 15 to 17). -/
theorem long_pn (v : QuicSpec.Version) (t : QuicSpec.LongType) (first : U8)
    (hf : first.val = 0xC0 + 16 * t.bits v + first.val % 4)
    {cv d1 d2 c1 c2 pl : List U8} {l1 l2 : U8} (ts : QuicSpec.Bytes) (pn : Nat)
    (hcv : octs cv = QuicSpec.beBytes 4 v.wire) (hl1 : l1.val = d1.length)
    (hl2 : l2.val = d2.length) (h20 : d1.length ≤ 20 ∧ d2.length ≤ 20)
    (henc : QuicSpec.VarintEnc (first.val % 4 + 1 + pl.length) (octs c1))
    (hpn : octs c2 = QuicSpec.beBytes (first.val % 4 + 1) pn)
    (hlt : pn < 2 ^ (8 * (first.val % 4 + 1))) (hpl : 1 ≤ pl.length) :
    ∃ pnOff, QuicSpec.LongPnImage v t 0 (octs d1) (octs d2) ts (first.val % 4 + 1) pn (octs pl)
      (octs (first :: (cv ++ (l1 :: d1) ++ (l2 :: d2))) ++ ts ++ octs (c1 ++ c2 ++ pl)) pnOff := by
  refine ⟨_, mk_longPnImage (by decide) (by omega) (by omega) hlt (by simpa using h20.1)
    (by simpa using h20.2) (by simpa using hpl) (octs c1) (by simpa using henc) rfl ?_⟩
  rw [head_octs hl1 hl2, hcv, List.map_append, List.map_append, hpn]
  have : 0xC0 + 16 * t.bits v + 4 * 0 + (first.val % 4 + 1 - 1) = first.val := by omega
  rw [this]
  simp [List.append_assoc]

/-- The type bits of a long header packet with a packet number, from the
checks `read_long` makes: the form bit, the fixed bit and the reserved bits. -/
theorem first_long (first : U8) (b : Nat) (hlong : first.val / 128 = 1)
    (hfix : first.val / 64 % 2 = 1) (hres : first.val / 4 % 4 = 0) (hb : first.val / 16 % 4 = b) :
    first.val = 0xC0 + 16 * b + first.val % 4 := by
  have := u8_lt first
  omega

theorem fix_of (first : U8) (h : ¬ first &&& 64#u8 = 0#u8) : first.val / 64 % 2 = 1 := by
  have hf := (bits8 first.val (u8_lt first)).b64
  have h' : ¬ first.val &&& 64 = 0 := by
    intro e; apply h; rw [and_eq_zero]; simpa using e
  have : ¬ first.val / 64 % 2 = 0 := fun e => h' (hf.mpr e)
  omega

theorem res_of (first : U8) (h : ¬ (first &&& 12#u8 != 0#u8) = true) : first.val / 4 % 4 = 0 := by
  have hf := (bits8 first.val (u8_lt first)).b12
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h
  rw [and_eq_zero] at h
  exact hf.mp (by simpa using h)

/-- The numbered long header packets: Initial (with its token), 0-RTT and
Handshake. -/
theorem numbered_image (r0 r2 : quic.wire.Reader) (first : U8) (lf : quic.LongFields)
    (pre : List U8) (hd : HeadOk r0 r2 first lf pre)
    (v : QuicSpec.Version) (hvw : v.wire = lf.version.val) (t : QuicSpec.LongType)
    (hbits : first.val / 16 % 4 = t.bits v) (hfix : first.val / 64 % 2 = 1)
    (hres : first.val / 4 % 4 = 0) :
    ∀ (ts : List U8) (r3 r4 : quic.wire.Reader) (c1 c2 pl : List U8) (pn : Nat),
      Took r2 r3 ts → Took r3 r4 (c1 ++ c2 ++ pl) →
      QuicSpec.VarintEnc (first.val % 4 + 1 + pl.length) (octs c1) →
      octs c2 = QuicSpec.beBytes (first.val % 4 + 1) pn → pn < 2 ^ (8 * (first.val % 4 + 1)) →
      1 ≤ pl.length →
      Took r0 r4 (pre ++ (ts ++ (c1 ++ c2 ++ pl))) ∧ ∃ pnOff, QuicSpec.LongPnImage v t 0
        (octs (spanBytes r0.bytes lf.dcid)) (octs (spanBytes r0.bytes lf.scid)) (octs ts)
        (first.val % 4 + 1) pn (octs pl) (octs (pre ++ (ts ++ (c1 ++ c2 ++ pl)))) pnOff := by
  intro ts r3 r4 c1 c2 pl pn t3 t4 e4 hpn hlt hpl
  obtain ⟨hp, hhf⟩ := hd
  have hpre := hhf.pre_eq
  subst hpre
  refine ⟨took_trans hhf.took (took_trans t3 t4), ?_⟩
  have hk := known_of_wire v
  rw [hvw] at hk
  rw [← hhf.d1_eq, ← hhf.d2_eq, List.map_append, List.map_append, ← List.append_assoc]
  have hcv := hhf.ver_octs
  rw [← hvw] at hcv
  exact long_pn v t first (first_long first _ hhf.long_bit hfix hres hbits) (octs ts) pn hcv
    hhf.l1_eq hhf.l2_eq (hhf.known_le hk) e4 hpn hlt hpl


/-- Closes the branch of a refused packet read. -/
macro "perr" : tactic => `(tactic| simp [core.result.Result.Insts.CoreOpsTry.branch,
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
  core.convert.FromSame.from, PacketPost])

theorem numbered_tail (r0 r3 : quic.wire.Reader) (first : U8) (cidLen : Nat) (h3 : Ok' r3)
    (K : quic.Numbered → quic.Packet)
    (hK : ∀ (nb : quic.Numbered) (r4 : quic.wire.Reader) (c1 c2 pl : List U8),
      NumberedTook first r3 r4 nb c1 c2 pl → PacketPost r0 cidLen (.Ok (K nb), r4)) :
    (do
      let (r1, reader2) ← quic.Numbered.read first r3
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        ok (core.result.Result.Ok (K val1), reader2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            quic.Packet (core.convert.FromSame quic.Error) residual
        ok (r2, reader2)) ⦃ res r' => PacketPost r0 cidLen (res, r') ⦄ := by
  step with numbered_took first r3 h3 as ⟨res, r4, hres⟩
  cases res with
  | Err e => perr
  | Ok nb =>
    obtain ⟨c1, c2, pl, hnt⟩ := hres
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [spec_ok]
    exact hK nb r4 c1 c2 pl hnt

/-- `read_long`: a long header packet, of each kind. -/
theorem read_long_spec (r0 r1 : quic.wire.Reader) (first : U8) (cidLen : Nat) (h0 : Ok' r0)
    (t0 : Took r0 r1 [first]) (hlong : first.val / 128 = 1) :
    quic.Packet.read_long first r1 ⦃ res r' => PacketPost r0 cidLen (res, r') ⦄ := by
  have h1 := took_ok h0 t0
  have hb1 := took_bytes_eq t0
  unfold quic.Packet.read_long
  step with longFields_took r1 h1 as ⟨res, r2, hres⟩
  cases res with
  | Err e => perr
  | Ok lf =>
    obtain ⟨hp, hlf⟩ := hres
    have h2 := took_ok h1 hlf.took
    have hb2 := took_bytes_eq hlf.took
    have hd : HeadOk r0 r2 first lf (first :: (hp.cv ++ (hp.l1 :: hp.d1) ++ (hp.l2 :: hp.d2))) :=
      ⟨hp, HeadOkFields.mk rfl (by simpa using took_trans t0 hlf.took) hlf.ver_octs hlf.l1_eq
        (by rw [hlf.d1_eq, hb1]) hlf.l2_eq (by rw [hlf.d2_eq, hb1]) hlf.known_le hlong⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with long_kind_spec lf.version first as ⟨kind, hk⟩
    have kf := kind_facts lf.version.val (first.val / 16 % 4) (Nat.mod_lt _ (by decide))
    cases kind with
    | Initial =>
      obtain ⟨v, hvw, hbits⟩ := kf.initial hk.symm
      simp only [lift, bind_ok, Bool.false_eq_true, ↓reduceIte]
      split
      · rw [spec_ok]; exact trivial
      · rename_i h64
        have hfix := fix_of first h64
        split
        · rw [spec_ok]; exact trivial
        · rename_i h12
          have hres := res_of first h12
          step with octets_took r2 h2 as ⟨res3, r3, hres3⟩
          cases res3 with
          | Err e => perr
          | Ok tok =>
            obtain ⟨tl, d, ho⟩ := hres3
            have h3 := took_ok h2 ho.took
            simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
            apply numbered_tail r0 r3 first cidLen h3
            intro nb r4 c1 c2 pl hnt
            obtain ⟨ht, pnOff, hi⟩ := numbered_image r0 r2 first lf _ hd v hvw .initial hbits hfix
              hres (tl ++ d) r3 r4 c1 c2 pl nb.number.value.val ho.took hnt.took hnt.len_enc
              hnt.pn_octs hnt.pn_lt hnt.payload_pos
            have hb3 := took_bytes_eq ho.took
            have hd' : d = spanBytes r0.bytes tok.data := by rw [ho.data_eq, hb2, hb1]; rfl
            have hpl' : pl = spanBytes r0.bytes nb.payload := by rw [hnt.payload_eq, hb3, hb2, hb1]
            refine ⟨_, PacketReadOk.mk ht (fun h => by simp [Unbounded] at h) ?_⟩
            exists v
            refine ⟨hvw, ?_⟩
            exists pnOff, octs tl
            refine ⟨?_, ?_⟩
            · rw [← hd', List.length_map]; exact ho.enc
            · rw [hnt.pn_len, ← hd', ← hpl', ← List.map_append]
              exact hi
    | ZeroRtt =>
      obtain ⟨v, hvw, hbits⟩ := kf.zeroRtt hk.symm
      simp only [lift, bind_ok, Bool.false_eq_true, ↓reduceIte]
      split
      · rw [spec_ok]; exact trivial
      · rename_i h64
        have hfix := fix_of first h64
        split
        · rw [spec_ok]; exact trivial
        · rename_i h12
          have hres := res_of first h12
          apply numbered_tail r0 r2 first cidLen h2
          intro nb r4 c1 c2 pl hnt
          obtain ⟨ht, pnOff, hi⟩ := numbered_image r0 r2 first lf _ hd v hvw .zeroRtt hbits hfix
            hres [] r2 r4 c1 c2 pl nb.number.value.val (took_nil r2 h2) hnt.took hnt.len_enc
            hnt.pn_octs hnt.pn_lt hnt.payload_pos
          have hpl' : pl = spanBytes r0.bytes nb.payload := by rw [hnt.payload_eq, hb2, hb1]
          refine ⟨_, PacketReadOk.mk ht (fun h => by simp [Unbounded] at h) ⟨v, hvw, pnOff, ?_⟩⟩
          rw [hnt.pn_len, ← hpl']
          exact hi
    | Handshake =>
      obtain ⟨v, hvw, hbits⟩ := kf.handshake hk.symm
      simp only [lift, bind_ok, Bool.false_eq_true, ↓reduceIte]
      split
      · rw [spec_ok]; exact trivial
      · rename_i h64
        have hfix := fix_of first h64
        split
        · rw [spec_ok]; exact trivial
        · rename_i h12
          have hres := res_of first h12
          apply numbered_tail r0 r2 first cidLen h2
          intro nb r4 c1 c2 pl hnt
          obtain ⟨ht, pnOff, hi⟩ := numbered_image r0 r2 first lf _ hd v hvw .handshake hbits hfix
            hres [] r2 r4 c1 c2 pl nb.number.value.val (took_nil r2 h2) hnt.took hnt.len_enc
            hnt.pn_octs hnt.pn_lt hnt.payload_pos
          have hpl' : pl = spanBytes r0.bytes nb.payload := by rw [hnt.payload_eq, hb2, hb1]
          refine ⟨_, PacketReadOk.mk ht (fun h => by simp [Unbounded] at h) ⟨v, hvw, pnOff, ?_⟩⟩
          rw [hnt.pn_len, ← hpl']
          exact hi
    | Retry =>
      obtain ⟨v, hvw, hbits⟩ := kf.retry hk.symm
      simp only [lift, bind_ok, Bool.false_eq_true, ↓reduceIte]
      split
      · rw [spec_ok]; exact trivial
      · rename_i h64
        have hfix := fix_of first h64
        exact retry_took r0 r2 first lf _ cidLen h0 hd v hvw hbits hfix
    | Negotiation =>
      have hv := kf.neg hk.symm
      simp only [bind_ok, ↓reduceIte, Bool.false_eq_true]
      exact vn_took r0 r2 first lf _ cidLen h0 hd hv
    | Other =>
      obtain ⟨hv0, hkn⟩ := kf.other hk.symm
      simp only [bind_ok, ↓reduceIte, Bool.false_eq_true]
      exact other_took r0 r2 first lf _ cidLen h0 hd hv0 hkn


theorem bit_bool (x : U8) (c : U8) (n : Nat) (hc : c.val = 2 ^ n) (hn : n < 8) :
    ((x &&& c) != 0#u8).toNat = x.val / 2 ^ n % 2 := by
  have hx := u8_lt x
  have key : ∀ m < 256, ∀ k < 8, (m &&& 2 ^ k = 0 ↔ m / 2 ^ k % 2 = 0) := by decide +kernel
  have hk := key x.val hx n hn
  by_cases h : x &&& c = 0#u8
  · have : x.val &&& 2 ^ n = 0 := by rw [← hc]; exact (and_eq_zero x c).mp h
    simp only [h, bne_self_eq_false, Bool.toNat_false]
    omega
  · have : ¬ x.val &&& 2 ^ n = 0 := by rw [← hc]; exact fun e => h ((and_eq_zero x c).mpr e)
    have hne : (x &&& c != 0#u8) = true := by simp only [bne_iff_ne, ne_eq]; exact h
    rw [hne, Bool.toNat_true]
    have : ¬ x.val / 2 ^ n % 2 = 0 := fun e => this (hk.mpr e)
    omega

/-- `read_short`: a 1-RTT packet, its payload the rest of the octets. -/
theorem read_short_spec (r0 r1 : quic.wire.Reader) (first : U8) (len : Usize) (h0 : Ok' r0)
    (t0 : Took r0 r1 [first]) (hshort : first.val / 128 = 0) (h20 : len.val ≤ 20) :
    quic.Packet.read_short first len r1 ⦃ res r' => PacketPost r0 len.val (res, r') ⦄ := by
  have h1 := took_ok h0 t0
  have hb1 := took_bytes_eq t0
  have he1 := took_end_eq t0
  unfold quic.Packet.read_short
  simp only [lift, bind_ok]
  split
  · rw [spec_ok]; exact trivial
  · rename_i h64
    have hfix := fix_of first h64
    split
    · rw [spec_ok]; exact trivial
    · rename_i h24
      have hres : first.val / 8 % 4 = 0 := by
        have hf := (bits8 first.val (u8_lt first)).b24
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h24
        rw [and_eq_zero] at h24
        exact hf.mp (by simpa using h24)
      step with span_spec r1 len h1 as ⟨res, r2, hres2⟩
      cases res with
      | Err e => perr
      | Ok sp =>
        obtain ⟨hle, hadv, hs, hend⟩ := hres2
        have t2 := took_of_adv h1 hadv
        have h2 := took_ok h1 t2
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        have h3 := and3_val first
        step as ⟨nl, hnl⟩
        have hnl' : nl.val = first.val % 4 + 1 := by rw [hnl, h3]
        step with pn_took r2 h2 nl as ⟨res3, r3, hres3⟩
        cases res3 with
        | Err e => perr
        | Ok pn =>
          obtain ⟨c2, hpn⟩ := hres3
          have h3' := took_ok h2 hpn.took
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          step with rest_took r3 h3' as ⟨payload, r4, hrest⟩
          simp only [fictionet_codec.parse.Span.is_empty, bind_ok]
          split
          · rw [spec_ok]; exact trivial
          · rename_i hne
            have hlr := rest_len r3 h3' payload hrest.start_eq hrest.end_eq
            have hsp := sat_sub_val payload.end payload.start
            have hpl1 : 1 ≤ (spanBytes r3.bytes payload).length := by
              rw [hlr, hsp]; simp only [decide_eq_true_eq, UScalar.le_equiv, not_le] at hne; omega
            rw [spec_ok]
            have hb2 := took_bytes_eq t2
            have hb3 := took_bytes_eq hpn.took
            have hspin := bit_bool first 32#u8 5 (by simp) (by decide)
            have hkp := bit_bool first 4#u8 2 (by simp) (by decide)
            have hdl : ((window r1).take len.val).length = len.val := by
              rw [List.length_take, window_length r1 h1]; omega
            have hd : (window r1).take len.val = spanBytes r0.bytes sp := by
              simp only [window, spanBytes, hs, hend, hadv.at_eq, List.take_take, hb1]
              rw [Nat.min_eq_left hle]
              congr 1
              omega
            refine ⟨_, PacketReadOk.mk (took_trans t0 (took_trans t2 (took_trans hpn.took hrest.took)))
              (fun _ => by rw [hrest.at_end, took_end_eq hpn.took, took_end_eq t2, took_end_eq t0])
              ⟨1 + len.val, ?_⟩⟩
            have hpb := hpn.val_lt
            have hpo := hpn.octs_eq
            rw [hnl'] at hpb hpo
            refine mk_shortImg (by rw [hpn.len_eq, hnl']; omega) (by rw [hpn.len_eq, hnl']; omega)
              (by rw [hpn.len_eq, hnl']; exact hpb)
              (by rw [List.length_map, ← hd, hdl])
              (by rw [List.length_map, ← hd, hdl]; exact h20)
              (by rw [List.length_map, ← hb1, ← hb2, ← hb3]; exact hpl1)
              (by rw [List.length_map, ← hd, hdl]) ?_
            rw [hpn.len_eq, hnl', ← hpo, ← hd, hb3, hb2, hb1]
            simp only [List.map_append, List.map_cons, List.map_nil, oct_ofNat]
            have : 0x40 + 0x20 * (first &&& 32#u8 != 0#u8).toNat + 8 * 0 +
                4 * (first &&& 4#u8 != 0#u8).toNat + (first.val % 4 + 1 - 1) = first.val := by
              rw [hspin, hkp]; have := u8_lt first; norm_num; omega
            rw [this]
            simp [List.append_assoc]

theorem fin_packet (bytes : Slice U8) (cidLen : Nat) (p : quic.Packet) (r2 : quic.wire.Reader)
    (c : List U8) (h0 : Ok' (quic.wire.Reader.mk bytes 0#usize (Slice.len bytes)))
    (t : Took (quic.wire.Reader.mk bytes 0#usize (Slice.len bytes)) r2 c)
    (hu : Unbounded p → r2.at = Slice.len bytes)
    (hm : PacketMeaning bytes cidLen (octs c) p) :
    r2.at.val ≤ bytes.length ∧ (Unbounded p → r2.at.val = bytes.length) ∧
      PacketMeaning bytes cidLen (octs (bytes.val.take r2.at.val)) p := by
  have hc := took_bytes h0 t
  have ha := t.at_eq
  have hle := t.at_le
  have h00 : (0#usize).val = 0 := by simp
  simp only [h00, Nat.zero_add, List.drop_zero] at ha hc
  refine ⟨by simpa [Slice.len, Slice.length] using hle,
    fun h => by rw [hu h]; simp [Slice.len, Slice.length], ?_⟩
  rw [ha, ← hc]
  exact hm

/-- `Packet::read`: one packet from the front of the octets, and how many it
takes. -/
theorem packet_took (bytes : Slice U8) (cidLen : Usize) :
    quic.Packet.read bytes cidLen ⦃ res =>
      match res with
      | .Ok (p, n) => n.val ≤ bytes.length ∧ (Unbounded p → n.val = bytes.length) ∧
          PacketMeaning bytes cidLen.val (octs (bytes.val.take n.val)) p
      | .Err _ => True ⦄ := by
  unfold quic.Packet.read
  split
  · rw [spec_ok]; exact trivial
  · rename_i hlen
    have h20 : cidLen.val ≤ 20 := by
      simp only [max_cid_len_eq, gt_iff_lt, UScalar.lt_equiv, not_lt] at hlen; simpa using hlen
    simp only [reader_new_eq, bind_ok]
    have h0 : Ok' (quic.wire.Reader.mk bytes 0#usize (Slice.len bytes)) :=
      ⟨by simp, by simp [Slice.len, Slice.length]⟩
    step with byte_took _ h0 as ⟨res, r1, hres⟩
    cases res with
    | Err e => perr
    | Ok first =>
      have t0 := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift]
      have hf := bits8 first.val (u8_lt first)
      split
      · rename_i h128
        have hshort : first.val / 128 = 0 := hf.b128.mp (by rw [and_eq_zero] at h128; simpa using h128)
        step with read_short_spec _ r1 first cidLen h0 t0 hshort h20 as ⟨res2, r2, hres2⟩
        cases res2 with
        | Err e => perr
        | Ok p =>
          obtain ⟨c, hpr⟩ := hres2
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, reader_at_eq]
          split
          · rw [spec_ok]; exact trivial
          · rw [spec_ok]
            exact fin_packet bytes cidLen.val p r2 c h0 hpr.took hpr.unbounded_end hpr.meaning
      · rename_i h128
        have hlong : first.val / 128 = 1 := by
          have : ¬ first.val / 128 = 0 := fun e => h128 ((and_eq_zero first 128#u8).mpr (by
            simpa using hf.b128.mpr e))
          have := u8_lt first
          omega
        step with read_long_spec _ r1 first cidLen.val h0 t0 hlong as ⟨res2, r2, hres2⟩
        cases res2 with
        | Err e => perr
        | Ok p =>
          obtain ⟨c, hpr⟩ := hres2
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, reader_at_eq]
          split
          · rw [spec_ok]; exact trivial
          · rw [spec_ok]
            exact fin_packet bytes cidLen.val p r2 c h0 hpr.took hpr.unbounded_end hpr.meaning

end QuicPacketFacts
