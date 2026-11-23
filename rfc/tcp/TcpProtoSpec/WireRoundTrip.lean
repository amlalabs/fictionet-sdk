import TcpProtoSpec.Wire

/-!
# The TCP wire format: encoding then decoding gives back the segment

RFC 9293 §3.1 (Figure 1) lays out the header, §3.2 the options, and §3.1
the checksum. `encode` writes a segment in that layout: the twenty header
octets, the options one after another with zero padding to a 32-bit
boundary (RFC 793 §3.1: "The TCP header padding is used to ensure that
the TCP header ends and data begins on a 32 bit boundary.  The padding is
composed of zeros."), the Data Offset that counts them, the reserved bits zero, and the
checksum field holding the computed checksum (MUST-2).

* `encode_encodes`: for every segment whose options have encodings and
  whose octets fit the IP layer, the octets `encode` writes are a correct
  encoding (`Encodes`) of the segment with those three framing fields.
* `decode_encode`: decoding them gives that segment back.
* `sent_same`: that segment is the one given in every other field: ports,
  sequence and acknowledgment numbers, control bits, window, urgent pointer,
  options and data.

With `Wire.encodes_unique` (one meaning) and `Wire.decode_ok_iff` (the
decoder takes exactly the well-formed octets), this is the wire format's
round trip.
-/

namespace TcpProtoSpec.WireRoundTrip

open TcpProtoSpec

/-! ## The control bits (RFC 9293 §3.1) -/

/-- Octet 13: CWR is bit 7, FIN bit 0 (the order `Flags.ofNat` reads). -/
def flagsByte (f : Flags) : Nat :=
  (if f.cwr then 128 else 0) + (if f.ece then 64 else 0) + (if f.urg then 32 else 0) +
  (if f.ack then 16 else 0) + (if f.psh then 8 else 0) + (if f.rst then 4 else 0) +
  (if f.syn then 2 else 0) + (if f.fin then 1 else 0)

theorem flagsByte_lt (f : Flags) : flagsByte f < 256 := by
  unfold flagsByte
  split <;> split <;> split <;> split <;> split <;> split <;> split <;> split <;> omega

theorem ofNat_flagsByte (f : Flags) : Flags.ofNat (flagsByte f) = f := by
  obtain ⟨a, b, c, d, e, g, h, i⟩ := f
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases g <;> cases h <;> cases i <;> decide

/-! ## The header (RFC 9293 §3.1, Figure 1) -/

/-- The twenty octets of the fixed header, big-endian. -/
def headerBytes (h : Header) : Bytes :=
  [UInt8.ofNat (h.srcPort.toNat / 256), UInt8.ofNat h.srcPort.toNat,
   UInt8.ofNat (h.dstPort.toNat / 256), UInt8.ofNat h.dstPort.toNat,
   UInt8.ofNat (h.seq.toNat / 16777216), UInt8.ofNat (h.seq.toNat / 65536),
   UInt8.ofNat (h.seq.toNat / 256), UInt8.ofNat h.seq.toNat,
   UInt8.ofNat (h.ack.toNat / 16777216), UInt8.ofNat (h.ack.toNat / 65536),
   UInt8.ofNat (h.ack.toNat / 256), UInt8.ofNat h.ack.toNat,
   UInt8.ofNat (h.dataOffset * 16 + h.reserved), UInt8.ofNat (flagsByte h.flags),
   UInt8.ofNat (h.window.toNat / 256), UInt8.ofNat h.window.toNat,
   UInt8.ofNat (h.checksum.toNat / 256), UInt8.ofNat h.checksum.toNat,
   UInt8.ofNat (h.urgent.toNat / 256), UInt8.ofNat h.urgent.toNat]

@[simp] theorem headerBytes_length (h : Header) : (headerBytes h).length = 20 := rfl

theorem u8 (n : Nat) : (UInt8.ofNat n).toNat = n % 256 := by
  rw [UInt8.toNat_ofNat']

theorem be16_of (v : Nat) (hv : v < 65536) :
    (UInt8.ofNat (v / 256)).toNat * 256 + (UInt8.ofNat v).toNat = v := by
  rw [u8, u8]
  omega

theorem be32_of (v : Nat) (hv : v < 4294967296) :
    ((UInt8.ofNat (v / 16777216)).toNat * 256 + (UInt8.ofNat (v / 65536)).toNat) * 65536 +
      ((UInt8.ofNat (v / 256)).toNat * 256 + (UInt8.ofNat v).toNat) = v := by
  rw [u8, u8, u8, u8]
  omega

/-- The header octets read back as the header, whatever follows them, when
the Data Offset and the reserved bits fit their four bits each. -/
theorem parseHeader_headerBytes (h : Header) (rest : Bytes) (ho : h.dataOffset < 16)
    (hr : h.reserved < 16) : parseHeader (headerBytes h ++ rest) = h := by
  obtain ⟨sp, dp, sq, ak, off, res, fl, wn, ck, ur⟩ := h
  simp only at ho hr
  have hsp := sp.toNat_lt
  have hdp := dp.toNat_lt
  have hsq := sq.toNat_lt
  have hak := ak.toNat_lt
  have hwn := wn.toNat_lt
  have hck := ck.toNat_lt
  have hur := ur.toNat_lt
  unfold parseHeader be32At be16At
  simp only [headerBytes, byteAt, List.cons_append, List.getD_cons_succ, List.getD_cons_zero]
  rw [be16_of _ hsp, be16_of _ hdp, be32_of _ hsq, be32_of _ hak, be16_of _ hwn, be16_of _ hck,
    be16_of _ hur, u8, u8, Nat.mod_eq_of_lt (flagsByte_lt fl), ofNat_flagsByte]
  simp only [UInt16.ofNat_toNat, UInt32.ofNat_toNat, Header.mk.injEq, and_true, true_and]
  omega

/-! ## The options (RFC 9293 §3.2; RFC 7323 §§2.2, 3.2; RFC 2018 §§2, 3) -/

/-- A 32-bit value in four octets, big-endian. -/
def be4 (v : UInt32) : Bytes :=
  [UInt8.ofNat (v.toNat / 16777216), UInt8.ofNat (v.toNat / 65536), UInt8.ofNat (v.toNat / 256),
   UInt8.ofNat v.toNat]

/-- SACK blocks, each its left and right edge (RFC 2018 §3). -/
def sackBytes : List SackBlock → Bytes
  | [] => []
  | b :: r => be4 b.left ++ be4 b.right ++ sackBytes r

@[simp] theorem sackBytes_length (bs : List SackBlock) : (sackBytes bs).length = 8 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b r ih => simp [sackBytes, be4, ih]; omega

/-- One option: kind, length, data (RFC 9293 §3.1 "Case 2: An octet of
option-kind (Kind), an octet of option-length, and the actual
option-data octets"). -/
def encodeOption : TcpOption → Bytes
  | .mss v => [kindMss, 4, UInt8.ofNat (v.toNat / 256), UInt8.ofNat v.toNat]
  | .windowScale c => [kindWindowScale, 3, c]
  | .sackPermitted => [kindSackPermitted, 2]
  | .sack bs => kindSack :: UInt8.ofNat (2 + 8 * bs.length) :: sackBytes bs
  | .timestamps v e => kindTimestamps :: 10 :: (be4 v ++ be4 e)
  | .unknown k d => k :: UInt8.ofNat (2 + d.length) :: d

/-- An option has an encoding that decodes as itself: a SACK option has at
least one block (RFC 2018 §3, length 8n+2), an option of another kind is
not one of the kinds this decoder knows (else it is read as that kind), and
the length fits its octet. -/
def OptionEncodable : TcpOption → Prop
  | .sack bs => bs ≠ [] ∧ 2 + 8 * bs.length < 256
  | .unknown k d =>
      k ≠ kindEol ∧ k ≠ kindNop ∧ k ≠ kindMss ∧ k ≠ kindWindowScale ∧ k ≠ kindSackPermitted ∧
      k ≠ kindSack ∧ k ≠ kindTimestamps ∧ 2 + d.length < 256
  | _ => True

theorem sackBlocks_sackBytes (bs : List SackBlock) :
    sackBlocks (sackBytes bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b r ih =>
    obtain ⟨l, rr⟩ := b
    simp only [sackBytes, be4, List.cons_append, List.nil_append, sackBlocks, ih, List.cons.injEq,
      SackBlock.mk.injEq, and_true]
    have hl := l.toNat_lt
    have hr := rr.toNat_lt
    simp only [be32At, be16At, byteAt, List.getD_cons_succ, List.getD_cons_zero]
    rw [be32_of _ hl, be32_of _ hr]
    exact ⟨UInt32.ofNat_toNat, UInt32.ofNat_toNat⟩

/-- An option with a length field: kind `k`, length 2 + the data, the data. -/
theorem parseOptions_kld (k : UInt8) (d rest : Bytes) (hk0 : k ≠ kindEol) (hk1 : k ≠ kindNop)
    (hlen : 2 + d.length < 256) (hw : wrongLength k (2 + d.length) = false) :
    parseOptions (k :: UInt8.ofNat (2 + d.length) :: (d ++ rest)) =
      match parseOptions rest with
      | .ok os => .ok (decodeOption k d :: os)
      | .error e => .error e := by
  rw [parseOptions.eq_3]
  have hl : (UInt8.ofNat (2 + d.length)).toNat = 2 + d.length := by
    rw [u8]
    omega
  simp only [hk0, hk1, ↓reduceIte, hl, hw, Bool.false_eq_true, List.length_append,
    show 2 + d.length - 2 = d.length by omega, List.drop_left, List.take_left]
  split
  · omega
  · rfl

/-- Reading an option's encoding gives the option, then the rest. -/
theorem parseOptions_encodeOption (o : TcpOption) (ho : OptionEncodable o) (rest : Bytes) :
    parseOptions (encodeOption o ++ rest) =
      match parseOptions rest with
      | .ok os => .ok (o :: os)
      | .error e => .error e := by
  cases o with
  | mss v =>
    have hv := v.toNat_lt
    have h := parseOptions_kld kindMss [UInt8.ofNat (v.toNat / 256), UInt8.ofNat v.toNat] rest
      (by decide) (by decide) (by simp) rfl
    have hd : decodeOption kindMss [UInt8.ofNat (v.toNat / 256), UInt8.ofNat v.toNat] = .mss v := by
      simp only [decodeOption, ↓reduceIte, be16At, byteAt, List.getD_cons_succ, List.getD_cons_zero]
      rw [be16_of _ hv, UInt16.ofNat_toNat]
    rw [hd] at h
    exact h
  | windowScale c =>
    have h := parseOptions_kld kindWindowScale [c] rest (by decide) (by decide) (by simp) rfl
    have hd : decodeOption kindWindowScale [c] = .windowScale c := by
      unfold decodeOption
      simp [kindMss, kindWindowScale]
    rw [hd] at h
    exact h
  | sackPermitted =>
    have h := parseOptions_kld kindSackPermitted [] rest (by decide) (by decide) (by simp) rfl
    have hd : decodeOption kindSackPermitted [] = .sackPermitted := by
      unfold decodeOption
      simp [kindMss, kindWindowScale, kindSackPermitted]
    rw [hd] at h
    exact h
  | sack bs =>
    obtain ⟨hne, hlt⟩ := ho
    have hlen : 2 + (sackBytes bs).length < 256 := by simpa using hlt
    have hw : wrongLength kindSack (2 + (sackBytes bs).length) = false := by
      have : 1 ≤ bs.length := List.length_pos_iff.mpr hne
      simp only [wrongLength, lengthRule, kindMss, kindWindowScale, kindSackPermitted, kindTimestamps,
        kindSack, sackBytes_length]
      simp
      omega
    have h := parseOptions_kld kindSack (sackBytes bs) rest (by decide) (by decide) hlen hw
    have hd : decodeOption kindSack (sackBytes bs) = .sack bs := by
      unfold decodeOption
      simp only [kindMss, kindWindowScale, kindSackPermitted, kindSack]
      simp only [show ¬((5 : UInt8) = 2) by decide, show ¬((5 : UInt8) = 3) by decide,
        show ¬((5 : UInt8) = 4) by decide, ↓reduceIte, sackBlocks_sackBytes bs]
    rw [hd] at h
    simp only [encodeOption, sackBytes_length] at h ⊢
    exact h
  | timestamps v e =>
    have hv := v.toNat_lt
    have he := e.toNat_lt
    have h := parseOptions_kld kindTimestamps (be4 v ++ be4 e) rest (by decide) (by decide)
      (by simp [be4]) rfl
    have hd : decodeOption kindTimestamps (be4 v ++ be4 e) = .timestamps v e := by
      unfold decodeOption
      simp only [kindMss, kindWindowScale, kindSackPermitted, kindSack, kindTimestamps]
      simp only [show ¬((8 : UInt8) = 2) by decide, show ¬((8 : UInt8) = 3) by decide,
        show ¬((8 : UInt8) = 4) by decide, show ¬((8 : UInt8) = 5) by decide, ↓reduceIte]
      simp only [be4, be32At, be16At, byteAt, List.cons_append, List.nil_append, List.getD_cons_succ,
        List.getD_cons_zero]
      rw [be32_of _ hv, be32_of _ he, UInt32.ofNat_toNat, UInt32.ofNat_toNat]
    rw [hd, show (2 + (be4 v ++ be4 e).length) = 10 from by simp [be4]] at h
    simp only [encodeOption, List.append_assoc] at h ⊢
    exact h
  | unknown k d =>
    obtain ⟨h0, h1, h2, h3, h4, h5, h8, hlen⟩ := ho
    have hw : wrongLength k (2 + d.length) = false := by
      simp [wrongLength, lengthRule, h2, h3, h4, h5, h8]
    have h := parseOptions_kld k d rest h0 h1 hlen hw
    have hd : decodeOption k d = .unknown k d := by
      simp [decodeOption, h2, h3, h4, h5, h8]
    rw [hd] at h
    simp only [encodeOption, List.cons_append]
    exact h

/-- The options one after another. -/
def optionBytes (os : List TcpOption) : Bytes := os.flatMap encodeOption

/-- The option area: the options, then zeros to a 32-bit boundary (RFC 793
§3.1, "The padding is composed of zeros"). -/
def optionAreaOf (os : List TcpOption) : Bytes :=
  optionBytes os ++ List.replicate ((4 - (optionBytes os).length % 4) % 4) 0

theorem optionAreaOf_length_mod (os : List TcpOption) : (optionAreaOf os).length % 4 = 0 := by
  simp only [optionAreaOf, List.length_append, List.length_replicate]
  omega

/-- Zero padding reads as the end of the option list. -/
theorem parseOptions_zeros (n : Nat) : parseOptions (List.replicate n 0) = .ok [] :=
  match n with
  | 0 => by rw [List.replicate_zero, parseOptions.eq_1]
  | 1 => by
    rw [show List.replicate 1 (0 : UInt8) = [0] from rfl, parseOptions.eq_2]
    simp [kindEol]
  | m + 2 => by
    rw [List.replicate_succ, List.replicate_succ, parseOptions.eq_3]
    simp [kindEol]

/-- The option area reads back as the options. -/
theorem parseOptions_optionAreaOf (os : List TcpOption) (ho : ∀ o ∈ os, OptionEncodable o) :
    parseOptions (optionAreaOf os) = .ok os := by
  unfold optionAreaOf optionBytes
  generalize ((4 - (os.flatMap encodeOption).length % 4) % 4) = n
  induction os with
  | nil => simpa using parseOptions_zeros n
  | cons o r ih =>
    rw [List.flatMap_cons, List.append_assoc,
      parseOptions_encodeOption o (ho o (List.mem_cons_self ..)),
      ih (fun o' h' => ho o' (List.mem_cons_of_mem _ h'))]

/-! ## The segment -/

/-- The options have encodings and the option area fits the 40 octets a
Data Offset of 15 leaves (RFC 9293 §3.1). -/
def OptionsEncodable (os : List TcpOption) : Prop :=
  (∀ o ∈ os, OptionEncodable o) ∧ (optionAreaOf os).length ≤ 40

/-- The header `encode` writes with checksum field `c`: the segment's
fields, the Data Offset counting the option area, reserved bits zero. -/
def frame (s : Segment) (c : UInt16) : Header :=
  { s.header with dataOffset := 5 + (optionAreaOf s.options).length / 4, reserved := 0, checksum := c }

/-- The octets with a zero checksum field, over which the checksum is
computed. -/
def raw (s : Segment) : Bytes := headerBytes (frame s 0) ++ optionAreaOf s.options ++ s.data

/-- The checksum: "the 16-bit ones' complement of the ones' complement sum
of all 16-bit words in the header and text", with the pseudo-header (RFC
9293 §3.1, MUST-2). -/
def checksumOf (net : Network) (s : Segment) : UInt16 := UInt16.ofNat (computedChecksum net (raw s))

/-- The segment as sent: `s` with its framing fields. -/
def sent (net : Network) (s : Segment) : Segment := { s with header := frame s (checksumOf net s) }

/-- The segment's octets (RFC 9293 §3.1, Figure 1). -/
def encode (net : Network) (s : Segment) : Bytes :=
  headerBytes (frame s (checksumOf net s)) ++ optionAreaOf s.options ++ s.data

/-- `sent` changes only the framing fields: everything else is `s`. -/
theorem sent_same (net : Network) (s : Segment) :
    (sent net s).options = s.options ∧ (sent net s).data = s.data ∧
    (sent net s).header.srcPort = s.header.srcPort ∧ (sent net s).header.dstPort = s.header.dstPort ∧
    (sent net s).header.seq = s.header.seq ∧ (sent net s).header.ack = s.header.ack ∧
    (sent net s).header.flags = s.header.flags ∧ (sent net s).header.window = s.header.window ∧
    (sent net s).header.urgent = s.header.urgent ∧ (sent net s).header.reserved = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem computedChecksum_lt (net : Network) (bs : Bytes) : computedChecksum net bs < 65536 := by
  unfold computedChecksum onesComplement
  omega

/-- Clearing the checksum field of the encoding gives the octets the checksum
was computed over. -/
theorem zero_encode (net : Network) (s : Segment) :
    zeroChecksumField (encode net s) = zeroChecksumField (raw s) := by
  simp [zeroChecksumField, encode, raw, headerBytes, frame, List.set]

theorem encode_length (net : Network) (s : Segment) :
    (encode net s).length = 20 + (optionAreaOf s.options).length + s.data.length := by
  simp [encode, Nat.add_assoc]

theorem raw_length (s : Segment) :
    (raw s).length = 20 + (optionAreaOf s.options).length + s.data.length := by
  simp [raw, Nat.add_assoc]

theorem computed_encode (net : Network) (s : Segment) :
    computedChecksum net (encode net s) = computedChecksum net (raw s) := by
  unfold computedChecksum
  rw [zero_encode, encode_length, raw_length]

/-- **Encoding then decoding gives back the segment.** For a segment whose
options have encodings and whose octets fit the IP layer, `encode` writes a
correct encoding (`Encodes`: strict decoding, reserved bits zero, the
computed checksum) of the segment it sends, which is `s` in every field but
the framing ones (`sent_same`). -/
theorem encode_encodes (net : Network) (s : Segment) (ho : OptionsEncodable s.options)
    (hlen : 20 + (optionAreaOf s.options).length + s.data.length ≤ maxSegmentLen net) :
    Encodes net (sent net s) (encode net s) := by
  obtain ⟨hos, h40⟩ := ho
  have hmod := optionAreaOf_length_mod s.options
  have hoff : 5 + (optionAreaOf s.options).length / 4 < 16 := by omega
  have hph : parseHeader (encode net s) = frame s (checksumOf net s) := by
    unfold encode
    rw [List.append_assoc]
    exact parseHeader_headerBytes _ _ hoff (by simp [frame])
  have hhl : headerLen (encode net s) = 20 + (optionAreaOf s.options).length := by
    unfold headerLen byteAt
    simp only [encode, headerBytes, frame, List.cons_append, List.getD_cons_succ, List.getD_cons_zero]
    rw [u8]
    omega
  have harea : optionArea (encode net s) = optionAreaOf s.options := by
    unfold optionArea
    rw [hhl]
    simp only [encode, fixedHeaderLen, List.append_assoc]
    rw [List.drop_left' (headerBytes_length _), Nat.add_sub_cancel_left, List.take_left' rfl]
  have hpay : payload (encode net s) = s.data := by
    unfold payload
    rw [hhl]
    simp only [encode]
    rw [List.drop_left' (by simp)]
  have hck : (parseHeader (encode net s)).checksum.toNat = computedChecksum net (encode net s) := by
    rw [hph, computed_encode]
    simp only [frame, checksumOf]
    exact UInt16.toNat_ofNat_of_lt' (computedChecksum_lt net (raw s))
  refine ⟨?_, rfl, by rw [hck]; simp [onesEq]⟩
  apply (Wire.decode_ok_iff net (encode net s) (sent net s)).2
  have hl := encode_length net s
  refine ⟨by unfold fixedHeaderLen; omega, by omega, by rw [hph]; simp [frame], by rw [hph]; simp [frame]; omega,
    ?_, s.options, by rw [harea]; exact parseOptions_optionAreaOf _ hos, ?_⟩
  · unfold checksumOk
    rw [hck]
    simp [onesEq]
  · rw [hph, hpay]
    rfl

/-- The decoder gives back the segment `encode` wrote. -/
theorem decode_encode (net : Network) (s : Segment) (ho : OptionsEncodable s.options)
    (hlen : 20 + (optionAreaOf s.options).length + s.data.length ≤ maxSegmentLen net) :
    decode net (encode net s) = .ok (sent net s) :=
  (encode_encodes net s ho hlen).1

/-- A segment that already has its framing fields (the Data Offset of its
options, reserved bits zero, the computed checksum) is sent as itself:
encoding then decoding gives back exactly `s`. -/
theorem decode_encode_framed (net : Network) (s : Segment) (ho : OptionsEncodable s.options)
    (hlen : 20 + (optionAreaOf s.options).length + s.data.length ≤ maxSegmentLen net)
    (hf : s.header = frame s (checksumOf net s)) :
    decode net (encode net s) = .ok s := by
  rw [decode_encode net s ho hlen]
  unfold sent
  rw [← hf]

end TcpProtoSpec.WireRoundTrip
