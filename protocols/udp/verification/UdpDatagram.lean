import FictionetProtoUdp
import CodecMeaning.Checksum
import UdpRfc

/-! # Whole UDP datagrams against RFC 768

The top theorems of `protocols/udp/src/datagram.rs`, each stated as the
translated Rust (`FictionetProtoUdp`) meeting the UDP spec (`rfc/udp`,
`UdpProtoSpec`) directly. As in `UdpRfc`, the maps between translated values
and the spec's are written inside each statement through local notations,
which leave no constant behind, and the translated addresses are tied to the
spec's by a hypothesis in each statement.

* `read_rfc`: `read` accepts exactly the octets whose header is present and
  whose Length is consistent with them (`LengthOk`). What it gives is the
  spec's header, the datagram's octets (`datagramBytes`) and its data
  (`datagramData`). Each refusal is a discard the receive rules allow
  (`RejectAllowed`) in every receive context.
* `computed_rfc`: `computed` is the spec's `computedChecksum`: the Internet
  checksum of the pseudo-header and the datagram with its Checksum field
  zero.
* `transmitted_rfc`: `transmitted` is the spec's `transmittedChecksum`.
* `verify_rfc`: on a datagram `read` gives, `verify` is the spec's
  `ChecksumMatches`, and a nonzero field it refuses is a discard the receive
  rules allow (`checksumMismatch`).
* `write_rfc`: `write` succeeds exactly for a datagram that fits the header
  (`Datagram.Fits`) and has room for one, and what it writes is an allowed
  encoding (`Encodes`) whenever it omits the checksum only where the send
  rules allow it (`MayOmitChecksum`). -/

open Aeneas Aeneas.Std Result fictionet_proto_udp

namespace UdpDatagram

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

set_option quotPrecheck false in
/-- The translated addresses are the spec's: the same family, the same
octets. -/
local notation:max "same " a:max addrs:max =>
  match a, addrs with
  | datagram.Addresses.V4 s d, Udp.IpAddrs.v4 s' d' _ _ => octs s.val = s' ∧ octs d.val = d'
  | datagram.Addresses.V6 s d, Udp.IpAddrs.v6 s' d' _ _ => octs s.val = s' ∧ octs d.val = d'
  | _, _ => False

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

/-! ## Octets -/

theorem toWire_octs : ∀ l : List U8, Udp.toWire (octs l) = l
  | [] => rfl
  | b :: l => by
    show (⟨(⟨b.bv⟩ : UInt8).toBitVec⟩ : U8) :: Udp.toWire (octs l) = b :: l
    rw [toWire_octs l]

theorem toWire_append (a b : Udp.Bytes) : Udp.toWire (a ++ b) = Udp.toWire a ++ Udp.toWire b :=
  List.map_append ..

/-! ## Reading a datagram -/

/-- The spec's verdict on octets whose header read is refused: no header is
present with a consistent Length. -/
theorem no_header_of_error (b : Udp.Bytes) (e : Udp.RecvError) (he : Udp.decodeHeader b = .error e) :
    ¬ ∃ h, Udp.parseHeader b = some h ∧ Udp.LengthOk b h := by
  rintro ⟨h, hp, hl8, -⟩
  have := (Udp.decodeHeader_ok b h).2 ⟨hp, hl8⟩
  rw [he] at this
  cases this

theorem slice_zero (l : List U8) (n : Nat) : l.slice 0 n = l.take n := by
  simp [List.slice]

theorem slice_eq (l : List U8) (a n : Nat) : l.slice a n = (l.take n).drop a := by
  simp [List.slice, List.drop_take]

/-- What `read` gives, in the spec's terms. -/
theorem read_spec (s : Slice U8) :
    datagram.read s ⦃ r =>
      match r with
      | .Ok d => Udp.parseHeader (octs s.val) = some (spec d.header) ∧
          Udp.LengthOk (octs s.val) (spec d.header) ∧
          octs d.octets.val = Udp.datagramBytes (octs s.val) (spec d.header) ∧
          octs d.data.val = Udp.datagramData (octs s.val) (spec d.header)
      | .Err e => (¬ ∃ h, Udp.parseHeader (octs s.val) = some h ∧
            Udp.LengthOk (octs s.val) h) ∧
          ∀ ctx, Udp.RejectAllowed ctx (octs s.val) (match e with
            | .Short => .truncatedHeader
            | .Length => .lengthBelowMinimum
            | .Exceeds => .lengthExceedsPayload) ⦄ := by
  obtain ⟨r, hr, hm⟩ := UdpRfc.parse_rfc s
  unfold datagram.read
  have hsl : (octs s.val).length = s.length := by simp
  rcases r with ⟨h, rest⟩ | e
  · obtain ⟨hd, -⟩ := hm
    obtain ⟨hp, hl8⟩ := (Udp.decodeHeader_ok _ _).1 hd
    have hlen : (core.convert.num.FromUsizeU16.from (core.num.U16.from_be_bytes h.length)).val =
        (spec h).length := core.convert.num.FromUsizeU16.from_val_eq _
    rw [hr]
    simp only [bind_ok, fictionet_pz.byteorder.U16.get, lift]
    show (if Slice.len s < core.convert.num.FromUsizeU16.from (core.num.U16.from_be_bytes h.length)
      then _ else _) ⦃ _ ⦄
    split
    · rename_i hlt
      have hx : s.length < (spec h).length := by rw [← hlen]; scalar_tac
      simp only [WP.spec_ok]
      refine ⟨?_, fun ctx => ⟨spec h, hp, by omega⟩⟩
      rintro ⟨h', hp', -, hle⟩
      rw [hp] at hp'
      cases hp'
      omega
    · rename_i hlt
      have hge : (spec h).length ≤ s.length := by
        have : ¬ s.length < (spec h).length := by rw [← hlen]; scalar_tac
        omega
      have h8 : Udp.headerLen ≤ (spec h).length := hl8
      simp only [Udp.headerLen] at h8
      have hH : udp.HEADER_LEN.val ≤
          (core.convert.num.FromUsizeU16.from (core.num.U16.from_be_bytes h.length)).val := by
        rw [hlen]; simp only [udp.HEADER_LEN]; simpa using h8
      have hE : (core.convert.num.FromUsizeU16.from (core.num.U16.from_be_bytes h.length)).val ≤
          s.length := by rw [hlen]; exact hge
      step as ⟨o, ho, ho2⟩
      step as ⟨d, hd', hd2⟩
      refine ⟨hp, ⟨hl8, by omega⟩, ?_, ?_⟩
      · rw [ho, slice_zero, hlen, List.map_take]
        rfl
      · rw [hd', slice_eq, hlen, List.map_drop, List.map_take]
        simp only [Udp.datagramData, Udp.datagramBytes, udp.HEADER_LEN, Udp.headerLen]
        rfl
  · cases e
    · rw [hr, bind_ok]
      dsimp only
      rw [WP.spec_ok]
      exact ⟨no_header_of_error _ _ hm, fun ctx => Udp.decodeHeader_rejects _ _ hm ctx⟩
    · rw [hr, bind_ok]
      dsimp only
      rw [WP.spec_ok]
      exact ⟨no_header_of_error _ _ hm, fun ctx => Udp.decodeHeader_rejects _ _ hm ctx⟩

/-- `read` accepts exactly the octets IP delivered whose header is present
and whose Length is at least eight and at most the octets present
(`LengthOk`, RFC 768 Format and Fields). It gives the spec's header, the
first Length octets (`datagramBytes`: "Length is the length in octets of
this user datagram including this header and the data") and the data after
the header (`datagramData`). Each refusal is a discard the receive rules
allow in every receive context: `Short` is `truncatedHeader`, `Length` is
`lengthBelowMinimum`, `Exceeds` is `lengthExceedsPayload`. -/
theorem read_rfc (s : Slice U8) :
    ∃ r, datagram.read s = ok r ∧
      match r with
      | .Ok d => Udp.parseHeader (octs s.val) = some (spec d.header) ∧
          Udp.LengthOk (octs s.val) (spec d.header) ∧
          octs d.octets.val = Udp.datagramBytes (octs s.val) (spec d.header) ∧
          octs d.data.val = Udp.datagramData (octs s.val) (spec d.header)
      | .Err e => (¬ ∃ h, Udp.parseHeader (octs s.val) = some h ∧
            Udp.LengthOk (octs s.val) h) ∧
          ∀ ctx, Udp.RejectAllowed ctx (octs s.val) (match e with
            | .Short => .truncatedHeader
            | .Length => .lengthBelowMinimum
            | .Exceeds => .lengthExceedsPayload) :=
  ok_of_spec (read_spec s)

/-! ## The checksum -/

/-- The spec's pseudo-header, in translated octets. -/
def pseudoBytes : datagram.Addresses → Nat → List U8
  | .V4 s d, len => s.val ++ d.val ++ [0#u8, 17#u8] ++ Wire.beBytes 2 len
  | .V6 s d, len => s.val ++ d.val ++ Wire.beBytes 4 len ++ [0#u8, 0#u8, 0#u8, 17#u8]

theorem pseudoBytes_spec (a : datagram.Addresses) (addrs : Udp.IpAddrs) (ha : same a addrs)
    (len : Nat) : Udp.toWire (Udp.pseudoHeader addrs len) = pseudoBytes a len := by
  match a, addrs, ha with
  | .V4 s d, .v4 s' d' _ _, ⟨hs, hd⟩ =>
    subst hs hd
    simp only [Udp.pseudoHeader, toWire_append, toWire_octs, Udp.toWire_beBytes, pseudoBytes]
    rfl
  | .V6 s d, .v6 s' d' _ _, ⟨hs, hd⟩ =>
    subst hs hd
    simp only [Udp.pseudoHeader, toWire_append, toWire_octs, Udp.toWire_beBytes, pseudoBytes]
    rfl

theorem pseudoBytes_even (a : datagram.Addresses) (len : Nat) :
    (pseudoBytes a len).length % 2 = 0 := by
  cases a <;> simp [pseudoBytes, Wire.beBytes]

theorem not_val (x : Std.U16) : (~~~x).val = 65535 - x.val := by
  show (~~~x.bv).toNat = _
  rw [BitVec.toNat_not]; rfl

theorem onesSum_le (l : List U8) : Wire.onesSum l ≤ 65535 := by
  have := Wire.foldCarries_lt (Wire.words16 l).sum
  unfold Wire.onesSum
  omega

/-- `~~~internet` of octets is their one's complement sum. -/
theorem sum_spec (bytes : Slice U8) :
    (do let v ← fictionet_codec.checksum.internet bytes; ok (~~~v)) ⦃ v =>
      v.val = Wire.onesSum bytes.val ⦄ := by
  obtain ⟨v, hv, hc⟩ := ok_of_spec (CodecMeaning.internet_spec bytes)
  rw [hv, bind_ok, WP.spec_ok, not_val, hc, Wire.internetChecksum]
  have := onesSum_le bytes.val
  omega

/-- The digits of a length cut to 32 bits are its digits. -/
theorem beBytes_four_mod (n : Nat) : Wire.beBytes 4 (n % 4294967296) = Wire.beBytes 4 n := by
  have := Wire.beBytes_beNat.beBytes_mod 4 n
  simpa using this

/-- `~~~internet` of a slice holding `L` is the one's complement sum of `L`. -/
theorem sum_of (s : Slice U8) (L : List U8) (h : s.val = L) :
    (do let v ← fictionet_codec.checksum.internet s; ok (~~~v)) ⦃ v =>
      v.val = Wire.onesSum L ⦄ := by
  subst h
  exact sum_spec s

/-- The four octets of a length cut to 32 bits, most significant first. -/
theorem len_bytes (n : Usize) :
    List.map (@UScalar.mk UScalarTy.U8) (UScalar.cast .U32 n).bv.toBEBytes =
      Wire.beBytes 4 n.val := by
  have hb := CodecMeaning.u32_to_be_bytes (UScalar.cast .U32 n)
  have hs := core.num.U32.to_be_bytes.step_spec (UScalar.cast .U32 n)
  simp only [lift, WP.spec_ok] at hs
  rw [← hs, hb, UScalar.cast_val_eq]
  exact beBytes_four_mod n.val

theorem four_cons (l : List U8) (h : l.length = 4) (t : List U8) :
    l[0]'(by omega) :: l[1]'(by omega) :: l[2]'(by omega) :: l[3]'(by omega) :: t = l ++ t := by
  match l, h with
  | [_, _, _, _], _ => rfl

theorem six_cons (l : List U8) (h : 6 ≤ l.length) (t : List U8) :
    l[0]'(by omega) :: l[1]'(by omega) :: l[2]'(by omega) :: l[3]'(by omega) ::
      l[4]'(by omega) :: l[5]'(by omega) :: t = l.take 6 ++ t := by
  match l, h with
  | _ :: _ :: _ :: _ :: _ :: _ :: _, _ => rfl

theorem sixteen_cons (l : List U8) (h : l.length = 16) (t : List U8) :
    l[0]'(by omega) :: l[1]'(by omega) :: l[2]'(by omega) :: l[3]'(by omega) ::
      l[4]'(by omega) :: l[5]'(by omega) :: l[6]'(by omega) :: l[7]'(by omega) ::
      l[8]'(by omega) :: l[9]'(by omega) :: l[10]'(by omega) :: l[11]'(by omega) ::
      l[12]'(by omega) :: l[13]'(by omega) :: l[14]'(by omega) :: l[15]'(by omega) :: t =
      l ++ t := by
  match l, h with
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => rfl

/-- The octets `quad_be` sums: equal modulo 65535 to the sum of their two 16-bit
words. -/
theorem quad_be_spec (b : Std.Array U8 4#usize) :
    datagram.quad_be b ⦃ v =>
      v.val % 65535 = (Wire.words16 b.val).sum % 65535 ∧ v.val < 4294967296 ⦄ := by
  unfold datagram.quad_be
  simp only [lift, bind_ok, WP.spec_ok]
  have h0 : b.val.length = 4 := by simp
  match hb : b.val, h0 with
  | [b0, b1, b2, b3], _ =>
    have hb0 : b0.val < 256 := by scalar_tac
    have hb1 : b1.val < 256 := by scalar_tac
    have hb2 : b2.val < 256 := by scalar_tac
    have hb3 : b3.val < 256 := by scalar_tac
    have hu : (core.num.U32.from_be_bytes b).val = Wire.beNat b.val :=
      CodecMeaning.u32_from_be_bytes b
    have hcast : (UScalar.cast UScalarTy.U64 (core.num.U32.from_be_bytes b)).val =
        (core.num.U32.from_be_bytes b).val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by scalar_tac)
    rw [hcast, hu, hb]
    simp only [Wire.beNat, Wire.words16, List.foldl_cons, List.foldl_nil, List.sum_cons,
      List.sum_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
    omega

/-- Sixteen octets summed as four 32-bit big-endian words: equal modulo 65535 to
the sum of their eight 16-bit words. -/
theorem quads16_be_spec (b : Std.Array U8 16#usize) :
    datagram.quads16_be b ⦃ v =>
      v.val % 65535 = (Wire.words16 b.val).sum % 65535 ∧ v.val < 17179869184 ⦄ := by
  unfold datagram.quads16_be
  have h0 : b.val.length = 16 := by simp
  match hb : b.val, h0 with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15], _ =>
    step*
    step with quad_be_spec (Array.make 4#usize [i, i1, i2, i3]) as ⟨q0, hq0m, hq0b⟩
    step*
    step with quad_be_spec (Array.make 4#usize [i5, i6, i7, i8]) as ⟨q1, hq1m, hq1b⟩
    step as ⟨s1, hs1⟩
    step*
    step with quad_be_spec (Array.make 4#usize [i11, i12, i13, i14]) as ⟨q2, hq2m, hq2b⟩
    step as ⟨s2, hs2⟩
    step*
    step with quad_be_spec (Array.make 4#usize [i17, i18, i19, i20]) as ⟨q3, hq3m, hq3b⟩
    step as ⟨s3, hs3⟩
    simp only [hb, List.getElem_cons_zero, List.getElem_cons_succ] at i_post i1_post i2_post i3_post
    simp only [hb, List.getElem_cons_zero, List.getElem_cons_succ] at i5_post i6_post i7_post i8_post
    simp only [hb, List.getElem_cons_zero, List.getElem_cons_succ] at i11_post i12_post i13_post i14_post
    simp only [hb, List.getElem_cons_zero, List.getElem_cons_succ] at i17_post i18_post i19_post i20_post
    rw [i_post, i1_post, i2_post, i3_post] at hq0m
    rw [i5_post, i6_post, i7_post, i8_post] at hq1m
    rw [i11_post, i12_post, i13_post, i14_post] at hq2m
    rw [i17_post, i18_post, i19_post, i20_post] at hq3m
    simp only [Array.make, Array.from_val, Wire.words16, List.sum_cons, List.sum_nil,
      Nat.add_zero] at hq0m hq1m hq2m hq3m ⊢
    omega

theorem words16_be2 (n : Nat) :
    (Wire.words16 (Wire.beBytes 2 n)).sum = n % 65536 := by
  simp only [Wire.beBytes, Wire.words16, List.sum_cons, List.sum_nil, Nat.add_zero,
    Nat.reducePow, Nat.div_one, Wire.byte_val]
  omega

theorem words16_be4 (n : Nat) :
    (Wire.words16 (Wire.beBytes 4 n)).sum % 65535 = (n % 4294967296) % 65535 := by
  simp only [Wire.beBytes, Wire.words16, List.sum_cons, List.sum_nil, Nat.add_zero,
    Nat.reducePow, Nat.div_one, Wire.byte_val]
  have h1 : n / 4294967296 = n / 16777216 / 256 := by rw [Nat.div_div_eq_div_mul]
  have h2 : n / 16777216 = n / 65536 / 256 := by rw [Nat.div_div_eq_div_mul]
  have h3 : n / 65536 = n / 256 / 256 := by rw [Nat.div_div_eq_div_mul]
  omega

/-- What `pseudo_sum` gives: a positive number equal modulo 65535 to the sum of
the pseudo-header's 16-bit words. -/
theorem pseudo_sum_spec (a : datagram.Addresses) (len : Usize) :
    datagram.pseudo_sum a len ⦃ v =>
      v.val % 65535 = (Wire.words16 (pseudoBytes a len.val)).sum % 65535 ∧
      0 < v.val ∧ 0 < (Wire.words16 (pseudoBytes a len.val)).sum ∧
      v.val < 40000000000 ⦄ := by
  unfold datagram.pseudo_sum
  cases a with
  | V4 source destination =>
    step with quad_be_spec source as ⟨q0, hq0m, hq0b⟩
    step with quad_be_spec destination as ⟨q1, hq1m, hq1b⟩
    step as ⟨s1, hs1⟩
    simp only [lift, bind_ok]
    have hp : (UScalar.cast UScalarTy.U64 datagram.PROTOCOL).val = 17 := by
      simp [datagram.PROTOCOL]
    step as ⟨s2, hs2⟩
    have hl : (UScalar.cast UScalarTy.U64 (UScalar.cast UScalarTy.U16 len)).val =
        len.val % 65536 := by
      rw [UScalar.cast_val_eq, UScalar.cast_val_eq]
      norm_num
      omega
    step as ⟨s3, hs3⟩
    have hw : (Wire.words16 (pseudoBytes (.V4 source destination) len.val)).sum =
        (Wire.words16 source.val).sum + (Wire.words16 destination.val).sum +
        17 + len.val % 65536 := by
      simp only [pseudoBytes]
      rw [Wire.words16_sum_append _ _ (by simp),
        Wire.words16_sum_append _ _ (by simp),
        Wire.words16_sum_append _ _ (by simp),
        words16_be2]
      simp [Wire.words16]
    rw [hw]
    refine ⟨by omega, by omega, by omega, by omega⟩
  | V6 source destination =>
    step with quads16_be_spec source as ⟨q0, hq0m, hq0b⟩
    step with quads16_be_spec destination as ⟨q1, hq1m, hq1b⟩
    step as ⟨s1, hs1⟩
    simp only [lift, bind_ok]
    have hp : (UScalar.cast UScalarTy.U64 datagram.PROTOCOL).val = 17 := by
      simp [datagram.PROTOCOL]
    step as ⟨s2, hs2⟩
    have hl : (UScalar.cast UScalarTy.U64 (UScalar.cast UScalarTy.U32 len)).val =
        len.val % 4294967296 := by
      rw [UScalar.cast_val_eq, UScalar.cast_val_eq]
      norm_num
      omega
    step as ⟨s3, hs3⟩
    have hw : (Wire.words16 (pseudoBytes (.V6 source destination) len.val)).sum =
        (Wire.words16 source.val).sum + (Wire.words16 destination.val).sum +
        (Wire.words16 (Wire.beBytes 4 len.val)).sum + 17 := by
      simp only [pseudoBytes]
      rw [Wire.words16_sum_append _ _ (by simp [Wire.beBytes]),
        Wire.words16_sum_append _ _ (by simp),
        Wire.words16_sum_append _ _ (by simp)]
      simp [Wire.words16]
    have h4 := words16_be4 len.val
    rw [hw]
    refine ⟨by omega, by omega, by omega, by omega⟩

/-- What `begin` gives: a checksum state holding the pseudo-header and header
with a zero Checksum field. -/
theorem begin_spec (a : datagram.Addresses) (src dst : Std.U16) (len : Usize) :
    datagram.begin a src dst len ⦃ s =>
      CodecMeaning.Holds s
        (pseudoBytes a len.val ++ Wire.beBytes 2 src.val ++ Wire.beBytes 2 dst.val ++
          Wire.beBytes 2 (len.val % 65536) ++ [0#u8, 0#u8]) ⦄ := by
  unfold datagram.begin
  step with pseudo_sum_spec a len as ⟨p, hpm, hp0, hpw0, hpb⟩
  simp only [lift, bind_ok]
  have hs : (UScalar.cast UScalarTy.U64 src).val = src.val := by
    rw [UScalar.cast_val_eq]; norm_num; scalar_tac
  have hd : (UScalar.cast UScalarTy.U64 dst).val = dst.val := by
    rw [UScalar.cast_val_eq]; norm_num; scalar_tac
  have hl : (UScalar.cast UScalarTy.U64 (UScalar.cast UScalarTy.U16 len)).val =
      len.val % 65536 := by
    rw [UScalar.cast_val_eq, UScalar.cast_val_eq]; norm_num; omega
  have hsrc : src.val < 65536 := by scalar_tac
  have hdst : dst.val < 65536 := by scalar_tac
  step as ⟨i2, hi2⟩
  step as ⟨i4, hi4⟩
  step as ⟨i7, hi7⟩
  have heven : (pseudoBytes a len.val ++ Wire.beBytes 2 src.val ++ Wire.beBytes 2 dst.val ++
      Wire.beBytes 2 (len.val % 65536) ++ [0#u8, 0#u8]).length % 2 = 0 := by
    have := pseudoBytes_even a len.val
    simp [Wire.beBytes]
    omega
  have hw : (Wire.words16 (pseudoBytes a len.val ++ Wire.beBytes 2 src.val ++
      Wire.beBytes 2 dst.val ++ Wire.beBytes 2 (len.val % 65536) ++ [0#u8, 0#u8])).sum =
      (Wire.words16 (pseudoBytes a len.val)).sum + src.val + dst.val + len.val % 65536 := by
    have he := pseudoBytes_even a len.val
    rw [Wire.words16_sum_append _ _ (by simp [Wire.beBytes]; omega),
      Wire.words16_sum_append _ _ (by simp [Wire.beBytes]; omega),
      Wire.words16_sum_append _ _ (by simp [Wire.beBytes]; omega),
      Wire.words16_sum_append _ _ he,
      words16_be2, words16_be2, words16_be2,
      Nat.mod_eq_of_lt hsrc, Nat.mod_eq_of_lt hdst, Nat.mod_mod]
    simp [Wire.words16]
  apply CodecMeaning.holds_of_total i7 _ heven
  apply CodecMeaning.foldCarries_congr
  · rw [hw]; omega
  · rw [hw]; omega

/-- The spec's zeroed datagram is the first six octets, a zero field and the
octets after the header. -/
theorem zeroField_octs (l : List U8) :
    Udp.toWire (Udp.zeroChecksumField (octs l)) = l.take 6 ++ [0#u8, 0#u8] ++ l.drop 8 := by
  simp only [Udp.zeroChecksumField, toWire_append, ← List.map_take, ← List.map_drop, toWire_octs]
  rfl

/-- What `computed` gives: the Internet checksum of the pseudo-header, the
header with a zero Checksum field, and the data. -/
theorem computed_spec (a : datagram.Addresses) (o : Slice U8) (h8 : 8 ≤ o.length) :
    datagram.computed a o ⦃ c =>
      c.val = Wire.internetChecksum
        (pseudoBytes a o.length ++ o.val.take 6 ++ [0#u8, 0#u8] ++ o.val.drop 8) ⦄ := by
  have h8' : 8 ≤ o.val.length := h8
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rest, hl⟩ :
      ∃ b0 b1 b2 b3 b4 b5 b6 b7 rest,
        o.val = b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest := by
    match o.val, h8' with
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, _ =>
      exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, rest, rfl⟩
  unfold datagram.computed
  simp only [lift, bind_ok]
  step as ⟨x0, hx0⟩
  step as ⟨x1, hx1⟩
  step as ⟨x2, hx2⟩
  step as ⟨x3, hx3⟩
  step as ⟨x4, hx4⟩
  step as ⟨x5, hx5⟩
  step with pseudo_sum_spec a (Slice.len o) as ⟨p, hpm, hp0, hpw0, hpb⟩
  simp only [hl, List.getElem_cons_zero, List.getElem_cons_succ] at hx0 hx1 hx2 hx3 hx4 hx5
  subst x0 x1 x2 x3 x4 x5
  have hw0 : (core.convert.num.FromU64U16.from
      (core.num.U16.from_be_bytes (Array.make 2#usize [b0, b1]))).val = b0.val * 256 + b1.val := by
    rw [core.convert.num.FromU64U16.from_val_eq]; exact Pz.be16_val b0 b1
  have hw1 : (core.convert.num.FromU64U16.from
      (core.num.U16.from_be_bytes (Array.make 2#usize [b2, b3]))).val = b2.val * 256 + b3.val := by
    rw [core.convert.num.FromU64U16.from_val_eq]; exact Pz.be16_val b2 b3
  have hw2 : (core.convert.num.FromU64U16.from
      (core.num.U16.from_be_bytes (Array.make 2#usize [b4, b5]))).val = b4.val * 256 + b5.val := by
    rw [core.convert.num.FromU64U16.from_val_eq]; exact Pz.be16_val b4 b5
  have hlt0 : (core.convert.num.FromU64U16.from
      (core.num.U16.from_be_bytes (Array.make 2#usize [b0, b1]))).val < 65536 := by
    rw [core.convert.num.FromU64U16.from_val_eq]; scalar_tac
  have hlt1 : (core.convert.num.FromU64U16.from
      (core.num.U16.from_be_bytes (Array.make 2#usize [b2, b3]))).val < 65536 := by
    rw [core.convert.num.FromU64U16.from_val_eq]; scalar_tac
  have hlt2 : (core.convert.num.FromU64U16.from
      (core.num.U16.from_be_bytes (Array.make 2#usize [b4, b5]))).val < 65536 := by
    rw [core.convert.num.FromU64U16.from_val_eq]; scalar_tac
  step as ⟨i11, hi11⟩
  step as ⟨i12, hi12⟩
  step as ⟨i13, hi13⟩
  have hhead : (pseudoBytes a o.length ++ o.val.take 6 ++ [0#u8, 0#u8]).length % 2 = 0 := by
    have := pseudoBytes_even a o.length
    have h6 : (o.val.take 6).length = 6 := by rw [hl]; rfl
    simp only [List.length_append, h6, List.length_cons, List.length_nil]
    omega
  have hwords : (Wire.words16 (pseudoBytes a o.length ++ o.val.take 6 ++ [0#u8, 0#u8])).sum =
      (Wire.words16 (pseudoBytes a o.length)).sum +
        (b0.val * 256 + b1.val) + (b2.val * 256 + b3.val) + (b4.val * 256 + b5.val) := by
    have he := pseudoBytes_even a o.length
    have h6 : (o.val.take 6).length = 6 := by rw [hl]; rfl
    rw [Wire.words16_sum_append _ _ (by simp only [List.length_append, h6]; omega),
      Wire.words16_sum_append _ _ he, hl]
    simp only [List.take_succ_cons, List.take_zero, Wire.words16, List.sum_cons, List.sum_nil,
      Nat.add_zero]
    have h0 : (0#u8 : U8).val = 0 := rfl
    rw [h0]
    ring
  have hi13v : i13.val =
      p.val + (b0.val * 256 + b1.val) + (b2.val * 256 + b3.val) + (b4.val * 256 + b5.val) := by
    rw [hi13, hi12, hi11, hw0, hw1, hw2]
  step with CodecMeaning.holds_of_total i13 _ hhead (CodecMeaning.foldCarries_congr (by
    rw [hwords, hi13v]; simp only [Slice.len_val] at hpm; omega) (by
    rw [hwords, hi13v]; simp only [Slice.len_val] at hpw0; omega)) as ⟨sum, hsum⟩
  step as ⟨s, hs, _⟩
  · simp only [udp.HEADER_LEN]; scalar_tac
  step with CodecMeaning.run_spec sum s as ⟨_, sum1, _, hr2⟩
  have hs' : o.val.drop 8 = s.val := by rw [hs]; simp only [udp.HEADER_LEN]; rfl
  have hholds : CodecMeaning.Holds sum1
      (pseudoBytes a o.length ++ o.val.take 6 ++ [0#u8, 0#u8] ++ o.val.drop 8) := by
    rw [hs']
    exact hr2.symm ▸ CodecMeaning.holds_foldl s.val sum _ hsum
  exact CodecMeaning.value_holds sum1 _ hholds

/-- `computed` is the spec's checksum of a datagram (RFC 768 Fields; RFC
9293 3.1; RFC 8200 8.1): the 16-bit one's complement of the one's
complement sum of the pseudo-header of its addresses and Length, the header
with the Checksum field zero, and the data. -/
theorem computed_rfc (a : datagram.Addresses) (addrs : Udp.IpAddrs) (ha : same a addrs)
    (o : Slice U8) (h8 : Udp.headerLen ≤ o.length) :
    ∃ c, datagram.computed a o = ok c ∧
      c.val = Udp.computedChecksum addrs (octs o.val) := by
  have h8' : 8 ≤ o.length := h8
  refine ok_of_spec (WP.spec_mono (computed_spec a o h8') ?_)
  intro c hc
  rw [hc]
  unfold Udp.computedChecksum
  rw [toWire_append, pseudoBytes_spec a addrs ha, zeroField_octs, List.length_map]
  simp only [Slice.length, List.append_assoc]

/-- `transmitted` is the spec's Checksum field for a computed checksum: "If
the computed checksum is zero, it is transmitted as all ones" (RFC 768
Fields). -/
theorem transmitted_rfc (c : Std.U16) :
    ∃ x, datagram.transmitted c = ok x ∧ x.val = Udp.transmittedChecksum c.val := by
  unfold datagram.transmitted Udp.transmittedChecksum
  by_cases h : c = 0#u16
  · subst h
    exact ⟨_, rfl, rfl⟩
  · have hv : c.val ≠ 0 := by
      intro e
      exact h (UScalar.eq_of_val_eq (by simpa using e))
    simp only [h, ↓reduceIte, hv]
    exact ⟨_, rfl, rfl⟩

/-! ## Checking a received checksum -/

/-- The header read from the first Length octets is the header of the
octets IP delivered. -/
theorem parseHeader_take (b : Udp.Bytes) (n : Nat) (hn : 8 ≤ n) :
    Udp.parseHeader (b.take n) = Udp.parseHeader b := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n - 8, by omega⟩
  match b with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => rfl
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | [_, _, _, _, _, _, _] => rfl

/-- What `verify` answers: whether the Checksum field of the header in
`o` is the one a sender places. -/
theorem verify_spec (a : datagram.Addresses) (addrs : Udp.IpAddrs) (ha : same a addrs)
    (o : Slice U8) (h8 : Udp.headerLen ≤ o.length) :
    datagram.verify a o ⦃ b =>
      (b = true ↔ ∀ H, Udp.parseHeader (octs o.val) = some H →
        H.checksum = Udp.transmittedChecksum (Udp.computedChecksum addrs (octs o.val))) ⦄ := by
  have h8' : 8 ≤ o.val.length := h8
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rest, hl⟩ :
      ∃ b0 b1 b2 b3 b4 b5 b6 b7 rest, o.val = b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest := by
    match o.val, h8' with
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, _ =>
      exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, rest, rfl⟩
  unfold datagram.verify
  step as ⟨x6, hx6⟩
  step as ⟨x7, hx7⟩
  simp only [lift, bind_ok]
  simp only [hl, List.getElem_cons_succ, List.getElem_cons_zero] at hx6 hx7
  subst x6 x7
  have hfield : (core.num.U16.from_be_bytes (Std.Array.make 2#usize [b6, b7])).val =
      b6.val * 256 + b7.val := Pz.be16_val b6 b7
  have hp : Udp.parseHeader (octs o.val) =
      some ⟨Udp.be16 ⟨b0.bv⟩ ⟨b1.bv⟩, Udp.be16 ⟨b2.bv⟩ ⟨b3.bv⟩, Udp.be16 ⟨b4.bv⟩ ⟨b5.bv⟩,
        Udp.be16 ⟨b6.bv⟩ ⟨b7.bv⟩⟩ := by rw [hl]; rfl
  have hbe : Udp.be16 ⟨b6.bv⟩ ⟨b7.bv⟩ = b6.val * 256 + b7.val := by
    show Wire.beNat (Udp.toWire (octs [b6, b7])) = _
    rw [toWire_octs]
    simp [Wire.beNat]
  have hcomp_eq : Udp.computedChecksum addrs (octs o.val) =
      65535 - Wire.foldCarries ((Wire.words16 (pseudoBytes a o.length)).sum +
        (Wire.words16 (o.val.take 6 ++ [0#u8, 0#u8] ++ o.val.drop 8)).sum) := by
    unfold Udp.computedChecksum
    rw [toWire_append, pseudoBytes_spec a addrs ha, zeroField_octs, List.length_map]
    simp only [Slice.length, Wire.internetChecksum, Wire.onesSum, List.append_assoc]
    rw [Wire.words16_sum_append _ _ (pseudoBytes_even _ _)]
  have htrans_pos : 0 < Udp.transmittedChecksum (Udp.computedChecksum addrs (octs o.val)) := by
    unfold Udp.transmittedChecksum
    split <;> omega
  by_cases hf0 : core.num.U16.from_be_bytes (Array.make 2#usize [b6, b7]) = 0#u16
  · simp only [hf0, ↓reduceIte, WP.spec_ok, Bool.false_eq_true, false_iff, not_forall]
    refine ⟨_, hp, ?_⟩
    show Udp.be16 ⟨b6.bv⟩ ⟨b7.bv⟩ ≠ _
    have : b6.val * 256 + b7.val = 0 := by rw [← hfield, hf0]; rfl
    omega
  · simp only [hf0, ↓reduceIte]
    have hfnz : 0 < b6.val * 256 + b7.val := by
      have hne : (core.num.U16.from_be_bytes (Array.make 2#usize [b6, b7])).val ≠ 0 := by
        intro e; exact hf0 (UScalar.eq_of_val_eq (by simpa using e))
      omega
    step with pseudo_sum_spec a (Slice.len o) as ⟨p, hpm, hp0, hpw0, hpb⟩
    step with CodecMeaning.internet_spec o as ⟨c, hc⟩
    have hfrom := core.convert.num.FromU64U16.from_val_eq (~~~c)
    have hnot : (~~~c).val = Wire.foldCarries (Wire.words16 o.val).sum := by
      rw [not_val, hc, Wire.internetChecksum, Wire.onesSum]
      have := Wire.foldCarries_lt (Wire.words16 o.val).sum
      omega
    have hfc_lt := Wire.foldCarries_lt (Wire.words16 o.val).sum
    step as ⟨sum, hsum⟩
    step with CodecMeaning.of_total_spec sum as ⟨st, hodd, hst⟩
    step with CodecMeaning.value_spec st as ⟨val, hval⟩
    have hsumv : sum.val = p.val + Wire.foldCarries (Wire.words16 o.val).sum := by
      rw [hsum, hfrom, hnot]
    have hval' : val.val = 65535 - Wire.foldCarries sum.val := by
      rw [hval]; unfold CodecMeaning.pendingSum; rw [hodd, hst]
    have hW : (Wire.words16 o.val).sum =
        (Wire.words16 (o.val.take 6 ++ [0#u8, 0#u8] ++ o.val.drop 8)).sum + (b6.val * 256 + b7.val) := by
      rw [hl]
      have hz : (0#u8 : U8).val = 0 := rfl
      simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
        List.cons_append, List.nil_append, Wire.words16, List.sum_cons, hz]
      omega
    have hA_lt := Wire.foldCarries_lt ((Wire.words16 (pseudoBytes a o.length)).sum +
        (Wire.words16 (o.val.take 6 ++ [0#u8, 0#u8] ++ o.val.drop 8)).sum)
    have hfc_mod : ∀ x : Nat, Wire.foldCarries x % 65535 = x % 65535 := by
      intro x; rw [Wire.foldCarries_eq]; split <;> omega
    have hsum_mod : sum.val % 65535 =
        ((Wire.words16 (pseudoBytes a o.length)).sum +
          (Wire.words16 (o.val.take 6 ++ [0#u8, 0#u8] ++ o.val.drop 8)).sum +
          (b6.val * 256 + b7.val)) % 65535 := by
      rw [hsumv, Nat.add_mod, show (Slice.len o).val = o.length from rfl] at *
      rw [hpm, hfc_mod, ← Nat.add_mod, hW, Nat.add_assoc]
    have hsum_pos : 0 < sum.val := by omega
    have hval0_iff : val = 0#u16 ↔ sum.val % 65535 = 0 := by
      have hfe := Wire.foldCarries_eq sum.val
      have hne : sum.val ≠ 0 := by omega
      simp only [hne, ↓reduceIte] at hfe
      constructor
      · intro h0
        have hv0 : val.val = 0 := by rw [h0]; rfl
        have := Wire.foldCarries_lt sum.val
        omega
      · intro hmod
        apply UScalar.eq_of_val_eq
        change val.val = 0
        omega
    have hfb : b6.val * 256 + b7.val < 65536 := by
      have : b6.val < 256 := b6.hBounds
      have : b7.val < 256 := b7.hBounds
      omega
    have hA_pos : 0 < (Wire.words16 (pseudoBytes a o.length)).sum +
        (Wire.words16 (o.val.take 6 ++ [0#u8, 0#u8] ++ o.val.drop 8)).sum := by
      have : 0 < (Wire.words16 (pseudoBytes a o.length)).sum := by simpa using hpw0
      omega
    have hA_fc := Wire.foldCarries_eq ((Wire.words16 (pseudoBytes a o.length)).sum +
        (Wire.words16 (o.val.take 6 ++ [0#u8, 0#u8] ++ o.val.drop 8)).sum)
    have hA_ne : (Wire.words16 (pseudoBytes a o.length)).sum +
        (Wire.words16 (o.val.take 6 ++ [0#u8, 0#u8] ++ o.val.drop 8)).sum ≠ 0 := by omega
    simp only [hA_ne, ↓reduceIte] at hA_fc
    rw [decide_eq_true_iff, hval0_iff, hsum_mod, hp]
    constructor
    · intro hmod H hH
      cases hH
      show Udp.be16 ⟨b6.bv⟩ ⟨b7.bv⟩ = _
      rw [hbe, hcomp_eq]
      unfold Udp.transmittedChecksum
      split <;> omega
    · intro hall
      have h1 := hall _ rfl
      simp only at h1
      rw [hbe, hcomp_eq] at h1
      unfold Udp.transmittedChecksum at h1
      split at h1 <;> omega

/-- On a datagram `read` gives, `verify` is the spec's `ChecksumMatches`
(RFC 768 Fields; RFC 1122 4.1.3.4): its Checksum field is the transmitted
form of the checksum of its octets between these addresses. A nonzero
field it refuses is a datagram the receive rules allow discarding
(`checksumMismatch`: "UDP MUST silently discard the datagram"). -/
theorem verify_rfc (s : Slice U8) (a : datagram.Addresses) (ctx : Udp.RecvCtx)
    (ha : same a ctx.addrs) :
    ∃ r, datagram.read s = ok r ∧
      match r with
      | .Ok d => ∃ b, datagram.verify a d.octets = ok b ∧
          (b = true ↔ Udp.ChecksumMatches ctx (octs s.val) (spec d.header)) ∧
          (b = false → (spec d.header).checksum ≠ Udp.noChecksum →
            Udp.RejectAllowed ctx (octs s.val) .checksumMismatch)
      | .Err _ => True := by
  obtain ⟨r, hr, hm⟩ := read_rfc s
  refine ⟨r, hr, ?_⟩
  rcases r with d | e
  · obtain ⟨hp, hlo, hoc, -⟩ := hm
    have hlen : (octs d.octets.val).length = (spec d.header).length := by
      rw [hoc, Udp.datagramBytes, List.length_take]
      exact Nat.min_eq_left hlo.2
    have h8 : Udp.headerLen ≤ d.octets.length := by
      have := hlo.1
      rw [List.length_map] at hlen
      show Udp.headerLen ≤ d.octets.val.length
      omega
    obtain ⟨b, hb, hiff⟩ := ok_of_spec (verify_spec a ctx.addrs ha d.octets h8)
    have hph : Udp.parseHeader (octs d.octets.val) = some (spec d.header) := by
      rw [hoc, Udp.datagramBytes, parseHeader_take _ _ hlo.1, hp]
    have hmatch : b = true ↔ Udp.ChecksumMatches ctx (octs s.val) (spec d.header) := by
      rw [hiff]
      unfold Udp.ChecksumMatches
      rw [← hoc]
      constructor
      · intro hall
        exact hall _ hph
      · intro e H hH
        rw [hph] at hH
        cases hH
        exact e
    refine ⟨b, hb, hmatch, fun hf hnz => ⟨spec d.header, hp, hlo, hnz, fun hm' => ?_⟩⟩
    have := hmatch.2 hm'
    rw [hf] at this
    cases this
  · trivial

/-! ## Writing a datagram -/

theorem be2 (x : Std.U16) :
    List.map (@UScalar.mk UScalarTy.U8) x.bv.toBEBytes = Wire.beBytes 2 x.val := by
  have hs := core.num.U16.to_be_bytes.step_spec x
  simp only [lift, WP.spec_ok] at hs
  rw [← hs, UdpHeader.to_be_bytes_val]

theorem u64_to_be_bytes (x : U64) :
    (core.num.U64.to_be_bytes x).val = Wire.beBytes 8 x.val := by
  have number : Wire.beNat (core.num.U64.to_be_bytes x).val = x.val := by
    have digits := core.num.U64.to_be_bytes.step_spec x
    simp only [lift, WP.spec_ok] at digits
    have mapped : (x.bv.toBEBytes.map (@UScalar.mk .U8)).map U8.bv = x.bv.toBEBytes := by
      rw [List.map_map]
      exact List.map_id _
    rw [digits, ← CodecMeaning.fromBEBytes_toNat, mapped]
    rw [BitVec.fromBEBytes, BitVec.toNat_cast, BitVec.toBEBytes, List.reverse_reverse]
    rw [BitVec.fromLEBytes_toLEBytes (w := 64) (by decide)]
    rfl
  have bytes := Wire.beBytes_beNat (core.num.U64.to_be_bytes x).val
  have size : (core.num.U64.to_be_bytes x).val.length = 8 := by simp
  rw [size, number] at bytes
  exact bytes.symm

theorem be_split : ∀ (a b x y : Nat), y < 256 ^ b →
    Wire.beBytes (a + b) (x * 256 ^ b + y) = Wire.beBytes a x ++ Wire.beBytes b y
  | 0, b, x, y, hy => by
    rw [Nat.zero_add, show Wire.beBytes 0 x = [] from rfl, List.nil_append,
      ← Wire.beBytes_beNat.beBytes_mod b (x * 256 ^ b + y), ← Wire.beBytes_beNat.beBytes_mod b y,
      Nat.add_comm, Nat.add_mul_mod_self_right]
  | a + 1, b, x, y, hy => by
    have hp : 0 < 256 ^ b := pow_pos (by norm_num) _
    have hd : (x * 256 ^ b + y) / 256 ^ b = x := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hy, Nat.zero_add]
    have e1 : Wire.beBytes (a + 1 + b) (x * 256 ^ b + y) =
        Wire.byte ((x * 256 ^ b + y) / 256 ^ (a + b)) :: Wire.beBytes (a + b) (x * 256 ^ b + y) := by
      rw [show a + 1 + b = (a + b) + 1 by omega]; rfl
    rw [e1, be_split a b x y hy]
    show _ = (Wire.byte (x / 256 ^ a) :: Wire.beBytes a x) ++ Wire.beBytes b y
    rw [pow_add, Nat.mul_comm (256 ^ a), ← Nat.div_div_eq_div_mul, hd]
    rfl

theorem setSlice_head (l t : List U8) (h : t.length = 8) (hl : 8 ≤ l.length) :
    l.setSlice! 0 t = t ++ l.drop 8 := by
  simp only [List.setSlice!, List.take_zero, List.nil_append, Nat.sub_zero, h, Nat.zero_add]
  rw [Nat.min_eq_left hl, List.take_of_length_le (by omega)]

/-- What `seal` writes: the four 16-bit header fields big-endian in the first 8
octets, leaving the rest untouched. -/
theorem seal_spec (src dst len : Std.U16) (ck : datagram.Checksum)
    (sum : fictionet_codec.checksum.Internet) (L : List U8)
    (hholds : ck = .Computed → CodecMeaning.Holds sum L)
    (o : Slice U8) (h8 : 8 ≤ o.length) :
    datagram.seal src dst len ck sum o ⦃ o' =>
      o'.val = Wire.beBytes 2 src.val ++ Wire.beBytes 2 dst.val ++ Wire.beBytes 2 len.val ++
        Wire.beBytes 2 (match ck with
          | .Computed => Udp.transmittedChecksum (Wire.internetChecksum L)
          | .Omitted => 0) ++ o.val.drop 8 ⦄ := by
  have hsrc : src.val < 65536 := by scalar_tac
  have hdst : dst.val < 65536 := by scalar_tac
  have hlen : len.val < 65536 := by scalar_tac
  have e64 : U64.size = 18446744073709551616 := by rw [U64.size_def, U64.numBits_def]; rfl
  unfold datagram.seal
  have hfield : (match ck with
      | .Computed => do
        let i ← fictionet_codec.checksum.Internet.value sum
        datagram.transmitted i
      | .Omitted => ok 0#u16) ⦃ field =>
        field.val = match ck with
          | .Computed => Udp.transmittedChecksum (Wire.internetChecksum L)
          | .Omitted => 0 ⦄ := by
    cases ck with
    | Computed =>
      step with CodecMeaning.value_holds sum L (hholds rfl) as ⟨c, hc⟩
      obtain ⟨t, ht, htv⟩ := transmitted_rfc c
      rw [ht, WP.spec_ok, htv, hc]
    | Omitted =>
      simp [WP.spec_ok]
  step with hfield as ⟨field, hfv⟩
  have hfld : field.val < 65536 := by scalar_tac
  simp only [lift, bind_ok]
  step as ⟨i1, hi1, _⟩
  have hi1v : i1.val = src.val * 281474976710656 := by
    rw [hi1, Nat.shiftLeft_eq, core.convert.num.FromU64U16.from_val_eq, e64,
      show (2 : Nat) ^ 48 = 281474976710656 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  step as ⟨i3, hi3, _⟩
  have hi3v : i3.val = dst.val * 4294967296 := by
    rw [hi3, Nat.shiftLeft_eq, core.convert.num.FromU64U16.from_val_eq, e64,
      show (2 : Nat) ^ 32 = 4294967296 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  step as ⟨i4, hi4⟩
  step as ⟨i6, hi6, _⟩
  have hi6v : i6.val = len.val * 65536 := by
    rw [hi6, Nat.shiftLeft_eq, core.convert.num.FromU64U16.from_val_eq, e64,
      show (2 : Nat) ^ 16 = 65536 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  step as ⟨i7, hi7⟩
  have hi8v : (core.convert.num.FromU64U16.from field).val = field.val :=
    core.convert.num.FromU64U16.from_val_eq field
  step as ⟨word, hword⟩
  step as ⟨s, back, hs, hsl, hback⟩
  · simp only [udp.HEADER_LEN]; scalar_tac
  step with core.slice.Slice.copy_from_slice.step_spec _ s
    (Array.to_slice (core.num.U64.to_be_bytes word))
    (by simp [hsl, udp.HEADER_LEN, Array.to_slice, Slice.length]) as ⟨s2, hs2⟩
  rw [hback, hs2]
  simp only [Array.to_slice, Slice.from_val]
  rw [u64_to_be_bytes, setSlice_head _ _ (by simp [Wire.beBytes]) h8]
  have hwv : word.val =
      ((src.val * 256 ^ 2 + dst.val) * 256 ^ 2 + len.val) * 256 ^ 2 + field.val := by
    rw [hword, hi7, hi4, hi1v, hi3v, hi6v, hi8v]; ring
  rw [hwv, show (8 : Nat) = 6 + 2 from rfl, be_split 6 2 _ _ (by norm_num; omega),
    show (6 : Nat) = 4 + 2 from rfl, be_split 4 2 _ _ (by norm_num; omega),
    show (4 : Nat) = 2 + 2 from rfl, be_split 2 2 _ _ (by norm_num; omega), hfv]

theorem octs_be2 (n : Nat) : octs (Wire.beBytes 2 n) = Udp.beBytes 2 n := by
  have hb : ∀ k, (⟨(Wire.byte k).bv⟩ : UInt8) = UInt8.ofNat k := by
    intro k
    apply UInt8.toNat.inj
    show (Wire.byte k).val = (BitVec.ofNat 8 k).toNat
    rw [Wire.byte_val, BitVec.toNat_ofNat]
  simp only [Wire.beBytes, Udp.beBytes, List.map_cons, List.map_nil, hb]

theorem write_spec (net : datagram.Addresses) (ctx : Udp.SendCtx)
    (ha : same net ctx.checksumAddrs)
    (src dst : Std.U16) (sum : datagram.Checksum)
    (hs : sum = .Omitted → Udp.MayOmitChecksum ctx src.val dst.val) (o : Slice U8) :
    datagram.write net src dst sum o ⦃ p =>
      (p.1 = true ↔ Udp.headerLen ≤ o.length ∧
        Udp.Datagram.Fits ⟨src.val, dst.val, octs (o.val.drop Udp.headerLen)⟩) ∧
      (p.1 = true →
        Udp.Encodes ctx ⟨src.val, dst.val, octs (o.val.drop Udp.headerLen)⟩ (octs p.2.val)) ∧
      (p.1 = false → p.2 = o) ⦄ := by
  have hfits : (Udp.headerLen ≤ o.length ∧
      Udp.Datagram.Fits ⟨src.val, dst.val, octs (o.val.drop Udp.headerLen)⟩) ↔
      8 ≤ o.length ∧ o.length ≤ 65535 := by
    simp only [Udp.Datagram.Fits, Udp.headerLen, Udp.maxLength, List.length_map, List.length_drop]
    have hol : o.length = o.val.length := rfl
    constructor
    · rintro ⟨h8, -, -, hl⟩
      exact ⟨h8, by omega⟩
    · rintro ⟨h8, hl⟩
      exact ⟨h8, by scalar_tac, by scalar_tac, by omega⟩
  have hol : o.length = o.val.length := rfl
  unfold datagram.write
  dsimp only
  split
  · rename_i h1
    have : o.length < 8 := by simp only [udp.HEADER_LEN] at h1; scalar_tac
    rw [WP.spec_ok]
    refine ⟨?_, (fun h => by simp at h), (fun _ => rfl)⟩
    rw [hfits]
    simp only [Bool.false_eq_true, false_iff]
    omega
  · rename_i h1
    split
    · rename_i h2
      have : 65535 < o.length := by simp only [datagram.LENGTH_MAX] at h2; scalar_tac
      rw [WP.spec_ok]
      refine ⟨?_, (fun h => by simp at h), (fun _ => rfl)⟩
      rw [hfits]
      simp only [Bool.false_eq_true, false_iff]
      omega
    · rename_i h2
      have h8 : 8 ≤ o.length := by simp only [udp.HEADER_LEN] at h1; scalar_tac
      have hmax : o.length ≤ 65535 := by simp only [datagram.LENGTH_MAX] at h2; scalar_tac
      have hlen8 : Udp.headerLen + (octs (o.val.drop Udp.headerLen)).length = o.length := by
        simp only [List.length_map, List.length_drop, Udp.headerLen]
        omega
      have hmod : o.length % 65536 = o.length := Nat.mod_eq_of_lt (by omega)
      have hcast : (UScalar.cast UScalarTy.U16 (Slice.len o)).val = o.length := by
        rw [UScalar.cast_val_eq]; simp only [Slice.len_val, UScalarTy.numBits]; omega
      step with begin_spec net src dst (Slice.len o) as ⟨s0, hs0⟩
      simp only [Slice.len_val, hmod] at hs0
      cases sum
      · simp only [bind_ok, ↓reduceIte, lift]
        step as ⟨data, hdata, _⟩
        step with CodecMeaning.run_spec s0 data as ⟨r, _, hr2⟩
        rcases r with ⟨_, s1⟩
        simp only at hr2
        have hd' : o.val.drop 8 = data.val := by rw [hdata]; simp only [udp.HEADER_LEN]; rfl
        have hholds : CodecMeaning.Holds s1
            (pseudoBytes net o.length ++ Wire.beBytes 2 src.val ++ Wire.beBytes 2 dst.val ++
              Wire.beBytes 2 o.length ++ [0#u8, 0#u8] ++ o.val.drop 8) := by
          rw [hd']
          exact hr2.symm ▸ CodecMeaning.holds_foldl data.val s0 _ hs0
        step with seal_spec src dst (UScalar.cast UScalarTy.U16 (Slice.len o)) .Computed s1 _
          (fun _ => hholds) o h8 as ⟨out, hout⟩
        rw [hcast] at hout
        refine ⟨by simp only [true_iff]; exact hfits.2 ⟨h8, hmax⟩, fun _ => ?_,
          fun h => by simp at h⟩
        refine ⟨by scalar_tac, by scalar_tac, by rw [hlen8]; exact hmax,
          Udp.transmittedChecksum (Wire.internetChecksum
            (pseudoBytes net o.length ++ Wire.beBytes 2 src.val ++ Wire.beBytes 2 dst.val ++
              Wire.beBytes 2 o.length ++ [0#u8, 0#u8] ++ o.val.drop 8)), ?_, Or.inl ?_⟩
        · rw [hout, Udp.layout, hlen8]
          simp only [List.map_append, octs_be2, Udp.headerLen, List.append_assoc]
        · congr 1
          unfold Udp.computedChecksum
          rw [toWire_append, pseudoBytes_spec net ctx.checksumAddrs ha, Udp.layout, hlen8]
          have hlay : Udp.beBytes 2 src.val ++ Udp.beBytes 2 dst.val ++
              Udp.beBytes 2 o.length ++ Udp.beBytes 2 0 ++ octs (o.val.drop Udp.headerLen) =
              octs (Wire.beBytes 2 src.val ++ Wire.beBytes 2 dst.val ++
                Wire.beBytes 2 o.length ++ Wire.beBytes 2 0 ++ o.val.drop 8) := by
            simp only [List.map_append, octs_be2, Udp.headerLen]
          rw [hlay, zeroField_octs, List.length_map]
          have hll : (Wire.beBytes 2 src.val ++ Wire.beBytes 2 dst.val ++
              Wire.beBytes 2 o.length ++ Wire.beBytes 2 0 ++ o.val.drop 8).length = o.length := by
            simp only [List.length_append, List.length_drop, Wire.beBytes, List.length_cons,
              List.length_nil]
            omega
          have htake : (Wire.beBytes 2 src.val ++ Wire.beBytes 2 dst.val ++
              Wire.beBytes 2 o.length ++ Wire.beBytes 2 0 ++ o.val.drop 8).take 6 =
              Wire.beBytes 2 src.val ++ Wire.beBytes 2 dst.val ++ Wire.beBytes 2 o.length := by
            simp [Wire.beBytes]
          have hdrop : (Wire.beBytes 2 src.val ++ Wire.beBytes 2 dst.val ++
              Wire.beBytes 2 o.length ++ Wire.beBytes 2 0 ++ o.val.drop 8).drop 8 =
              o.val.drop 8 := by
            simp [Wire.beBytes]
          rw [hll, htake, hdrop]
          simp only [List.append_assoc]
      · simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, lift]
        step with seal_spec src dst (UScalar.cast UScalarTy.U16 (Slice.len o)) .Omitted s0 []
          (fun h => by cases h) o h8 as ⟨out, hout⟩
        rw [hcast] at hout
        refine ⟨by simp only [true_iff]; exact hfits.2 ⟨h8, hmax⟩, fun _ => ?_,
          fun h => by simp at h⟩
        refine ⟨by scalar_tac, by scalar_tac, by rw [hlen8]; exact hmax, 0, ?_,
          Or.inr ⟨rfl, hs rfl⟩⟩
        rw [hout, Udp.layout, hlen8]
        simp only [List.map_append, octs_be2, Udp.headerLen, List.append_assoc]

/-- `write` writes a datagram exactly when the octets it is given have room
for a header and the datagram fits the 16-bit Length (`Datagram.Fits`, RFC
768 Format and Fields). The datagram is the one from port `src` to port
`dst` whose data are the octets after the header. What it writes is then an
allowed encoding of it (`Encodes`): the header with Length header plus data,
then the data, nothing after, and the Checksum field the transmitted form
of the checksum over the pseudo-header of the sending addresses (RFC 768;
RFC 8200 8.1), or zero when the sender asks for none where the send rules
allow it (`MayOmitChecksum`). When it refuses, nothing is written. -/
theorem write_rfc (net : datagram.Addresses) (ctx : Udp.SendCtx)
    (ha : same net ctx.checksumAddrs) (src dst : Std.U16) (sum : datagram.Checksum)
    (hs : sum = .Omitted → Udp.MayOmitChecksum ctx src.val dst.val) (o : Slice U8) :
    ∃ w o', datagram.write net src dst sum o = ok (w, o') ∧
      (w = true ↔ Udp.headerLen ≤ o.length ∧
        Udp.Datagram.Fits ⟨src.val, dst.val, octs (o.val.drop Udp.headerLen)⟩) ∧
      (w = true →
        Udp.Encodes ctx ⟨src.val, dst.val, octs (o.val.drop Udp.headerLen)⟩ (octs o'.val)) ∧
      (w = false → o' = o) := by
  obtain ⟨⟨w, o'⟩, h, hp⟩ := ok_of_spec (write_spec net ctx ha src dst sum hs o)
  exact ⟨w, o', h, hp⟩

end UdpDatagram
