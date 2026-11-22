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

/-- The octets `head_sum` sums: the pseudo-header, then the header's first
six octets and a zero Checksum field. -/
theorem head_sum_spec (a : datagram.Addresses) (o : Slice U8) (h8 : 8 ≤ o.length) :
    datagram.head_sum a o ⦃ v =>
      v.val = Wire.onesSum (pseudoBytes a o.length ++ o.val.take 6 ++ [0#u8, 0#u8]) ⦄ := by
  unfold datagram.head_sum
  step*
  · apply sum_of
    subst_vars
    simp only [a_post, len_bytes, Array.to_slice, Array.make, Slice.from_val, Array.from_val,
      pseudoBytes, Slice.len_val, datagram.PROTOCOL, Wire.beBytes, List.getElem_cons_zero,
      List.getElem_cons_succ]
    rw [four_cons source.val (by simp), four_cons destination.val (by simp),
      six_cons o.val (le_trans (by decide) h8)]
    simp
  · apply sum_of
    subst_vars
    simp only [a_post, len_bytes, Array.to_slice, Array.make, Slice.from_val, Array.from_val,
      pseudoBytes, Slice.len_val, datagram.PROTOCOL, Wire.beBytes, List.getElem_cons_zero,
      List.getElem_cons_succ]
    rw [sixteen_cons source.val (by simp), sixteen_cons destination.val (by simp),
      six_cons o.val (le_trans (by decide) h8)]
    simp

/-- One fold takes a sum of two 16-bit sums back to 16 bits. -/
theorem fold_once (x : Nat) (hx : x ≤ 131070) : Wire.foldCarries x = x % 65536 + x / 65536 := by
  rw [Wire.foldCarries_eq]
  split <;> omega

theorem onesSum_append (a b : List U8) (ha : a.length % 2 = 0) :
    Wire.onesSum (a ++ b) = Wire.foldCarries (Wire.onesSum a + Wire.onesSum b) := by
  unfold Wire.onesSum
  rw [Wire.words16_sum_append _ _ ha, Wire.foldCarries_add_left, CodecMeaning.foldCarries_add_fold]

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
  unfold datagram.computed
  step with head_sum_spec a o h8 as ⟨hd, hhd⟩
  simp only [lift, bind_ok]
  step as ⟨s, hs, hs2⟩
  · simp only [udp.HEADER_LEN]; scalar_tac
  obtain ⟨v, hv, hc⟩ := ok_of_spec (CodecMeaning.internet_spec s)
  have hA := onesSum_le (pseudoBytes a o.length ++ o.val.take 6 ++ [0#u8, 0#u8])
  have hD := onesSum_le s.val
  have ehd : (core.convert.num.FromU32U16.from hd).val = hd.val :=
    core.convert.num.FromU32U16.from_val_eq hd
  have ev : (core.convert.num.FromU32U16.from (~~~v)).val = (~~~v).val :=
    core.convert.num.FromU32U16.from_val_eq _
  have hvv : (~~~v).val = Wire.onesSum s.val := by
    rw [not_val, hc, Wire.internetChecksum]
    omega
  rw [hv, bind_ok]
  step as ⟨total, htotal⟩
  step as ⟨i4, hi4, hi4'⟩
  have h65 : (65535#u32 : Std.U32).val = 65535 := rfl
  have hsum : total.val ≤ 131070 := by omega
  have hand : (total &&& 65535#u32).val = total.val % 65536 := by
    rw [UScalar.val_and, h65, CodecMeaning.land_65535]
  have hshr : i4.val = total.val / 65536 := by
    rw [hi4, Nat.shiftRight_eq_div_pow]
  have hb : (total &&& 65535#u32).val + i4.val ≤ 65536 := by
    rw [hand, hshr]
    omega
  step as ⟨i5, hi5⟩
  simp only [not_val]
  have h5 : i5.val = total.val % 65536 + total.val / 65536 := by
    rw [hi5, hand, hshr]
  have h5' : i5.val < 65536 := by omega
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by simp; omega), h5]
  have hs' : s.val = o.val.drop 8 := by
    rw [hs]
    simp only [udp.HEADER_LEN]
    rfl
  have heven : (pseudoBytes a o.length ++ o.val.take 6 ++ [0#u8, 0#u8]).length % 2 = 0 := by
    have he := pseudoBytes_even a o.length
    have h8v : 8 ≤ o.val.length := h8
    have h6 : (o.val.take 6).length = 6 := by simp; omega
    simp only [List.length_append, h6, List.length_cons, List.length_nil]
    omega
  rw [Wire.internetChecksum, onesSum_append _ _ heven,
    ← hs', ← hhd, ← hvv, ← ehd, ← ev, ← htotal, fold_once _ hsum]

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
  obtain ⟨c, hc, hcv⟩ := computed_rfc a addrs ha o h8
  obtain ⟨t, ht, htv⟩ := transmitted_rfc c
  unfold datagram.verify
  step as ⟨x6, hx6⟩
  step as ⟨x7, hx7⟩
  simp only [lift, bind_ok]
  rw [hc, bind_ok, ht, bind_ok, WP.spec_ok, decide_eq_true_iff]
  have hfield : (core.num.U16.from_be_bytes (Std.Array.make 2#usize [x6, x7])).val =
      x6.val * 256 + x7.val := Pz.be16_val x6 x7
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rest, hl⟩ :
      ∃ b0 b1 b2 b3 b4 b5 b6 b7 rest, o.val = b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest := by
    match o.val, h8' with
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, _ =>
      exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, rest, rfl⟩
  simp only [hl, List.getElem_cons_succ, List.getElem_cons_zero] at hx6 hx7
  rw [hl] at hcv
  rw [hl]
  subst x6 x7
  · have hp : Udp.parseHeader (octs (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest)) =
        some ⟨Udp.be16 ⟨b0.bv⟩ ⟨b1.bv⟩, Udp.be16 ⟨b2.bv⟩ ⟨b3.bv⟩, Udp.be16 ⟨b4.bv⟩ ⟨b5.bv⟩,
          Udp.be16 ⟨b6.bv⟩ ⟨b7.bv⟩⟩ := rfl
    have hbe : Udp.be16 ⟨b6.bv⟩ ⟨b7.bv⟩ = b6.val * 256 + b7.val := by
      show Wire.beNat (Udp.toWire (octs [b6, b7])) = _
      rw [toWire_octs]
      simp [Wire.beNat]
    rw [hp]
    constructor
    · intro e H hH
      cases hH
      show Udp.be16 ⟨b6.bv⟩ ⟨b7.bv⟩ = _
      rw [hbe, ← hfield, e, htv, hcv]
    · intro hall
      have := hall _ rfl
      simp only at this
      rw [hbe, ← hfield, ← hcv, ← htv] at this
      exact UScalar.eq_of_val_eq this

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

theorem setSlice_head (l t : List U8) (h : t.length = 8) (hl : 8 ≤ l.length) :
    l.setSlice! 0 t = t ++ l.drop 8 := by
  simp only [List.setSlice!, List.take_zero, List.nil_append, Nat.sub_zero, h, Nat.zero_add]
  rw [Nat.min_eq_left hl, List.take_of_length_le (by omega)]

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
      cases sum
      · step*
        · simp [s_post1, s2_post, udp.HEADER_LEN, Array.to_slice]
        have hlen8 : Udp.headerLen + (octs (o.val.drop Udp.headerLen)).length = o.length := by
          simp only [List.length_map, List.length_drop, Udp.headerLen]
          omega
        simp only [be2, Wire.beBytes] at a_post a1_post a2_post
        simp only [a_post, a1_post, a2_post, List.getElem_cons_zero, List.getElem_cons_succ]
          at s0_post s1_post d0_post d1_post l0_post l1_post
        have hi : i.val = o.length := by
          rw [i_post, UScalar.cast_val_eq]
          simp only [Slice.len_val, UScalarTy.numBits]
          omega
        have hval : (index_mut_back s3).val =
            [s0, s1, d0, d1, l0, l1, 0#u8, 0#u8] ++ o.val.drop 8 := by
          rw [s_post2, s3_post, s2_post]
          exact setSlice_head _ _ rfl h8
        have h8b : Udp.headerLen ≤ (index_mut_back s3).length := by
          show Udp.headerLen ≤ (index_mut_back s3).val.length
          rw [hval]
          simp [Udp.headerLen]
        obtain ⟨c, hc, hcv⟩ := computed_rfc net ctx.checksumAddrs ha (index_mut_back s3) h8b
        obtain ⟨t, ht, htv⟩ := transmitted_rfc c
        rw [hc, bind_ok, ht, bind_ok]
        step*
        simp only [be2, Wire.beBytes] at a3_post
        simp only [a3_post, List.getElem_cons_zero, List.getElem_cons_succ] at c0_post c1_post
        have hout : (octets3).val = [s0, s1, d0, d1, l0, l1, c0, c1] ++ o.val.drop 8 := by
          rw [octets3_post, Slice.set_val_eq, octets2_post, Slice.set_val_eq, hval]
          rfl
        have hzero : octs (index_mut_back s3).val =
            Udp.layout ⟨src.val, dst.val, octs (o.val.drop Udp.headerLen)⟩ 0 := by
          rw [hval, Udp.layout, hlen8]
          subst s0_post s1_post d0_post d1_post l0_post l1_post
          simp [Udp.beBytes, Wire.beBytes, hi, Udp.headerLen]
          decide
        refine ⟨?_, fun _ => ?_, fun h => by simp at h⟩
        · simp only [true_iff]
          exact hfits.2 ⟨h8, hmax⟩
        · refine ⟨by scalar_tac, by scalar_tac, ?_, t.val, ?_, Or.inl ?_⟩
          · rw [hlen8]
            exact hmax
          · rw [hout, Udp.layout, hlen8]
            subst s0_post s1_post d0_post d1_post l0_post l1_post c0_post c1_post
            simp [Udp.beBytes, Wire.beBytes, hi, Udp.headerLen]
          · rw [htv, hcv, hzero]
      · step*
        · simp [s_post1, s2_post, udp.HEADER_LEN, Array.to_slice]
        have hlen8 : Udp.headerLen + (octs (o.val.drop Udp.headerLen)).length = o.length := by
          simp only [List.length_map, List.length_drop, Udp.headerLen]
          omega
        simp only [be2, Wire.beBytes] at a_post a1_post a2_post a3_post
        simp only [a_post, a1_post, a2_post, a3_post, List.getElem_cons_zero,
          List.getElem_cons_succ] at s0_post s1_post d0_post d1_post l0_post l1_post c0_post c1_post
        have hi : i.val = o.length := by
          rw [i_post, UScalar.cast_val_eq]
          simp only [Slice.len_val, UScalarTy.numBits]
          omega
        have hval : (index_mut_back s3).val =
            [s0, s1, d0, d1, l0, l1, 0#u8, 0#u8] ++ o.val.drop 8 := by
          rw [s_post2, s3_post, s2_post]
          exact setSlice_head _ _ rfl h8
        have hout : (octets3).val = [s0, s1, d0, d1, l0, l1, c0, c1] ++ o.val.drop 8 := by
          rw [octets3_post, Slice.set_val_eq, octets2_post, Slice.set_val_eq, hval]
          rfl
        refine ⟨?_, fun _ => ?_, fun h => by simp at h⟩
        · simp only [true_iff]
          exact hfits.2 ⟨h8, hmax⟩
        · refine ⟨by scalar_tac, by scalar_tac, ?_, 0, ?_, Or.inr ⟨rfl, hs rfl⟩⟩
          · rw [hlen8]
            exact hmax
          · rw [hout, Udp.layout, hlen8]
            subst s0_post s1_post d0_post d1_post l0_post l1_post c0_post c1_post
            simp [Udp.beBytes, Wire.beBytes, hi, Udp.headerLen]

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
