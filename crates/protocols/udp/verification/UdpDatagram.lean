import FictionetProtoUdp
import CodecMeaning.Checksum
import Library
import ProtoUdp.DatagramHelpers
import ProtoUdp.Effect.DatagramRead
import ProtoUdp.Effect.Begin
import ProtoUdp.Effect.Computed
import ProtoUdp.Effect.Transmitted
import ProtoUdp.Effect.Verify
import ProtoUdp.Effect.Seal
import ProtoUdp.Effect.Write
import UdpRfc

/-! # Whole UDP datagrams against RFC 768

The top theorems of `crates/protocols/udp/src/datagram.rs`, each stated as the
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

/-! ## Reading a datagram -/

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
  obtain ⟨p⟩ := UdpHeader.parse_out s
  have hr := p.call
  rw [udp.Header.parse_eq, Result.ok.injEq] at hr
  have hsl : (octs s.val).length = s.length := by simp
  rcases hres : p.res with ⟨h, rest⟩ | e
  · have hm := p.spec; rw [hres] at hm; dsimp only at hm
    rw [hres] at hr
    obtain ⟨hd, -⟩ := hm
    obtain ⟨hp, hl8⟩ := (Udp.decodeHeader_ok _ _).1 hd
    set lenU := core.convert.num.FromUsizeU16.from (core.num.U16.from_be_bytes h.length)
    have hlen : lenU.val = (spec h).length := core.convert.num.FromUsizeU16.from_val_eq _
    by_cases hlt : Slice.len s < lenU
    · have hx : s.length < (spec h).length := by rw [← hlen]; scalar_tac
      have hok := ProtoUdpEffect.datagram_read_of_run (.exceeds hr hlt)
      rw [hok, WP.spec_ok]
      refine ⟨?_, fun ctx => ⟨spec h, hp, by omega⟩⟩
      rintro ⟨h', hp', -, hle⟩
      rw [hp] at hp'
      cases hp'
      omega
    · have hge : (spec h).length ≤ s.length := by
        have : ¬ s.length < (spec h).length := by rw [← hlen]; scalar_tac
        omega
      have h8 : Udp.headerLen ≤ (spec h).length := hl8
      simp only [Udp.headerLen] at h8
      have hH : udp.HEADER_LEN.val ≤ lenU.val := by
        rw [hlen, ProtoUdpEffect.header_len_eq]; simpa using h8
      have hE : lenU.val ≤ s.length := by rw [hlen]; exact hge
      obtain ⟨o, ho_ok, ho⟩ := Library.ok_of_spec
        (by step as ⟨o, ho, _⟩; exact ho : core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice U8) s { «end» := lenU } ⦃ o =>
          o.val = s.val.slice 0 lenU.val ⦄)
      obtain ⟨d, hd_ok, hd'⟩ := Library.ok_of_spec
        (by step as ⟨d, hd', _⟩; exact hd' : core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice U8) s
          { start := udp.HEADER_LEN, «end» := lenU } ⦃ d =>
          d.val = s.val.slice udp.HEADER_LEN.val lenU.val ⦄)
      rw [ProtoUdpEffect.datagram_read_of_run
        (.ok hr hlt (.mk (out := datagram.Datagram.mk h o d) rfl ho_ok hd_ok)), WP.spec_ok]
      dsimp only
      have hlo : Udp.LengthOk (octs s.val) (spec h) := ⟨hl8, by omega⟩
      refine ⟨hp, hlo, ?_, ?_⟩
      · rw [ho, slice_zero, hlen, List.map_take]
        rfl
      · rw [hd', slice_eq, hlen, List.map_drop, List.map_take, ProtoUdpEffect.header_len_eq]
        simp only [Udp.datagramData, Udp.datagramBytes, Udp.headerLen]
        rfl
  · have hm := p.spec; rw [hres] at hm; dsimp only at hm
    rw [hres] at hr
    cases e
    · have hok := ProtoUdpEffect.datagram_read_of_run (.short hr)
      rw [hok, WP.spec_ok]
      exact ⟨no_header_of_error _ _ hm, fun ctx => Udp.decodeHeader_rejects _ _ hm ctx⟩
    · have hok := ProtoUdpEffect.datagram_read_of_run (.length_err hr)
      rw [hok, WP.spec_ok]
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
  Library.ok_of_spec (read_spec s)

/-! ## The checksum -/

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

/-- What `begin` gives: a checksum state holding the pseudo-header and header
with a zero Checksum field. -/
theorem begin_spec (a : datagram.Addresses) (src dst : Std.U16) (len : Usize) :
    datagram.begin a src dst len ⦃ s =>
      CodecMeaning.Holds s
        (pseudoBytes a len.val ++ Wire.beBytes 2 src.val ++ Wire.beBytes 2 dst.val ++
          Wire.beBytes 2 (len.val % 65536) ++ [0#u8, 0#u8]) ⦄ := by
  obtain ⟨p, hpok, hp⟩ := Library.ok_of_spec (pseudo_sum_spec a len)
  have hrp := ProtoUdpEffect.pseudo_sum_to_run hpok
  have hpm := hp.mod_eq; have hp0 := hp.pos; have hpw0 := hp.words_pos; have hpb := hp.bound
  have hs : (UScalar.cast UScalarTy.U64 src).val = src.val := by
    rw [UScalar.cast_val_eq]; norm_num; scalar_tac
  have hd : (UScalar.cast UScalarTy.U64 dst).val = dst.val := by
    rw [UScalar.cast_val_eq]; norm_num; scalar_tac
  have hl : (UScalar.cast UScalarTy.U64 (UScalar.cast UScalarTy.U16 len)).val =
      len.val % 65536 := by
    rw [UScalar.cast_val_eq, UScalar.cast_val_eq]; norm_num; omega
  have hsrc : src.val < 65536 := by scalar_tac
  have hdst : dst.val < 65536 := by scalar_tac
  obtain ⟨i2, hi2ok, hi2⟩ := Library.ok_of_spec
    (U64.add_spec (x := p) (y := UScalar.cast .U64 src) (by scalar_tac))
  obtain ⟨i4, hi4ok, hi4⟩ := Library.ok_of_spec
    (U64.add_spec (x := i2) (y := UScalar.cast .U64 dst) (by scalar_tac))
  obtain ⟨i7, hi7ok, hi7⟩ := Library.ok_of_spec
    (U64.add_spec (x := i4) (y := UScalar.cast .U64 (UScalar.cast .U16 len)) (by scalar_tac))
  rw [ProtoUdpEffect.begin_of_run (.mk hrp hi2ok hi4ok hi7ok), WP.spec_ok]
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
  have hht := CodecMeaning.holds_of_total i7 _ heven (CodecMeaning.foldCarries_congr (by
    rw [hw]; omega) (by rw [hw]; omega))
  rw [CodecEffect.internet_of_total_eq, WP.spec_ok] at hht
  exact hht

/-- What `computed` gives: the Internet checksum of the pseudo-header, the
header with a zero Checksum field, and the data. -/
theorem computed_spec (a : datagram.Addresses) (o : Slice U8) (h8 : 8 ≤ o.length) :
    datagram.computed a o ⦃ c =>
      c.val = Wire.internetChecksum
        (pseudoBytes a o.length ++ o.val.take 6 ++ [0#u8, 0#u8] ++ o.val.drop 8) ⦄ := by
  obtain ⟨fe, hl⟩ := firstEight o.val h8
  have hx0 : Slice.index_usize o 0#usize = ok fe.b0 :=
    slice_idx_eq o 0#usize fe.b0 (by scalar_tac) (by simp [hl])
  have hx1 : Slice.index_usize o 1#usize = ok fe.b1 :=
    slice_idx_eq o 1#usize fe.b1 (by scalar_tac) (by simp [hl])
  have hx2 : Slice.index_usize o 2#usize = ok fe.b2 :=
    slice_idx_eq o 2#usize fe.b2 (by scalar_tac) (by simp [hl])
  have hx3 : Slice.index_usize o 3#usize = ok fe.b3 :=
    slice_idx_eq o 3#usize fe.b3 (by scalar_tac) (by simp [hl])
  have hx4 : Slice.index_usize o 4#usize = ok fe.b4 :=
    slice_idx_eq o 4#usize fe.b4 (by scalar_tac) (by simp [hl])
  have hx5 : Slice.index_usize o 5#usize = ok fe.b5 :=
    slice_idx_eq o 5#usize fe.b5 (by scalar_tac) (by simp [hl])
  obtain ⟨p, hpok, hp⟩ := Library.ok_of_spec (pseudo_sum_spec a (Slice.len o))
  have hrp := ProtoUdpEffect.pseudo_sum_to_run hpok
  have hpm := hp.mod_eq; have hp0 := hp.pos; have hpw0 := hp.words_pos; have hpb := hp.bound
  set w0 := core.convert.num.FromU64U16.from
    (core.num.U16.from_be_bytes (Std.Array.make 2#usize [fe.b0, fe.b1]))
  set w1 := core.convert.num.FromU64U16.from
    (core.num.U16.from_be_bytes (Std.Array.make 2#usize [fe.b2, fe.b3]))
  set w2 := core.convert.num.FromU64U16.from
    (core.num.U16.from_be_bytes (Std.Array.make 2#usize [fe.b4, fe.b5]))
  have hw0 : w0.val = fe.b0.val * 256 + fe.b1.val := by
    rw [core.convert.num.FromU64U16.from_val_eq]; exact Pz.be16_val fe.b0 fe.b1
  have hw1 : w1.val = fe.b2.val * 256 + fe.b3.val := by
    rw [core.convert.num.FromU64U16.from_val_eq]; exact Pz.be16_val fe.b2 fe.b3
  have hw2 : w2.val = fe.b4.val * 256 + fe.b5.val := by
    rw [core.convert.num.FromU64U16.from_val_eq]; exact Pz.be16_val fe.b4 fe.b5
  have hlt0 : w0.val < 65536 := by rw [core.convert.num.FromU64U16.from_val_eq]; scalar_tac
  have hlt1 : w1.val < 65536 := by rw [core.convert.num.FromU64U16.from_val_eq]; scalar_tac
  have hlt2 : w2.val < 65536 := by rw [core.convert.num.FromU64U16.from_val_eq]; scalar_tac
  obtain ⟨i11, hi11ok, hi11⟩ := Library.ok_of_spec (U64.add_spec (x := p) (y := w0) (by scalar_tac))
  obtain ⟨i12, hi12ok, hi12⟩ := Library.ok_of_spec (U64.add_spec (x := i11) (y := w1) (by scalar_tac))
  obtain ⟨i13, hi13ok, hi13⟩ := Library.ok_of_spec (U64.add_spec (x := i12) (y := w2) (by scalar_tac))
  have hhead : (pseudoBytes a o.length ++ o.val.take 6 ++ [0#u8, 0#u8]).length % 2 = 0 := by
    have := pseudoBytes_even a o.length
    have h6 : (o.val.take 6).length = 6 := by rw [hl]; rfl
    simp only [List.length_append, h6, List.length_cons, List.length_nil]
    omega
  have hwords : (Wire.words16 (pseudoBytes a o.length ++ o.val.take 6 ++ [0#u8, 0#u8])).sum =
      (Wire.words16 (pseudoBytes a o.length)).sum +
        (fe.b0.val * 256 + fe.b1.val) + (fe.b2.val * 256 + fe.b3.val) +
        (fe.b4.val * 256 + fe.b5.val) := by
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
      p.val + (fe.b0.val * 256 + fe.b1.val) + (fe.b2.val * 256 + fe.b3.val) +
        (fe.b4.val * 256 + fe.b5.val) := by
    rw [hi13, hi12, hi11, hw0, hw1, hw2]
  have hsum : CodecMeaning.Holds (fictionet_codec.checksum.Internet.mk (CodecEffect.foldTo16Value i13) none)
      (pseudoBytes a o.length ++ o.val.take 6 ++ [0#u8, 0#u8]) := by
    have hht := CodecMeaning.holds_of_total i13 _ hhead (CodecMeaning.foldCarries_congr (by
      rw [hwords, hi13v]; simp only [Slice.len_val] at hpm; omega) (by
      rw [hwords, hi13v]; simp only [Slice.len_val] at hpw0; omega))
    rwa [CodecEffect.internet_of_total_eq, WP.spec_ok] at hht
  obtain ⟨s, hsok, hs⟩ := Library.ok_of_spec
    (by
      step as ⟨s, hs, _⟩
      · rw [ProtoUdpEffect.header_len_eq]; scalar_tac
      exact hs : core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice U8) o { start := udp.HEADER_LEN } ⦃ s =>
        s.val = o.val.drop udp.HEADER_LEN.val ⦄)
  obtain ⟨p_run, hrunok, hr_spec⟩ := Library.ok_of_spec
    (CodecMeaning.run_spec (fictionet_codec.checksum.Internet.mk (CodecEffect.foldTo16Value i13) none) s)
  have hs' : o.val.drop 8 = s.val := by rw [hs, ProtoUdpEffect.header_len_eq]; rfl
  have hsum1_eq : p_run.2 = List.foldl CodecMeaning.ibyte
      (fictionet_codec.checksum.Internet.mk (CodecEffect.foldTo16Value i13) none) s.val :=
    (id hr_spec).2
  have hholds : CodecMeaning.Holds p_run.2
      (pseudoBytes a o.length ++ o.val.take 6 ++ [0#u8, 0#u8] ++ o.val.drop 8) := by
    rw [hs', hsum1_eq]
    exact CodecMeaning.holds_foldl s.val _ _ hsum
  obtain ⟨c, hcok, hc⟩ := Library.ok_of_spec (CodecMeaning.value_holds p_run.2 _ hholds)
  have hrv := CodecEffect.internet_value_to_run hcok
  rw [ProtoUdpEffect.computed_of_run
    (.mk (.mk (.mk hx0 hx1) (.mk hx2 hx3) (.mk hx4 hx5))
      (.mk hrp hi11ok hi12ok hi13ok) hsok (.mk hrunok hrv)), WP.spec_ok]
  exact hc

/-- `computed` is the spec's checksum of a datagram (RFC 768 Fields; RFC
9293 3.1; RFC 8200 8.1): the 16-bit one's complement of the one's
complement sum of the pseudo-header of its addresses and Length, the header
with the Checksum field zero, and the data. -/
theorem computed_rfc (a : datagram.Addresses) (addrs : Udp.IpAddrs) (ha : same a addrs)
    (o : Slice U8) (h8 : Udp.headerLen ≤ o.length) :
    ∃ c, datagram.computed a o = ok c ∧
      c.val = Udp.computedChecksum addrs (octs o.val) := by
  have h8' : 8 ≤ o.length := h8
  refine Library.ok_of_spec (WP.spec_mono (computed_spec a o h8') ?_)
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
  refine ⟨ProtoUdpEffect.transmittedValue c, ProtoUdpEffect.transmitted_eq c, ?_⟩
  unfold ProtoUdpEffect.transmittedValue Udp.transmittedChecksum
  by_cases h : c = 0#u16
  · subst h
    rfl
  · have hv : c.val ≠ 0 := by
      intro e
      exact h (UScalar.eq_of_val_eq (by simpa using e))
    simp only [h, ↓reduceIte, hv]

/-! ## Checking a received checksum -/

/-- What `verify` answers: whether the Checksum field of the header in
`o` is the one a sender places. -/
theorem verify_spec (a : datagram.Addresses) (addrs : Udp.IpAddrs) (ha : same a addrs)
    (o : Slice U8) (h8 : Udp.headerLen ≤ o.length) :
    datagram.verify a o ⦃ b =>
      (b = true ↔ ∀ H, Udp.parseHeader (octs o.val) = some H →
        H.checksum = Udp.transmittedChecksum (Udp.computedChecksum addrs (octs o.val))) ⦄ := by
  obtain ⟨fe, hl⟩ := firstEight o.val h8
  have hx6_ok : Slice.index_usize o 6#usize = ok fe.b6 :=
    slice_idx_eq o 6#usize fe.b6 (by scalar_tac) (by simp [hl])
  have hx7_ok : Slice.index_usize o 7#usize = ok fe.b7 :=
    slice_idx_eq o 7#usize fe.b7 (by scalar_tac) (by simp [hl])
  have hfield : (core.num.U16.from_be_bytes (Std.Array.make 2#usize [fe.b6, fe.b7])).val =
      fe.b6.val * 256 + fe.b7.val := Pz.be16_val fe.b6 fe.b7
  have hp : Udp.parseHeader (octs o.val) =
      some ⟨Udp.be16 ⟨fe.b0.bv⟩ ⟨fe.b1.bv⟩, Udp.be16 ⟨fe.b2.bv⟩ ⟨fe.b3.bv⟩,
        Udp.be16 ⟨fe.b4.bv⟩ ⟨fe.b5.bv⟩, Udp.be16 ⟨fe.b6.bv⟩ ⟨fe.b7.bv⟩⟩ := by rw [hl]; rfl
  have hbe : Udp.be16 ⟨fe.b6.bv⟩ ⟨fe.b7.bv⟩ = fe.b6.val * 256 + fe.b7.val := by
    show Wire.beNat (Udp.toWire (octs [fe.b6, fe.b7])) = _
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
  by_cases hf0 : core.num.U16.from_be_bytes (Std.Array.make 2#usize [fe.b6, fe.b7]) = 0#u16
  · have hok := ProtoUdpEffect.verify_of_run (addresses := a)
      (.zero_field (hf0 ▸ ProtoUdpEffect.VerifyField.mk hx6_ok hx7_ok))
    rw [hok, WP.spec_ok]
    simp only [Bool.false_eq_true, false_iff, not_forall]
    refine ⟨_, hp, ?_⟩
    show Udp.be16 ⟨fe.b6.bv⟩ ⟨fe.b7.bv⟩ ≠ _
    have : fe.b6.val * 256 + fe.b7.val = 0 := by rw [← hfield, hf0]; rfl
    omega
  · have hfnz : 0 < fe.b6.val * 256 + fe.b7.val := by
      have hne : (core.num.U16.from_be_bytes (Std.Array.make 2#usize [fe.b6, fe.b7])).val ≠ 0 := by
        intro e; exact hf0 (UScalar.eq_of_val_eq (by simpa using e))
      omega
    obtain ⟨p, hpok, hpf⟩ := Library.ok_of_spec (pseudo_sum_spec a (Slice.len o))
    have hpm := hpf.mod_eq; have hp0 := hpf.pos; have hpw0 := hpf.words_pos; have hpb := hpf.bound
    have hrp := ProtoUdpEffect.pseudo_sum_to_run hpok
    obtain ⟨c, hcok, hc⟩ := Library.ok_of_spec (CodecMeaning.internet_spec o)
    have hrc := CodecEffect.internet_to_run hcok
    have hfrom := core.convert.num.FromU64U16.from_val_eq (~~~c)
    have hnot : (~~~c).val = Wire.foldCarries (Wire.words16 o.val).sum := by
      rw [not_val, hc, Wire.internetChecksum, Wire.onesSum]
      have := Wire.foldCarries_lt (Wire.words16 o.val).sum
      omega
    have hfc_lt := Wire.foldCarries_lt (Wire.words16 o.val).sum
    obtain ⟨sum, hsumok, hsum⟩ := Library.ok_of_spec
      (U64.add_spec (x := p) (y := core.convert.num.FromU64U16.from (~~~c)) (by scalar_tac))
    have hst_spec := CodecMeaning.of_total_spec sum
    rw [CodecEffect.internet_of_total_eq, WP.spec_ok] at hst_spec
    have hodd := hst_spec.1
    have hst := hst_spec.2
    obtain ⟨val, hvalok, hval⟩ := Library.ok_of_spec
      (CodecMeaning.value_spec (fictionet_codec.checksum.Internet.mk (CodecEffect.foldTo16Value sum) none))
    have hrv := CodecEffect.internet_value_to_run hvalok
    have hok := ProtoUdpEffect.verify_of_run
      (.checked (.mk hx6_ok hx7_ok) hf0 (.mk hrp hrc hsumok hrv))
    rw [hok, WP.spec_ok]
    have hsumv : sum.val = p.val + Wire.foldCarries (Wire.words16 o.val).sum := by
      rw [hsum, hfrom, hnot]
    have hval' : val.val = 65535 - Wire.foldCarries sum.val := by
      rw [hval]; unfold CodecMeaning.pendingSum; rw [hodd, hst]
    have hW : (Wire.words16 o.val).sum =
        (Wire.words16 (o.val.take 6 ++ [0#u8, 0#u8] ++ o.val.drop 8)).sum +
          (fe.b6.val * 256 + fe.b7.val) := by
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
          (fe.b6.val * 256 + fe.b7.val)) % 65535 := by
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
    have hfb : fe.b6.val * 256 + fe.b7.val < 65536 := by
      have : fe.b6.val < 256 := fe.b6.hBounds
      have : fe.b7.val < 256 := fe.b7.hBounds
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
      show Udp.be16 ⟨fe.b6.bv⟩ ⟨fe.b7.bv⟩ = _
      rw [hbe, hcomp_eq]
      unfold Udp.transmittedChecksum
      split <;> omega
    · intro hall
      have h1 := hall _ rfl
      simp only at h1
      rw [hbe, hcomp_eq] at h1
      unfold Udp.transmittedChecksum at h1
      split at h1 <;> omega

private theorem len_ok_lo {b : Udp.Bytes} {h : Udp.Header} (hlo : Udp.LengthOk b h) :
    Udp.headerLen ≤ h.length := hlo.1

private theorem len_ok_hi {b : Udp.Bytes} {h : Udp.Header} (hlo : Udp.LengthOk b h) :
    h.length ≤ b.length := hlo.2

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
  · obtain ⟨hp, hlo, hoc, -⟩ := id hm
    have hlen : (octs d.octets.val).length = (spec d.header).length := by
      rw [hoc, Udp.datagramBytes, List.length_take]
      exact Nat.min_eq_left (len_ok_hi hlo)
    have h8 : Udp.headerLen ≤ d.octets.length := by
      have := len_ok_lo hlo
      rw [List.length_map] at hlen
      show Udp.headerLen ≤ d.octets.val.length
      omega
    obtain ⟨b, hb, hiff⟩ := Library.ok_of_spec (verify_spec a ctx.addrs ha d.octets h8)
    have hph : Udp.parseHeader (octs d.octets.val) = some (spec d.header) := by
      rw [hoc, Udp.datagramBytes, parseHeader_take _ _ (len_ok_lo hlo), hp]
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
    have hrej : b = false → (spec d.header).checksum ≠ Udp.noChecksum →
        Udp.RejectAllowed ctx (octs s.val) .checksumMismatch := by
      intro hf hnz
      have hbad : (spec d.header).checksum ≠ Udp.noChecksum ∧
          ¬ Udp.ChecksumMatches ctx (octs s.val) (spec d.header) :=
        ⟨hnz, fun hm' => by have := hmatch.2 hm'; rw [hf] at this; cases this⟩
      exact ⟨spec d.header, hp, hlo, hbad⟩
    exact ⟨b, hb, hmatch, hrej⟩
  · trivial

/-! ## Writing a datagram -/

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
  have hwrite : ∀ (field : Std.U16),
      ∃ o', ProtoUdpEffect.SealWrite (ProtoUdpEffect.sealWord src dst len field) o o' ∧
        o'.val = Wire.beBytes 2 src.val ++ Wire.beBytes 2 dst.val ++ Wire.beBytes 2 len.val ++
          Wire.beBytes 2 field.val ++ o.val.drop 8 := by
    intro field
    have hfld : field.val < 65536 := by scalar_tac
    set word := ProtoUdpEffect.sealWord src dst len field
    obtain ⟨mres, hmut, hmut_spec⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := udp.HEADER_LEN } o
        (by rw [ProtoUdpEffect.header_len_eq]; scalar_tac))
    have hsl := (id hmut_spec).2.1
    have hback := (id hmut_spec).2.2
    obtain ⟨s2, hcopy, hs2⟩ := Library.ok_of_spec
      (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 mres.1
        (Std.Array.to_slice (core.num.U64.to_be_bytes word))
        (by simp [hsl, ProtoUdpEffect.header_len_eq, Std.Array.to_slice, Slice.length]))
    have hmut' : core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice U8) o { «end» := udp.HEADER_LEN } =
        ok (mres.1, mres.2) := hmut
    refine ⟨mres.2 s2, .mk hmut' hcopy rfl, ?_⟩
    rw [hback, hs2]
    simp only [Std.Array.to_slice, Slice.from_val]
    rw [u64_to_be_bytes, setSlice_head _ _ (by simp [Wire.beBytes]) h8]
    have hwv : word.val =
        ((src.val * 256 ^ 2 + dst.val) * 256 ^ 2 + len.val) * 256 ^ 2 + field.val := by
      rw [ProtoUdpEffect.sealWord_val]; ring
    rw [hwv, show (8 : Nat) = 6 + 2 from rfl, be_split 6 2 _ _ (by norm_num; omega),
      show (6 : Nat) = 4 + 2 from rfl, be_split 4 2 _ _ (by norm_num; omega),
      show (4 : Nat) = 2 + 2 from rfl, be_split 2 2 _ _ (by norm_num; omega)]
  cases ck with
  | Computed =>
    obtain ⟨c, hcok, hc⟩ := Library.ok_of_spec (CodecMeaning.value_holds sum L (hholds rfl))
    have hrv := CodecEffect.internet_value_to_run hcok
    obtain ⟨t, ht, htv⟩ := transmitted_rfc c
    rw [ProtoUdpEffect.transmitted_eq, Result.ok.injEq] at ht
    subst ht
    obtain ⟨o', hw, ho'⟩ := hwrite (ProtoUdpEffect.transmittedValue c)
    rw [ProtoUdpEffect.seal_of_run (.computed hrv hw), WP.spec_ok, ho', htv, hc]
  | Omitted =>
    obtain ⟨o', hw, ho'⟩ := hwrite 0#u16
    rw [ProtoUdpEffect.seal_of_run (.omitted hw), WP.spec_ok, ho']
    rfl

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
  by_cases h1 : Slice.len o < udp.HEADER_LEN
  · have : o.length < 8 := by rw [ProtoUdpEffect.header_len_eq] at h1; scalar_tac
    rw [ProtoUdpEffect.write_of_run (.too_short h1), WP.spec_ok]
    refine ⟨?_, (fun h => by simp at h), (fun _ => rfl)⟩
    rw [hfits]
    simp only [Bool.false_eq_true, false_iff]
    omega
  · by_cases h2 : datagram.LENGTH_MAX < Slice.len o
    · have : 65535 < o.length := by rw [ProtoUdpEffect.length_max_eq] at h2; scalar_tac
      rw [ProtoUdpEffect.write_of_run (.too_long h1 h2), WP.spec_ok]
      refine ⟨?_, (fun h => by simp at h), (fun _ => rfl)⟩
      rw [hfits]
      simp only [Bool.false_eq_true, false_iff]
      omega
    · have h8 : 8 ≤ o.length := by rw [ProtoUdpEffect.header_len_eq] at h1; scalar_tac
      have hmax : o.length ≤ 65535 := by rw [ProtoUdpEffect.length_max_eq] at h2; scalar_tac
      have hlen8 : Udp.headerLen + (octs (o.val.drop Udp.headerLen)).length = o.length := by
        simp only [List.length_map, List.length_drop, Udp.headerLen]
        omega
      have hmod : o.length % 65536 = o.length := Nat.mod_eq_of_lt (by omega)
      have hcast : (UScalar.cast UScalarTy.U16 (Slice.len o)).val = o.length := by
        rw [UScalar.cast_val_eq]; simp only [Slice.len_val, UScalarTy.numBits]; omega
      obtain ⟨s0, hs0ok, hs0⟩ := Library.ok_of_spec (begin_spec net src dst (Slice.len o))
      have hrb := ProtoUdpEffect.begin_to_run hs0ok
      simp only [Slice.len_val, hmod] at hs0
      cases sum with
      | Computed =>
        obtain ⟨data, hdataok, hdata⟩ := Library.ok_of_spec
          (by
            step as ⟨data, hdata, _⟩
            exact hdata : core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeFromUsizeSlice U8) o { start := udp.HEADER_LEN } ⦃ data =>
              data.val = o.val.drop udp.HEADER_LEN.val ⦄)
        obtain ⟨p_run, hrunok, hr_spec⟩ := Library.ok_of_spec (CodecMeaning.run_spec s0 data)
        have hd' : o.val.drop 8 = data.val := by rw [hdata, ProtoUdpEffect.header_len_eq]; rfl
        have hsum1_eq : p_run.2 = List.foldl CodecMeaning.ibyte s0 data.val := (id hr_spec).2
        have hholds : CodecMeaning.Holds p_run.2
            (pseudoBytes net o.length ++ Wire.beBytes 2 src.val ++ Wire.beBytes 2 dst.val ++
              Wire.beBytes 2 o.length ++ [0#u8, 0#u8] ++ o.val.drop 8) := by
          rw [hd', hsum1_eq]
          exact CodecMeaning.holds_foldl data.val s0 _ hs0
        obtain ⟨out, houtok, hout⟩ := Library.ok_of_spec
          (seal_spec src dst (UScalar.cast .U16 (Slice.len o)) .Computed p_run.2 _ (fun _ => hholds) o h8)
        have hrs := ProtoUdpEffect.seal_to_run houtok
        rw [ProtoUdpEffect.write_of_run (.wrote h1 h2 (.computed hrb (.mk hdataok hrunok) hrs)),
          WP.spec_ok]
        rw [hcast] at hout
        have hck_eq : Udp.transmittedChecksum (Wire.internetChecksum
            (pseudoBytes net o.length ++ Wire.beBytes 2 src.val ++ Wire.beBytes 2 dst.val ++
              Wire.beBytes 2 o.length ++ [0#u8, 0#u8] ++ o.val.drop 8)) =
            Udp.transmittedChecksum (Udp.computedChecksum ctx.checksumAddrs
              (Udp.layout ⟨src.val, dst.val, octs (o.val.drop Udp.headerLen)⟩ 0)) := by
          congr 1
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
        have hwire : octs out.val = Udp.layout ⟨src.val, dst.val, octs (o.val.drop Udp.headerLen)⟩
            (Udp.transmittedChecksum (Wire.internetChecksum
              (pseudoBytes net o.length ++ Wire.beBytes 2 src.val ++ Wire.beBytes 2 dst.val ++
                Wire.beBytes 2 o.length ++ [0#u8, 0#u8] ++ o.val.drop 8))) := by
          rw [hout, Udp.layout, hlen8]
          simp only [List.map_append, octs_be2, Udp.headerLen, List.append_assoc]
        have hbody : ∃ c, octs out.val =
            Udp.layout ⟨src.val, dst.val, octs (o.val.drop Udp.headerLen)⟩ c ∧
            (c = Udp.transmittedChecksum (Udp.computedChecksum ctx.checksumAddrs
              (Udp.layout ⟨src.val, dst.val, octs (o.val.drop Udp.headerLen)⟩ 0)) ∨
              c = Udp.noChecksum ∧ Udp.MayOmitChecksum ctx src.val dst.val) :=
          ⟨_, hwire, Or.inl hck_eq⟩
        have henc : Udp.Encodes ctx ⟨src.val, dst.val, octs (o.val.drop Udp.headerLen)⟩ (octs out.val) :=
          ⟨by scalar_tac, by scalar_tac, by rw [hlen8]; exact hmax, hbody⟩
        exact ⟨by simp only [true_iff]; exact hfits.2 ⟨h8, hmax⟩, fun _ => henc,
          fun h => by simp at h⟩
      | Omitted =>
        obtain ⟨out, houtok, hout⟩ := Library.ok_of_spec
          (seal_spec src dst (UScalar.cast .U16 (Slice.len o)) .Omitted s0 []
            (fun h => by cases h) o h8)
        have hrs := ProtoUdpEffect.seal_to_run houtok
        rw [ProtoUdpEffect.write_of_run (.wrote h1 h2 (.omitted hrb hrs)), WP.spec_ok]
        rw [hcast] at hout
        have hwire : octs out.val =
            Udp.layout ⟨src.val, dst.val, octs (o.val.drop Udp.headerLen)⟩ 0 := by
          rw [hout, Udp.layout, hlen8]
          simp only [List.map_append, octs_be2, Udp.headerLen, List.append_assoc]
        have homit : (0 : Nat) = Udp.noChecksum ∧ Udp.MayOmitChecksum ctx src.val dst.val :=
          ⟨rfl, hs rfl⟩
        have hbody : ∃ c, octs out.val =
            Udp.layout ⟨src.val, dst.val, octs (o.val.drop Udp.headerLen)⟩ c ∧
            (c = Udp.transmittedChecksum (Udp.computedChecksum ctx.checksumAddrs
              (Udp.layout ⟨src.val, dst.val, octs (o.val.drop Udp.headerLen)⟩ 0)) ∨
              c = Udp.noChecksum ∧ Udp.MayOmitChecksum ctx src.val dst.val) :=
          ⟨0, hwire, Or.inr homit⟩
        have henc : Udp.Encodes ctx ⟨src.val, dst.val, octs (o.val.drop Udp.headerLen)⟩ (octs out.val) :=
          ⟨by scalar_tac, by scalar_tac, by rw [hlen8]; exact hmax, hbody⟩
        exact ⟨by simp only [true_iff]; exact hfits.2 ⟨h8, hmax⟩, fun _ => henc,
          fun h => by simp at h⟩

/-- Named result of `datagram::write` for callers outside `UdpDatagram`. -/
structure WriteOut (net : datagram.Addresses) (ctx : Udp.SendCtx)
    (src dst : Std.U16) (sum : datagram.Checksum) (o : Slice U8) where
  wrote : Bool
  out : Slice U8
  call : datagram.write net src dst sum o = ok (wrote, out)
  iff : wrote = true ↔ Udp.headerLen ≤ o.length ∧
    Udp.Datagram.Fits ⟨src.val, dst.val, octs (o.val.drop Udp.headerLen)⟩
  encodes : wrote = true →
    Udp.Encodes ctx ⟨src.val, dst.val, octs (o.val.drop Udp.headerLen)⟩ (octs out.val)
  unchanged : wrote = false → out = o

theorem write_out (net : datagram.Addresses) (ctx : Udp.SendCtx)
    (ha : same net ctx.checksumAddrs) (src dst : Std.U16) (sum : datagram.Checksum)
    (hs : sum = .Omitted → Udp.MayOmitChecksum ctx src.val dst.val) (o : Slice U8) :
    Nonempty (WriteOut net ctx src dst sum o) := by
  obtain ⟨p, h, hp⟩ := Library.ok_of_spec (write_spec net ctx ha src dst sum hs o)
  have hq := id hp
  exact ⟨{ wrote := p.1, out := p.2, call := h, iff := hq.1, encodes := hq.2.1, unchanged := hq.2.2 }⟩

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
  obtain ⟨r⟩ := write_out net ctx ha src dst sum hs o
  have htail : (r.wrote = true ↔ Udp.headerLen ≤ o.length ∧
        Udp.Datagram.Fits ⟨src.val, dst.val, octs (o.val.drop Udp.headerLen)⟩) ∧
      (r.wrote = true →
        Udp.Encodes ctx ⟨src.val, dst.val, octs (o.val.drop Udp.headerLen)⟩ (octs r.out.val)) ∧
      (r.wrote = false → r.out = o) :=
    ⟨r.iff, r.encodes, r.unchanged⟩
  exact ⟨r.wrote, r.out, r.call, htail⟩

end UdpDatagram
