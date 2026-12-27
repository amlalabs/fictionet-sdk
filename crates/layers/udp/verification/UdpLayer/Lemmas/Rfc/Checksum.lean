import UdpLayer.Lemmas.Rfc.Octets
import UdpLayer.Effect.ChecksumOk

/-! # The checksum check

`checksum_ok_spec`: `checksum_ok` accepts exactly the datagrams whose
Checksum field `rfc/udp` reads as correct over the addresses IP handed up. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerRfc

/-- An octet moved up eight bits. -/
theorem shift8 (x : U16) (hx : x.val < 256) :
    ∃ z : U16, x <<< 8#i32 = ok z ∧ z.val = x.val * 256 := by
  obtain ⟨z, hz, hzv, -⟩ := ok_of_spec (U16.ShiftLeft_IScalar_spec x 8#i32 (by decide) (by decide))
  refine ⟨z, hz, ?_⟩
  rw [hzv]
  simp only [show (8#i32).toNat = 8 from rfl, Nat.shiftLeft_eq, U16.size]
  have : x.val * 2 ^ 8 < 2 ^ U16.numBits := by simp [U16.numBits]; omega
  rw [Nat.mod_eq_of_lt this]
  rfl

/-- The low octet joined under a shifted high one. -/
theorem or_low (z : U16) (lo : U8) (n : Nat) (hz : z.val = n * 256) :
    (z ||| core.convert.num.FromU16U8.from lo).val = n * 256 + lo.val := by
  have hlo : lo.val < 256 := by scalar_tac
  rw [UScalar.val_or, hz, core.convert.num.FromU16U8.from_val_eq]
  have := Nat.shiftLeft_add_eq_or_of_lt (i := 8) (by simpa using hlo) n
  rw [Nat.shiftLeft_eq] at this
  simp only [show (2 : Nat) ^ 8 = 256 from rfl] at this
  omega

theorem be16_val (b6 b7 : U8) : Udp.be16 ⟨b6.bv⟩ ⟨b7.bv⟩ = b6.val * 256 + b7.val := by
  show Wire.beNat (Udp.toWire (octs [b6, b7])) = _
  rw [UdpDatagram.toWire_octs]
  simp [Wire.beNat]

/-- `b6` and `b7` are octets 6 and 7 of `o` (the Checksum field), and the
field `H` reads is the number they make. -/
structure ChecksumOctets (o : Slice U8) (H : Udp.Header) (b6 b7 : U8) : Prop where
  /-- Octet 6 is `b6`. -/
  at6 : Slice.index_usize o 6#usize = ok b6
  /-- Octet 7 is `b7`. -/
  at7 : Slice.index_usize o 7#usize = ok b7
  /-- The Checksum field is `b6` then `b7`, big-endian. -/
  field : H.checksum = b6.val * 256 + b7.val

/-- A header that parses from `o` reads its Checksum field from octets 6 and 7. -/
theorem checksum_octets (o : Slice U8) (H : Udp.Header)
    (hp : Udp.parseHeader (octs o.val) = some H) : ∃ b6 b7, ChecksumOctets o H b6 b7 := by
  refine match hv : o.val with
    | _ :: _ :: _ :: _ :: _ :: _ :: b6 :: b7 :: rest => ?_
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] => by
      rw [hv] at hp; simp [Udp.parseHeader] at hp
  rw [hv] at hp
  simp only [List.map_cons, Udp.parseHeader, Option.some.injEq] at hp
  refine ⟨b6, b7, { at6 := ?_, at7 := ?_, field := ?_ }⟩
  · simp only [Slice.index_usize, Slice.getElem?_Usize_eq, hv]
    rfl
  · simp only [Slice.index_usize, Slice.getElem?_Usize_eq, hv]
    rfl
  · rw [← hp]
    exact be16_val b6 b7

/-- `checksum_ok` on a datagram's octets: a nonzero Checksum field is the
one a sender places for these addresses, or the field is zero and the
addresses are IPv4. -/
theorem checksum_ok_spec (src dst : fictionet_core.addresses.Address) (A : Udp.IpAddrs)
    (hA : SameIp src dst A) (o : Slice U8) (h8 : Udp.headerLen ≤ o.length) (H : Udp.Header)
    (hp : Udp.parseHeader (octs o.val) = some H) :
    ∃ c, checksum_ok src dst o = ok c ∧
      (c = true ↔ ((H.checksum ≠ Udp.noChecksum ∧
          H.checksum = Udp.transmittedChecksum (Udp.computedChecksum A (octs o.val))) ∨
        (H.checksum = Udp.noChecksum ∧ A.isV6 = false))) := by
  obtain ⟨b6, b7, hco⟩ := checksum_octets o H hp
  have hH := hco.field
  have i6 := hco.at6
  have i7 := hco.at7
  have hb6 : (core.convert.num.FromU16U8.from b6).val < 256 := by
    rw [core.convert.num.FromU16U8.from_val_eq]; scalar_tac
  obtain ⟨z, hz, hzv⟩ := shift8 _ hb6
  rw [core.convert.num.FromU16U8.from_val_eq] at hzv
  have hf := or_low z b7 b6.val hzv
  have hfield : UdpEffect.ChecksumOkField o (z ||| core.convert.num.FromU16U8.from b7) :=
    .mk i6 hz i7
  by_cases h0 : (z ||| core.convert.num.FromU16U8.from b7) = 0#u16
  · have hv : H.checksum = 0 := by
      have := congrArg UScalar.val h0
      rw [hf] at this
      simp at this
      omega
    have hfield0 : UdpEffect.ChecksumOkField o 0#u16 := by rw [← h0]; exact hfield
    match src, dst, A, hA with
    | .V4 _, .V4 _, .v4 _ _ _ _, _ =>
      refine ⟨true, UdpEffect.checksum_ok_of_run (.zero_v4 hfield0), ?_⟩
      simp [hv, Udp.noChecksum, Udp.IpAddrs.isV6]
    | .V6 _, .V6 _, .v6 _ _ _ _, _ =>
      refine ⟨false, UdpEffect.checksum_ok_of_run (.zero_v6 hfield0), ?_⟩
      simp [hv, Udp.noChecksum, Udp.IpAddrs.isV6]
  · have hv : H.checksum ≠ 0 := by
      intro e
      apply h0
      apply UScalar.eq_of_val_eq
      rw [hf]
      simp
      omega
    obtain ⟨x, hx, hsame⟩ := udp_addresses_spec src dst A hA
    obtain ⟨c, hc, hiff⟩ := ok_of_spec (UdpDatagram.verify_spec x A hsame o h8)
    refine ⟨c, UdpEffect.checksum_ok_of_run (.verified hfield h0 hx hc), ?_⟩
    rw [hiff]
    constructor
    · intro hall
      exact Or.inl ⟨hv, hall H hp⟩
    · rintro (⟨-, e⟩ | ⟨e, -⟩)
      · intro H' hH'
        rw [hp] at hH'
        cases hH'
        exact e
      · exact absurd e hv

end UdpLayerRfc
