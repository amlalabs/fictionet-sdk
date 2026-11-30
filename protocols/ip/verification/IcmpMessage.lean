import FictionetProtoIp
import Ip.Facts.ProtoSpec
import IpCodecWire
import IcmpHeaderRfc
import IcmpChecksum

/-! # Whole ICMP and ICMPv6 messages against RFC 792 and RFC 4443

`icmp::read_v4` and `icmp::read_v6` read a whole message: the header through
`icmp::read` (`IcmpHeaderRfc`), then the checksum over every octet of the
message (`IpCodecWire.checksum_verifies` for ICMP; `IcmpChecksum.icmp6_checksum`
with the RFC 8200 8.1 / RFC 4443 2.3 pseudo-header for ICMPv6). The top
theorems state them against the receive rules of `rfc/ip` (`Icmp4HasError`,
`Icmp6HasError`, `Icmp6ChecksumVerifies`) and the meaning of the octets
(`icmp4Meaning`, `icmp6Meaning`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IcmpMessage

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

/-- When `icmp.read .V4` succeeds, the message is at least as long as its
type's minimum length (and therefore at least 4 octets). -/
theorem read4_ok_len (bytes : Slice U8) :
    icmp.read .V4 bytes ⦃ r =>
      match r with
      | .Ok _ => icmp4MinLength (icmpType (wire bytes.val)) ≤ (wire bytes.val).length
      | .Err _ => True ⦄ := by
  have hb : (wire bytes.val).length = bytes.length := by simp [Slice.length]
  unfold icmp.read
  dsimp only
  split
  · rw [WP.spec_ok]; trivial
  rename_i h2
  have h2' : 2 ≤ bytes.length := by scalar_tac
  obtain ⟨t0, _⟩ := IcmpHeaderRfc.kc bytes h2'
  rw [IcmpHeaderRfc.idx_lit bytes 0 (IcmpHeaderRfc.small _ (by norm_num)) (by omega),
    IcmpHeaderRfc.idx_lit bytes 1 (IcmpHeaderRfc.small _ (by norm_num)) (by omega)]
  simp only [bind_ok]
  step with IcmpHeaderRfc.code4_spec as ⟨r, hr⟩
  rw [hr]
  split_ifs with hz
  · simp only [bind_ok, WP.spec_ok]
  simp only [bind_ok]
  step with IcmpHeaderRfc.hlen4_spec as ⟨L, hL⟩
  have ml : IcmpHeaderRfc.hlen4 (byteAt (wire bytes.val) 0) =
      icmp4MinLength (icmpType (wire bytes.val)) := by
    unfold IcmpHeaderRfc.hlen4 icmp4MinLength icmpType; split_ifs <;> omega
  split
  · rw [WP.spec_ok]; trivial
  rename_i hin
  have l4 : 4 ≤ L.val := by rw [hL]; unfold IcmpHeaderRfc.hlen4; split_ifs <;> omega
  obtain ⟨w, hw, _⟩ := IcmpHeaderRfc.be16_ok bytes 2#usize (by scalar_tac)
  rw [hw, bind_ok]
  apply WP.spec_bind (IcmpHeaderRfc.read4_spec bytes h2' (by rw [t0, ← hL]; scalar_tac)
    (by rw [t0, (IcmpHeaderRfc.kc bytes h2').2]; exact hz))
  intro _ _
  rw [WP.spec_ok, ← ml, t0, ← hL, hb]
  scalar_tac

/-- When `icmp.read .V6` succeeds, the message is at least as long as its
type's minimum length (8 for RFC 4443 types, 4 for any other type). -/
theorem read6_ok_len (bytes : Slice U8) :
    icmp.read .V6 bytes ⦃ r =>
      match r with
      | .Ok _ => (if icmp6IsKnown (icmpType (wire bytes.val)) then 8 else 4) ≤ (wire bytes.val).length
      | .Err _ => True ⦄ := by
  have hb : (wire bytes.val).length = bytes.length := by simp [Slice.length]
  unfold icmp.read
  dsimp only
  split
  · rw [WP.spec_ok]; trivial
  rename_i h2
  have h2' : 2 ≤ bytes.length := by scalar_tac
  obtain ⟨t0, _⟩ := IcmpHeaderRfc.kc bytes h2'
  rw [IcmpHeaderRfc.idx_lit bytes 0 (IcmpHeaderRfc.small _ (by norm_num)) (by omega),
    IcmpHeaderRfc.idx_lit bytes 1 (IcmpHeaderRfc.small _ (by norm_num)) (by omega)]
  simp only [bind_ok]
  step with IcmpHeaderRfc.code6_spec as ⟨r, hr⟩
  rw [hr]
  by_cases hz : ((bytes.val[0]!).val = 128 ∨ (bytes.val[0]!).val = 129) ∧ (bytes.val[1]!).val ≠ 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hz)]; simp only [bind_ok, WP.spec_ok]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hz)]; simp only [bind_ok]
  step with IcmpHeaderRfc.hlen6_spec as ⟨L, hL⟩
  have ml : IcmpHeaderRfc.hlen6 (byteAt (wire bytes.val) 0) =
      (if icmp6IsKnown (icmpType (wire bytes.val)) then 8 else 4) := by
    unfold IcmpHeaderRfc.hlen6 icmpType icmp6IsKnown; simp
  split
  · rw [WP.spec_ok]; trivial
  rename_i hin
  have l4 : 4 ≤ L.val := by rw [hL]; unfold IcmpHeaderRfc.hlen6; split_ifs <;> omega
  obtain ⟨w, hw, _⟩ := IcmpHeaderRfc.be16_ok bytes 2#usize (by scalar_tac)
  rw [hw, bind_ok]
  apply WP.spec_bind (IcmpHeaderRfc.read6_spec bytes h2' (by rw [t0, ← hL]; scalar_tac)
    (by rw [t0, (IcmpHeaderRfc.kc bytes h2').2]; exact hz))
  intro _ _
  rw [WP.spec_ok, ← ml, t0, ← hL, hb]
  scalar_tac

/-- RFC 792 and RFC 1122 3.2.2, receiving an ICMP message: `icmp::read_v4`,
given all of the IP datagram's data, refuses every message a rule says must be
rejected (shorter than its type's format, `.truncated`; a checksum that does
not verify over the whole message, `.badChecksum`), accepts every message that
breaks no rule, and refuses only for a rule the octets break: `Cut` for
`.truncated`, `Code` for `.undefinedCode` (a code other than 0 where the format
says "Code 0", which a receiver may reject), `Checksum` for `.badChecksum`.
What it accepts gives the checksum field and a message that is the spec's
meaning of the octets (`icmp4Meaning`), field by field, with the data after
the header. -/
theorem icmp4_message_decode (bytes : Slice U8) :
    icmp.read_v4 bytes ⦃ r =>
      (∀ e, Icmp4HasError (wire bytes.val) e → e.mandatory = true → ∃ e', r = .Err e') ∧
      ((∀ e, ¬ Icmp4HasError (wire bytes.val) e) → ∃ h, r = .Ok h) ∧
      match r with
      | .Ok h =>
        h.checksum.val = be16 (wire bytes.val) 2 ∧
        icmp4Meaning (wire bytes.val) = (match h.message with
          | .V4EchoReply e =>
            some (.echoReply 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val)
              ((wire bytes.val).drop 8))
          | .V4DestinationUnreachable c n =>
            some (.destinationUnreachable (BitVec.ofNat 8 c.val)
              (match n with
               | .Unused => none
               | .Mtu v => some (BitVec.ofNat 16 v.val)) ((wire bytes.val).drop 8))
          | .V4SourceQuench => some (.sourceQuench 0 ((wire bytes.val).drop 8))
          | .V4Redirect c g =>
            some (.redirect (BitVec.ofNat 8 c.val) (BitVec.ofNat 32 (beNat (wire g.val) 0 4))
              ((wire bytes.val).drop 8))
          | .V4EchoRequest e =>
            some (.echo 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val)
              ((wire bytes.val).drop 8))
          | .V4TimeExceeded c => some (.timeExceeded (BitVec.ofNat 8 c.val) ((wire bytes.val).drop 8))
          | .V4ParameterProblem c p =>
            some (.parameterProblem (BitVec.ofNat 8 c.val) (BitVec.ofNat 8 p.val) ((wire bytes.val).drop 8))
          | .V4TimestampRequest t =>
            some (.timestamp 0 (BitVec.ofNat 16 t.echo.identifier.val)
              (BitVec.ofNat 16 t.echo.sequence.val) (BitVec.ofNat 32 t.originate.val)
              (BitVec.ofNat 32 t.receive.val) (BitVec.ofNat 32 t.transmit.val))
          | .V4TimestampReply t =>
            some (.timestampReply 0 (BitVec.ofNat 16 t.echo.identifier.val)
              (BitVec.ofNat 16 t.echo.sequence.val) (BitVec.ofNat 32 t.originate.val)
              (BitVec.ofNat 32 t.receive.val) (BitVec.ofNat 32 t.transmit.val))
          | .V4InformationRequest e =>
            some (.informationRequest 0 (BitVec.ofNat 16 e.identifier.val)
              (BitVec.ofNat 16 e.sequence.val))
          | .V4InformationReply e =>
            some (.informationReply 0 (BitVec.ofNat 16 e.identifier.val)
              (BitVec.ofNat 16 e.sequence.val))
          | .V4Unknown k c =>
            some (.unknown (BitVec.ofNat 8 k.val) (BitVec.ofNat 8 c.val) ((wire bytes.val).drop 4))
          | _ => none)
      | .Err e =>
        match e with
        | .Cut => Icmp4HasError (wire bytes.val) .truncated
        | .Code => Icmp4HasError (wire bytes.val) .undefinedCode
        | .Checksum => Icmp4HasError (wire bytes.val) .badChecksum
        | _ => False ⦄ := by
  obtain ⟨r, hr, hspec, hmin0⟩ := ok_of_spec (WP.spec_and (IcmpHeaderRfc.icmp4_header_decode bytes)
    (read4_ok_len bytes))
  unfold icmp.read_v4
  rw [hr, bind_ok]
  cases r with
  | Err e =>
    simp only [WP.spec_ok]
    rcases hspec with ⟨rfl, herr⟩ | ⟨rfl, herr⟩
    · exact ⟨fun _ _ _ => ⟨_, rfl⟩, fun hv => absurd herr (hv _), herr⟩
    · exact ⟨fun _ _ _ => ⟨_, rfl⟩, fun hv => absurd herr (hv _), herr⟩
  | Ok h =>
    have hmin : icmp4MinLength (icmpType (wire bytes.val)) ≤ (wire bytes.val).length := hmin0
    have h4 : 4 ≤ icmp4MinLength (icmpType (wire bytes.val)) := by
      unfold icmp4MinLength; split_ifs <;> omega
    obtain ⟨v, hv, hvc⟩ := ok_of_spec (IpCodecWire.checksum_verifies bytes)
    rw [hv, bind_ok]
    by_cases hz : v = 0#u16
    · have hver : ChecksumVerifies (wire bytes.val) := hvc.mp (by rw [hz]; rfl)
      simp only [hz, ↓reduceIte, WP.spec_ok]
      refine ⟨fun e he hm => ?_, fun _ => ⟨_, rfl⟩, hspec⟩
      cases e with
      | truncated => exact absurd he (by show ¬ (_ < _); omega)
      | badChecksum => exact absurd hver he.2
      | _ => cases hm
    · have hnv : ¬ ChecksumVerifies (wire bytes.val) := fun hc =>
        hz (UScalar.eq_of_val_eq (by rw [hvc.mpr hc]; rfl))
      have hbad : Icmp4HasError (wire bytes.val) .badChecksum := ⟨by omega, hnv⟩
      simp only [hz, ↓reduceIte, WP.spec_ok]
      exact ⟨fun _ _ _ => ⟨_, rfl⟩, fun hv => absurd hbad (hv _), hbad⟩

/-- RFC 4443 2.3, 2.4 and 4, receiving an ICMPv6 message: `icmp::read_v6`,
given the packet's source, its final destination and all of its upper-layer
data, refuses every message a rule says must be rejected (shorter than its
type's header, `.truncated`; a checksum that does not verify over the
pseudo-header and the whole message, `.badChecksum`, `Icmp6ChecksumVerifies`),
accepts every message that breaks no rule, and refuses only for a rule the
octets break: `Cut` for `.truncated`, `Code` for `.undefinedCode` (an Echo code
other than 0, which a receiver may reject), `Checksum` for `.badChecksum`. What
it accepts gives the checksum field and a message that is the spec's meaning of
the octets (`icmp6Meaning`). -/
theorem icmp6_message_decode (source destination : U128) (bytes : Slice U8) :
    icmp.read_v6 source destination bytes ⦃ r =>
      (∀ e, Icmp6HasError source.bv destination.bv (wire bytes.val) e →
        e.mandatory = true → ∃ e', r = .Err e') ∧
      ((∀ e, ¬ Icmp6HasError source.bv destination.bv (wire bytes.val) e) →
        ∃ h, r = .Ok h) ∧
      match r with
      | .Ok h =>
        h.checksum.val = be16 (wire bytes.val) 2 ∧
        icmp6Meaning (wire bytes.val) = (match h.message with
          | .V6DestinationUnreachable c =>
            some (.destinationUnreachable (BitVec.ofNat 8 c.val) ((wire bytes.val).drop 8))
          | .V6PacketTooBig mtu => some (.packetTooBig (BitVec.ofNat 32 mtu.val) ((wire bytes.val).drop 8))
          | .V6TimeExceeded c => some (.timeExceeded (BitVec.ofNat 8 c.val) ((wire bytes.val).drop 8))
          | .V6ParameterProblem c p =>
            some (.parameterProblem (BitVec.ofNat 8 c.val) (BitVec.ofNat 32 p.val) ((wire bytes.val).drop 8))
          | .V6EchoRequest e =>
            some (.echoRequest 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val)
              ((wire bytes.val).drop 8))
          | .V6EchoReply e =>
            some (.echoReply 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val)
              ((wire bytes.val).drop 8))
          | .V6Unknown k c =>
            some (if k.val < 128 then
                .otherError (BitVec.ofNat 8 k.val) (BitVec.ofNat 8 c.val) ((wire bytes.val).drop 4)
              else .otherInformational (BitVec.ofNat 8 k.val) (BitVec.ofNat 8 c.val) ((wire bytes.val).drop 4))
          | _ => none)
      | .Err e =>
        match e with
        | .Cut => Icmp6HasError source.bv destination.bv (wire bytes.val) .truncated
        | .Code => Icmp6HasError source.bv destination.bv (wire bytes.val) .undefinedCode
        | .Checksum => Icmp6HasError source.bv destination.bv (wire bytes.val) .badChecksum
        | _ => False ⦄ := by
  obtain ⟨r, hr, hspec, hmin0⟩ := ok_of_spec (WP.spec_and (IcmpHeaderRfc.icmp6_header_decode bytes)
    (read6_ok_len bytes))
  unfold icmp.read_v6
  rw [hr, bind_ok]
  cases r with
  | Err e =>
    simp only [WP.spec_ok]
    rcases hspec with ⟨rfl, herr⟩ | ⟨rfl, herr⟩
    · have hc := herr source.bv destination.bv
      exact ⟨fun _ _ _ => ⟨_, rfl⟩, fun hv => absurd hc (hv _), hc⟩
    · have hc := herr source.bv destination.bv
      exact ⟨fun _ _ _ => ⟨_, rfl⟩, fun hv => absurd hc (hv _), hc⟩
  | Ok h =>
    have hmin : (if icmp6IsKnown (icmpType (wire bytes.val)) then 8 else 4) ≤ (wire bytes.val).length := hmin0
    have h4 : 4 ≤ (if icmp6IsKnown (icmpType (wire bytes.val)) then 8 else 4) := by
      split <;> omega
    obtain ⟨v, hv, hvc⟩ := ok_of_spec (IcmpChecksum.icmp6_checksum source destination bytes)
    rw [hv, bind_ok]
    by_cases hz : v = 0#u16
    · have hver : Icmp6ChecksumVerifies source.bv destination.bv (wire bytes.val) :=
        hvc.mp (by rw [hz]; rfl)
      simp only [hz, ↓reduceIte, WP.spec_ok]
      refine ⟨fun e he hm => ?_, fun _ => ⟨_, rfl⟩, hspec⟩
      cases e with
      | truncated => exact absurd he (by show ¬ (_ < _); omega)
      | badChecksum => exact absurd hver he.2
      | undefinedCode => cases hm
    · have hnv : ¬ Icmp6ChecksumVerifies source.bv destination.bv (wire bytes.val) := fun hc =>
        hz (UScalar.eq_of_val_eq (by rw [hvc.mpr hc]; rfl))
      have hbad : Icmp6HasError source.bv destination.bv (wire bytes.val) .badChecksum :=
        ⟨by omega, hnv⟩
      simp only [hz, ↓reduceIte, WP.spec_ok]
      exact ⟨fun _ _ _ => ⟨_, rfl⟩, fun hv => absurd hbad (hv _), hbad⟩

#print axioms icmp4_message_decode
#print axioms icmp6_message_decode

end IcmpMessage
