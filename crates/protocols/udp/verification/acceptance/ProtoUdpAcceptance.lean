import RfcAcceptance
import UdpRfc
import UdpDatagram
import UdpContext
import UdpTunnelCodec

/-! # RFC acceptance: UDP headers and datagrams

The top theorems of `crates/protocols/udp` (`UdpRfc` for the header, `UdpDatagram`
for whole datagrams), each checked against the UDP spec (`rfc/udp`,
`UdpProtoSpec`), and the coverage of the spec's rules. Each mutant gives a
wrong answer that the spec rules out on one concrete header or datagram.
See `core/verification/README.md`, "The RFC acceptance test". -/

open Aeneas Aeneas.Std Result fictionet_proto_udp

namespace UdpAcceptance

/-- A slice of octets. -/
def sl (l : List U8) (h : l.length ≤ 4294967295 := by decide) : Slice U8 :=
  Slice.from l (by have := h; scalar_tac)

/-- A big-endian 16-bit field of two octets. -/
def be (hi lo : U8) : fictionet_pz.byteorder.U16 := Std.Array.make 2#usize [hi, lo]

/-- The header of four zero fields, whose Length is below eight. -/
def zero : udp.Header := ⟨be 0#u8 0#u8, be 0#u8 0#u8, be 0#u8 0#u8, be 0#u8 0#u8⟩

/-- The header from port 1 to port 0 with Length eight and no checksum. -/
def eight : udp.Header := ⟨be 0#u8 1#u8, be 0#u8 0#u8, be 0#u8 8#u8, be 0#u8 0#u8⟩

/-- `eight`'s octets. -/
def eightBytes : List U8 := [0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 8#u8, 0#u8, 0#u8]

/-- A receive context: IPv4 between two zero addresses, the source valid. -/
def ctx0 : Udp.RecvCtx := { addrs := .v4 [0, 0, 0, 0] [0, 0, 0, 0] rfl rfl, sourceInvalid := false }

/-- The worked datagram of `UdpProtoSpec`: from 192.0.2.1 port 1234 to
198.51.100.2 port 53, Length 11, the data "abc", and its checksum 0x4A37,
computed there by hand from RFC 768. -/
def exBytes : List U8 :=
  [4#u8, 210#u8, 0#u8, 53#u8, 0#u8, 11#u8, 0x4A#u8, 0x37#u8, 97#u8, 98#u8, 99#u8]

/-- Eight octets of room for a header, then the data "abc". -/
def exBlank : List U8 := [0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 97#u8, 98#u8, 99#u8]

/-- The worked datagram's addresses, translated. -/
def exNet : datagram.Addresses :=
  .V4 (Std.Array.make 4#usize [192#u8, 0#u8, 2#u8, 1#u8] rfl)
    (Std.Array.make 4#usize [198#u8, 51#u8, 100#u8, 2#u8] rfl)

/-- The worked datagram's addresses, in the spec. -/
def exAddrs : Udp.IpAddrs := .v4 [192, 0, 2, 1] [198, 51, 100, 2] rfl rfl

/-- The receiver of the worked datagram: its addresses, a valid source. -/
def exRecv : Udp.RecvCtx := { addrs := exAddrs, sourceInvalid := false }

/-- The sender of the worked datagram, checksums on (the default). -/
def exSend : Udp.SendCtx := { addrs := exAddrs }

/-- It has no options, so the checksum is over these addresses. -/
theorem exSend_checksumAddrs : exSend.checksumAddrs = exAddrs := Udp.sourceRouted_nil _

#rfc_acceptance UdpRfc.parse_rfc
  (witness := ⟨sl [], trivial⟩)
  (mutant udp.Header.parse := fun _ => ok (.Err .Short))
  (refutes := fun claim => by
    obtain ⟨r, hr, hm⟩ := claim (sl eightBytes)
    rw [Result.ok.injEq] at hr
    subst hr
    revert hm
    decide +kernel)
  (pin := 4442808566888825566)

#rfc_acceptance UdpRfc.parse_rejects_rfc
  (witness := ⟨sl [], ctx0, trivial⟩)
  (mutant udp.Header.parse := fun _ => ok (.Err .Short))
  (refutes := fun claim => by
    obtain ⟨r, hr, hm⟩ := claim (sl eightBytes) ctx0
    rw [Result.ok.injEq] at hr
    subst hr
    have hm' : Udp.parseHeader ((sl eightBytes).val.map fun b : U8 => (⟨b.bv⟩ : UInt8)) = none :=
      hm
    revert hm'
    decide +kernel)
  (pin := 4635476830591378518)

#rfc_acceptance UdpRfc.read_rfc
  (witness := ⟨Std.Array.make 8#usize eightBytes rfl, [], trivial⟩)
  (mutant udp.Header.pz_read := fun _ => ok zero)
  (refutes := fun claim => by
    obtain ⟨h, hh, hp⟩ := claim (Std.Array.make 8#usize eightBytes rfl) []
    rw [Result.ok.injEq] at hh
    subst hh
    revert hp
    decide +kernel)
  (pin := 3881031642337864307)

#rfc_acceptance UdpRfc.write_rfc
  (witness := ⟨eight, trivial⟩)
  (mutant udp.Header.pz_write := fun _ => ok (Std.Array.make 8#usize (List.replicate 8 0#u8)))
  (refutes := fun claim => by
    obtain ⟨a, ha, hm⟩ := claim eight
    rw [Result.ok.injEq] at ha
    subst ha
    revert hm
    decide +kernel)
  (pin := 7475410095221540104)

#rfc_acceptance UdpRfc.encode_rfc
  (witness := ⟨0#u16, 0#u16, 8#u16, 0#u16, [], by decide, trivial⟩)
  (mutant udp.Header.new := fun _ _ _ _ => ok zero)
  (refutes := fun claim => by
    obtain ⟨h, a, hh, ha, hm, -⟩ := claim 1#u16 0#u16 8#u16 0#u16 [] (by decide)
    rw [Result.ok.injEq] at hh
    subst hh
    rw [udp.Header.pz_write_eq, Result.ok.injEq] at ha
    subst ha
    revert hm
    decide +kernel)
  (pin := 8709923105514564993)

#rfc_acceptance UdpRfc.validate_rfc
  (witness := ⟨zero, trivial⟩)
  (mutant udp.Header.validate := fun _ => ok (.Ok ()))
  (refutes := fun claim => by
    obtain ⟨r, hr, hiff⟩ := claim zero
    rw [Result.ok.injEq] at hr
    subst hr
    have h8 := (hiff.1 rfl).2.2.1
    revert h8
    decide +kernel)
  (pin := 795086066056993723)

#rfc_acceptance UdpRfc.round_trip_rfc
  (witness := ⟨eight, by unfold Udp.Header.Writable; decide +kernel,
    udp.Header.toBytes eight, udp.Header.pz_write_eq eight, sl eightBytes, by decide +kernel,
    trivial⟩)
  (mutant udp.Header.parse := fun _ => ok (.Err .Short))
  (refutes := fun claim => by
    obtain ⟨rest, hp, -⟩ := claim eight (by unfold Udp.Header.Writable; decide +kernel)
      (udp.Header.toBytes eight) (udp.Header.pz_write_eq eight) (sl eightBytes) (by decide +kernel)
    simp at hp)
  (pin := 17585300014053325395)

#rfc_acceptance UdpDatagram.read_rfc
  (witness := ⟨sl [], trivial⟩)
  (mutant datagram.read := fun _ => ok (.Err .Short))
  (refutes := fun claim => by
    obtain ⟨r, hr, hm⟩ := claim (sl exBytes)
    rw [Result.ok.injEq] at hr
    subst hr
    obtain ⟨-, hrej⟩ := hm
    have h' : Udp.parseHeader ((sl exBytes).val.map fun b : U8 => (⟨b.bv⟩ : UInt8)) = none :=
      hrej ctx0
    revert h'
    decide +kernel)
  (pin := 4088317303851200147)

#rfc_acceptance UdpDatagram.computed_rfc
  (witness := ⟨exNet, exAddrs, ⟨by decide +kernel, by decide +kernel⟩, sl exBlank,
    by decide +kernel, trivial⟩)
  (mutant datagram.computed := fun _ _ => ok 0#u16)
  (refutes := fun claim => by
    obtain ⟨c, hc, hv⟩ := claim exNet exAddrs ⟨by decide +kernel, by decide +kernel⟩ (sl exBlank)
      (by decide +kernel)
    rw [Result.ok.injEq] at hc
    subst hc
    revert hv
    decide +kernel)
  (pin := 12889625214240807961)

#rfc_acceptance UdpDatagram.transmitted_rfc
  (witness := ⟨0#u16, trivial⟩)
  (mutant datagram.transmitted := fun c => ok c)
  (refutes := fun claim => by
    obtain ⟨x, hx, hv⟩ := claim 0#u16
    rw [Result.ok.injEq] at hx
    subst hx
    revert hv
    decide +kernel)
  (pin := 8620143190677352939)

#rfc_acceptance UdpDatagram.verify_rfc
  (witness := ⟨sl exBytes, exNet, exRecv, ⟨by decide +kernel, by decide +kernel⟩, trivial⟩)
  (mutant datagram.verify := fun _ _ => ok false)
  (refutes := fun claim => by
    obtain ⟨r, hr, hm⟩ := claim (sl exBytes) exNet exRecv ⟨by decide +kernel, by decide +kernel⟩
    obtain ⟨r', hr', hm'⟩ := UdpDatagram.read_rfc (sl exBytes)
    rw [hr, Result.ok.injEq] at hr'
    cases hr'
    rcases r with d | e
    · obtain ⟨hp, -⟩ := hm'
      obtain ⟨b, hb, hiff, -⟩ := hm
      rw [Result.ok.injEq] at hb
      subst hb
      have hpe : Udp.parseHeader ((sl exBytes).val.map fun b : U8 => (⟨b.bv⟩ : UInt8)) =
          some ⟨1234, 53, 11, 0x4A37⟩ := by decide +kernel
      rw [hpe, Option.some.injEq] at hp
      rw [← hp] at hiff
      have hm2 : Udp.ChecksumMatches exRecv
          ((sl exBytes).val.map fun b : U8 => (⟨b.bv⟩ : UInt8)) ⟨1234, 53, 11, 0x4A37⟩ := by
        decide +kernel
      exact absurd (hiff.2 hm2) (by decide)
    · obtain ⟨hno, -⟩ := hm'
      exact hno ⟨⟨1234, 53, 11, 0x4A37⟩, by decide +kernel,
        by unfold Udp.LengthOk; decide +kernel⟩)
  (pin := 15788281199150395092)

#rfc_acceptance UdpDatagram.write_rfc
  (witness := ⟨exNet, exSend, (by rw [exSend_checksumAddrs]; exact ⟨by decide +kernel, by decide +kernel⟩), 1234#u16, 53#u16,
    .Computed, (fun h => by cases h), sl exBlank, trivial⟩)
  (mutant datagram.write := fun _ _ _ _ o => ok (true, o))
  (refutes := fun claim => by
    obtain ⟨w, o', hw, -, henc, -⟩ := claim exNet exSend (by rw [exSend_checksumAddrs]; exact ⟨by decide +kernel, by decide +kernel⟩)
      1234#u16 53#u16 .Computed (fun h => by cases h) (sl exBlank)
    rw [Result.ok.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    obtain ⟨-, -, -, x, hx, -⟩ := henc rfl
    have h0 := congrArg List.head? hx
    have hd : (Udp.layout ⟨(1234#u16 : Std.U16).val, (53#u16 : Std.U16).val,
        ((sl exBlank).val.drop Udp.headerLen).map fun b : U8 => (⟨b.bv⟩ : UInt8)⟩ x).head? =
        (Udp.layout ⟨(1234#u16 : Std.U16).val, (53#u16 : Std.U16).val,
        ((sl exBlank).val.drop Udp.headerLen).map fun b : U8 => (⟨b.bv⟩ : UInt8)⟩ 0).head? := rfl
    rw [hd] at h0
    revert h0
    decide +kernel)
  (pin := 16164524389526459644)

/-- IPv6 addresses ::1 -> ::2, translated. -/
def exNet6 : datagram.Addresses :=
  .V6 (Std.Array.make 16#usize (List.replicate 15 0#u8 ++ [1#u8]) rfl)
    (Std.Array.make 16#usize (List.replicate 15 0#u8 ++ [2#u8]) rfl)

/-- IPv6 addresses ::1 -> ::2, in the spec. -/
def exAddrs6 : Udp.IpAddrs :=
  .v6 (List.replicate 15 0 ++ [1]) (List.replicate 15 0 ++ [2]) rfl rfl

/-- IPv6 receiver with default empty tunnel configuration and valid source. -/
def exRecv6 : Udp.RecvCtx := { addrs := exAddrs6, sourceInvalid := false }

/-- An 8-octet datagram from port 1234 to port 53 with zero checksum. -/
def exZeroV6Bytes : List U8 := [4#u8, 210#u8, 0#u8, 53#u8, 0#u8, 8#u8, 0#u8, 0#u8]

/-- Empty tunnel receive view on `Unit`. -/
def noRecvTunnels : datagram.ReceiveTunnels Unit :=
  ⟨fun _ _ => ok false, fun _ _ _ => ok false⟩

/-- Empty tunnel send view on `Unit`. -/
def noSendTunnels : datagram.SendTunnels Unit :=
  ⟨fun _ _ => ok none, fun _ _ => ok none⟩

/-- Empty local port view on `Unit`. -/
def noLocalPorts : datagram.LocalPorts Unit :=
  ⟨fun _ _ => ok false⟩

/-- Receive context for the worked IPv4 datagram. -/
def exRecvCtx4 : datagram.ReceiveContext :=
  ⟨exNet, .Valid, .Accept, some (.V4 (Std.Array.make 4#usize [198#u8, 51#u8, 100#u8, 2#u8] rfl))⟩

/-- Send context for the worked IPv4 datagram, checksums on. -/
def exSendCtx4 : datagram.SendContext := ⟨exNet, .On, .Default⟩

/-- Quoted IPv6 packet from ::1 port 1234 to ::2 port 53, translated and in the spec. -/
def exQuote6 : datagram.IcmpQuote := ⟨exNet6, 1234#u16, 53#u16⟩
def exSpecQuote6 : Udp.IcmpQuote := ⟨exAddrs6, 1234, 53⟩

/-- A slice of arbitrary elements. -/
def slOf {α : Type} (l : List α) (h : l.length ≤ 4294967295 := by decide) : Slice α :=
  Slice.from l (by have := h; scalar_tac)

#rfc_acceptance UdpContext.tunnel_enabled_rfc
  (witness := ⟨slOf [], Udp.noTunnelPorts, 53#u16, .nil, trivial⟩)
  (mutant datagram.tunnel_enabled := fun _ _ => ok true)
  (refutes := fun claim => by
    obtain ⟨b, hb, hiff⟩ := claim (slOf []) Udp.noTunnelPorts 53#u16 .nil
    rw [Result.ok.injEq] at hb
    subst hb
    have ht := hiff.1 rfl
    exact Bool.false_ne_true ht)
  (pin := 3829528248988389464)

#rfc_acceptance UdpContext.zero_checksum_permitted_rfc
  (witness := ⟨Unit, noRecvTunnels, (), exNet6, exRecv6, ⟨by decide +kernel, by decide +kernel⟩,
    53#u16, fun _ => rfl, trivial⟩)
  (mutant datagram.zero_checksum_permitted := fun _ _ _ _ => ok true)
  (refutes := fun claim => by
    obtain ⟨b, hb, hiff⟩ := claim Unit noRecvTunnels () exNet6 exRecv6
      ⟨by decide +kernel, by decide +kernel⟩ 53#u16 (fun _ => rfl)
    rw [Result.ok.injEq] at hb
    subst hb
    rcases hiff.1 rfl with h4 | ht
    · cases h4
    · exact Bool.false_ne_true ht)
  (pin := 6032392079342299657)

#rfc_acceptance UdpContext.zero_checksum_addresses_valid_rfc
  (witness := ⟨Unit, noRecvTunnels, (), exNet6, exRecv6, ⟨by decide +kernel, by decide +kernel⟩,
    53#u16, fun _ => rfl, trivial⟩)
  (mutant datagram.zero_checksum_addresses_valid := fun _ _ _ _ => ok true)
  (refutes := fun claim => by
    obtain ⟨b, hb, hiff⟩ := claim Unit noRecvTunnels () exNet6 exRecv6
      ⟨by decide +kernel, by decide +kernel⟩ 53#u16 (fun _ => rfl)
    rw [Result.ok.injEq] at hb
    subst hb
    rcases hiff.1 rfl with h4 | ht
    · cases h4
    · exact Bool.false_ne_true ht)
  (pin := 16396841837305549764)

#rfc_acceptance UdpContext.zero_checksum_error_rfc
  (witness := ⟨Unit, noRecvTunnels, (), sl exZeroV6Bytes, exNet6, exRecv6,
    ⟨by decide +kernel, by decide +kernel⟩, fun _ => rfl, trivial⟩)
  (mutant datagram.is_zero_checksum_error := fun _ _ _ _ => ok false)
  (refutes := fun claim => by
    obtain ⟨b, hb, hiff⟩ := claim Unit noRecvTunnels () (sl exZeroV6Bytes) exNet6 exRecv6
      ⟨by decide +kernel, by decide +kernel⟩ (fun _ => rfl)
    rw [Result.ok.injEq] at hb
    subst hb
    have hze : Udp.ZeroChecksumError exRecv6
        ((sl exZeroV6Bytes).val.map fun b : U8 => (⟨b.bv⟩ : UInt8)) :=
      ⟨⟨1234, 53, 8, 0⟩, by decide +kernel, rfl, rfl, fun h => Bool.false_ne_true h⟩
    exact Bool.false_ne_true (hiff.2 hze))
  (pin := 16393551649702639383)

/-- An IPv4 datagram that comes with an IPv6 specific destination is refused. -/
example (destination : Std.Array U8 16#usize) :
    datagram.specific_destination_valid exNet .Other (some (.V6 destination)) (slOf []) =
      ok false :=
  (ProtoUdpEffect.specific_destination_valid_effect _ _ _ _ _).mpr
    (.v4_unicast rfl (by decide +kernel) .v6)

#rfc_acceptance UdpContext.specific_destination_valid_rfc
  (witness := ⟨exNet, .Other, some (.V4 (Std.Array.make 4#usize [198#u8, 51#u8, 100#u8, 2#u8] rfl)),
    slOf [], exRecv, ⟨by decide +kernel, by decide +kernel⟩, rfl, by decide +kernel, rfl, trivial⟩)
  (mutant datagram.specific_destination_valid := fun _ _ _ _ => ok false)
  (refutes := fun claim => by
    obtain ⟨b, hb, hiff, -⟩ := claim exNet .Other
      (some (.V4 (Std.Array.make 4#usize [198#u8, 51#u8, 100#u8, 2#u8] rfl))) (slOf []) exRecv
      ⟨by decide +kernel, by decide +kernel⟩ rfl (by decide +kernel) rfl
    rw [Result.ok.injEq] at hb
    subst hb
    have hsd : Udp.SpecificDestinationValid exRecv := by
      unfold Udp.SpecificDestinationValid exRecv exAddrs
      decide +kernel
    exact Bool.false_ne_true (hiff.2 hsd))
  (pin := 3436755119264494718)

#rfc_acceptance UdpContext.receive_rfc
  (witness := ⟨Unit, noRecvTunnels, (), sl exBytes, exRecvCtx4, exRecv,
    ⟨by decide +kernel, by decide +kernel⟩, rfl, rfl, by decide +kernel,
    (by unfold Udp.SpecificDestinationValid exRecv exAddrs; decide +kernel),
    fun _ => rfl, fun _ => rfl, trivial⟩)
  (mutant datagram.receive := fun _ _ _ _ => ok (.Reject ⟨.InvalidSource, false, false⟩))
  (refutes := fun claim => by
    obtain ⟨o, ho, -, -, hm⟩ := claim Unit noRecvTunnels () (sl exBytes) exRecvCtx4 exRecv
      ⟨by decide +kernel, by decide +kernel⟩ rfl rfl (by decide +kernel)
      (by unfold Udp.SpecificDestinationValid exRecv exAddrs; decide +kernel)
      (fun _ => rfl) (fun _ => rfl)
    rw [Result.ok.injEq] at ho
    subst ho
    exact Bool.false_ne_true hm.1)
  (pin := 16126696136302990870)

#rfc_acceptance UdpContext.may_omit_checksum_rfc
  (witness := ⟨Unit, noSendTunnels, (), exSendCtx4, exSend, 1234#u16, 53#u16, fun _ => 0#u32,
    ⟨by decide +kernel, by decide +kernel⟩, rfl, rfl, fun _ => rfl, fun _ => rfl,
    (fun _ _ h _ => by rcases h with h | h <;> cases h), trivial⟩)
  (mutant datagram.may_omit_checksum := fun _ _ _ _ _ => ok true)
  (refutes := fun claim => by
    obtain ⟨b, hb, hiff⟩ := claim Unit noSendTunnels () exSendCtx4 exSend 1234#u16 53#u16
      (fun _ => 0#u32) ⟨by decide +kernel, by decide +kernel⟩ rfl rfl (fun _ => rfl) (fun _ => rfl)
      (fun _ _ h _ => by rcases h with h | h <;> cases h)
    rw [Result.ok.injEq] at hb
    subst hb
    obtain ⟨-, hdisj⟩ := hiff.1 rfl
    rcases hdisj with ⟨-, hoff⟩ | ⟨hv6, -⟩
    · cases hoff
    · cases hv6)
  (pin := 12969175501082592574)

#rfc_acceptance UdpContext.write_recommended_rfc
  (witness := ⟨Unit, noSendTunnels, (), exSendCtx4, slOf [], 0#usize,
    ⟨1234#u16, 53#u16, .Computed⟩, sl exBlank, exSend, fun _ => 0#u32,
    ⟨by decide +kernel, by decide +kernel⟩, rfl, rfl, Udp.sourceRouted_nil _, rfl, rfl, fun _ => rfl, fun _ => rfl,
    (fun _ _ h _ => by rcases h with h | h <;> cases h), trivial⟩)
  (mutant datagram.write_recommended := fun _ _ _ _ _ _ o => ok (false, o))
  (refutes := fun claim => by
    obtain ⟨w, o', hw, hiff, -⟩ := claim Unit noSendTunnels () exSendCtx4 (slOf []) 0#usize
      ⟨1234#u16, 53#u16, .Computed⟩ (sl exBlank) exSend (fun _ => 0#u32)
      ⟨by decide +kernel, by decide +kernel⟩ rfl rfl (Udp.sourceRouted_nil _) rfl rfl (fun _ => rfl) (fun _ => rfl)
      (fun _ _ h _ => by rcases h with h | h <;> cases h)
    rw [Result.ok.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    have hok : Udp.headerLen ≤ (sl exBlank).length ∧
        Udp.Datagram.Fits ⟨(1234#u16 : Std.U16).val, (53#u16 : Std.U16).val,
          ((sl exBlank).val.drop Udp.headerLen).map fun b : U8 => (⟨b.bv⟩ : UInt8)⟩ ∧
        (1234#u16 : Std.U16).val ≠ 0 ∧
        (datagram.Checksum.Computed = .Omitted →
          Udp.MayOmitChecksum exSend (1234#u16 : Std.U16).val (53#u16 : Std.U16).val) :=
      ⟨by decide +kernel, ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
        by decide +kernel, fun h => by cases h⟩
    exact Bool.false_ne_true (hiff.2 hok))
  (pin := 5857555418329763479)

#rfc_acceptance UdpContext.quote_originated_rfc
  (witness := ⟨Unit, noLocalPorts, (), exQuote6, slOf [], exSpecQuote6, [], (fun _ => False),
    ⟨by decide +kernel, by decide +kernel⟩, rfl, rfl, fun _ => ⟨false, rfl, by simp⟩, trivial⟩)
  (mutant datagram.quote_originated := fun _ _ _ _ => ok true)
  (refutes := fun claim => by
    obtain ⟨b, hb, hiff⟩ := claim Unit noLocalPorts () exQuote6 (slOf []) exSpecQuote6 []
      (fun _ => False) ⟨by decide +kernel, by decide +kernel⟩ rfl rfl
      (fun _ => ⟨false, rfl, by simp⟩)
    rw [Result.ok.injEq] at hb
    subst hb
    exact (hiff.1 rfl).2)
  (pin := 13846277501886616021)

#rfc_acceptance UdpContext.icmp_act_allowed_rfc
  (witness := ⟨Unit, noLocalPorts, (), exQuote6, .Omitted, slOf [], exSpecQuote6, [],
    (fun _ => False), ⟨by decide +kernel, by decide +kernel⟩, rfl, rfl,
    fun _ => ⟨false, rfl, by simp⟩, trivial⟩)
  (mutant datagram.icmp_act_allowed := fun _ _ _ _ _ => ok true)
  (refutes := fun claim => by
    obtain ⟨b, hb, hact, -⟩ := claim Unit noLocalPorts () exQuote6 .Omitted (slOf []) exSpecQuote6
      [] (fun _ => False) ⟨by decide +kernel, by decide +kernel⟩ rfl rfl
      (fun _ => ⟨false, rfl, by simp⟩)
    rw [Result.ok.injEq] at hb
    subst hb
    exact (hact rfl rfl rfl).2)
  (pin := 11838375834917582189)

/- The crate reads and writes the eight header octets (RFC 768 Format and
Fields, `UdpRfc`), whole datagrams (`UdpDatagram`), and the full context-aware
UDP receive, send, tunnel-port, specific-destination and ICMPv6 origin rules
(`UdpContext`). Every rule of `UdpProtoSpec` is covered.

Two rules of RFC 6936 section 5 are not rules on any UDP code, codec or layer.
Each is a Prop over
`Udp.TunnelAssessment`, a description of a tunnel protocol's design and
deployment (its corruption rate, its own integrity checks, keepalives,
fallback), and over no datagram, octet, address or port. No function in the
SDK computes or decides a `TunnelAssessment`, and the SDK has no tunnel
protocol that uses zero UDP checksums: `crates/layers/udp` enables no tunnel mode
(`UdpLayer/Top/CallForm.lean`, `facts.sendTunnelPorts = Udp.noTunnelPorts`;
`UdpLayerRfc.no_tunnel`). On 2026-11-24 they moved, unchanged, to their own
optional spec, `UdpTunnelExtSpec`, listed below as optional, not implemented.
* `Udp.TunnelRequirements` (see also RFC 8085 section 3.4.1) applies RFC 6936 section 5 items 3-5:
  "This section is an applicability statement that identifies requirements
  and recommendations for protocols and tunnel encapsulations that are
  transported over an IPv6 transport flow (e.g., a tunnel) that does not
  perform a UDP checksum calculation to verify the integrity at the transport
  endpoints". The spec makes
  it a field of `Udp.TunnelMode` (`requirements`), so whoever enables a
  tunnel mode must supply the proof for that tunnel protocol; the UDP code
  takes it as given and cannot establish it.
* `Udp.TunnelRecommendations` (RFC 6936 section 5 items 2, 6, 7):
  "An integrity mechanism is always RECOMMENDED at the transported protocol
  layer", and keepalive messages with zero and calculated checksums for
  protocols with control feedback. These bind the transported protocol.
Should cover: the package of a tunnel protocol that enables zero-checksum
mode, once one exists. -/
#rfc_coverage (spec := Udp.Spec.ProtoSpec)
  Udp.decodeHeader => UdpRfc.parse_rfc
  Udp.parseHeader => UdpRfc.read_rfc
  Udp.headerBytes => UdpRfc.write_rfc
  Udp.Header.Writable => UdpRfc.validate_rfc
  Udp.LengthOk => UdpDatagram.read_rfc
  Udp.datagramBytes => UdpDatagram.read_rfc
  Udp.datagramData => UdpDatagram.read_rfc
  Udp.computedChecksum => UdpDatagram.computed_rfc
  Udp.transmittedChecksum => UdpDatagram.transmitted_rfc
  Udp.ChecksumMatches => UdpDatagram.verify_rfc
  Udp.Encodes => UdpDatagram.write_rfc
  Udp.Datagram.Fits => UdpDatagram.write_rfc
  Udp.RejectAllowed => UdpContext.receive_rfc
  Udp.EncodesRecommended => UdpContext.write_recommended_rfc
  Udp.AcceptAllowed => UdpContext.receive_rfc
  Udp.Receive => UdpContext.receive_rfc
  Udp.ReceiveRecommended => UdpContext.receive_rfc
  Udp.ZeroChecksumPermitted => UdpContext.zero_checksum_permitted_rfc
  Udp.ZeroChecksumAddressesValid => UdpContext.zero_checksum_addresses_valid_rfc
  Udp.ZeroChecksumError => UdpContext.zero_checksum_error_rfc
  Udp.SpecificDestinationValid => UdpContext.specific_destination_valid_rfc
  Udp.IpDelivery => UdpContext.specific_destination_valid_rfc
  Udp.MayOmitChecksum => UdpContext.may_omit_checksum_rfc
  Udp.TunnelEnabled => UdpContext.tunnel_enabled_rfc
  Udp.IcmpQuote.Originated => UdpContext.quote_originated_rfc
  Udp.IcmpActAllowed => UdpContext.icmp_act_allowed_rfc

/-- Example tunnel assessment meeting both `TunnelRequirements` and `TunnelRecommendations`. -/
def exTunnelAssessment : Udp.TunnelAssessment :=
  { protocol := "gue"
    payload := .ip
    significantCorruptionIncreaseCanOccur := false
    additionalIntegrityVerification := true
    nonIpDesignedForUnprotectedDelivery := false
    headerCorruptionAccumulatesIncorrectState := false
    controlFeedback := true
    canFallBackToChecksum := true
    keepalivesWithZeroChecksum := true
    keepalivesWithChecksum := true
    deployedInGeneralInternet := true }

def exTunnelMode : Udp.TunnelMode :=
  { assessment := exTunnelAssessment
    requirements := ⟨rfl, fun _ => rfl, fun _ => rfl⟩
    addressesValid := fun _ => true }

def exTunnelPorts6080 : Udp.TunnelPorts :=
  { entries := [⟨exTunnelMode, 6080, 6080, Nat.le_refl _, by decide, by decide⟩]
    notGlobal := ⟨1, by decide, by decide, rfl⟩ }

def exSendTunnels6080 : datagram.SendTunnels Unit :=
  ⟨fun _ p => ok (if p = 6080#u16 then some 1#u32 else none),
   fun _ p => ok (if p = 6080#u16 then some 1#u32 else none)⟩

def exSendCtx6 : datagram.SendContext := ⟨exNet6, .On, .Default⟩

def exTunnelSend6 : Udp.SendCtx :=
  { addrs := exAddrs6
    tunnelPorts := exTunnelPorts6080
    receiverTunnelPorts := exTunnelPorts6080 }

theorem exSendTunnels6080_mode (p : Std.U16) :
    (if p = 6080#u16 then some 1#u32 else none) =
      ((exTunnelPorts6080.modeAt p.val).map fun _ => 1#u32) := by
  by_cases hp : p = 6080#u16
  · subst hp
    decide +kernel
  · have hne : p.val ≠ 6080 := fun e => hp (UScalar.eq_of_val_eq (by simpa using e))
    have hnot : ¬ (6080 ≤ p.val ∧ p.val ≤ 6080) := by omega
    simp [exTunnelPorts6080, Udp.TunnelPorts.modeAt, hnot, hp]

theorem exTunnelPorts6080_mode6080 :
    exTunnelPorts6080.modeAt (6080#u16 : Std.U16).val = some exTunnelMode := by
  have hv : (6080#u16 : Std.U16).val = 6080 := rfl
  simp [exTunnelPorts6080, Udp.TunnelPorts.modeAt, hv]

theorem exTunnelPorts6080_mode1234 :
    exTunnelPorts6080.modeAt (1234#u16 : Std.U16).val = none := by
  have hv : (1234#u16 : Std.U16).val = 1234 := rfl
  simp [exTunnelPorts6080, Udp.TunnelPorts.modeAt, hv]

theorem exTunnelPorts6080_inj (m₁ m₂ : Udp.TunnelMode)
    (h1 : exTunnelPorts6080.modeAt (1234#u16 : Std.U16).val = some m₁ ∨
      exTunnelPorts6080.modeAt (6080#u16 : Std.U16).val = some m₁)
    (h2 : exTunnelPorts6080.modeAt (6080#u16 : Std.U16).val = some m₂) :
    ((1#u32 : Std.U32) = 1#u32 ↔ m₁.assessment.protocol = m₂.assessment.protocol) := by
  rw [exTunnelPorts6080_mode1234, exTunnelPorts6080_mode6080] at h1
  rw [exTunnelPorts6080_mode6080] at h2
  rcases h1 with hnone | hm1
  · cases hnone
  · injection hm1 with hm1'
    injection h2 with hm2'
    subst hm1' hm2'
    simp

#rfc_acceptance UdpTunnelCodec.tunnel_requirements_permitted_rfc
  (witness := ⟨Unit, noRecvTunnels, (), exNet6, exRecv6, ⟨by decide +kernel, by decide +kernel⟩,
    rfl, 53#u16, fun _ => rfl, trivial⟩)
  (mutant datagram.zero_checksum_permitted := fun _ _ _ _ => ok true)
  (refutes := fun claim => by
    obtain ⟨b, hb, hiff⟩ := claim Unit noRecvTunnels () exNet6 exRecv6
      ⟨by decide +kernel, by decide +kernel⟩ rfl 53#u16 (fun _ => rfl)
    rw [Result.ok.injEq] at hb
    subst hb
    obtain ⟨m, hm, -⟩ := hiff.1 rfl
    cases hm)
  (pin := 17979607809143027421)

#rfc_acceptance UdpTunnelCodec.tunnel_recommendations_keepalive_rfc
  (witness := ⟨Unit, exSendTunnels6080, (), exSendCtx6, slOf [], 0#usize, 1234#u16, 6080#u16,
    sl exBlank, exTunnelSend6, exTunnelMode, fun _ => 1#u32,
    ⟨by decide +kernel, by decide +kernel⟩, rfl, rfl, rfl, rfl, rfl, rfl,
    exTunnelPorts6080_mode6080, exTunnelPorts6080_mode6080,
    ⟨rfl, fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩,
    rfl, rfl, by decide +kernel, ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
    by decide +kernel, fun p => congrArg ok (exSendTunnels6080_mode p),
    fun p => congrArg ok (exSendTunnels6080_mode p), exTunnelPorts6080_inj, trivial⟩)
  (mutant datagram.write_recommended := fun _ _ _ _ _ _ o => ok (false, o))
  (refutes := fun claim => by
    obtain ⟨-, -, o0, hw0, -⟩ := claim Unit exSendTunnels6080 () exSendCtx6 (slOf [])
      0#usize 1234#u16 6080#u16 (sl exBlank) exTunnelSend6 exTunnelMode (fun _ => 1#u32)
      ⟨by decide +kernel, by decide +kernel⟩ rfl rfl rfl rfl rfl rfl
      exTunnelPorts6080_mode6080 exTunnelPorts6080_mode6080
      ⟨rfl, fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩
      rfl rfl (by decide +kernel) ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
      (by decide +kernel) (fun p => congrArg ok (exSendTunnels6080_mode p))
      (fun p => congrArg ok (exSendTunnels6080_mode p)) exTunnelPorts6080_inj
    rw [Result.ok.injEq, Prod.mk.injEq] at hw0
    exact Bool.false_ne_true hw0.1)
  (pin := 15002596780368587233)

#rfc_acceptance UdpTunnelCodec.tunnel_recommendations_fallback_rfc
  (witness := ⟨Unit, exSendTunnels6080, (), exSendCtx6, slOf [], 0#usize, 1234#u16, 6080#u16,
    sl exBlank, exTunnelSend6, exTunnelMode, fun _ => 1#u32,
    ⟨by decide +kernel, by decide +kernel⟩, rfl, rfl, Udp.sourceRouted_nil _, rfl,
    ⟨rfl, fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩,
    rfl, rfl, by decide +kernel, ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
    by decide +kernel, fun p => congrArg ok (exSendTunnels6080_mode p),
    fun p => congrArg ok (exSendTunnels6080_mode p), exTunnelPorts6080_inj, trivial⟩)
  (mutant datagram.write_recommended := fun _ _ _ _ _ _ o => ok (false, o))
  (refutes := fun claim => by
    obtain ⟨-, -, o1, hw1, -⟩ := claim Unit exSendTunnels6080 () exSendCtx6 (slOf [])
      0#usize 1234#u16 6080#u16 (sl exBlank) exTunnelSend6 exTunnelMode (fun _ => 1#u32)
      ⟨by decide +kernel, by decide +kernel⟩ rfl rfl (Udp.sourceRouted_nil _) rfl
      ⟨rfl, fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩
      rfl rfl (by decide +kernel) ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
      (by decide +kernel) (fun p => congrArg ok (exSendTunnels6080_mode p))
      (fun p => congrArg ok (exSendTunnels6080_mode p)) exTunnelPorts6080_inj
    rw [Result.ok.injEq, Prod.mk.injEq] at hw1
    exact Bool.false_ne_true hw1.1)
  (pin := 1638825267741292755)

/-! The tunnel protocol's own requirements and keepalive recommendations
(`UdpTunnelExtSpec`), covered over `datagram::zero_checksum_permitted`,
`datagram::may_omit_checksum` and `datagram::write_recommended`. -/
#rfc_coverage (spec := Udp.Spec.TunnelExt)
  Udp.TunnelRequirements => UdpTunnelCodec.tunnel_requirements_permitted_rfc
  Udp.TunnelRecommendations => UdpTunnelCodec.tunnel_recommendations_keepalive_rfc

end UdpAcceptance
