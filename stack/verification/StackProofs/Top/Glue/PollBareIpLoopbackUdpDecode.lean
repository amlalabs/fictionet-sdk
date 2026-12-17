import StackProofs.Top.Glue.PollBareIpLoopbackUdpEmit
import UdpLayer.Lemmas.Rfc.Checksum
import UdpLayer.Lemmas.Rfc.Options
import UdpLayer.Effect.Take
import DatagramsInterface.Lemmas.Read
import Udp.Facts.WireProofs

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev addr := bareIpLoopbackCidr.address
private abbrev octets := core.num.U32.to_be_bytes addr
private abbrev localIp := addresses.Address.V4 octets

/-- The UDP decoder accepts the emitted datagram, reads both caller ports, and
checks the checksum over the original bytes and loopback pseudo-header. -/
theorem bare_ip_loopback_udp_read (bytes data : Slice U8) (portA portB : U16)
    (encoded : Udp.Encodes { addrs := bareIpLoopbackUdpAddresses } ⟨portA.val, portB.val, octs data.val⟩
      (octs bytes.val)) :
    ∃ parsed : fictionet_proto_udp.datagram.Datagram,
      fictionet_proto_udp.datagram.read bytes = ok (.Ok parsed) ∧ parsed.octets = bytes ∧
      UdpEffect.TakePorts parsed portA portB ∧ checksum_ok localIp localIp bytes = ok true ∧
      parsed.data.val = data.val ∧ Udp.parseHeader (octs bytes.val) = some (spec parsed.header) := by
  let d : Udp.Datagram := ⟨portA.val, portB.val, octs data.val⟩
  obtain ⟨fromPort, toPort, fit, check, layout, field⟩ := encoded
  have bounded : check < 65536 := by
    rcases field with eq | ⟨eq, _⟩
    · rw [eq]
      unfold Udp.transmittedChecksum Udp.computedChecksum Wire.internetChecksum
      split <;> omega
    · rw [eq]
      decide
  let h : Udp.Header := ⟨portA.val, portB.val, Udp.headerLen + (octs data.val).length, check⟩
  have writable : h.Writable :=
    ⟨fromPort, toPort, by simp [h], by unfold Udp.maxLength at fit; dsimp [h, d] at fit ⊢; omega, bounded⟩
  have parsedHeader : Udp.parseHeader (octs bytes.val) = some h := by
    rw [layout, Udp.layout_eq]
    exact Udp.parseHeader_headerBytes h writable _
  have length : bytes.length = h.length := by
    have longer := congrArg List.length layout
    rwa [UdpLayerRfc.octs_length, Udp.layout_eq, List.length_append, Udp.length_headerBytes] at longer
  have fullLen : h.length = (octs bytes.val).length := by
    rw [UdpLayerRfc.octs_length]
    exact length.symm
  have lengthOk : Udp.LengthOk (octs bytes.val) h := by
    unfold Udp.LengthOk
    rw [← fullLen]
    exact ⟨writable.2.2.1, le_rfl⟩
  obtain ⟨read, call, facts⟩ := Library.ok_of_spec (UdpDatagram.read_spec bytes)
  cases read with
  | Err e => exact (facts.1 ⟨h, parsedHeader, lengthOk⟩).elim
  | Ok packet =>
    obtain ⟨parse, _, octetsRead, dataRead⟩ := facts
    have fields : (spec packet.header) = h := Option.some.inj (parse.symm.trans parsedHeader)
    rw [fields, Udp.datagramBytes, fullLen, List.take_length] at octetsRead
    have sameBytes : packet.octets = bytes := Slice.ext _ _ (UdpLayerRfc.octs_inj octetsRead)
    have body : packet.data.val = data.val := by
      apply UdpLayerRfc.octs_inj
      rw [dataRead, fields, Udp.datagramData, Udp.datagramBytes, fullLen, List.take_length, layout, Udp.layout_eq]
      exact List.drop_left' (Udp.length_headerBytes _)
    have ports : UdpEffect.TakePorts packet portA portB := by
      have getA := congrArg Udp.Header.srcPort fields
      have getB := congrArg Udp.Header.dstPort fields
      exact ⟨congrArg ok (UScalar.eq_of_val_eq getA), congrArg ok (UScalar.eq_of_val_eq getB)⟩
    have side : UdpLayerRfc.SameIp localIp localIp bareIpLoopbackUdpAddresses := ⟨rfl, rfl⟩
    obtain ⟨correct, verify, iffCheck⟩ :=
      UdpLayerRfc.checksum_ok_spec localIp localIp bareIpLoopbackUdpAddresses side bytes (by
        rw [length]; exact writable.2.2.1) h parsedHeader
    have accepted : correct = true := by
      apply iffCheck.mpr
      rcases field with eq | ⟨eq, _⟩
      · left
        change check ≠ Udp.noChecksum ∧ _
        rw [layout, Udp.computedChecksum_layout]
        exact ⟨eq ▸ Udp.transmittedChecksum_ne_zero _, eq⟩
      · exact Or.inr ⟨eq, rfl⟩
    exact ⟨packet, call, sameBytes, ports, verify.trans (congrArg ok accepted), body, parse⟩

/-- Extract the exact UDP bytes from IP's bounded datagram and verify the
native transport reads needed before looking up a socket. -/
theorem bare_ip_loopback_udp_decode (d : fictionet_interface_datagrams.Datagram (Slice U8))
    (frame data : Slice U8) (portA portB : U16)
    (packet : d.packet = frame) (start : d.start = 20#u32) (stop : d.end = UScalar.cast .U32 frame.len)
    (bounds : 20 ≤ frame.length ∧ frame.length ≤ 65535)
    (endpoints : d.endpoints = .V4 addr addr)
    (specificDst : d.specific = .Destination) (unicastSource : d.source_class = .Unicast)
    (encoded : Udp.Encodes { addrs := bareIpLoopbackUdpAddresses } ⟨portA.val, portB.val, octs data.val⟩
      (octs (frame.val.drop 20))) :
    ∃ (bytes : Slice U8) (parsed : fictionet_proto_udp.datagram.Datagram) (check : Checksummed),
      UdpEffect.TakeValid d localIp localIp bytes parsed bytes ∧ UdpEffect.TakePorts parsed portA portB ∧
      specific localIp d = ok (some localIp) ∧ acquiring d.specific = ok false ∧
      checksummed bytes = ok check ∧ bytes.val.drop 8 = data.val ∧ 8 ≤ bytes.length ∧
      ∃ options : Slice U8, fictionet_interface_datagrams.DatagramSharedASliceU8.datagram_options d = ok options ∧
        options.val = [] := by
  let bytes := DatagramsEffect.withinSlice frame 20#usize frame.len
  have startCast : UScalar.cast .Usize (20#u32 : U32) = 20#usize :=
    UScalar.eq_of_val_eq (U32.cast_Usize_val_eq _)
  have stopCast : UScalar.cast .Usize (UScalar.cast .U32 frame.len) = frame.len := by
    apply UScalar.eq_of_val_eq
    rw [U32.cast_Usize_val_eq, UScalar.cast_val_eq, Nat.mod_eq_of_lt]
    change frame.length < _
    scalar_tac
  have viewBytes : bytes.val = frame.val.drop 20 := by
    rw [DatagramsInterface.withinSlice_val]
    simp [bounds.1, Slice.len, List.slice, Slice.length]
  have readIp : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram d = ok bytes := by
    simp [fictionet_interface_datagrams.DatagramSharedASliceU8.datagram, lift, packet, start, stop,
      startCast, stopCast, DatagramsEffect.within_eq, bytes]
  have addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses d = ok (localIp, localIp) := by
    rw [fictionet_interface_datagrams.DatagramSharedASliceU8.addresses, endpoints]
    simp [fictionet_interface_datagrams.DatagramEndpoints.addresses, addresses.Address.v4, lift]
  have addressRead : core.num.U32.from_be_bytes octets = addr := AddressOctets.u32_from_to addr
  have group : group4 addr = ok false := by rw [UdpEffect.group4_eq]; rfl
  have sourceValid : source_invalid localIp d = ok false := by
    simp [source_invalid, lift, addressRead, group, unicastSource, bare_ip_loopback_addr4_first_byte]
  obtain ⟨decoded, read, octetsEq, ports, checksum, _, header⟩ :=
    bare_ip_loopback_udp_read bytes data portA portB (by rwa [viewBytes])
  have trim : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      bytes { «end» := decoded.octets.len } = ok bytes := by
    rw [octetsEq, Slice.index_SliceIndexRangeToUsizeSliceInst]
    unfold core.slice.index.SliceIndexRangeToUsizeSlice.index
    simp only [show bytes.len.val ≤ bytes.val.length from le_rfl, ↓reduceIte, ok.injEq]
    apply Slice.ext
    simp [List.slice]
  obtain ⟨check, checkCall, _⟩ := UdpLayerRfc.checksummed_spec bytes _ header
  have body : bytes.val.drop 8 = data.val := by
    obtain ⟨ck, layout, _⟩ := encoded.2.2.2
    apply UdpLayerRfc.octs_inj
    rw [List.map_drop, viewBytes, layout, Udp.layout_eq]
    exact List.drop_left' (Udp.length_headerBytes _)
  obtain ⟨options, optionsRead, optionsBytes⟩ := UdpLayerRfc.options_in_spec d
  have noOptions : options.val = [] := by
    apply UdpLayerRfc.octs_inj
    rw [optionsBytes, start]
    have ipv4 : DatagramsEffect.datagramIsIpv6 d = false := by
      unfold DatagramsEffect.datagramIsIpv6
      rw [endpoints]
    simp [ipv4]
  obtain ⟨ck, layout, _⟩ := encoded.2.2.2
  have enough : 8 ≤ bytes.length := by
    have length := congrArg List.length layout
    rw [← viewBytes, UdpLayerRfc.octs_length, Udp.layout_eq, List.length_append, Udp.length_headerBytes] at length
    change 8 ≤ bytes.val.length
    simp only [Udp.headerLen] at length
    omega
  exact ⟨bytes, decoded, check,
    ⟨⟨addresses, readIp, read⟩, trim, UdpEffect.checksum_ok_to_run checksum,
      UdpEffect.source_invalid_to_run sourceValid⟩,
    ports, UdpEffect.specific_of_run (.direct specificDst), by rw [specificDst]; rfl, checkCall, body, enough, ⟨options, optionsRead, noOptions⟩⟩

end StackGlue.Poll
