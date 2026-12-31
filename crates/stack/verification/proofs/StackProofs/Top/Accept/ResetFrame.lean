import StackProofs.Top.Accept.DialSyns
import StackProofs.Top.Accept.ResetWire
import StackProofs.Top.Accept.TakenPacket
import TcpLayer.Top.Calls.SegmentOnRecord

/-! # The frame that resets a dial's SYN, as IP and TCP read it

`intact_taken`: the host takes the packet. `intact_pair`: its segment is for the two sockets of the flow.
`reset_header`: the segment is a reset that acknowledges the SYN (RFC 9293 3.10.7.3). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open FictionetSpec.Ip IpLayerV4
open TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

variable {flow : Flow} {frame : List U8}

/-- Four octets of an IPv4 address, as a number. -/
theorem long_of_address {a : addresses.Address} {at_ : Nat} (four : isV6 a = false)
    (is : (frame.drop at_).take 4 = octetsOf a) : long frame at_ = valueOf a := by
  cases a with
  | V6 => cases four
  | V4 a =>
    change _ = (core.num.U32.from_be_bytes a).val
    rw [IpLayerWire.u32_from_be_bytes_val, ← show (frame.drop at_).take 4 = a.val from is, ← be32_ipWire]
    simp [be32, beNat, byteAt, IpLayerWire.wire, RfcFormIpReading.ipWire, List.range_succ, List.getElem?_take]

private theorem address_of_word {a : addresses.Address} {at_ : Nat} (four : isV6 a = false)
    (is : (frame.drop at_).take 4 = octetsOf a) : AddressesRoutes.Address.v4 (wordAt frame at_).bv = tcpToAddr a := by
  have value := long_of_address four is
  cases a with
  | V6 => cases four
  | V4 a =>
    exact congrArg (AddressesRoutes.Address.v4 <| U32.bv ·) (UScalar.eq_of_val_eq ((wordAt_val ..).trans value))

theorem intact_pair (intact : Intact flow frame) :
    TcpTop.arrivedFor (.v4 (wordAt frame 12).bv) (.v4 (wordAt frame 16).bv) (segmentOf frame) = flow.pair := by
  obtain ⟨here, there, -, -, -, -, -, -, -, from_, to_, port, own, -⟩ := intact
  rw [address_of_word there from_, address_of_word here to_]
  simp [TcpTop.arrivedFor, Flow.pair, TcpTop.askedPair, TcpProtoSpec.parseHeader, be16At_segmentOf, port, own]

/-- The host takes the packet from the peer of a dial, when the peer's address is that of one host elsewhere. -/
theorem intact_taken {addressing : iface.Addressing} {d : Dial} (intact : Intact d.toFlow frame)
    (takes : TakesFrom addressing d)
    (single : valueOf d.remote.address / 2 ^ 24 ≠ 127 ∧ valueOf d.remote.address / 2 ^ 28 ≠ 14 ∧
      valueOf d.remote.address ≠ 2 ^ 32 - 1) : TakenPacket (heldBy addressing false) frame := by
  obtain ⟨here, there, first, total, least, whole, -, -, sum, from_, to_, -⟩ := intact
  obtain ⟨⟨own, held, isOwn⟩, elsewhere, wide, notLinkLocal⟩ := takes
  rw [here] at held
  have peer := long_of_address there from_
  rw [← peer] at single
  refine ⟨first, total.le, by omega, whole, sum, ?_,
    ⟨single.1, single.2.1, single.2.2, fun is => notLinkLocal ⟨there, peer.symm.trans is⟩⟩, ?_,
    fun c inside shares short all => wide ⟨there, c, inside, short, ?_⟩⟩
  · rw [long_of_address here to_]
    exact List.mem_map.mpr ⟨own, held, isOwn⟩
  · intro among
    obtain ⟨c, inside, is⟩ := List.mem_map.mp among
    exact elsewhere ⟨c, there ▸ inside, is.trans peer⟩
  · exact peer ▸ ⟨shares, all⟩

theorem reset_header {seq : Nat} (resets : ResetsSyn flow seq frame) :
    let header := TcpProtoSpec.parseHeader (segmentOf frame)
    header.flags.rst = true ∧ header.flags.ack = true ∧ header.flags.syn = false ∧
      header.ack = UInt32.ofNat seq + 1 := by
  obtain ⟨-, -, flags, acks⟩ := resets
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [TcpProtoSpec.parseHeader, byteAt_segmentOf, be32At_segmentOf, flags, acks]
  · decide
  · decide
  · decide
  · exact UInt32.toNat_inj.mp (by simp)

end StackAccept
