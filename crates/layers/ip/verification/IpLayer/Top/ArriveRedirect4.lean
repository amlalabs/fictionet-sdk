import IpLayer.Top.HostView
import IpLayer.Top.Rfc.NoticeAddress
import RfcFormIpReading

/-! # What an arriving IPv4 packet can bring to the Redirect in force

On a whole IPv4 packet, `Takes::arrive` either keeps the IPv4 Redirect in force or installs one
brought by an ICMPv4 Redirect quoting that destination, stated on `IpReads`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

local notation "IpState" => Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "Mem" => memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "Takes" =>
  Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused

/-- A whole IPv4 packet that brings an IPv4 Redirect in force is an ICMPv4 Redirect quoting that
destination. -/
theorem arrive_ipv4_redirect4 {mem : Mem} (laws : MemLaws mem) {ip next : IpState} {now : U64}
    {p : Slice U8} {cast : fictionet_interface_packets.LinkCast} {answer}
    (ran : (Takes mem).arrive ip now (.Packet (.Ipv4 p cast)) = ok (answer, next))
    (whole : Whole4 (RfcFormIpReading.ipWire p.val)) :
    Keeps (fun view after => after.redirect4 = view.redirect4 ∨
      ∀ r, after.redirect4 = some r →
        v4Protocol (RfcFormIpReading.ipWire p.val) = 1 ∧
        byteAt (RfcFormIpReading.ipWire p.val) (v4HeaderLen (RfcFormIpReading.ipWire p.val)) = 5 ∧
        r.2.1.val = be32 (RfcFormIpReading.ipWire p.val) (v4HeaderLen (RfcFormIpReading.ipWire p.val) + 24))
      mem ip next := by
  intro view reads
  obtain ⟨after, read⟩ := IpReads.exists laws next
  refine ⟨after, read, ?_⟩
  dsimp only
  rw [read.redirect4, reads.redirect4]
  change Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
    mem ip now (.Packet (.Ipv4 p cast)) = ok (answer, next) at ran
  have redirect := (IpLayerMoves.ip_arrive_moves laws ran).2.host.redirect
  rcases redirect with same | ⟨⟨brings, _⟩, _⟩
  · exact .inl same
  · refine .inr fun r is => ?_
    dsimp only [IpLayerMoves.bringsRedirect] at brings
    have wireEq : wire p.val = RfcFormIpReading.ipWire p.val := rfl
    rw [wireEq] at brings
    have ⟨icmp, type⟩ := BringsRedirect4.isRedirect brings whole
    exact ⟨icmp, type, BringsRedirect4.quotes brings whole is⟩

end IpLayerTop
