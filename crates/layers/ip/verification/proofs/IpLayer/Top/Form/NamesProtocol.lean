import IpLayer.Lemmas.SpecFields.Meaning4
import IpLayer.Lemmas.V4.Refused
import RfcFormIpAcquisitionCompletion
import IpLayer.Top.Form.Taken

/-! # The protocol that a packet's header names

A datagram goes up with the protocol of its packet: IPv4's Protocol field, or the upper-layer header that IPv6's extension headers
lead to (`NamesProtocol`). -/

open Aeneas.Std
open IpLayerV4 IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

/-- The header of the packet `b` names the protocol `n`, to an IPv6 host that leaves Authentication Headers (51) to IPsec. -/
def NamesProtocol (n : Nat) (b : List UInt8) : Prop :=
  (byteAt b 0 / 16 = 4 ∧ v4Protocol b = n) ∨ ∃ cfg position, cfg.upper6 51 = false ∧ Accepted6 cfg b n position

/-- The header of a datagram that goes up names the protocol it goes up with. -/
@[simp] def UpNamed : RfcFormIpReading.IpLayerUp → Prop
  | .Upward (.Transport protocol d) => NamesProtocol protocol.val (wire d.packet.val)
  | _ => True

variable {cfg : HostConfig} {p : List UInt8} {link : StackBoundary.LinkCast} {n : Nat} {r : Received} {acquiring timestamps : Bool}

/-- An IPv4 datagram goes up with the protocol of its header, also while the host acquires an address. -/
theorem _root_.FictionetSpec.Ip.Host.Recv4WithAcquiring.protocol
    (receives : Recv4WithAcquiring cfg acquiring p link (.transport n r) timestamps) : v4Protocol p = n := by
  obtain ⟨-, same, -⟩ | ⟨⟨⟨-, -, _, means, -, -, udp, -⟩, -⟩, same, -⟩ := receives
  · exact same.symm
  · exact (meaning4_kind means).1.symm.trans (udp.trans same.symm)

/-- The packet without what follows the datagram names the same protocol. -/
theorem NamesProtocol.of_datagram4 (well : WellFormed4 p) (same : v4Protocol p = n) : NamesProtocol n (datagram4 p) := by
  have parts := datagram4_header_eq p well
  exact .inl ⟨parts.well_formed.fields.version_4, parts.protocol.trans same⟩

end IpLayerTop
