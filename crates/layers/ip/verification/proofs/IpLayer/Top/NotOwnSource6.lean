import IpLayer.Lemmas.SpecFields.HostPaths
import IpLayer.Lemmas.SpecFields.MaySend
import IpLayer.Lemmas.Host.IsDirect4Loop
import IpLayer.Lemmas.Wire
import IpLayer.Lemmas.Send.HeaderSpecV4

/-! # No IPv6 packet leaves from an address that is not the host's

RFC 4291 section 2.1 and RFC 8200 section 3: the source of a packet a node originates is an
address of one of its interfaces. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

/-- No packet meets the protocol from a source that is neither `::` nor held. -/
theorem not_built6_of_not_held {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {sa : Std.Array U8 16#usize} (source : rq.source = .V6 sa)
    (set : core.num.U128.from_be_bytes sa ≠ 0#u128)
    (notHeld : e6.held.any (fun e => e.address == core.num.U128.from_be_bytes sa) = false) (pay : List UInt8) :
    ¬ ∃ fr, Ipv6Built (hostOf c e4 e6 g4 g6) (sendOf rq pay) fr := by
  rintro ⟨_, built⟩
  obtain ⟨pk, _, fields⟩ := built.fields
  have src : pk.header.src.toNat = (core.num.U128.from_be_bytes sa).val := by
    have same : pk.header.src = addr6 (wire sa.val) := by
      simpa [sendOf, RfcFormIpReading.ipSendOf, source, RfcFormIpReading.ipAddrOf, ipWire_eq_wire] using fields.src_eq
    rw [← u128_from_be_bytes_wire sa, addr6_natBytes] at same
    exact congrArg BitVec.toNat same
  rcases fields.may_send.fields.source_ok with own | zero | ⟨inside, _⟩
  · change (hostOf c e4 e6 g4 g6).own6 (natBytes 16 pk.header.src.toNat) = true at own
    rw [hostOf_own6, src, List.any_eq_true] at own
    obtain ⟨e, member, same⟩ := own
    have equal := natBytes16_inj _ _ (u128_lt _) (u128_lt _) (beq_iff_eq.mp same)
    rw [List.any_eq_false] at notHeld
    exact notHeld e member (beq_iff_eq.mpr (UScalar.eq_of_val_eq equal.symm))
  · exact set (UScalar.eq_of_val_eq (by rw [← src, zero]; rfl))
  · cases inside

#print axioms not_built6_of_not_held

end IpLayerTop
