import StackBoundary
import Udp.Witnesses.Fixtures
import WirePrelude

section

namespace Udp
example (off : Bool) (port peer : Nat) :
    ¬ MayOmitChecksum { addrs := exAddrs6ProtoSpecEx, checksumOff := off } port peer := by
  rintro ⟨_, (⟨h6, _⟩ | ⟨_, _, _, (h | h), _⟩)⟩
  · cases h6
  · cases h
  · cases h

/-- Default construction enables checksumming over IPv4 as well
(RFC 1122 4.1.3.4). -/
example (port peer : Nat) : ¬ MayOmitChecksum { addrs := exAddrs } port peer := by
  rintro ⟨_, (⟨_, h⟩ | ⟨h, _⟩)⟩ <;> cases h

/-- A second defect does not erase the zero-checksum logging
recommendation (RFC 8200 8.1). -/
example : Receive { addrs := exAddrs6ProtoSpecEx, sourceInvalid := false }
    [0, 0, 0, 53, 0, 7, 0, 0] (.reject .lengthBelowMinimum false false) :=
  rejectWithoutLogs ⟨⟨0, 53, 7, 0⟩, rfl, by decide⟩

example (logged : Bool) : ¬ ReceiveRecommended { addrs := exAddrs6ProtoSpecEx, sourceInvalid := false }
    [0, 0, 0, 53, 0, 7, 0, 0] (.reject .lengthBelowMinimum logged false) := by
  intro h
  exact Bool.false_ne_true (h.2 (exZeroError 7) .lengthBelowMinimum logged false rfl).1

example : ReceiveRecommended { addrs := exAddrs6ProtoSpecEx, sourceInvalid := false }
    [0, 0, 0, 53, 0, 7, 0, 0] (.reject .lengthBelowMinimum true true) := by
  refine ⟨⟨⟨⟨0, 53, 7, 0⟩, rfl, by decide⟩, Or.inr (exZeroError 7)⟩, ?_⟩
  intro _ e logged zeroLogged h
  cases h
  exact ⟨rfl, fun h => by cases h⟩

/-- A discard whose reason is the zero checksum is logged apart from the
standard log, not in it (RFC 6936 section 4, item 9). -/
example : ReceiveRecommended { addrs := exAddrs6ProtoSpecEx, sourceInvalid := false }
    [0, 0, 0, 53, 0, 8, 0, 0] (.reject .zeroChecksumIPv6 false true) := by
  refine ⟨⟨⟨⟨0, 53, 8, 0⟩, rfl, rfl, ?_⟩, Or.inr (exZeroError 8)⟩, ?_⟩
  · rintro (h | h)
    · cases h
    · exact Bool.false_ne_true h
  · intro _ e logged zeroLogged h
    cases h
    exact ⟨rfl, fun _ => rfl⟩

example (zeroLogged : Bool) :
    ¬ ReceiveRecommended { addrs := exAddrs6ProtoSpecEx, sourceInvalid := false }
      [0, 0, 0, 53, 0, 8, 0, 0] (.reject .zeroChecksumIPv6 true zeroLogged) := by
  intro h
  exact Bool.false_ne_true ((h.2 (exZeroError 8) .zeroChecksumIPv6 true zeroLogged rfl).2 rfl).symm

/-- The same on a dual-stack interface that already has an IPv6 link-local
address assigned while IPv4 is still unconfigured (RFC 1122 3.2.1.3; RFC 2131 2). -/
example : SpecificDestinationValid
    { addrs := .v4 exSrc [255, 255, 255, 255] rfl rfl, sourceInvalid := false,
      specificDestination := none,
      interfaceAddresses := [0xFE :: 0x80 :: List.replicate 13 0 ++ [1]] } :=
  Or.inr ⟨rfl, fun _ h => by simp at h; subst h; decide⟩

end Udp

end

section

namespace Udp.Host
section Icmp
variable {Message : Type}
end Icmp
/-- RFC 1122 3.2.1.3 (c) and Class D: limited broadcast and multicast are
invalid sources; a unicast host address is not, and neither is a loopback
address from inside the host. -/
example : addressInvalidAsSource (.v4 [255, 255, 255, 255] rfl) = true := by decide
example : addressInvalidAsSource (.v4 [224, 0, 0, 1] rfl) = true := by decide
example : addressInvalidAsSource exHostHostSpecEx = false := by decide
example : InvalidSource {} (.v4 [127, 0, 0, 1] rfl) = true := by decide
example : InvalidSource { fromOutside := false } (.v4 [127, 0, 0, 1] rfl) = false := by decide
example : InvalidSource { directedBroadcast := true } exHostHostSpecEx = true := by decide

/-- RFC 6633 5: ICMPv4 type 4 is Source Quench; ICMPv6 type 4 is Parameter
Problem (RFC 4443 3.4). -/
example : sourceQuench true 4 = true := by decide
example : sourceQuench false 4 = false := by decide
example : sourceQuench true 3 = false := by decide

/-- RFC 1122 3.2.1.3 (a): 0.0.0.0 is a valid source only for a send under the
bootstrap permission, to the limited broadcast address; `::`, a unicast
destination, and a broadcast source never are, and without the permission
0.0.0.0 is not either. -/
example : SourceOk (exFactsHostSpecEx true) (.v4 [0, 0, 0, 0] rfl) exBcast :=
  Or.inr rfl

example : ¬ SourceOk (exFactsHostSpecEx true) (.v6 (List.replicate 16 0) rfl)
    (.v6 (List.replicate 16 0xff) rfl) := by
  rintro (⟨h, _⟩ | h)
  · cases h
  · revert h; decide

example : ¬ SourceOk (exFactsHostSpecEx true) (.v4 [0, 0, 0, 0] rfl) (.v4 [192, 0, 2, 1] rfl) := by
  rintro (⟨h, _⟩ | h)
  · cases h
  · revert h; decide

example : ¬ SourceOk (exFactsHostSpecEx true) exBcast exBcast := by
  rintro (⟨h, _⟩ | h)
  · cases h
  · revert h; decide

example : ¬ SourceOk (exFactsHostSpecEx false) (.v4 [0, 0, 0, 0] rfl) exBcast := by
  rintro (⟨h, _⟩ | h)
  · cases h
  · revert h; decide

/-- RFC 8085 5.1: a receive port on port zero is not the recommended bind. -/
example : ¬ BindRecommended (.bound ⟨none, 0, none⟩) := fun h => h rfl

#print axioms receiveBuffer_pos_oversize_lost
#print axioms receiveBuffer_neg_fits_not_lost
#print axioms receiveBuffer_neg_below_rfc_min_not_lost

#print axioms dhcp_pre_address_send_pos
#print axioms dhcp_pre_address_send_neg
#print axioms bootstrap_unicast_send_neg
#print axioms held_source_send_not_initializing
#print axioms bootstrap_binding_pos
#print axioms bootstrap_binding_shared_neg
#print axioms bootstrap_binding_bound_neg
#print axioms bootstrap_binding_remote_neg
#print axioms acquired_offer_pos
#print axioms acquired_offer_neg
#print axioms permit_bootstrap_pos
#print axioms permit_bootstrap_neg
#print axioms dhcp_limited_broadcast_recv_pos
#print axioms dhcp_limited_broadcast_recv_neg
#print axioms bind_tableFull_pos
#print axioms bind_tableFull_neg
#print axioms receiveTooSmall_pos
#print axioms receiveTooSmall_neg
#print axioms send_bufferFull_and_options_witnesses

end Udp.Host

end

section

namespace Udp
example : ruleSend { addrs := exampleAddrs } exampleDatagram =
    some (layout exampleDatagram 0x4A37) := by
  decide +kernel


end Udp

end

section

set_option autoImplicit false
namespace Udp.Host.AuditClaude
open Udp Udp.Host
/-- Negative witness 1 (m-UDP-1): discarding the 4-octet ICMPv6 UDP quote on
ordinary non-tunnel `port53` is REJECTED by `IcmpAllowed`. -/
theorem m_udp_1_neg_4byte_ipv6_quote_discard_rejected (logged : Bool) :
    ¬ IcmpAllowed [port53] [host6] noTunnelPorts icmp6Quote4 (.discarded logged) := by
  rintro (hsq | hnosent | hnoact)
  · revert hsq; unfold sourceQuench IcmpError.isV4 icmp6Quote4; decide
  · exact hnosent port53 (by simp) m_udp_1_pos_4byte_ipv6_quote_passed_up.2.2.2.1
  · exact hnoact m_udp_1_pos_4byte_ipv6_quote_passed_up.2.2.2.2

/-- Positive witness 2 (m-UDP-1): discarding the 8-octet zero-checksum ICMPv6
quote on ordinary non-tunnel `port53` IS allowed by `IcmpAllowed`. -/
theorem m_udp_1_pos_8byte_zero_checksum_discarded :
    IcmpAllowed [port53] [host6] noTunnelPorts icmp6Quote8Zero (.discarded false) := by
  have horig : icmp6Quote8Zero.original = some (IpAddrs.v6 host6.octets peer6.octets rfl rfl) := rfl
  have hports : icmp6Quote8Zero.ports = some (53, 4000) := rfl
  refine Or.inr (Or.inr fun hact => m_udp_1_neg_8byte_zero_checksum_passup_rejected ?_)
  refine ⟨rfl, rfl, by simp, ?_, hact⟩
  exact ⟨rfl, 53, 4000, IpAddrs.v6 host6.octets peer6.octets rfl rfl,
    hports, rfl, horig, by simp [IpAddrs.src], Or.inl rfl, trivial⟩

end Udp.Host.AuditClaude

end
