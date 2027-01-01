import Ip.Witnesses.Fixtures
import StackBoundary
import WirePrelude

section

namespace FictionetSpec.Ip
namespace RfcExamples
example : (ipv4Meaning withOptions).map (fun d =>
    (d.header.ihl.toNat, d.header.totalLength.toNat, d.header.options, d.payload.length)) =
    some (8, 576, [.other 30 [42], .other 30 [1, 2], .noOperation,
      .other 158 [7], .endOfList], 544) := by decide +kernel

end RfcExamples
end FictionetSpec.Ip

end

section

namespace FictionetSpec.Ip.Host
open FictionetSpec.Ip (byteAt be16 be32 slice natBytes overwrite ChecksumVerifies toWire v4Ihl v4TotalLength v4Identification v4DF v4MF v4FragmentOffset v4Ttl v4Protocol v6PayloadLength Icmp4Message Icmp6Message withChecksum)
example : optionFault 40 [7, 4, 4, 0] 20 = some 21 ∧
    optionFault 40 [7, 7, 5, 0, 0, 0, 0] 20 = some 22 ∧
    optionFault 40 [7, 7, 4, 0, 0, 0, 0] 20 = none := by decide +kernel

namespace Control
export StackBoundary.Control (mk)
end Control
namespace Delivery
export StackBoundary.IpDelivery (mk)
end Delivery
namespace Send
export StackBoundary.IpSend (mk)
end Send
section HostAcceptance
open FictionetSpec.Ip (Ipv4DestinedForHost Ipv4SourceInvalid Ipv4HostAccepts Ipv4HostDelivery Ipv4IncompleteSourceRoute ipv4Meaning v4IsLimitedBroadcast v4IsZeroBroadcast v4IsMulticast v4IsLoopback v4IsClassE Ipv6DestinedForNode Ipv6SourceInvalid Ipv6HostDelivery)
end HostAcceptance
end FictionetSpec.Ip.Host

end

section

namespace FictionetSpec.Ip.Host
namespace Witness
/-- The premise is not empty: a host starting at an Ethernet MTU, messages
quoting full-size datagrams. -/
example : Ipv4PmtuConverges (fun n => (plateauRun 1500 (fun _ => (1500, 20)) n, true)) :=
  plateau_converges 1500 _ (by decide)

end Witness
end FictionetSpec.Ip.Host

end

section

set_option autoImplicit false
namespace FictionetSpec.Ip.AuditR3Witnesses
open FictionetSpec.Ip
open FictionetSpec.Ip.Host
/-- Negative witness 2: when `timestamps = true`, the same overflow=15
Timestamp option IS rejected by `Accepted4`. -/
theorem r3_m2_negative_ts_true_rejected :
    ¬ Accepted4 testCfg tsOverflowDatagram4 .unicast true := by
  intro h
  have hc := h.2.2.2.1
  revert hc
  unfold optionsFault4 tsOverflowDatagram4
  decide +kernel

/-- A UDP datagram from another node's address to `ff01::1`, the interface-local all-nodes group. -/
def toInterfaceLocal6 : List UInt8 :=
  [0x60, 0, 0, 0, 0, 8, 17, 64] ++ peerIp6 ++ allNodes1 ++ List.replicate 8 0

/-- Positive witness (RFC 4291 2.7): on a loopback interface the host accepts a packet to the
interface-local all-nodes group. -/
theorem interfaceLocal6_accepted_on_loopback :
    Accepted6 { testCfg with loopback := true } toInterfaceLocal6 17 40 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold toInterfaceLocal6 WellFormed6 peerIp6 allNodes1; decide +kernel
  · unfold toInterfaceLocal6 Addressed6 testCfg peerIp6 hostIp6 allNodes1 allNodes2 solicitedHost6
      source6 destination6
    decide +kernel
  · unfold toInterfaceLocal6 testCfg peerIp6 hostIp6 allNodes1; decide +kernel

/-- Negative witness (RFC 4291 2.7, erratum 3480): on any other link the same host does not accept
the same packet. -/
theorem interfaceLocal6_refused_from_link (protocol position : Nat) :
    ¬ Accepted6 testCfg toInterfaceLocal6 protocol position := by
  intro accepted
  have loopback := accepted.2.1.2.2.2.2.2
  revert loopback
  unfold toInterfaceLocal6 testCfg peerIp6 allNodes1 destination6
  decide +kernel

/-! ## Record Route, link parameters and jumbo urgent sends -/

/-- Completed LSRR recording only `[source]` (case B, 0 intermediate gateways)
produces NO source-route option (`[]`), matching `IpProtoSpec.ReturnRouteRule`. -/
theorem r3_m1_returnRouteBytes4_empty :
    returnRouteBytes4 peerIp4 131 [0xC0000201#32] = (peerIp4, []) := by
  unfold returnRouteBytes4 peerIp4; decide

/-- `HostConfig.withLinkParameters` accepts valid MTU `≥ 1280` and non-zero
hop limit, and ignores invalid `linkMtu < 1280` and `curHopLimit = 0`. -/
theorem r3_m3_withLinkParameters_guards :
    (testCfg.withLinkParameters ⟨1500, 128, none⟩).mtu6 = 1500 ∧
    (testCfg.withLinkParameters ⟨1500, 128, none⟩).defaultHopLimit = 128 ∧
    (testCfg.withLinkParameters ⟨500, 0, none⟩).mtu6 = testCfg.mtu6 ∧
    (testCfg.withLinkParameters ⟨500, 0, none⟩).defaultHopLimit = testCfg.defaultHopLimit := by
  simp [HostConfig.withLinkParameters, testCfg]

end FictionetSpec.Ip.AuditR3Witnesses

end

section

set_option autoImplicit false
namespace FictionetSpec.Ip.AuditClaudeWitnesses
open FictionetSpec.Ip
open FictionetSpec.Ip.Host
open FictionetSpec.Ip.AuditR3Witnesses
open FictionetSpec.Ip.Witness
/-- Positive witness 1 (refuting `tsFlag2_not_clean_unimplemented`):
with `timestampImplemented = false`, `tsFlag2Wire` is `Clean4` and `Accepted4`. -/
theorem m_ip_1_pos_tsFlag2_clean_and_accepted_unimplemented :
    Clean4 tsFlag2Wire false ∧ Accepted4 testCfg tsFlag2Wire .unicast false := by
  have hwf : WellFormed4 tsFlag2Wire := by
    unfold WellFormed4 ChecksumVerifies tsFlag2Wire; decide +kernel
  have hwh : Whole4 tsFlag2Wire := by unfold Whole4 tsFlag2Wire; decide +kernel
  have haddr : Addressed4 testCfg tsFlag2Wire .unicast := by
    unfold Addressed4 testCfg hostIp4 dirBcast4 tsFlag2Wire; decide +kernel
  have hcl : Clean4 tsFlag2Wire false := by
    unfold Clean4 optionsFault4 routeOpen4 tsFlag2Wire; decide +kernel
  exact ⟨hcl, hwf, hwh, haddr, hcl⟩

end FictionetSpec.Ip.AuditClaudeWitnesses

end

section

namespace FictionetSpec.Ip
namespace IcmpExtRecv
/-- It reads as a Time Exceeded whose quote is everything after the header:
the original datagram first, so its header and first eight data octets are
where RFC 792 puts them. -/
theorem timeExceeded4_meaning :
    icmp4Meaning timeExceeded4 =
      some (.timeExceeded 0 (original4 ++ List.replicate 100 0 ++ extensionStructure)) := by
  decide +kernel

/-- It reads as a Time Exceeded whose invoking packet is everything after the
header, the original packet first. -/
theorem timeExceeded6_meaning :
    icmp6Meaning timeExceeded6 =
      some (.timeExceeded 0 (original6 ++ List.replicate 80 0 ++ extensionStructure)) := by
  decide +kernel

end IcmpExtRecv
end FictionetSpec.Ip

end

section

namespace FictionetSpec.Ip.Host
namespace Witness
theorem cfgDest_valid : cfgDest.Valid :=
  { cfg0_valid with pmtuPath6 := fun _ _ => rfl }

end Witness
end FictionetSpec.Ip.Host

end

section

set_option autoImplicit false
namespace FictionetSpec.Ip.TxFragWitnesses
open FictionetSpec.Ip
open FictionetSpec.Ip.Witness
/-- Negative witness 2 (RFC 791 §3.2): omitting `MF = true` on a non-final
fragment is rejected by `Ipv4Fragmentation`. -/
theorem tx_frag_neg_missing_mf_rejected :
    ¬ Ipv4Fragmentation 68 orig60 [mkV4Dg 42 false false 0 pay48, frag1_12] := by
  intro h
  have h0 := h.2.2.2.2.2 0 (mkV4Dg 42 false false 0 pay48) rfl
  have hmf : (mkV4Dg 42 false false 0 pay48).header.mf = true := (h0.2.2.2.2.1 (by decide)).1
  have hf : (mkV4Dg 42 false false 0 pay48).header.mf = false := by decide +kernel
  rw [hf] at hmf; cases hmf

/-- Positive witness (RFC 6864 §4.2): sending an atomic (`DF = 1, ID = 0`)
datagram when `req.dfMode = .Want` satisfies `Ipv4Built`. -/
theorem rfc6864_pos_built_atomic_when_want_unheld :
    Host.Ipv4Built rfc6864Cfg 0
      { ipv6 := false, source := [192, 0, 2, 1], destination := [192, 0, 2, 2],
        protocol := 17, tos := 0, hopLimit := some 64, dfMode := .Want,
        options := [], payload := pay12, initializing := false, receiverLimit := none }
      atomicZeroId := by
  have henc : Ipv4Encodes atomicZeroId (mkV4Wire 0 true false 0 pay12) :=
    mkV4Wire_encodes 0 true false 0 pay12
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨rfl, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨[], none, by unfold Host.requestOptions4; decide +kernel,
      ⟨(fun _ h => by cases h), by unfold atomicZeroId mkV4Dg; decide +kernel, (fun _ _ _ h _ => by cases h)⟩⟩,
    by decide +kernel, ⟨_, henc⟩, ?_⟩
  refine ⟨by decide +kernel, Or.inl ⟨by unfold Host.hostAddresses rfc6864Cfg atomicZeroId; decide +kernel,
      by unfold v4IsThisNetwork atomicZeroId; decide +kernel,
      by unfold v4IsLimitedBroadcast Host.hostAddresses rfc6864Cfg v4IsMulticast atomicZeroId; decide +kernel⟩,
    by unfold v4IsThisNetwork atomicZeroId; decide +kernel,
    fun _ => ⟨by unfold v4IsLoopback atomicZeroId; decide +kernel,
      by unfold v4IsLoopback atomicZeroId; decide +kernel⟩,
    fun h => by cases h⟩

/-- Negative witness (RFC 1191 §6.1 / RFC 6864): when `req.dfMode = .Do`,
clearing `DF = false` in the emitted datagram is rejected by `Ipv4Built`. -/
theorem rfc6864_neg_built_df0_when_req_df_true :
    ¬ Host.Ipv4Built rfc6864Cfg 0
      { ipv6 := false, source := [192, 0, 2, 1], destination := [192, 0, 2, 2],
        protocol := 17, tos := 0, hopLimit := some 64, dfMode := .Do,
        options := [], payload := pay12, initializing := false, receiverLimit := none }
      nonAtomicId7 := by
  intro h
  have hdf := h.2.2.2.2.2.2.2.2.1
  have hf : nonAtomicId7.header.df = false := by unfold nonAtomicId7; decide +kernel
  rw [hf] at hdf
  cases hdf

end FictionetSpec.Ip.TxFragWitnesses

end
