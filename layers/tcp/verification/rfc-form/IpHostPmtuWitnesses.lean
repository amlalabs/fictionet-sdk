import RfcFormIpHost
import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import Ip.Witnesses.HostPaths
import Ip.Facts.Paths

/-!
# Witnesses: an owed ICMPv6 message that outgrew its path (`Whole.Step.outTooBig`)

RFC 8201 4: "After receiving a Packet Too Big message, a node must attempt to
avoid eliciting more such messages in the near future. The node must reduce
the size of the packets it is sending along the path." An ICMPv6 message the
node decided to send before a Packet Too Big lowered its path's PMTU, and that
no longer fits, is dropped (`outTooBig`); one that fits is not.
-/

namespace FictionetSpec.Ip.Host.Whole.PmtuWitnesses

open FictionetSpec.Ip.Host
open FictionetSpec.Ip.Host.Witness

/-- A 1300-octet IPv6 packet owed, to the all-zero destination. -/
def big6 : StackBoundary.Frame := ⟨[], 96 :: List.replicate 1299 0, 0⟩

/-- Paths where a Packet Too Big lowered the PMTU of `big6`'s path to 1280. -/
def lowered : HostPaths := ⟨[], [], [], [⟨key6 big6.bytes, 1280, some 5, none, false⟩]⟩

/-- `big6` owed, its path at 1280. -/
def owedLowered : State :=
  { paths := lowered, owed := [big6], errors6 := [], sent4 := [], sent6 := [], sent6Frag := [],
    reasm := [], slots := 1, ring := 1 }

theorem big6_limit : lowered.sendLimit cfg0 (key6 big6.bytes) = 1280 := by decide +kernel

/-- Positive witness (RFC 8201 4, 5.4): `big6`, longer than the 1280 octets its
path now allows, is dropped. -/
theorem outTooBig_drops (ch : Choices) :
    Step cfg0 ch owedLowered (.outTooBig 9 big6) { owedLowered with owed := [] } := by
  refine ⟨[], rfl, by decide +kernel, ?_, rfl⟩
  show lowered.sendLimit cfg0 (key6 big6.bytes) < big6.bytes.length
  rw [big6_limit]
  show 1280 < (96 :: List.replicate 1299 (0 : UInt8)).length
  rw [List.length_cons, List.length_replicate]
  decide

/-- `big6` owed, its path at the link's 1500 octets. -/
def owedFits : State := { owedLowered with paths := st0 }

/-- Negative witness (RFC 1122 3.2.2: a message decided is sent): `big6` fits
its path's 1500 octets, so it may not be dropped as too big. -/
theorem outTooBig_fits_rejected (ch : Choices) (q' : State) :
    ¬ Step cfg0 ch owedFits (.outTooBig 9 big6) q' := by
  rintro ⟨rest, -, -, lt, -⟩
  revert lt
  decide +kernel

open TcpProtoSpec

private def tcpNetwork (k : PathKey) : Network :=
  .ipv6 (addr6 k.source) (addr6 k.destination)

private def tcpPathConfig : LocalConfig :=
  { exWireConfig with initialPathLimit := 1460 }

private def tcpPacket : Tx := { exWireSend with t := 8 }

/-- A validated report for another flow keeps ordinary TCP sends to the
shared destination within the new limit, including outside TCP's own ICMP
input. -/
theorem tcp_reads_validated_shared_ipv6_path :
    TooBigReceived6 cfgDest st0 7 k6 1400 true stDest ∧
      HostForm.Ipv6PathMtuSendOk cfgDest st0 stDest 7 k6 1400 (tcpNetwork k6b) k6b.tos
        tcpPathConfig [.pathMtuReduced 7 1360] tcpPacket := by
  refine ⟨perDestination_lowers.1, ?_⟩
  intro _ _ _ _ _ _ _
  decide +kernel

/-- Continuing to packetize to the old limit after a validated reduction
for the shared destination fails the send rule. -/
theorem tcp_stale_shared_ipv6_limit_rejected :
    ¬ HostForm.Ipv6PathMtuSendOk cfgDest st0 stDest 7 k6 1400 (tcpNetwork k6b) k6b.tos
      tcpPathConfig [] tcpPacket := by
  intro stale
  have readback := stale (by decide +kernel) (by decide +kernel) (by decide +kernel)
    perDestination_lowers.1 (by decide +kernel) (by decide +kernel) rfl
  exact (by decide +kernel : ¬ 1460 ≤ 1360) readback.1

/-- The report does not impose its limit on a different destination. -/
theorem tcp_other_ipv6_destination_keeps_limit :
    HostForm.Ipv6PathMtuSendOk cfgDest st0 stDest 7 k6 1400 (tcpNetwork k6c) k6c.tos
      tcpPathConfig [] tcpPacket := by
  intro _ same
  exact ((by decide +kernel : k6.destination ≠ k6c.destination) same).elim

#print axioms tcp_reads_validated_shared_ipv6_path
#print axioms tcp_stale_shared_ipv6_limit_rejected
#print axioms tcp_other_ipv6_destination_keeps_limit

end FictionetSpec.Ip.Host.Whole.PmtuWitnesses
