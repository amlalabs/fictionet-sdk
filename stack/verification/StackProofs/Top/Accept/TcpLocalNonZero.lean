import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.TcpAtRest
import StackProofs.Top.Accept.TcpDestination
import TcpLayer.Top.Calls.SegmentOnRecord
import TcpLayer.Top.Wake.LocalEnd

/-! # Non-zero local addresses of TCP dials and live connections

Together with IP's destination rules (`ipNativeRoutedRuns_zero_destination_broadcast` and
`ipNativeRoutedRuns_zero_destination6`), `OpensLocal` and `CommitsNonZero6` ensure every unicast TCP
datagram IP hands up has a non-zero destination (`tcp_destination_nonzero`). So neither a dialled
connection (`dial_source`) nor a live connection that may send (`connection_source`) has an all-zero
source address. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

private theorem wireOf_tcpToAddr (a : addresses.Address) :
    wireOf (tcpToAddr a) = RfcFormIpReading.ipAddrOf a := by
  cases a with
  | V4 octets => exact IpLayerWire.u32_from_be_bytes_wire octets
  | V6 octets => exact IpLayerWire.u128_from_be_bytes_wire octets

section Sources

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p}
  {g : Program} {r : Records}

/-- Every dialled TCP connection has a non-zero source address. -/
theorem dial_source (stood : Stood codeOffsets s n state m g r)
    {d : Dial} (dialled : d ∈ g.dials) :
    ¬ ∀ octet ∈ (d.path r).source, octet = 0 := by
  obtain ⟨_, _, _, _, opened⟩ := stood.with_.syns.opened dialled
  have inSub := TcpTop.mem_subLog_of_entry opened
  obtain ⟨a, eqAddr, nz⟩ := stood.opensLocal _ _ inSub _ _ _ _ _ _ rfl rfl
  change ¬ ∀ octet ∈ RfcFormIpReading.ipAddrOf d.source, octet = 0
  rw [← wireOf_tcpToAddr d.source]
  change ¬ ∀ octet ∈ wireOf d.toFlow.pair.localSocket.address, octet = 0
  rw [eqAddr]
  exact open_wire_nonzero nz

/-- Every live TCP connection that may send has a non-zero local address. -/
theorem connection_source (stood : Stood codeOffsets s n state m g r)
    {nm : fictionet_interface_streams.tcp.TcpName} {c : Inc fictionet_interface_datagrams.IcmpMessage}
    (now_ : ConnectionNow codeOffsets s r nm fun c' log => c' = c ∧ MayGo c log) :
    ¬ ∀ octet ∈ (connectionPath r nm c).source, octet = 0 := by
  obtain ⟨_, other, log, named, reads, now, -, same, live, may⟩ := now_
  subst other
  have begun : phase c.agreed (proj (entries log)) ≠ .start := by
    rcases may with ⟨syn, _⟩ | ⟨est, _⟩
    · rw [syn]; nofun
    · rw [phase_synchronized_of_established est]; nofun
  obtain ⟨named', reads', now'⟩ := reads_at_model stood.with_.holds stood.with_.records named reads now
  rcases TcpTop.TcpRel.connection_local_end stood.with_.reached.tcp.1 named' reads' now' live begun with
    ⟨x, inSub, port, remote, t, b, route, opens, is⟩ | ⟨_, dg, came, destEq, uni⟩
  · rw [← stood.with_.records.tcpLog] at inSub
    obtain ⟨a, eqAddr, nz⟩ := stood.opensLocal _ x inSub port remote t _ b route opens is
    change ¬ ∀ octet ∈ wireOf c.pair.localSocket.address, octet = 0
    rw [eqAddr]
    exact open_wire_nonzero nz
  · change ¬ ∀ octet ∈ wireOf c.pair.localSocket.address, octet = 0
    rw [← destEq]
    exact tcp_destination_nonzero stood.with_.reached.crossed stood.commitsNonZero6
      (List.mem_filterMap.mpr ⟨_, came, rfl⟩) uni

end Sources

end StackAccept
