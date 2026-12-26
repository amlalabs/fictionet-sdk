import IpLayer.Top.Join.V6UpFromBelow
import IpLayer.Top.Runs.HandedUpSource
import StackProofs.Lemmas.LinkedRecords
import StackProofs.Top.Glue.PollNetTraceReached

/-! # No IPv4 datagram that TCP takes came from 127.0.0.0/8

Such an address "MUST NOT appear outside a host" (RFC 1122 3.2.1.3 (g)). IP hands none up
(`ipNativeRoutedRuns_source4`), and TCP takes what IP handed up (`PublicCrossed`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

theorem tcp_source {p : PublicProfile} {m : PublicModel p} (reached : PublicCrossed p m) {number : U8}
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)} {source destination : U32}
    (came : .Upward (.Transport number dg) ∈ arrivals m.tcpEvents) (ends : dg.endpoints = .V4 source destination) :
    source.val / 2 ^ 24 ≠ 127 := by
  obtain ⟨_, H, -, -, linked, merged⟩ := reached.upper
  obtain ⟨_, runs⟩ := reached.ip.allowed
  rw [merged.arrivals_first] at came
  obtain ⟨offered, tcp⟩ := List.mem_filter.mp came
  have up := (List.mem_filter.mp (StackJoinParts.handed_up_of_came linked (StackJoinParts.came_of_arrivals offered))).1
  obtain ⟨o, made, reads⟩ := IpLayerTop.forall₂_left_mem reached.ip.up (List.mem_filterMap.mpr ⟨_, up, rfl⟩)
  rcases o with (_ | ⟨_, d⟩ | _) | _ <;> try exact reads.elim
  obtain ⟨⟨_, address, _⟩, _⟩ : _ ∧ _ := by
    simpa only [RfcFormIpReading.ipDatagramWire, ends] using RfcFormIpReading.ipReading_transport_wire dg number _ reads
  obtain ⟨rfl, v4 | v6⟩ := reads
  · obtain rfl : number = 6#u8 := by
      simpa [fictionet_interface_datagrams.Up.Insts.Fictionet_coreLayerRouted.protocol,
        fictionet_interface_datagrams.upward_protocol, fictionet_layer_tcp.PROTOCOL] using tcp
    have far := IpLayerTop.ipNativeRoutedRuns_source4 runs made (by decide)
      (by rw [v4.1, ← address]; simp [FictionetSpec.Ip.natBytes])
    rw [v4.1, ← address] at far
    intro loop
    simp [FictionetSpec.Ip.Host.loopback4, FictionetSpec.Ip.byteAt, FictionetSpec.Ip.natBytes] at far
    omega
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _, ipv6⟩, _, _, _⟩ := v6
    rw [ends] at ipv6
    cases ipv6

end StackAccept
