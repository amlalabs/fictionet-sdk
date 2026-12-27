import IpLayer.Top.Join.V6UpFromBelow
import IpLayer.Top.Runs.HandedUpSource
import StackProofs.Lemmas.LinkedRecords
import StackProofs.Top.Glue.PollNetTraceReached

/-! # No datagram that TCP takes came from a loopback address

Such an address "MUST NOT appear outside a host" (RFC 1122 3.2.1.3 (g)). IP hands none up, and none from an IPv6 group
(`ipNativeRoutedRuns_source`), and TCP takes what IP handed up (`PublicCrossed`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackGlue.Poll
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackAccept

/-- A transport datagram taken by TCP is the datagram IP handed up for TCP's protocol. -/
theorem tcp_received {p : PublicProfile} {m : PublicModel p} (reached : PublicCrossed p m) {number : U8}
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)} (came : .Upward (.Transport number dg) ∈ arrivals m.tcpEvents) :
    number = 6#u8 ∧ ∃ d : Received, .upward (.transport 6 d) ∈ m.ipLog.flatMap (IpLayerTop.ipNativeRoutedUp m.base.ipCfg) ∧
      RfcFormIpReading.ipReading.up (.record (.Upward (.Transport 6#u8 dg))) (.upward (.transport 6 d)) := by
  obtain ⟨_, H, -, -, linked, merged, -⟩ := reached.upper
  rw [merged.arrivals_first] at came
  obtain ⟨offered, tcp⟩ := List.mem_filter.mp came
  have up := (List.mem_filter.mp (StackJoinParts.handed_up_of_came linked (StackJoinParts.came_of_arrivals offered))).1
  obtain ⟨o, made, reads⟩ := IpLayerTop.forall₂_left_mem reached.ip.up (List.mem_filterMap.mpr ⟨_, up, rfl⟩)
  rcases o with (⟨protocol, d⟩ | _) | _ <;> try exact reads.elim
  obtain rfl : number = 6#u8 := by
    simpa [fictionet_interface_datagrams.Up.Insts.Fictionet_coreLayerRouted.protocol,
      fictionet_interface_datagrams.upward_protocol, fictionet_layer_tcp.PROTOCOL] using tcp
  obtain ⟨same, families⟩ := reads
  have equal : protocol = 6 := same.symm
  subst protocol
  exact ⟨rfl, d, made, ⟨rfl, families⟩⟩

theorem tcp_source {p : PublicProfile} {m : PublicModel p} (reached : PublicCrossed p m) {number : U8}
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)} (came : .Upward (.Transport number dg) ∈ arrivals m.tcpEvents) :
    match dg.endpoints with
    | .V4 source _ => source.val / 2 ^ 24 ≠ 127
    | .V6 source _ => source.val ≠ 1 ∧ source.val / 2 ^ 120 ≠ 255 := by
  obtain ⟨rfl, d, made, reads⟩ := tcp_received reached came
  have wire := (RfcFormIpReading.ipReading_transport_wire dg 6#u8 _ reads).1
  obtain ⟨_, families⟩ := reads
  obtain ⟨_, runs⟩ := reached.ip.allowed
  have far := IpLayerTop.ipNativeRoutedRuns_source (IpLayerTop.ipNativeRoutedRfcIds4_allowed runs) made (by decide)
  have source : d.source = match dg.endpoints with
      | .V4 source _ => natBytes 4 source.val
      | .V6 source _ => natBytes 16 source.val := by
    rcases families with is | is <;> obtain ⟨is, -, -, -, -, -, -, -, -, -, -, -, ⟨_, _, ends⟩, -⟩ := is <;>
      rw [ends] at wire ⊢ <;> exact is.trans wire.2.1.symm
  unfold IpLayerTop.FromOutside at far
  cases ends : dg.endpoints with
  | V4 =>
    simp only [ends] at source
    have far := far.1 (by simp [source, natBytes])
    simp only [source, loopback4, byteAt, natBytes] at far
    simp at far
    intro loop
    omega
  | V6 =>
    simp only [ends] at source
    obtain ⟨loop, group⟩ := far.2 (by simp [source, natBytes])
    refine ⟨fun is => ?_, fun is => ?_⟩
    · rw [source, is] at loop; exact absurd loop (by decide)
    · simp [source, multicast6, byteAt, natBytes] at group
      omega

#print axioms tcp_source

end StackAccept
