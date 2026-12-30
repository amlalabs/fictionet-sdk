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
open UdpLayerSim (Bl Nr Rd Rf)
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackAccept

/-- A datagram that the transport of a protocol took, IP made and handed up for that protocol. -/
theorem transport_received {Ab₁ Ab₂ Rq₁ Rq₂ Ur₁ Ur₂ Q₁ Q₂ X₁ X₂ : Type} {ci : RfcFormIpReading.IpCall → Bool}
    {ai : RfcFormIpReading.IpAnswer → Bool} {ip : List IpLayerTop.IpHistory} {H}
    {tcp : List (Ev Bl Ab₁ Rq₁ Ur₁ Rd Rf Q₁ X₁ Nr)} {udp : List (Ev Bl Ab₂ Rq₂ Ur₂ Rd Rf Q₂ X₂ Nr)} {made : List Whole.Up}
        {number : U8}
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)} (linked : LinkedRecords (unlesson ci ai ip) H)
    (merged : Merge StackHeadlineJoin.ipUpRouted fictionet_layer_tcp.PROTOCOL fictionet_layer_udp.PROTOCOL H tcp udp)
    (up : List.Forall₂ RfcFormIpReading.ipReading.up (ups ip) made)
    (came : .Upward (.Transport number dg) ∈ arrivals tcp) :
    number = 6#u8 ∧ ∃ d : Received, .upward (.transport 6 d) ∈ made ∧
      RfcFormIpReading.ipReading.up (.record (.Upward (.Transport 6#u8 dg))) (.upward (.transport 6 d)) := by
  rw [merged.arrivals_first] at came
  obtain ⟨offered, tcp⟩ := List.mem_filter.mp came
  have there := (List.mem_filter.mp (StackJoinParts.handed_up_of_came linked (StackJoinParts.came_of_arrivals offered))).1
  obtain ⟨o, made, reads⟩ := IpLayerTop.forall₂_left_mem up (List.mem_filterMap.mpr ⟨_, there, rfl⟩)
  rcases o with (⟨protocol, d⟩ | _) | _ <;> try exact reads.elim
  obtain rfl : number = 6#u8 := by
    simpa [fictionet_interface_datagrams.Up.Insts.Fictionet_coreLayerRouted.protocol,
      fictionet_interface_datagrams.upward_protocol, fictionet_layer_tcp.PROTOCOL] using tcp
  obtain ⟨same, families⟩ := reads
  have equal : protocol = 6 := same.symm
  subst protocol
  exact ⟨rfl, d, made, ⟨rfl, families⟩⟩

theorem tcp_received {p : PublicProfile} {m : PublicModel p} (reached : PublicCrossed p m) {number : U8}
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)} (came : .Upward (.Transport number dg) ∈ arrivals m.tcpEvents) :
    number = 6#u8 ∧ ∃ d : Received, .upward (.transport 6 d) ∈ m.ipLog.flatMap (IpLayerTop.ipNativeRoutedUp m.base.ipCfg) ∧
      RfcFormIpReading.ipReading.up (.record (.Upward (.Transport 6#u8 dg))) (.upward (.transport 6 d)) :=
  have ⟨_, _, _, _, linked, merged, _⟩ := reached.upper
  transport_received linked merged reached.ip.up came

/-- A datagram handed up has the source that its record says. -/
theorem received_source {n : U8} {protocol : Nat} {dg : fictionet_interface_datagrams.Datagram (Slice U8)} {d : Received}
    (reads : RfcFormIpReading.ipReading.up (.record (.Upward (.Transport n dg))) (.upward (.transport protocol d))) :
    d.source = match dg.endpoints with
      | .V4 source _ => natBytes 4 source.val
      | .V6 source _ => natBytes 16 source.val := by
  have wire := (RfcFormIpReading.ipReading_transport_wire dg n _ reads).1
  rcases reads.2 with is | is <;> obtain ⟨is, -, -, -, -, -, -, -, -, -, -, -, ⟨_, _, ends⟩, -⟩ := is <;>
    rw [ends] at wire ⊢ <;> exact is.trans wire.2.1.symm

theorem tcp_source {p : PublicProfile} {m : PublicModel p} (reached : PublicCrossed p m) {number : U8}
    {dg : fictionet_interface_datagrams.Datagram (Slice U8)} (came : .Upward (.Transport number dg) ∈ arrivals m.tcpEvents) :
    match dg.endpoints with
    | .V4 source _ => source.val / 2 ^ 24 ≠ 127
    | .V6 source _ => source.val ≠ 1 ∧ source.val / 2 ^ 120 ≠ 255 := by
  obtain ⟨rfl, d, made, reads⟩ := tcp_received reached came
  obtain ⟨_, runs⟩ := reached.ip.allowed
  have far := IpLayerTop.ipNativeRoutedRuns_source (IpLayerTop.ipNativeRoutedRfcIds4_allowed runs) made (by decide)
  have source := received_source reads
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
