import IpLayer.Lemmas.SpecFields.Coherent
import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import RfcFormUdpReading

/-! IP's recorded handoff supplies the evidence for UDP's arrival. -/

open Aeneas Aeneas.Std Result
open fictionet_interface_datagrams
open RfcFormIpReading FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace UdpLayerSim

private theorem transportForUdp
    (d : Datagram (Slice U8)) (p : U8) (observed : FictionetSpec.Ip.Host.Whole.Up)
    (read : ipReading.up (.record (.Upward (.Transport p d))) observed)
    (ordinary : d.specific ≠ .Acquiring) :
    d.endpoints.delivery d.link d.directed_broadcast = ok d.delivery ∧
      (Udp.Host.udpEndpointIsV6 d.endpoints = true → d.directed_broadcast = false) := by
  obtain ⟨delivery, directed⟩ := ipReading_transport_delivery d p observed read ordinary
  refine ⟨delivery, ?_⟩
  cases endpoints : d.endpoints with
  | V4 _ _ => simp [Udp.Host.udpEndpointIsV6]
  | V6 source destination => exact fun _ => directed source destination endpoints

private theorem errorForUdp
    (e : Errored (Slice U8)) (p : U8) (observed : FictionetSpec.Ip.Host.Whole.Up)
    (read : ipReading.up (.record (.Upward (.Error p e))) observed) :
    ipCoherentError e :=
  IpLayerCoherent.reading_of_coherent (IpLayerCoherent.ipReading_transport_error e p observed read)

private theorem udpEvidenceOfIpLog {hosts : Hosts} {choices : Choices}
    {log : _} {crossed : _}
    {input : fictionet_interface_datagrams.Up (Datagram (Slice U8)) (Errored (Slice U8))}
    (kept : Machines.Calls.Kept (wholeAnyIds4 hosts choices) ipReading log crossed)
    (member : .record input ∈ Machines.Calls.ups crossed) :
    Udp.Host.udpArrivalEvidence input := by
  have find : ∀ {native model}, List.Forall₂ ipReading.up native model →
      .record input ∈ native → ∃ observed, ipReading.up (.record input) observed := by
    intro native model alignment
    induction alignment with
    | nil => simp
    | cons read _ ih =>
      intro hit
      rcases List.mem_cons.mp hit with rfl | tail
      · exact ⟨_, read⟩
      · exact ih tail
  obtain ⟨observed, read⟩ := find kept.up member
  cases input with
  | Upward value =>
    cases value with
    | Transport protocol d => exact transportForUdp d protocol observed read
    | Error protocol e => exact errorForUdp e protocol observed read
  | ProbeDue _ _ => trivial

/-- The record IP handed up satisfies UDP's arrival premise, including for
records IP assembled before handing them up. -/
theorem udpEvidenceAtIpHandOff {hosts : Hosts} {choices : Choices}
    {log : _} {crossed suffix : _}
    {input : fictionet_interface_datagrams.Up (Datagram (Slice U8)) (Errored (Slice U8))}
    (kept : Machines.Calls.Kept (wholeAnyIds4 hosts choices) ipReading log
      (crossed ++ .up (.record input) :: suffix)) :
    Udp.Host.udpArrivalEvidence input := by
  refine udpEvidenceOfIpLog (input := input) kept ?_
  simp [Machines.Calls.ups, Machines.Calls.Ev.asUp]

#print axioms udpEvidenceAtIpHandOff

end UdpLayerSim
