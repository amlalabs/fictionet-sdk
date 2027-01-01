import UdpLayer.Lemmas.Rfc.IpHandOff

/-! # UDP's arrival evidence at IP's handoff, in the stack's composition

UDP's top theorem (`udp_meets_rfc`) states its arrivals for the records that
carry `Udp.Host.udpArrivalEvidence` (its `arrivalEvidence`). In the stack the
records UDP is offered are the records IP handed up. IP's `MeetsRfc` keeps its
RFC log and history related (`kept`), and IP's reading of what it handed up
gives the evidence (`UdpLayerSim.udpEvidenceAtIpHandOff`). These lemmas state
that for every state IP's relation relates: every record IP has handed up
carries UDP's arrival evidence. -/

open Aeneas Aeneas.Std Result
open fictionet_interface_datagrams
open RfcFormIpReading FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackUdpHandOff

/-- What IP hands up: a datagram or an ICMP error for a transport. -/
abbrev IpUp := fictionet_interface_datagrams.Up (Datagram (Slice U8)) (Errored (Slice U8))

/-- One event of IP's history of calls, as IP's `MeetsRfc` records it. -/
abbrev IpHistEv :=
  Machines.Calls.Ev (fictionet_interface_packets.ToIp (Slice U8)) IpUp (IpSend U32 fictionet_interface_datagrams.Leading)
    (fictionet_core.layer.PairRefusal IpUp (PortUnreachable (Datagram (Slice U8))))
    (fictionet_interface_packets.Frame U32) fictionet_interface_packets.Taken
    RfcFormIpReading.IpCall RfcFormIpReading.IpAnswer SendRefusal

/-- A record handed up at any point of IP's history carries UDP's arrival
evidence, in every state IP's relation relates (`kept` is IP's
`MeetsRfc.kept`). -/
theorem udp_evidence_of_ip_rel {S : Type} {hosts : Hosts} {choices : Choices}
    {Rel : S → List Whole.Ev → List IpHistEv → Prop}
    (kept : ∀ ⦃s l h⦄, Rel s l h → Machines.Calls.Kept (wholeAnyIds4 hosts choices) ipReading l h)
    {s : S} {l : List Whole.Ev} {pre suffix : List IpHistEv} {input : IpUp}
    (rel : Rel s l (pre ++ .up (.record input) :: suffix)) :
    Udp.Host.udpArrivalEvidence input :=
  UdpLayerSim.udpEvidenceAtIpHandOff (kept rel)

/-- The same, for any record IP's history hands up. -/
theorem udp_evidence_of_ip_up {S : Type} {hosts : Hosts} {choices : Choices}
    {Rel : S → List Whole.Ev → List IpHistEv → Prop}
    (kept : ∀ ⦃s l h⦄, Rel s l h → Machines.Calls.Kept (wholeAnyIds4 hosts choices) ipReading l h)
    {s : S} {l : List Whole.Ev} {h : List IpHistEv} {input : IpUp}
    (rel : Rel s l h) (handed : (Machines.Calls.Ev.up (.record input) : IpHistEv) ∈ h) :
    Udp.Host.udpArrivalEvidence input := by
  obtain ⟨pre, suffix, split⟩ := List.append_of_mem handed
  subst split
  exact udp_evidence_of_ip_rel (Rel := Rel) kept rel

#print axioms udp_evidence_of_ip_up

end StackUdpHandOff
