import IpLayer.Lemmas.SpecFields.Coherent
import RfcFormUdpReading

/-! # A record handed up by IP supplies the evidence UDP needs -/

open Aeneas Aeneas.Std fictionet_interface_datagrams RfcFormIpReading

set_option autoImplicit false

namespace UdpLayerTop

/-- Any run judged by IP's reading supplies UDP's arrival evidence at every handoff. -/
theorem udpArrivalEvidence_of_kept {E : Type}
    {r : Machines.Rfc E FictionetSpec.Ip.Host.Whole.Below FictionetSpec.Ip.Host.Whole.Up
      FictionetSpec.Ip.Host.Whole.FromTransport FictionetSpec.Ip.Host.Whole.Down}
    {log : List E} {crossed suffix : _}
    {input : fictionet_interface_datagrams.Up (Datagram (Slice U8)) (Errored (Slice U8))}
    (kept : Machines.Calls.Kept r ipReading log (crossed ++ .up (.record input) :: suffix)) :
    Udp.Host.udpArrivalEvidence input := by
  have member : .record input ∈ Machines.Calls.ups (crossed ++ .up (.record input) :: suffix) := by
    simp [Machines.Calls.ups, Machines.Calls.Ev.asUp]
  obtain ⟨i, position⟩ := List.mem_iff_get.mp member
  have read := kept.up.get i.isLt (kept.up.length_eq ▸ i.isLt)
  rw [show (Machines.Calls.ups (crossed ++ .up (.record input) :: suffix)).get ⟨i.val, i.isLt⟩ =
    .record input from position] at read
  rcases input with (⟨p, d⟩ | ⟨p, e⟩) | _
  · intro ordinary
    obtain ⟨delivery, directed⟩ := ipReading_transport_delivery d p _ read ordinary
    refine ⟨delivery, fun v6 => ?_⟩
    cases endpoints : d.endpoints with
    | V4 _ _ => simp [Udp.Host.udpEndpointIsV6, endpoints] at v6
    | V6 src dst => exact directed src dst endpoints
  · exact IpLayerCoherent.reading_of_coherent (IpLayerCoherent.ipReading_transport_error e p _ read)
  · trivial

#print axioms udpArrivalEvidence_of_kept

end UdpLayerTop
