import UdpLayer.Effect.Connected.Arrive
import UdpLayer.Effect.Connected.Endpoints
import UdpLayer.Effect.Connected.New
import UdpLayer.Effect.Connected.PathError
import UdpLayer.Lemmas.Connected.AboutSent
import UdpLayer.Lemmas.Connected.Ends
import UdpLayer.Lemmas.Connected.Learns
import IpLayer.Lemmas.SpecFields.Coherent
import UdpLayer.Top.Connected.Made

/-! # The ICMP errors `ConnectedUdp` hands up, against `rfc/udp` -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp fictionet_layer_udp.connected
open fictionet_core.layer fictionet_interface_datagrams
open connected.ConnectedUdp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8PairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingIpSendU32LeadingSendRefusalTuple
  (arrive)

set_option autoImplicit false

namespace UdpLayerRfc

/-- `arrive` always answers an ICMP error. It hands it up, or drops it, as UDP
may (RFC 1122 4.1.3.3; RFC 6633 5; RFC 6936 4 item 10) when the binding is the
host's one receive port and its local address the host's one address. What goes
up is the error whole, as one about the carried datagram, and the binding learns
the path MTU it reports. A dropped error changes nothing. -/
theorem connected_icmp_rfc {binding : ConnectedUdp} (made : Made binding) (now : U64)
    {error : Errored (Slice U8)} (coherent : RfcFormIpReading.ipCoherentError error) :
    let allowed := Udp.Host.IcmpAllowed [receivePortOf binding]
      [toAddress binding.local.address] Udp.noTunnelPorts (Udp.Host.udpErroredOf error)
    ∃ answer after,
      arrive binding now (.Upward (.Error error.protocol error)) = ok (answer, after) ∧
      match answer with
      | .Up (.Upward (.Error protocol up)) =>
          allowed (.passedUp (receivePortOf binding) (Udp.Host.udpErroredOf error)) ∧
          protocol = binding.protocol ∧ CarriedError binding error up ∧
          Learnt binding after error
      | .Done => allowed (.discarded false) ∧ after = binding
      | _ => False := by
  intro allowed
  obtain ⟨_, _, ran⟩ := made
  obtain ⟨_, inner⟩ := (UdpEffect.new_to_run ran).inner
  obtain ⟨endpoints, paired, between⟩ := UdpEffect.endpoints_of_pair inner
  obtain ⟨quoted, source, destination, sent, reads⟩ :=
    UdpLayerSim.error_reads (IpLayerCoherent.coherent_of_reading coherent)
  by_cases udp : error.protocol = 17#u8
  swap
  · refine ⟨_, _, UdpEffect.arrive_error_other udp, .inr (.inl ?_), rfl⟩
    rintro _ - ⟨protocol, -⟩
    exact udp (UScalar.eq_of_val_eq protocol)
  obtain ⟨quiet, judged⟩ : ∃ quiet, untold error = ok quiet :=
    ⟨_, UdpEffect.untold_effect reads.octets reads.zero⟩
  obtain ⟨answer, answers, run⟩ :=
    UdpEffect.path_error_effect reads.octets paired between judged
  rw [udp]
  cases run with
  | passed about path carried =>
    have by_port := sent_of_about reads udp about
    exact ⟨_, _, UdpEffect.arrive_error_udp answers, UdpClause.passedUp_iff.mpr {
      whole := rfl
      not_quench := not_quench reads about.told
      port_held := List.mem_singleton_self _
      sent := by_port
      act_ok := act_ok reads about.told by_port }, rfl, carried, learnt_of_path about path⟩
  | dropped other =>
    refine ⟨_, _, UdpEffect.arrive_error_udp answers, ?_, rfl⟩
    cases quiet with
    | true => exact (untold_refused reads judged _ _).imp_right .inr
    | false =>
      refine .inr (.inl fun port held by_port => other ?_)
      obtain rfl := List.mem_singleton.mp held
      exact about_of_sent reads judged by_port

end UdpLayerRfc
