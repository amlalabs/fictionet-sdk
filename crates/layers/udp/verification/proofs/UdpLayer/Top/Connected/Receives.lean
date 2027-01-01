import RfcFormUdpReading
import UdpLayer.Effect.Connected.Endpoints
import UdpLayer.Effect.Connected.New
import UdpLayer.Effect.Connected.Receive
import UdpLayer.Effect.Connected.Unicast
import UdpLayer.Lemmas.Connected.Ends
import UdpLayer.Lemmas.Rfc.Options
import UdpLayer.Lemmas.Rfc.Verdict
import UdpLayer.Top.Connected.Made
import UdpLayer.Top.SameIpUnique

/-! # What `ConnectedUdp` receives, against `rfc/udp`

`ConnectedUdp` is one receive port with one remote endpoint, and what it takes
goes to the transport it carries. "UDP MUST pass any IP option that it receives
from the IP layer transparently to the application layer" (RFC 1122 4.1.3.2): the
options stand before the datagram. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp fictionet_layer_udp.connected
open fictionet_interface_datagrams

set_option autoImplicit false

namespace UdpLayerRfc

/-- The receive rules' context for `incoming`, whose IP header has the
addresses `A`. Its source is invalid by all of RFC 1122 3.2.1.3. -/
def receiveCtx (incoming : Datagram (Slice U8)) (A : Udp.IpAddrs) : Udp.RecvCtx where
  addrs := A
  sourceInvalid := Udp.Host.InvalidSource (Udp.Host.udpArrivalOf incoming).sourceFacts
    (Udp.Host.srcOf A)

/-- What it means that `receive` hands `up` up for `incoming`, whose UDP octets
`bytes` are: the receive rules accept them as a datagram that the binding's
port takes, IP classed it as one from a single host to this host alone, and
`up` holds its data, between the binding's logical endpoints. -/
structure HandsUp (binding : ConnectedUdp) (incoming : Datagram (Slice U8)) (ctx : Udp.RecvCtx)
    (bytes : List UInt8) (up : Datagram (Slice U8)) (data : Slice U8) (d : Udp.Delivered) :
    Prop where
  accepted : Udp.Receive ctx bytes (.accept d)
  taken : (receivePortOf binding).Receives d
  to_host : incoming.delivery = .Unicast
  from_host : incoming.source_class = .Unicast
  carries : DatagramSharedASliceU8.datagram up = ok data
  data : octs data.val = d.data
  between : DatagramEndpoints.addresses up.endpoints =
    ok (binding.inner_destination, binding.inner_source)
  tos : up.traffic_class = incoming.traffic_class

/-- When the binding may drop `incoming`, whose UDP octets `bytes` are: the receive
rules allow a discard, or the datagram is not one the binding's port takes, or IP
classed it as other than one from a single host to this host alone. -/
def MayDrop (binding : ConnectedUdp) (incoming : Datagram (Slice U8)) (ctx : Udp.RecvCtx)
    (bytes : List UInt8) : Prop :=
  (∃ why, Udp.RejectAllowed ctx bytes why) ∨
    (∀ d, Udp.Receive ctx bytes (.accept d) → ¬ (receivePortOf binding).Receives d) ∨
    incoming.delivery ≠ .Unicast ∨ incoming.source_class ≠ .Unicast

/-- The IP options that UDP passes up with `incoming`: those of its IPv4 header. The
extension headers of IPv6 are not among them. -/
def optionsUp (incoming : Datagram (Slice U8)) : List UInt8 :=
  if Udp.Host.udpEndpointIsV6 incoming.endpoints then [] else Udp.Host.udpOptionsOf incoming

/-- `receive` always answers. It hands a datagram up as `HandsUp` says, with the IP
options of `incoming` before it, and hands nothing up only when `MayDrop` holds.
The options are read by `incoming.options_apart`, their distance from the datagram,
and the binding adds the eight octets of its UDP header to it. IP sets it to 0 in every
datagram that it hands up (`RfcFormIpReading.ipDatagramWire`), so the sum fits its 16
bits for what comes from IP. -/
theorem connected_receive_rfc {binding : ConnectedUdp} (made : Made binding)
    (incoming : Datagram (Slice U8)) {source destination : fictionet_core.addresses.Address}
    {octets : Slice U8} {A : Udp.IpAddrs}
    (ends : DatagramEndpoints.addresses incoming.endpoints = ok (source, destination))
    (carries : DatagramSharedASliceU8.datagram incoming = ok octets)
    (named : SameIp source destination A) :
    let ctx := receiveCtx incoming A
    ∃ answer, ConnectedUdp.receive binding incoming = ok answer ∧
      match answer with
      | some up => (incoming.options_apart.val + 8 ≤ 65535 → Udp.Host.udpOptionsOf up = optionsUp incoming) ∧
          ∃ data d, HandsUp binding incoming ctx (octs octets.val) up data d
      | none => MayDrop binding incoming ctx (octs octets.val) := by
  intro ctx
  obtain ⟨limit, new, ran⟩ := made
  have ok_ends := UdpEffect.new_to_run ran
  obtain ⟨_, outer⟩ := ok_ends.outer
  obtain ⟨_, inner⟩ := ok_ends.inner
  obtain ⟨_, inner⟩ := pair_swap inner
  obtain ⟨endpoints, paired, between⟩ := UdpEffect.endpoints_of_pair inner
  obtain ⟨_, outer⟩ := pair_swap outer
  obtain ⟨B, own⟩ := same_ip_of_pair outer
  rw [DatagramsEffect.datagram_datagram_eq] at carries
  cases Library.ok_inj carries
  obtain ⟨read, parsed, reads⟩ := UdpDatagram.read_rfc (DatagramsEffect.withinSlice incoming.packet
    (UScalar.cast .Usize incoming.start) (UScalar.cast .Usize incoming.end))
  obtain ⟨_, again, verdict⟩ := verdict (receiveCtx incoming B)
    binding.remote.address binding.local.address own rfl rfl
    (DatagramsEffect.withinSlice incoming.packet
      (UScalar.cast .Usize incoming.start) (UScalar.cast .Usize incoming.end))
  cases Library.ok_inj (parsed.symm.trans again)
  obtain ⟨invalid, judged, invalid_source⟩ := source_invalid_spec _ _ incoming B own
    (Udp.Host.udpArrivalOf incoming).sourceFacts rfl rfl
  obtain ⟨answer, answers, run⟩ := UdpEffect.receive_effect incoming paired judged parsed
    (fun d is => by
      subst is
      obtain ⟨holds, summed, -⟩ := verdict.checked d.octets rfl
      exact ⟨holds, summed⟩)
  refine ⟨answer, answers, ?_⟩
  cases run with
  | @accepted d up accepts uncarried =>
    have options : incoming.options_apart.val + 8 ≤ 65535 → Udp.Host.udpOptionsOf up = optionsUp incoming := fun near => by
      have ends := accepts.addressed
      rw [DatagramsEffect.endpoints_addresses_eq] at ends
      rw [uncarried.options near, optionsUp]
      cases family : incoming.endpoints <;> rw [family] at ends <;>
        rw [← (Prod.mk.inj (Library.ok_inj ends)).1] <;> rfl
    cases Library.ok_inj (ends.symm.trans accepts.addressed)
    cases same_ip_unique own named
    cases Library.ok_inj (parsed.symm.trans accepts.parsed)
    obtain ⟨header, long, -, data⟩ := reads
    obtain ⟨_, summed, -, accept⟩ := verdict.checked d.octets rfl
    cases Library.ok_inj (summed.symm.trans accepts.summed)
    have ⟨from_remote, to_local⟩ := same_ip_octets named
    refine ⟨options, d.data, _,
      { accepted := (accept rfl (invalid_source.symm.trans
            (Library.ok_inj (judged.symm.trans accepts.valid_source)))).2
          { srcPort := Udp.replyPort (core.num.U16.from_be_bytes d.header.source).val
            dstPort := _, data := _, addrs := _, checksummed := _ }
          rfl rfl rfl rfl rfl rfl
          (specific_valid named (UdpEffect.unicast_not_group ok_ends.local_unicast))
        taken := ⟨congrArg UScalar.val accepts.to_port.symm, .inr (congrArg some to_local.symm),
          from_remote.symm, by
            have named_port : binding.remote.port.val ≠ 0 :=
              fun zero => ok_ends.remote_port (UScalar.eq_of_val_eq zero)
            simp [Udp.replyPort, accepts.from_port, named_port]⟩
        to_host := accepts.unicast
        from_host := accepts.one_source
        carries := uncarried.carries
        data := data
        between := uncarried.between ▸ between
        tos := uncarried.tos }⟩
  | dropped refuses =>
    by_cases to_host : incoming.delivery = .Unicast
    swap
    · exact .inr (.inr (.inl to_host))
    by_cases from_host : incoming.source_class = .Unicast
    swap
    · exact .inr (.inr (.inr from_host))
    cases read with
    | Err why => exact .inl ⟨_, reads.2 ctx⟩
    | Ok read =>
    by_cases here : source = binding.remote.address ∧ destination = binding.local.address
    · obtain ⟨rfl, rfl⟩ := here
      cases same_ip_unique own named
      cases invalid with
      | true => exact .inl ⟨.invalidSource, invalid_source.symm⟩
      | false =>
      obtain ⟨holds, summed, bad, -⟩ := verdict.checked read.octets rfl
      cases holds with
      | false => exact .inl (bad rfl).2
      | true =>
        refine .inr (.inl fun d accepted taken => ?_)
        obtain ⟨h, accepted⟩ := UdpClause.receive_accept_iff.mp accepted
        cases Option.some.inj (reads.1.symm.trans accepted.header)
        refine refuses read
          { addressed := ends, unicast := to_host, one_source := from_host, valid_source := judged, parsed, summed
            from_port := by
              have from_remote := accepted.src_port.symm.trans taken.2.2.2
              simp only [Udp.replyPort] at from_remote
              split at from_remote
              · cases from_remote
              · exact UScalar.eq_of_val_eq (Option.some.inj from_remote)
            to_port := UScalar.eq_of_val_eq (accepted.dst_port.symm.trans taken.1.symm) }
    · refine .inr (.inl fun d accepted taken => here ?_)
      obtain ⟨h, accepted⟩ := UdpClause.receive_accept_iff.mp accepted
      have ⟨from_source, to_destination⟩ := same_ip_octets named
      obtain ⟨-, to_local, from_remote, -⟩ := taken
      rw [accepted.addrs] at from_remote
      rw [accepted.specific_destination] at to_local
      exact ⟨to_address_inj (from_source.symm.trans from_remote.symm),
        to_address_inj (to_destination.symm.trans
          (Option.some.inj (to_local.resolve_left (by simp [receivePortOf]))).symm)⟩

end UdpLayerRfc
