import UdpLayer.Lemmas.Sim.Errored
import UdpLayer.Lemmas.Sim.Quoted

/-! # An ICMP error IP hands up, in `rfc/udp`'s terms

`error_reads`: what `rfc/udp` reads of an error is what the layer reads of IP's
record of it. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc
open fictionet_interface_datagrams

set_option autoImplicit false

namespace UdpLayerSim

/-- `quoted`, `source` and `destination` are what the record `e` holds of the
datagram it reports, and `sent` its addresses as `rfc/udp` reads them. -/
structure ErrorReads (e : Errored (Slice U8)) (quoted : Slice U8)
    (source destination : fictionet_core.addresses.Address) (sent : Udp.IpAddrs) : Prop where
  family : Udp.Host.udpEndpointIsV6 e.control_endpoints =
    Udp.Host.udpEndpointIsV6 e.quoted_endpoints
  quench : Udp.Host.sourceQuench (erroredOf e).isV4 (erroredOf e).type =
    (!Udp.Host.udpEndpointIsV6 e.control_endpoints && decide (e.icmp.kind = 4#u8))
  endpoints : DatagramEndpoints.addresses e.quoted_endpoints = ok (source, destination)
  original : (erroredOf e).original = some sent
  source_octets : sent.src = addrOcts source
  destination_octets : sent.dst = addrOcts destination
  version : sent.isV6 = Udp.Host.udpEndpointIsV6 e.control_endpoints
  octets : ErroredSharedASliceU8.quoted e = ok quoted
  quoted_octets : (erroredOf e).quoted = octs quoted.val
  zero : zero_checksum quoted = ok (erroredOf e).zeroChecksum

theorem error_reads {e : Errored (Slice U8)} (coherent : DatagramsEffect.CoherentError e) :
    ∃ quoted source destination sent, ErrorReads e quoted source destination sent := by
  obtain ⟨bytes, readBytes, bytes_val⟩ := errored_bytes_total e
  obtain ⟨original, readOriginal, original_val⟩ := errored_original_header_total e
  obtain ⟨quoted, octets, quoted_val⟩ := errored_quoted_total e
  have version : (erroredOf e).isV4 = !Udp.Host.udpEndpointIsV6 e.control_endpoints := rfl
  have quote : DatagramsEffect.CoherentQuote (erroredOf e).isV4 original e.quoted_endpoints := by
    have quote := coherent.quote original readOriginal
    cases family : e.control_endpoints <;>
      simpa [version, family, Udp.Host.udpEndpointIsV6] using quote
  have original_octets : (erroredOf e).originalHeader = octs original.val := by
    simp only [erroredOf, Udp.Host.udpErroredOf, original_val]; split <;> rfl
  have quoted_octets : (erroredOf e).quoted = octs quoted.val := by
    simp only [erroredOf, Udp.Host.udpErroredOf, quoted_val]; split <;> rfl
  have type : (erroredOf e).type = ⟨(bytes.val.headD 0#u8).bv⟩ := by
    have control : (erroredOf e).control.bytes = octs bytes.val := by
      simp only [erroredOf, Udp.Host.udpErroredOf, bytes_val]; split <;> rfl
    simp only [Udp.Host.IcmpError.type, control]
    cases bytes.val <;> rfl
  obtain ⟨source, readSource, sent, is_source⟩ := quoted_source_spec quote
  obtain ⟨destination, readDestination, is_destination⟩ :=
    quoted_destination_spec quote is_source.addrs
  exact ⟨quoted, source, destination, sent, {
    family := by
      generalize e.quoted_endpoints = endpoints at quote ⊢
      cases quote with
      | v4 family | v6 family => simpa [version, Udp.Host.udpEndpointIsV6] using family
    quench := by
      rw [version, type, Udp.Host.sourceQuench, coherent.kind bytes readBytes]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, decide_eq_true_eq, ueq]
      exact ⟨UScalar.eq_of_val_eq, congrArg UScalar.val⟩
    endpoints := by
      rw [UdpEffect.quoted_source_to_run readSource,
        UdpEffect.quoted_destination_to_run readDestination, UdpEffect.quoted_addresses_eq]
    original := by rw [Udp.Host.IcmpError.original, original_octets]; exact is_source.addrs
    source_octets := is_source.source
    destination_octets := is_destination
    version := by rw [is_source.v6, version, Bool.not_not]
    octets, quoted_octets
    zero := by
      rw [zero_checksum_spec, Udp.Host.IcmpError.zeroChecksum, quoted_octets]
      rfl }⟩

end UdpLayerSim
