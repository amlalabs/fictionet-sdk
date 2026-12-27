import RfcFormUdpReading
import UdpLayer.Inv.Sim
import UdpLayer.Lemmas.Rfc.IpRecord
import DatagramsInterface.Effect.ErroredBytes
import DatagramsInterface.Effect.ErroredDestination
import DatagramsInterface.Effect.ErroredHeaderAt
import DatagramsInterface.Effect.ErroredIpv6
import DatagramsInterface.Effect.ErroredMessage
import DatagramsInterface.Effect.ErroredOriginalHeader
import DatagramsInterface.Effect.ErroredQuoted
import DatagramsInterface.Effect.ErroredSource
import DatagramsInterface.Effect.ErroredSpecificDestination
import DatagramsInterface.Lemmas.Read

/-! # ICMP error reports: reading the quoted datagram

The calls of `Errored<&[u8]>` (`crates/interfaces/datagrams`) that `report` reads
never fail (`errored_*_total`); `erroredOf` and `icmpOf` read the report as
`rfc/udp`'s ICMP error. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

theorem errored_header_total (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    ∃ r, fictionet_interface_datagrams.ErroredSharedASliceU8.header e = ok r ∧
      r.val = if e.start.val ≤ e.packet.length then e.packet.val.slice 0 e.start.val else [] := by
  obtain ⟨header, returned, observed⟩ := DatagramsEffect.errored_header_at_eq e
  exact ⟨header, returned, by simpa [List.slice] using observed⟩

theorem errored_bytes_total (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    ∃ r, fictionet_interface_datagrams.ErroredSharedASliceU8.bytes e = ok r ∧
      r.val = if e.start.val ≤ e.end.val ∧ e.end.val ≤ e.packet.length then
        e.packet.val.slice e.start.val e.end.val else [] := by
  refine ⟨DatagramsEffect.withinSlice e.packet (UScalar.cast .Usize e.start)
      (UScalar.cast .Usize e.end), DatagramsEffect.errored_bytes_eq e, ?_⟩
  rw [DatagramsInterface.withinSlice_val, U32.cast_Usize_val_eq, U32.cast_Usize_val_eq]

theorem errored_original_header_total (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    ∃ r, fictionet_interface_datagrams.ErroredSharedASliceU8.original_header e = ok r ∧
      r.val = if e.start.val + 8 ≤ e.upper.val ∧ e.upper.val ≤ e.packet.length then
        e.packet.val.slice (e.start.val + 8) e.upper.val else [] := by
  refine ⟨DatagramsEffect.withinSlice e.packet
      (core.num.Usize.saturating_add (UScalar.cast .Usize e.start) 8#usize)
      (UScalar.cast .Usize e.upper), DatagramsEffect.errored_original_header_eq e, ?_⟩
  rw [DatagramsInterface.withinSlice_val]
  have hs : (UScalar.cast .Usize e.start).val = e.start.val := U32.cast_Usize_val_eq _
  have hu : (UScalar.cast .Usize e.upper).val = e.upper.val := U32.cast_Usize_val_eq _
  have h8 : (8#usize).val = 8 := rfl
  have hsat : (core.num.Usize.saturating_add (UScalar.cast .Usize e.start) 8#usize).val =
      min (UScalar.max .Usize) (e.start.val + 8) := by
    rw [core.num.Usize.saturating_add_val_eq, hs, h8]
  rw [hsat, hu]
  have hu_le : e.upper.val ≤ UScalar.max .Usize := by
    have := e.upper.hBounds
    have hmx : 4294967295 ≤ UScalar.max .Usize := by scalar_tac
    simp only [UScalarTy.numBits] at this
    omega
  by_cases hle : e.start.val + 8 ≤ UScalar.max .Usize
  · rw [Nat.min_eq_right hle]
  · rw [Nat.min_eq_left (by omega)]
    have hnot : ¬ (e.start.val + 8 ≤ e.upper.val ∧ e.upper.val ≤ e.packet.length) := by omega
    rw [ite_eq_right hnot]
    split
    · rename_i hcond
      have heq : UScalar.max .Usize = e.upper.val := by omega
      rw [heq]
      simp [List.slice]
    · rfl

theorem errored_quoted_total (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    ∃ r, fictionet_interface_datagrams.ErroredSharedASliceU8.quoted e = ok r ∧
      r.val = if e.upper.val ≤ e.end.val ∧ e.end.val ≤ e.packet.length then
        e.packet.val.slice e.upper.val e.end.val else [] := by
  refine ⟨DatagramsEffect.withinSlice e.packet (UScalar.cast .Usize e.upper)
      (UScalar.cast .Usize e.end), DatagramsEffect.errored_quoted_eq e, ?_⟩
  rw [DatagramsInterface.withinSlice_val, U32.cast_Usize_val_eq, U32.cast_Usize_val_eq]

theorem errored_ipv6_total (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    fictionet_interface_datagrams.ErroredSharedASliceU8.ipv6 e =
      ok (Udp.Host.udpEndpointIsV6 e.control_endpoints) := by
  rw [DatagramsEffect.errored_ipv6_eq]
  cases endpoints : e.control_endpoints <;> simp [DatagramsEffect.erroredIsIpv6, endpoints, Udp.Host.udpEndpointIsV6]

theorem errored_source_total (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    ∃ a, fictionet_interface_datagrams.ErroredSharedASliceU8.source e = ok a ∧
      (match a with | .V4 _ => false | .V6 _ => true) = Udp.Host.udpEndpointIsV6 e.control_endpoints ∧
      addrOcts a = (Udp.Host.udpEndpointOctets e.control_endpoints).1 := by
  cases h : e.control_endpoints with
  | V4 source destination =>
    exact ⟨.V4 (core.num.U32.to_be_bytes source), DatagramsEffect.errored_source_of_run (.v4 h),
      rfl, rfl⟩
  | V6 source destination =>
    exact ⟨.V6 (core.num.U128.to_be_bytes source), DatagramsEffect.errored_source_of_run (.v6 h),
      rfl, rfl⟩

theorem errored_destination_total (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    ∃ a, fictionet_interface_datagrams.ErroredSharedASliceU8.destination e = ok a ∧
      addrOcts a = (Udp.Host.udpEndpointOctets e.control_endpoints).2 := by
  cases h : e.control_endpoints with
  | V4 source destination =>
    exact ⟨.V4 (core.num.U32.to_be_bytes destination),
      DatagramsEffect.errored_destination_of_run (.v4 h), rfl⟩
  | V6 source destination =>
    exact ⟨.V6 (core.num.U128.to_be_bytes destination),
      DatagramsEffect.errored_destination_of_run (.v6 h), rfl⟩

theorem errored_specific_destination_total (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    ∃ o, fictionet_interface_datagrams.ErroredSharedASliceU8.specific_destination e = ok o ∧
      o.map addrOcts = match e.specific with
        | .Destination => some (Udp.Host.udpEndpointOctets e.control_endpoints).2
        | .Own4 a => some (octs a.val)
        | .Unknown => none
        | .Acquiring => none := by
  cases hsp : e.specific with
  | Destination =>
    obtain ⟨a, ha, haoct⟩ := errored_destination_total e
    exact ⟨some a, DatagramsEffect.errored_specific_destination_of_run
        (.destination hsp (DatagramsEffect.errored_destination_to_run ha)),
      by simp [haoct]⟩
  | Own4 a =>
    exact ⟨some (.V4 a), DatagramsEffect.errored_specific_destination_of_run (.own4 hsp), rfl⟩
  | Unknown =>
    exact ⟨none, DatagramsEffect.errored_specific_destination_of_run (.unknown hsp), rfl⟩
  | Acquiring =>
    exact ⟨none, DatagramsEffect.errored_specific_destination_of_run (.acquiring hsp), rfl⟩

theorem errored_message_total (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    fictionet_interface_datagrams.ErroredSharedASliceU8.message e = ok e.icmp :=
  DatagramsEffect.errored_message_eq e

/-- An ICMP error IP hands up (`Errored`), read as `rfc/udp`'s `IcmpError`. -/
def erroredOf := Udp.Host.udpErroredOf

/-- An ICMP error UDP hands up (`TransportError`), read as `rfc/udp`'s `IcmpError`. -/
def icmpOf (e : fictionet_interface_datagrams.TransportError (Slice U8) Msg) :
    Udp.Host.IcmpError Msg where
  control :=
    { ipv6 := match e.control.source with | .V4 _ => false | .V6 _ => true
      source := addrOcts e.control.source
      destination := addrOcts e.control.destination
      hopLimit := e.control.hop_limit.val
      fragmentHeader := e.control.fragment_header
      header := octs e.control.header.val
      specDest := e.control.spec_dest.map addrOcts
      bytes := octs e.control.bytes.val }
  protocol := e.protocol.val
  originalHeader := octs e.original_header.val
  quoted := octs e.quoted.val
  message := e.message

end UdpLayerSim
