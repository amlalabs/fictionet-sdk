import DatagramsInterface.Effect.ErroredCoherence
import RfcFormIpReading

/-! # The reading's carrier coherence is the datagrams interface's

`RfcFormIpReading.ipCoherentError` states, over the typed fields alone, what
`DatagramsEffect.CoherentError` states: the two say the same of a typed ICMP
error. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace IpLayerCoherent

theorem quoteAt_of_coherent {v4 : Bool} {header : Slice U8}
    {endpoints : fictionet_interface_datagrams.DatagramEndpoints}
    (h : DatagramsEffect.CoherentQuote v4 header endpoints) :
    RfcFormIpReading.ipQuoteAt v4 header endpoints := by
  cases h with
  | v4 family minimum source destination => exact ⟨family, minimum, source, destination⟩
  | v6 family minimum source destination => exact ⟨family, minimum, source, destination⟩

theorem coherent_of_quoteAt {v4 : Bool} {header : Slice U8}
    {endpoints : fictionet_interface_datagrams.DatagramEndpoints}
    (h : RfcFormIpReading.ipQuoteAt v4 header endpoints) :
    DatagramsEffect.CoherentQuote v4 header endpoints := by
  cases endpoints with
  | V4 source destination =>
    obtain ⟨family, minimum, s, d⟩ := h
    exact .v4 family minimum s d
  | V6 source destination =>
    obtain ⟨family, minimum, s, d⟩ := h
    exact .v6 family minimum s d

/-- The interface's coherence gives the reading's. -/
theorem reading_of_coherent {e : fictionet_interface_datagrams.Errored (Slice U8)}
    (h : DatagramsEffect.CoherentError e) : RfcFormIpReading.ipCoherentError e :=
  ⟨fun original read => quoteAt_of_coherent (h.quote original read), h.kind⟩

/-- The reading's coherence gives the interface's. -/
theorem coherent_of_reading {e : fictionet_interface_datagrams.Errored (Slice U8)}
    (h : RfcFormIpReading.ipCoherentError e) : DatagramsEffect.CoherentError e :=
  ⟨fun original read => coherent_of_quoteAt (h.1 original read), h.2⟩

open RfcFormIpReading FictionetSpec.Ip.Host.Whole in
/-- Every transport error IP offers has the typed quote and ICMP kind its wire
slices establish. -/
theorem ipReading_transport_error
    (e : fictionet_interface_datagrams.Errored (Slice U8)) (protocol : U8)
    (observed : Up)
    (read : ipReading.up (.record (.Upward (.Error protocol e))) observed) :
    DatagramsEffect.CoherentError e := by
  cases observed with
  | upward observed =>
    cases observed with
    | error protocol' received =>
      change protocol.val = protocol' ∧ (ipReadErr4 e received ∨ ipReadErr6 e received) at read
      rcases read.2 with v4 | v6
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, coherent, _⟩ := v4
        exact coherent_of_reading coherent
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, coherent, _⟩ := v6
        exact coherent_of_reading coherent
    | _ => exact False.elim read
  | _ => exact False.elim read

end IpLayerCoherent
