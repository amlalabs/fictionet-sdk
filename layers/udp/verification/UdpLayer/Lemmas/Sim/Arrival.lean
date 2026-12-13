import RfcFormUdpReading
import UdpLayer.Lemmas.Rfc.Verdict
import UdpLayer.Lemmas.Rfc.Sources
import UdpLayer.Lemmas.Rfc.SendQueue
import UdpLayer.Effect.Group4
import UdpLayer.Lemmas.Rfc.IpRecord
import UdpLayer.Lemmas.Rfc.Notation
import UdpLayer.Record.Clause.Proto
import UdpLayer.Effect.Specific
import DatagramsInterface.Effect.DatagramAddresses
import DatagramsInterface.Effect.DatagramDatagram
import DatagramsInterface.Lemmas.Read

/-! # Datagram arrivals

`arrivalOf` reads a datagram IP hands up as `rfc/udp`'s arrival;
`arrivalOf_ipDelivery` is IP's specific destination read from it. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpEffect
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

private theorem endpointDestinationLength (endpoints : fictionet_interface_datagrams.DatagramEndpoints) :
    (Udp.Host.udpEndpointOctets endpoints).2.length = if Udp.Host.udpEndpointIsV6 endpoints then 16 else 4 := by
  cases endpoints <;> simp [Udp.Host.udpEndpointOctets, Udp.Host.udpEndpointIsV6, Udp.Host.udpOcts]

/-- IP's datagram record, read as `rfc/udp`'s `Arrival` for every input `dg`. -/
def arrivalOf := Udp.Host.udpArrivalOf

/-- The logical destination's width follows its recorded address family. -/
theorem arrivalOf_destination_length (dg : fictionet_interface_datagrams.Datagram (Slice U8)) :
    (arrivalOf dg).destination.length = if Udp.Host.udpEndpointIsV6 dg.endpoints then 16 else 4 :=
  endpointDestinationLength dg.endpoints

theorem specific6_read (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (destination : Std.Array U8 16#usize) :
    specific (.V6 destination) dg = ok (some (.V6 destination)) := by
  by_cases hsd : dg.specific = .Destination
  · exact specific_of_run (.direct hsd)
  · exact specific_of_run (.v6 hsd)

theorem specific4_read (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (destination : Std.Array U8 4#usize) (group : Bool)
    (readGroup : group4 (core.num.U32.from_be_bytes destination) = ok group) :
    specific (.V4 destination) dg = ok
      (if group || dg.directed_broadcast then
        match dg.specific with
        | .Destination => some (.V4 destination)
        | .Own4 address => some (.V4 address)
        | .Unknown | .Acquiring => none
      else some (.V4 destination)) := by
  by_cases hsd : dg.specific = .Destination
  · rw [specific_of_run (.direct hsd), hsd]
    split <;> rfl
  · rw [specific_of_run (.v4 hsd readGroup)]
    cases dg.specific <;> cases (group || dg.directed_broadcast) <;> rfl

/-- The addresses IP's record gives for `dg`, `src` and `dst`, read as the
arrival's. -/
structure AddressesOf (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) : Prop where
  /-- The record's call answers them. -/
  call : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst)
  /-- They are the arrival's source and destination. -/
  from_ip : FromIp src dst (arrivalOf dg)

theorem addresses_total (dg : fictionet_interface_datagrams.Datagram (Slice U8)) :
    ∃ src dst, AddressesOf dg src dst := by
  cases endpoints : dg.endpoints with
  | V4 source destination =>
    refine ⟨.V4 (core.num.U32.to_be_bytes source), .V4 (core.num.U32.to_be_bytes destination),
      ⟨DatagramsEffect.datagram_addresses_of_run (.v4 endpoints), ?_⟩⟩
    simp [FromIp, arrivalOf, Udp.Host.udpArrivalOf, endpoints, Udp.Host.udpEndpointOctets, Udp.Host.udpOcts]
  | V6 source destination =>
    refine ⟨.V6 (core.num.U128.to_be_bytes source), .V6 (core.num.U128.to_be_bytes destination),
      ⟨DatagramsEffect.datagram_addresses_of_run (.v6 endpoints), ?_⟩⟩
    simp [FromIp, arrivalOf, Udp.Host.udpArrivalOf, endpoints, Udp.Host.udpEndpointOctets, Udp.Host.udpOcts]

/-- The typed delivery supplied by IP determines UDP's ICMP suppression flags. -/
theorem arrival_delivery_class (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (addresses : AddressesOf dg src dst)
    (delivery : dg.endpoints.delivery dg.link dg.directed_broadcast = ok dg.delivery)
    (directedV6 : Udp.Host.udpEndpointIsV6 dg.endpoints = true → dg.directed_broadcast = false) :
    (!UdpEffect.deliveryIsUnicast dg.delivery) = ((toAddress dst).groupAddress ||
      (arrivalOf dg).directedBroadcast || (arrivalOf dg).linkBroadcast) := by
  obtain ⟨classification, classified, meaning⟩ := endpoints_delivery_nonunicast dg.endpoints dg.link dg.directed_broadcast
  rw [delivery, Result.ok.injEq] at classified
  subst classification
  have link : (arrivalOf dg).linkBroadcast = !UdpEffect.linkIsUnicast dg.link := by
    cases h : dg.link <;> simp [arrivalOf, Udp.Host.udpArrivalOf, Udp.Host.Arrival.linkBroadcast, h]
      <;> rfl
  rw [link]
  cases endpoints : dg.endpoints with
  | V4 source destination =>
    have read := DatagramsEffect.datagram_addresses_of_run (DatagramsEffect.DatagramAddressesRun.v4 endpoints)
    rw [addresses.call, Result.ok.injEq, Prod.mk.injEq] at read
    obtain ⟨_, rfl⟩ := read
    obtain ⟨group, hgroup, logical⟩ := group_spec (.V4 (core.num.U32.to_be_bytes destination))
    simp only [lift, bind_ok, UdpLayerRfc.from_to_u32, UdpEffect.group4_eq, Result.ok.injEq] at hgroup
    rw [endpoints] at meaning
    change (!UdpEffect.deliveryIsUnicast dg.delivery) =
      (UdpEffect.isGroup4 destination || dg.directed_broadcast || !UdpEffect.linkIsUnicast dg.link) at meaning
    rw [hgroup, logical] at meaning
    simpa [endpoints, arrivalOf, Udp.Host.udpArrivalOf] using meaning
  | V6 source destination =>
    have read := DatagramsEffect.datagram_addresses_of_run (DatagramsEffect.DatagramAddressesRun.v6 endpoints)
    rw [addresses.call, Result.ok.injEq, Prod.mk.injEq] at read
    obtain ⟨_, rfl⟩ := read
    obtain ⟨group, hgroup, logical⟩ := group_spec (.V6 (core.num.U128.to_be_bytes destination))
    simp only [lift, bind_ok, UdpLayerRfc.from_to_u128, UdpEffect.group6_eq, Result.ok.injEq] at hgroup
    rw [endpoints] at meaning
    change (!UdpEffect.deliveryIsUnicast dg.delivery) =
      (UdpEffect.isGroup6 destination || false || !UdpEffect.linkIsUnicast dg.link) at meaning
    rw [hgroup, logical] at meaning
    have directed := directedV6 (by rw [endpoints]; rfl)
    simpa [endpoints, arrivalOf, Udp.Host.udpArrivalOf, directed] using meaning

theorem datagram_total (dg : fictionet_interface_datagrams.Datagram (Slice U8)) :
    ∃ octets, fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok octets ∧
      (arrivalOf dg).bytes = octs octets.val := by
  refine ⟨DatagramsEffect.withinSlice dg.packet (UScalar.cast .Usize dg.start)
      (UScalar.cast .Usize dg.end), DatagramsEffect.datagram_datagram_eq dg, ?_⟩
  rw [DatagramsInterface.withinSlice_val, U32.cast_Usize_val_eq, U32.cast_Usize_val_eq]
  by_cases h : dg.start.val ≤ dg.end.val ∧ dg.end.val ≤ dg.packet.length <;>
    simp [arrivalOf, Udp.Host.udpArrivalOf, Udp.Host.udpOcts, h]

theorem arrivalOf_ipDelivery (dg : fictionet_interface_datagrams.Datagram (Slice U8)) :
    ∀ ctx, (arrivalOf dg).ctx {} = some ctx → Udp.IpDelivery ctx := by
  intro ctx hctx
  obtain ⟨src, dst, hao⟩ := addresses_total dg
  have haddr := hao.from_ip
  obtain ⟨A, hA, hctx'⟩ := arrival_ctx src dst (arrivalOf dg) haddr
  rw [hctx', Option.some.injEq] at hctx
  subst hctx
  show Udp.SpecificDestinationValid _
  cases hAe : A with
  | v6 s' d' hs' hd' =>
    rw [hAe] at hA
    rcases src with x | x <;> rcases dst with y | y <;> simp only [SameIp] at hA
    have hd_eq : (arrivalOf dg).destination = d' := by rw [haddr.2, hA.2]
    have hlen := congrArg List.length hd_eq
    change (Udp.Host.udpEndpointOctets dg.endpoints).2.length = _ at hlen
    rw [endpointDestinationLength, hd'] at hlen
    have hv6 : Udp.Host.udpEndpointIsV6 dg.endpoints = true := by
      cases h : Udp.Host.udpEndpointIsV6 dg.endpoints <;> simp_all
    simpa [Udp.SpecificDestinationValid, Udp.Host.Arrival.ctxAt, arrivalOf, Udp.Host.udpArrivalOf, hv6] using
      congrArg some hd_eq
  | v4 s' d' hs' hd' =>
    rw [hAe] at hA
    rcases src with x | x <;> rcases dst with y | y <;> simp only [SameIp] at hA
    have hd_eq : (arrivalOf dg).destination = d' := by rw [haddr.2, hA.2]
    have hlen := congrArg List.length hd_eq
    change (Udp.Host.udpEndpointOctets dg.endpoints).2.length = _ at hlen
    rw [endpointDestinationLength, hd'] at hlen
    have hnv6 : Udp.Host.udpEndpointIsV6 dg.endpoints = false := by
      cases h : Udp.Host.udpEndpointIsV6 dg.endpoints <;> simp_all
    have hdlen : d'.length = 4 := hd'
    have hd_raw : (Udp.Host.udpEndpointOctets dg.endpoints).2 = d' := hd_eq
    change if ((arrivalOf dg).ctxAt {} (.v4 s' d' hs' hd')).destinationIsBroadcast = true ∨
        d' = [255, 255, 255, 255] ∨ (224 ≤ (d'.headD 0).toNat ∧ (d'.headD 0).toNat < 240) then
      (∃ sd, (arrivalOf dg).specificDestination = some sd ∧ sd.length = 4 ∧
        sd ∈ (arrivalOf dg).interfaceAddresses) ∨
      ((arrivalOf dg).specificDestination = none ∧
        ∀ a ∈ (arrivalOf dg).interfaceAddresses, a.length ≠ 4)
    else (arrivalOf dg).specificDestination = some d'
    split
    · rename_i hgrp
      dsimp only [Udp.Host.Arrival.ctxAt] at hgrp ⊢
      have hgb : (dg.directed_broadcast || decide (d' = [255, 255, 255, 255]) ||
          (decide (224 ≤ (d'.headD 0).toNat) && decide ((d'.headD 0).toNat < 240))) = true := by
        rcases hgrp with h | h | ⟨h1, h2⟩
        · have : dg.directed_broadcast = true := h; simp [this]
        · simp [h]
        · rw [decide_eq_true h1, decide_eq_true h2]; simp
      have hsd : (arrivalOf dg).specificDestination = match dg.specific with
          | .Destination => some d'
          | .Own4 a => some (octs a.val)
          | .Unknown | .Acquiring => none := by
        simp only [arrivalOf, Udp.Host.udpArrivalOf, hnv6, Bool.false_eq_true, ↓reduceIte, hd_raw, Prod.snd,
          ite_eq_left hgb, Udp.Host.udpOcts]
        rfl
      have hia : (arrivalOf dg).interfaceAddresses = match (arrivalOf dg).specificDestination with
          | some s => [s]
          | none => [] := rfl
      rw [hia, hsd]
      cases dg.specific with
      | Destination =>
        exact UdpClause.groupSpecific_iff.2
          (Or.inl ⟨d', { specific := rfl, length := hdlen, held := List.mem_singleton.2 rfl }⟩)
      | Own4 a =>
        exact UdpClause.groupSpecific_iff.2
          (Or.inl ⟨octs a.val, { specific := rfl, length := by simp, held := List.mem_singleton.2 rfl }⟩)
      | Unknown => exact Or.inr ⟨rfl, fun _ h => by cases h⟩
      | Acquiring => exact Or.inr ⟨rfl, fun _ h => by cases h⟩
    · rename_i hgrp
      dsimp only [Udp.Host.Arrival.ctxAt] at hgrp ⊢
      have hgb : (dg.directed_broadcast || decide (d' = [255, 255, 255, 255]) ||
          (decide (224 ≤ (d'.headD 0).toNat) && decide ((d'.headD 0).toNat < 240))) = false := by
        have h1 : dg.directed_broadcast = false := by
          cases hdb : dg.directed_broadcast
          · rfl
          · exact absurd (Or.inl hdb) hgrp
        have h2 : d' ≠ [255, 255, 255, 255] := fun e => hgrp (Or.inr (Or.inl e))
        have h3 : ¬ (224 ≤ (d'.headD 0).toNat ∧ (d'.headD 0).toNat < 240) :=
          fun e => hgrp (Or.inr (Or.inr e))
        rw [h1, decide_eq_false h2]
        by_cases ha : 224 ≤ (d'.headD 0).toNat
        · have hb : ¬ (d'.headD 0).toNat < 240 := fun hb => h3 ⟨ha, hb⟩
          rw [decide_eq_true ha, decide_eq_false hb]; rfl
        · rw [decide_eq_false ha]; rfl
      simp only [arrivalOf, Udp.Host.udpArrivalOf, hnv6, Bool.false_eq_true, ↓reduceIte, hd_raw, Prod.snd]
      rw [hgb]; rfl

end UdpLayerSim
