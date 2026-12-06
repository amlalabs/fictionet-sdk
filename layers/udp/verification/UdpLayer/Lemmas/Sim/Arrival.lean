import UdpLayer.Lemmas.Sim.Errored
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

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue UdpEffect
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

/-- IP's datagram record, read as `rfc/udp`'s `Arrival` for every input `dg`. -/
def arrivalOf (dg : fictionet_interface_datagrams.Datagram (Slice U8)) : Udp.Host.Arrival :=
  let v6 : Bool := decide ((dg.packet.val.headD 0#u8).val / 16 = 6)
  let src : Udp.Bytes :=
    if v6 then
      if 24 ≤ dg.packet.length then octs ((dg.packet.val.drop 8).take 16) else List.replicate 16 0
    else
      if 16 ≤ dg.packet.length then octs ((dg.packet.val.drop 12).take 4) else List.replicate 4 0
  let dst : Udp.Bytes :=
    if v6 then
      if 40 ≤ dg.packet.length then octs ((dg.packet.val.drop 24).take 16) else List.replicate 16 0
    else
      if 20 ≤ dg.packet.length then octs ((dg.packet.val.drop 16).take 4) else List.replicate 4 0
  let isGrp4 : Bool :=
    dg.directed_broadcast || decide (dst = [255, 255, 255, 255]) ||
      (decide (224 ≤ (dst.headD 0).toNat) && decide ((dst.headD 0).toNat < 240))
  let sd : Option Udp.Bytes :=
    if v6 then some dst
    else if isGrp4 then
      match dg.specific with
      | .Destination => some dst
      | .Own4 a => some (octs a.val)
      | .Unknown | .Acquiring => none
    else some dst
  let bytes : Udp.Bytes :=
    if dg.start.val ≤ dg.end.val ∧ dg.end.val ≤ dg.packet.length then
      octs (dg.packet.val.slice dg.start.val dg.end.val)
    else []
  { source := src
    destination := dst
    specificDestination := sd
    bytes := bytes
    options := optionsOf dg
    tos := 0
    replyAllowed := dg.reply_allowed
    directedBroadcast := dg.directed_broadcast
    interfaceAddresses := match sd with | some s => [s] | none => []
    link := match dg.link with
      | .Unicast => .unicast
      | .Multicast => .multicast
      | .Broadcast => .broadcast
    sourceDirectedBroadcast := dg.source_directed_broadcast
    fromOutside := dg.from_outside
    sourceAnycast := dg.source_anycast }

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
  by_cases hv6 : (dg.packet.val.headD 0#u8).val / 16 = 6
  · have hflag : fictionet_interface_datagrams.DatagramSharedASliceU8.has_ipv6_header dg = ok true := by
      rw [DatagramsEffect.datagram_has_ipv6_header_eq]
      simp only [DatagramsEffect.datagramIsIpv6, hv6, decide_true]
    obtain ⟨a, ha_run, hav⟩ := DatagramsInterface.sixteen_run_val dg.packet 8#usize (by scalar_tac)
    obtain ⟨b, hb_run, hbv⟩ := DatagramsInterface.sixteen_run_val dg.packet 24#usize (by scalar_tac)
    refine ⟨.V6 a, .V6 b,
      { call := DatagramsEffect.datagram_addresses_of_run (.v6 hflag ha_run hb_run), from_ip := ?_ }⟩
    simp only [FromIp, arrivalOf, hv6, decide_true, ↓reduceIte, hav, hbv]
    constructor
    · by_cases h : 24 ≤ dg.packet.length <;> simp [h]
    · by_cases h : 40 ≤ dg.packet.length <;> simp [h]
  · have hflag : fictionet_interface_datagrams.DatagramSharedASliceU8.has_ipv6_header dg = ok false := by
      rw [DatagramsEffect.datagram_has_ipv6_header_eq]
      simp only [DatagramsEffect.datagramIsIpv6, hv6, decide_false]
    obtain ⟨a, ha_run, hav⟩ := DatagramsInterface.four_run_val dg.packet 12#usize (by scalar_tac)
    obtain ⟨b, hb_run, hbv⟩ := DatagramsInterface.four_run_val dg.packet 16#usize (by scalar_tac)
    refine ⟨.V4 a, .V4 b,
      { call := DatagramsEffect.datagram_addresses_of_run (.v4 hflag ha_run hb_run), from_ip := ?_ }⟩
    simp only [FromIp, arrivalOf, hv6, decide_false, Bool.false_eq_true, ↓reduceIte, hav, hbv]
    constructor
    · by_cases h : 16 ≤ dg.packet.length <;> simp [h]
    · by_cases h : 20 ≤ dg.packet.length <;> simp [h]

theorem datagram_total (dg : fictionet_interface_datagrams.Datagram (Slice U8)) :
    ∃ octets, fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok octets ∧
      (arrivalOf dg).bytes = octs octets.val := by
  refine ⟨DatagramsEffect.withinSlice dg.packet (UScalar.cast .Usize dg.start)
      (UScalar.cast .Usize dg.end), DatagramsEffect.datagram_datagram_eq dg, ?_⟩
  rw [DatagramsInterface.withinSlice_val, U32.cast_Usize_val_eq, U32.cast_Usize_val_eq]
  by_cases h : dg.start.val ≤ dg.end.val ∧ dg.end.val ≤ dg.packet.length <;>
    simp [arrivalOf, h]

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
    have hv6 : (dg.packet.val.headD 0#u8).val / 16 = 6 := by
      by_contra hnv6
      have := congrArg List.length haddr.2
      simp only [arrivalOf, hnv6, decide_false, Bool.false_eq_true, ↓reduceIte] at this
      split at this <;> simp at this
      · omega
    simp only [Udp.SpecificDestinationValid, Udp.Host.Arrival.ctxAt, arrivalOf, hv6, decide_true,
      ↓reduceIte]
    have hd_eq : (arrivalOf dg).destination = d' := by rw [haddr.2, hA.2]
    simp only [arrivalOf, hv6, decide_true, ↓reduceIte] at hd_eq
    exact congrArg some hd_eq
  | v4 s' d' hs' hd' =>
    rw [hAe] at hA
    rcases src with x | x <;> rcases dst with y | y <;> simp only [SameIp] at hA
    have hnv6 : ¬ (dg.packet.val.headD 0#u8).val / 16 = 6 := by
      intro hv6
      have := congrArg List.length haddr.2
      simp only [arrivalOf, hv6, decide_true, ↓reduceIte] at this
      split at this <;> simp at this
      · rename_i h40; simp only [Slice.length] at h40; omega
    have hd_eq : (arrivalOf dg).destination = d' := by rw [haddr.2, hA.2]
    have hdlen : d'.length = 4 := hd'
    have hd_raw : (if 20 ≤ dg.packet.length then octs ((dg.packet.val.drop 16).take 4)
        else List.replicate 4 0) = d' := by
      simpa only [arrivalOf, hnv6, decide_false, Bool.false_eq_true, ↓reduceIte] using hd_eq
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
        simp only [arrivalOf, hnv6, decide_false, Bool.false_eq_true, ↓reduceIte, hd_raw,
          ite_eq_left hgb]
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
      simp only [arrivalOf, hnv6, decide_false, Bool.false_eq_true, ↓reduceIte, hd_raw]
      rw [hgb]; rfl

end UdpLayerSim
