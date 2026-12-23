import IpLayer.Lemmas.V6.Field.DecodeFragmentProps
import IpLayer.Lemmas.SpecFields.Recv6
import IpLayer.Lemmas.SpecFields.WireFacts
import IpLayer.Effect.DatagramTraffic

/-! # IPv6 ICMPv6 handling and transport refusal (`v6.message_of`, `v6.quoted`, `v6.echo`, `v6.echo_whole`, `v6.icmp`, `v6.refused`)

This file: `v6_transport_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6
open scoped Classical

/-! ## `v6.transport` and `v6.deliver` -/

/-- A successful IPv6 transport delivery publishes the classifier result for
its recorded endpoints and never marks a directed broadcast. -/
theorem transport_delivery_class (h : fictionet_proto_ip.ipv6.Packet) (protocol : U8)
    (offset : Usize) (link : fictionet_interface_packets.LinkCast) (packet : Slice U8)
    (p : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (returned : v6.transport h protocol offset link packet = ok (.Upward (.Transport p dg))) :
    dg.endpoints.delivery dg.link dg.directed_broadcast = ok dg.delivery ∧
      dg.directed_broadcast = false := by
  unfold v6.transport at returned
  obtain ⟨group, _, rest⟩ := Library.bind_ok_inv returned
  obtain ⟨unicast, _, rest⟩ := Library.bind_ok_inv rest
  obtain ⟨header, _, rest⟩ := Library.bind_ok_inv rest
  obtain ⟨first, _, rest⟩ := Library.bind_ok_inv rest
  obtain ⟨version, _, rest⟩ := Library.bind_ok_inv rest
  obtain ⟨high, _, rest⟩ := Library.bind_ok_inv rest
  obtain ⟨second, _, rest⟩ := Library.bind_ok_inv rest
  obtain ⟨low, _, rest⟩ := Library.bind_ok_inv rest
  obtain ⟨traffic, _, rest⟩ := Library.bind_ok_inv rest
  obtain ⟨delivery, classified, rest⟩ := Library.bind_ok_inv rest
  obtain ⟨source, _, rest⟩ := Library.bind_ok_inv rest
  obtain ⟨start, _, rest⟩ := Library.bind_ok_inv rest
  obtain ⟨end_, _, rest⟩ := Library.bind_ok_inv rest
  simp only [Result.ok.injEq, fictionet_interface_datagrams.Up.Upward.injEq, fictionet_interface_datagrams.Upward.Transport.injEq] at rest
  rcases rest with ⟨_, rfl⟩
  exact ⟨classified, rfl⟩


/-- A successful IPv6 transport delivery publishes the source class the
datagrams interface gives its recorded endpoints and verdicts. -/
theorem transport_source_class (h : fictionet_proto_ip.ipv6.Packet) (protocol : U8)
    (offset : Usize) (link : fictionet_interface_packets.LinkCast) (packet : Slice U8)
    (p : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (returned : v6.transport h protocol offset link packet = ok (.Upward (.Transport p dg))) :
    dg.endpoints.source_class dg.source_directed_broadcast dg.source_anycast =
      ok dg.source_class := by
  unfold v6.transport at returned
  obtain ⟨_, _, rest⟩ := Library.bind_ok_inv returned
  obtain ⟨_, _, rest⟩ := Library.bind_ok_inv rest
  obtain ⟨_, _, rest⟩ := Library.bind_ok_inv rest
  obtain ⟨_, _, rest⟩ := Library.bind_ok_inv rest
  obtain ⟨_, _, rest⟩ := Library.bind_ok_inv rest
  obtain ⟨_, _, rest⟩ := Library.bind_ok_inv rest
  obtain ⟨_, _, rest⟩ := Library.bind_ok_inv rest
  obtain ⟨_, _, rest⟩ := Library.bind_ok_inv rest
  obtain ⟨_, _, rest⟩ := Library.bind_ok_inv rest
  obtain ⟨_, _, rest⟩ := Library.bind_ok_inv rest
  obtain ⟨source, classified, rest⟩ := Library.bind_ok_inv rest
  obtain ⟨_, _, rest⟩ := Library.bind_ok_inv rest
  obtain ⟨_, _, rest⟩ := Library.bind_ok_inv rest
  simp only [Result.ok.injEq, fictionet_interface_datagrams.Up.Upward.injEq, fictionet_interface_datagrams.Upward.Transport.injEq] at rest
  rcases rest with ⟨_, rfl⟩
  exact classified

/-- The datagram `d` that `v6.transport` passes up for protocol `pr'`: the packet `p` up to its
limit, as accepted. -/
structure TransportDelivered (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (at_ : Usize) (link : fictionet_interface_packets.LinkCast) (p : Slice U8) (pr' : U8)
    (d : fictionet_interface_datagrams.Datagram (Slice U8)) : Prop where
  packet_eq : wire d.packet.val = (wire p.val).take (limit6 (wire p.val))
  link_eq : d.link = link
  len_ge_40 : 40 ≤ d.packet.length
  version_6 : byteAt (wire d.packet.val) 0 / 16 = 6
  accepted : Accepted6 (hostOf c e4 e6 g4 g6) (wire d.packet.val) pr'.val at_.val
  limit_le : limit6 (wire d.packet.val) ≤ U32.max
  /-- The carrier classified the same endpoints and link that it publishes. -/
  classified : d.endpoints.delivery d.link d.directed_broadcast = ok d.delivery
  /-- IPv6 transport delivery has no directed broadcast flag. -/
  no_directed_broadcast : d.directed_broadcast = false

/-- What `v6.transport` gives for a datagram to an upper layer: what goes up `u`,
and the transport reception `rec6` it stands for. -/
structure V6TransportPost (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (h : fictionet_proto_ip.ipv6.Packet) (pr : U8) (at_ : Usize)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (u : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)))
    (rec6 : FictionetSpec.Ip.Host.Received) : Prop where
  transport_ok : v6.transport h pr at_ link p = ok u
  recv : Recv6 (hostOf c e4 e6 g4 g6) (wire p.val) (link != .Unicast) (.transport pr.val rec6)
  read_up : ReadUp6 u (.upward (.transport pr.val rec6))
  /-- The datagram that goes up is the packet up to its limit, as accepted. -/
  delivered : (∀ pr' d, u = .Upward (.Transport pr' d) → TransportDelivered c e4 e6 g4 g6 at_ link p pr' d)

theorem v6_transport_spec (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (hok : ConfigOk c e4 e6 g4 g6)
    (h : fictionet_proto_ip.ipv6.Packet) (pr : U8) (at_ : Usize)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h40 : 40 ≤ p.length) (hv6 : v6Version (wire p.val) = 6)
    (h40_at : 40 ≤ at_.val) (hle : at_.val ≤ h.end.val) (hend_le : h.end.val ≤ p.length)
    (hend32 : h.end.val ≤ U32.max)
    (hlim : h.end.val = limit6 (wire p.val))
    (hsrc : h.source.val = v6Src (wire p.val)) (hdst : h.destination.val = v6Dst (wire p.val))
    (hno_mj : ¬ (v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop ∧
      v6ValidJumboField (wire p.val) = none))
    (hcw_ok : (ipv6Walk Ipv6Walk.C (wire p.val)).result = .ok (.upper pr.val at_.val))
    (haddr : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val))
    (hacc : Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) pr.val at_.val)
    (hne58 : pr.val ≠ 58) :
    ∃ u rec6, V6TransportPost c e4 e6 g4 g6 h pr at_ link p u rec6 := by
  have hfitp : limit6 (wire p.val) ≤ (wire p.val).length := by rw [← hlim, wire_length]; exact hend_le
  have hcu_at := chainUpperAt_of_walkChain_upper (v6PacketPayloadLength (wire p.val))
    (v6PayloadLength (wire p.val)) (v6Payload (wire p.val)) (v6NextHeader (wire p.val)) 6 40 true
    pr.val at_.val (by unfold ipv6Walk at hcw_ok; rw [v6_if_f hno_mj] at hcw_ok; exact hcw_ok)
  have hne5051 : pr.val ≠ 50 ∧ pr.val ≠ 51 := by
    have hne : ∀ (l : Bytes) (nh pos : Nat), chainUpperAt nh pos l = some (pr.val, at_.val) → pr.val ≠ 50 ∧ pr.val ≠ 51 := by
      intro l
      refine v6_bytes_strong_rec (P := fun l => ∀ nh pos, chainUpperAt nh pos l = some (pr.val, at_.val) → pr.val ≠ 50 ∧ pr.val ≠ 51) (fun l ih => ?_) l
      intro nh pos h1
      rw [chainUpperAt_step] at h1
      by_cases c1 : nh = nhNoNext ∨ nh = 50; · rw [v6_if_t c1] at h1; cases h1
      rw [v6_if_f c1] at h1
      by_cases c2 : nh = nhHopByHop ∨ nh = nhRouting ∨ nh = nhDestination ∨ nh = nhFragment ∨ nh = nhAuth
      · rw [v6_if_t c2] at h1
        by_cases hl2 : l.length < 2; · rw [v6_if_t hl2] at h1; cases h1
        rw [v6_if_f hl2] at h1
        by_cases hf : nh = nhFragment ∧ be16 l 2 / 8 ≠ 0; · rw [v6_if_t hf] at h1; cases h1
        rw [v6_if_f hf] at h1
        by_cases ha : nh = nhAuth ∧ (extSize nh (byteAt l 1) < 12 ∨ extSize nh (byteAt l 1) % 8 ≠ 0); · rw [v6_if_t ha] at h1; cases h1
        rw [v6_if_f ha] at h1
        by_cases hfit : extSize nh (byteAt l 1) ≤ l.length
        · rw [v6_dif_t hfit] at h1
          have hpos : 0 < extSize nh (byteAt l 1) := by unfold extSize; split_ifs <;> omega
          exact ih (l.drop (extSize nh (byteAt l 1))) (by simp [List.length_drop]; omega) _ _ h1
        · rw [v6_dif_f hfit] at h1; cases h1
      · rw [v6_if_f c2] at h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, _⟩ := h1; unfold nhAuth at c2; omega
    exact hne _ _ _ hcu_at
  obtain ⟨bmc, hmc_ok, hmc_v⟩ := ok_of_spec (multicast_spec h.destination)
  obtain ⟨pkt, hpkt_ok, hpkt_v, _⟩ :=
    ok_of_spec (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := h.end } p hend_le)
  dsimp only at hpkt_v
  let up (traffic : U8) (delivery : fictionet_interface_datagrams.DatagramDelivery)
      (source : fictionet_interface_datagrams.DatagramSource) : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)) :=
    .Upward (.Transport pr
      { packet := pkt
        endpoints := .V6 h.source h.destination
        traffic_class := traffic
        delivery := delivery
        source_class := source
        start := UScalar.cast .U32 at_
        «end» := UScalar.cast .U32 h.end
        specific := .Destination
        link := link
        reply_allowed := ((!multicast6 (natBytes 16 h.destination.val)) && !(link != .Unicast)) && (h.source != 0#u128)
        directed_broadcast := false
        source_directed_broadcast := false
        from_outside := true
        source_anycast := false })
  have hpkt_len : 40 ≤ pkt.length := by
    unfold Slice.length
    rw [hpkt_v]
    simp only [List.slice, List.drop_zero, Nat.sub_zero, List.length_take, Nat.min_eq_left hend_le]
    omega
  have hdelivery : (fictionet_interface_datagrams.DatagramEndpoints.V6 h.source h.destination).delivery link false
      ⦃ _ => True ⦄ := by
    unfold fictionet_interface_datagrams.DatagramEndpoints.delivery
    cases link
    · step
      split <;> simp [WP.spec_ok]
    · simp [WP.spec_ok]
    · simp [WP.spec_ok]
  have hsource : (fictionet_interface_datagrams.DatagramEndpoints.V6 h.source h.destination).source_class false false
      ⦃ _ => True ⦄ := by
    unfold fictionet_interface_datagrams.DatagramEndpoints.source_class
    simp only [Bool.false_eq_true, ↓reduceIte]
    step
    split
    · simp [WP.spec_ok]
    · split <;> simp [WP.spec_ok]
  have htr : v6.transport h pr at_ link p ⦃ u => ∃ traffic delivery source, u = up traffic delivery source ⦄ := by
    unfold v6.transport
    rw [hmc_ok, bind_ok, hmc_v]
    cases link <;> simp only [bind_ok]
    all_goals
      apply WP.spec_bind (show core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice U8) p { «end» := h.end } ⦃ bytes => bytes = pkt ⦄ from by
        change core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := h.end } p ⦃ bytes => bytes = pkt ⦄
        rw [hpkt_ok, WP.spec_ok])
      intro bytes onlyPacket
      subst bytes
      step with Slice.index_usize_spec pkt 0#usize (by scalar_tac)
      simp only [lift, bind_ok]
      step as ⟨high, _, _⟩
      step with Slice.index_usize_spec pkt 1#usize (by scalar_tac)
      step as ⟨low, _, _⟩
      step with hdelivery as ⟨delivery⟩
      step with hsource as ⟨source⟩
      exact ⟨high ||| low, delivery, source, by simp [up]⟩
  obtain ⟨u, htr_ok, traffic, delivery, source, hu⟩ := ok_of_spec htr
  subst u
  let u := up traffic delivery source
  let ifaces : List (List UInt8) := e6.map (fun e => natBytes 16 e.address.val)
  have hifaces : InterfaceAddresses (hostOf c e4 e6 g4 g6) true ifaces := by
    intro a; simp only [ifaces, ↓reduceIte, hostOf_own6, List.mem_map, List.any_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨e, he, rfl⟩; exact ⟨e, he, rfl⟩
    · rintro ⟨e, he, rfl⟩; exact ⟨e, he, rfl⟩
  let rec6 := received6 (hostOf c e4 e6 g4 g6) (wire p.val) at_.val (link != .Unicast)
    (some (destination6 (wire p.val))) ifaces
  have hup6 : (hostOf c e4 e6 g4 g6).upper6 pr.val = true := by
    simp [hostOf, RfcFormIpReading.ipHostOf, hne58, hne5051.1, hne5051.2]
  have hrecv6 : Recv6 (hostOf c e4 e6 g4 g6) (wire p.val) (link != .Unicast) (.transport pr.val rec6) :=
    Recv6TransportFields.spec (position := at_.val)
      { accepted := hacc, not_icmp := hne58, not_esp := hne5051.1, not_ah := hne5051.2, upper := hup6,
        delivered := ⟨some (destination6 (wire p.val)), ifaces,
          { spec_dest := rfl, interfaces_ok := hifaces, received_eq := rfl }⟩ }
  have hpkt_w : wire pkt.val = (wire p.val).take (limit6 (wire p.val)) := by
    rw [hpkt_v, hlim]; unfold List.slice; rw [List.drop_zero, Nat.sub_zero, wire_take]
  have h40_lim : 40 ≤ limit6 (wire p.val) := by unfold limit6; omega
  have hcast_at : (UScalar.cast .U32 at_ : U32).val = at_.val := by
    rw [UScalar.cast_val_eq]
    have hlt : at_.val < 2 ^ UScalarTy.U32.numBits := by
      have : U32.max < 2 ^ UScalarTy.U32.numBits := by simp [U32.max, U32.numBits]
      omega
    exact Nat.mod_eq_of_lt hlt
  have hcast_end : (UScalar.cast .U32 h.end : U32).val = limit6 (wire p.val) := by
    rw [UScalar.cast_val_eq, hlim]
    have hlt : limit6 (wire p.val) < 2 ^ UScalarTy.U32.numBits := by
      have : U32.max < 2 ^ UScalarTy.U32.numBits := by simp [U32.max, U32.numBits]
      omega
    exact Nat.mod_eq_of_lt hlt
  have hread : ReadUp6 u (.upward (.transport pr.val rec6)) := by
    refine ⟨rfl, ReadDatagram6Fields.spec
      { source_eq := ?_, destination_eq := ?_, specific_eq := ?_, bytes_eq := ?_, options_eq := ?_,
        tos_eq := ?_, reply_allowed_eq := ?_, directed_broadcast_eq := rfl, link_eq := ?_,
        source_directed_broadcast_eq := rfl, from_outside_eq := rfl, source_anycast_eq := rfl
        no_directed_broadcast := rfl
        classified := (transport_delivery_class h pr at_ link p pr _ htr_ok).1
        wire := ?wireFact }⟩
    case wireFact =>
      have len40 : 40 ≤ (wire p.val).length := by rw [wire_length]; exact h40
      have lim40 : 40 ≤ limit6 (wire p.val) := by unfold limit6; omega
      unfold RfcFormIpReading.ipDatagramWire
      simp only [IpLayerWireFacts.ipWire_eq]
      refine ⟨⟨?_, ?_, ?_, IpLayer.datagram6_traffic_class_wire h pr at_ link p pr _ htr_ok⟩,
        (transport_delivery_class h pr at_ link p pr _ htr_ok).1,
        transport_source_class h pr at_ link p pr _ htr_ok, nofun⟩
      · rw [hpkt_w, IpLayerWireFacts.byteAt_take _ _ _ (by omega)]
        exact hv6
      · rw [hpkt_w]
        unfold source6
        rw [IpLayerWireFacts.slice_take _ _ _ _ (by omega)]
        exact IpLayerWireFacts.source6_natBytes _ len40 h.source hsrc
      · rw [hpkt_w]
        unfold destination6
        rw [IpLayerWireFacts.slice_take _ _ _ _ (by omega)]
        exact IpLayerWireFacts.destination6_natBytes _ len40 h.destination hdst
    · unfold rec6 received6; dsimp only; rw [hpkt_w]; unfold source6 slice; rw [List.drop_take, List.take_take]
      simp [show min 16 (limit6 (wire p.val) - 8) = 16 by omega]
    · unfold rec6 received6; dsimp only; rw [hpkt_w]; unfold destination6 slice; rw [List.drop_take, List.take_take]
      simp [show min 16 (limit6 (wire p.val) - 24) = 16 by omega]
    · unfold rec6 received6; dsimp only; rw [hpkt_w]; unfold IpLayerV4.specOf destination6 slice
      rw [List.drop_take, List.take_take]; simp [show min 16 (limit6 (wire p.val) - 24) = 16 by omega]
    · unfold rec6 received6; dsimp only; rw [hpkt_w, hcast_at, hcast_end]; unfold slice
      rw [List.drop_take, List.take_take, Nat.min_self]
    · unfold rec6 received6; dsimp only; rw [hpkt_w, hcast_at]; unfold extensionHeaders6 slice
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    · unfold rec6 received6; dsimp only; rw [hpkt_w]; unfold trafficClass6 byteAt
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)]
    · unfold rec6 received6 mayReport6; dsimp only
      have herr_lim : errorLimit6 (wire p.val) (limit6 (wire p.val)) = limit6 (wire p.val) := by
        unfold errorLimit6
        have hneg : ¬ (v6PayloadLength (wire p.val) = 0 ∧ byteAt (wire p.val) 6 = 0 ∧ validJumbo6 (wire p.val) = none) :=
          fun ⟨a, b, c⟩ => hno_mj ⟨a, b, Option.map_eq_none_iff.mp c⟩
        rw [v6_if_f hneg]
      have hncar_i : icmpErrorPacket (hostOf c e4 e6 g4 g6) (wire p.val) (errorLimit6 (wire p.val) (limit6 (wire p.val))) = false := by
        rw [herr_lim]; unfold icmpErrorPacket
        have htk_len : ((wire p.val).take (limit6 (wire p.val))).length = limit6 (wire p.val) := by
          rw [List.length_take]; exact Nat.min_eq_left hfitp
        have hqu := Ipv6Carries.quotedUpperBy_eq_chainUpperBy true ((wire p.val).take (limit6 (wire p.val))) (limit6 (wire p.val))
          (byteAt (wire p.val) 6) 40 (by omega) (by omega)
        have hdrop_eq : ((wire p.val).take (limit6 (wire p.val))).drop 40 = v6Payload (wire p.val) := by
          unfold v6Payload slice limit6 payloadLength6; rw [List.drop_take]; congr 1; omega
        rw [hdrop_eq] at hqu
        have hcu_true := chainUpperBy_of_walkChain_upper true (v6PacketPayloadLength (wire p.val)) (v6PayloadLength (wire p.val)) (v6Payload (wire p.val)) (v6NextHeader (wire p.val)) 6 40 true pr.val at_.val (by unfold ipv6Walk at hcw_ok; rw [v6_if_f hno_mj] at hcw_ok; exact hcw_ok)
        rw [hqu, show byteAt (wire p.val) 6 = v6NextHeader (wire p.val) from rfl, hcu_true]
        simp [hne58]
      have h40w : 40 ≤ (wire p.val).length := by simpa [wire_length] using h40
      rw [hncar_i, destination6_eq (wire p.val) h40w, source6_eq (wire p.val) h40w, ← hdst, ← hsrc]
      have hns0 : unspecified6 (natBytes 16 h.source.val) = decide (h.source = 0#u128) := by
        rw [unspecified6_natBytes _ (u128_lt _)]
        by_cases hz : h.source = 0#u128
        · rw [hz]; rfl
        · have hnz : h.source.val ≠ 0 := fun e => hz (UScalar.eq_of_val_eq e); simp [hz, hnz]
      have hsrc_ok := (addressed6_iff c e4 e6 g4 g6 hok (wire p.val)).mp haddr |>.1
      rw [source6_eq _ h40w, ← hsrc] at hsrc_ok
      have hns_mc : multicast6 (natBytes 16 h.source.val) = false := hsrc_ok.1
      have hns_lb : loopback6 (natBytes 16 h.source.val) = false := hsrc_ok.2
      have hdst_sc0 : (multicast6 (natBytes 16 h.destination.val) &&
          (byteAt (natBytes 16 h.destination.val) 1 % 16 == 0)) = false := by
        obtain ⟨_, hsc0, _⟩ := addressed6_dst_props c e4 e6 g4 g6 hok (wire p.val) h40w haddr
        rw [← hdst] at hsc0
        rw [multicast6_natBytes _ (u128_lt _), byte1_natBytes16 _ (u128_lt _), Bool.and_eq_false_iff]
        by_cases hm : h.destination.val / 2 ^ 120 = 255
        · right; simp only [beq_eq_false_iff_ne]; intro h0
          exact hsc0 ⟨by unfold v6IsMulticast; rw [hm]; rfl, by unfold v6MulticastScope; omega⟩
        · left; exact decide_eq_false hm
      have hbv0 : (h.source != 0#u128) = !decide (h.source = 0#u128) := by
        by_cases h0 : h.source = 0#u128
        · simp [h0, bne, BEq.beq]
        · simp only [h0, decide_false, Bool.not_false, bne, BEq.beq, Bool.not_eq_true', decide_eq_false_iff_not]
          exact fun e => h0 (UScalar.eq_of_val_eq (by rw [← UScalar.bv_toNat, e]; rfl))
      simp only [hostOf, RfcFormIpReading.ipHostOf, hns0, hns_lb, hns_mc, hdst_sc0, hbv0,
        Bool.false_or, Bool.not_false, Bool.and_true, Bool.true_and]
    · rfl
  refine ⟨u, rec6,
    { transport_ok := htr_ok
      recv := hrecv6
      read_up := hread
      delivered := ?_ }⟩
  intro pr' d heq
  change up traffic delivery source = .Upward (.Transport pr' d) at heq
  simp only [up, fictionet_interface_datagrams.Up.Upward.injEq,
    fictionet_interface_datagrams.Upward.Transport.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  set w := wire p.val
  set w' := w.take (limit6 w)
  have hw'_len : w'.length = limit6 w := by rw [List.length_take, Nat.min_eq_left hfitp]
  have hw'_b : ∀ i < limit6 w, byteAt w' i = byteAt w i := fun i hi => by
    unfold w' byteAt; rw [List.getElem?_take_of_lt hi]
  have hw'_v6 : v6Version w' = 6 := by unfold v6Version; rw [hw'_b 0 (by omega)]; exact hv6
  have hw'_pl : v6PayloadLength w' = v6PayloadLength w := by
    unfold v6PayloadLength be16 beNat
    simp [List.range_succ, hw'_b 4 (by omega), hw'_b 5 (by omega)]
  have hw'_nh : v6NextHeader w' = v6NextHeader w := hw'_b 6 (by omega)
  have hw'_src : source6 w' = source6 w := by
    unfold w' source6 slice; rw [List.drop_take, List.take_take]
    simp [show min 16 (limit6 w - 8) = 16 by omega]
  have hw'_dst : destination6 w' = destination6 w := by
    unfold w' destination6 slice; rw [List.drop_take, List.take_take]
    simp [show min 16 (limit6 w - 24) = 16 by omega]
  have hw'_no_mj_ppl :
      ¬ (v6PayloadLength w' = 0 ∧ v6NextHeader w' = nhHopByHop ∧ v6ValidJumboField w' = none) ∧
      v6PacketPayloadLength w' = v6PacketPayloadLength w := by
    by_cases hpl0 : v6PayloadLength w = 0
    · by_cases hnh0 : v6NextHeader w = nhHopByHop
      · cases hvj : v6ValidJumboField w with
        | none => exact False.elim (hno_mj ⟨hpl0, hnh0, hvj⟩)
        | some j =>
          have hj_gt : 65535 < j.2 := by
            unfold v6ValidJumboField at hvj
            cases h1 : v6JumboField w with
            | none => rw [h1] at hvj; simp at hvj
            | some j0 =>
              rw [h1] at hvj; simp only [Option.filter] at hvj
              split at hvj
              · rename_i hg; simp only [Option.some.injEq] at hvj; subst hvj; exact of_decide_eq_true hg
              · simp at hvj
          have hlim_big : 65576 ≤ limit6 w := by
            unfold limit6 payloadLength6 v6PacketPayloadLength; rw [hpl0, hvj]; simp; omega
          have hb41_lt : byteAt w 41 < 256 := by
            unfold byteAt; cases w[41]? with | none => decide | some b => exact b.toNat_lt
          have hb41_eq : byteAt w' 41 = byteAt w 41 := hw'_b 41 (by omega)
          have hsl_eq : slice w' 42 (6 + 8 * byteAt w 41) = slice w 42 (6 + 8 * byteAt w 41) := by
            unfold w' slice; rw [List.drop_take, List.take_take]
            rw [Nat.min_eq_left (by omega)]
          have hjf_eq : v6JumboField w' = v6JumboField w := by
            unfold v6JumboField
            rw [hw'_nh, hnh0, hw'_len, hb41_eq, hsl_eq]
            have h1 : 48 + 8 * byteAt w 41 ≤ limit6 w := by omega
            have h2 : 48 + 8 * byteAt w 41 ≤ w.length := by omega
            simp only [h1, h2]
          have hvj' : v6ValidJumboField w' = some j := by
            unfold v6ValidJumboField; rw [hjf_eq]; exact hvj
          refine ⟨(by rw [hvj']; intro ⟨_, _, hc⟩; cases hc), ?_⟩
          unfold v6PacketPayloadLength; rw [hw'_pl, hpl0, hvj', hvj]
      · have hvj_n : v6ValidJumboField w = none := by
          unfold v6ValidJumboField v6JumboField; rw [v6_if_f (fun h => hnh0 h.1)]; rfl
        have hvj'_n : v6ValidJumboField w' = none := by
          unfold v6ValidJumboField v6JumboField; rw [hw'_nh, v6_if_f (fun h => hnh0 h.1)]; rfl
        refine ⟨(by rw [hw'_nh]; intro ⟨_, h, _⟩; exact hnh0 h), ?_⟩
        unfold v6PacketPayloadLength; rw [hw'_pl, hpl0, hvj_n, hvj'_n]
    · refine ⟨(by rw [hw'_pl]; intro ⟨h, _, _⟩; exact hpl0 h), ?_⟩
      unfold v6PacketPayloadLength; rw [hw'_pl, v6_if_f hpl0, v6_if_f hpl0]
  have hlim_w' : limit6 w' = limit6 w := by
    unfold limit6 payloadLength6; rw [hw'_no_mj_ppl.2]
  have hfit_w' : limit6 w' ≤ w'.length := by rw [hlim_w', hw'_len]
  have hpay_w' : v6Payload w' = v6Payload w := by
    unfold v6Payload slice; rw [hw'_no_mj_ppl.2]
    change ((w.take (limit6 w)).drop 40).take (v6PacketPayloadLength w) = (w.drop 40).take (v6PacketPayloadLength w)
    rw [List.drop_take, List.take_take]
    unfold limit6 payloadLength6; simp
  have hcw_w' : (ipv6Walk Ipv6Walk.C w').result = .ok (.upper pr.val at_.val) := by
    unfold ipv6Walk at hcw_ok ⊢
    rw [v6_if_f hw'_no_mj_ppl.1, hw'_no_mj_ppl.2, hw'_nh, hpay_w', hw'_pl]
    rw [v6_if_f hno_mj] at hcw_ok
    exact hcw_ok
  have hlim_w'_none : walkChainOptionLimit Ipv6Walk.C 8 (payloadLength6 w') (byteAt w' 6) 6 true 40
      (Ipv6Walk.seg w' 40 (limit6 w')) (v6PayloadLength w') = none := by
    have hseg_w' : Ipv6Walk.seg w' 40 (limit6 w') = Ipv6Walk.seg w 40 (limit6 w) := by
      have h1 : v6Payload w' = Ipv6Walk.seg w' 40 (limit6 w') := by unfold v6Payload; rw [Ipv6Walk.slice_seg]; rfl
      have h2 : v6Payload w = Ipv6Walk.seg w 40 (limit6 w) := by unfold v6Payload; rw [Ipv6Walk.slice_seg]; rfl
      rw [← h1, ← h2, hpay_w']
    have hpl_w' : payloadLength6 w' = payloadLength6 w := hw'_no_mj_ppl.2
    rw [hpl_w', show byteAt w' 6 = byteAt w 6 from hw'_nh, hseg_w', hw'_pl]
    cases hlim_w : walkChainOptionLimit Ipv6Walk.C 8 (payloadLength6 w) (byteAt w 6) 6 true 40
        (Ipv6Walk.seg w 40 (limit6 w)) (v6PayloadLength w) with
    | none => rfl
    | some q =>
      exfalso
      refine walk_not_reached_of_walkChainOptionLimit c e4 e6 g4 g6 w hfitp hno_mj
        (limit6 w + 1) (byteAt w 6) 6 40 true q (le_refl _) (by unfold limit6; omega)
        (by unfold limit6; omega) (fun _ => ⟨rfl, rfl⟩) hlim_w ?_
      rw [show walk _ _ _ _ _ _ _ _ _ = Walk.upper pr.val at_.val from hacc.2.2]; trivial
  have hacc_w' : Accepted6 (hostOf c e4 e6 g4 g6) w' pr.val at_.val := by
    refine ⟨⟨by omega, hw'_v6, hfit_w'⟩, ?_, ?_⟩
    · unfold Addressed6 at haddr ⊢; rw [hw'_src, hw'_dst]; exact haddr
    · exact (walkChain_to_walkFrom_of_limit c e4 e6 g4 g6 w' hfit_w' hw'_no_mj_ppl.1 hlim_w'_none).upper pr.val at_.val hcw_w'
  exact
    { packet_eq := hpkt_w, link_eq := rfl,
      len_ge_40 := by show 40 ≤ pkt.val.length; rw [← wire_length, hpkt_w, hw'_len]; exact h40_lim,
      version_6 := by rw [hpkt_w]; exact hw'_v6, accepted := by rw [hpkt_w]; exact hacc_w',
      limit_le := by rw [hpkt_w, hlim_w', ← hlim]; exact hend32
      classified := (transport_delivery_class h pr at_ link p pr _ htr_ok).1
      no_directed_broadcast := rfl }

end IpLayerV6
