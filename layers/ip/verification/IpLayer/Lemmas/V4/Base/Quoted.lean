import IpLayer.Lemmas.SpecFields.Coherent
import IpLayer.Lemmas.SpecFields.WireFacts
import IpLayer.Lemmas.SpecFields.QuotedCarrier
import DatagramsInterface.Effect.ErroredMessage
import IpLayer.Lemmas.V4.Base.V4Send
import IpLayer.Lemmas.SpecFields.Read4
import IpLayer.Lemmas.SpecFields.Accept4
import IpLayer.Lemmas.V4.Base.Icmp4Meaning

/-! # IP layer proofs: V4 Base

This file: `acquired_spec`, `unaddressed4_arrive_spec`, `datagram_spec`, `QuotedUp`, `quoted_spec`. -/

open Aeneas Aeneas.Std Result IpLayerQuotedCarrier
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- What `v4.acquired` does with a datagram taken while acquiring an address: its run, the
receive event `u` it refines, and its arrival `a`. -/
structure AcquiredPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (acquiring : Bool) (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (u : FictionetSpec.Ip.Host.Upward) : Prop where
  run : v4.acquired mem host link p = ok a
  recv : Recv4WithAcquiring (hostOf c e4 e6 g4 g6) acquiring (wire p.val) (castOf link) u true
  outcome : (a = .Done ∧ u = .none) ∨
        ∃ up, a = .Up up ∧ ReadUp4 up (.upward u) ∧
          ∀ pr dg, up = .Upward (.Transport pr dg) →
            0 < dg.packet.length ∧ byteAt (wire dg.packet.val) 0 / 16 = 4

/-- An unaddressed IPv4 datagram reaches only the acquisition receiver. The
fallback leaves the host untouched and reports the formal receive result. -/
theorem acquired_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (h : fictionet_proto_ip.ipv4.Header)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (addresses : Slice Cidr4)
    (read : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok addresses)
    (fits : host.v4_len.val ≤ addresses.length)
    (list : addresses.val.take host.v4_len.val = e4)
    (loopback : host.config.loopback = c.loopback)
    (acquiring : Bool)
    (mode : acquiring = (match host.acquiring4 with | .No => false | .OnLink => true))
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (taken : v4.taken_ingress p = ok (some h))
    (ordinary : ¬ Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link)) :
    ∃ a u, AcquiredPost mem host c e4 e6 g4 g6 acquiring link p a u := by
  obtain ⟨r, run, valid⟩ := ok_of_spec (taken_ingress_spec p)
  rw [taken, Result.ok.injEq] at run
  subst r
  have header := valid.left
  have hw := header.well_formed
  have clean := header.clean
  obtain ⟨d, meaning, _⟩ := header.meaning
  have headerLen := header.header_len_eq
  have totalLen := header.total_len_eq
  have mf := header.more_fragments_eq
  have fo := header.fragment_offset_eq
  have pr := header.protocol_eq
  have src := header.source_eq
  have dst := header.destination_eq
  let w := wire p.val
  let cfg := hostOf c e4 e6 g4 g6
  change WellFormed4 w at hw
  change h.total_len.val = v4TotalLength w at totalLen
  have accept := acquired4_accepted mem host h c e4 e6 g4 g6 addresses read fits list loopback acquiring
    mode link w hw clean d meaning ordinary src dst pr mf fo
  have ordinaryDrop : Recv4 cfg w (castOf link) .none true := fun a => ordinary a.1.fields.addressed
  obtain ⟨yes, ran, accepted⟩ := ok_of_spec accept
  cases yes with
  | false =>
    refine ⟨.Done, .none, {
      run := ?_, recv := ⟨ordinaryDrop, fun accepts => ?_⟩,
      outcome := Or.inl ⟨rfl, rfl⟩ }⟩
    · simp [v4.acquired, taken, ran, bind_ok]
    · exact Bool.false_ne_true (accepted.mpr accepts.1)
  | true =>
    have takes := accepted.mp rfl
    have gate := acquired4_gate_open mem host h link addresses read fits ran
    have udp := gate.udp
    have validDest := gate.dst_not_zero
    have scanClear := gate.allowed_prefixes
    rw [list] at scanClear
    simp only [List.any_eq_false, acquisitionRejects4_true] at scanClear
    have slen : 20 ≤ w.length := hw.fields.len_ge_20
    have hdlen : (destination4 w).length = 4 := by simp [destination4, slice]; omega
    have hslen : (source4 w).length = 4 := by simp [source4, slice]; omega
    have hdBits : addr4 (destination4 w) = h.destination.bv := addr4_from_header w 16 h.destination dst
    have hsBits : addr4 (source4 w) = h.source.bv := addr4_from_header w 12 h.source src
    have dstB : cfg.broadcast4 (destination4 w) = false := by
      apply Bool.eq_false_iff.mpr
      change ¬ (hostOf c e4 e6 g4 g6).broadcast4 (destination4 w) = true
      rw [← natBytes_addr4 _ hdlen, hdBits, UScalar.bv_toNat, broadcast4_hostOf_iff]
      rintro ⟨e, isMember, short, hit⟩
      exact scanClear e isMember (Or.inr ⟨short, hit⟩)
    have srcB : cfg.broadcast4 (source4 w) = false := by
      apply Bool.eq_false_iff.mpr
      change ¬ (hostOf c e4 e6 g4 g6).broadcast4 (source4 w) = true
      rw [← natBytes_addr4 _ hslen, hsBits, UScalar.bv_toNat, broadcast4_hostOf_iff]
      rintro ⟨e, isMember, short, hit⟩
      exact scanClear e isMember (Or.inl (Or.inl ⟨short, hit⟩))
    have notZero : zero4 (destination4 w) = false := by
      apply Bool.eq_false_iff.mpr
      intro zero
      change (destination4 w == [0, 0, 0, 0]) = true at zero
      have zeroBits : h.destination.bv = 0 := by
        rw [← hdBits, beq_iff_eq.mp zero]
        decide
      apply validDest
      have value := congrArg BitVec.toNat zeroBits
      rw [UScalar.bv_toNat] at value
      rw [value]
      decide
    obtain ⟨pkt, pktRun, pktVal, pktLen⟩ := ok_of_spec (show
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) p
          { «end» := h.total_len } ⦃ sl => sl.val = p.val.slice 0 h.total_len.val ∧ sl.length = h.total_len.val ⦄ by
      step as ⟨sl, hsl, hsll⟩
      · change h.total_len.val ≤ p.length
        rw [totalLen]
        exact hw.fields.total_le_len.trans (wire_length p.val).le
      · exact ⟨hsl, hsll⟩)
    have pktWire : wire pkt.val = datagram4 w := by
      rw [pktVal, totalLen]; unfold datagram4; simp [List.slice, w, wire_take]
    let interfaces := e4.map (fun e => natBytes 4 e.address.val)
    have ifaceOk : InterfaceAddresses cfg false interfaces := by
      intro a
      simp only [Bool.false_eq_true, ↓reduceIte, cfg, interfaces, hostOf_local4,
        List.any_eq_true, List.mem_map, beq_iff_eq]
      exact ⟨fun ⟨e, he, ha⟩ => ⟨e, he, ha.symm⟩, fun ⟨e, he, ha⟩ => ⟨e, he, ha.symm⟩⟩
    obtain ⟨dg, dgRun, dgPkt, dgRead⟩ := datagram_acquiring_readback mem host cfg h link pkt w
      interfaces hw pktWire headerLen totalLen src dst header.tos_eq gate.unicast gate.src_unicast
      gate.dst_unicast (by simp [dstB, notZero]) srcB
    have upper : cfg.upper4 17 = true := rfl
    let received := { received4 cfg w (castOf link) none interfaces with replyAllowed := false }
    refine ⟨.Up (.Upward (.Transport h.protocol dg)), .transport 17 received, {
      run := ?_,
      recv := Recv4AcquisitionFields.spec {
        acquisition := ⟨takes, upper⟩, protocol_udp := rfl, interfaces := interfaces,
        interface_addresses := ifaceOk, received := rfl },
      outcome := Or.inr ⟨_, rfl, ⟨udp, dgRead⟩, ?_⟩ }⟩
    · unfold v4.acquired
      simp only [taken, bind_ok, ran, ↓reduceIte]
      rw [pktRun, bind_ok, dgRun, bind_ok]
    · intro proto dat eq
      injection eq with eq
      injection eq with _ eq
      subst dat
      have minLen : 20 ≤ v4TotalLength w := by have := hw.fields.ihl_ge_5; have := hw.fields.header_le_total; omega
      rw [dgPkt]
      refine ⟨by omega, ?_⟩
      rw [pktWire]
      unfold datagram4 byteAt
      rw [List.getElem?_take_of_lt (by omega)]
      exact hw.fields.version_4

/-- What `v4.arrive` does with a datagram addressed to no one here: its run, the step of the
whole host it refines (receiving `u`), and its arrival `a`. -/
structure UnaddressedArrivePost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (now : U64) (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (u : FictionetSpec.Ip.Host.Upward) : Prop where
  run : v4.arrive mem s now link p = ok (a, s)
  step : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
        (.recv4 (wire p.val) (castOf link) u) q
  outcome : (a = .Done ∧ u = .none) ∨
        ∃ up, a = .Up up ∧ ReadUp4 up (.upward u) ∧
          ∀ pr dg, up = .Upward (.Transport pr dg) →
            0 < dg.packet.length ∧ byteAt (wire dg.packet.val) 0 / 16 = 4

/-- IPv4 arrival leaves the state in place on the acquisition fallback and
logs its ordinary receive event. -/
theorem unaddressed4_arrive_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (h : fictionet_proto_ip.ipv4.Header)
    (q : Whole.State)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (addresses : Slice Cidr4)
    (read : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref s.host.v4 = ok addresses)
    (fits : s.host.v4_len.val ≤ addresses.length)
    (list : addresses.val.take s.host.v4_len.val = e4)
    (loopback : s.host.config.loopback = c.loopback)
    (mode : q.acquiring4 = (match s.host.acquiring4 with | .No => false | .OnLink => true))
    (now : U64) (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (taken : v4.taken_ingress p = ok (some h))
    (addressed : v4.Host.addressed4 mem s.host h.source h.destination link = ok .Not)
    (ordinary : ¬ Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link)) :
    ∃ a u, UnaddressedArrivePost mem s q c e4 e6 g4 g6 now link p a u := by
  let cfg := hostOf c e4 e6 g4 g6
  let w := wire p.val
  have receiveStep (u : FictionetSpec.Ip.Host.Upward)
      (recv : Recv4WithAcquiring cfg q.acquiring4 w (castOf link) u true) :
      Whole.Step cfg ipChoices q (.recv4 w (castOf link) u) q :=
    ⟨Or.inl ⟨taken_source_route_allowed taken, recv,
      fun icmp => ordinary icmp.right.fields.addressed,
      fun frag => absurd frag.right.right.left ordinary⟩, rfl⟩
  cases flag : s.host.acquiring4 with
  | No =>
    have modeOff : q.acquiring4 = false := by simpa only [flag] using mode
    have recv : Recv4WithAcquiring cfg q.acquiring4 w (castOf link) .none true := by
      rw [modeOff, recv4WithAcquiring_disabled]
      exact fun regular => ordinary regular.1.fields.addressed
    refine ⟨.Done, .none, { run := ?_, step := receiveStep .none recv, outcome := Or.inl ⟨rfl, rfl⟩ }⟩
    have unchanged : { s.host with acquiring4 := .No } = s.host := by rw [← flag]
    unfold v4.arrive
    simp only [taken, addressed, flag, bind_ok, ↓reduceIte]
    change ok (fictionet_core.layer.Arrival.Done, { s with host := { s.host with acquiring4 := .No } }) = _
    rw [unchanged]
  | OnLink =>
    obtain ⟨a, u, acquired⟩ := acquired_spec mem s.host h c e4 e6 g4 g6
      addresses read fits list loopback q.acquiring4 mode link p taken ordinary
    have run := acquired.run
    refine ⟨a, u, { run := ?_, step := receiveStep u acquired.recv, outcome := acquired.outcome }⟩
    have unchanged : { s.host with acquiring4 := .OnLink } = s.host := by rw [← flag]
    unfold v4.arrive
    simp only [taken, addressed, flag, bind_ok, ↓reduceIte]
    change (v4.acquired mem { s.host with acquiring4 := .OnLink } link p >>= fun a' =>
      ok (a', { s with host := { s.host with acquiring4 := .OnLink } })) = _
    rw [unchanged, run, bind_tc_ok]

/-- How the datagram `dg` handed up reads: the `received4` record of `w` for some specific
destination and interface list. -/
structure Received4Read (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32)
    (g6 : List U128) (w : List UInt8) (link : fictionet_interface_packets.LinkCast)
    (dg : fictionet_interface_datagrams.Datagram (Slice U8)) (spec : Option (List UInt8))
    (interfaces : List (List UInt8)) : Prop where
  spec_dest : SpecDest (hostOf c e4 e6 g4 g6) false (destination4 w) spec
  interface_addresses : InterfaceAddresses (hostOf c e4 e6 g4 g6) false interfaces
  read : ReadDatagram4 dg (received4 (hostOf c e4 e6 g4 g6) w (castOf link) spec interfaces)

/-- What `v4.datagram` builds for a whole IPv4 datagram `w` handed up in `pkt`. -/
structure Datagram4Post
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (h : fictionet_proto_ip.ipv4.Header) (cast : v4.Cast4)
    (link : fictionet_interface_packets.LinkCast) (pkt : Slice U8) (w : List UInt8)
    (dg : fictionet_interface_datagrams.Datagram (Slice U8)) : Prop where
  run : v4.datagram mem host h cast link pkt = ok dg
  packet_eq : dg.packet = pkt
  link_eq : dg.link = link
  /-- IP's delivery class agrees with the classifier on the endpoint record. -/
  classified : dg.endpoints.delivery dg.link dg.directed_broadcast = ok dg.delivery
  received : ∃ spec interfaces, Received4Read c e4 e6 g4 g6 w link dg spec interfaces

theorem datagram_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (hok : ConfigOk c e4 e6 g4 g6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (s4 : Slice Cidr4)
    (hs4 : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok s4)
    (hs4le : host.v4_len.val ≤ s4.length) (hs4eq : s4.val.take host.v4_len.val = e4)
    (h : fictionet_proto_ip.ipv4.Header) (cast : v4.Cast4)
    (link : fictionet_interface_packets.LinkCast) (pkt : Slice U8)
    (w : List UInt8) (hw : WellFormed4 w) (hwh : Whole4 w) (hp1 : v4Protocol w ≠ 1)
    (hpkt : wire pkt.val = datagram4 w)
    (hhl : h.header_len.val = v4HeaderLen w) (htl : h.total_len.val = v4TotalLength w)
    (hsrc : h.source.val = v4Src w) (hdst : h.destination.val = v4Dst w)
    (htos : h.tos.val = v4Tos w)
    (hcast_ne : cast ≠ .Not) (hcast_acq : cast ≠ .Acquiring)
    (haddr : Addressed4 (hostOf c e4 e6 g4 g6) w (castOf link))
    (hours : cast = .Ours ↔ Addressed4 (hostOf c e4 e6 g4 g6) w (castOf link) ∧ IsLocal4 e4 h.destination ∧ link ≠ .Broadcast)
    (hbc : cast = .Broadcast ↔ Addressed4 (hostOf c e4 e6 g4 g6) w (castOf link) ∧ IsBcast4 e4 h.destination ∧ ¬ IsLocal4 e4 h.destination) :
    ∃ dg, Datagram4Post mem c e4 e6 g4 g6 host h cast link pkt w dg := by
  have hdir_nm : ∀ e ∈ e4, e.«prefix».val < 31 → (directed e).toNat ≠ 4294967295 :=
    fun e he hp => (hok.addrs4_ok e he).directed_ne_max hp
  have hgroup4_mc : ∀ d, IsGroup4 g4 d → d.val / 2 ^ 28 = 14 := by
    intro d hd; rcases hd with h1 | h2
    · omega
    · exact (hok.groups4_ok d h2).1
  have readback :=
    datagram4_readback_fields w hw h hhl htl
  have hsrc_w := readback.source_bytes
  have hdst_w := readback.destination_bytes
  have hpay_w := readback.payload
  have hopt_w := readback.options
  have htos_w := readback.tos
  have hhl_u32 := readback.header_len
  have htl_u32 := readback.total_len
  have htl_le : v4TotalLength w ≤ w.length := hw.fields.total_le_len
  have h20_le : 20 ≤ v4TotalLength w := by have := hw.fields.ihl_ge_5; have := hw.fields.header_le_total; omega
  have hhl_le : v4HeaderLen w ≤ v4TotalLength w := hw.fields.header_le_total
  have hdst_nb : destination4 w = natBytes 4 h.destination.val := by
    have h4 : (destination4 w).length = 4 := by simp [destination4, slice]; omega
    rw [← natBytes_addr4 (destination4 w) h4]; congr 1; simp only [addr4, BitVec.toNat_ofNat]
    have hbe : beNat (destination4 w) 0 4 = h.destination.val := by
      rw [hdst]; unfold destination4 v4Dst be32
      simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp [List.getElem?_take, List.getElem?_drop]
    rw [hbe, Nat.mod_eq_of_lt (u32_lt h.destination)]
  have multicast_prefix (multicast : cast = .Multicast) : h.destination.val / 2 ^ 28 = 14 := by
    have hd_dest := haddr.1
    rw [hdst_nb, destined4_hostOf_iff c e4 e6 g4 g6 hok] at hd_dest
    have hnl : ¬ IsLocal4 e4 h.destination := by
      intro hl; by_cases hlb : link = .Broadcast
      · have hlt := local4_facts c e4 e6 g4 g6 hok h.destination hl
        have := haddr.2.2 (by rw [hlb]; rfl)
        rw [hdst_nb, Bool.or_eq_true, broadcastTo4_hostOf_iff, multicast4_natBytes] at this
        rcases this with h1 | h2
        · exact hlt.1 h1
        · omega
      · exact v4.Cast4.noConfusion (multicast.symm.trans (hours.mpr ⟨haddr, hl, hlb⟩))
    have hnb : ¬ IsBcast4 e4 h.destination := by
      intro hb; exact v4.Cast4.noConfusion (multicast.symm.trans (hbc.mpr ⟨haddr, hb, hnl⟩))
    rcases hd_dest.2 with hl | hb | hm
    · exact absurd hl hnl
    · exact absurd hb hnb
    · exact hgroup4_mc h.destination hm
  obtain ⟨mr, hmr, hmr_eq⟩ : ∃ mr, v4.may_report4 h.source cast link = ok mr ∧
      mr = mayReport4 (hostOf c e4 e6 g4 g6) w (castOf link) := by
    unfold v4.may_report4
    obtain ⟨s24, hs24, hs24v⟩ := ok_of_spec (show h.source >>> 24#i32 ⦃ r => r.val = h.source.val / 2 ^ 24 ⦄ by
      step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
    have hsrc_nb : source4 w = natBytes 4 h.source.val := by
      have h4 : (source4 w).length = 4 := by simp [source4, slice]; omega
      rw [← natBytes_addr4 (source4 w) h4]; congr 1; simp only [addr4, BitVec.toNat_ofNat]
      have hbe : beNat (source4 w) 0 4 = h.source.val := by
        rw [hsrc]; unfold source4 v4Src be32
        simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        simp [List.getElem?_take, List.getElem?_drop]
      rw [hbe, Nat.mod_eq_of_lt (u32_lt h.source)]
    have hsh : singleHost4 (hostOf c e4 e6 g4 g6) (source4 w) = (s24 != 0#u32) := by
      have hvs := validSource4_fields haddr.valid_source
      unfold singleHost4
      simp only [hvs.not_limited, hvs.not_broadcast, hvs.not_multicast, hvs.not_loopback,
        hvs.not_class_e, Bool.not_false, Bool.and_true]
      rw [hsrc_nb]
      have hb0 : byteAt (natBytes 4 h.source.val) 0 = h.source.val / 2 ^ 24 := by
        have := u32_lt h.source; simp [natBytes, byteAt]; omega
      rw [hb0, ← hs24v]
      by_cases hz : s24 = 0#u32
      · subst hz; decide
      · have hnz : s24.val ≠ 0 := fun h0 => hz (UScalar.eq_of_val_eq (by rw [h0]; rfl))
        have h1 : (s24.val != 0) = true := bne_iff_ne.mpr hnz
        have h2 : (s24 != 0#u32) = true := bne_iff_ne.mpr hz
        rw [h1, h2]
    have hmay_eq : mayReport4 (hostOf c e4 e6 g4 g6) w (castOf link) =
        (!(broadcastTo4 (hostOf c e4 e6 g4 g6) (natBytes 4 h.destination.val)) &&
         !(multicast4 (natBytes 4 h.destination.val)) &&
         (castOf link != .broadcast) && (s24 != 0#u32)) := by
      unfold mayReport4
      rw [hsh, hdst_nb, show (v4Protocol w == 1) = false by simpa using hp1,
        show (v4FragmentOffset w == 0) = true by simpa using hwh.2]
      simp [Bool.and_assoc]
    cases cast with
    | Not => exact absurd rfl hcast_ne
    | Acquiring => exact absurd rfl hcast_acq
    | Ours =>
      obtain ⟨_, hloc, hnl⟩ := hours.mp rfl
      obtain ⟨hnb, hlt14, _, _⟩ := local4_facts c e4 e6 g4 g6 hok h.destination hloc
      have hbf : broadcastTo4 (hostOf c e4 e6 g4 g6) (natBytes 4 h.destination.val) = false :=
        Bool.eq_false_iff.mpr (by rw [ne_eq, broadcastTo4_hostOf_iff]; exact hnb)
      have hmf : multicast4 (natBytes 4 h.destination.val) = false :=
        Bool.eq_false_iff.mpr (by rw [ne_eq, multicast4_natBytes]; omega)
      cases link with
      | Unicast => exact ⟨s24 != 0#u32, by simp [hs24], by rw [hmay_eq, hbf, hmf]; rfl⟩
      | Multicast => exact ⟨s24 != 0#u32, by simp [hs24], by rw [hmay_eq, hbf, hmf]; rfl⟩
      | Broadcast => exact absurd rfl hnl
    | Broadcast =>
      obtain ⟨_, hbi, _⟩ := hbc.mp rfl
      have hbt : broadcastTo4 (hostOf c e4 e6 g4 g6) (natBytes 4 h.destination.val) = true :=
        (broadcastTo4_hostOf_iff c e4 e6 g4 g6 h.destination).mpr hbi
      cases link <;> exact ⟨false, by simp [hs24], by simp [hmay_eq, hbt]⟩
    | Multicast =>
      have hmt : multicast4 (natBytes 4 h.destination.val) = true := by
        rw [multicast4_natBytes]
        exact multicast_prefix rfl
      cases link <;> exact ⟨false, by simp [hs24], by simp [hmay_eq, hmt]⟩
  obtain ⟨sp, hsp, hspec_ok⟩ : ∃ sp, v4.specific mem host (match cast with | .Ours => true | _ => false) = ok sp ∧
      SpecDest (hostOf c e4 e6 g4 g6) false (destination4 w) (specOf (destination4 w) sp) := by
    have hdst_nb : destination4 w = natBytes 4 h.destination.val := by
      have h4 : (destination4 w).length = 4 := by simp [destination4, slice]; omega
      rw [← natBytes_addr4 (destination4 w) h4]; congr 1; simp only [addr4, BitVec.toNat_ofNat]
      have hbe : beNat (destination4 w) 0 4 = h.destination.val := by
        rw [hdst]; unfold destination4 v4Dst be32
        simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        simp [List.getElem?_take, List.getElem?_drop]
      rw [hbe, Nat.mod_eq_of_lt (u32_lt h.destination)]
    unfold v4.specific
    cases cast with
    | Not => exact absurd rfl hcast_ne
    | Acquiring => exact absurd rfl hcast_acq
    | Ours =>
      obtain ⟨_, hloc, _⟩ := hours.mp rfl
      obtain ⟨hnb, hlt14, _, _⟩ := local4_facts c e4 e6 g4 g6 hok h.destination hloc
      refine ⟨.Destination, by simp, ?_⟩
      unfold SpecDest specOf
      rw [hdst_nb]
      have hbf : broadcastTo4 (hostOf c e4 e6 g4 g6) (natBytes 4 h.destination.val) = false :=
        Bool.eq_false_iff.mpr (by rw [ne_eq, broadcastTo4_hostOf_iff]; exact hnb)
      have hmf : multicast4 (natBytes 4 h.destination.val) = false :=
        Bool.eq_false_iff.mpr (by rw [ne_eq, multicast4_natBytes]; omega)
      simp only [Bool.false_eq_true, ↓reduceIte, hbf, hmf, Bool.or_self]
    | Broadcast | Multicast =>
      have hbm : (broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 w) || multicast4 (destination4 w)) = true := by
        rw [hdst_nb, Bool.or_eq_true, broadcastTo4_hostOf_iff, multicast4_natBytes]
        first
        | exact Or.inl (hbc.mp rfl).2.1
        | (have hd_dest := haddr.1
           rw [hdst_nb, destined4_hostOf_iff c e4 e6 g4 g6 hok] at hd_dest
           have hnl : ¬ IsLocal4 e4 h.destination := by
             intro hl; by_cases hlb : link = .Broadcast
             · have hlt := local4_facts c e4 e6 g4 g6 hok h.destination hl
               have := haddr.2.2 (by rw [hlb]; rfl)
               rw [hdst_nb, Bool.or_eq_true, broadcastTo4_hostOf_iff, multicast4_natBytes] at this
               rcases this with h1 | h2 <;> [exact hlt.1 h1; omega]
             · have := hours.mpr ⟨haddr, hl, hlb⟩; cases this
           have hnb : ¬ IsBcast4 e4 h.destination := by
             intro hb; have := hbc.mpr ⟨haddr, hb, hnl⟩; cases this
           rcases hd_dest.2 with hl | hb | hm
           · exact absurd hl hnl
           · exact absurd hb hnb
           · right; exact hgroup4_mc h.destination hm)
      by_cases hlen0 : host.v4_len > 0#usize
      · simp only [Bool.false_eq_true, ↓reduceIte, hlen0, hs4, bind_ok]
        have h0lt : 0 < s4.length := by scalar_tac
        obtain ⟨e0, he0, he0v⟩ := ok_of_spec (Slice.index_usize_spec s4 0#usize h0lt)
        rw [he0, bind_ok, lift, bind_ok]
        refine ⟨.Own4 (core.num.U32.to_be_bytes e0.address), rfl, ?_⟩
        unfold SpecDest specOf
        simp only [Bool.false_eq_true, ↓reduceIte, hbm, u32_to_be_bytes_wire]
        refine ⟨fun a ha => ?_, (fun h => by cases h)⟩
        injection ha with ha; subst ha
        rw [local4_hostOf_iff]
        refine ⟨e0, ?_, rfl⟩
        rw [← hs4eq]
        have h0t : 0 < (s4.val.take host.v4_len.val).length := by simp [Slice.length] at hs4le ⊢; scalar_tac
        have hmem := List.getElem_mem h0t
        simpa [he0v, getElem!_pos, List.getElem_take, h0lt] using hmem
      · simp only [Bool.false_eq_true, ↓reduceIte, hlen0]
        refine ⟨.Unknown, rfl, ?_⟩
        unfold SpecDest specOf
        simp only [Bool.false_eq_true, ↓reduceIte, hbm]
        refine ⟨(fun _ h => by cases h), fun _ a => ?_⟩
        have he4_nil : e4 = [] := by
          have hz : host.v4_len.val = 0 := by scalar_tac
          rw [← hs4eq, hz]; simp
        simp [hostOf, RfcFormIpReading.ipHostOf, he4_nil]
  let isBc : Bool := match cast with | .Broadcast => true | _ => false
  have hdir_eq : ((hostOf c e4 e6 g4 g6).broadcast4 (destination4 w) || zero4 (destination4 w)) =
      (isBc && (h.destination != core.num.U32.MAX)) := by
    have hdst_nb : destination4 w = natBytes 4 h.destination.val := by
      have h4 : (destination4 w).length = 4 := by simp [destination4, slice]; omega
      rw [← natBytes_addr4 (destination4 w) h4]; congr 1; simp only [addr4, BitVec.toNat_ofNat]
      have hbe : beNat (destination4 w) 0 4 = h.destination.val := by
        rw [hdst]; unfold destination4 v4Dst be32
        simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        simp [List.getElem?_take, List.getElem?_drop]
      rw [hbe, Nat.mod_eq_of_lt (u32_lt h.destination)]
    have hmax : core.num.U32.MAX.val = 4294967295 := by decide
    rw [hdst_nb, Bool.eq_iff_iff, Bool.or_eq_true, Bool.and_eq_true,
      broadcast4_hostOf_iff, zero4_natBytes]
    have hne_max : (h.destination != core.num.U32.MAX) = true ↔ h.destination.val ≠ 4294967295 := by
      simp only [bne_iff_ne]
      exact ⟨fun h e => h (UScalar.eq_of_val_eq (by rw [e, hmax])), fun h e => h (by rw [e, hmax])⟩
    rw [hne_max]
    dsimp only [isBc]
    cases cast with
    | Not => exact absurd rfl hcast_ne
    | Acquiring => exact absurd rfl hcast_acq
    | Ours =>
      obtain ⟨_, hloc, _⟩ := hours.mp rfl
      obtain ⟨hnb, _, _, _⟩ := local4_facts c e4 e6 g4 g6 hok h.destination hloc
      simp only [Bool.false_eq_true, false_and, iff_false, not_or]
      exact ⟨fun h => hnb (Or.inr (Or.inr h)), fun h => hnb (Or.inr (Or.inl h))⟩
    | Broadcast =>
      obtain ⟨_, hbi, _⟩ := hbc.mp rfl
      simp only [true_and]
      constructor
      · rintro (⟨e, he, hp, hd⟩ | h0)
        · intro hm; exact hdir_nm e he hp (hd.trans hm)
        · omega
      · intro hnm
        rcases hbi with h1 | h2 | h3
        · exact absurd h1 hnm
        · exact Or.inr h2
        · exact Or.inl h3
    | Multicast =>
      have hnb : ¬ IsBcast4 e4 h.destination := by
        intro hb; have hnl : ¬ IsLocal4 e4 h.destination := by
          intro hl; exact (local4_facts c e4 e6 g4 g6 hok h.destination hl).1 hb
        have := hbc.mpr ⟨haddr, hb, hnl⟩; cases this
      simp only [Bool.false_eq_true, false_and, iff_false, not_or]
      exact ⟨fun h => hnb (Or.inr (Or.inr h)), fun h => hnb (Or.inr (Or.inl h))⟩
  have hsdb : (hostOf c e4 e6 g4 g6).broadcast4 (source4 w) = false := by
    exact (validSource4_fields haddr.valid_source).not_broadcast
  have hifaces : InterfaceAddresses (hostOf c e4 e6 g4 g6) false (e4.map (fun e => natBytes 4 e.address.val)) := by
    intro a; simp only [Bool.false_eq_true, ↓reduceIte, hostOf_local4, List.any_eq_true, List.mem_map, beq_iff_eq]
    exact ⟨fun ⟨e, he, ha⟩ => ⟨e, he, ha.symm⟩, fun ⟨e, he, ha⟩ => ⟨e, he, ha.symm⟩⟩
  let dg : fictionet_interface_datagrams.Datagram (Slice U8) :=
    { packet := pkt, endpoints := .V4 h.source h.destination, traffic_class := h.tos,
      delivery := datagramDelivery4 cast link, source_class := datagramSource4 h.source,
      start := UScalar.cast .U32 h.header_len, «end» := UScalar.cast .U32 h.total_len,
      specific := sp, link := link, reply_allowed := mr,
      directed_broadcast := (isBc && (h.destination != core.num.U32.MAX)),
      source_directed_broadcast := false, from_outside := true, source_anycast := false }
  have classified : dg.endpoints.delivery dg.link dg.directed_broadcast = ok dg.delivery := by
    cases link with
    | Broadcast => rfl
    | Multicast => rfl
    | Unicast =>
      unfold dg fictionet_interface_datagrams.DatagramEndpoints.delivery
      cases cast with
      | Not => exact absurd rfl hcast_ne
      | Acquiring => exact absurd rfl hcast_acq
      | Broadcast =>
        by_cases limit : h.destination = core.num.U32.MAX <;>
          simp [datagramDelivery4, isBc, limit]
      | Ours =>
        have localFacts := local4_facts c e4 e6 g4 g6 hok h.destination (hours.mp rfl).2.1
        have notMax : h.destination ≠ core.num.U32.MAX := by
          intro maxAddr
          have top : core.num.U32.MAX.val / 268435456 = 15 := rfl
          rw [maxAddr, top] at localFacts
          omega
        obtain ⟨top, shifted, value, _⟩ := ok_of_spec
          (UScalar.ShiftRight_IScalar_spec (x := h.destination) (y := 28#i32) (by decide) (by decide))
        have below : top ≠ 14#u32 := by
          intro equality
          have := localFacts.2.1
          rw [equality, Nat.shiftRight_eq_div_pow] at value
          change 14 = h.destination.val / 268435456 at value
          omega
        simp [datagramDelivery4, isBc, notMax, shifted, below]
      | Multicast =>
        have multicastTop := multicast_prefix rfl
        have notMax : h.destination ≠ core.num.U32.MAX := by
          intro maxAddr
          rw [maxAddr] at multicastTop
          change 15 = 14 at multicastTop
          exact (by decide : 15 ≠ 14) multicastTop
        obtain ⟨top, shifted, value, _⟩ := ok_of_spec
          (UScalar.ShiftRight_IScalar_spec (x := h.destination) (y := 28#i32) (by decide) (by decide))
        have group : top = 14#u32 := UScalar.eq_of_val_eq (by
          rw [value, Nat.shiftRight_eq_div_pow]
          exact multicastTop)
        simp [datagramDelivery4, isBc, notMax, shifted, group]
  refine ⟨dg, {
    run := ?_, packet_eq := rfl, link_eq := rfl, classified := classified, received :=
    ⟨specOf (destination4 w) sp, e4.map (fun e => natBytes 4 e.address.val),
      { spec_dest := hspec_ok, interface_addresses := hifaces, read := ?_ }⟩ }⟩
  · obtain ⟨_, hshift, hclass⟩ := datagram_source4_shift h.source
    unfold v4.datagram
    cases cast with
    | Not => exact absurd rfl hcast_ne
    | Acquiring => exact absurd rfl hcast_acq
    | Ours | Broadcast | Multicast =>
      cases link <;>
        simp [lift, hsp, hmr, dg, isBc, hshift, hclass, datagramDelivery4]
  · apply ReadDatagram4Fields.spec
    exact {
      source_eq := by unfold received4; simp only [dg]; rw [hpkt, hsrc_w]
      destination_eq := by unfold received4; simp only [dg]; rw [hpkt, hdst_w]
      specific_eq := by unfold received4; simp only [dg]; rw [hpkt, hdst_w]
      bytes_eq := by unfold received4; simp only [dg]; rw [hpkt, hhl_u32, htl_u32, hpay_w]
      options_eq := by unfold received4; simp only [dg]; rw [hpkt, hopt_w]
      tos_eq := by unfold received4; simp only [dg]; rw [hpkt, htos_w]
      reply_allowed_eq := by unfold received4; simp only [dg]; exact hmr_eq.symm
      directed_broadcast_eq := by unfold received4; simp only [dg]; exact hdir_eq
      link_eq := by unfold received4; simp only [dg]
      source_directed_broadcast_eq := by unfold received4; simp only [dg]; exact hsdb
      from_outside_eq := by unfold received4; simp only [dg]
      source_anycast_eq := by unfold received4; simp only [dg]
      endpoints := ⟨_, _, rfl⟩
      classified := fun _ => classified
      wire := by
        have hvs := validSource4_fields haddr.valid_source
        have hsrc_nb := (IpLayerWireFacts.source4_natBytes w hw.fields.len_ge_20 h.source hsrc).symm
        have notGroup : ¬ h.source.val / 268435456 = 14 := fun e => by
          have m := (multicast4_natBytes h.source).mpr e
          rw [← hsrc_nb, hvs.not_multicast] at m
          cases m
        have notE : ¬ 15 ≤ h.source.val / 268435456 := fun e => by
          have m := (classE4_natBytes h.source).mpr e
          rw [← hsrc_nb, hvs.not_class_e] at m
          cases m
        have below : h.source.val / 2 ^ 28 < 14 := by
          rw [show (2 : Nat) ^ 28 = 268435456 by norm_num]
          omega
        have notAcquiring := IpLayerWireFacts.specific4_not_acquiring mem host _ sp hsp
        refine ⟨IpLayerWireFacts.datagram4_header_wire w hw pkt hpkt h hsrc hdst htos, classified,
          ?_, fun acquiring => absurd acquiring notAcquiring⟩
        rw [IpLayerWireFacts.source_class4_below h.source h.destination below]
        rfl }

/-! ## `v4.quoted` -/

/-- What `v4.quoted` hands up for the quote `q` of the ICMP error `w`: the quoted protocol
`pr`, the specific destination `spec` and the errored record `te`, by name. -/
structure QuotedUp (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32)
    (g6 : List U128) (w q : List UInt8)
    (up : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)))
    (pr : Nat) (spec : Option (List UInt8))
    (te : fictionet_interface_datagrams.Errored (Slice U8)) : Prop where
  delivered : deliveredQuotedProtocol4 q = some pr
  not_icmp : pr ≠ 1
  spec_dest : SpecDest (hostOf c e4 e6 g4 g6) false (destination4 w) spec
  up_eq : (∃ pr8 : U8, pr8.val = pr ∧ up = .Upward (.Error pr8 te))
  read : ReadUp4 up (.upward (.error pr (error4 w spec q)))

theorem quoted_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (hok : ConfigOk c e4 e6 g4 g6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (s4 : Slice Cidr4)
    (hs4 : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok s4)
    (hs4le : host.v4_len.val ≤ s4.length) (hs4eq : s4.val.take host.v4_len.val = e4)
    (h : fictionet_proto_ip.ipv4.Header) (arrived : v4.Arrived) (d : Slice U8)
    (w : List UInt8) (hw_eq : w = wire d.val)
    (hw : WellFormed4 w)
    (hhl : h.header_len.val = v4HeaderLen w) (htl : h.total_len.val = v4TotalLength w)
    (httl : h.ttl.val = v4Ttl w) (hsrc : h.source.val = v4Src w) (hdst : h.destination.val = v4Dst w)
    (h8 : 8 ≤ (payload4 w).length)
    (hcast_ne : arrived.cast ≠ .Not)
    (haddr : Addressed4 (hostOf c e4 e6 g4 g6) w (castOf arrived.link))
    (hours : arrived.cast = .Ours ↔
      Addressed4 (hostOf c e4 e6 g4 g6) w (castOf arrived.link) ∧ IsLocal4 e4 h.destination ∧ arrived.link ≠ .Broadcast)
    (hbc : arrived.cast = .Broadcast ↔
      Addressed4 (hostOf c e4 e6 g4 g6) w (castOf arrived.link) ∧ IsBcast4 e4 h.destination ∧ ¬ IsLocal4 e4 h.destination) :
    v4.quoted mem host h arrived d ⦃ r =>
      let q := (payload4 w).drop 8
      match r with
      | none => ∀ pr, deliveredQuotedProtocol4 q = some pr → pr = 1
      | some up => ∃ pr spec te, QuotedUp c e4 e6 g4 g6 w q up pr spec te ⦄ := by
  have hgroup4_mc : ∀ x, IsGroup4 g4 x → x.val / 2 ^ 28 = 14 := by
    intro x hx; rcases hx with h1 | h2
    · omega
    · exact (hok.groups4_ok x h2).1
  have hdl : d.length = w.length := by rw [hw_eq, wire_length]
  have hhl_tl : v4HeaderLen w ≤ v4TotalLength w := hw.fields.header_le_total
  have htl_d : v4TotalLength w ≤ w.length := hw.fields.total_le_len
  have hpay_len : (payload4 w).length = v4TotalLength w - v4HeaderLen w := by
    unfold payload4 slice; simp; unfold v4HeaderLen at hhl_tl ⊢; omega
  have hhl8_le : h.header_len.val + 8 ≤ h.total_len.val := by omega
  have hhl60 : h.header_len.val ≤ 60 := by
    rw [hhl]; unfold v4HeaderLen; have : v4Ihl w < 16 := (by unfold v4Ihl; omega); omega
  unfold v4.quoted
  step as ⟨i8, hi8⟩
  obtain ⟨qs, hqs, hqs_eq, hqs_len⟩ := ok_of_spec (show
      core.slice.index.SliceIndexRangeUsizeSlice.index
        { start := i8, «end» := h.total_len } d ⦃ s =>
        s.val = d.val.slice i8.val h.total_len.val ∧
        s.length = h.total_len.val - i8.val ⦄ by
    step as ⟨s, hs, hsl⟩; exact ⟨hs, hsl⟩)
  rw [hqs, bind_ok]
  have hqs_w : wire qs.val = (payload4 w).drop 8 := by
    rw [hqs_eq, hw_eq, hi8, hhl, htl]
    unfold payload4 slice v4HeaderLen
    unfold v4HeaderLen at hhl_tl hhl
    simp only [List.slice, wire_take, wire_drop, List.drop_drop, List.drop_take]
    rw [← hw_eq]; congr 1
  have hqs_wlen : ((payload4 w).drop 8).length = qs.length := by rw [← hqs_w, wire_length]
  by_cases hlt20 : Slice.len qs < 20#usize
  · simp only [hlt20, ↓reduceIte, WP.spec_ok]
    intro pr hqp
    replace hqp := delivered4_some hqp
    have hq20 : ((payload4 w).drop 8).length < 20 := by
      have : qs.length < 20 := by scalar_tac
      omega
    unfold quotedProtocol at hqp
    split_ifs at hqp with hc
    · omega
  simp only [hlt20, ↓reduceIte]
  have hq20 : 20 ≤ qs.length := by scalar_tac
  step with Slice.index_usize_spec qs 0#usize (by scalar_tac) as ⟨b0, hb0⟩
  have hb0_w : byteAt ((payload4 w).drop 8) 0 = b0.val := by
    rw [← hqs_w, byteAt_wire qs.val 0 (by simpa [Slice.length] using (by omega : 0 < qs.length)), hb0]
  step as ⟨ver, hver, _⟩
  have hver_w : ver.val = v4Version ((payload4 w).drop 8) := by
    rw [hver, Nat.shiftRight_eq_div_pow]; unfold v4Version; rw [hb0_w]
  simp only [lift, bind_ok]
  have hihl_w : (UScalar.cast .Usize (b0 &&& 15#u8) : Usize).val = v4Ihl ((payload4 w).drop 8) := by
    rw [U8.cast_Usize_val_eq, UScalar.val_and, show (15#u8 : U8).val = 2 ^ 4 - 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod]; unfold v4Ihl; rw [hb0_w]
  by_cases hbad_vh : ((ver != 4#u8) || (UScalar.cast .Usize (b0 &&& 15#u8) < 5#usize)) = true
  · simp only [hbad_vh, ↓reduceIte, WP.spec_ok]
    intro pr hqp
    replace hqp := delivered4_some hqp
    unfold quotedProtocol at hqp
    split_ifs at hqp with hc
    · exfalso
      rw [Bool.or_eq_true] at hbad_vh
      rcases hbad_vh with hv | hi
      · have hne : ver.val ≠ 4 := by
          intro he; have : ver = 4#u8 := UScalar.eq_of_val_eq he; simp [this] at hv
        exact hne (hver_w.trans hc.2.1)
      · have hlt5 : (UScalar.cast .Usize (b0 &&& 15#u8) : Usize).val < 5 := by scalar_tac
        rw [hihl_w] at hlt5; omega
  simp only [hbad_vh, Bool.false_eq_true, ↓reduceIte]
  rw [Bool.or_eq_true, not_or] at hbad_vh
  have hv4_q : v4Version ((payload4 w).drop 8) = 4 := by
    have : ver = 4#u8 := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hbad_vh.1)
    rw [← hver_w, this]; rfl
  have hihl5_q : 5 ≤ v4Ihl ((payload4 w).drop 8) := by
    have : ¬ (UScalar.cast .Usize (b0 &&& 15#u8) : Usize).val < 5 := by
      intro hlt; exact hbad_vh.2 (by scalar_tac)
    rw [← hihl_w]; omega
  step with Slice.index_usize_spec qs 9#usize (by scalar_tac) as ⟨proto, hproto⟩
  have hproto_w : v4Protocol ((payload4 w).drop 8) = proto.val := by
    unfold v4Protocol
    rw [← hqs_w, byteAt_wire qs.val 9 (by simpa [Slice.length] using (by omega : 9 < qs.length)), hproto]
  have hqp : quotedProtocol ((payload4 w).drop 8) = some proto.val := by
    unfold quotedProtocol
    have hc : ((payload4 w).drop 8).length ≥ 20 ∧ v4Version ((payload4 w).drop 8) = 4 ∧
        v4Ihl ((payload4 w).drop 8) ≥ 5 := ⟨by omega, hv4_q, hihl5_q⟩
    simp only [hc, and_self, ↓reduceIte, hproto_w]
  have hicmp_n : v4.ICMP = 1#u8 := by unfold v4.ICMP; rfl
  by_cases hp1 : proto = v4.ICMP
  · simp only [hp1, ↓reduceIte, WP.spec_ok]
    intro pr hqp'
    replace hqp' := delivered4_some hqp'
    rw [hqp] at hqp'; injection hqp' with hpr
    rw [← hpr, hp1, hicmp_n]; rfl
  simp only [hp1, ↓reduceIte]
  have hp1_ne : proto.val ≠ 1 := fun he => hp1 (UScalar.eq_of_val_eq (by rw [he, hicmp_n]; rfl))
  have hihl_lt16 : (UScalar.cast .Usize (b0 &&& 15#u8) : Usize).val < 16 := by
    rw [hihl_w]; unfold v4Ihl; have := Ipv4Decode.byteAt_lt ((payload4 w).drop 8) 0; omega
  obtain ⟨raw_hdr, hraw_op, hraw_v⟩ := ok_of_spec (Usize.mul_spec (x := UScalar.cast .Usize (b0 &&& 15#u8)) (y := 4#usize) (by scalar_tac))
  rw [hraw_op, bind_ok]
  have hraw_eq : raw_hdr.val = v4Ihl ((payload4 w).drop 8) * 4 := by
    rw [hraw_v, hihl_w]; rfl
  let hdrU : Usize := if raw_hdr < Slice.len qs then raw_hdr else Slice.len qs
  have hhdr_op : (if raw_hdr < Slice.len qs then ok raw_hdr else ok (Slice.len qs)) = ok hdrU := by
    dsimp only [hdrU]; split_ifs <;> rfl
  have hhdr_v : hdrU.val = min (v4Ihl ((payload4 w).drop 8) * 4) ((payload4 w).drop 8).length := by
    dsimp only [hdrU]; split_ifs with hlt
    · have : raw_hdr.val < qs.length := by scalar_tac
      omega
    · have : qs.length ≤ raw_hdr.val := by scalar_tac
      have hlen_qs : (Slice.len qs).val = qs.length := rfl
      omega
  rw [hhdr_op, bind_ok]
  have h20 : 20 ≤ w.length := hw.fields.len_ge_20
  have hhl_ge20 : 20 ≤ h.header_len.val := by
    rw [hhl]; unfold v4HeaderLen; have := hw.fields.ihl_ge_5; omega
  have htl_lt : h.total_len.val < 65536 := by
    rw [htl]; unfold v4TotalLength be16; exact beNat_lt w 2 2
  have hi2_le : i8.val + hdrU.val ≤ h.total_len.val := by omega
  obtain ⟨hs_pkt, hpkt_op, hpkt_eq, hpkt_len⟩ := ok_of_spec (show
      core.slice.index.SliceIndexRangeToUsizeSlice.index
        { «end» := h.total_len } d ⦃ s => s.val = d.val.slice 0 h.total_len.val ∧ s.length = h.total_len.val ⦄ by
    step as ⟨s, hs, hsl⟩; exact ⟨hs, hsl⟩)
  obtain ⟨i2, hi2_op, hi2_v⟩ := ok_of_spec (Usize.add_spec (x := i8) (y := hdrU) (by scalar_tac))
  have hcast_u32 : ∀ (u : Usize), u.val < 65536 → (UScalar.cast .U32 u : U32).val = u.val := by
    intro u hu
    rw [UScalar.cast_val_eq]
    have : (65536 : Nat) ≤ 2 ^ UScalarTy.U32.numBits := by decide
    exact Nat.mod_eq_of_lt (by omega)
  have hi1_v : (UScalar.cast .U32 h.header_len : U32).val = h.header_len.val := hcast_u32 h.header_len (by omega)
  have hi3_v : (UScalar.cast .U32 i2 : U32).val = i2.val := hcast_u32 i2 (by omega)
  have hi4_v : (UScalar.cast .U32 h.total_len : U32).val = h.total_len.val := hcast_u32 h.total_len htl_lt
  have hpkt_w : wire hs_pkt.val = w.take h.total_len.val := by
    rw [hpkt_eq, hw_eq]; unfold List.slice; rw [List.drop_zero, Nat.sub_zero, wire_take]
  have hdst_nb : destination4 w = natBytes 4 h.destination.val := by
    have h4 : (destination4 w).length = 4 := by simp [destination4, slice]; omega
    rw [← natBytes_addr4 (destination4 w) h4]; congr 1; simp only [addr4, BitVec.toNat_ofNat]
    have hbe : beNat (destination4 w) 0 4 = h.destination.val := by
      rw [hdst]; unfold destination4 v4Dst be32
      simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp [List.getElem?_take, List.getElem?_drop]
    rw [hbe, Nat.mod_eq_of_lt (u32_lt h.destination)]
  obtain ⟨sp, hsp_eval, hsp_ok⟩ :
      ∃ sp : fictionet_interface_datagrams.Specific,
        (do
          let b ← match arrived.cast with | .Ours => ok true | _ => ok false
          v4.specific mem host b) = ok sp ∧
        SpecDest (hostOf c e4 e6 g4 g6) false (destination4 w) (specOf (destination4 w) sp) := by
    cases hcc : arrived.cast with
    | Not => exact absurd hcc hcast_ne
    | Ours =>
      obtain ⟨_, hloc, _⟩ := hours.mp hcc
      obtain ⟨hnb, hlt14, _, _⟩ := local4_facts c e4 e6 g4 g6 hok h.destination hloc
      refine ⟨.Destination, by unfold v4.specific; simp, ?_⟩
      unfold SpecDest specOf
      rw [hdst_nb]
      have hbf : broadcastTo4 (hostOf c e4 e6 g4 g6) (natBytes 4 h.destination.val) = false :=
        Bool.eq_false_iff.mpr (by rw [ne_eq, broadcastTo4_hostOf_iff]; exact hnb)
      have hmf : multicast4 (natBytes 4 h.destination.val) = false :=
        Bool.eq_false_iff.mpr (by rw [ne_eq, multicast4_natBytes]; omega)
      simp [hbf, hmf]
    | Broadcast | Multicast | Acquiring =>
      have hbm : (broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 w) || multicast4 (destination4 w)) = true := by
        rw [hdst_nb, Bool.or_eq_true, broadcastTo4_hostOf_iff, multicast4_natBytes]
        first
        | exact Or.inl (hbc.mp hcc).2.1
        | (have hd_dest := haddr.1
           rw [hdst_nb, destined4_hostOf_iff c e4 e6 g4 g6 hok] at hd_dest
           have hnl : ¬ IsLocal4 e4 h.destination := by
             intro hl; by_cases hlb : arrived.link = .Broadcast
             · have hlt := local4_facts c e4 e6 g4 g6 hok h.destination hl
               have := haddr.2.2 (by rw [hlb]; rfl)
               rw [hdst_nb, Bool.or_eq_true, broadcastTo4_hostOf_iff, multicast4_natBytes] at this
               rcases this with h1 | h2 <;> [exact hlt.1 h1; omega]
             · have := hours.mpr ⟨haddr, hl, hlb⟩; rw [hcc] at this; cases this
           have hnb : ¬ IsBcast4 e4 h.destination := by
             intro hb; have := hbc.mpr ⟨haddr, hb, hnl⟩; rw [hcc] at this; cases this
           rcases hd_dest.2 with hl | hb | hm
           · exact absurd hl hnl
           · exact absurd hb hnb
           · right; exact hgroup4_mc h.destination hm)
      by_cases hlen0 : host.v4_len > 0#usize
      · have h0lt : 0 < s4.length := by scalar_tac
        obtain ⟨e0, he0, he0v⟩ := ok_of_spec (Slice.index_usize_spec s4 0#usize h0lt)
        refine ⟨.Own4 (core.num.U32.to_be_bytes e0.address),
          by unfold v4.specific; simp [hlen0, hs4, he0, lift], ?_⟩
        unfold SpecDest specOf
        simp only [Bool.false_eq_true, ↓reduceIte, hbm, u32_to_be_bytes_wire]
        refine ⟨fun a ha => ?_, fun h => by cases h⟩
        injection ha with ha; subst ha
        rw [local4_hostOf_iff]
        refine ⟨e0, ?_, rfl⟩
        rw [← hs4eq]
        have h0t : 0 < (s4.val.take host.v4_len.val).length := by simp [Slice.length] at hs4le ⊢; scalar_tac
        have hmem := List.getElem_mem h0t
        simpa [he0v, getElem!_pos, List.getElem_take, h0lt] using hmem
      · refine ⟨.Unknown, by unfold v4.specific; simp [hlen0], ?_⟩
        unfold SpecDest specOf
        simp only [Bool.false_eq_true, ↓reduceIte, hbm]
        refine ⟨(fun _ h => by cases h), fun _ a => ?_⟩
        have he4_nil : e4 = [] := by
          have hz : host.v4_len.val = 0 := by scalar_tac
          rw [← hs4eq, hz]; simp
        simp [hostOf, RfcFormIpReading.ipHostOf, he4_nil]
  have hsrc_w' : source4 (wire hs_pkt.val) = source4 w := by
    rw [hpkt_w]; unfold source4 slice; rw [List.drop_take, List.take_take]; congr 1; omega
  have hdst_w' : destination4 (wire hs_pkt.val) = destination4 w := by
    rw [hpkt_w]; unfold destination4 slice; rw [List.drop_take, List.take_take]; congr 1; omega
  have hb0_w' : byteAt (wire hs_pkt.val) 0 / 16 = 4 := by
    rw [hpkt_w]; unfold byteAt; rw [List.getElem?_take_of_lt (by omega)]; exact hw.fields.version_4
  have hhdr_w' : slice (wire hs_pkt.val) 0 h.header_len.val = header4 w := by
    rw [hpkt_w]; unfold header4 slice; rw [List.drop_zero, List.take_take, hhl]
    unfold v4HeaderLen at hhl_tl ⊢; congr 1; omega
  have hpay_w' : slice (wire hs_pkt.val) h.header_len.val (h.total_len.val - h.header_len.val) = payload4 w := by
    rw [hpkt_w]; unfold payload4 slice; rw [List.drop_take, List.take_take, hhl, htl]
    unfold v4HeaderLen at hhl_tl ⊢; congr 1; omega
  have hpkt_wlen : (wire hs_pkt.val).length = h.total_len.val := by rw [wire_length]; exact hpkt_len
  have hpay_drop : (wire hs_pkt.val).drop h.header_len.val = payload4 w := by
    rw [← hpay_w']; unfold slice; rw [List.take_of_length_le (by rw [List.length_drop, hpkt_wlen])]
  have hoh_w' : slice (wire hs_pkt.val) (h.header_len.val + 8) (i2.val - (h.header_len.val + 8)) =
      ((payload4 w).drop 8).take (v4Ihl ((payload4 w).drop 8) * 4) := by
    have hlen_sub : i2.val - (h.header_len.val + 8) = min (v4Ihl ((payload4 w).drop 8) * 4) ((payload4 w).drop 8).length := by
      rw [hi2_v, hi8, hhdr_v]; omega
    unfold slice
    rw [hlen_sub, ← List.drop_drop, hpay_drop]
    by_cases hle : v4Ihl ((payload4 w).drop 8) * 4 ≤ ((payload4 w).drop 8).length
    · rw [Nat.min_eq_left hle]
    · rw [Nat.min_eq_right (by omega), List.take_of_length_le (le_refl _), List.take_of_length_le (by omega)]
  have hqd_w' : slice (wire hs_pkt.val) i2.val (h.total_len.val - i2.val) =
      ((payload4 w).drop 8).drop (v4Ihl ((payload4 w).drop 8) * 4) := by
    have hi2_eq : i2.val = h.header_len.val + 8 + min (v4Ihl ((payload4 w).drop 8) * 4) ((payload4 w).drop 8).length := by
      rw [hi2_v, hi8, hhdr_v]
    unfold slice
    rw [List.take_of_length_le (by rw [List.length_drop, hpkt_wlen]), hi2_eq, ← List.drop_drop, ← List.drop_drop, hpay_drop]
    by_cases hle : v4Ihl ((payload4 w).drop 8) * 4 ≤ ((payload4 w).drop 8).length
    · rw [Nat.min_eq_left hle]
    · rw [Nat.min_eq_right (by omega), List.drop_of_length_le (le_refl _), List.drop_of_length_le (by omega)]
  obtain ⟨q12, read12, q12_value⟩ := Library.ok_of_spec (Slice.index_usize_spec qs 12#usize (by scalar_tac))
  obtain ⟨q13, read13, q13_value⟩ := Library.ok_of_spec (Slice.index_usize_spec qs 13#usize (by scalar_tac))
  obtain ⟨q14, read14, q14_value⟩ := Library.ok_of_spec (Slice.index_usize_spec qs 14#usize (by scalar_tac))
  obtain ⟨q15, read15, q15_value⟩ := Library.ok_of_spec (Slice.index_usize_spec qs 15#usize (by scalar_tac))
  obtain ⟨q16, read16, q16_value⟩ := Library.ok_of_spec (Slice.index_usize_spec qs 16#usize (by scalar_tac))
  obtain ⟨q17, read17, q17_value⟩ := Library.ok_of_spec (Slice.index_usize_spec qs 17#usize (by scalar_tac))
  obtain ⟨q18, read18, q18_value⟩ := Library.ok_of_spec (Slice.index_usize_spec qs 18#usize (by scalar_tac))
  obtain ⟨q19, read19, q19_value⟩ := Library.ok_of_spec (Slice.index_usize_spec qs 19#usize (by scalar_tac))
  obtain ⟨q2, read2, q2_value⟩ := Library.ok_of_spec (Slice.index_usize_spec qs 2#usize (by scalar_tac))
  obtain ⟨q3, read3, q3_value⟩ := Library.ok_of_spec (Slice.index_usize_spec qs 3#usize (by scalar_tac))
  obtain ⟨im, readIm⟩ := DatagramsEffect.icmp_message_fields_readable d h.header_len
  have hfinish : ∀ sp' : fictionet_interface_datagrams.Specific, sp' = sp →
      deliveredQuotedProtocol4 ((payload4 w).drop 8) = some proto.val →
      let te : fictionet_interface_datagrams.Errored (Slice U8) :=
        { packet := hs_pkt,
          control_endpoints := .V4 h.source h.destination,
          quoted_endpoints := .V4 (core.num.U32.from_be_bytes (Array.make 4#usize [q12, q13, q14, q15]))
            (core.num.U32.from_be_bytes (Array.make 4#usize [q16, q17, q18, q19])),
          quoted_ip_len := core.num.U16.from_be_bytes (Array.make 2#usize [q2, q3]),
          quoted_header_len := UScalar.cast .U16 raw_hdr,
          icmp := im,
          start := UScalar.cast .U32 h.header_len,
          upper := UScalar.cast .U32 i2,
          «end» := UScalar.cast .U32 h.total_len,
          protocol := proto,
          hop_limit := h.ttl,
          fragment_header := false,
          specific := sp' }
      let up : fictionet_interface_datagrams.Up
          (fictionet_interface_datagrams.Datagram (Slice U8))
          (fictionet_interface_datagrams.Errored (Slice U8)) :=
        .Upward (.Error proto te)
      (∃ pr spec te', QuotedUp c e4 e6 g4 g6 w ((payload4 w).drop 8) up pr spec te') := by
    intro sp' hsp' hdq
    subst hsp'
    refine ⟨proto.val, specOf (destination4 w) sp', _, {
      delivered := hdq, not_icmp := hp1_ne, spec_dest := hsp_ok, up_eq := ⟨proto, rfl, rfl⟩,
      read := ⟨rfl, ReadError4Fields.spec ?_⟩ }⟩
    refine {
      start_ge_20 := ?_, upper_ge := ?_, upper_le_end := ?_, end_eq_length := ?_,
      version_4 := ?_, not_ipv6 := ?_, source_eq := ?_, destination_eq := ?_,
      hop_limit_eq := ?_, fragment_header_eq := ?_, header_eq := ?_, spec_dest_eq := ?_,
      bytes_eq := ?_, protocol_eq := ?_, original_header_eq := ?_, quoted_eq := ?_,
      message_eq := ?_, coherent := ?carrierProof, wire := ?wireProof }
    case wireProof =>
      have len20 : 20 ≤ w.length := hw.fields.len_ge_20
      have qeq : (wire hs_pkt.val).drop (h.header_len.val + 8) = wire qs.val := by
        rw [hqs_w, ← hpay_drop, List.drop_drop]
      have fits : h.header_len.val + 8 ≤ d.length := by omega
      obtain ⟨kind, code, rest⟩ := IpLayerWireFacts.icmp_read_fields_wire d h.header_len im readIm fits
      have dWire : wire hs_pkt.val = (wire d.val).take h.total_len.val := by rw [hpkt_w, hw_eq]
      unfold RfcFormIpReading.ipErroredWire
      simp only [IpLayerWireFacts.ipWire_eq, hi1_v, hi3_v, hi4_v, qeq]
      have total : 0 < h.total_len.val := by omega
      refine ⟨?_, ?_, ?_, hpkt_wlen.symm, hb0_w', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [kind, dWire, IpLayerWireFacts.byteAt_take _ _ _ (by omega)]
      · rw [code, dWire, IpLayerWireFacts.byteAt_take _ _ _ (by omega)]
      · rw [rest, dWire, IpLayerWireFacts.slice_take _ _ _ _ (by omega)]
      · rw [hhl]
        unfold v4HeaderLen v4Ihl
        rw [hpkt_w, IpLayerWireFacts.byteAt_take _ _ _ total]
      · rw [hsrc_w']
        exact IpLayerWireFacts.source4_natBytes w len20 h.source hsrc
      · rw [hdst_w']
        exact IpLayerWireFacts.destination4_natBytes w len20 h.destination hdst
      · have quoteLength : 20 ≤ qs.val.length := hq20
        unfold source4
        rw [u32_from_be_bytes_wire]
        unfold slice
        rw [← wire_drop, ← wire_take, IpLayerWireFacts.take4_drop qs.val 12 (by omega),
          q12_value, q13_value, q14_value, q15_value]
        rfl
      · have quoteLength : 20 ≤ qs.val.length := hq20
        unfold destination4
        rw [u32_from_be_bytes_wire]
        unfold slice
        rw [← wire_drop, ← wire_take, IpLayerWireFacts.take4_drop qs.val 16 (by omega),
          q16_value, q17_value, q18_value, q19_value]
        rfl
      · have quoteLength : 20 ≤ qs.val.length := hq20
        unfold v4TotalLength
        rw [q2_value, q3_value]
        exact IpLayerWireFacts.u16_octets_val qs 2 (by omega)
      · rw [hqs_w, UScalar.cast_val_eq, hraw_eq]
        unfold v4HeaderLen
        have small : v4Ihl ((payload4 w).drop 8) < 16 := by unfold v4Ihl; omega
        have room : (64 : Nat) ≤ 2 ^ UScalarTy.U16.numBits := by decide
        exact Nat.mod_eq_of_lt (by omega)
      · rw [hqs_w]
        exact hproto_w.symm
      · rw [hqs_w, hi2_v, hi8, hhdr_v]
        rfl
    case carrierProof =>
      apply IpLayerCoherent.reading_of_coherent
      apply DatagramsEffect.coherent_error_from_frame _ d qs
      · simpa only [hi4_v] using hpkt_eq
      · rw [hi1_v, hi4_v, ← hi8]; exact hqs_eq
      · refine DatagramsEffect.CoherentQuote.v4 rfl hq20 ?_ ?_
        · have quoteLength : 20 ≤ qs.val.length := hq20
          have octet12 : q12 = qs.val[12]'((by omega : 12 < qs.val.length)) := q12_value
          have octet13 : q13 = qs.val[13]'((by omega : 13 < qs.val.length)) := q13_value
          have octet14 : q14 = qs.val[14]'((by omega : 14 < qs.val.length)) := q14_value
          have octet15 : q15 = qs.val[15]'((by omega : 15 < qs.val.length)) := q15_value
          rw [octet12, octet13, octet14, octet15]
          exact quote_v4_address qs 12 (by omega)
        · have quoteLength : 20 ≤ qs.val.length := hq20
          have octet16 : q16 = qs.val[16]'((by omega : 16 < qs.val.length)) := q16_value
          have octet17 : q17 = qs.val[17]'((by omega : 17 < qs.val.length)) := q17_value
          have octet18 : q18 = qs.val[18]'((by omega : 18 < qs.val.length)) := q18_value
          have octet19 : q19 = qs.val[19]'((by omega : 19 < qs.val.length)) := q19_value
          rw [octet16, octet17, octet18, octet19]
          exact quote_v4_address qs 16 (by omega)
      · rw [hi1_v, hi3_v, hi2_v, hi8, hhdr_v]
        change 20 ≤ _
        omega
      · rw [hi1_v, hi3_v, hi2_v, hi8]; omega
      · rw [hi3_v, hi4_v, hi2_v]; exact hi2_le
      · rw [hi4_v, hpkt_len]
      · rw [hi1_v]
        exact DatagramsEffect.icmp_message_fields_read_kind d h.header_len im readIm
    all_goals
      (try unfold error4 control4)
      (try dsimp only)
      (try simp only [hi1_v, hi3_v, hi4_v, hpkt_len, hsrc_w', hdst_w', hhdr_w', hpay_w', hoh_w', hqd_w'])
    all_goals first | exact hhl_ge20 | omega
  have hp6 : (fictionet_proto_ip.ip.protocol.TCP : U8).val = 6 := by
    unfold fictionet_proto_ip.ip.protocol.TCP; rfl
  have hlq : (Slice.len qs).val = ((payload4 w).drop 8).length := by rw [hqs_wlen]; rfl
  have hhdr_le : hdrU.val ≤ (Slice.len qs).val := by rw [hlq, hhdr_v]; omega
  by_cases htcp : proto = fictionet_proto_ip.ip.protocol.TCP
  · have htcp' : (proto = fictionet_proto_ip.ip.protocol.TCP) = True := eq_true htcp
    simp only [htcp', ↓reduceIte]
    have hpv : proto.val = 6 := by rw [htcp, hp6]
    obtain ⟨i6, hi6_op, hi6_v, _⟩ := ok_of_spec (Usize.sub_spec (x := Slice.len qs) (y := hdrU) hhdr_le)
    rw [hi6_op, bind_ok]
    by_cases hlt8 : i6 < 8#usize
    · have hlt8' : (i6 < 8#usize) = True := eq_true hlt8
      simp only [hlt8', ↓reduceIte, WP.spec_ok]
      intro pr hdq
      rw [delivered4_tcp_short hqp hpv hlq hhdr_v hi6_v hlt8] at hdq
      cases hdq
    · have hlt8' : (i6 < 8#usize) = False := eq_false hlt8
      simp only [hlt8', ↓reduceIte]
      simp only [hpkt_op, bind_ok, read12, read13, read14, read15, read16, read17, read18, read19,
        read2, read3, readIm, hi2_op]
      have hdq := delivered4_tcp_long hqp hpv hlq hhdr_v hi6_v hlt8
      cases hcc : arrived.cast with
      | Not => exact absurd hcc hcast_ne
      | Ours | Broadcast | Multicast | Acquiring =>
        rw [hcc] at hsp_eval; simp only [bind_ok] at hsp_eval
        simp only [bind_ok, hsp_eval, WP.spec_ok]
        exact hfinish sp rfl hdq
  · have htcp' : (proto = fictionet_proto_ip.ip.protocol.TCP) = False := eq_false htcp
    simp only [htcp', ↓reduceIte]
    simp only [hpkt_op, bind_ok, read12, read13, read14, read15, read16, read17, read18, read19,
        read2, read3, readIm, hi2_op]
    have hdq := delivered4_not_tcp hqp (fun h6 => htcp (UScalar.eq_of_val_eq (by rw [h6, hp6])))
    cases hcc : arrived.cast with
    | Not => exact absurd hcc hcast_ne
    | Ours | Broadcast | Multicast | Acquiring =>
      rw [hcc] at hsp_eval; simp only [bind_ok] at hsp_eval
      simp only [bind_ok, hsp_eval, WP.spec_ok]
      exact hfinish sp rfl hdq

end IpLayerV4
