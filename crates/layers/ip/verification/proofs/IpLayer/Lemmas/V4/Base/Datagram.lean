import IpLayer.Lemmas.SpecFields.Coherent
import IpLayer.Lemmas.SpecFields.WireFacts
import IpLayer.Lemmas.SpecFields.QuotedCarrier
import DatagramsInterface.Effect.ErroredMessage
import IpLayer.Lemmas.V4.Base.Acquired4
import IpLayer.Lemmas.V4.Base.V4Send
import IpLayer.Lemmas.SpecFields.Read4
import IpLayer.Lemmas.SpecFields.Accept4
import IpLayer.Lemmas.V4.Base.Icmp4Meaning

/-! # IP layer proofs: V4 Base

This file: `acquired_spec`, `unaddressed4_arrive_spec`, `datagram_spec`. -/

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
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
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
  packet : ∀ pr dg, a = .Up (.Upward (.Transport pr dg)) → wire dg.packet.val = datagram4 (wire p.val) := by nofun

/-- An unaddressed IPv4 datagram reaches only the acquisition receiver. The
fallback leaves the host untouched and reports the formal receive result. -/
theorem acquired_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (h : fictionet_proto_ip.ipv4.Header)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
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
      interfaces hw pktWire headerLen totalLen src dst header.tos_eq gate.unicast gate.src_not_multicast
      (gate.src_not_broadcast_everywhere <| .inl ·)
      gate.dst_unicast (by simp [dstB, notZero]) srcB
    have upper : cfg.upper4 17 = true := rfl
    let received := { received4 cfg w (castOf link) none interfaces with replyAllowed := false }
    refine ⟨.Up (.Upward (.Transport h.protocol dg)), .transport 17 received, {
      run := ?_,
      recv := Recv4AcquisitionFields.spec {
        acquisition := ⟨takes, upper⟩, protocol_udp := rfl, interfaces := interfaces,
        interface_addresses := ifaceOk, received := rfl },
      outcome := Or.inr ⟨_, rfl, ⟨udp, dgRead⟩, ?_⟩
      packet := fun _ _ same => by cases same; rw [dgPkt, pktWire] }⟩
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
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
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
  packet : ∀ pr dg, a = .Up (.Upward (.Transport pr dg)) → wire dg.packet.val = datagram4 (wire p.val) := by nofun

/-- IPv4 arrival leaves the state in place on the acquisition fallback and
logs its ordinary receive event. -/
theorem unaddressed4_arrive_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (h : fictionet_proto_ip.ipv4.Header)
    (q : Whole.State)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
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
    refine ⟨a, u, { run := ?_, step := receiveStep u acquired.recv, outcome := acquired.outcome, packet := acquired.packet }⟩
    have unchanged : { s.host with acquiring4 := .OnLink } = s.host := by rw [← flag]
    unfold v4.arrive
    simp only [taken, addressed, flag, bind_ok, ↓reduceIte]
    change (v4.acquired mem { s.host with acquiring4 := .OnLink } link p >>= fun a' =>
      ok (a', { s with host := { s.host with acquiring4 := .OnLink } })) = _
    rw [unchanged, run, bind_tc_ok]

/-- How the datagram `dg` handed up reads: the `received4` record of `w` for some specific
destination and interface list. -/
structure Received4Read (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32)
    (g6 : List U128) (w : List UInt8) (link : fictionet_interface_packets.LinkCast)
    (dg : fictionet_interface_datagrams.Datagram (Slice U8)) (spec : Option (List UInt8))
    (interfaces : List (List UInt8)) : Prop where
  spec_dest : SpecDest (hostOf c e4 e6 g4 g6) false (destination4 w) spec
  interface_addresses : InterfaceAddresses (hostOf c e4 e6 g4 g6) false interfaces
  read : ReadDatagram4 dg (received4 (hostOf c e4 e6 g4 g6) w (castOf link) spec interfaces)

/-- What `v4.datagram` builds for a whole IPv4 datagram `w` handed up in `pkt`. -/
structure Datagram4Post
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (h : fictionet_proto_ip.ipv4.Header) (cast : v4.Cast4)
    (link : fictionet_interface_packets.LinkCast) (pkt : Slice U8) (w : List UInt8)
    (dg : fictionet_interface_datagrams.Datagram (Slice U8)) : Prop where
  run : v4.datagram mem host h cast link pkt = ok dg
  packet_eq : dg.packet = pkt
  link_eq : dg.link = link
  /-- The payload is what follows the header, to the end of the datagram. -/
  start_eq : dg.start.val = v4HeaderLen w
  end_eq : dg.«end».val = v4TotalLength w
  /-- IP's delivery class agrees with the classifier on the endpoint record. -/
  classified : dg.endpoints.delivery dg.link dg.directed_broadcast = ok dg.delivery
  received : ∃ spec interfaces, Received4Read c e4 e6 g4 g6 w link dg spec interfaces

/-- The host reads its address table only for a datagram that did not come to one address of its own. -/
theorem datagram_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (hok : ConfigOk c e4 e6 g4 g6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : fictionet_proto_ip.ipv4.Header) (cast : v4.Cast4)
    (table : cast ≠ .Ours → ∃ s4, mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok s4 ∧
      host.v4_len.val ≤ s4.length ∧ s4.val.take host.v4_len.val = e4)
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
    obtain ⟨s28, hs28, hs28v⟩ := ok_of_spec (show h.source >>> 28#i32 ⦃ r => r.val = h.source.val / 2 ^ 28 ⦄ by
      step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
    have hsrc_nb : source4 w = natBytes 4 h.source.val := by
      have h4 : (source4 w).length = 4 := by simp [source4, slice]; omega
      rw [← natBytes_addr4 (source4 w) h4]; congr 1; simp only [addr4, BitVec.toNat_ofNat]
      have hbe : beNat (source4 w) 0 4 = h.source.val := by
        rw [hsrc]; unfold source4 v4Src be32
        simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        simp [List.getElem?_take, List.getElem?_drop]
      rw [hbe, Nat.mod_eq_of_lt (u32_lt h.source)]
    have hsh : singleHost4 (hostOf c e4 e6 g4 g6) (source4 w) =
        ((s24 != 0#u32) && (s28 != 15#u32)) := by
      have hvs := validSource4_fields haddr.valid_source
      unfold singleHost4
      simp only [hvs.not_limited, hvs.not_link_local_broadcast, hvs.not_broadcast, hvs.not_multicast, hvs.not_loopback,
        Bool.not_false, Bool.and_true]
      rw [hsrc_nb]
      have hb0 : byteAt (natBytes 4 h.source.val) 0 = h.source.val / 2 ^ 24 := by
        have := u32_lt h.source; simp [natBytes, byteAt]; omega
      have hE : classE4 (natBytes 4 h.source.val) = (s28 == 15#u32) := by
        have hlt := u32_lt h.source
        apply Bool.eq_iff_iff.mpr
        rw [classE4_natBytes, beq_iff_eq]
        constructor
        · intro h15
          apply UScalar.eq_of_val_eq
          rw [hs28v]
          change _ = 15
          omega
        · intro e
          have v := congrArg UScalar.val e
          rw [hs28v] at v
          change _ = 15 at v
          omega
      have e1 : (byteAt (natBytes 4 h.source.val) 0 != 0) = (s24 != 0#u32) := by
        rw [hb0, ← hs24v]
        by_cases hz : s24 = 0#u32
        · subst hz; decide
        · have hnz : s24.val ≠ 0 := fun h0 => hz (UScalar.eq_of_val_eq (by rw [h0]; rfl))
          rw [bne_iff_ne.mpr hnz, bne_iff_ne.mpr hz]
      rw [e1, hE]
      rfl
    have hmay_eq : mayReport4 (hostOf c e4 e6 g4 g6) w (castOf link) =
        (!(broadcastTo4 (hostOf c e4 e6 g4 g6) (natBytes 4 h.destination.val)) &&
         !(multicast4 (natBytes 4 h.destination.val)) &&
         (castOf link == .unicast) && (s24 != 0#u32) && (s28 != 15#u32)) := by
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
      | Unicast =>
        exact ⟨(s24 != 0#u32) && (s28 != 15#u32), by simp [hs24, hs28], by rw [hmay_eq, hbf, hmf]; rfl⟩
      | Multicast => exact ⟨false, by simp [hs24, hs28], by rw [hmay_eq, hbf, hmf]; rfl⟩
      | Broadcast => exact absurd rfl hnl
    | Broadcast =>
      obtain ⟨_, hbi, _⟩ := hbc.mp rfl
      have hbt : broadcastTo4 (hostOf c e4 e6 g4 g6) (natBytes 4 h.destination.val) = true :=
        (broadcastTo4_hostOf_iff c e4 e6 g4 g6 h.destination).mpr hbi
      cases link <;> exact ⟨false, by simp [hs24, hs28], by simp [hmay_eq, hbt]⟩
    | Multicast =>
      have hmt : multicast4 (natBytes 4 h.destination.val) = true := by
        rw [multicast4_natBytes]
        exact multicast_prefix rfl
      cases link <;> exact ⟨false, by simp [hs24, hs28], by simp [hmay_eq, hmt]⟩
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
      obtain ⟨s4, hs4, hs4le, hs4eq⟩ := table nofun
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
      source_directed_broadcast := false, from_outside := true, source_anycast := false,
      options_start := 20#u8, options_apart := 0#u16 }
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
    run := ?_, packet_eq := rfl, link_eq := rfl, start_eq := hhl_u32, end_eq := htl_u32,
    classified := classified, received :=
    ⟨specOf (destination4 w) sp, e4.map (fun e => natBytes 4 e.address.val),
      { spec_dest := hspec_ok, interface_addresses := hifaces, read := ?_ }⟩ }⟩
  · obtain ⟨_, hshift, hclass⟩ := datagram_source4_shift h.source
    unfold v4.datagram
    cases cast with
    | Not => exact absurd rfl hcast_ne
    | Acquiring => exact absurd rfl hcast_acq
    | Ours | Broadcast | Multicast =>
      cases link <;>
        simp [lift, hsp, hmr, dg, isBc, hshift, hclass, datagramDelivery4, options_at4]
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
        have notLimited : h.source.val ≠ 2 ^ 32 - 1 := fun e => by
          have m := (limited4_natBytes h.source).mpr e
          rw [← hsrc_nb, hvs.not_limited] at m
          cases m
        have notMulticast : h.source.val / 2 ^ 28 ≠ 14 := by
          rw [show (2 : Nat) ^ 28 = 268435456 by norm_num]
          exact notGroup
        have notAcquiring := IpLayerWireFacts.specific4_not_acquiring mem host _ sp hsp
        have ⟨four, from_, to_, tos⟩ := IpLayerWireFacts.datagram4_header_wire w hw pkt hpkt h hsrc hdst htos
        refine ⟨⟨four, from_, to_, tos, rfl, rfl⟩, classified,
          ?_, fun acquiring => absurd acquiring notAcquiring⟩
        rw [IpLayerWireFacts.source_class4_unicast h.source h.destination notLimited notMulticast]
        rfl }


end IpLayerV4
