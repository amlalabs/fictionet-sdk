import IpLayer.Lemmas.V4.Base.V4Send

/-! # IP layer proofs: V4 Base

This file: `acquired_spec`, `unaddressed4_arrive_spec`, `datagram_spec`, `errorQuote4_icmp4Message_ne`, `icmp4Meaning_cases`, `delivered4_some`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
open scoped Classical

/-- What `v4.acquired` does with a datagram taken while acquiring an address: its run, the
receive event `u` it refines, and its arrival `a`. -/
structure AcquiredPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb)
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
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb) (h : fictionet_proto_ip.ipv4.Header)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (addresses : Slice Cidr4)
    (read : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok addresses)
    (fits : host.v4_len.val ≤ addresses.length)
    (list : addresses.val.take host.v4_len.val = e4)
    (acquiring : Bool)
    (mode : acquiring = (match host.acquiring4 with | .No => false | .OnLink => true))
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (taken : v4.taken p = ok (some h))
    (ordinary : ¬ Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link)) :
    ∃ a u, AcquiredPost mem host c e4 e6 g4 g6 acquiring link p a u := by
  obtain ⟨r, run, valid⟩ := ok_of_spec (taken_spec p)
  rw [taken, Result.ok.injEq] at run
  subst r
  obtain ⟨hw, clean, _, ⟨d, meaning, _⟩, headerLen, totalLen, _, _, _, mf, fo, _, pr, src, dst⟩ := valid
  let w := wire p.val
  let cfg := hostOf c e4 e6 g4 g6
  change WellFormed4 w at hw
  change h.total_len.val = v4TotalLength w at totalLen
  have gate := acquired4_gate mem host h link addresses read fits
  have accept := acquired4_accepted mem host h c e4 e6 g4 g6 addresses read fits list acquiring
    mode link w hw clean d meaning ordinary src dst pr mf fo
  have ordinaryDrop : Recv4 cfg w (castOf link) .none true := fun a => ordinary a.1.2.2.1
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
    rw [ran, Result.ok.injEq] at gate
    symm at gate
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', list] at gate
    obtain ⟨⟨_, _, udp, _, _, validDest, _, _, _, _⟩, scanClear⟩ := gate
    simp only [List.any_eq_false, acquisitionBroadcast, decide_eq_true_eq] at scanClear
    have slen : 20 ≤ w.length := hw.1
    have hdlen : (destination4 w).length = 4 := by simp [destination4, slice]; omega
    have hslen : (source4 w).length = 4 := by simp [source4, slice]; omega
    have hdBits : addr4 (destination4 w) = h.destination.bv := addr4_from_header w 16 h.destination dst
    have hsBits : addr4 (source4 w) = h.source.bv := addr4_from_header w 12 h.source src
    have dstB : cfg.broadcast4 (destination4 w) = false := by
      apply Bool.eq_false_iff.mpr
      change ¬ (hostOf c e4 e6 g4 g6).broadcast4 (destination4 w) = true
      rw [← natBytes_addr4 _ hdlen, hdBits, UScalar.bv_toNat, broadcast4_hostOf_iff]
      rintro ⟨e, isMember, short, hit⟩
      exact scanClear e isMember ⟨short, Or.inr hit⟩
    have srcB : cfg.broadcast4 (source4 w) = false := by
      apply Bool.eq_false_iff.mpr
      change ¬ (hostOf c e4 e6 g4 g6).broadcast4 (source4 w) = true
      rw [← natBytes_addr4 _ hslen, hsBits, UScalar.bv_toNat, broadcast4_hostOf_iff]
      rintro ⟨e, isMember, short, hit⟩
      exact scanClear e isMember ⟨short, Or.inl hit⟩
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
        exact hw.2.2.2.2.1.trans (wire_length p.val).le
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
      interfaces hw pktWire headerLen totalLen (by simp [dstB, notZero]) srcB
    have upper : cfg.upper4 17 = true := rfl
    let received := { received4 cfg w (castOf link) none interfaces with replyAllowed := false }
    refine ⟨.Up (.Upward (.Transport h.protocol dg)), .transport 17 received, {
      run := ?_,
      recv := Or.inr ⟨⟨takes, upper⟩, rfl, interfaces, ifaceOk, rfl⟩,
      outcome := Or.inr ⟨_, rfl, ⟨udp, dgRead⟩, ?_⟩ }⟩
    · unfold v4.acquired
      simp only [taken, bind_ok, ran, Bool.true_eq, ↓reduceIte]
      rw [pktRun, bind_ok, dgRun, bind_ok]
    · intro proto dat eq
      injection eq with eq
      injection eq with _ eq
      subst dat
      have minLen : 20 ≤ v4TotalLength w := by have := hw.2.2.1; have := hw.2.2.2.1; omega
      rw [dgPkt]
      refine ⟨by omega, ?_⟩
      rw [pktWire]
      unfold datagram4 byteAt
      rw [List.getElem?_take_of_lt (by omega)]
      exact hw.2.1

/-- What `v4.arrive` does with a datagram addressed to no one here: its run, the step of the
whole host it refines (receiving `u`), and its arrival `a`. -/
structure UnaddressedArrivePost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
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
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (h : fictionet_proto_ip.ipv4.Header)
    (q : Whole.State)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (addresses : Slice Cidr4)
    (read : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref s.host.v4 = ok addresses)
    (fits : s.host.v4_len.val ≤ addresses.length)
    (list : addresses.val.take s.host.v4_len.val = e4)
    (mode : q.acquiring4 = (match s.host.acquiring4 with | .No => false | .OnLink => true))
    (now : U64) (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (taken : v4.taken p = ok (some h))
    (addressed : v4.Host.addressed4 mem s.host h.source h.destination link = ok .Not)
    (ordinary : ¬ Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link)) :
    ∃ a u, UnaddressedArrivePost mem s q c e4 e6 g4 g6 now link p a u := by
  let cfg := hostOf c e4 e6 g4 g6
  let w := wire p.val
  have receiveStep (u : FictionetSpec.Ip.Host.Upward)
      (recv : Recv4WithAcquiring cfg q.acquiring4 w (castOf link) u true) :
      Whole.Step cfg ipChoices q (.recv4 w (castOf link) u) q :=
    ⟨recv, fun icmp => ordinary icmp.2.2.2.1,
      fun frag => absurd frag.2.2.1 ordinary, rfl⟩
  cases flag : s.host.acquiring4 with
  | No =>
    have modeOff : q.acquiring4 = false := by simpa only [flag] using mode
    have recv : Recv4WithAcquiring cfg q.acquiring4 w (castOf link) .none true := by
      rw [modeOff, recv4WithAcquiring_disabled]
      exact fun regular => ordinary regular.1.2.2.1
    refine ⟨.Done, .none, { run := ?_, step := receiveStep .none recv, outcome := Or.inl ⟨rfl, rfl⟩ }⟩
    have unchanged : { s.host with acquiring4 := .No } = s.host := by rw [← flag]
    unfold v4.arrive
    simp only [taken, addressed, flag, bind_ok, Bool.true_eq, ↓reduceIte]
    change ok (fictionet_core.layer.Arrival.Done, { s with host := { s.host with acquiring4 := .No } }) = _
    rw [unchanged]
  | OnLink =>
    obtain ⟨a, u, acquired⟩ := acquired_spec mem s.host h c e4 e6 g4 g6
      addresses read fits list q.acquiring4 mode link p taken ordinary
    have run := acquired.run
    refine ⟨a, u, { run := ?_, step := receiveStep u acquired.recv, outcome := acquired.outcome }⟩
    have unchanged : { s.host with acquiring4 := .OnLink } = s.host := by rw [← flag]
    unfold v4.arrive
    simp only [taken, addressed, flag, bind_ok, Bool.true_eq, ↓reduceIte]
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
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb) (h : fictionet_proto_ip.ipv4.Header) (cast : v4.Cast4)
    (link : fictionet_interface_packets.LinkCast) (pkt : Slice U8) (w : List UInt8)
    (dg : fictionet_interface_datagrams.Datagram (Slice U8)) : Prop where
  run : v4.datagram mem host h cast link pkt = ok dg
  packet_eq : dg.packet = pkt
  link_eq : dg.link = link
  received : ∃ spec interfaces, Received4Read c e4 e6 g4 g6 w link dg spec interfaces

theorem datagram_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (hok : ConfigOk c e4 e6 g4 g6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb) (s4 : Slice Cidr4)
    (hs4 : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok s4)
    (hs4le : host.v4_len.val ≤ s4.length) (hs4eq : s4.val.take host.v4_len.val = e4)
    (h : fictionet_proto_ip.ipv4.Header) (cast : v4.Cast4)
    (link : fictionet_interface_packets.LinkCast) (pkt : Slice U8)
    (w : List UInt8) (hw : WellFormed4 w) (hwh : Whole4 w) (hp1 : v4Protocol w ≠ 1)
    (hpkt : wire pkt.val = datagram4 w)
    (hhl : h.header_len.val = v4HeaderLen w) (htl : h.total_len.val = v4TotalLength w)
    (hsrc : h.source.val = v4Src w) (hdst : h.destination.val = v4Dst w)
    (hcast_ne : cast ≠ .Not) (hcast_acq : cast ≠ .Acquiring)
    (haddr : Addressed4 (hostOf c e4 e6 g4 g6) w (castOf link))
    (hours : cast = .Ours ↔ Addressed4 (hostOf c e4 e6 g4 g6) w (castOf link) ∧ IsLocal4 e4 h.destination ∧ link ≠ .Broadcast)
    (hbc : cast = .Broadcast ↔ Addressed4 (hostOf c e4 e6 g4 g6) w (castOf link) ∧ IsBcast4 e4 h.destination ∧ ¬ IsLocal4 e4 h.destination) :
    ∃ dg, Datagram4Post mem c e4 e6 g4 g6 host h cast link pkt w dg := by
  have hdir_nm : ∀ e ∈ e4, e.«prefix».val < 31 → (directed e).toNat ≠ 4294967295 :=
    fun e he hp => (hok.addrs4_ok e he).2.2.2.2.1 hp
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
  have htl_le : v4TotalLength w ≤ w.length := hw.2.2.2.2.1
  have h20_le : 20 ≤ v4TotalLength w := by have := hw.2.2.1; have := hw.2.2.2.1; omega
  have hhl_le : v4HeaderLen w ≤ v4TotalLength w := hw.2.2.2.1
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
    have hdst_nb : destination4 w = natBytes 4 h.destination.val := by
      have h4 : (destination4 w).length = 4 := by simp [destination4, slice]; omega
      rw [← natBytes_addr4 (destination4 w) h4]; congr 1; simp only [addr4, BitVec.toNat_ofNat]
      have hbe : beNat (destination4 w) 0 4 = h.destination.val := by
        rw [hdst]; unfold destination4 v4Dst be32
        simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        simp [List.getElem?_take, List.getElem?_drop]
      rw [hbe, Nat.mod_eq_of_lt (u32_lt h.destination)]
    have hsh : singleHost4 (hostOf c e4 e6 g4 g6) (source4 w) = (s24 != 0#u32) := by
      have hvs := haddr.2.1
      unfold validSource4 at hvs
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hvs
      unfold singleHost4
      simp only [hvs.1.1.1.1, hvs.1.1.1.2, hvs.1.1.2, hvs.1.2, hvs.2, Bool.not_false, Bool.and_true]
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
          · have := hours.mpr ⟨haddr, hl, hlb⟩; cases this
        have hnb : ¬ IsBcast4 e4 h.destination := by
          intro hb; have := hbc.mpr ⟨haddr, hb, hnl⟩; cases this
        rcases hd_dest.2 with hl | hb | hm
        · exact absurd hl hnl
        · exact absurd hb hnb
        · rw [multicast4_natBytes]; exact hgroup4_mc h.destination hm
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
    have hvs := haddr.2.1
    unfold validSource4 at hvs
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hvs
    exact hvs.1.1.1.2
  have hifaces : InterfaceAddresses (hostOf c e4 e6 g4 g6) false (e4.map (fun e => natBytes 4 e.address.val)) := by
    intro a; simp only [Bool.false_eq_true, ↓reduceIte, hostOf_local4, List.any_eq_true, List.mem_map, beq_iff_eq]
    exact ⟨fun ⟨e, he, ha⟩ => ⟨e, he, ha.symm⟩, fun ⟨e, he, ha⟩ => ⟨e, he, ha.symm⟩⟩
  let dg : fictionet_interface_datagrams.Datagram (Slice U8) :=
    { packet := pkt, start := UScalar.cast .U32 h.header_len, «end» := UScalar.cast .U32 h.total_len,
      specific := sp, link := link, reply_allowed := mr,
      directed_broadcast := (isBc && (h.destination != core.num.U32.MAX)),
      source_directed_broadcast := false, from_outside := true, source_anycast := false }
  refine ⟨dg, {
    run := ?_, packet_eq := rfl, link_eq := rfl, received :=
    ⟨specOf (destination4 w) sp, e4.map (fun e => natBytes 4 e.address.val),
      { spec_dest := hspec_ok, interface_addresses := hifaces, read := ?_ }⟩ }⟩
  · unfold v4.datagram
    cases cast with
    | Not => exact absurd rfl hcast_ne
    | Acquiring => exact absurd rfl hcast_acq
    | Ours | Broadcast | Multicast =>
      simp only [bind_ok, lift, hsp, hmr, dg, isBc, Bool.false_eq_true, ↓reduceIte]
  · unfold ReadDatagram4 received4; simp only [dg]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial, ?_, trivial, trivial⟩
    · rw [hpkt, hsrc_w]
    · rw [hpkt, hdst_w]
    · rw [hpkt, hdst_w]
    · rw [hpkt, hhl_u32, htl_u32, hpay_w]
    · rw [hpkt, hopt_w]
    · rw [hpkt, htos_w]
    · exact hmr_eq.symm
    · exact hdir_eq
    · exact hsdb

/-! ## `v4.message_of` and `v4.quoted` -/

theorem errorQuote4_icmp4Message_ne (m : Bytes)
    (h3 : byteAt m 0 ≠ 3) (h11 : byteAt m 0 ≠ 11) (h12 : byteAt m 0 ≠ 12) :
    errorQuote4 (icmp4Message m) = none := by
  unfold icmp4Message errorQuote4
  generalize byteAt m 0 = t at h3 h11 h12 ⊢
  match t with
  | 0 | 1 | 2 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 13 | 14 | 15 | 16 | _ + 17 => rfl
  | 3 => exact absurd rfl h3
  | 11 => exact absurd rfl h11
  | 12 => exact absurd rfl h12

theorem icmp4Meaning_cases (m : Bytes) (x : Icmp4Message) (h : icmp4Meaning m = some x) :
    4 ≤ m.length ∧
    match x with
    | .echoReply c .. => 8 ≤ m.length ∧ byteAt m 0 = 0 ∧ c.toNat = byteAt m 1
    | .destinationUnreachable c _ q => 8 ≤ m.length ∧ byteAt m 0 = 3 ∧ c.toNat = byteAt m 1 ∧ q = m.drop 8
    | .sourceQuench c q => 8 ≤ m.length ∧ byteAt m 0 = 4 ∧ c.toNat = byteAt m 1 ∧ q = m.drop 8
    | .redirect c g q => 8 ≤ m.length ∧ byteAt m 0 = 5 ∧ c.toNat = byteAt m 1 ∧ g = BitVec.ofNat 32 (be32 m 4) ∧ q = m.drop 8
    | .echo c .. => 8 ≤ m.length ∧ byteAt m 0 = 8 ∧ c.toNat = byteAt m 1
    | .timeExceeded c q => 8 ≤ m.length ∧ byteAt m 0 = 11 ∧ c.toNat = byteAt m 1 ∧ q = m.drop 8
    | .parameterProblem c _ q => 8 ≤ m.length ∧ byteAt m 0 = 12 ∧ c.toNat = byteAt m 1 ∧ q = m.drop 8
    | .timestamp .. => 8 ≤ m.length ∧ byteAt m 0 = 13
    | .timestampReply .. => 8 ≤ m.length ∧ byteAt m 0 = 14
    | .informationRequest .. => 8 ≤ m.length ∧ byteAt m 0 = 15
    | .informationReply .. => 8 ≤ m.length ∧ byteAt m 0 = 16
    | .unknown ty .. => ty.toNat = byteAt m 0 ∧ byteAt m 0 ≠ 0 ∧ byteAt m 0 ≠ 3 ∧ byteAt m 0 ≠ 4 ∧
        byteAt m 0 ≠ 5 ∧ byteAt m 0 ≠ 8 ∧ byteAt m 0 ≠ 11 ∧ byteAt m 0 ≠ 12 ∧ byteAt m 0 ≠ 13 ∧
        byteAt m 0 ≠ 14 ∧ byteAt m 0 ≠ 15 ∧ byteAt m 0 ≠ 16 := by
  have hmin4 : 4 ≤ icmp4MinLength (icmpType m) := by
    unfold icmp4MinLength; split <;> [omega; split <;> omega]
  unfold icmp4Meaning at h
  by_cases hlt : m.length < icmp4MinLength (icmpType m)
  · simp [hlt] at h
  simp only [hlt, ↓reduceIte] at h
  have hge_min : icmp4MinLength (icmpType m) ≤ m.length := by omega
  refine ⟨by omega, ?_⟩
  have hcode : (BitVec.ofNat 8 (icmpCode m)).toNat = byteAt m 1 := by
    unfold icmpCode; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Ipv4Decode.byteAt_lt m 1)]
  have htype_b : (BitVec.ofNat 8 (icmpType m)).toNat = byteAt m 0 := by
    unfold icmpType; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Ipv4Decode.byteAt_lt m 0)]
  unfold icmpType at h hge_min
  by_cases h0 : byteAt m 0 = 0
  · simp only [h0, ↓reduceIte, Option.some.injEq] at h; cases h
    exact ⟨by simp [icmp4MinLength, h0] at hge_min; omega, h0, hcode⟩
  simp only [h0, ↓reduceIte] at h
  by_cases h3 : byteAt m 0 = 3
  · simp only [h3, ↓reduceIte, Option.some.injEq] at h; cases h
    exact ⟨by simp [icmp4MinLength, h3] at hge_min; omega, h3, hcode, rfl⟩
  simp only [h3, ↓reduceIte] at h
  by_cases h4 : byteAt m 0 = 4
  · simp only [h4, ↓reduceIte, Option.some.injEq] at h; cases h
    exact ⟨by simp [icmp4MinLength, h4] at hge_min; omega, h4, hcode, rfl⟩
  simp only [h4, ↓reduceIte] at h
  by_cases h5 : byteAt m 0 = 5
  · simp only [h5, ↓reduceIte, Option.some.injEq] at h; cases h
    exact ⟨by simp [icmp4MinLength, h5] at hge_min; omega, h5, hcode, rfl, rfl⟩
  simp only [h5, ↓reduceIte] at h
  by_cases h8 : byteAt m 0 = 8
  · simp only [h8, ↓reduceIte, Option.some.injEq] at h; cases h
    exact ⟨by simp [icmp4MinLength, h8] at hge_min; omega, h8, hcode⟩
  simp only [h8, ↓reduceIte] at h
  by_cases h11 : byteAt m 0 = 11
  · simp only [h11, ↓reduceIte, Option.some.injEq] at h; cases h
    exact ⟨by simp [icmp4MinLength, h11] at hge_min; omega, h11, hcode, rfl⟩
  simp only [h11, ↓reduceIte] at h
  by_cases h12 : byteAt m 0 = 12
  · simp only [h12, ↓reduceIte, Option.some.injEq] at h; cases h
    exact ⟨by simp [icmp4MinLength, h12] at hge_min; omega, h12, hcode, rfl⟩
  simp only [h12, ↓reduceIte] at h
  by_cases h13 : byteAt m 0 = 13
  · simp only [h13, ↓reduceIte, Option.some.injEq] at h; cases h
    exact ⟨by simp [icmp4MinLength, h13] at hge_min; omega, h13⟩
  simp only [h13, ↓reduceIte] at h
  by_cases h14 : byteAt m 0 = 14
  · simp only [h14, ↓reduceIte, Option.some.injEq] at h; cases h
    exact ⟨by simp [icmp4MinLength, h14] at hge_min; omega, h14⟩
  simp only [h14, ↓reduceIte] at h
  by_cases h15 : byteAt m 0 = 15
  · simp only [h15, ↓reduceIte, Option.some.injEq] at h; cases h
    exact ⟨by simp [icmp4MinLength, h15] at hge_min; omega, h15⟩
  simp only [h15, ↓reduceIte] at h
  by_cases h16 : byteAt m 0 = 16
  · simp only [h16, ↓reduceIte, Option.some.injEq] at h; cases h
    exact ⟨by simp [icmp4MinLength, h16] at hge_min; omega, h16⟩
  simp only [h16, ↓reduceIte, Option.some.injEq] at h; cases h
  exact ⟨htype_b, h0, h3, h4, h5, h8, h11, h12, h13, h14, h15, h16⟩

/-- A delivered IPv4 quote names its quoted protocol. -/
theorem delivered4_some {q : Bytes} {pr : Nat} (h : deliveredQuotedProtocol4 q = some pr) :
    quotedProtocol q = some pr := by
  unfold deliveredQuotedProtocol4 at h
  cases hq : quotedProtocol q with
  | none => rw [hq] at h; cases h
  | some p =>
    rw [hq] at h
    by_cases he : quotedTransportEligible q p (v4HeaderLen q) = true
    · simp [Option.filter, he] at h; rw [h]
    · simp [Option.filter, he] at h

/-- A quote whose transport part is eligible is delivered under its quoted protocol. -/
private theorem delivered4_of_eligible {q : Bytes} {pr : Nat} (hq : quotedProtocol q = some pr)
    (he : quotedTransportEligible q pr (v4HeaderLen q) = true) : deliveredQuotedProtocol4 q = some pr := by
  unfold deliveredQuotedProtocol4; rw [hq]; simp [Option.filter, he]

/-- A TCP quote with fewer than eight octets after its header is not delivered. -/
private theorem delivered4_tcp_short {q : Bytes} {p len hdr i6 : Nat}
    (hq : quotedProtocol q = some p) (hp : p = 6) (hlen : len = q.length)
    (hhdr : hdr = min (v4Ihl q * 4) q.length) (hi6 : i6 = len - hdr) (hlt : i6 < (8#usize : Usize).val) :
    deliveredQuotedProtocol4 q = none := by
  have h8 : (8#usize : Usize).val = 8 := rfl
  unfold deliveredQuotedProtocol4 quotedTransportEligible v4HeaderLen
  rw [hq, hp]
  have hn : ¬ (v4Ihl q * 4 + 8 ≤ q.length) := by omega
  simp [Option.filter, hn]

/-- A TCP quote with eight octets after its header is delivered. -/
private theorem delivered4_tcp_long {q : Bytes} {p len hdr i6 : Nat}
    (hq : quotedProtocol q = some p) (hp : p = 6) (hlen : len = q.length)
    (hhdr : hdr = min (v4Ihl q * 4) q.length) (hi6 : i6 = len - hdr) (hge : ¬ i6 < (8#usize : Usize).val) :
    deliveredQuotedProtocol4 q = some p := by
  have h8 : (8#usize : Usize).val = 8 := rfl
  apply delivered4_of_eligible hq
  unfold quotedTransportEligible v4HeaderLen
  rw [hp]
  have hy : v4Ihl q * 4 + 8 ≤ q.length := by omega
  simp [hy]

/-- A quote of any protocol but TCP is delivered. -/
private theorem delivered4_not_tcp {q : Bytes} {p : Nat}
    (hq : quotedProtocol q = some p) (hp : p ≠ 6) : deliveredQuotedProtocol4 q = some p := by
  apply delivered4_of_eligible hq
  unfold quotedTransportEligible
  simp [hp]

theorem quoted_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (hok : ConfigOk c e4 e6 g4 g6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb) (s4 : Slice Cidr4)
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
      | some up =>
          ∃ pr spec te,
            deliveredQuotedProtocol4 q = some pr ∧ pr ≠ 1 ∧
            SpecDest (hostOf c e4 e6 g4 g6) false (destination4 w) spec ∧
            (∃ pr8 : U8, pr8.val = pr ∧ up = .Upward (.Error pr8 te)) ∧
            ReadUp4 up (.upward (.error pr (error4 w spec q))) ⦄ := by
  have hgroup4_mc : ∀ x, IsGroup4 g4 x → x.val / 2 ^ 28 = 14 := by
    intro x hx; rcases hx with h1 | h2
    · omega
    · exact (hok.groups4_ok x h2).1
  have hdl : d.length = w.length := by rw [hw_eq, wire_length]
  have hhl_tl : v4HeaderLen w ≤ v4TotalLength w := hw.2.2.2.1
  have htl_d : v4TotalLength w ≤ w.length := hw.2.2.2.2.1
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
  have h20 : 20 ≤ w.length := hw.1
  have hhl_ge20 : 20 ≤ h.header_len.val := by
    rw [hhl]; unfold v4HeaderLen; have := hw.2.2.1; omega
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
    rw [hpkt_w]; unfold byteAt; rw [List.getElem?_take_of_lt (by omega)]; exact hw.2.1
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
  have hfinish : ∀ sp' : fictionet_interface_datagrams.Specific, sp' = sp →
      deliveredQuotedProtocol4 ((payload4 w).drop 8) = some proto.val →
      let te : fictionet_interface_datagrams.Errored (Slice U8) :=
        { packet := hs_pkt,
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
      (∃ pr spec te',
        deliveredQuotedProtocol4 ((payload4 w).drop 8) = some pr ∧ pr ≠ 1 ∧
        SpecDest (hostOf c e4 e6 g4 g6) false (destination4 w) spec ∧
        (∃ pr8 : U8, pr8.val = pr ∧ up = .Upward (.Error pr8 te')) ∧
        ReadUp4 up (.upward (.error pr (error4 w spec ((payload4 w).drop 8))))) := by
    intro sp' hsp' hdq
    subst hsp'
    refine ⟨proto.val, specOf (destination4 w) sp', _, hdq, hp1_ne, hsp_ok, ⟨proto, rfl, rfl⟩, rfl, ?_⟩
    unfold ReadError4 error4 control4
    dsimp only
    rw [hi1_v, hi3_v, hi4_v, hpkt_len, hsrc_w', hdst_w', hhdr_w', hpay_w', hoh_w', hqd_w']
    exact ⟨hhl_ge20, by omega, by omega, rfl, hb0_w', rfl, rfl, rfl, httl.symm, rfl,
      rfl, rfl, rfl, hproto_w, rfl, rfl, rfl⟩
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
      rw [hpkt_op, bind_ok, hi2_op, bind_ok]
      have hdq := delivered4_tcp_long hqp hpv hlq hhdr_v hi6_v hlt8
      cases hcc : arrived.cast with
      | Not => exact absurd hcc hcast_ne
      | Ours | Broadcast | Multicast | Acquiring =>
        rw [hcc] at hsp_eval; simp only [bind_ok] at hsp_eval
        simp only [bind_ok, hsp_eval, WP.spec_ok]
        exact hfinish sp rfl hdq
  · have htcp' : (proto = fictionet_proto_ip.ip.protocol.TCP) = False := eq_false htcp
    simp only [htcp', ↓reduceIte]
    rw [hpkt_op, bind_ok, hi2_op, bind_ok]
    have hdq := delivered4_not_tcp hqp (fun h6 => htcp (UScalar.eq_of_val_eq (by rw [h6, hp6])))
    cases hcc : arrived.cast with
    | Not => exact absurd hcc hcast_ne
    | Ours | Broadcast | Multicast | Acquiring =>
      rw [hcc] at hsp_eval; simp only [bind_ok] at hsp_eval
      simp only [bind_ok, hsp_eval, WP.spec_ok]
      exact hfinish sp rfl hdq

end IpLayerV4
