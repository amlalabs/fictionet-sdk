import RouterProofs.Contained.Link.PlacesEthEmitNd
import LinkLayer.Effect.WriteRequest
import LinkLayer.Effect.PopOwed

/-! # Ethernet `Link::emit` (`owed`, `write_request`) and `places_prepare_eth` on `Places`

Proves:
1. Exact ARP wire-octet lemma `places_write_arp_octets` for `Link::write_arp` on `PLink`.
2. Containment and `PlacesLinkStateRel` preservation for owed-frame emission
   (`Owed.Arp` and `Owed.Nd`) and ARP request emission (`Link::write_request`).
3. Top-level Ethernet `Link::prepare` + `Link::emit` containment theorem. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link RouterAccept
open RouterProofs.Effect.Places (PLink)
open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Contained.Link

/-! ## 1. `Link::write_arp` exact octet lemma on `PLink` -/

/-- `Link::write_arp` on a 60-byte buffer writes the exact Ethernet header,
28-byte ARP packet, and 18-byte zero padding matching `RouterAccept.arp`. -/
theorem places_write_arp_octets (s : PLink) (arp : ArpOut) (out : Slice U8)
    (hlen : out.length = 60) :
    let toArr : Std.Array U8 6#usize := if arp.operation = 1#u16 then BROADCAST else arp.target_link
    ∃ out', Link.write_arp Effect.Places.placesMem s arp out = ok out' ∧
      out'.length = 60 ∧
      out'.val =
        ether toArr.val s.address.val 0x0806 ++
        RouterAccept.arp arp.operation.val s.address.val (core.num.U32.to_be_bytes arp.sender).val
          arp.target_link.val (core.num.U32.to_be_bytes arp.target).val ++
        padding 42 := by
  intro toArr
  unfold Link.write_arp
  have hto_eq : (if arp.operation = 1#u16 then ok BROADCAST else ok arp.target_link) = ok toArr := by
    by_cases h : arp.operation = 1#u16 <;> simp [toArr, h]
  rw [hto_eq, Std.bind_ok]
  obtain ⟨out1, hout1, hout1v, hout1l⟩ := LinkLayerNdWire.write_header_spec out toArr s.address ARP (by omega)
  rw [hout1, Std.bind_ok]; simp only [lift, Std.bind_ok]
  let spa := core.num.U32.to_be_bytes arp.sender
  let tpa := core.num.U32.to_be_bytes arp.target
  let req : fictionet_proto_link.arp.Request :=
    { hardware := 1#u16, protocol := IPV4, operation := arp.operation,
      sender_hardware := s.address.to_slice, sender_protocol := spa.to_slice,
      target_hardware := arp.target_link.to_slice, target_protocol := tpa.to_slice }
  let pkt : _root_.Link.Arp.Packet :=
    ⟨1, 0x0800, arp.operation.val, s.address.val.map _root_.Link.ofWire,
      spa.val.map _root_.Link.ofWire, arp.target_link.val.map _root_.Link.ofWire,
      tpa.val.map _root_.Link.ofWire⟩
  have hpkt_eq : (⟨req.hardware.val, req.protocol.val, req.operation.val,
      req.sender_hardware.val.map _root_.Link.ofWire, req.sender_protocol.val.map _root_.Link.ofWire,
      req.target_hardware.val.map _root_.Link.ofWire, req.target_protocol.val.map _root_.Link.ofWire⟩ :
      _root_.Link.Arp.Packet) = pkt := by
    simp only [req, pkt, LinkEffect.ipv4_eq, Array.val_to_slice]; rfl
  have hwf : _root_.Link.Arp.WellFormed pkt := by
    refine ⟨?_, ?_, ?_, ?_, by simp [pkt], by simp [pkt], ?_⟩
    · simp [pkt, s.address.property, arp.target_link.property]
    · simp [pkt, spa.property, tpa.property]
    · simp [pkt, s.address.property]
    · simp [pkt, spa.property]
    · have := arp.operation.hBounds; simp [UScalarTy.numBits] at this; exact this
  obtain ⟨encOut, henc, henc_spec⟩ := LinkRfc.arp_encode_rfc req
  rw [hpkt_eq] at henc_spec; rw [henc, Std.bind_ok]
  cases encOut with
  | none => exact absurd ⟨hwf, rfl⟩ (henc_spec (_root_.Link.Arp.bytes pkt))
  | some emitter =>
    obtain ⟨_, ⟨-, rfl⟩, R, hR0, hRstep⟩ := henc_spec
    obtain ⟨i42, hha, hi42v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := HEADER) (y := ARP_LEN) (by simp [LinkEffect.header_eq, ARP_LEN]; scalar_tac))
    have hi42 : i42.val = 42 := by simp [LinkEffect.header_eq, ARP_LEN] at hi42v; exact hi42v
    have hout1_len : out1.val.length = 60 := by rw [← Slice.length]; omega
    obtain ⟨⟨s5, back1⟩, hidx1, _, hs5_len_eq, hback1⟩ := LinkStationSend.ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
        { start := HEADER, «end» := i42 } out1
        (by simp [LinkEffect.header_eq]; omega) (by simp [Slice.length, hout1_len]; omega))
    obtain ⟨n, done, e', s6, hemit, hn, hs6v, -, -⟩ := hRstep emitter _ hR0 s5
    have hbs_len : (_root_.Link.Arp.bytes pkt).length = 28 := by
      simp [_root_.Link.Arp.bytes, pkt, s.address.property, arp.target_link.property,
        spa.property, tpa.property, _root_.Link.u16]
    have hs5_len : s5.val.length = 28 := by
      have : s5.length = 28 := by simp [LinkEffect.header_eq, hi42] at hs5_len_eq; exact hs5_len_eq
      simpa [Slice.length] using this
    have hn28 : n.val = 28 := by rw [hn, hs5_len, List.length_map, hbs_len]; decide
    have hs6_eq : s6.val = (_root_.Link.Arp.bytes pkt).map _root_.Link.toWire := by
      rw [hs6v, hn28, List.take_of_length_le (by simp [hbs_len]),
        List.drop_of_length_le (by omega), List.append_nil]
    have hback1_val : (back1 s6).val = out1.val.take 14 ++ s6.val ++ out1.val.drop 42 := by
      rw [hback1 s6]
      have hss : (out1.setSlice! HEADER.val s6).val = out1.val.setSlice! HEADER.val s6.val := by simp [Slice.setSlice!]
      rw [hss, LinkStationSend.setSlice_eq out1.val s6.val HEADER.val
        (by simp [LinkEffect.header_eq, hs6_eq, hbs_len, hout1_len])]
      simp [LinkEffect.header_eq, hs6_eq, hbs_len]
    have hout2_len : (back1 s6).val.length = 60 := by rw [hback1_val, hs6_eq]; simp [hout1_len, hbs_len]
    obtain ⟨⟨s4, back2⟩, hidx2, hs4v, _, hback2⟩ := LinkStationSend.ok_of_spec
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec
        { start := i42 } (back1 s6) (by simp [Slice.length, hout2_len, hi42]))
    obtain ⟨s5', hfill, _, hs5'v⟩ := LinkStationSend.ok_of_spec
      (core.slice.Slice.fill.spec core.clone.CloneU8 s4 0#u8
        (by simp [core.clone.impls.CloneU8.clone, WP.spec_ok]))
    have hs4_len : s4.val.length = 18 := by rw [hs4v, List.length_drop, hout2_len, hi42]
    have hback2_val : (back2 s5').val = (back1 s6).val.take 42 ++ List.replicate 18 0#u8 := by
      rw [hback2 s5', hs5'v]
      have hs4l : s4.length = 18 := by simpa [Slice.length] using hs4_len
      rw [hs4l, hi42, LinkStationSend.setSlice_eq (back1 s6).val (List.replicate 18 0#u8) 42 (by simp [hout2_len])]
      simp [hout2_len]
    have htake14 : out1.val.take 14 = ether toArr.val s.address.val 0x0806 := by
      rw [hout1v, List.take_append_of_le_length (by simp [toArr.property, s.address.property, (core.num.U16.to_be_bytes ARP).property]),
        List.take_of_length_le (by simp [toArr.property, s.address.property, (core.num.U16.to_be_bytes ARP).property])]
      unfold ether
      rw [LinkStationSend.to_be16 ARP, show (ARP : U16).val = 0x0806 by simp [LinkEffect.arp_eq]]
    have htake42 : (back1 s6).val.take 42 = out1.val.take 14 ++ s6.val := by
      rw [hback1_val, List.take_append_of_le_length (by simp [hout1_len, hs6_eq, hbs_len]),
        List.take_of_length_le (by simp [hout1_len, hs6_eq, hbs_len])]
    have hs6_arp : s6.val = RouterAccept.arp arp.operation.val s.address.val spa.val arp.target_link.val tpa.val := by
      rw [hs6_eq]
      have hrt : ∀ l : Octets, (l.map _root_.Link.ofWire).map _root_.Link.toWire = l := fun l => by
        induction l with
        | nil => rfl
        | cons x xs ih => simp [_root_.Link.toWire, _root_.Link.ofWire, ih]
      have hu16 : ∀ n : Nat, (_root_.Link.u16 n).map _root_.Link.toWire = Wire.beBytes 2 n := fun n =>
        hrt (Wire.beBytes 2 n)
      have h64 : ([UInt8.ofNat (s.address.val.map _root_.Link.ofWire).length,
          UInt8.ofNat (spa.val.map _root_.Link.ofWire).length] : _root_.Link.Bytes).map _root_.Link.toWire =
          [6#u8, 4#u8] := by
        simp [s.address.property, spa.property]; decide
      unfold _root_.Link.Arp.bytes RouterAccept.arp
      simp only [pkt, List.map_append, hu16, h64, hrt, List.append_assoc]
    refine ⟨back2 s5', ?_, ?_, ?_⟩
    · change (do
        let out2 ← (do
          let i ← HEADER + ARP_LEN
          let (s5a, back1a) ← core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) out1 { start := HEADER, «end» := i }
          let (_, _, s6a) ← fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit.emit
            (fictionet_codec.emit.PutArray.Insts.Fictionet_codecEmitEmit 8#usize)
            (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
              fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit
              (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
                fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit
                (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
                  fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit
                  fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit))) emitter s5a
          ok (back1a s6a))
        let i ← HEADER + ARP_LEN
        let (s4a, back2a) ← core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8) out2 { start := i }
        let s5b ← core.slice.Slice.fill core.clone.CloneU8 s4a 0#u8
        ok (back2a s5b)) = ok (back2 s5')
      have hidx1' : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) out1 { start := HEADER, «end» := i42 } = ok (s5, back1) := hidx1
      have hidx2' : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8) (back1 s6) { start := i42 } = ok (s4, back2) := hidx2
      have hemit' : fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit.emit
          (fictionet_codec.emit.PutArray.Insts.Fictionet_codecEmitEmit 8#usize)
          (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
            fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit
            (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
              fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit
              (fictionet_codec.parse.Seq.Insts.Fictionet_codecEmitEmit
                fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit
                fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit))) emitter s5 = ok ((n, done), e', s6) := hemit
      rw [hha, Std.bind_ok, hidx1', Std.bind_ok, Std.uncurry_apply_pair, hemit', Std.bind_ok,
        Std.uncurry_apply_pair, Std.uncurry_apply_pair, Std.bind_ok, Std.bind_ok, hidx2',
        Std.bind_ok, Std.uncurry_apply_pair, hfill, Std.bind_ok]
    · simp only [Slice.length, hback2_val, List.length_append, List.length_take, hout2_len,
        List.length_replicate]; decide
    · rw [hback2_val, htake42, htake14, hs6_arp]; rfl

/-! ## 2. Owed-frame emission (`Owed.Arp` and `Owed.Nd`) on Ethernet -/

/-- Popping and emitting the head owed frame (`owed_len ≠ 0`) produces a valid
`LinkEmittedMove.answers` move and preserves `PlacesLinkStateRel`. -/
theorem places_emit_owed_eth {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {l l'' : PLink} {now : U64} {item : Owed} {out out' : Slice U8}
    (h : PlacesLinkStateRel p set v l) (heth : l.medium = .Ethernet) (hnow : l.now = now)
    (hms : now.val = v.ms)
    (hne : l.owed_len ≠ 0#usize)
    (hget : l.owed.val[l.owed_start.val]? = some item)
    (hlen_of : Link.owed_len_of Effect.Places.placesMem item = ok (UScalar.ofNatCore out.length (by
      have := out.property; scalar_tac)))
    (hinv'' : PlacesLinkInv l'') (hextra'' : Top.ExtraSettleInv l'')
    (hemit : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
      Effect.Places.placesMem l now out = ok (l'', out')) :
    out'.length = out.length ∧
    ∃ v', LinkEmittedMove p out'.val v v' ∧ PlacesLinkStateRel p set v' l'' := by
  have hemit_run := hemit
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit at hemit_run
  rw [places_advance_idem_of_now_eq hnow hms, Std.bind_ok, ite_eq_right hne] at hemit_run
  obtain ⟨⟨popped, l2⟩, hpop, hemit_run⟩ := Library.bind_ok_inv hemit_run
  simp only [Std.uncurry_apply_pair] at hemit_run
  have hpos : (0#usize).val < l.owed_len.val := by
    have : l.owed_len.val ≠ 0 := fun hz => hne (UScalar.eq_of_val_eq hz); scalar_tac
  obtain ⟨_, _, hl2_fr, hsplit_owed, hlist_l2, _⟩ :=
    places_pop_owed_list h.inv.owed_start_lt h.inv.owed_len_le hpos hpop
  have hpop_eq : popped = item := by
    cases (LinkEffect.pop_owed_effect Effect.Places.placesMem l 0#usize popped l2).mp hpop with
    | first _ asRef ringAt read _ _ =>
      change Array.Insts.CoreConvertAsRefSlice.as_ref l.owed = ok _ at asRef
      rw [LinkLayerState.array_as_ref_eq] at asRef; obtain rfl := Library.ok_inj asRef
      have h8len : Slice.len l.owed.to_slice = 8#usize :=
        UScalar.eq_of_val_eq (by rw [Slice.len_val, Slice.length, Array.val_to_slice, l.owed.property])
      rw [h8len] at ringAt
      obtain ⟨p0, hp0, hp0v⟩ := LinkLayerState.ring_at_spec l.owed_start 0#usize 8#usize
        h.inv.owed_start_lt (by decide)
      have hpeq := Library.ok_inj (ringAt.symm.trans hp0)
      have hps : p0 = l.owed_start := UScalar.eq_of_val_eq (by rw [hp0v]; simp [Nat.mod_eq_of_lt h.inv.owed_start_lt])
      rw [hpeq, hps] at read
      have hg := (places_slice_get_eq l.owed read).2
      rw [hget] at hg; exact (Option.some.inj hg).symm
    | later h0 => exact absurd rfl h0
  subst hpop_eq
  have hl2_eq_l'' : l'' = l2 := by
    cases popped with
    | Arp arp =>
      obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hemit_run
      exact (Library.ok_pair_inj hok).1.symm
    | Nd msg =>
      obtain ⟨_, _, hemit_run⟩ := Library.bind_ok_inv hemit_run
      obtain ⟨⟨_, _⟩, _, hemit_run⟩ := Library.bind_ok_inv hemit_run
      simp only [Std.uncurry_apply_pair] at hemit_run
      obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hemit_run
      exact (Library.ok_pair_inj hok).1.symm
  subst l''
  -- Split `PlacesOwedInv` at head element `popped`
  have howed_cons : owedList l = popped :: owedList l2 := by
    simpa only [show (0#usize).val = 0 from rfl, List.take_zero, List.nil_append, Nat.zero_add,
      hlist_l2] using hsplit_owed
  obtain ⟨qs, hqsub, hf2⟩ := h.owed_inv heth
  rw [howed_cons] at hf2
  cases hf2 with
  | @cons _ q _ qs_tail hmatch hf2_tail =>
    simp only [List.map_cons] at hqsub
    obtain ⟨before, others, howed_split, hsub_tail⟩ := sublist_filter_cons_split hqsub
    let v' : View R := { v with owed := before ++ others }
    have hst : v.Station p l.address.val := places_view_station_of_ethernet h.at_port h heth
    have hrel' : PlacesLinkStateRel p set v' l2 := by
      have hcoh := h.coh heth; have ho := h.own_inv heth; have hu := h.untested_inv heth
      have hw := h.wanted_inv heth; have ha := h.asked_inv heth; have hl := h.lookup_inv heth
      exact
        { at_port := h.at_port
          inv := hinv''
          extra := hextra''
          bare_quiet := fun hip => by rw [hl2_fr] at hip; rw [heth] at hip; cases hip
          bare_no_lookups := fun hip => by rw [hl2_fr] at hip; rw [heth] at hip; cases hip
          coh := fun _ =>
            ⟨by unfold HintCoherent; rw [hl2_fr]; exact hcoh.hint_coherent,
             by unfold NeighboursReaches; rw [hl2_fr]; exact hcoh.neighbours_reaches,
             by rw [hl2_fr]; exact hcoh.broadcasts_valid,
             by rw [hl2_fr]; exact hcoh.nd_failed_not_stale⟩
          medium_eq := by rw [hl2_fr]; exact h.medium_eq
          mtu_eq := by rw [hl2_fr]; exact h.mtu_eq
          nd_mtu_eq := by rw [hl2_fr]; exact h.nd_mtu_eq
          v6_resolved_reaches := fun _ a mac hr => h.v6_resolved_reaches heth a mac (by rw [hl2_fr] at hr; exact hr)
          dest_reaches := fun _ hop mac hd =>
            match hop with
            | .V4 a =>
              places_dest_v4_reaches_of_coherent hinv''
                ⟨by unfold HintCoherent; rw [hl2_fr]; exact hcoh.hint_coherent,
                 by unfold NeighboursReaches; rw [hl2_fr]; exact hcoh.neighbours_reaches,
                 by rw [hl2_fr]; exact hcoh.broadcasts_valid,
                 by rw [hl2_fr]; exact hcoh.nd_failed_not_stale⟩ a mac hd
            | .V6 a =>
              places_dest_v6_reaches_of_resolved (fun a0 mac0 hr0 =>
                broadcastFreeReaches_to_reaches rfl (h.v6_resolved_reaches heth a0 mac0 (by rw [hl2_fr] at hr0; exact hr0))) a mac hd
          own_inv := fun _ => placesOwnInv_of_eq (placesOwnInv_of_ports_eq ho rfl) (by rw [hl2_fr]) (by rw [hl2_fr]) (by rw [hl2_fr]) (by rw [hl2_fr]) (by rw [hl2_fr]) (by rw [hl2_fr]) (by rw [hl2_fr])
          untested_inv := fun _ => placesUntestedInv_of_own_eq (placesUntestedInv_of_view_eq hu rfl rfl rfl rfl rfl) (by rw [hl2_fr]) (by rw [hl2_fr])
          owed_inv := fun _ => ⟨qs_tail, hsub_tail, hf2_tail.imp fun it q0 hm => by
            cases it with
            | Arp a => exact hm
            | Nd m => exact hm⟩
          wanted_inv := fun _ =>
            ⟨by rw [hl2_fr]; exact hw.delay_wanted, by rw [hl2_fr]; exact hw.probe_wanted,
             by rw [hl2_fr]; exact hw.unicast_ns_probe, by rw [hl2_fr]; exact hw.cache_valid⟩
          asked_inv := fun _ =>
            ⟨ha.spacing, by rw [hl2_fr]; exact ha.v4_backed, by rw [hl2_fr]; exact ha.v6_backed,
             by rw [hl2_fr]; exact ha.v4_asked_le_now, by rw [hl2_fr]; exact ha.v6_asked_le_now,
             by rw [hl2_fr]; exact ha.now_le_ms⟩
          lookup_inv := fun _ =>
            ⟨by rw [hl2_fr]; exact hl.v4_used_tail, by rw [hl2_fr]; exact hl.v4_nb_nodup,
             by rw [hl2_fr]; exact hl.v4_empty_asked, by rw [hl2_fr]; exact hl.v4_failed_le,
             fun n hn hp => by
               rw [show l2.neighbours = l.neighbours by rw [hl2_fr]] at hn
               obtain ⟨h1, h2, h3, h4, h5, rest⟩ := hl.v4_lookups n hn hp
               exact ⟨h1, h2, h3, by unfold Link.broadcast_hop4 Link.broadcast4 at h4 ⊢; rw [hl2_fr]; exact h4, h5, rest⟩,
             by rw [hl2_fr]; exact hl.v6_lookups⟩ }
    cases popped with
    | Arp arp =>
      dsimp only at hemit_run
      have h60 : out.length = 60 := by
        have hm := Library.ok_inj hlen_of
        have hv := congrArg UScalar.val hm
        simpa [LinkEffect.min_frame_eq] using hv.symm
      obtain ⟨outW, hw_run, houtW_len, houtW_val⟩ := places_write_arp_octets l2 arp out h60
      rw [hw_run, Std.bind_ok] at hemit_run
      obtain ⟨_, hout'_eq⟩ := Library.ok_pair_inj hemit_run
      subst out'
      obtain ⟨hop2, hsnd_own, rest, pad, hrest6, hcar⟩ := hmatch
      have hnot1 : arp.operation ≠ 1#u16 := by rw [hop2]; decide
      have haddr_eq : l2.address = l.address := by rw [hl2_fr]
      have houtW_eq : outW.val = ether arp.target_link.val l.address.val 0x0806 ++
          RouterAccept.arp 2 l.address.val (core.num.U32.to_be_bytes arp.sender).val
            arp.target_link.val (core.num.U32.to_be_bytes arp.target).val ++ padding 42 := by
        rw [ite_eq_right hnot1, haddr_eq, hop2] at houtW_val; exact houtW_val
      have hans : v.Answer p l.address.val q outW.val := by
        rw [houtW_eq]
        exact .arp hsnd_own ⟨(core.num.U32.to_be_bytes arp.sender).property,
          (core.num.U32.to_be_bytes arp.target).property⟩ ⟨arp.target_link.property, hrest6⟩ hcar
      exact ⟨by omega, v', .answers hst howed_split hans, hrel'⟩
    | Nd msg =>
      dsimp only at hemit_run
      obtain ⟨r, s, ov, target, before6, icmp6, hhdr, hsrc, hopt, ht0, ht1, htm, hd0, hd1, hdm,
        hansFor, hcar6, hty, hpt, hdst_eq, hreach⟩ := hmatch
      obtain ⟨pl, pl_post⟩ := LinkLayerNdWire.ndwire_packet_len_spec msg
      have hout_len : out.length = 14 + 40 + (LinkNdEmitRfc.kindOf msg.header).fixedLen + LinkLayerNdWire.optLen msg := by
        unfold Link.owed_len_of at hlen_of; dsimp only at hlen_of
        rw [pl_post.run, Std.bind_ok] at hlen_of
        have hv := Library.add_val hlen_of
        have h14 : (HEADER : Usize).val = 14 := by simp [LinkEffect.header_eq]
        rw [pl_post.len_val] at hv
        change out.length = _ at hv; omega
      have haddr_eq : l2.address = l.address := by rw [hl2_fr]
      have hpm_ok : ∀ sl : Slice U8, sl.val = LinkLayerNdWire.optBytes msg l2.address →
          ∃ pm, fictionet_proto_link.ndp.PutMessage.new
            { source := msg.source, destination := msg.destination,
              hop_limit := fictionet_proto_link.ndp.HOP_LIMIT,
              extension_length := 0#usize, security_overhead := 0#usize,
              checksum_destination := none } msg.header sl = ok (.Ok pm) := by
        intro sl hsl
        have hval : fictionet_proto_link.ndp.validate_header msg.header
            { source := msg.source, destination := msg.destination,
              hop_limit := fictionet_proto_link.ndp.HOP_LIMIT,
              extension_length := 0#usize, security_overhead := 0#usize,
              checksum_destination := none } = ok (.Ok ()) := by
          rw [hhdr]
          exact (LinkNdValidate.validate_header_accepts _ _).mpr
            ⟨places_isMulticast_false_of_byte0_ne htm,
             fun hs => places_isMulticast_false_of_byte0_ne (hdm hs)⟩
        have hsent : fictionet_proto_link.ndp.sent_header msg.header
            { source := msg.source, destination := msg.destination,
              hop_limit := fictionet_proto_link.ndp.HOP_LIMIT,
              extension_length := 0#usize, security_overhead := 0#usize,
              checksum_destination := none } = ok (.Ok ()) :=
          LinkNdSender.sent_header_others msg.header _ hd0 hd1 (by rw [hsrc]; exact ht1)
            (fun _ _ _ _ _ _ hc => by rw [hhdr] at hc; cases hc)
            (fun hc => by rw [hhdr] at hc; cases hc)
            (fun hc => by rw [hhdr] at hc; cases hc)
        refine LinkNdEncode.put_message_accepts LinkWire.hop_limit_eq
          hval hsent (fun _ ht _ => by rw [hhdr] at ht; cases ht)
          (by rw [hsl, LinkLayerNdWire.optBytes_length, hhdr]
              simp [LinkLayerNdWire.optLen, hopt, LinkNdEmitRfc.kindOf, _root_.Link.Nd.Kind.fixedLen, LinkNdRun.MAX]) ?_
        rw [hsl]; simp only [LinkLayerNdWire.optBytes, hopt]
        exact places_sendOpts_six _ msg.source 2#u8 l2.address (Or.inr (Or.inl rfl)) (fun hc => by cases hc)
      obtain ⟨outW, W, hwriteW, houtW_len, hW_len, houtW_val, hW_na, _⟩ :=
        places_ndwire_write_octets l2.address msg l2.address out hout_len hpm_ok
      obtain ⟨out1, hout1, hemit_run⟩ := Library.bind_ok_inv hemit_run
      obtain ⟨⟨s1s, back0⟩, hidx0, hemit_run⟩ := Library.bind_ok_inv hemit_run
      simp only [Std.uncurry_apply_pair] at hemit_run
      obtain ⟨s2s, hndw, hemit_run⟩ := Library.bind_ok_inv hemit_run
      obtain ⟨_, hout'_eq⟩ := Library.ok_pair_inj hemit_run
      have houtW_eq : back0 s2s = outW := by
        rw [hout1, Std.bind_ok, hidx0, Std.bind_ok, Std.uncurry_apply_pair, hndw, Std.bind_ok] at hwriteW
        exact Library.ok_inj hwriteW
      subst out'; rw [houtW_eq]
      let flags : Nat := (if r then 4 else 0) + (if s then 2 else 0) + (if ov then 1 else 0)
      have hdisc : v.Discovery p l.address.val 136 (flags * 32)
          (core.num.U128.to_be_bytes target).val (ownOption 2 l.address.val)
          (core.num.U128.to_be_bytes target).val
          (if part before6 8 16 = Wire.beBytes 16 0
            then [0xff#u8, 2#u8] ++ List.replicate 13 0#u8 ++ [1#u8]
            else part before6 8 16) outW.val := by
        refine ⟨(core.num.U128.to_be_bytes target).property, (core.num.U128.to_be_bytes target).property,
          msg.to.val, W, ?_, ?_, ?_⟩
        · rw [← hdst_eq]; exact broadcastFreeReaches_to_reaches rfl hreach
        · have hna := hW_na r s ov target hhdr
          have hopt_b : LinkLayerNdWire.optBytes msg l2.address = ownOption 2 l.address.val := by
            simp [LinkLayerNdWire.optBytes, hopt, haddr_eq, ownOption]; rfl
          rw [hopt_b, hsrc, hdst_eq] at hna
          exact hna
        · have hpad : padding (54 + W.length) = [] := by
            unfold padding; rw [hW_len, hhdr]
            simp [LinkNdEmitRfc.kindOf, _root_.Link.Nd.Kind.fixedLen, LinkLayerNdWire.optLen, hopt]
          rw [houtW_val, haddr_eq, hsrc, hdst_eq, hpad, List.append_nil]
      exact ⟨houtW_len, v', .answers hst howed_split (.advertise hansFor hcar6 ⟨hty, hpt⟩ hdisc), hrel'⟩

/-! ## 3. ARP request emission (`Link::write_request`) on Ethernet -/

private theorem places_u32_bytes_inj {a b : U32}
    (h : (core.num.U32.to_be_bytes a).val = (core.num.U32.to_be_bytes b).val) : a = b := by
  have h1 : core.num.U32.to_be_bytes a = core.num.U32.to_be_bytes b := (Std.Array.eq_iff _ _).mpr h
  have h2 := congrArg core.num.U32.from_be_bytes h1
  rw [AddressOctets.u32_from_to, AddressOctets.u32_from_to] at h2
  exact h2

/-- `Link::write_request` on Ethernet (when `wanted < 8`) emits a valid
`View.Question.arp` frame, satisfies `RequestSpacing` and `View.MayAsk.first`,
and preserves `PlacesLinkStateRel`. -/
theorem places_emit_arp_req_eth {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {l l'' : PLink} {now : U64} {idx : Usize} {out out' : Slice U8}
    (h : PlacesLinkStateRel p set v l) (heth : l.medium = .Ethernet) (hnow : l.now = now)
    (hms : now.val = v.ms)
    (hwanted : Link.wanted Effect.Places.placesMem l now = ok idx)
    (hne8 : idx ≠ 8#usize)
    (hlen60 : out.length = 60)
    (hinv'' : PlacesLinkInv l'') (hextra'' : Top.ExtraSettleInv l'')
    (hwr : Link.write_request Effect.Places.placesMem l out = ok (l'', out')) :
    out'.length = 60 ∧
    ∃ v', LinkEmittedMove p out'.val v v' ∧ PlacesLinkStateRel p set v' l'' := by
  have hwanted' : Link.wanted Effect.Places.placesMem l l.now = ok idx := hnow.symm ▸ hwanted
  have hidx_lt : idx.val < 8 := by
    obtain ⟨w, hw, hle, _⟩ := Top.places_wanted_ok l now
    obtain rfl := Library.ok_inj (hwanted.symm.trans hw)
    have : idx.val ≠ 8 := fun hc => hne8 (UScalar.eq_of_val_eq hc); omega
  -- Extract wanted-row properties from `LinkEffect.wanted_effect`
  have hrow_spec : l.addresses_len ≠ 0#usize ∧
      ∃ n, l.neighbours.val[idx.val]? = some n ∧ LinkEffect.isPending n.kept ∧
        n.want = .Yes ∧ n.sent.val < 3 ∧ LinkEffect.spacedNow n.asked now = true := by
    cases (LinkEffect.wanted_effect Effect.Places.placesMem l now idx).mp hwanted with
    | unaddressed hcnt _ =>
      rw [Effect.Interface.places_neighbours_len_eq] at hcnt; obtain rfl := Library.ok_inj hcnt
      exact absurd rfl hne8
    | scan hcnt haddr hfirst =>
      rw [Effect.Interface.places_neighbours_len_eq] at hcnt; obtain rfl := Library.ok_inj hcnt
      cases hfirst with
      | none _ => exact absurd rfl hne8
      | hit _ _ _ hhit =>
        cases hhit with
        | hit asRef read hasks =>
          change Array.Insts.CoreConvertAsRefSlice.as_ref l.neighbours = ok _ at asRef
          rw [LinkLayerState.array_as_ref_eq] at asRef; obtain rfl := Library.ok_inj asRef
          obtain ⟨_, hnget⟩ := places_slice_get_eq l.neighbours read
          obtain ⟨hp, hw, hs3, hsp⟩ := (LinkEffect.asksNow_eq_true _ now).mp hasks
          exact ⟨haddr, _, hnget, hp, hw, hs3, hsp⟩
  obtain ⟨haddr_ne0, n, hnget, hpend, hwant_yes, hsent_lt3, hspaced_now⟩ := hrow_spec
  have hpend_or : n.kept = .Wanted ∨ n.kept = .Unresolved := by
    unfold LinkEffect.isPending at hpend; cases hk : n.kept <;> rw [hk] at hpend <;> simp at hpend ⊢
  have hn_mem : n ∈ l.neighbours.val := List.mem_of_getElem? hnget
  -- Unfold `write_request` to identify `l''` and `out'`
  have hwr_run := hwr
  unfold Link.write_request at hwr_run
  rw [hwanted', Std.bind_ok, Effect.Interface.places_neighbours_len_eq, Std.bind_ok, ite_eq_right hne8] at hwr_run
  change (do
    let sl ← Array.Insts.CoreConvertAsRefSlice.as_ref l.neighbours
    let n0 ← Slice.index_usize sl idx
    let (s1, back) ← Array.Insts.CoreConvertAsMutSlice.as_mut l.neighbours
    let (n1, put) ← Slice.index_mut_usize s1 idx
    let i1 ← n1.sent + 1#u8
    let s2 ← Array.Insts.CoreConvertAsRefSlice.as_ref l.addresses
    let i2 ← Slice.index_usize s2 0#usize
    let t := back (put { n1 with kept := .Unresolved, sent := i1, asked := .At l.now })
    let out1 ← Link.write_arp Effect.Places.placesMem { l with neighbours := t }
      { operation := 1#u16, target_link := Array.repeat 6#usize 0#u8, target := n0.address, sender := i2 } out
    let self1 ← Link.rearm_arp Effect.Places.placesMem { l with neighbours := t }
    ok (self1, out1)) = ok (l'', out') at hwr_run
  rw [LinkLayerState.array_as_ref_eq, Std.bind_ok] at hwr_run
  obtain ⟨n0, hn0, hwr_run⟩ := Library.bind_ok_inv hwr_run
  have hn0_eq : n0 = n := by
    have hg := (places_slice_get_eq l.neighbours hn0).2; rw [hnget] at hg; exact (Option.some.inj hg).symm
  subst n0
  rw [LinkLayerState.array_as_mut_eq, Std.bind_ok, Std.uncurry_apply_pair] at hwr_run
  obtain ⟨⟨n1, put⟩, himut, hwr_run⟩ := Library.bind_ok_inv hwr_run
  simp only [Std.uncurry_apply_pair] at hwr_run
  obtain ⟨i1, hi1, hwr_run⟩ := Library.bind_ok_inv hwr_run
  rw [LinkLayerState.array_as_ref_eq, Std.bind_ok] at hwr_run
  obtain ⟨own4, hown4, hwr_run⟩ := Library.bind_ok_inv hwr_run
  let newRow : Neighbour := { n1 with kept := .Unresolved, sent := i1, asked := .At l.now }
  obtain ⟨hlt_n, hget_n1, hback_n⟩ := places_slice_index_mut_set l.neighbours himut newRow
  rw [hnget] at hget_n1; have hn1eq : n1 = n := (Option.some.inj hget_n1).symm; subst n1
  let t := LinkLayerState.arrayMutBack l.neighbours (put newRow)
  let arpOut : ArpOut :=
    { operation := 1#u16, target_link := Array.repeat 6#usize 0#u8, target := n.address, sender := own4 }
  obtain ⟨outW, hw_run, houtW_len, houtW_val⟩ := places_write_arp_octets { l with neighbours := t } arpOut out hlen60
  rw [hw_run, Std.bind_ok] at hwr_run
  obtain ⟨self1, hrearm, hok⟩ := Library.bind_ok_inv hwr_run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok
  obtain ⟨_, hrearm_fr⟩ := LinkLayerArp.rearm_arp_frame Effect.Places.placesMem hrearm
  have hi1v : i1.val = n.sent.val + 1 := by rw [Library.add_val hi1]; rfl
  have hnb'' : self1.neighbours.val = l.neighbours.val.set idx.val newRow := by
    rw [hrearm_fr]; exact hback_n
  -- Build `View.Question.arp`
  let aBytes := (core.num.U32.to_be_bytes n.address).val
  let own4Bytes := (core.num.U32.to_be_bytes own4).val
  have hown4_mem : own4Bytes ∈ v.own p := by
    have hpos_a : 0 < l.addresses_len.val := by
      have : l.addresses_len.val ≠ 0 := fun hz => haddr_ne0 (UScalar.eq_of_val_eq hz); omega
    have hget0 := (places_slice_get_eq l.addresses hown4).2
    have hmem_take : own4 ∈ l.addresses.val.take l.addresses_len.val :=
      List.mem_of_getElem? (i := 0) (by rw [List.getElem?_take_of_lt hpos_a]; exact hget0)
    exact (h.own_inv heth).v4_own own4 hmem_take
  have hquestion : v.Question p l.address.val aBytes outW.val := by
    have hbc : BROADCAST.val = broadcast := by rw [LinkEffect.broadcast_eq]; rfl
    have h06 : (Array.repeat 6#usize 0#u8).val = Wire.beBytes 6 0 := by decide
    have houtW_eq : outW.val = ether broadcast l.address.val 0x0806 ++
        RouterAccept.arp 1 l.address.val own4Bytes (Wire.beBytes 6 0) aBytes ++ padding 42 := by
      simpa only [arpOut, ↓reduceIte, hbc, h06, own4Bytes, aBytes, show (1#u16 : U16).val = 1 from rfl] using houtW_val
    rw [houtW_eq]
    exact .arp hown4_mem ⟨(core.num.U32.to_be_bytes own4).property, (core.num.U32.to_be_bytes n.address).property⟩
  -- Prove `RequestSpacing` for `v.asked ++ [(p, aBytes, v.ms)]`
  have hspaced_a : ∀ t0, (p, aBytes, t0) ∈ v.asked → t0 + 1000 ≤ v.ms := by
    intro t0 ht0
    have hback := (h.asked_inv heth).v4_backed aBytes t0 ht0 (core.num.U32.to_be_bytes n.address).property
    rcases hback with hle | ⟨m, hm, hm_ne, hma, ta, hta, hmin⟩
    · rw [hnow, hms] at hle; exact hle
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
      have hj8 : j < 8 := by rw [l.neighbours.property] at hj; exact hj
      have haddr_eq : (l.neighbours.val[j]'hj).address = n.address := places_u32_bytes_inj hma
      have hjeq : j = idx.val := by
        by_contra hnej
        exact (h.lookup_inv heth).v4_nb_nodup j idx.val hj8 hidx_lt hnej _ n
          (List.getElem?_eq_getElem hj) hnget hm_ne (by rcases hpend_or with h1 | h1 <;> simp [h1]) haddr_eq
      have hmeq : l.neighbours.val[j]'hj = n := Option.some.inj (by rw [← List.getElem?_eq_getElem hj, hjeq, hnget])
      rw [hmeq] at hta
      rw [hta] at hspaced_now
      have hta_sp : ta.val + 1000 ≤ v.ms := by
        have := (LinkEffect.spacedNow_iff (.At ta) now).mp hspaced_now; omega
      have hta_le : ta.val ≤ v.ms := by
        have := (h.asked_inv heth).v4_asked_le_now n hn_mem ta hta; rw [hnow, hms] at this; exact this
      have hms_lt := places_view_ms_lt_max v
      omega
  have hall_sp := places_request_spacing_all_append (h.asked_inv heth) hspaced_a
  -- Build `View.MayAsk.first`
  have hl := h.lookup_inv heth
  obtain ⟨_, _, _, hbh_n, hmc_n, lk, hlk_mem, hlk_hop, hlk_left, _⟩ := hl.v4_lookups n hn_mem hpend_or
  obtain ⟨before, others, hlk_split⟩ := List.append_of_mem hlk_mem
  have hlk_eq : lk = ⟨(p, aBytes), lk.last, (2 - n.sent.val) + 1⟩ := by
    cases lk with | mk hop last left =>
      dsimp only at hlk_hop hlk_left
      rw [hlk_hop, hlk_left, show 3 - n.sent.val = (2 - n.sent.val) + 1 by omega]
  let lk' : Lookup := ⟨(p, aBytes), v.ms, 2 - n.sent.val⟩
  let after : View R := { v with lookups := before ++ lk' :: others }
  let v' : View R := { after with asked := v.asked ++ [(p, aBytes, v.ms)] }
  have hmay : v.MayAsk (p, aBytes) after := by rw [hlk_eq] at hlk_split; exact .first hlk_split
  have hst_v : v.Station p l.address.val := places_view_station_of_ethernet h.at_port h heth
  have hcoh := h.coh heth; have ho := h.own_inv heth; have hu := h.untested_inv heth
  have hw := h.wanted_inv heth; have ha := h.asked_inv heth
  have hcoh' : PlacesCacheCoherent p v' self1 :=
    { hint_coherent := fun hnz => by
        rw [show self1.neighbour_hint = l.neighbour_hint by rw [hrearm_fr]] at hnz ⊢
        obtain ⟨nr, hnr, hres, hae, hle, hue⟩ := hcoh.hint_coherent hnz
        have hja : l.neighbour_hint.at.val ≠ idx.val := fun heq => by
          rw [heq, hnget] at hnr; obtain rfl := Option.some.inj hnr
          rcases hpend_or with h1 | h1 <;> rw [h1] at hres <;> cases hres
        exact ⟨nr, by rw [hnb'', List.getElem?_set_ne (Ne.symm hja)]; exact hnr, hres, hae, hle, hue⟩
      neighbours_reaches := fun r hr hres hlt' => by
        rw [hnb''] at hr; rw [show self1.now = l.now by rw [hrearm_fr]] at hlt'
        rcases List.mem_or_eq_of_mem_set hr with hmr | rfl
        · exact hcoh.neighbours_reaches r hmr hres hlt'
        · dsimp only [newRow] at hres; cases hres
      broadcasts_valid := by rw [hrearm_fr]; exact hcoh.broadcasts_valid
      nd_failed_not_stale := by rw [hrearm_fr]; exact hcoh.nd_failed_not_stale }
  refine ⟨houtW_len, v', .asks hst_v hmay (hall_sp aBytes) hquestion, ?_⟩
  exact
    { at_port := h.at_port
      inv := hinv''
      extra := hextra''
      bare_quiet := fun hip => by rw [hrearm_fr] at hip; rw [heth] at hip; cases hip
      bare_no_lookups := fun hip => by rw [hrearm_fr] at hip; rw [heth] at hip; cases hip
      coh := fun _ => hcoh'
      medium_eq := by rw [hrearm_fr]; exact h.medium_eq
      mtu_eq := by rw [hrearm_fr]; exact h.mtu_eq
      nd_mtu_eq := by rw [hrearm_fr]; exact h.nd_mtu_eq
      v6_resolved_reaches := fun _ a0 mac0 hr0 => h.v6_resolved_reaches heth a0 mac0 (by rw [hrearm_fr] at hr0; exact hr0)
      dest_reaches := fun _ hop mac hd =>
        match hop with
        | .V4 a => places_dest_v4_reaches_of_coherent hinv'' hcoh' a mac hd
        | .V6 a => places_dest_v6_reaches_of_resolved (fun a0 mac0 hr0 =>
            broadcastFreeReaches_to_reaches rfl (h.v6_resolved_reaches heth a0 mac0 (by rw [hrearm_fr] at hr0; exact hr0))) a mac hd
      own_inv := fun _ => placesOwnInv_of_eq (placesOwnInv_of_ports_eq ho rfl) (by rw [hrearm_fr]) (by rw [hrearm_fr]) (by rw [hrearm_fr]) (by rw [hrearm_fr]) (by rw [hrearm_fr]) (by rw [hrearm_fr]) (by rw [hrearm_fr])
      untested_inv := fun _ => placesUntestedInv_of_own_eq (placesUntestedInv_of_view_eq hu rfl rfl rfl rfl rfl) (by rw [hrearm_fr]) (by rw [hrearm_fr])
      owed_inv := fun _ => places_owed_inv_of_ring_eq (h.owed_inv heth) (by rw [hrearm_fr]) (by rw [hrearm_fr]) (by rw [hrearm_fr])
      wanted_inv := fun _ =>
        ⟨by rw [hrearm_fr]; exact hw.delay_wanted, by rw [hrearm_fr]; exact hw.probe_wanted,
         by rw [hrearm_fr]; exact hw.unicast_ns_probe, by rw [hrearm_fr]; exact hw.cache_valid⟩
      asked_inv := fun _ =>
        ⟨hall_sp,
         fun a0 t0 hm h4 => by
           rcases List.mem_append.mp hm with hm0 | hm1
           · by_cases haeq : a0 = aBytes
             · subst haeq; left; rw [show self1.now = l.now by rw [hrearm_fr], hnow, hms]; exact hspaced_a t0 hm0
             · refine (ha.v4_backed a0 t0 hm0 h4).elim (fun hle => Or.inl (by rw [hrearm_fr]; exact hle)) ?_
               rintro ⟨m, hm_nb, hne_m, hma, ta, hta, htle⟩
               obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm_nb
               have hje : j ≠ idx.val := fun hji => by
                 have hmeq : l.neighbours.val[j]'hj = n := Option.some.inj (by rw [← List.getElem?_eq_getElem hj, hji, hnget])
                 rw [hmeq] at hma; exact haeq hma.symm
               right; exact ⟨l.neighbours.val[j]'hj, by rw [hnb'']; exact List.mem_of_getElem? (by rw [List.getElem?_set_ne (Ne.symm hje), List.getElem?_eq_getElem hj]),
                 hne_m, hma, ta, hta, htle⟩
           · simp only [List.mem_singleton] at hm1
             have haeq : a0 = aBytes := congrArg (fun x => x.2.1) hm1
             have hteq : t0 = v.ms := congrArg (fun x => x.2.2) hm1
             subst haeq hteq
             right; refine ⟨newRow, by rw [hnb'']; exact List.mem_of_getElem? (List.getElem?_set_self hlt_n),
               by simp [newRow], rfl, l.now, rfl, by rw [hnow, hms]; exact Nat.min_le_left _ _⟩,
         fun a0 t0 hm h16 => by
           rcases List.mem_append.mp hm with hm0 | hm1
           · rw [show self1.now = l.now by rw [hrearm_fr], show self1.nd = l.nd by rw [hrearm_fr]]
             exact ha.v6_backed a0 t0 hm0 h16
           · simp only [List.mem_singleton] at hm1
             have haeq : a0 = aBytes := congrArg (fun x => x.2.1) hm1
             have h4 : aBytes.length = 4 := (core.num.U32.to_be_bytes n.address).property
             rw [haeq] at h16; omega,
         fun r hr t0 ht0 => by
           rw [hnb''] at hr; rw [show self1.now = l.now by rw [hrearm_fr]]
           rcases List.mem_or_eq_of_mem_set hr with hmr | rfl
           · exact ha.v4_asked_le_now r hmr t0 ht0
           · dsimp only [newRow] at ht0; injection ht0 with ht0; subst ht0; exact Nat.le_refl _,
         by rw [hrearm_fr]; exact ha.v6_asked_le_now,
         by rw [hrearm_fr]; exact ha.now_le_ms⟩
      lookup_inv := fun _ =>
        { v4_used_tail := fun j hj hj8 r hgj => by
            rw [show self1.neighbours_used = l.neighbours_used by rw [hrearm_fr]] at hj
            rw [hnb''] at hgj
            have hji : j ≠ idx.val := fun heq => by
              subst heq
              have hemp := hl.v4_used_tail idx.val hj hidx_lt n hnget
              rcases hpend_or with h1 | h1 <;> rw [h1] at hemp <;> cases hemp
            rw [List.getElem?_set_ne (Ne.symm hji)] at hgj
            exact hl.v4_used_tail j hj hj8 r hgj
          v4_nb_nodup := fun i j hi hj hij r1 r2 hg1 hg2 hne1 hne2 => by
            rw [hnb''] at hg1 hg2
            have hget_addr : ∀ k < 8, ∀ rx, (l.neighbours.val.set idx.val newRow)[k]? = some rx →
                rx.kept ≠ .Empty → ∃ ry, l.neighbours.val[k]? = some ry ∧ ry.kept ≠ .Empty ∧ rx.address = ry.address :=
              fun k _ rx hgk hnek => by
                by_cases hki : k = idx.val
                · subst hki; rw [List.getElem?_set_self hlt_n] at hgk; obtain rfl := Option.some.inj hgk
                  exact ⟨n, hnget, by rcases hpend_or with h1 | h1 <;> simp [h1], rfl⟩
                · rw [List.getElem?_set_ne (Ne.symm hki)] at hgk; exact ⟨rx, hgk, hnek, rfl⟩
            obtain ⟨y1, hy1, hne1', ha1⟩ := hget_addr i hi r1 hg1 hne1
            obtain ⟨y2, hy2, hne2', ha2⟩ := hget_addr j hj r2 hg2 hne2
            rw [ha1, ha2]; exact hl.v4_nb_nodup i j hi hj hij y1 y2 hy1 hy2 hne1' hne2'
          v4_empty_asked := fun r hr hemp => (List.mem_or_eq_of_mem_set (hnb'' ▸ hr)).elim
            (fun hmr => hl.v4_empty_asked r hmr hemp)
            (fun hreq => by subst hreq; dsimp only [newRow] at hemp; cases hemp)
          v4_failed_le := fun r hr => by
            rw [show self1.now = l.now by rw [hrearm_fr]]
            exact (List.mem_or_eq_of_mem_set (hnb'' ▸ hr)).elim (hl.v4_failed_le r) fun hreq => by
              subst hreq
              refine ⟨(hl.v4_failed_le n hn_mem).1, fun t0 ht0 => ?_⟩
              dsimp only [newRow] at ht0; injection ht0 with ht0; subst ht0
              exact (hl.v4_failed_le n hn_mem).1
          v4_lookups := fun r hr hp => by
            obtain ⟨k, hk, hrk⟩ := List.getElem_of_mem hr
            have hk8 : k < 8 := by rw [self1.neighbours.property] at hk; exact hk
            have hgk : (l.neighbours.val.set idx.val newRow)[k]? = some r := by
              rw [← hnb'', ← hrk]; exact List.getElem?_eq_getElem hk
            by_cases hki : k = idx.val
            · rw [hki, List.getElem?_set_self hlt_n] at hgk; obtain rfl := Option.some.inj hgk
              refine ⟨hwant_yes, (by dsimp only [newRow]; omega), (fun hc => by cases hc),
                (by unfold Link.broadcast_hop4 Link.broadcast4 at hbh_n ⊢; rw [hrearm_fr]; exact hbh_n),
                hmc_n, lk', List.mem_append_right _ (List.mem_cons_self ..), rfl, (by dsimp only [newRow, lk']; omega),
                (fun t0 ht0 => by dsimp only [newRow] at ht0; injection ht0 with ht0; subst ht0; dsimp only [lk']; rw [hnow, hms]; exact ⟨le_refl _, fun _ => le_refl _⟩)⟩
            · rw [List.getElem?_set_ne (Ne.symm hki)] at hgk
              obtain ⟨h1, h2, h3, h4, h5, lk0, hlk0, hhop0, hleft0, hlast0⟩ :=
                hl.v4_lookups r (List.mem_of_getElem? hgk) hp
              refine ⟨h1, h2, h3, by unfold Link.broadcast_hop4 Link.broadcast4 at h4 ⊢; rw [hrearm_fr]; exact h4,
                h5, lk0, ?_, hhop0, hleft0, hlast0⟩
              rw [hlk_split] at hlk0; simp only [List.mem_append, List.mem_cons] at hlk0
              rcases hlk0 with hm1 | rfl | hm2
              · exact List.mem_append_left _ hm1
              · exfalso
                have haddr_eq : r.address = n.address :=
                  places_u32_bytes_inj (congrArg Prod.snd (hhop0.symm.trans hlk_hop))
                exact hl.v4_nb_nodup k idx.val hk8 hidx_lt hki r n hgk hnget
                  (by rcases hp with h0 | h0 <;> simp [h0]) (by rcases hpend_or with h0 | h0 <;> simp [h0]) haddr_eq
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ hm2)
          v6_lookups := fun x hx ha0 hfx hincx => by
            rw [show self1.nd = l.nd by rw [hrearm_fr]] at hx
            obtain ⟨hs, hn1, hn2, hmc0, lk0, hlk0, hhop0, hleft0, hsince0, hsp0, hne10, hmtu0⟩ :=
              hl.v6_lookups x hx ha0 hfx hincx
            refine ⟨hs, hn1, hn2, hmc0, lk0, ?_, hhop0, hleft0, hsince0, hsp0, hne10, by rw [hrearm_fr]; exact hmtu0⟩
            rw [hlk_split] at hlk0; simp only [List.mem_append, List.mem_cons] at hlk0
            rcases hlk0 with hm1 | rfl | hm2
            · exact List.mem_append_left _ hm1
            · exfalso
              have h16 : (core.num.U128.to_be_bytes x.address).val.length = 16 := (core.num.U128.to_be_bytes x.address).property
              have h4 : aBytes.length = 4 := (core.num.U32.to_be_bytes n.address).property
              have heq : (core.num.U128.to_be_bytes x.address).val = aBytes := congrArg Prod.snd (hhop0.symm.trans hlk_hop)
              rw [heq] at h16; omega
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ hm2) } }

/-! ## 4. Top-level Ethernet `Link::prepare` + `Link::emit` containment theorem -/

/-- Ethernet `Link::prepare` and `Link::emit` containment theorem on router `Places` links. -/
theorem places_prepare_eth {R : Type} {p : Nat} {set : PortSet} {v : View R} {l : PLink}
    (now : U64)
    (h : PlacesLinkStateRel p set v l) (heth : l.medium = .Ethernet) (hms : now.val = v.ms) :
    ∃ o l',
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
        Effect.Places.placesMem l now = ok (o, l') ∧
      PlacesLinkStateRel p set v l' ∧
      ∀ own, o = some own →
        ∀ out : Slice U8, out.length = own.len.val →
          ∃ l'' out' v',
            fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
              Effect.Places.placesMem l' now out = ok (l'', out') ∧
            out'.length = own.len.val ∧
            LinkEmittedMove p out'.val v v' ∧
            PlacesLinkStateRel p set v' l'' := by
  obtain ⟨o, l', hprep, hl'_rel, hl'_eth, hl'_now, hready⟩ := places_prepare_eth_step now h heth hms
  obtain ⟨o0, l0', hprep0, _, _, hemit_ok⟩ :=
    Top.places_prepare_emit_ok_inv_now l now h.inv (fun x t ⟨o1, hp1⟩ hxinv hge hlt =>
      Top.places_due_sound_of_le_now hxinv (Top.places_prepare_extra_inv h.inv h.extra hp1) hge hlt)
  obtain ⟨ho_eq, hl'_eq⟩ := Library.ok_pair_inj (hprep.symm.trans hprep0)
  subst o0 l0'
  refine ⟨o, l', hprep, hl'_rel, fun own hown out hout_len => ?_⟩
  obtain ⟨l'', out', hemit, hinv'', _⟩ := hemit_ok own hown out hout_len
  have hextra'' : Top.ExtraSettleInv l'' := Top.places_emit_extra_inv hl'_rel.inv hl'_rel.extra hemit
  have h14 : (HEADER : Usize).val = 14 := by simp [LinkEffect.header_eq]
  cases hready own hown with
  | owed hne item hget hlen_of =>
    have hlen_of' : Link.owed_len_of Effect.Places.placesMem item =
        ok (UScalar.ofNatCore out.length (by have := out.property; scalar_tac)) := by
      have : UScalar.ofNatCore out.length (by have := out.property; scalar_tac) = own.len :=
        UScalar.eq_of_val_eq (by rw [UScalar.ofNatCore_val_eq]; exact hout_len)
      rw [this]; exact hlen_of
    obtain ⟨hout'_len, v', hmove, hrel''⟩ :=
      places_emit_owed_eth hl'_rel hl'_eth hl'_now hms hne hget hlen_of' hinv'' hextra'' hemit
    exact ⟨l'', out', v', hemit, by omega, hmove, hrel''⟩
  | nd hz hnd hpos =>
    have hemit_run := hemit
    unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit at hemit_run
    rw [places_advance_idem_of_now_eq hl'_now hms, Std.bind_ok, ite_eq_left hz] at hemit_run
    obtain ⟨⟨wrote, s2, out1⟩, hwnr, hemit_run⟩ := Library.bind_ok_inv hemit_run
    simp only [Std.uncurry_apply_pair] at hemit_run
    rw [hl'_now] at hwnr
    unfold discovery.Link.write_nd_ready at hwnr
    unfold discovery.Link.nd_ready_len at hnd
    obtain ⟨dad, hdad, hwnr⟩ := Library.bind_ok_inv hwnr
    rw [hdad, Std.bind_ok] at hnd
    by_cases hdl : dad < l'.nd.own_len
    · rw [ite_eq_left hdl] at hwnr hnd
      obtain ⟨⟨s1d, out1d⟩, hed, hwnr_ok⟩ := Library.bind_ok_inv hwnr
      simp only [Std.uncurry_apply_pair] at hwnr_ok
      obtain ⟨rfl, rfl, rfl⟩ := Library.ok_triple_inj hwnr_ok
      simp only [↓reduceIte] at hemit_run
      obtain ⟨hs_eq, ho_eq⟩ := Library.ok_pair_inj hemit_run
      subst s1d out1d
      have hlen_dad : ∀ o msg pl, l'.nd.own.val[dad.val]? = some o → discovery.dad_probe o = ok msg →
          ndwire.packet_len msg = ok pl → out.length = 14 + pl.val := by
        intro o msg pl hog hpr hpl
        change Std.bind (Array.Insts.CoreConvertAsRefSlice.as_ref l'.nd.own) _ = _ at hnd
        rw [LinkLayerState.array_as_ref_eq, Std.bind_ok] at hnd
        obtain ⟨o0, ho0, hnd⟩ := Library.bind_ok_inv hnd
        have ho0_eq : o0 = o := by
          have hg := (places_slice_get_eq l'.nd.own ho0).2; rw [hog] at hg; exact (Option.some.inj hg).symm
        subst o0; rw [hpr, Std.bind_ok, hpl, Std.bind_ok] at hnd
        have hv := Library.add_val hnd; omega
      obtain ⟨hout'_len, v', hmove, hrel''⟩ :=
        places_emit_dad_eth hl'_rel hl'_eth hms hdad hdl hlen_dad hinv'' hextra'' hed
      exact ⟨l'', out', v', hemit, by omega, hmove, hrel''⟩
    · rw [ite_eq_right hdl] at hwnr hnd
      obtain ⟨ns, hns, hwnr⟩ := Library.bind_ok_inv hwnr
      rw [hns, Std.bind_ok, Effect.Interface.places_cache_len_eq, Std.bind_ok] at hnd
      rw [Effect.Interface.places_cache_len_eq, Std.bind_ok] at hwnr
      by_cases hnsl : ns < 8#usize
      · rw [ite_eq_left hnsl] at hwnr hnd
        obtain ⟨⟨s1n, out1n⟩, hen, hwnr_ok⟩ := Library.bind_ok_inv hwnr
        simp only [Std.uncurry_apply_pair] at hwnr_ok
        obtain ⟨rfl, rfl, rfl⟩ := Library.ok_triple_inj hwnr_ok
        simp only [↓reduceIte] at hemit_run
        obtain ⟨hs_eq, ho_eq⟩ := Library.ok_pair_inj hemit_run
        subst s1n out1n
        have hlen86 : out.length = 86 := by
          obtain ⟨i2, hi2, hnd⟩ := Library.bind_ok_inv hnd
          obtain ⟨i3, hi3, hnd⟩ := Library.bind_ok_inv hnd
          have hv1 := Library.add_val hi2; have hv2 := Library.add_val hi3; have hv3 := Library.add_val hnd
          have h40 : ndwire.IPV6_HEADER.val = 40 := by simp [LinkEffect.ipv6_header_eq]
          have h24 : (24#usize : Usize).val = 24 := rfl
          have h8 : (8#usize : Usize).val = 8 := rfl
          omega
        obtain ⟨hout'_len, v', hmove, hrel''⟩ :=
          places_emit_ns_eth hl'_rel hl'_eth hl'_now hms hns hnsl hlen86 hinv'' hextra'' hen
        exact ⟨l'', out', v', hemit, by omega, hmove, hrel''⟩
      · rw [ite_eq_right hnsl, Top.places_ready_rs_false (now := now) hl'_rel.extra, Std.bind_ok] at hnd
        simp only [Bool.false_eq_true, ↓reduceIte] at hnd
        have h0 := Library.ok_inj hnd
        rw [← h0] at hpos; exact absurd hpos (by decide)
  | arp hz hdad hns hrs hlen_min idx hw hne8 =>
    have hemit_run := hemit
    unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit at hemit_run
    rw [places_advance_idem_of_now_eq hl'_now hms, Std.bind_ok, ite_eq_left hz, hl'_now] at hemit_run
    have hwnr_false : discovery.Link.write_nd_ready Effect.Places.placesMem l' now out = ok (false, l', out) := by
      unfold discovery.Link.write_nd_ready
      rw [hdad, Std.bind_ok, ite_eq_right (by scalar_tac), hns, Std.bind_ok,
        Effect.Interface.places_cache_len_eq, Std.bind_ok, ite_eq_right (by decide),
        hrs, Std.bind_ok, ite_eq_right Bool.false_ne_true]
    rw [hwnr_false, Std.bind_ok, Std.uncurry_apply_pair] at hemit_run
    simp only [Bool.false_eq_true, ↓reduceIte] at hemit_run
    have hlen60 : out.length = 60 := by rw [hout_len, hlen_min]; simp [LinkEffect.min_frame_eq]
    obtain ⟨hout'_len, v', hmove, hrel''⟩ :=
      places_emit_arp_req_eth hl'_rel hl'_eth hl'_now hms hw hne8 hlen60 hinv'' hextra'' hemit_run
    exact ⟨l'', out', v', hemit, by omega, hmove, hrel''⟩

end RouterProofs.Contained.Link
