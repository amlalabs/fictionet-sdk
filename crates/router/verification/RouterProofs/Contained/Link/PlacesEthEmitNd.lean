import RouterProofs.Contained.Link.PlacesEthPrepare
import RouterProofs.Contained.Link.PlacesEthDad
import RouterProofs.Contained.Link.PlacesEthConflict
import LinkLayer.Effect.Discovery.Emit

/-! # Ethernet `emit_dad` and `emit_ns` containment on `Places`

Proves containment and `PlacesLinkStateRel` preservation for
`discovery::Link::emit_dad` (producing `LinkEmittedMove.tests` / `View.Test`)
and `discovery::Link::emit_ns` (producing `LinkEmittedMove.asks` /
`View.Question.solicit` for both `.Incomplete` and `.Probe`). -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link RouterAccept
open RouterProofs.Effect.Places (PLink)
open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Contained.Link

/-! ## 1. `discovery::Link::emit_dad` containment on Ethernet -/

private theorem places_ready_dad_spec {s : PLink} {now : U64} {at_ : Usize}
    (hinv : PlacesLinkInv s) (hextra : Top.ExtraSettleInv s)
    (hdad : discovery.Link.ready_dad Effect.Places.placesMem s now = ok at_)
    (hlt : at_ < s.nd.own_len) :
    ∃ o, s.nd.own.val[at_.val]? = some o ∧ o.state = .Tentative ∧ o.dad.sent = 0#u32 := by
  unfold discovery.Link.ready_dad at hdad; simp only [lift, Std.bind_ok] at hdad
  obtain ⟨owned, howned, hloop⟩ := Library.bind_ok_inv hdad
  obtain ⟨holen, hoget⟩ := Top.places_nd_owned_spec hinv.own_len_le howned
  have htr : core.convert.num.FromU32U8.from s.nd.dad_transmits = 1#u32 := by
    rw [hextra.dad_transmits_eq]; unfold nd.DUP_ADDR_DETECT_TRANSMITS; decide
  rw [htr] at hloop
  have hscan : ∀ (k : Nat) (idx : Usize), owned.length - idx.val = k → idx.val ≤ owned.length →
      discovery.Link.ready_dad_loop now 1#u32 s.nd.retrans_ms owned idx = ok at_ →
      ∃ o, owned.val[at_.val]? = some o ∧ o.state = .Tentative ∧ o.dad.sent = 0#u32 := by
    intro k; induction k with
    | zero =>
      intro idx _ _ hr
      rw [discovery.Link.ready_dad_loop.eq_1, ite_eq_right (by scalar_tac)] at hr
      have hat_eq : Slice.len owned = at_ := Library.ok_inj hr
      have hlv : (Slice.len owned).val = owned.length := Slice.len_val owned
      have hlt_v : at_.val < s.nd.own_len.val := hlt
      rw [← hat_eq, hlv] at hlt_v; omega
    | succ k ih =>
      intro idx _ _ hr
      rw [discovery.Link.ready_dad_loop.eq_1, ite_eq_left (by scalar_tac)] at hr
      obtain ⟨o, ho, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨o', ho', ho'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec owned idx (by omega))
      obtain rfl := Library.ok_inj (ho.symm.trans ho')
      have hog : owned.val[idx.val]? = some o := by
        rw [List.getElem?_eq_getElem (by rw [← Slice.length]; omega)]; exact congrArg some ho'v.symm
      obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨b2, hb2, hr⟩ := Library.bind_ok_inv hr
      split at hr
      · rename_i hcond
        have hat_eq : idx = at_ := Library.ok_inj hr
        subst hat_eq
        have h1 := (Bool.and_eq_true _ _ |>.mp hcond).1
        have hb2t : b2 = true := (Bool.and_eq_true _ _ |>.mp h1).1
        have hsent1 : o.dad.sent < 1#u32 := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h1).2
        have htent : o.state = .Tentative := by
          cases hs : o.state with
          | Tentative => rfl
          | Assigned => rw [hs] at hb2; obtain rfl := Library.ok_inj hb2; cases hb2t
          | Duplicate => rw [hs] at hb2; obtain rfl := Library.ok_inj hb2; cases hb2t
        exact ⟨o, hog, htent, UScalar.eq_of_val_eq (by have : o.dad.sent.val < (1#u32 : U32).val := hsent1; scalar_tac)⟩
      · obtain ⟨idx1, hidx1, hr⟩ := Library.bind_ok_inv hr
        have hidx1v : idx1.val = idx.val + 1 := by rw [Library.add_val hidx1]; rfl
        exact ih idx1 (by omega) (by omega) hr
  obtain ⟨o, hog, hst, h0⟩ := hscan owned.length 0#usize (by simp) (Nat.zero_le _) hloop
  rw [hoget at_.val hlt] at hog; exact ⟨o, hog, hst, h0⟩

/-- `discovery::Link::emit_dad` on Ethernet emits a valid `View.Test` frame,
removes `(p, a)` from `v.untested`, and preserves `PlacesLinkStateRel`. -/
theorem places_emit_dad_eth {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {l l'' : PLink} {now : U64} {at_ : Usize} {out out' : Slice U8}
    (h : PlacesLinkStateRel p set v l) (heth : l.medium = .Ethernet) (hnow_ms : now.val = v.ms)
    (hdad : discovery.Link.ready_dad Effect.Places.placesMem l now = ok at_)
    (hlt : at_ < l.nd.own_len)
    (hlen : ∀ o msg pl, l.nd.own.val[at_.val]? = some o → discovery.dad_probe o = ok msg →
      ndwire.packet_len msg = ok pl → out.length = 14 + pl.val)
    (hinv'' : PlacesLinkInv l'') (hextra'' : Top.ExtraSettleInv l'')
    (hemit : discovery.Link.emit_dad Effect.Places.placesMem l now at_ out = ok (l'', out')) :
    out'.length = out.length ∧
    ∃ v', LinkEmittedMove p out'.val v v' ∧ PlacesLinkStateRel p set v' l'' := by
  obtain ⟨o, hoget, htent, hsent0⟩ := places_ready_dad_spec h.inv h.extra hdad hlt
  obtain ⟨haddr0, haddr1, haddr_nmc⟩ := (h.own_inv heth).v6_valid at_.val hlt o hoget
  obtain ⟨g, hg_run, hg_eq, hg_oct, hg_ne0, hg_ne1, hg_sol⟩ := places_solicited_node_octets o.address
  obtain ⟨m, hm_run, hm_oct⟩ := places_group_link_octets g
  let msg : ndwire.NdOut :=
    { header := .NeighborSolicitation o.address, source := 0#u128, destination := g, «to» := m,
      option := if (o.nonce != 0#u64) = true then .Nonce else .Nothing, anycast_at := .Never }
  have hprobe : discovery.dad_probe o = ok msg := LinkLayerNdWire.dad_probe_eq o g m hg_run hm_run
  obtain ⟨pl, pl_post⟩ := LinkLayerNdWire.ndwire_packet_len_spec msg
  have hout_len : out.length = 14 + 40 + (LinkNdEmitRfc.kindOf msg.header).fixedLen + LinkLayerNdWire.optLen msg := by
    rw [hlen o msg pl hoget hprobe pl_post.run, pl_post.len_val]; omega
  obtain ⟨non, hnon_run, hnon_val, _⟩ := LinkLayerNdWire.nonce_octets_spec o.nonce
  have hpm_ok : ∀ sl : Slice U8, sl.val = LinkLayerNdWire.optBytes msg non →
      ∃ pm, fictionet_proto_link.ndp.PutMessage.new
        { source := msg.source, destination := msg.destination, hop_limit := fictionet_proto_link.ndp.HOP_LIMIT, extension_length := 0#usize, security_overhead := 0#usize, checksum_destination := none } msg.header sl = ok (.Ok pm) := by
    intro sl hsl
    have hval : fictionet_proto_link.ndp.validate_header msg.header
        { source := msg.source, destination := msg.destination, hop_limit := fictionet_proto_link.ndp.HOP_LIMIT, extension_length := 0#usize, security_overhead := 0#usize, checksum_destination := none } = ok (.Ok ()) :=
      (LinkNdValidate.validate_header_accepts msg.header _).mpr ⟨places_isMulticast_false_of_byte0_ne haddr_nmc, fun _ => hg_sol⟩
    have hsent : fictionet_proto_link.ndp.sent_header msg.header
        { source := msg.source, destination := msg.destination, hop_limit := fictionet_proto_link.ndp.HOP_LIMIT, extension_length := 0#usize, security_overhead := 0#usize, checksum_destination := none } = ok (.Ok ()) :=
      LinkNdSender.sent_header_others msg.header _ hg_ne0 hg_ne1 (show (0#u128 : U128) ≠ 1#u128 by decide) (fun _ _ _ _ _ _ hc => by cases hc)
        (fun hc => haddr0 (by injection hc)) (fun hc => haddr1 (by injection hc))
    refine LinkNdEncode.put_message_accepts LinkWire.hop_limit_eq
      hval hsent (fun t ht _ => by injection ht with ht; rw [← ht]; exact hg_eq)
      (by rw [hsl, LinkLayerNdWire.optBytes_length]; dsimp only [msg]
          split_ifs <;> simp [LinkLayerNdWire.optLen, LinkNdEmitRfc.kindOf, _root_.Link.Nd.Kind.fixedLen, LinkNdRun.MAX]) ?_
    rw [hsl]; dsimp only [msg, LinkLayerNdWire.optBytes]
    by_cases hnz : o.nonce = 0#u64
    · simp only [hnz, bne_self_eq_false]; exact places_sendOpts_nil _ _
    · simp only [bne_iff_ne.mpr hnz, ↓reduceIte]; exact places_sendOpts_six _ _ 14#u8 non (Or.inr (Or.inr rfl)) (fun hc => by cases hc)
  obtain ⟨outW, W, hwriteW, houtW_len, hW_len, houtW_val, _, hW_ns⟩ :=
    places_ndwire_write_octets l.address msg non out hout_len hpm_ok
  have hemit_run := hemit; unfold discovery.Link.emit_dad at hemit_run
  change (do
    let sl ← Array.Insts.CoreConvertAsRefSlice.as_ref l.nd.own
    let own0 ← Slice.index_usize sl at_
    let msg0 ← discovery.dad_probe own0
    let out1 ← write_header out msg0.to l.address IPV6
    let a ← ndwire.nonce_octets own0.nonce
    let (s1s, back0) ← core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeFromUsizeSlice U8) out1 { start := HEADER }
    let s2s ← ndwire.write msg0 a s1s
    let i ← lift (core.num.U64.saturating_add now l.nd.retrans_ms)
    let deadline ← discovery.active_at i
    let (s3m, back) ← Array.Insts.CoreConvertAsMutSlice.as_mut l.nd.own
    let (tested, put) ← Slice.index_mut_usize s3m at_
    let i1 ← tested.dad.sent + 1#u32
    let t := back (put { tested with dad := { sent := i1 }, deadline, last := now, refused := .Never })
    let i2 ← discovery.Link.next_due Effect.Places.placesMem { l with nd := { l.nd with own := t } }
    ok ({ l with nd := { l.nd with own := t }, due := i2 }, back0 s2s)) = ok (l'', out') at hemit_run
  rw [LinkLayerState.array_as_ref_eq, Std.bind_ok] at hemit_run
  obtain ⟨o0, ho0, hemit_run⟩ := Library.bind_ok_inv hemit_run
  have ho0_eq : o0 = o := by
    have hg := (places_slice_get_eq l.nd.own ho0).2; rw [hoget] at hg; exact (Option.some.inj hg).symm
  subst o0
  rw [hprobe, Std.bind_ok] at hemit_run
  obtain ⟨out1, hout1, hemit_run⟩ := Library.bind_ok_inv hemit_run
  rw [hnon_run, Std.bind_ok] at hemit_run
  obtain ⟨⟨s1s, back0⟩, hidx0, hemit_run⟩ := Library.bind_ok_inv hemit_run
  simp only [Std.uncurry_apply_pair] at hemit_run
  obtain ⟨s2s, hndw, hemit_run⟩ := Library.bind_ok_inv hemit_run
  have houtW_eq : back0 s2s = outW := by
    rw [hout1, Std.bind_ok, hidx0, Std.bind_ok, Std.uncurry_apply_pair, hndw, Std.bind_ok] at hwriteW
    exact Library.ok_inj hwriteW
  simp only [lift, Std.bind_ok] at hemit_run
  obtain ⟨dl, _, hemit_run⟩ := Library.bind_ok_inv hemit_run
  rw [LinkLayerState.array_as_mut_eq, Std.bind_ok, Std.uncurry_apply_pair] at hemit_run
  obtain ⟨⟨tested, put⟩, himut, hemit_run⟩ := Library.bind_ok_inv hemit_run
  simp only [Std.uncurry_apply_pair] at hemit_run
  obtain ⟨i1, hi1, hemit_run⟩ := Library.bind_ok_inv hemit_run
  obtain ⟨due', _, hemit_run⟩ := Library.bind_ok_inv hemit_run
  obtain ⟨hl''_eq, hout'_eq⟩ := Library.ok_pair_inj hemit_run
  subst out'; rw [houtW_eq]
  obtain ⟨hlt_o, hget_t, hback_t⟩ := places_slice_index_mut_set l.nd.own himut
    { tested with dad := { sent := i1 }, deadline := dl, last := now, refused := .Never }
  rw [hoget] at hget_t; have hteq : tested = o := (Option.some.inj hget_t).symm; subst tested
  have hi1v : i1.val = 1 := by rw [Library.add_val hi1, hsent0]; rfl
  let aBytes := (core.num.U128.to_be_bytes o.address).val
  have ho_na : o.anycast = false := (h.own_inv heth).tentative_non_anycast at_.val hlt o hoget htent
  have ho_own : aBytes ∈ v.own p := (h.own_inv heth).v6_own at_.val hlt o hoget ho_na
  have ho_unt : (p, aBytes) ∈ v.untested := (h.untested_inv heth).tentative_untested at_.val hlt o hoget htent hsent0
  obtain ⟨before, others, hunt_split⟩ := List.append_of_mem ho_unt
  let v' : View R := { v with untested := before ++ others, tested := v.tested ++ [(p, aBytes, v.ms, probeNonce outW.val)] }
  have hst : v.Station p l.address.val := places_view_station_of_ethernet h.at_port h heth
  have h0b : (core.num.U128.to_be_bytes 0#u128).val = Wire.beBytes 16 0 := by
    rw [LinkLayerNdWire.to_be_bytes16_val]; rfl
  have hns_icmp := hW_ns o.address rfl
  dsimp only [msg] at hns_icmp; rw [h0b, hg_oct] at hns_icmp
  have hprobe_nonce : probeNonce outW.val = nonceOpt o.nonce := by
    obtain ⟨sum, hsum_len, hW_eq, hholds⟩ := hns_icmp
    have hW_len_le : W.length ≤ 65535 := by
      rw [hW_len]; dsimp only [msg, LinkNdEmitRfc.kindOf, _root_.Link.Nd.Kind.fixedLen, LinkLayerNdWire.optLen]
      by_cases h0 : o.nonce = 0#u64 <;> simp [h0]
    have hW_eq' : W = [135#u8, 0#u8] ++ sum ++ [0#u8, 0#u8, 0#u8, 0#u8] ++ aBytes ++ LinkLayerNdWire.optBytes msg non := by
      have h135 : Wire.byte 135 = 135#u8 := by decide
      have h0u : Wire.byte 0 = 0#u8 := by decide
      have hbe3 : Wire.beBytes 3 0 = [0#u8, 0#u8, 0#u8] := by decide
      rw [hbe3, h135, h0u] at hW_eq
      simpa only [aBytes, msg, List.append_assoc] using hW_eq
    have houtW' : outW.val = ether m.val l.address.val 0x86dd ++
        header6 0 W.length 255 (Wire.beBytes 16 0) (solicitedNode aBytes) ++ W := by
      simpa [msg, h0b, hg_oct, aBytes] using houtW_val
    refine probeNonce_of_dad_frame m.property l.address.property
      (by simp [solicitedNode, (core.num.U128.to_be_bytes o.address).property])
      (core.num.U128.to_be_bytes o.address).property hsum_len hW_eq' hW_len_le hholds houtW' ?_
    by_cases hnz : o.nonce = 0#u64
    · left; exact ⟨hnz, by simp [msg, LinkLayerNdWire.optBytes, hnz]⟩
    · right
      exact ⟨hnz, (h.untested_inv heth).tentative_nonce_lt at_.val hlt o hoget htent,
        by simp [msg, LinkLayerNdWire.optBytes, bne_iff_ne.mpr hnz, hnon_val]⟩
  have htest : v.Test p l.address.val aBytes outW.val := by
    refine ⟨ho_own, LinkLayerNdWire.optBytes msg non, ?_, ?_⟩
    · dsimp only [msg, LinkLayerNdWire.optBytes]
      by_cases hnz : o.nonce = 0#u64
      · left; simp [hnz]
      · right; refine ⟨non.val, non.property, by simp [bne_iff_ne.mpr hnz]⟩
    · refine ⟨(core.num.U128.to_be_bytes o.address).property, by simp [Wire.length_beBytes],
        m.val, W, ?_, hns_icmp, ?_⟩
      · rw [hm_oct, hg_oct]
        exact places_reaches_solicited_node v p aBytes (core.num.U128.to_be_bytes o.address).property
      · have hpad : padding (54 + W.length) = [] := by
          unfold padding
          have hge24 : 24 ≤ W.length := by rw [hW_len]; simp [msg, LinkNdEmitRfc.kindOf, _root_.Link.Nd.Kind.fixedLen]
          rw [show 60 - (54 + W.length) = 0 by omega]; rfl
        rw [houtW_val, hpad, List.append_nil]; dsimp only [msg]; rw [h0b, hg_oct]
  have hown_val : l''.nd.own.val = l.nd.own.val.set at_.val
      { o with dad := { sent := i1 }, deadline := dl, last := now, refused := .Never } := by
    rw [← hl''_eq]; exact hback_t
  have hown_eq : ∀ j, j ≠ at_.val → l''.nd.own.val[j]? = l.nd.own.val[j]? :=
    fun j hne => by rw [hown_val, List.getElem?_set_ne (Ne.symm hne)]
  have hcoh := h.coh heth; have ho := h.own_inv heth; have hu := h.untested_inv heth
  have hw := h.wanted_inv heth; have ha := h.asked_inv heth; have hl := h.lookup_inv heth
  refine ⟨houtW_len, v', .tests hst hunt_split htest,
    { at_port := h.at_port, inv := hinv'', extra := hextra''
      bare_quiet := fun hip => by rw [← hl''_eq] at hip; rw [heth] at hip; cases hip
      bare_no_lookups := fun hip => by rw [← hl''_eq] at hip; rw [heth] at hip; cases hip
      coh := fun _ => ⟨by unfold HintCoherent; rw [← hl''_eq]; exact hcoh.hint_coherent,
        by unfold NeighboursReaches; rw [← hl''_eq]; exact hcoh.neighbours_reaches,
        by rw [← hl''_eq]; exact hcoh.broadcasts_valid, by rw [← hl''_eq]; exact hcoh.nd_failed_not_stale⟩
      medium_eq := by rw [← hl''_eq]; exact h.medium_eq
      mtu_eq := by rw [← hl''_eq]; exact h.mtu_eq
      nd_mtu_eq := by rw [← hl''_eq]; exact h.nd_mtu_eq
      v6_resolved_reaches := fun _ a mac hr => h.v6_resolved_reaches heth a mac
        (by rw [places_nd_resolved_congr (n1 := l''.nd) (n2 := l.nd) (by rw [← hl''_eq])] at hr; exact hr)
      dest_reaches := fun _ hop mac hd =>
        match hop with
        | .V4 a => places_dest_v4_reaches_of_coherent hinv''
            ⟨by unfold HintCoherent; rw [← hl''_eq]; exact hcoh.hint_coherent,
             by unfold NeighboursReaches; rw [← hl''_eq]; exact hcoh.neighbours_reaches,
             by rw [← hl''_eq]; exact hcoh.broadcasts_valid, by rw [← hl''_eq]; exact hcoh.nd_failed_not_stale⟩ a mac hd
        | .V6 a => places_dest_v6_reaches_of_resolved (fun a0 mac0 hr0 =>
            broadcastFreeReaches_to_reaches rfl (h.v6_resolved_reaches heth a0 mac0
              (by rw [places_nd_resolved_congr (n1 := l''.nd) (n2 := l.nd) (by rw [← hl''_eq])] at hr0; exact hr0))) a mac hd
      own_inv := fun _ =>
        ⟨by rw [← hl''_eq]; exact ho.v4_own, by rw [← hl''_eq]; exact ho.v4_nodup, by rw [← hl''_eq]; exact ho.v4_mem,
         fun j hj ox hgx hna => by
           rw [show l''.nd.own_len = l.nd.own_len by rw [← hl''_eq]] at hj
           by_cases hja : j = at_.val
           · subst hja; rw [hown_val, List.getElem?_set_self hlt_o] at hgx; obtain rfl := Option.some.inj hgx; exact ho_own
           · rw [hown_eq j hja] at hgx; exact ho.v6_own j hj ox hgx hna,
         fun a ha_mem => by
           obtain ⟨j, hj, ox, hgx, hxa, hxna⟩ := ho.v6_mem a ha_mem
           rw [show l''.nd.own_len = l.nd.own_len by rw [← hl''_eq]]
           by_cases hja : j = at_.val
           · subst hja; rw [hoget] at hgx; obtain rfl := Option.some.inj hgx
             exact ⟨at_.val, hlt, { o with dad := { sent := i1 }, deadline := dl, last := now, refused := .Never },
               by rw [hown_val, List.getElem?_set_self hlt_o], hxa, hxna⟩
           · exact ⟨j, hj, ox, by rw [hown_eq j hja]; exact hgx, hxa, hxna⟩,
         fun s hs c hc h16 hltc hno h0 h1 hm => by
           obtain ⟨j, hj, ox, hgx, hxa, hxst⟩ := ho.v6_anycast_mem s hs c hc h16 hltc hno h0 h1 hm
           have hne : j ≠ at_.val := fun hja => by subst hja; rw [hoget] at hgx; obtain rfl := Option.some.inj hgx; rw [htent] at hxst; cases hxst
           exact ⟨j, by rw [show l''.nd.own_len = l.nd.own_len by rw [← hl''_eq]]; exact hj, ox, by rw [hown_eq j hne]; exact hgx, hxa, hxst⟩,
         fun j hj ox hgx => by
           rw [show l''.nd.own_len = l.nd.own_len by rw [← hl''_eq]] at hj
           by_cases hja : j = at_.val
           · subst hja; rw [hown_val, List.getElem?_set_self hlt_o] at hgx; obtain rfl := Option.some.inj hgx; exact ho.v6_answers at_.val hlt o hoget
           · rw [hown_eq j hja] at hgx; exact ho.v6_answers j hj ox hgx,
         fun j hj ox hgx => by
           rw [show l''.nd.own_len = l.nd.own_len by rw [← hl''_eq]] at hj
           by_cases hja : j = at_.val
           · subst hja; rw [hown_val, List.getElem?_set_self hlt_o] at hgx; obtain rfl := Option.some.inj hgx; exact ⟨haddr0, haddr1, haddr_nmc⟩
           · rw [hown_eq j hja] at hgx; exact ho.v6_valid j hj ox hgx,
         fun j hj ox hgx hstx => by
           rw [show l''.nd.own_len = l.nd.own_len by rw [← hl''_eq]] at hj
           by_cases hja : j = at_.val
           · subst hja; rw [hown_val, List.getElem?_set_self hlt_o] at hgx; obtain rfl := Option.some.inj hgx; exact ho_na
           · rw [hown_eq j hja] at hgx; exact ho.tentative_non_anycast j hj ox hgx hstx,
         fun j1 j2 hj1 hj2 hne o1 o2 hg1 hg2 => by
           rw [show l''.nd.own_len = l.nd.own_len by rw [← hl''_eq]] at hj1 hj2
           have hga : ∀ j < l.nd.own_len.val, ∀ ox, l''.nd.own.val[j]? = some ox → ∃ oy, l.nd.own.val[j]? = some oy ∧ ox.address = oy.address :=
             fun j _ ox hgx => by
               by_cases hja : j = at_.val
               · subst hja; rw [hown_val, List.getElem?_set_self hlt_o] at hgx; obtain rfl := Option.some.inj hgx; exact ⟨o, hoget, rfl⟩
               · rw [hown_eq j hja] at hgx; exact ⟨ox, hgx, rfl⟩
           obtain ⟨y1, hy1, ha1⟩ := hga j1 hj1 o1 hg1; obtain ⟨y2, hy2, ha2⟩ := hga j2 hj2 o2 hg2
           rw [ha1, ha2]; exact ho.own_nodup j1 j2 hj1 hj2 hne y1 y2 hy1 hy2,
         by rw [← hl''_eq]; exact ho.retrans_ms_eq, by rw [← hl''_eq]; exact ho.unreachable_ms_eq, by rw [← hl''_eq]; exact ho.receive_limit_eq⟩
      untested_inv := fun _ =>
        { tentative_untested := fun j hj ox hgx hstx h0x => by
            rw [show l''.nd.own_len = l.nd.own_len by rw [← hl''_eq]] at hj
            have hne : j ≠ at_.val := fun hja => by
              subst hja; rw [hown_val, List.getElem?_set_self hlt_o] at hgx; obtain rfl := Option.some.inj hgx
              have : i1.val = 0 := congrArg UScalar.val h0x; omega
            rw [hown_eq j hne] at hgx
            have hmem := hu.tentative_untested j hj ox hgx hstx h0x
            have hne_a := ho.own_nodup j at_.val hj hlt hne ox o hgx hoget
            have hne_pair : (p, (core.num.U128.to_be_bytes ox.address).val) ≠ (p, aBytes) := fun heq => hne_a (by
              have h1 : core.num.U128.to_be_bytes ox.address = core.num.U128.to_be_bytes o.address := (Std.Array.eq_iff _ _).mpr (congrArg Prod.snd heq)
              have h2 := congrArg core.num.U128.from_be_bytes h1; rw [AddressOctets.u128_from_to, AddressOctets.u128_from_to] at h2; exact h2)
            rw [hunt_split] at hmem; simp only [List.mem_append, List.mem_cons] at hmem
            rcases hmem with h1 | hEq | h2
            · exact List.mem_append_left _ h1
            · exact absurd hEq hne_pair
            · exact List.mem_append_right _ h2
          tentative_tested := fun j hj ox hgx hstx hnzx => by
            rw [show l''.nd.own_len = l.nd.own_len by rw [← hl''_eq]] at hj
            by_cases hja : j = at_.val
            · subst hja; rw [hown_val, List.getElem?_set_self hlt_o] at hgx; obtain rfl := Option.some.inj hgx
              dsimp only [v']; rw [hnow_ms, hprobe_nonce]
              exact List.mem_append_right _ (List.mem_singleton_self _)
            · rw [hown_eq j hja] at hgx
              exact List.mem_append_left _ (hu.tentative_tested j hj ox hgx hstx hnzx)
          tested_in_own := fun x hx hxp => by
            dsimp only [v'] at hx; rw [List.mem_append, List.mem_singleton] at hx
            rcases hx with hm | rfl
            · exact hu.tested_in_own x hm hxp
            · exact ho_own
          tested_nonce_eq := fun j hj ox hgx hstx t optN hmem => by
            rw [show l''.nd.own_len = l.nd.own_len by rw [← hl''_eq]] at hj
            dsimp only [v'] at hmem; rw [List.mem_append, List.mem_singleton] at hmem
            by_cases hja : j = at_.val
            · subst hja; rw [hown_val, List.getElem?_set_self hlt_o] at hgx; obtain rfl := Option.some.inj hgx
              rcases hmem with hm | heq
              · exact absurd hsent0 (hu.tested_nonce_eq at_.val hlt o hoget htent t optN hm).1
              · refine ⟨fun h0 => by have : i1.val = 0 := congrArg UScalar.val h0; omega, ?_, ?_⟩
                · have hopt : optN = probeNonce outW.val :=
                    congrArg (fun x : Nat × Octets × Nat × Option Octets => x.2.2.2) heq
                  rw [hopt, hprobe_nonce]
                · have ht_eq : t = v.ms := congrArg (fun x : Nat × Octets × Nat × Option Octets => x.2.2.1) heq
                  exact ht_eq.trans hnow_ms.symm
            · rw [hown_eq j hja] at hgx
              rcases hmem with hm | heq
              · exact hu.tested_nonce_eq j hj ox hgx hstx t optN hm
              · exfalso
                have hne_a := ho.own_nodup j at_.val hj hlt hja ox o hgx hoget
                have ha_eq : (core.num.U128.to_be_bytes ox.address).val = aBytes :=
                  congrArg (fun x : Nat × Octets × Nat × Option Octets => x.2.1) heq
                have h1 : core.num.U128.to_be_bytes ox.address = core.num.U128.to_be_bytes o.address :=
                  (Std.Array.eq_iff _ _).mpr ha_eq
                have h2 := congrArg core.num.U128.from_be_bytes h1
                rw [AddressOctets.u128_from_to, AddressOctets.u128_from_to] at h2; exact hne_a h2
          tentative_nonce_lt := fun j hj ox hgx hstx => by
            rw [show l''.nd.own_len = l.nd.own_len by rw [← hl''_eq]] at hj
            by_cases hja : j = at_.val
            · subst hja; rw [hown_val, List.getElem?_set_self hlt_o] at hgx; obtain rfl := Option.some.inj hgx
              exact hu.tentative_nonce_lt at_.val hlt o hoget htent
            · rw [hown_eq j hja] at hgx; exact hu.tentative_nonce_lt j hj ox hgx hstx
          duplicate_failed := fun j hj ox hgx hdup => by
            rw [show l''.nd.own_len = l.nd.own_len by rw [← hl''_eq]] at hj
            by_cases hja : j = at_.val
            · subst hja; rw [hown_val, List.getElem?_set_self hlt_o] at hgx; obtain rfl := Option.some.inj hgx
              rw [htent] at hdup; cases hdup
            · rw [hown_eq j hja] at hgx; exact hu.duplicate_failed j hj ox hgx hdup
          failed_in_own := hu.failed_in_own
          non_duplicate_not_failed := fun j hj ox hgx hnd => by
            rw [show l''.nd.own_len = l.nd.own_len by rw [← hl''_eq]] at hj
            by_cases hja : j = at_.val
            · subst hja; rw [hown_val, List.getElem?_set_self hlt_o] at hgx; obtain rfl := Option.some.inj hgx
              exact hu.non_duplicate_not_failed at_.val hlt o hoget (by rw [htent]; simp)
            · rw [hown_eq j hja] at hgx; exact hu.non_duplicate_not_failed j hj ox hgx hnd
          assigned_tested := fun j hj ox hgx has hna => by
            rw [show l''.nd.own_len = l.nd.own_len by rw [← hl''_eq]] at hj
            have hne : j ≠ at_.val := fun hja => by
              subst hja; rw [hown_val, List.getElem?_set_self hlt_o] at hgx; obtain rfl := Option.some.inj hgx
              rw [htent] at has; cases has
            rw [hown_eq j hne] at hgx
            obtain ⟨⟨t, on_, hm⟩, hle⟩ := hu.assigned_tested j hj ox hgx has hna
            refine ⟨⟨t, on_, List.mem_append_left _ hm⟩, fun t' on' hm' => ?_⟩
            dsimp only [v'] at hm'; rw [List.mem_append, List.mem_singleton] at hm'
            rcases hm' with h1 | heq
            · exact hle t' on' h1
            · exfalso
              have hne_a := ho.own_nodup j at_.val hj hlt hne ox o hgx hoget
              have ha_eq : (core.num.U128.to_be_bytes ox.address).val = aBytes :=
                congrArg (fun x : Nat × Octets × Nat × Option Octets => x.2.1) heq
              have h1 : core.num.U128.to_be_bytes ox.address = core.num.U128.to_be_bytes o.address := (Std.Array.eq_iff _ _).mpr ha_eq
              have h2 := congrArg core.num.U128.from_be_bytes h1
              rw [AddressOctets.u128_from_to, AddressOctets.u128_from_to] at h2; exact hne_a h2 }
      owed_inv := fun _ => places_owed_inv_of_ring_eq (h.owed_inv heth) (by rw [← hl''_eq]) (by rw [← hl''_eq]) (by rw [← hl''_eq])
      wanted_inv := fun _ => ⟨by rw [← hl''_eq]; exact hw.delay_wanted, by rw [← hl''_eq]; exact hw.probe_wanted,
        by rw [← hl''_eq]; exact hw.unicast_ns_probe, by rw [← hl''_eq]; exact hw.cache_valid⟩
      asked_inv := fun _ => ⟨ha.spacing, by rw [← hl''_eq]; exact ha.v4_backed, by rw [← hl''_eq]; exact ha.v6_backed,
        by rw [← hl''_eq]; exact ha.v4_asked_le_now, by rw [← hl''_eq]; exact ha.v6_asked_le_now, by rw [← hl''_eq]; exact ha.now_le_ms⟩
      lookup_inv := fun _ => ⟨by rw [← hl''_eq]; exact hl.v4_used_tail, by rw [← hl''_eq]; exact hl.v4_nb_nodup,
        by rw [← hl''_eq]; exact hl.v4_empty_asked, by rw [← hl''_eq]; exact hl.v4_failed_le,
        fun n hn hp => by
          rw [show l''.neighbours = l.neighbours by rw [← hl''_eq]] at hn
          obtain ⟨h1, h2, h3, h4, h5, rest⟩ := hl.v4_lookups n hn hp
          exact ⟨h1, h2, h3, by unfold Link.broadcast_hop4 Link.broadcast4 at h4 ⊢; rw [← hl''_eq]; exact h4, h5, rest⟩,
        by rw [← hl''_eq]; exact hl.v6_lookups⟩ }⟩

/-! ## 2. `discovery::Link::emit_ns` containment on Ethernet -/

private theorem places_ready_ns_spec {s : PLink} {now : U64} {place : Usize}
    (hns : discovery.Link.ready_ns Effect.Places.placesMem s now = ok place)
    (hlt : place < 8#usize) :
    ∃ src n, nd.Nd.assigned_source Effect.Places.placesMem s.nd = ok src ∧ src ≠ 0#u128 ∧
      s.nd.cache.val[place.val]? = some n ∧ n.address ≠ 0#u128 ∧ n.want_ns ≠ .Nothing ∧
      when_elapsed n.ns_spaced_from now s.nd.retrans_ms = ok true := by
  unfold discovery.Link.ready_ns at hns; rw [Effect.Interface.places_cache_len_eq, Std.bind_ok] at hns
  obtain ⟨src, hsrc, hns⟩ := Library.bind_ok_inv hns
  by_cases h0 : src = 0#u128
  · rw [ite_eq_left h0] at hns; have := Library.ok_inj hns; subst this; exact absurd hlt (by decide)
  · rw [ite_eq_right h0] at hns
    change Std.bind (Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache) _ = _ at hns
    rw [LinkLayerState.array_as_ref_eq, Std.bind_ok] at hns
    have hscan : ∀ (k : Nat) (pl : Usize), 8 - pl.val = k → pl.val ≤ 8 →
        discovery.Link.ready_ns_loop Effect.Places.placesMem s.medium s.receive_limit s.device_mtu s.address s.addresses s.addresses_len s.ipv4_broadcasts s.broadcasts_capacity s.broadcasts_len s.neighbours s.neighbours_used s.neighbour_hint s.keep_ms s.unreachable_ms s.nd.own s.nd.own_len s.nd.cache s.nd.routers s.nd.base_reachable_ms s.nd.reachable_ms s.nd.retrans_ms s.nd.cur_hop_limit s.nd.link_mtu s.nd.dad_transmits s.nd.solicitations s.nd.solicit_at s.nd.random s.nd.nonces s.nd.generation s.nd.router_told s.nd.router_next s.nd.dests s.nd.enabled s.nd.enabled_at s.nd.rs_delay s.nd.last_rs s.nd.ns_unheld s.nd.dest_next s.owed s.owed_start s.owed_len s.owed_up s.owed_up_start s.owed_up_len s.upward_notices s.now s.due s.arp_due s.deferred s.last_deferral s.prior_deferral now 8#usize s.nd.cache.to_slice pl = ok place →
        ∃ n, s.nd.cache.val[place.val]? = some n ∧ n.address ≠ 0#u128 ∧ n.want_ns ≠ .Nothing ∧
          when_elapsed n.ns_spaced_from now s.nd.retrans_ms = ok true := by
      intro k; induction k with
      | zero =>
        intro pl _ _ hr
        rw [discovery.Link.ready_ns_loop.eq_1, ite_eq_right (by scalar_tac)] at hr
        have := Library.ok_inj hr; subst this; exact absurd hlt (by decide)
      | succ k ih =>
        intro pl _ _ hr
        rw [discovery.Link.ready_ns_loop.eq_1, ite_eq_left (by scalar_tac)] at hr
        obtain ⟨n, hn, hr⟩ := Library.bind_ok_inv hr
        obtain ⟨_, hnget⟩ := places_slice_get_eq s.nd.cache hn
        obtain ⟨b1, hb1, hr⟩ := Library.bind_ok_inv hr
        obtain ⟨b2, hb2, hr⟩ := Library.bind_ok_inv hr
        split at hr
        · rename_i hcond
          have hpl_eq : pl = place := Library.ok_inj hr; subst hpl_eq
          have h1 := (Bool.and_eq_true _ _ |>.mp hcond).1
          have hb2t : b2 = true := (Bool.and_eq_true _ _ |>.mp hcond).2
          have hne0 : n.address ≠ 0#u128 := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp h1).1
          have hwn : n.want_ns ≠ .Nothing := fun hw => by
            rw [hw] at hb1; obtain rfl := Library.ok_inj hb1; have := (Bool.and_eq_true _ _ |>.mp h1).2; simp at this
          rw [hb2t] at hb2; exact ⟨n, hnget, hne0, hwn, hb2⟩
        · obtain ⟨pl1, hpl1, hr⟩ := Library.bind_ok_inv hr
          have hpl1v : pl1.val = pl.val + 1 := by rw [Library.add_val hpl1]; rfl
          exact ih pl1 (by omega) (by omega) hr
    obtain ⟨n, hnget, hne0, hwn, hsp⟩ := hscan 8 0#usize rfl (by decide) hns
    exact ⟨src, n, hsrc, h0, hnget, hne0, hwn, hsp⟩

private theorem places_u128_bytes_inj {a b : U128}
    (h : (core.num.U128.to_be_bytes a).val = (core.num.U128.to_be_bytes b).val) : a = b := by
  have h1 : core.num.U128.to_be_bytes a = core.num.U128.to_be_bytes b := (Std.Array.eq_iff _ _).mpr h
  have h2 := congrArg core.num.U128.from_be_bytes h1
  rw [AddressOctets.u128_from_to, AddressOctets.u128_from_to] at h2; exact h2

private theorem places_assigned_source_mem {s : PLink} {src : U128}
    (hinv : PlacesLinkInv s)
    (hsrc : nd.Nd.assigned_source Effect.Places.placesMem s.nd = ok src) (hne0 : src ≠ 0#u128) :
    ∃ j < s.nd.own_len.val, ∃ o, s.nd.own.val[j]? = some o ∧ o.address = src ∧ o.anycast = false ∧ o.state = .Assigned := by
  unfold nd.Nd.assigned_source at hsrc
  obtain ⟨owned, howned, hloop⟩ := Library.bind_ok_inv hsrc
  obtain ⟨holen, hoget⟩ := Top.places_nd_owned_spec hinv.own_len_le howned
  have hscan : ∀ (k : Nat) (idx : Usize), owned.length - idx.val = k → idx.val ≤ owned.length →
      nd.Nd.assigned_source_loop owned idx = ok src →
      ∃ j < owned.length, ∃ o, owned.val[j]? = some o ∧ o.address = src ∧ o.anycast = false ∧ o.state = .Assigned := by
    intro k; induction k with
    | zero => intro idx _ _ hr; rw [nd.Nd.assigned_source_loop.eq_1, ite_eq_right (by have := Slice.len_val owned; scalar_tac)] at hr; exact absurd (Library.ok_inj hr).symm hne0
    | succ k ih =>
      intro idx _ _ hr
      rw [nd.Nd.assigned_source_loop.eq_1, ite_eq_left (by have := Slice.len_val owned; scalar_tac)] at hr
      obtain ⟨o, ho, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨o', ho', ho'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec owned idx (by omega))
      obtain rfl := Library.ok_inj (ho.symm.trans ho')
      cases hs : o.state with
      | Assigned =>
        rw [hs] at hr
        cases ha : o.anycast with
        | false =>
          rw [ha] at hr; simp only [Std.bind_ok, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_true, ↓reduceIte] at hr
          exact ⟨idx.val, by omega, o, by rw [List.getElem?_eq_getElem (by rw [← Slice.length]; omega)]; exact congrArg some ho'v.symm, Library.ok_inj hr, ha, hs⟩
        | true =>
          rw [ha] at hr; simp only [Std.bind_ok, not_true_eq_false, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hr
          obtain ⟨idx1, hidx1, hr⟩ := Library.bind_ok_inv hr
          exact ih idx1 (by have := Library.add_val hidx1; scalar_tac) (by have := Library.add_val hidx1; scalar_tac) hr
      | Tentative =>
        rw [hs] at hr; simp only [Std.bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hr
        obtain ⟨idx1, hidx1, hr⟩ := Library.bind_ok_inv hr
        exact ih idx1 (by have := Library.add_val hidx1; scalar_tac) (by have := Library.add_val hidx1; scalar_tac) hr
      | Duplicate =>
        rw [hs] at hr; simp only [Std.bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hr
        obtain ⟨idx1, hidx1, hr⟩ := Library.bind_ok_inv hr
        exact ih idx1 (by have := Library.add_val hidx1; scalar_tac) (by have := Library.add_val hidx1; scalar_tac) hr
  obtain ⟨j, hj, o, hog, ha, hna⟩ := hscan owned.length 0#usize (by simp) (Nat.zero_le _) hloop
  rw [holen] at hj; rw [hoget j hj] at hog; exact ⟨j, hj, o, hog, ha, hna⟩

/-- `discovery::Link::emit_ns` on Ethernet emits a valid `View.Question.solicit`
frame, satisfies `RequestSpacing` and `View.MayAsk` (`.first` for `.Incomplete`,
`.again` for `.Probe`), and preserves `PlacesLinkStateRel`. -/
theorem places_emit_ns_eth {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {l l'' : PLink} {now : U64} {place : Usize} {out out' : Slice U8}
    (h : PlacesLinkStateRel p set v l) (heth : l.medium = .Ethernet) (hnow : l.now = now)
    (hms : now.val = v.ms)
    (hns : discovery.Link.ready_ns Effect.Places.placesMem l now = ok place)
    (hlt : place < 8#usize)
    (hlen : out.length = 86)
    (hinv'' : PlacesLinkInv l'') (hextra'' : Top.ExtraSettleInv l'')
    (hemit : discovery.Link.emit_ns Effect.Places.placesMem l now place out = ok (l'', out')) :
    out'.length = out.length ∧
    ∃ v', LinkEmittedMove p out'.val v v' ∧ PlacesLinkStateRel p set v' l'' := by
  obtain ⟨src, n, hsrc, hsrc_ne0, hnget, hne0, hwn, hsp_ok⟩ := places_ready_ns_spec hns hlt
  have hsrc_not1 : src ≠ 1#u128 := by
    obtain ⟨j, hj, ox, hgx, hax, _⟩ := places_assigned_source_mem h.inv hsrc hsrc_ne0
    rw [← hax]; exact ((h.own_inv heth).v6_valid j hj ox hgx).2.1
  have hn_mem : n ∈ l.nd.cache.val := List.mem_of_getElem? hnget
  have hcdi := h.extra.cache_deadline_inv place.val hlt n hnget hne0
  have hnf : n.failed = false := by cases hf : n.failed with | false => rfl | true => exact absurd (hcdi.1 hf).1 hwn
  have hreach_cases : n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe := hcdi.2.1 hwn
  have hn_valid : n.address ≠ 1#u128 ∧ (core.num.U128.to_be_bytes n.address).val.getD 0 0#u8 ≠ 255#u8 :=
    (h.wanted_inv heth).cache_valid n hn_mem hne0
  obtain ⟨g, hg_run, _, hg_oct, hg_ne0, hg_ne1, _⟩ := places_solicited_node_octets n.address
  obtain ⟨gm, hgm_run, hgm_oct⟩ := places_group_link_octets g
  let dst : U128 := match n.want_ns with | .Multicast => g | .Unicast | .Nothing => n.address
  let toM : Std.Array U8 6#usize := match n.want_ns with | .Multicast => gm | .Unicast | .Nothing => n.entry.link
  let msg : ndwire.NdOut :=
    { header := .NeighborSolicitation n.address, source := src, destination := dst, «to» := toM,
      option := .Source, anycast_at := .Never }
  have hout_len : out.length = 14 + 40 + (LinkNdEmitRfc.kindOf msg.header).fixedLen + LinkLayerNdWire.optLen msg := by
    rw [hlen]; rfl
  have hdst_ne0 : dst ≠ 0#u128 := by cases hw : n.want_ns <;> simp [dst, hw, hg_ne0, hne0]
  have hdst_ne1 : dst ≠ 1#u128 := by cases hw : n.want_ns <;> simp [dst, hw, hg_ne1, hn_valid.1]
  have hpm_ok : ∀ sl : Slice U8, sl.val = LinkLayerNdWire.optBytes msg l.address →
      ∃ pm, fictionet_proto_link.ndp.PutMessage.new
        { source := msg.source, destination := msg.destination, hop_limit := fictionet_proto_link.ndp.HOP_LIMIT, extension_length := 0#usize, security_overhead := 0#usize, checksum_destination := none } msg.header sl = ok (.Ok pm) := by
    intro sl hsl
    have hsrc_nunsp : _root_.Link.Nd.isUnspecified (LinkWire.ip6 src.val) = false := by
      rw [← LinkLayerNdWire.ip6Of_eq_ip6, LinkLayerState.isUnspecified_ip6Of]; exact decide_eq_false hsrc_ne0
    have hval : fictionet_proto_link.ndp.validate_header msg.header
        { source := msg.source, destination := msg.destination, hop_limit := fictionet_proto_link.ndp.HOP_LIMIT, extension_length := 0#usize, security_overhead := 0#usize, checksum_destination := none } = ok (.Ok ()) :=
      (LinkNdValidate.validate_header_accepts msg.header _).mpr ⟨places_isMulticast_false_of_byte0_ne hn_valid.2, fun hu => by rw [hsrc_nunsp] at hu; cases hu⟩
    have hsent : fictionet_proto_link.ndp.sent_header msg.header
        { source := msg.source, destination := msg.destination, hop_limit := fictionet_proto_link.ndp.HOP_LIMIT, extension_length := 0#usize, security_overhead := 0#usize, checksum_destination := none } = ok (.Ok ()) :=
      LinkNdSender.sent_header_others msg.header _ hdst_ne0 hdst_ne1 hsrc_not1 (fun _ _ _ _ _ _ hc => by cases hc)
        (fun hc => hne0 (by injection hc)) (fun hc => hn_valid.1 (by injection hc))
    refine LinkNdEncode.put_message_accepts LinkWire.hop_limit_eq
      hval hsent (fun _ _ h0 => absurd h0 hsrc_ne0)
      (by rw [hsl, LinkLayerNdWire.optBytes_length]
          simp [msg, LinkLayerNdWire.optLen, LinkNdEmitRfc.kindOf, _root_.Link.Nd.Kind.fixedLen, LinkNdRun.MAX]) ?_
    rw [hsl]; exact places_sendOpts_six _ src 1#u8 l.address (Or.inl rfl) (fun _ => hsrc_ne0)
  obtain ⟨outW, W, hwriteW, houtW_len, hW_len, houtW_val, _, hW_ns⟩ :=
    places_ndwire_write_octets l.address msg l.address out hout_len hpm_ok
  have hemit_run := hemit; unfold discovery.Link.emit_ns at hemit_run
  change (do
    let sl ← Array.Insts.CoreConvertAsRefSlice.as_ref l.nd.cache
    let n0 ← Slice.index_usize sl place
    let src0 ← nd.Nd.assigned_source Effect.Places.placesMem l.nd
    let (e, dst0, to0) ← match n0.want_ns with
      | .Nothing => ok (n0.entry, n0.address, n0.entry.link)
      | .Multicast => do let g0 ← nd.solicited_node n0.address; let a0 ← nd.group_link g0; ok (n0.entry, g0, a0)
      | .Unicast => ok (n0.entry, n0.address, n0.entry.link)
    let out1 ← write_header out to0 l.address IPV6
    let (s1s, back0) ← core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeFromUsizeSlice U8) out1 { start := HEADER }
    let s2s ← ndwire.write ({ header := .NeighborSolicitation n0.address, source := src0, destination := dst0, «to» := to0, option := .Source, anycast_at := .Never } : ndwire.NdOut) l.address s1s
    let (out2, dl) ← match e.reach with
      | .Incomplete => do let i ← lift (core.num.U64.saturating_add now l.nd.retrans_ms); let d ← discovery.active_at i; ok (back0 s2s, d)
      | .Reachable => do let i ← lift (core.num.U64.saturating_add now l.nd.reachable_ms); let d ← discovery.active_at i; ok (back0 s2s, d)
      | .Stale => ok (back0 s2s, core.num.U64.MAX)
      | .Delay => do let i ← lift (core.num.U64.saturating_add now nd.DELAY_FIRST_PROBE_TIME_MS); let d ← discovery.active_at i; ok (back0 s2s, d)
      | .Probe => do let i ← lift (core.num.U64.saturating_add now l.nd.retrans_ms); let d ← discovery.active_at i; ok (back0 s2s, d)
    let (s3m, back) ← Array.Insts.CoreConvertAsMutSlice.as_mut l.nd.cache
    let (entry, put) ← Slice.index_mut_usize s3m place
    let sent1 ← lift (core.num.U8.saturating_add entry.sent 1#u8)
    let t := back (put { entry with since := now, deadline := dl, sent := sent1, want_ns := .Nothing, ns_spaced_from := .At now })
    let i1 ← discovery.Link.next_due Effect.Places.placesMem { l with nd := { l.nd with cache := t } }
    ok ({ l with nd := { l.nd with cache := t }, due := i1 }, out2)) = ok (l'', out') at hemit_run
  rw [LinkLayerState.array_as_ref_eq, Std.bind_ok] at hemit_run
  obtain ⟨n0, hn0, hemit_run⟩ := Library.bind_ok_inv hemit_run
  have hn0_eq : n0 = n := by
    have hg := (places_slice_get_eq l.nd.cache hn0).2; rw [hnget] at hg; exact (Option.some.inj hg).symm
  subst n0
  rw [hsrc, Std.bind_ok] at hemit_run
  have hmatch_dst : (match n.want_ns with
      | .Nothing => ok (n.entry, n.address, n.entry.link)
      | .Multicast => do let g0 ← nd.solicited_node n.address; let a0 ← nd.group_link g0; ok (n.entry, g0, a0)
      | .Unicast => ok (n.entry, n.address, n.entry.link)) = ok (n.entry, dst, toM) := by
    cases hw : n.want_ns <;> simp [dst, toM, hw, hg_run, hgm_run]
  rw [hmatch_dst, Std.bind_ok, Std.uncurry_apply_pair] at hemit_run
  obtain ⟨out1, hout1, hemit_run⟩ := Library.bind_ok_inv hemit_run
  obtain ⟨⟨s1s, back0⟩, hidx0, hemit_run⟩ := Library.bind_ok_inv hemit_run
  simp only [Std.uncurry_apply_pair] at hemit_run
  obtain ⟨s2s, hndw, hemit_run⟩ := Library.bind_ok_inv hemit_run
  have houtW_eq : back0 s2s = outW := by
    rw [hout1, Std.bind_ok, hidx0, Std.bind_ok, Std.uncurry_apply_pair, hndw, Std.bind_ok] at hwriteW
    exact Library.ok_inj hwriteW
  obtain ⟨⟨out2, dl⟩, hdl_step, hemit_run⟩ := Library.bind_ok_inv hemit_run
  simp only [Std.uncurry_apply_pair] at hemit_run
  have hout2_dl : out2 = outW ∧ dl.val = min (now.val + 1000) (U64.max - 1) := by
    have hret : l.nd.retrans_ms = 1000#u64 := (h.own_inv heth).retrans_ms_eq
    rcases hreach_cases with hinc | hpr
    · rw [hinc] at hdl_step; simp only [lift, Std.bind_ok] at hdl_step
      obtain ⟨d, hd, hok⟩ := Library.bind_ok_inv hdl_step; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok
      refine ⟨houtW_eq, ?_⟩; have hv := Top.places_active_at_sat_add_val hd; rw [hret] at hv; exact hv
    · rw [hpr] at hdl_step; simp only [lift, Std.bind_ok] at hdl_step
      obtain ⟨d, hd, hok⟩ := Library.bind_ok_inv hdl_step; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok
      refine ⟨houtW_eq, ?_⟩; have hv := Top.places_active_at_sat_add_val hd; rw [hret] at hv; exact hv
  rw [LinkLayerState.array_as_mut_eq, Std.bind_ok, Std.uncurry_apply_pair] at hemit_run
  obtain ⟨⟨entry, put⟩, himut, hemit_run⟩ := Library.bind_ok_inv hemit_run
  simp only [Std.uncurry_apply_pair, lift, Std.bind_ok] at hemit_run
  obtain ⟨due', _, hemit_run⟩ := Library.bind_ok_inv hemit_run
  obtain ⟨hl''_eq, hout'_eq⟩ := Library.ok_pair_inj hemit_run
  subst out'; rw [hout2_dl.1]
  let newRow : nd.Neighbour6 :=
    { n with since := now, deadline := dl, sent := core.num.U8.saturating_add n.sent 1#u8, want_ns := .Nothing, ns_spaced_from := .At now }
  obtain ⟨hlt_c, hget_e, hback_c⟩ := places_slice_index_mut_set l.nd.cache himut newRow
  rw [hnget] at hget_e; have heeq : entry = n := (Option.some.inj hget_e).symm; subst entry
  have hcache'' : l''.nd.cache.val = l.nd.cache.val.set place.val newRow := by rw [← hl''_eq]; exact hback_c
  let aBytes := (core.num.U128.to_be_bytes n.address).val
  let srcBytes := (core.num.U128.to_be_bytes src).val
  let dstBytes := (core.num.U128.to_be_bytes dst).val
  obtain ⟨j_src, hj_src, ox, hgx, hax, hna_x, has_x⟩ := places_assigned_source_mem h.inv hsrc hsrc_ne0
  have hsrc_bytes_eq : srcBytes = (core.num.U128.to_be_bytes ox.address).val := by simp [srcBytes, hax]
  have hsrc_own : srcBytes ∈ v.own p := hsrc_bytes_eq ▸ (h.own_inv heth).v6_own j_src hj_src ox hgx hna_x
  have hsrc_usable : (p, srcBytes) ∉ v.failed ∧ v.underTest p srcBytes = false := by
    rw [hsrc_bytes_eq]
    exact ⟨(h.untested_inv heth).non_duplicate_not_failed j_src hj_src ox hgx (by rw [has_x]; simp),
      assigned_non_anycast_not_underTest h heth hj_src hgx has_x hna_x⟩
  have hdst_reach : (dstBytes = aBytes ∨ dstBytes = RouterAccept.solicitedNode aBytes) ∧ v.Reaches p dstBytes toM.val := by
    cases hw : n.want_ns with
    | Nothing => exact absurd hw hwn
    | Multicast =>
      have hdst_eq : dstBytes = RouterAccept.solicitedNode aBytes := by simp [dstBytes, dst, hw, hg_oct, aBytes]
      have hto_eq : toM.val = [0x33#u8, 0x33#u8] ++ (RouterAccept.solicitedNode aBytes).drop 12 := by
        simp [toM, hw, hgm_oct, hg_oct, aBytes]
      exact ⟨Or.inr hdst_eq, hdst_eq ▸ hto_eq ▸ places_reaches_solicited_node v p aBytes (core.num.U128.to_be_bytes n.address).property⟩
    | Unicast =>
      have hdst_eq : dstBytes = aBytes := by simp [dstBytes, dst, hw, aBytes]
      have hpr_u := (h.wanted_inv heth).unicast_ns_probe n hn_mem hne0 hw
      have hres : nd.Nd.resolved Effect.Places.placesMem l.nd
          (core.num.U128.from_be_bytes (core.num.U128.to_be_bytes n.address)) = ok (some n.entry.link) := by
        rw [AddressOctets.u128_from_to]
        obtain ⟨pl, hpl, _⟩ := Top.places_nd_place_ok l.nd n.address
        have hpl_eq : pl = place := Top.places_nd_place_eq_of_nodup h.extra hlt hnget hne0 hpl
        subst hpl_eq; unfold nd.Nd.resolved nd.Nd.entry; rw [hpl, Std.bind_ok]
        change Std.bind (Std.bind (Array.Insts.CoreConvertAsRefSlice.as_ref l.nd.cache) _) _ = _
        rw [LinkLayerState.array_as_ref_eq, Std.bind_ok]
        have hlen8 : Slice.len l.nd.cache.to_slice = 8#usize :=
          UScalar.eq_of_val_eq (by rw [Slice.len_val, Slice.length, Array.val_to_slice, l.nd.cache.property])
        have hr0 : l.nd.cache.to_slice.index_usize pl = ok n := by
          obtain ⟨r0, hr0, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec l.nd.cache.to_slice pl (by simp [Slice.length, Array.val_to_slice, l.nd.cache.property]; exact hlt))
          have hg := (places_slice_get_eq l.nd.cache hr0).2; rw [hnget] at hg; rw [← Option.some.inj hg] at hr0; exact hr0
        rw [hlen8, ite_eq_right (fun h8 => by have : pl.val = 8 := congrArg UScalar.val h8; scalar_tac), hr0, Std.bind_ok, hpr_u.1, ite_eq_right Bool.false_ne_true, Std.bind_ok]
        dsimp only; rw [hpr_u.2, Std.bind_ok, ite_eq_right Bool.false_ne_true]
      have hto_eq : toM = n.entry.link := by simp [toM, hw]
      exact ⟨Or.inl hdst_eq, by rw [hdst_eq, hto_eq]; exact broadcastFreeReaches_to_reaches rfl (h.v6_resolved_reaches heth (core.num.U128.to_be_bytes n.address) n.entry.link hres)⟩
  have hquestion : v.Question p l.address.val aBytes outW.val := by
    refine .solicit hsrc_own hsrc_usable hdst_reach.1 ⟨(core.num.U128.to_be_bytes n.address).property,
      (core.num.U128.to_be_bytes src).property, toM.val, W, hdst_reach.2, ?_, ?_⟩
    · have hnsW := hW_ns n.address rfl
      have hopt : LinkLayerNdWire.optBytes msg l.address = ownOption 1 l.address.val := rfl
      rw [hopt] at hnsW; exact hnsW
    · have hpad : padding (54 + W.length) = [] := by
        unfold padding; rw [hW_len]; simp [msg, LinkNdEmitRfc.kindOf, _root_.Link.Nd.Kind.fixedLen, LinkLayerNdWire.optLen]
      rw [houtW_val, hpad, List.append_nil]
  have hspaced_a : ∀ t, (p, aBytes, t) ∈ v.asked → t + 1000 ≤ v.ms := by
    intro t ht
    rcases (h.asked_inv heth).v6_backed aBytes t ht (core.num.U128.to_be_bytes n.address).property with hle | ⟨addr, _, hab, hcase⟩
    · rw [hnow, hms] at hle; exact hle
    · have haddr_eq : addr = n.address := places_u128_bytes_inj hab; subst haddr_eq
      rcases hcase with ⟨m, hm, hma, _, ta, hta, hmin⟩ | ⟨hnone, _⟩
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
        have hj8 : j < 8 := by rw [l.nd.cache.property] at hj; exact hj
        have hjeq : j = place.val := by
          by_contra hne_j
          exact h.extra.cache_nodup j place.val hj8 hlt hne_j _ n (List.getElem?_eq_getElem hj) hnget (hma.symm ▸ hne0) hma
        have hmeq : l.nd.cache.val[j]'hj = n := Option.some.inj (by rw [← List.getElem?_eq_getElem hj, hjeq, hnget])
        rw [hmeq] at hta; rw [hta, LinkLayerState.when_elapsed_spec, (h.own_inv heth).retrans_ms_eq] at hsp_ok
        have hta_sp : ta.val + 1000 ≤ v.ms := by
          have := of_decide_eq_true (Library.ok_inj hsp_ok)
          rw [show (1000#u64 : U64).val = 1000 from rfl, hms] at this; exact this
        have hta_le : ta.val ≤ v.ms := by have := (h.asked_inv heth).v6_asked_le_now.1 n hn_mem ta hta; rw [hnow, hms] at this; exact this
        have hms_lt := places_view_ms_lt_max v; omega
      · exact absurd rfl (hnone n hn_mem)
  have hall_sp := places_request_spacing_all_append (h.asked_inv heth) hspaced_a
  have hst_v : v.Station p l.address.val := places_view_station_of_ethernet h.at_port h heth
  have hns_sent_lt3 : n.sent.val < 3 := by
    rcases hreach_cases with hinc | hpr
    · exact ((h.lookup_inv heth).v6_lookups n hn_mem hne0 hnf hinc).2.2.1 hwn
    · exact ((h.wanted_inv heth).probe_wanted n hn_mem hne0 hnf hpr).2.1 hwn
  have hnew_sent : newRow.sent.val = n.sent.val + 1 := by
    dsimp only [newRow]; rw [core.num.U8.saturating_add_val_eq, UScalar.max_U8_eq]
    have h255 : U8.max = 255 := by simp [U8.max, U8.numBits]
    have h1 : (1#u8 : U8).val = 1 := rfl; omega
  have hres_eq : ∀ (a0 : Std.Array U8 16#usize) (mac0 : Std.Array U8 6#usize),
      nd.Nd.resolved Effect.Places.placesMem l''.nd (core.num.U128.from_be_bytes a0) = ok (some mac0) →
      nd.Nd.resolved Effect.Places.placesMem l.nd (core.num.U128.from_be_bytes a0) = ok (some mac0) := by
    intro a0 mac0 hr
    have hpl_eq : ∀ x : U128, nd.Nd.place Effect.Places.placesMem l''.nd x = nd.Nd.place Effect.Places.placesMem l.nd x := by
      intro x; unfold nd.Nd.place
      change Std.bind (Array.Insts.CoreConvertAsRefSlice.as_ref l''.nd.cache) _ = Std.bind (Array.Insts.CoreConvertAsRefSlice.as_ref l.nd.cache) _
      rw [LinkLayerState.array_as_ref_eq, LinkLayerState.array_as_ref_eq, Std.bind_ok, Std.bind_ok]
      have hlen8'' : Slice.len l''.nd.cache.to_slice = 8#usize := UScalar.eq_of_val_eq (by rw [Slice.len_val, Slice.length, Array.val_to_slice, l''.nd.cache.property])
      have hlen8 : Slice.len l.nd.cache.to_slice = 8#usize := UScalar.eq_of_val_eq (by rw [Slice.len_val, Slice.length, Array.val_to_slice, l.nd.cache.property])
      rw [hlen8'', hlen8]
      by_cases hx0 : x = 0#u128
      · simp [hx0]
      · simp only [hx0, ↓reduceIte]
        have hlp : ∀ (k : Nat) (i : Usize), 8 - i.val = k → i.val ≤ 8 →
            nd.Nd.place_loop x l''.nd.cache.to_slice i = nd.Nd.place_loop x l.nd.cache.to_slice i := by
          intro k; induction k with
          | zero => intro i _ _; rw [nd.Nd.place_loop.eq_1, nd.Nd.place_loop.eq_1, hlen8'', hlen8, ite_eq_right (by scalar_tac), ite_eq_right (by scalar_tac)]
          | succ k ih =>
            intro i _ _
            rw [nd.Nd.place_loop.eq_1, nd.Nd.place_loop.eq_1, hlen8'', hlen8, ite_eq_left (by scalar_tac), ite_eq_left (by scalar_tac)]
            obtain ⟨r1, hr1, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec l''.nd.cache.to_slice i (by simp [Slice.length, Array.val_to_slice, l''.nd.cache.property]; scalar_tac))
            obtain ⟨r0, hr0, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec l.nd.cache.to_slice i (by simp [Slice.length, Array.val_to_slice, l.nd.cache.property]; scalar_tac))
            rw [hr1, hr0, Std.bind_ok, Std.bind_ok]
            have ha_eq : r1.address = r0.address := by
              have hg1 := (places_slice_get_eq l''.nd.cache hr1).2; have hg0 := (places_slice_get_eq l.nd.cache hr0).2; rw [hcache''] at hg1
              by_cases hip : i.val = place.val
              · rw [hip, List.getElem?_set_self hlt_c] at hg1; obtain rfl := Option.some.inj hg1; rw [hip, hnget] at hg0; obtain rfl := Option.some.inj hg0; rfl
              · rw [List.getElem?_set_ne (Ne.symm hip), hg0] at hg1; rw [Option.some.inj hg1]
            rw [ha_eq]
            by_cases hhit : r0.address = x
            · simp [hhit]
            · simp only [hhit, ↓reduceIte]
              obtain ⟨i1, hi1, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
              simp only [hi1, Std.bind_ok]; exact ih i1 (by have := Library.add_val hi1; scalar_tac) (by have := Library.add_val hi1; scalar_tac)
        exact hlp 8 0#usize rfl (by decide)
    unfold nd.Nd.resolved nd.Nd.entry at hr ⊢; rw [hpl_eq] at hr
    obtain ⟨oent, hoent, hr⟩ := Library.bind_ok_inv hr; obtain ⟨pl, hpl, hoent⟩ := Library.bind_ok_inv hoent
    rw [hpl, Std.bind_ok]
    change Std.bind (Array.Insts.CoreConvertAsRefSlice.as_ref l''.nd.cache) _ = _ at hoent
    change Std.bind (Std.bind (Array.Insts.CoreConvertAsRefSlice.as_ref l.nd.cache) _) _ = _
    rw [LinkLayerState.array_as_ref_eq, Std.bind_ok] at hoent; rw [LinkLayerState.array_as_ref_eq, Std.bind_ok]
    have hlen8'' : Slice.len l''.nd.cache.to_slice = 8#usize := UScalar.eq_of_val_eq (by rw [Slice.len_val, Slice.length, Array.val_to_slice, l''.nd.cache.property])
    have hlen8 : Slice.len l.nd.cache.to_slice = 8#usize := UScalar.eq_of_val_eq (by rw [Slice.len_val, Slice.length, Array.val_to_slice, l.nd.cache.property])
    rw [hlen8''] at hoent; rw [hlen8]
    by_cases hpl8 : pl = 8#usize
    · rw [ite_eq_left hpl8] at hoent; obtain rfl := Library.ok_inj hoent; cases Library.ok_inj hr
    · rw [ite_eq_right hpl8] at hoent; rw [ite_eq_right hpl8]
      obtain ⟨r1, hr1, hoent⟩ := Library.bind_ok_inv hoent
      have hpl_lt : pl.val < 8 := by obtain ⟨hle, _, _⟩ := Top.places_nd_place_spec hpl; have : pl.val ≠ 8 := fun hc => hpl8 (UScalar.eq_of_val_eq hc); omega
      obtain ⟨r0, hr0, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec l.nd.cache.to_slice pl (by simp [Slice.length, Array.val_to_slice, l.nd.cache.property]; exact hpl_lt))
      rw [hr0, Std.bind_ok]
      have hfe_eq : r1.failed = r0.failed ∧ r1.entry = r0.entry := by
        have hg1 := (places_slice_get_eq l''.nd.cache hr1).2; have hg0 := (places_slice_get_eq l.nd.cache hr0).2; rw [hcache''] at hg1
        by_cases hip : pl.val = place.val
        · rw [hip, List.getElem?_set_self hlt_c] at hg1; obtain rfl := Option.some.inj hg1; rw [hip, hnget] at hg0; obtain rfl := Option.some.inj hg0; exact ⟨rfl, rfl⟩
        · rw [List.getElem?_set_ne (Ne.symm hip), hg0] at hg1; obtain rfl := Option.some.inj hg1; exact ⟨rfl, rfl⟩
      rw [hfe_eq.1, hfe_eq.2] at hoent; rw [hoent, Std.bind_ok]; exact hr
  have hbuild_rel : ∀ (v' : View R),
      v'.ports = v.ports → v'.now = v.now → v'.heard = v.heard → v'.owed = v.owed → v'.untested = v.untested →
      v'.tested = v.tested → v'.failed = v.failed →
      v'.asked = v.asked ++ [(p, aBytes, v.ms)] →
      PlacesWantedInv p v' l'' → PlacesLookupInv p v' l'' → PlacesLinkStateRel p set v' l'' := by
    intro v' hvp hvn hvh hvo hvu hvt hvf hva hw' hl'
    have hvms : v'.ms = v.ms := by unfold View.ms; rw [hvn]
    have hcoh := h.coh heth; have ho := h.own_inv heth; have ha := h.asked_inv heth
    have hown_v' : v'.own p = v.own p := by unfold View.own; rw [hvp]
    have hans_v' : ∀ x, v'.AnswersFor p x ↔ v.AnswersFor p x := fun x => by unfold View.AnswersFor View.Has View.At; rw [hvp]
    have hbc_v' : ∀ x, v'.Broadcast p x ↔ v.Broadcast p x := fun x => by unfold View.Broadcast View.Has View.At; rw [hvp]
    have hbfr_v' : ∀ x mac, BroadcastFreeReaches p v x mac → BroadcastFreeReaches p v' x mac := fun x mac hr =>
      hr.elim Or.inl fun hr => hr.elim (Or.inr ∘ Or.inl) fun hr => hr.elim (Or.inr ∘ Or.inr ∘ Or.inl)
        fun ⟨f, hf, hc⟩ => Or.inr (Or.inr (Or.inr ⟨f, hvh ▸ hf, hc⟩))
    have hcoh' : PlacesCacheCoherent p v' l'' :=
      ⟨by unfold HintCoherent; rw [← hl''_eq]; exact hcoh.hint_coherent,
       fun r hr hres hlt' => by rw [show l''.neighbours = l.neighbours by rw [← hl''_eq]] at hr; rw [show l''.now = l.now by rw [← hl''_eq]] at hlt'; exact hbfr_v' _ _ (hcoh.neighbours_reaches r hr hres hlt'),
       fun a ha0 hlow => by rw [hbc_v']; rw [← hl''_eq] at ha0; exact hcoh.broadcasts_valid a ha0 hlow,
       fun r hr hf => (List.mem_or_eq_of_mem_set (hcache'' ▸ hr)).elim (fun hmr => hcoh.nd_failed_not_stale r hmr hf)
         (fun hreq => by subst hreq; dsimp only [newRow] at hf; rw [hnf] at hf; cases hf)⟩
    have hv6' : ∀ (a0 : Std.Array U8 16#usize) (mac0 : Std.Array U8 6#usize),
        nd.Nd.resolved Effect.Places.placesMem l''.nd (core.num.U128.from_be_bytes a0) = ok (some mac0) → BroadcastFreeReaches p v' a0.val mac0.val :=
      fun a0 mac0 hr => hbfr_v' _ _ (h.v6_resolved_reaches heth a0 mac0 (hres_eq a0 mac0 hr))
    exact
      { at_port := by unfold View.At; rw [hvp]; exact h.at_port, inv := hinv'', extra := hextra''
        bare_quiet := fun hip => by rw [← hl''_eq] at hip; rw [heth] at hip; cases hip
        bare_no_lookups := fun hip => by rw [← hl''_eq] at hip; rw [heth] at hip; cases hip
        coh := fun _ => hcoh', medium_eq := by rw [← hl''_eq]; exact h.medium_eq
        mtu_eq := by rw [← hl''_eq]; exact h.mtu_eq, nd_mtu_eq := by rw [← hl''_eq]; exact h.nd_mtu_eq
        v6_resolved_reaches := fun _ => hv6'
        dest_reaches := fun _ hop mac hd =>
          match hop with
          | .V4 a => places_dest_v4_reaches_of_coherent hinv'' hcoh' a mac hd
          | .V6 a => places_dest_v6_reaches_of_resolved (fun a0 mac0 hr0 => broadcastFreeReaches_to_reaches rfl (hv6' a0 mac0 hr0)) a mac hd
        own_inv := fun _ =>
          placesOwnInv_of_ports_eq (placesOwnInv_of_eq ho (by rw [← hl''_eq]) (by rw [← hl''_eq])
            (by rw [← hl''_eq]) (by rw [← hl''_eq]) (by rw [← hl''_eq]) (by rw [← hl''_eq]) (by rw [← hl''_eq])) hvp.symm
        untested_inv := fun _ =>
          placesUntestedInv_of_view_eq (placesUntestedInv_of_own_eq (h.untested_inv heth) (by rw [← hl''_eq]) (by rw [← hl''_eq])) hvp.symm hvu.symm hvt.symm hvf.symm hvms.symm
        owed_inv := fun _ => by
          obtain ⟨qs, hqs, hf2⟩ := h.owed_inv heth
          refine ⟨qs, by rw [hvo]; exact hqs, ?_⟩
          have hring : owedList l'' = owedList l := by unfold owedList; rw [← hl''_eq]
          rw [hring]
          exact hf2.imp fun it q hm => by
            cases it with
            | Arp a => obtain ⟨h1, h2, h3⟩ := hm; exact ⟨h1, by rw [hown_v']; exact h2, h3⟩
            | Nd m => obtain ⟨r, s, o, t, bef, icmp, h1, h2, h3, ht0, ht1, htm, hd0, hd1, hdm, h4, h5, h6, h7, h8, h9⟩ := hm
                      exact ⟨r, s, o, t, bef, icmp, h1, h2, h3, ht0, ht1, htm, hd0, hd1, hdm, (hans_v' _).mpr h4, h5, h6, h7, h8, hbfr_v' _ _ h9⟩
        wanted_inv := fun _ => hw'
        asked_inv := fun _ =>
          ⟨by rw [hva]; exact hall_sp,
           fun a0 t hm h4 => by
             rw [hva] at hm; rcases List.mem_append.mp hm with hm0 | hm1
             · rw [show l''.now = l.now by rw [← hl''_eq], show l''.neighbours = l.neighbours by rw [← hl''_eq]]; exact ha.v4_backed a0 t hm0 h4
             · simp only [List.mem_singleton] at hm1
               have hlen16 : aBytes.length = 16 := (core.num.U128.to_be_bytes n.address).property
               have haeq : a0 = aBytes := congrArg (fun x => x.2.1) hm1; rw [haeq] at h4; omega,
           fun a0 t hm h16 => by
             rw [hva] at hm; have hnow'' : l''.now = now := by rw [← hl''_eq]; exact hnow
             have hunh'' : l''.nd.ns_unheld = l.nd.ns_unheld := by rw [← hl''_eq]
             rcases List.mem_append.mp hm with hm0 | hm1
             · by_cases ha_eq : a0 = aBytes
               · subst ha_eq; left; rw [hnow'', hms]; exact hspaced_a t hm0
               · refine (ha.v6_backed a0 t hm0 h16).elim (fun hle => Or.inl (by rw [hnow'', ← hnow]; exact hle)) ?_
                 rintro ⟨addr, hnz, hab, ⟨m, hm_c, hma, hmz, ta, hta, htle⟩ | ⟨hnone, ta, hla, htle⟩⟩
                 · right; refine ⟨addr, hnz, hab, Or.inl ?_⟩
                   obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm_c
                   have hj_ne : j ≠ place.val := fun hjp => by
                     have hmeq : l.nd.cache.val[j]'hj = n := Option.some.inj (by rw [← List.getElem?_eq_getElem hj, hjp, hnget])
                     rw [hmeq] at hma; exact ha_eq (hab.symm.trans (congrArg (fun x => (core.num.U128.to_be_bytes x).val) hma.symm))
                   exact ⟨l.nd.cache.val[j]'hj, by rw [hcache'']; exact List.mem_of_getElem? (by rw [List.getElem?_set_ne (Ne.symm hj_ne), List.getElem?_eq_getElem hj]), hma, hmz, ta, hta, htle⟩
                 · right; refine ⟨addr, hnz, hab, Or.inr ⟨fun y hy => (List.mem_or_eq_of_mem_set (hcache'' ▸ hy)).elim (hnone y) (fun hyeq => by subst hyeq; exact hnone n hn_mem), ta, by rw [hunh'']; exact hla, htle⟩⟩
             · simp only [List.mem_singleton] at hm1
               have haeq : a0 = aBytes := congrArg (fun x => x.2.1) hm1; have hteq : t = v.ms := congrArg (fun x => x.2.2) hm1
               subst haeq hteq; right
               exact ⟨n.address, hne0, rfl, Or.inl ⟨newRow, by rw [hcache'']; exact List.mem_of_getElem? (List.getElem?_set_self hlt_c),
                 rfl, hne0, now, rfl, by rw [hms]; exact Nat.min_le_left _ _⟩⟩,
           by rw [show l''.now = l.now by rw [← hl''_eq], show l''.neighbours = l.neighbours by rw [← hl''_eq]]; exact ha.v4_asked_le_now,
           ⟨fun x hx t ht => by
              rw [hcache''] at hx; rcases List.mem_or_eq_of_mem_set hx with hmx | rfl
              · rw [show l''.now = l.now by rw [← hl''_eq]]; exact ha.v6_asked_le_now.1 x hmx t ht
              · dsimp only [newRow] at ht; injection ht with hteq; subst hteq; rw [show l''.now = l.now by rw [← hl''_eq], hnow],
            by rw [show l''.now = l.now by rw [← hl''_eq], show l''.nd.ns_unheld = l.nd.ns_unheld by rw [← hl''_eq]]; exact ha.v6_asked_le_now.2⟩,
           by rw [hvms, show l''.now = l.now by rw [← hl''_eq]]; exact ha.now_le_ms⟩
        lookup_inv := fun _ => hl' }
  rcases hreach_cases with hinc | hpr
  · have hl := h.lookup_inv heth
    obtain ⟨_, _, _, hmc, lk, hlk_mem, hlk_hop, hlk_left, _, _, hne1, hmtu, _, _⟩ := hl.v6_lookups n hn_mem hne0 hnf hinc
    obtain ⟨before, others, hlk_split⟩ := List.append_of_mem hlk_mem
    have hlk_eq : lk = ⟨(p, aBytes), lk.last, (2 - n.sent.val) + 1⟩ := by
      cases lk with | mk hop last left => dsimp only at hlk_hop hlk_left; rw [hlk_hop, hlk_left, show 3 - n.sent.val = (2 - n.sent.val) + 1 by omega]
    let lk' : Lookup := ⟨(p, aBytes), v.ms, 2 - n.sent.val⟩
    let after : View R := { v with lookups := before ++ lk' :: others }
    let v' : View R := { after with asked := v.asked ++ [(p, aBytes, v.ms)] }
    refine ⟨houtW_len, v', .asks hst_v (by rw [hlk_eq] at hlk_split; exact .first hlk_split) (hall_sp aBytes) hquestion,
      hbuild_rel v' rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_⟩
    · have hw := h.wanted_inv heth
      exact ⟨fun x hx ha0 hfx hdel => (List.mem_or_eq_of_mem_set (hcache'' ▸ hx)).elim (fun hm => hw.delay_wanted x hm ha0 hfx hdel) (fun hxq => by subst hxq; dsimp only [newRow] at hdel; rw [hinc] at hdel; cases hdel),
        fun x hx ha0 hfx hpx => (List.mem_or_eq_of_mem_set (hcache'' ▸ hx)).elim (fun hm => hw.probe_wanted x hm ha0 hfx hpx) (fun hxq => by subst hxq; dsimp only [newRow] at hpx; rw [hinc] at hpx; cases hpx),
        fun x hx ha0 hwu => (List.mem_or_eq_of_mem_set (hcache'' ▸ hx)).elim (fun hm => hw.unicast_ns_probe x hm ha0 hwu) (fun hxq => by subst hxq; dsimp only [newRow] at hwu; cases hwu),
        fun x hx ha0 => (List.mem_or_eq_of_mem_set (hcache'' ▸ hx)).elim (fun hm => hw.cache_valid x hm ha0) (fun hxq => by subst hxq; exact hn_valid)⟩
    · refine ⟨by rw [← hl''_eq]; exact hl.v4_used_tail, by rw [← hl''_eq]; exact hl.v4_nb_nodup,
        by rw [← hl''_eq]; exact hl.v4_empty_asked, by rw [← hl''_eq]; exact hl.v4_failed_le, ?_, ?_⟩
      · intro r hr hp
        rw [show l''.neighbours = l.neighbours by rw [← hl''_eq]] at hr
        obtain ⟨h1, h2, h3, h4, h5, lk0, hlk0, hhop0, hleft0, hlast0⟩ := hl.v4_lookups r hr hp
        refine ⟨h1, h2, h3, by unfold Link.broadcast_hop4 Link.broadcast4 at h4 ⊢; rw [← hl''_eq]; exact h4, h5, lk0, ?_, hhop0, hleft0, hlast0⟩
        rw [hlk_split] at hlk0; simp only [List.mem_append, List.mem_cons] at hlk0
        rcases hlk0 with hm1 | rfl | hm2
        · exact List.mem_append_left _ hm1
        · exfalso
          have h4len : (core.num.U32.to_be_bytes r.address).val.length = 4 := (core.num.U32.to_be_bytes r.address).property
          have h16len : aBytes.length = 16 := (core.num.U128.to_be_bytes n.address).property
          have heq : (core.num.U32.to_be_bytes r.address).val = aBytes := congrArg Prod.snd (hhop0.symm.trans hlk_hop)
          rw [heq] at h4len; omega
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hm2)
      · intro x hx ha0 hfx hincx
        obtain ⟨k, hk, hxk⟩ := List.getElem_of_mem hx
        have hk8 : k < 8 := by rw [l''.nd.cache.property] at hk; exact hk
        have hgk : (l.nd.cache.val.set place.val newRow)[k]? = some x := by rw [← hcache'', ← hxk]; exact List.getElem?_eq_getElem hk
        by_cases hkp : k = place.val
        · rw [hkp, List.getElem?_set_self hlt_c] at hgk; obtain rfl := Option.some.inj hgk
          refine ⟨by omega, fun _ => by omega, fun hc => absurd rfl hc, hmc, lk',
            List.mem_append_right _ (List.mem_cons_self ..), rfl, by dsimp only [lk']; omega,
            fun _ => by
              have hms_add : v.ms + 1000 < U64.max := by
                unfold View.ms msOf
                have hmax : v.now.micros.val < 2 ^ 63 := by
                  have := v.now.micros.hmax; simpa [IScalarTy.numBits] using this
                have hu64 : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
                omega
              exact ⟨by dsimp only [newRow, lk']; omega, by dsimp only [newRow]; omega⟩,
            fun t ht => by dsimp only [newRow] at ht; injection ht with ht; subst ht; dsimp only [lk']; omega,
            hne1, by rw [← hl''_eq]; exact hmtu,
            fun h0 => by have : newRow.sent.val = 0 := congrArg UScalar.val h0; omega,
            fun _ => ⟨now, rfl⟩⟩
        · rw [List.getElem?_set_ne (Ne.symm hkp)] at hgk
          obtain ⟨hs, hn1, hn2, hmc0, lk0, hlk0, hhop0, hleft0, hsince0, hsp0, hne10, hmtu0, hbase0, hbase1⟩ :=
            hl.v6_lookups _ (List.mem_of_getElem? hgk) ha0 hfx hincx
          refine ⟨hs, hn1, hn2, hmc0, lk0, ?_, hhop0, hleft0, hsince0, hsp0, hne10, by rw [← hl''_eq]; exact hmtu0, hbase0, hbase1⟩
          rw [hlk_split] at hlk0; simp only [List.mem_append, List.mem_cons] at hlk0
          rcases hlk0 with hm1 | rfl | hm2
          · exact List.mem_append_left _ hm1
          · exfalso
            have haddr_eq := places_u128_bytes_inj (congrArg Prod.snd (hhop0.symm.trans hlk_hop))
            exact h.extra.cache_nodup k place.val hk8 hlt hkp _ n hgk hnget ha0 haddr_eq
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ hm2)
  · have hw := h.wanted_inv heth
    obtain ⟨_, _, hcnt⟩ := hw.probe_wanted n hn_mem hne0 hnf hpr
    have hcnt_pos : 0 < v.wanted.count (p, aBytes) := by dsimp only [aBytes]; omega
    obtain ⟨before, others, hw_split⟩ := List.append_of_mem (List.count_pos_iff.mp hcnt_pos)
    let after : View R := { v with wanted := before ++ others }
    let v' : View R := { after with asked := v.asked ++ [(p, aBytes, v.ms)] }
    have hcount_eq : (before ++ others).count (p, aBytes) = v.wanted.count (p, aBytes) - 1 := by
      rw [hw_split, List.count_append, List.count_append, List.count_cons_self]; omega
    have hcount_ne : ∀ b, b ≠ aBytes → (before ++ others).count (p, b) = v.wanted.count (p, b) := by
      intro b hne; rw [hw_split, List.count_append, List.count_append, List.count_cons,
        beq_eq_false_iff_ne.mpr (fun hc => hne (congrArg Prod.snd hc).symm)]; simp
    refine ⟨houtW_len, v', .asks hst_v (.again hw_split) (hall_sp aBytes) hquestion,
      hbuild_rel v' rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_⟩
    · refine ⟨fun x hx ha0 hfx hdel => ?_, fun x hx ha0 hfx hpx => ?_,
        fun x hx ha0 hwu => (List.mem_or_eq_of_mem_set (hcache'' ▸ hx)).elim (fun hm => hw.unicast_ns_probe x hm ha0 hwu) (fun hxq => by subst hxq; dsimp only [newRow] at hwu; cases hwu),
        fun x hx ha0 => (List.mem_or_eq_of_mem_set (hcache'' ▸ hx)).elim (fun hm => hw.cache_valid x hm ha0) (fun hxq => by subst hxq; exact hn_valid)⟩
      · obtain ⟨k, hk, hxk⟩ := List.getElem_of_mem hx
        have hk8 : k < 8 := by rw [l''.nd.cache.property] at hk; exact hk
        have hgk : (l.nd.cache.val.set place.val newRow)[k]? = some x := by rw [← hcache'', ← hxk]; exact List.getElem?_eq_getElem hk
        by_cases hkp : k = place.val
        · rw [hkp, List.getElem?_set_self hlt_c] at hgk; obtain rfl := Option.some.inj hgk; dsimp only [newRow] at hdel; rw [hpr] at hdel; cases hdel
        · rw [List.getElem?_set_ne (Ne.symm hkp)] at hgk
          have hne_b : (core.num.U128.to_be_bytes x.address).val ≠ aBytes :=
            fun heq => h.extra.cache_nodup k place.val hk8 hlt hkp x n hgk hnget ha0 (places_u128_bytes_inj heq)
          dsimp only [v', after]; rw [hcount_ne _ hne_b]; exact hw.delay_wanted x (List.mem_of_getElem? hgk) ha0 hfx hdel
      · obtain ⟨k, hk, hxk⟩ := List.getElem_of_mem hx
        have hk8 : k < 8 := by rw [l''.nd.cache.property] at hk; exact hk
        have hgk : (l.nd.cache.val.set place.val newRow)[k]? = some x := by rw [← hcache'', ← hxk]; exact List.getElem?_eq_getElem hk
        by_cases hkp : k = place.val
        · rw [hkp, List.getElem?_set_self hlt_c] at hgk; obtain rfl := Option.some.inj hgk
          dsimp only [v', after]; rw [hcount_eq]; exact ⟨by omega, fun hc => absurd rfl hc, by dsimp only [aBytes]; omega⟩
        · rw [List.getElem?_set_ne (Ne.symm hkp)] at hgk
          have hne_b : (core.num.U128.to_be_bytes x.address).val ≠ aBytes :=
            fun heq => h.extra.cache_nodup k place.val hk8 hlt hkp x n hgk hnget ha0 (places_u128_bytes_inj heq)
          dsimp only [v', after]; rw [hcount_ne _ hne_b]; exact hw.probe_wanted x (List.mem_of_getElem? hgk) ha0 hfx hpx
    · have hl := h.lookup_inv heth
      refine ⟨by rw [← hl''_eq]; exact hl.v4_used_tail, by rw [← hl''_eq]; exact hl.v4_nb_nodup,
        by rw [← hl''_eq]; exact hl.v4_empty_asked, by rw [← hl''_eq]; exact hl.v4_failed_le,
        fun r hr hp => by
          rw [show l''.neighbours = l.neighbours by rw [← hl''_eq]] at hr
          obtain ⟨h1, h2, h3, h4, h5, rest⟩ := hl.v4_lookups r hr hp
          exact ⟨h1, h2, h3, by unfold Link.broadcast_hop4 Link.broadcast4 at h4 ⊢; rw [← hl''_eq]; exact h4, h5, rest⟩,
        fun x hx ha0 hfx hincx => by
          rw [hcache''] at hx; rcases List.mem_or_eq_of_mem_set hx with hmx | rfl
          · rw [show l''.device_mtu = l.device_mtu by rw [← hl''_eq]]; exact hl.v6_lookups x hmx ha0 hfx hincx
          · dsimp only [newRow] at hincx; rw [hpr] at hincx; cases hincx⟩

end RouterProofs.Contained.Link
