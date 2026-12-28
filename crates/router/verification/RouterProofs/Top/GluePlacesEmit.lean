import RouterProofs.Top.GluePlacesEmitCore

/-! # Router `Places` `prepare` and `emit` combined totality, invariant, and clock

Discharges `Link::prepare` and `Link::emit` totality, `PlacesLinkInv`, and
clock bounds on router `Places` arenas. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link

open RouterProofs.Effect.Places (PLink)

open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Top

private theorem u64_max_val_emit2 : core.num.U64.MAX.val = 18446744073709551615 := by
  simp [core.num.U64.MAX, U64.rMax]

private theorem places_active_at_ok2 (t : U64) : ∃ r, discovery.active_at t = ok r := by
  unfold discovery.active_at
  by_cases h : t = core.num.U64.MAX
  · obtain ⟨r, hr, _⟩ := LinkStationSend.ok_of_spec
      (U64.sub_spec (x := core.num.U64.MAX) (y := 1#u64) (by have := u64_max_val_emit2; scalar_tac))
    exact ⟨r, by simp [h, hr]⟩
  · exact ⟨t, by simp [h]⟩

private theorem usize_eq_of_le_not_lt {a b : Usize} (hle : a.val ≤ b.val) (hnlt : ¬ a < b) : a = b :=
  UScalar.eq_of_val_eq (by scalar_tac)

private theorem u64_lt_of_not_ge {a b : U64} (h : ¬ a ≥ b) : a < b := by
  scalar_tac

private theorem places_ready_ns_of_nd_eq (x y : PLink) (now : U64) (hxy : x.nd = y.nd) :
    discovery.Link.ready_ns Effect.Places.placesMem x now =
      discovery.Link.ready_ns Effect.Places.placesMem y now := by
  have hrl : ∀ (m : Nat) (pl : Usize), 8 - pl.val = m → pl.val ≤ 8 →
      discovery.Link.ready_ns_loop Effect.Places.placesMem x.medium x.receive_limit x.device_mtu
        x.address x.addresses x.addresses_len x.ipv4_broadcasts x.broadcasts_capacity x.broadcasts_len
        x.neighbours x.neighbours_used x.neighbour_hint x.keep_ms x.unreachable_ms x.nd.own x.nd.own_len
        x.nd.cache x.nd.routers x.nd.base_reachable_ms x.nd.reachable_ms x.nd.retrans_ms x.nd.cur_hop_limit
        x.nd.link_mtu x.nd.dad_transmits x.nd.solicitations x.nd.solicit_at x.nd.random x.nd.nonces
        x.nd.generation x.nd.router_told x.nd.router_next x.nd.dests x.nd.enabled x.nd.enabled_at
        x.nd.rs_delay x.nd.last_rs x.nd.ns_unheld x.nd.dest_next x.owed x.owed_start x.owed_len
        x.owed_up x.owed_up_start x.owed_up_len x.upward_notices x.now x.due x.arp_due x.deferred
        x.last_deferral x.prior_deferral now 8#usize x.nd.cache.to_slice pl =
      discovery.Link.ready_ns_loop Effect.Places.placesMem y.medium y.receive_limit y.device_mtu
        y.address y.addresses y.addresses_len y.ipv4_broadcasts y.broadcasts_capacity y.broadcasts_len
        y.neighbours y.neighbours_used y.neighbour_hint y.keep_ms y.unreachable_ms y.nd.own y.nd.own_len
        y.nd.cache y.nd.routers y.nd.base_reachable_ms y.nd.reachable_ms y.nd.retrans_ms y.nd.cur_hop_limit
        y.nd.link_mtu y.nd.dad_transmits y.nd.solicitations y.nd.solicit_at y.nd.random y.nd.nonces
        y.nd.generation y.nd.router_told y.nd.router_next y.nd.dests y.nd.enabled y.nd.enabled_at
        y.nd.rs_delay y.nd.last_rs y.nd.ns_unheld y.nd.dest_next y.owed y.owed_start y.owed_len
        y.owed_up y.owed_up_start y.owed_up_len y.upward_notices y.now y.due y.arp_due y.deferred
        y.last_deferral y.prior_deferral now 8#usize y.nd.cache.to_slice pl := by
    intro m; induction m with
    | zero =>
      intro pl hm hle
      rw [discovery.Link.ready_ns_loop.eq_1, discovery.Link.ready_ns_loop.eq_1,
        ite_eq_right (by scalar_tac), ite_eq_right (by scalar_tac)]
    | succ m ih =>
      intro pl hm hle
      have hlt : pl < 8#usize := by scalar_tac
      have h8x : x.nd.cache.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, x.nd.cache.property]
      obtain ⟨n, hn, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec x.nd.cache.to_slice pl (by omega))
      have hny : Slice.index_usize y.nd.cache.to_slice pl = ok n := by rw [← hxy]; exact hn
      obtain ⟨b1, hb1⟩ : ∃ b1, when_elapsed n.ns_spaced_from now x.nd.retrans_ms = ok b1 :=
        ⟨_, LinkLayerState.when_elapsed_spec n.ns_spaced_from now x.nd.retrans_ms⟩
      have hb1y : when_elapsed n.ns_spaced_from now y.nd.retrans_ms = ok b1 := by rw [← hxy]; exact hb1
      obtain ⟨p1, hp1, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := pl) (y := 1#usize) (by scalar_tac))
      rw [discovery.Link.ready_ns_loop.eq_1, discovery.Link.ready_ns_loop.eq_1,
        ite_eq_left hlt, ite_eq_left hlt]
      simp only [hn, hny, Std.bind_ok]
      cases n.want_ns <;> (
        dsimp only [discovery.Link.ns_ready]
        simp only [Std.bind_ok, hb1, hb1y]
        refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
        simp only [hp1, Std.bind_ok]
        exact ih p1 (by scalar_tac) (by scalar_tac))
  unfold discovery.Link.ready_ns
  simp only [Effect.Interface.places_cache_len_eq, Std.bind_ok]
  rw [show nd.Nd.assigned_source Effect.Places.placesMem x.nd =
      nd.Nd.assigned_source Effect.Places.placesMem y.nd by rw [hxy]]
  congr 1; funext src
  refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
  simp only [LinkLayerState.array_as_ref_eq, Std.bind_ok]
  exact hrl 8 0#usize rfl (by decide)

/-! ## 3. `Link::prepare` and `Link::emit` totality, invariant, and clock -/

/-- `Link::prepare` followed by `Link::emit` (on a buffer of length `own.len`) is total,
preserves `PlacesLinkInv`, and respects the clock bound `≤ max l.now ms`. -/
theorem places_prepare_emit_ok_inv_now (l : PLink) (ms : U64) (hinv : PlacesLinkInv l)
    (hDueSound : ∀ (x : PLink) (t : U64),
      (∃ o, Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
        Effect.Places.placesMem l ms = ok (o, x)) →
      PlacesLinkInv x → x.now ≤ t → t < x.due →
      discovery.Link.ready_dad Effect.Places.placesMem x t = ok x.nd.own_len ∧
      discovery.Link.ready_ns Effect.Places.placesMem x t = ok 8#usize ∧
      discovery.Link.ready_rs Effect.Places.placesMem x t = ok false) :
    ∃ o l',
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
        Effect.Places.placesMem l ms = ok (o, l') ∧
      PlacesLinkInv l' ∧ l'.now.val ≤ max l.now.val ms.val ∧
      ∀ own, o = some own → ∀ (s : Slice U8), s.length = own.len.val →
        ∃ l2 s',
          Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
            Effect.Places.placesMem l' ms s = ok (l2, s') ∧
          PlacesLinkInv l2 ∧ l2.now.val ≤ max l'.now.val ms.val := by
  have h14 : (HEADER : Usize).val = 14 := by simp [LinkEffect.header_eq]
  have h40 : ndwire.IPV6_HEADER.val = 40 := by simp [LinkEffect.ipv6_header_eq]
  have h60 : (MIN_FRAME : Usize).val = 60 := by simp [LinkEffect.min_frame_eq]
  have hdef : ∀ x : PLink, ∃ b, Link.deferred_now Effect.Places.placesMem x = ok b := by
    intro x; unfold Link.deferred_now; cases x.deferred <;> exact ⟨_, rfl⟩
  let s1 := LinkEffect.advancedLink l ms
  have hs1_inv : PlacesLinkInv s1 := placesLinkInv_copy hinv
  have hs1_now_le : s1.now.val ≤ max l.now.val ms.val := places_advancedNow_le l.now ms
  have hs1_idem : ∀ x : PLink, x.now = s1.now → Link.advance Effect.Places.placesMem x ms = ok x := by
    intro x hnow
    rw [LinkEffect.advance_eq]; congr 1
    have hle : (Machines.callNow ms).val ≤ x.now.val := by
      rw [hnow]; change (Machines.callNow ms).val ≤ (LinkEffect.advancedNow l.now ms).val
      unfold LinkEffect.advancedNow; split <;> scalar_tac
    have hEq : LinkEffect.advancedNow x.now ms = x.now := by
      unfold LinkEffect.advancedNow
      have hnot : ¬ (Machines.callNow ms > x.now) := by scalar_tac
      simp [hnot]
    cases x; simp only [LinkEffect.advancedLink, hEq]
  obtain ⟨s2, hs2, h2inv, h2now⟩ : ∃ s2,
      (if s1.now >= s1.due then discovery.Link.timers Effect.Places.placesMem s1 s1.now else ok s1) = ok s2 ∧
      PlacesLinkInv s2 ∧ s2.now = s1.now := by
    split
    · exact places_timers_ok_inv_now s1 s1.now hs1_inv
    · exact ⟨s1, rfl, hs1_inv, rfl⟩
  obtain ⟨s3, hs3, h3inv, h3now⟩ : ∃ s3,
      (if s2.owed_len > 0#usize then discovery.Link.prune_owed Effect.Places.placesMem s2 s1.now else ok s2) = ok s3 ∧
      PlacesLinkInv s3 ∧ s3.now = s1.now := by
    split
    · obtain ⟨s3, hp, h3i, h3n⟩ := places_prune_owed_ok_inv_now s2 s1.now h2inv
      exact ⟨s3, hp, h3i, h3n.trans h2now⟩
    · exact ⟨s2, rfl, h2inv, h2now⟩
  have hprep_head :
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Effect.Places.placesMem l ms =
      (if s3.owed_len = 0#usize then
        if s1.now >= s3.due then do
          let len ← discovery.Link.nd_ready_len Effect.Places.placesMem s3 s1.now
          if len > 0#usize then do
            let b ← Link.deferred_now Effect.Places.placesMem s3
            if b then ok (none, s3) else ok (some { len, requested := (), least := 0#usize }, s3)
          else do
            let i ← discovery.Link.next_due Effect.Places.placesMem s3
            if s1.now < s3.arp_due then ok (none, { s3 with due := i })
            else do
              let b ← Link.deferred_now Effect.Places.placesMem { s3 with due := i }
              if b then ok (none, { s3 with due := i })
              else Link.request_header Effect.Places.placesMem { s3 with due := i }
        else
          if s1.now < s3.arp_due then ok (none, s3)
          else do
            let b ← Link.deferred_now Effect.Places.placesMem s3
            if b then ok (none, s3)
            else Link.request_header Effect.Places.placesMem s3
      else do
        let b ← Link.deferred_now Effect.Places.placesMem s3
        if b then ok (none, s3)
        else do
          let sl ← Array.Insts.CoreConvertAsRefSlice.as_ref s3.owed
          let o ← Slice.index_usize sl s3.owed_start
          let i ← Link.owed_len_of Effect.Places.placesMem o
          ok (some { len := i, requested := (), least := 0#usize }, s3)) := by
    unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
    rw [LinkEffect.advance_eq, Std.bind_ok, hs2, Std.bind_ok, hs3, Std.bind_ok]
  have hwrite_req : ∀ (x : PLink) (out : Slice U8), PlacesLinkInv x → 42 ≤ out.length →
      ∃ l2 out', Link.write_request Effect.Places.placesMem x out = ok (l2, out') ∧
        PlacesLinkInv l2 ∧ l2.now = x.now := by
    intro x out hxinv h42
    unfold Link.write_request
    obtain ⟨w, hw, hwle, hwprop⟩ := places_wanted_ok x x.now
    rw [hw, Std.bind_ok, Effect.Interface.places_neighbours_len_eq, Std.bind_ok]
    by_cases hnone : w = 8#usize
    · exact ⟨x, out, by simp [hnone], hxinv, rfl⟩
    · have hwlt : w.val < 8 := by have : w.val ≠ 8 := fun h => hnone (UScalar.eq_of_val_eq h); omega
      obtain ⟨nw, hnwget, hsent3⟩ := hwprop hwlt
      have h8n : x.neighbours.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, x.neighbours.property]
      have h4a : x.addresses.to_slice.length = 4 := by simp [Slice.length, Array.val_to_slice, x.addresses.property]
      obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec x.neighbours.to_slice w (by omega))
      obtain ⟨⟨n1, put⟩, hmut, hn1v, _⟩ := LinkStationSend.ok_of_spec (Slice.index_mut_usize_spec x.neighbours.to_slice w (by omega))
      have hn1_eq : n1 = nw := by
        have hg : x.neighbours.val[w.val]? = some n1 := by
          rw [List.getElem?_eq_getElem (by rw [x.neighbours.property]; scalar_tac)]
          simpa [Array.val_to_slice] using congrArg some hn1v.symm
        exact Option.some.inj (hg.symm.trans hnwget)
      obtain ⟨i1, hi1, _⟩ := LinkStationSend.ok_of_spec
        (U8.add_spec (x := n1.sent) (y := 1#u8) (by rw [hn1_eq]; scalar_tac))
      obtain ⟨i2, hi2, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec x.addresses.to_slice 0#usize (by scalar_tac))
      let t := LinkLayerState.arrayMutBack x.neighbours (put { n1 with kept := Kept.Unresolved, sent := i1, asked := .At x.now })
      obtain ⟨out1, hout1⟩ := places_write_arp_ok { x with neighbours := t }
        { operation := 1#u16, target_link := Array.repeat 6#usize 0#u8, target := n.address, sender := i2 } out h42
      obtain ⟨due, hdue⟩ := Effect.Interface.places_rearm_arp_ok { x with neighbours := t }
      simp only [hnone, ↓reduceIte]
      change ∃ l2 out', (do
        let s ← Array.Insts.CoreConvertAsRefSlice.as_ref x.neighbours
        let n ← Slice.index_usize s w
        let (s1, back) ← Array.Insts.CoreConvertAsMutSlice.as_mut x.neighbours
        let (n1, put) ← Slice.index_mut_usize s1 w
        let i1 ← n1.sent + 1#u8
        let s2 ← Array.Insts.CoreConvertAsRefSlice.as_ref x.addresses
        let i2 ← Slice.index_usize s2 0#usize
        let t := back (put { n1 with kept := Kept.Unresolved, sent := i1, asked := .At x.now })
        let out1 ← Link.write_arp Effect.Places.placesMem { x with neighbours := t }
          { operation := 1#u16, target_link := Array.repeat 6#usize 0#u8, target := n.address, sender := i2 } out
        let self1 ← Link.rearm_arp Effect.Places.placesMem { x with neighbours := t }
        ok (self1, out1)) = ok (l2, out') ∧ _
      dsimp only [t] at hout1 hdue
      exact ⟨{ x with neighbours := t, arp_due := due }, out1,
        by simp only [LinkLayerState.array_as_ref_eq, LinkLayerState.array_as_mut_eq, hn, hmut, hi1,
          hi2, hout1, hdue, Std.bind_ok, Std.uncurry_apply_pair]; rfl,
        placesLinkInv_copy hxinv, rfl⟩
  have hwnr_false : ∀ (x : PLink) (out : Slice U8), PlacesLinkInv x → x.now = s1.now →
      discovery.Link.ready_dad Effect.Places.placesMem x x.now = ok x.nd.own_len →
      discovery.Link.ready_ns Effect.Places.placesMem x x.now = ok 8#usize →
      discovery.Link.ready_rs Effect.Places.placesMem x x.now = ok false →
      discovery.Link.write_nd_ready Effect.Places.placesMem x x.now out = ok (false, x, out) := by
    intro x out _ _ hd hn hr
    unfold discovery.Link.write_nd_ready
    simp only [hd, hn, hr, Effect.Interface.places_cache_len_eq, Std.bind_ok,
      lt_irrefl, ↓reduceIte, Bool.false_eq_true]
  by_cases h0 : s3.owed_len = 0#usize
  · rw [hprep_head, ite_eq_left h0]
    by_cases hdue : s1.now >= s3.due
    · rw [ite_eq_left hdue]
      obtain ⟨dad, hdad, hdadle, hdadprop⟩ := places_ready_dad_ok s3 s1.now h3inv
      obtain ⟨ns, hns, hnsle⟩ := places_ready_ns_ok s3 s1.now h3inv
      obtain ⟨brs, hbrs, hbrsprop⟩ := places_ready_rs_ok s3 s1.now
      by_cases hdl : dad < s3.nd.own_len
      · have hlt8 : dad.val < 8 := by have := h3inv.own_len_le; scalar_tac
        have h8 : s3.nd.own.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, s3.nd.own.property]
        obtain ⟨own0, hown0, hown0v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s3.nd.own.to_slice dad (by omega))
        obtain ⟨g, g_post⟩ := LinkLayerNdWire.solicited_node_spec own0.address
        obtain ⟨m, hm, _⟩ := LinkLayerNdWire.group_link_spec g
        let probeOut : ndwire.NdOut :=
          { header := fictionet_proto_link.ndp.Header.NeighborSolicitation own0.address,
            source := 0#u128, destination := g, «to» := m,
            option := if (own0.nonce != 0#u64) = true then ndwire.LinkOption.Nonce else ndwire.LinkOption.Nothing,
            anycast_at := When.Never }
        have hprobe : discovery.dad_probe own0 = ok probeOut := LinkLayerNdWire.dad_probe_eq own0 g m g_post.run hm
        have hprobe_to : probeOut.to = m := rfl
        obtain ⟨pl, pl_post⟩ := LinkLayerNdWire.ndwire_packet_len_spec probeOut
        obtain ⟨len, hlen, hlenv⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := HEADER) (y := pl) (by have := pl_post.len_le; scalar_tac))
        have hlen_pos : len > 0#usize := by have := pl_post.len_ge; scalar_tac
        have hndlen : discovery.Link.nd_ready_len Effect.Places.placesMem s3 s1.now = ok len := by
          unfold discovery.Link.nd_ready_len
          change (do
            let d ← discovery.Link.ready_dad Effect.Places.placesMem s3 s1.now
            if d < s3.nd.own_len then do
              let sl ← Array.Insts.CoreConvertAsRefSlice.as_ref s3.nd.own
              let o ← Slice.index_usize sl d
              let no ← discovery.dad_probe o
              let i ← ndwire.packet_len no
              HEADER + i
            else _) = ok len
          simp only [hdad, hdl, ↓reduceIte, LinkLayerState.array_as_ref_eq, hown0, hprobe, pl_post.run, hlen, Std.bind_ok]
        obtain ⟨bdef, hbdef⟩ := hdef s3
        rw [hndlen, Std.bind_ok, ite_eq_left hlen_pos, hbdef, Std.bind_ok]
        cases bdef with
        | true => exact ⟨none, s3, rfl, h3inv, h3now ▸ hs1_now_le, fun _ h => nomatch h⟩
        | false =>
          refine ⟨some { len, requested := (), least := 0#usize }, s3, rfl, h3inv, h3now ▸ hs1_now_le, ?_⟩
          intro own hown s hslen; cases hown; dsimp only at hslen
          unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
          rw [hs1_idem s3 h3now, Std.bind_ok, ite_eq_left h0]
          unfold discovery.Link.write_nd_ready
          rw [h3now, hdad, Std.bind_ok, ite_eq_left hdl]
          unfold discovery.Link.emit_dad
          obtain ⟨out1, hw1, _, hw1len⟩ := LinkLayerNdWire.write_header_spec s m s3.address IPV6 (by have := pl_post.len_ge; omega)
          obtain ⟨non, hnon, _, _⟩ := LinkLayerNdWire.nonce_octets_spec own0.nonce
          obtain ⟨⟨sub, back0⟩, hidx0, _, hsublen, _⟩ := LinkStationSend.ok_of_spec
            (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := HEADER } out1 (by dsimp only; omega))
          have hsub_eq : sub.length = pl.val := by rw [hsublen, hw1len, hslen]; dsimp only; omega
          obtain ⟨sub1, hwrite⟩ := places_ndwire_write_ok probeOut non sub pl_post.run hsub_eq
          obtain ⟨dl, hdl_ok⟩ := places_active_at_ok2 (core.num.U64.saturating_add s1.now s3.nd.retrans_ms)
          obtain ⟨⟨tested, put⟩, hmut, htv, _⟩ := LinkStationSend.ok_of_spec (Slice.index_mut_usize_spec s3.nd.own.to_slice dad (by omega))
          obtain ⟨ownD, hgetD, hsentD⟩ := hdadprop hdl
          have htest_eq : tested = ownD := by
            have hg : s3.nd.own.val[dad.val]? = some tested := by
              rw [List.getElem?_eq_getElem (by rw [s3.nd.own.property]; scalar_tac)]
              simpa [Array.val_to_slice] using congrArg some htv.symm
            exact Option.some.inj (hg.symm.trans hgetD)
          obtain ⟨sent1, hsent1, _⟩ := LinkStationSend.ok_of_spec
            (U32.add_spec (x := tested.dad.sent) (y := 1#u32) (by
              rw [htest_eq]
              have h255 : (core.convert.num.FromU32U8.from s3.nd.dad_transmits).val ≤ 255 := by
                rw [core.convert.num.FromU32U8.from_val_eq]; scalar_tac
              scalar_tac))
          let t := LinkLayerState.arrayMutBack s3.nd.own
            (put { tested with dad := { sent := sent1 }, deadline := dl, last := s1.now, refused := .Never })
          obtain ⟨due, hdue_ok⟩ := places_next_due_ok { s3 with nd := { s3.nd with own := t } } h3inv.own_len_le
          dsimp only [t] at hdue_ok
          change ∃ l2 s', (do
            let (b, self2, out2) ← (do
              let (self1, out2) ← (do
                let sl ← Array.Insts.CoreConvertAsRefSlice.as_ref s3.nd.own
                let own ← Slice.index_usize sl dad
                let msg ← discovery.dad_probe own
                let out1 ← write_header s msg.to s3.address IPV6
                let a ← ndwire.nonce_octets own.nonce
                let (s1s, back0) ← core.slice.index.Slice.index_mut
                  (core.slice.index.SliceIndexRangeFromUsizeSlice U8) out1 { start := HEADER }
                let s2s ← ndwire.write msg a s1s
                let i ← lift (core.num.U64.saturating_add s1.now s3.nd.retrans_ms)
                let deadline ← discovery.active_at i
                let (s3m, back) ← Array.Insts.CoreConvertAsMutSlice.as_mut s3.nd.own
                let (tested, put) ← Slice.index_mut_usize s3m dad
                let i1 ← tested.dad.sent + 1#u32
                let t := back (put { tested with dad := { sent := i1 }, deadline, last := s1.now, refused := .Never })
                let i2 ← discovery.Link.next_due Effect.Places.placesMem { s3 with nd := { s3.nd with own := t } }
                ok ({ s3 with nd := { s3.nd with own := t }, due := i2 }, back0 s2s))
              ok (true, self1, out2))
            if b then ok (self2, out2) else Link.write_request Effect.Places.placesMem self2 out2) = ok (l2, s') ∧ _
          exact ⟨{ s3 with nd := { s3.nd with own := t }, due := due }, back0 sub1,
            by simp only [LinkLayerState.array_as_ref_eq, LinkLayerState.array_as_mut_eq, hown0, hprobe,
              hprobe_to, hw1, hnon, core.slice.index.Slice.index_mut, hidx0, hwrite, lift, hdl_ok, hmut, hsent1,
              hdue_ok, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte]; rfl,
            placesLinkInv_copy h3inv, by change s3.now.val ≤ _; rw [h3now]; exact Nat.le_max_left _ _⟩
      · by_cases hnsl : ns < 8#usize
        · obtain ⟨i2, hi2, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := HEADER) (y := ndwire.IPV6_HEADER) (by scalar_tac))
          obtain ⟨i3, hi3, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := i2) (y := 24#usize) (by scalar_tac))
          obtain ⟨len, hlen, hlenv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := i3) (y := 8#usize) (by scalar_tac))
          have hlen86 : len.val = 86 := by scalar_tac
          have hlen_pos : len > 0#usize := by scalar_tac
          have hndlen : discovery.Link.nd_ready_len Effect.Places.placesMem s3 s1.now = ok len := by
            unfold discovery.Link.nd_ready_len
            simp only [hdad, hdl, ↓reduceIte, hns, Effect.Interface.places_cache_len_eq, hnsl,
              hi2, hi3, hlen, Std.bind_ok]
          obtain ⟨bdef, hbdef⟩ := hdef s3
          rw [hndlen, Std.bind_ok, ite_eq_left hlen_pos, hbdef, Std.bind_ok]
          cases bdef with
          | true => exact ⟨none, s3, rfl, h3inv, h3now ▸ hs1_now_le, fun _ h => nomatch h⟩
          | false =>
            refine ⟨some { len, requested := (), least := 0#usize }, s3, rfl, h3inv, h3now ▸ hs1_now_le, ?_⟩
            intro own hown s hslen; cases hown; dsimp only at hslen
            unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
            rw [hs1_idem s3 h3now, Std.bind_ok, ite_eq_left h0]
            unfold discovery.Link.write_nd_ready
            rw [h3now, hdad, Std.bind_ok, ite_eq_right hdl, hns, Std.bind_ok,
              Effect.Interface.places_cache_len_eq, Std.bind_ok, ite_eq_left hnsl]
            have h8c : s3.nd.cache.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, s3.nd.cache.property]
            obtain ⟨n, hn, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s3.nd.cache.to_slice ns (by scalar_tac))
            obtain ⟨src, hsrc⟩ := places_nd_assigned_source_ok s3.nd h3inv.own_len_le
            have hfinish : ∀ (dl : U64) (out2 : Slice U8),
                ∃ l2 s',
                  (do
                    let (s3m, as_mut_back) ←
                      Effect.Places.placesMem.coreconvertAsMutSelf_Neighbours6SliceNeighbour6Inst.as_mut s3.nd.cache
                    let (entry, index_mut_back1) ← Slice.index_mut_usize s3m ns
                    let s4 := index_mut_back1
                      { entry with
                        since := s1.now,
                        deadline := dl,
                        sent := core.num.U8.saturating_add entry.sent 1#u8,
                        want_ns := nd.Solicit.Nothing,
                        ns_spaced_from := When.At s1.now }
                    let t := as_mut_back s4
                    let i1 ← discovery.Link.next_due Effect.Places.placesMem
                      { s3 with nd := { s3.nd with cache := t } }
                    ok ({ s3 with nd := { s3.nd with cache := t }, due := i1 }, out2)) = ok (l2, s') ∧
                  PlacesLinkInv l2 ∧ l2.now = s3.now := by
              intro dl out2
              obtain ⟨⟨entry, put⟩, hmut, _, _⟩ := LinkStationSend.ok_of_spec
                (Slice.index_mut_usize_spec s3.nd.cache.to_slice ns (by scalar_tac))
              let t := LinkLayerState.arrayMutBack s3.nd.cache
                (put { entry with
                  since := s1.now,
                  deadline := dl,
                  sent := core.num.U8.saturating_add entry.sent 1#u8,
                  want_ns := nd.Solicit.Nothing,
                  ns_spaced_from := When.At s1.now })
              obtain ⟨due, hdue_ok⟩ := places_next_due_ok { s3 with nd := { s3.nd with cache := t } } h3inv.own_len_le
              dsimp only [t] at hdue_ok
              exact ⟨{ s3 with nd := { s3.nd with cache := t }, due := due }, out2,
                by simp only [LinkLayerState.array_as_mut_eq, hmut, hdue_ok, Std.bind_ok, Std.uncurry_apply_pair]; rfl,
                placesLinkInv_copy h3inv, rfl⟩
            have hns_body : ∀ (e : nd.Entry) (dst : U128) (toM : Std.Array U8 6#usize),
                ∃ l2 s',
                  (do
                    let out1 ← write_header s toM s3.address IPV6
                    let (s1s, index_mut_back) ← core.slice.index.Slice.index_mut
                      (core.slice.index.SliceIndexRangeFromUsizeSlice U8) out1 { start := HEADER }
                    let s2s ← ndwire.write
                      { header := fictionet_proto_link.ndp.Header.NeighborSolicitation n.address,
                        source := src, destination := dst, «to» := toM,
                        option := ndwire.LinkOption.Source, anycast_at := When.Never } s3.address s1s
                    let (out2, deadline) ← match e.reach with
                      | nd.Reach.Incomplete => do
                        let i ← lift (core.num.U64.saturating_add s1.now s3.nd.retrans_ms)
                        let d ← discovery.active_at i
                        ok (index_mut_back s2s, d)
                      | nd.Reach.Reachable => do
                        let i ← lift (core.num.U64.saturating_add s1.now s3.nd.reachable_ms)
                        let d ← discovery.active_at i
                        ok (index_mut_back s2s, d)
                      | nd.Reach.Stale => ok (index_mut_back s2s, core.num.U64.MAX)
                      | nd.Reach.Delay => do
                        let i ← lift (core.num.U64.saturating_add s1.now nd.DELAY_FIRST_PROBE_TIME_MS)
                        let d ← discovery.active_at i
                        ok (index_mut_back s2s, d)
                      | nd.Reach.Probe => do
                        let i ← lift (core.num.U64.saturating_add s1.now s3.nd.retrans_ms)
                        let d ← discovery.active_at i
                        ok (index_mut_back s2s, d)
                    let (s3m, as_mut_back) ←
                      Effect.Places.placesMem.coreconvertAsMutSelf_Neighbours6SliceNeighbour6Inst.as_mut s3.nd.cache
                    let (entry, index_mut_back1) ← Slice.index_mut_usize s3m ns
                    let i ← lift (core.num.U8.saturating_add entry.sent 1#u8)
                    let s4 := index_mut_back1
                      { entry with
                        since := s1.now,
                        deadline := deadline,
                        sent := i,
                        want_ns := nd.Solicit.Nothing,
                        ns_spaced_from := When.At s1.now }
                    let t := as_mut_back s4
                    let i1 ← discovery.Link.next_due Effect.Places.placesMem
                      { s3 with nd := { s3.nd with cache := t } }
                    ok ({ s3 with nd := { s3.nd with cache := t }, due := i1 }, out2)) = ok (l2, s') ∧
                  PlacesLinkInv l2 ∧ l2.now = s3.now := by
              intro e dst toM
              obtain ⟨out1, hw1, _, hw1len⟩ := LinkLayerNdWire.write_header_spec s toM s3.address IPV6 (by omega)
              obtain ⟨⟨sub, back0⟩, hidx0, _, hsublen, _⟩ := LinkStationSend.ok_of_spec
                (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := HEADER } out1 (by dsimp only; omega))
              let nsOut : ndwire.NdOut :=
                { header := fictionet_proto_link.ndp.Header.NeighborSolicitation n.address,
                  source := src, destination := dst, «to» := toM,
                  option := ndwire.LinkOption.Source, anycast_at := When.Never }
              obtain ⟨pl, pl_post⟩ := LinkLayerNdWire.ndwire_packet_len_spec nsOut
              have hpl72 : pl.val = 72 := by
                have := pl_post.len_val
                simp [nsOut, LinkNdEmitRfc.kindOf, _root_.Link.Nd.Kind.fixedLen, LinkLayerNdWire.optLen] at this
                exact this
              obtain ⟨sub1, hwrite⟩ := places_ndwire_write_ok nsOut s3.address sub pl_post.run
                (by rw [hsublen, hw1len, hslen]; dsimp only; omega)
              dsimp only [nsOut] at hwrite
              rw [hw1, Std.bind_ok]
              simp only [core.slice.index.Slice.index_mut, hidx0, Std.bind_ok, Std.uncurry_apply_pair]
              rw [hwrite, Std.bind_ok]
              cases e.reach with
              | Incomplete =>
                obtain ⟨d, hd⟩ := places_active_at_ok2 (core.num.U64.saturating_add s1.now s3.nd.retrans_ms)
                simp only [lift, hd, Std.bind_ok, Std.uncurry_apply_pair]
                exact hfinish d (back0 sub1)
              | Reachable =>
                obtain ⟨d, hd⟩ := places_active_at_ok2 (core.num.U64.saturating_add s1.now s3.nd.reachable_ms)
                simp only [lift, hd, Std.bind_ok, Std.uncurry_apply_pair]
                exact hfinish d (back0 sub1)
              | Stale =>
                simp only [lift, Std.bind_ok, Std.uncurry_apply_pair]
                exact hfinish core.num.U64.MAX (back0 sub1)
              | Delay =>
                obtain ⟨d, hd⟩ := places_active_at_ok2 (core.num.U64.saturating_add s1.now nd.DELAY_FIRST_PROBE_TIME_MS)
                simp only [lift, hd, Std.bind_ok, Std.uncurry_apply_pair]
                exact hfinish d (back0 sub1)
              | Probe =>
                obtain ⟨d, hd⟩ := places_active_at_ok2 (core.num.U64.saturating_add s1.now s3.nd.retrans_ms)
                simp only [lift, hd, Std.bind_ok, Std.uncurry_apply_pair]
                exact hfinish d (back0 sub1)
            have hem : ∃ l2 s', discovery.Link.emit_ns Effect.Places.placesMem s3 s1.now ns s = ok (l2, s') ∧
                PlacesLinkInv l2 ∧ l2.now = s3.now := by
              unfold discovery.Link.emit_ns
              have hasref :
                  Effect.Places.placesMem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref s3.nd.cache =
                    ok s3.nd.cache.to_slice :=
                LinkLayerState.array_as_ref_eq s3.nd.cache
              rw [hasref, Std.bind_ok, hn, Std.bind_ok, hsrc, Std.bind_ok]
              cases n.want_ns with
              | Nothing | Unicast =>
                simp only [Std.bind_ok, Std.uncurry_apply_pair]
                exact hns_body n.entry n.address n.entry.link
              | Multicast =>
                obtain ⟨g, g_post⟩ := LinkLayerNdWire.solicited_node_spec n.address
                obtain ⟨a, ha, _⟩ := LinkLayerNdWire.group_link_spec g
                simp only [g_post.run, ha, Std.bind_ok, Std.uncurry_apply_pair]
                exact hns_body n.entry g a
            obtain ⟨l2, out2, hem, hl2inv, hl2now⟩ := hem
            exact ⟨l2, out2, by simp only [hem, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte],
              hl2inv, by rw [hl2now, h3now]; exact Nat.le_max_left _ _⟩
        · cases brs with
          | true =>
            obtain ⟨src, hsrc⟩ := places_nd_assigned_source_ok s3.nd h3inv.own_len_le
            obtain ⟨i3, hi3, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := HEADER) (y := ndwire.IPV6_HEADER) (by scalar_tac))
            obtain ⟨i4, hi4, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := i3) (y := 8#usize) (by scalar_tac))
            set optSz : Usize := if src = 0#u128 then 0#usize else 8#usize
            have hopt : (if src = 0#u128 then ok 0#usize else ok 8#usize) = ok optSz := by
              dsimp only [optSz]; split <;> rfl
            have hoptle : optSz.val ≤ 8 := by dsimp only [optSz]; split <;> decide
            obtain ⟨len, hlen, hlenv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := i4) (y := optSz) (by scalar_tac))
            have hlen_eq : len.val = 62 + optSz.val := by scalar_tac
            have hlen_pos : len > 0#usize := by scalar_tac
            have hndlen : discovery.Link.nd_ready_len Effect.Places.placesMem s3 s1.now = ok len := by
              unfold discovery.Link.nd_ready_len
              simp only [hdad, hdl, ↓reduceIte, hns, Effect.Interface.places_cache_len_eq, hnsl,
                hbrs, hsrc, hopt, hi3, hi4, hlen, Std.bind_ok]
            obtain ⟨bdef, hbdef⟩ := hdef s3
            rw [hndlen, Std.bind_ok, ite_eq_left hlen_pos, hbdef, Std.bind_ok]
            cases bdef with
            | true => exact ⟨none, s3, rfl, h3inv, h3now ▸ hs1_now_le, fun _ h => nomatch h⟩
            | false =>
              refine ⟨some { len, requested := (), least := 0#usize }, s3, rfl, h3inv, h3now ▸ hs1_now_le, ?_⟩
              intro own hown s hslen; cases hown; dsimp only at hslen
              unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
              rw [hs1_idem s3 h3now, Std.bind_ok, ite_eq_left h0]
              unfold discovery.Link.write_nd_ready
              rw [h3now, hdad, Std.bind_ok, ite_eq_right hdl, hns, Std.bind_ok,
                Effect.Interface.places_cache_len_eq, Std.bind_ok, ite_eq_right hnsl, hbrs, Std.bind_ok]
              simp only [↓reduceIte]
              set opt : ndwire.LinkOption := if src = 0#u128 then .Nothing else .Source
              have hopt_ok : (if src = 0#u128 then ok ndwire.LinkOption.Nothing else ok ndwire.LinkOption.Source) = ok opt := by
                dsimp only [opt]; split <;> rfl
              obtain ⟨a, ha, _⟩ := LinkLayerNdWire.group_link_spec nd.ALL_ROUTERS
              obtain ⟨out1, hw1, _, hw1len⟩ := LinkLayerNdWire.write_header_spec s a s3.address IPV6 (by omega)
              obtain ⟨⟨sub, back0⟩, hidx0, _, hsublen, _⟩ := LinkStationSend.ok_of_spec
                (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := HEADER } out1 (by dsimp only; omega))
              let rsOut : ndwire.NdOut :=
                { header := fictionet_proto_link.ndp.Header.RouterSolicitation,
                  source := src, destination := nd.ALL_ROUTERS,
                  «to» := a, option := opt, anycast_at := When.Never }
              obtain ⟨pl, pl_post⟩ := LinkLayerNdWire.ndwire_packet_len_spec rsOut
              have hpl_eq : pl.val = 48 + optSz.val := by
                have := pl_post.len_val
                by_cases hsrc0 : src = 0#u128 <;>
                  simp [rsOut, opt, optSz, hsrc0, LinkNdEmitRfc.kindOf, _root_.Link.Nd.Kind.fixedLen, LinkLayerNdWire.optLen] at this ⊢ <;>
                  omega
              obtain ⟨sub1, hwrite⟩ := places_ndwire_write_ok rsOut s3.address sub pl_post.run
                (by rw [hsublen, hw1len, hslen]; dsimp only; omega)
              dsimp only [rsOut] at hwrite
              obtain ⟨ans, hans⟩ : ∃ ans, when_is s3.nd.last_rs s1.now = ok ans :=
                ⟨_, LinkLayerState.when_is_spec s3.nd.last_rs s1.now⟩
              have hlt3 := hbrsprop rfl
              obtain ⟨sol1, hsol1, _⟩ := LinkStationSend.ok_of_spec (U8.add_spec (x := s3.nd.solicitations) (y := 1#u8) (by scalar_tac))
              have hem_rs : ∃ sat due,
                  discovery.Link.emit_rs Effect.Places.placesMem s3 s1.now s =
                    ok ({ s3 with nd := { s3.nd with solicitations := sol1, solicit_at := sat, last_rs := When.At s1.now }, due := due }, back0 sub1) := by
                unfold discovery.Link.emit_rs
                rw [hsrc, Std.bind_ok, hopt_ok, Std.bind_ok, ha, Std.bind_ok, hw1, Std.bind_ok]
                simp only [core.slice.index.Slice.index_mut, hidx0, Std.bind_ok, Std.uncurry_apply_pair]
                rw [hwrite, Std.bind_ok, hans, Std.bind_ok, hsol1, Std.bind_ok]
                by_cases hmore : (decide (¬ ans = true) && decide (sol1 < nd.MAX_RTR_SOLICITATIONS)) = true
                · rw [ite_eq_left hmore, lift, Std.bind_ok]
                  obtain ⟨sat, hsat⟩ := places_active_at_ok2 (core.num.U64.saturating_add s1.now nd.RTR_SOLICITATION_INTERVAL_MS)
                  rw [hsat, Std.bind_ok, Std.bind_ok]
                  obtain ⟨due, hdue_ok⟩ := places_next_due_ok
                    { s3 with nd := { s3.nd with solicitations := sol1, solicit_at := sat, last_rs := When.At s1.now } } h3inv.own_len_le
                  exact ⟨sat, due, by simp only [Std.uncurry_apply_pair, hdue_ok, Std.bind_ok]⟩
                · rw [ite_eq_right hmore, Std.bind_ok]
                  obtain ⟨due, hdue_ok⟩ := places_next_due_ok
                    { s3 with nd := { s3.nd with solicitations := sol1, solicit_at := core.num.U64.MAX, last_rs := When.At s1.now } } h3inv.own_len_le
                  exact ⟨core.num.U64.MAX, due, by simp only [Std.uncurry_apply_pair, hdue_ok, Std.bind_ok]⟩
              obtain ⟨sat, due, hem_rs⟩ := hem_rs
              exact ⟨{ s3 with nd := { s3.nd with solicitations := sol1, solicit_at := sat, last_rs := When.At s1.now }, due := due },
                back0 sub1, by simp only [hem_rs, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte],
                placesLinkInv_copy h3inv, by change s3.now.val ≤ _; rw [h3now]; exact Nat.le_max_left _ _⟩
          | false =>
            have hndlen : discovery.Link.nd_ready_len Effect.Places.placesMem s3 s1.now = ok 0#usize := by
              unfold discovery.Link.nd_ready_len
              simp only [hdad, hdl, ↓reduceIte, hns, Effect.Interface.places_cache_len_eq, hnsl,
                hbrs, Bool.false_eq_true, Std.bind_ok]
            obtain ⟨due, hdue_ok⟩ := places_next_due_ok s3 h3inv.own_len_le
            rw [hndlen, Std.bind_ok, ite_eq_right (by decide), hdue_ok, Std.bind_ok]
            let s4 : PLink := { s3 with due := due }
            have h4inv : PlacesLinkInv s4 := placesLinkInv_copy h3inv
            by_cases harp : s1.now < s3.arp_due
            · exact ⟨none, s4, by rw [ite_eq_left harp], h4inv, by change s3.now.val ≤ _; rw [h3now]; exact hs1_now_le,
                fun _ h => nomatch h⟩
            · rw [ite_eq_right harp]
              obtain ⟨bdef, hbdef⟩ := hdef s4
              rw [hbdef, Std.bind_ok]
              cases bdef with
              | true => exact ⟨none, s4, rfl, h4inv, by change s3.now.val ≤ _; rw [h3now]; exact hs1_now_le,
                  fun _ h => nomatch h⟩
              | false =>
                obtain ⟨o, l', hreq, hl'inv, hl'now, hmin⟩ := places_request_header_ok_inv_now s4 h4inv
                refine ⟨o, l', hreq, hl'inv, by rw [hl'now]; change s3.now.val ≤ _; rw [h3now]; exact hs1_now_le, ?_⟩
                intro own hown s hslen
                have hlen60 : s.length = 60 := by rw [hslen, hmin own hown, h60]
                have hfr_req : l' =
                    { s4 with
                      neighbours := l'.neighbours, owed_up := l'.owed_up,
                      owed_up_len := l'.owed_up_len, arp_due := l'.arp_due } := by
                  cases (LinkEffect.request_header_effect Effect.Places.placesMem s4 o l').mp hreq with
                  | early => rfl
                  | scanned _ hfail hscan =>
                    have h1 := hscan.frame
                    have h2 := LinkEffect.fail_due_arp_frame Effect.Places.placesMem hfail
                    have hnb : l'.neighbours = _ := congrArg Link.neighbours h1
                    have hou : l'.owed_up = _ := congrArg Link.owed_up h1
                    have houl : l'.owed_up_len = _ := congrArg Link.owed_up_len h1
                    rw [hnb, hou, houl]; rw [h2] at h1; exact h1
                have hl'0 : l'.owed_len = 0#usize := by rw [hfr_req]; exact h0
                have hl'nd : l'.nd = s3.nd := by rw [hfr_req]
                have hl'now_eq : l'.now = s1.now := hl'now.trans h3now
                have hdad' : discovery.Link.ready_dad Effect.Places.placesMem l' l'.now = ok l'.nd.own_len := by
                  have hd_eq : dad = s3.nd.own_len := usize_eq_of_le_not_lt hdadle hdl
                  rw [hl'now_eq]; unfold discovery.Link.ready_dad; rw [hl'nd, ← hd_eq]
                  exact hdad
                have hns' : discovery.Link.ready_ns Effect.Places.placesMem l' l'.now = ok 8#usize := by
                  have hn_eq : ns = 8#usize := usize_eq_of_le_not_lt hnsle hnsl
                  rw [hl'now_eq, places_ready_ns_of_nd_eq l' s3 s1.now hl'nd, hns, hn_eq]
                have hrs' : discovery.Link.ready_rs Effect.Places.placesMem l' l'.now = ok false := by
                  rw [hl'now_eq]; unfold discovery.Link.ready_rs; rw [hl'nd]; exact hbrs
                obtain ⟨l2, out2, hwr, hl2inv, hl2now⟩ := hwrite_req l' s hl'inv (by omega)
                unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
                rw [hs1_idem l' hl'now_eq, Std.bind_ok, ite_eq_left hl'0,
                  hwnr_false l' s hl'inv hl'now_eq hdad' hns' hrs', Std.bind_ok]
                exact ⟨l2, out2, by simp only [Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hwr],
                  hl2inv, by rw [hl2now]; exact Nat.le_max_left _ _⟩
    · rw [ite_eq_right hdue]
      by_cases harp : s1.now < s3.arp_due
      · exact ⟨none, s3, by rw [ite_eq_left harp], h3inv, h3now ▸ hs1_now_le, fun _ h => nomatch h⟩
      · rw [ite_eq_right harp]
        obtain ⟨bdef, hbdef⟩ := hdef s3
        rw [hbdef, Std.bind_ok]
        cases bdef with
        | true => exact ⟨none, s3, rfl, h3inv, h3now ▸ hs1_now_le, fun _ h => nomatch h⟩
        | false =>
          obtain ⟨o, l', hreq, hl'inv, hl'now, hmin⟩ := places_request_header_ok_inv_now s3 h3inv
          refine ⟨o, l', hreq, hl'inv, by rw [hl'now, h3now]; exact hs1_now_le, ?_⟩
          intro own hown s hslen
          have hlen60 : s.length = 60 := by rw [hslen, hmin own hown, h60]
          have hfr_req : l' =
              { s3 with
                neighbours := l'.neighbours, owed_up := l'.owed_up,
                owed_up_len := l'.owed_up_len, arp_due := l'.arp_due } := by
            cases (LinkEffect.request_header_effect Effect.Places.placesMem s3 o l').mp hreq with
            | early => rfl
            | scanned _ hfail hscan =>
              have h1 := hscan.frame
              have h2 := LinkEffect.fail_due_arp_frame Effect.Places.placesMem hfail
              have hnb : l'.neighbours = _ := congrArg Link.neighbours h1
              have hou : l'.owed_up = _ := congrArg Link.owed_up h1
              have houl : l'.owed_up_len = _ := congrArg Link.owed_up_len h1
              rw [hnb, hou, houl]; rw [h2] at h1; exact h1
          have hl'0 : l'.owed_len = 0#usize := by rw [hfr_req]; exact h0
          have hl'now_eq : l'.now = s1.now := hl'now.trans h3now
          have hl'due_lt : l'.now < l'.due := by
            rw [hl'now_eq, hfr_req]; exact u64_lt_of_not_ge hdue
          have hprepEq : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
              Effect.Places.placesMem l ms = ok (o, l') := by
            rw [hprep_head, ite_eq_left h0, ite_eq_right hdue, ite_eq_right harp, hbdef, Std.bind_ok]
            simp only [Bool.false_eq_true, ↓reduceIte, hreq]
          obtain ⟨hdad', hns', hrs'⟩ := hDueSound l' l'.now ⟨o, hprepEq⟩ hl'inv (le_refl _) hl'due_lt
          obtain ⟨l2, out2, hwr, hl2inv, hl2now⟩ := hwrite_req l' s hl'inv (by omega)
          unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
          rw [hs1_idem l' hl'now_eq, Std.bind_ok, ite_eq_left hl'0,
            hwnr_false l' s hl'inv hl'now_eq hdad' hns' hrs', Std.bind_ok]
          exact ⟨l2, out2, by simp only [Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hwr],
            hl2inv, by rw [hl2now]; exact Nat.le_max_left _ _⟩
  · rw [hprep_head, ite_eq_right h0]
    obtain ⟨bdef, hbdef⟩ := hdef s3
    rw [hbdef, Std.bind_ok]
    cases bdef with
    | true => exact ⟨none, s3, rfl, h3inv, h3now ▸ hs1_now_le, fun _ h => nomatch h⟩
    | false =>
      have h8o : s3.owed.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, s3.owed.property]
      obtain ⟨item, hitem, _⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s3.owed.to_slice s3.owed_start (by have := h3inv.owed_start_lt; omega))
      obtain ⟨olen, holen, holen_spec⟩ : ∃ olen, Link.owed_len_of Effect.Places.placesMem item = ok olen ∧
          (∀ a, item = .Arp a → olen = MIN_FRAME) ∧
          (∀ msg, item = .Nd msg → ∃ pl, ndwire.packet_len msg = ok pl ∧ olen.val = 14 + pl.val) := by
        cases item with
        | Arp a => exact ⟨MIN_FRAME, rfl, fun _ _ => rfl, fun _ h => nomatch h⟩
        | Nd msg =>
          obtain ⟨pl, pl_post⟩ := LinkLayerNdWire.ndwire_packet_len_spec msg
          obtain ⟨olen, holen, holenv⟩ := LinkStationSend.ok_of_spec
            (Usize.add_spec (x := HEADER) (y := pl) (by have := pl_post.len_le; scalar_tac))
          exact ⟨olen, by unfold Link.owed_len_of; dsimp only; rw [pl_post.run, Std.bind_ok, holen],
            (fun _ h => nomatch h), fun m h => by cases h; exact ⟨pl, pl_post.run, by omega⟩⟩
      refine ⟨some { len := olen, requested := (), least := 0#usize }, s3,
        by simp only [Bool.false_eq_true, ↓reduceIte, LinkLayerState.array_as_ref_eq, hitem, holen, Std.bind_ok],
        h3inv, h3now ▸ hs1_now_le, ?_⟩
      intro own hown s hslen; cases hown; dsimp only at hslen
      have hpos : 0 < s3.owed_len.val := by
        have hne : s3.owed_len.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq h); omega
      obtain ⟨item', l2, hpop, h2s, h2len, h2fr⟩ :=
        places_pop_owed_ok s3 0#usize h3inv.owed_start_lt h3inv.owed_len_le hpos
      have hitem_eq : item' = item := by
        cases (LinkEffect.pop_owed_effect Effect.Places.placesMem s3 0#usize item' l2).mp hpop with
        | first _ asRef ringAt read _ _ =>
          change Array.Insts.CoreConvertAsRefSlice.as_ref s3.owed = ok _ at asRef
          rw [LinkLayerState.array_as_ref_eq] at asRef; obtain rfl := Library.ok_inj asRef
          have h8len : Slice.len s3.owed.to_slice = 8#usize := UScalar.eq_of_val_eq (by rw [Slice.len_val, h8o]; rfl)
          rw [h8len] at ringAt
          obtain ⟨p0, hp0, hp0v⟩ := LinkLayerArp.ring_at_spec s3.owed_start 0#usize 8#usize h3inv.owed_start_lt (by decide) (by decide)
          have hpeq := Library.ok_inj (ringAt.symm.trans hp0)
          have hps : p0 = s3.owed_start := UScalar.eq_of_val_eq (by rw [hp0v]; simp [Nat.mod_eq_of_lt h3inv.owed_start_lt])
          rw [hpeq, hps] at read; exact Library.ok_inj (read.symm.trans hitem)
        | later hne => exact absurd rfl hne
      rw [hitem_eq] at hpop
      have hl2inv : PlacesLinkInv l2 := (places_pop_owed_inv h3inv hpop).1
      have hl2now : l2.now = s3.now := by rw [h2fr]
      unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
      rw [hs1_idem s3 h3now, Std.bind_ok, ite_eq_right h0, hpop, Std.bind_ok]
      simp only [Std.uncurry_apply_pair]
      cases item with
      | Arp arp =>
        have h60s : s.length = 60 := by rw [hslen, holen_spec.1 arp rfl, h60]
        obtain ⟨out1, hwarp⟩ := places_write_arp_ok l2 arp s (by omega)
        exact ⟨l2, out1, by simp only [hwarp, Std.bind_ok], hl2inv, by rw [hl2now]; exact Nat.le_max_left _ _⟩
      | Nd msg =>
        obtain ⟨pl, hpl, h14pl⟩ := holen_spec.2 msg rfl
        obtain ⟨out1, hw1, _, hw1len⟩ := LinkLayerNdWire.write_header_spec s msg.to l2.address IPV6 (by omega)
        obtain ⟨⟨sub, back0⟩, hidx0, _, hsublen, _⟩ := LinkStationSend.ok_of_spec
          (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := HEADER } out1 (by dsimp only; omega))
        obtain ⟨sub1, hwrite⟩ := places_ndwire_write_ok msg l2.address sub hpl
          (by rw [hsublen, hw1len, hslen]; dsimp only; omega)
        exact ⟨l2, back0 sub1, by simp only [hw1, core.slice.index.Slice.index_mut, hidx0, hwrite,
          Std.bind_ok, Std.uncurry_apply_pair], hl2inv, by rw [hl2now]; exact Nat.le_max_left _ _⟩

end RouterProofs.Top
