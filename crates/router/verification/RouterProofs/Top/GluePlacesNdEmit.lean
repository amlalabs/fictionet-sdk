import RouterProofs.Top.GluePlacesEmitCore

/-! # The frames of Neighbor Discovery on `RouterLink` are written

`emit_dad`, `emit_ns` and `emit_rs` return on a buffer as long as `nd_ready_len` says, and keep `PlacesLinkInv` and the
clock. -/

open Aeneas Aeneas.Std Result fictionet_layer_link

open RouterProofs.Effect.Places (PLink)

open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Top

private theorem u64_max_val : core.num.U64.MAX.val = 18446744073709551615 := by
  simp [core.num.U64.MAX, U64.rMax]

private theorem places_active_at_ok (t : U64) : ∃ r, discovery.active_at t = ok r := by
  unfold discovery.active_at
  by_cases h : t = core.num.U64.MAX
  · obtain ⟨r, hr, _⟩ := LinkStationSend.ok_of_spec
      (U64.sub_spec (x := core.num.U64.MAX) (y := 1#u64) (by have := u64_max_val; scalar_tac))
    exact ⟨r, by simp [h, hr]⟩
  · exact ⟨t, by simp [h]⟩

variable {x : PLink} {out : Slice U8} {dad ns len_ : Usize}

private theorem places_emit_dad_ok (hinv : PlacesLinkInv x)
    (hdad : discovery.Link.ready_dad Effect.Places.placesMem x x.now = ok dad) (hdl : dad < x.nd.own_len)
    (asked : discovery.Link.nd_ready_len Effect.Places.placesMem x x.now = ok len_)
    (size : len_ ≠ 0#usize → out.length = len_.val) :
    ∃ l2 out', discovery.Link.emit_dad Effect.Places.placesMem x x.now dad out = ok (l2, out') ∧
      PlacesLinkInv l2 ∧ l2.now = x.now := by
  have h14 : (HEADER : Usize).val = 14 := by simp [LinkEffect.header_eq]
  have h40 : ndwire.IPV6_HEADER.val = 40 := by simp [LinkEffect.ipv6_header_eq]
  have hlt8 : dad.val < 8 := by have := hinv.own_len_le; scalar_tac
  have h8 : x.nd.own.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, x.nd.own.property]
  obtain ⟨own0, hown0, hown0v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec x.nd.own.to_slice dad (by omega))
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
  have hndlen : discovery.Link.nd_ready_len Effect.Places.placesMem x x.now = ok len := by
    unfold discovery.Link.nd_ready_len
    change (do
      let d ← discovery.Link.ready_dad Effect.Places.placesMem x x.now
      if d < x.nd.own_len then do
        let sl ← Array.Insts.CoreConvertAsRefSlice.as_ref x.nd.own
        let o ← Slice.index_usize sl d
        let no ← discovery.dad_probe o
        let i ← ndwire.packet_len no
        HEADER + i
      else _) = ok len
    simp only [hdad, hdl, ↓reduceIte, LinkLayerState.array_as_ref_eq, hown0, hprobe, pl_post.run, hlen, Std.bind_ok]
  obtain rfl := Library.ok_inj (hndlen.symm.trans asked)
  have hslen := size (by scalar_tac)
  obtain ⟨_, again, _, hdadprop⟩ := places_ready_dad_ok x x.now hinv
  obtain rfl := Library.ok_inj (hdad.symm.trans again)
  unfold discovery.Link.emit_dad
  obtain ⟨headed, hw1, _, hw1len⟩ := LinkLayerNdWire.write_header_spec out m x.address IPV6 (by have := pl_post.len_ge; omega)
  obtain ⟨non, hnon, _, _⟩ := LinkLayerNdWire.nonce_octets_spec own0.nonce
  obtain ⟨⟨sub, back0⟩, hidx0, _, hsublen, _⟩ := LinkStationSend.ok_of_spec
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := HEADER } headed (by dsimp only; omega))
  have hsub_eq : sub.length = pl.val := by rw [hsublen, hw1len, hslen]; dsimp only; omega
  obtain ⟨sub1, hwrite⟩ := places_ndwire_write_ok probeOut non sub pl_post.run hsub_eq
  obtain ⟨dl, hdl_ok⟩ := places_active_at_ok (core.num.U64.saturating_add x.now x.nd.retrans_ms)
  obtain ⟨⟨tested, put⟩, hmut, htv, _⟩ := LinkStationSend.ok_of_spec (Slice.index_mut_usize_spec x.nd.own.to_slice dad (by omega))
  obtain ⟨ownD, hgetD, hsentD⟩ := hdadprop hdl
  have htest_eq : tested = ownD := by
    have hg : x.nd.own.val[dad.val]? = some tested := by
      rw [List.getElem?_eq_getElem (by rw [x.nd.own.property]; scalar_tac)]
      simpa [Array.val_to_slice] using congrArg some htv.symm
    exact Option.some.inj (hg.symm.trans hgetD)
  obtain ⟨sent1, hsent1, _⟩ := LinkStationSend.ok_of_spec
    (U32.add_spec (x := tested.dad.sent) (y := 1#u32) (by
      rw [htest_eq]
      have h255 : (core.convert.num.FromU32U8.from x.nd.dad_transmits).val ≤ 255 := by
        rw [core.convert.num.FromU32U8.from_val_eq]; scalar_tac
      scalar_tac))
  let t := LinkLayerState.arrayMutBack x.nd.own
    (put { tested with dad := { sent := sent1 }, deadline := dl, last := x.now, refused := .Never })
  obtain ⟨due, hdue_ok⟩ := places_next_due_ok { x with nd := { x.nd with own := t } } hinv.own_len_le
  dsimp only [t] at hdue_ok
  exact ⟨{ x with nd := { x.nd with own := t }, due := due }, back0 sub1,
    by simp only [LinkLayerState.array_as_ref_eq, LinkLayerState.array_as_mut_eq, hown0, hprobe,
      hprobe_to, hw1, hnon, core.slice.index.Slice.index_mut, hidx0, hwrite, lift, hdl_ok, hmut, hsent1,
      hdue_ok, Std.bind_ok, Std.uncurry_apply_pair]; rfl,
    placesLinkInv_copy hinv, rfl⟩

private theorem places_emit_ns_ok (hinv : PlacesLinkInv x)
    (hdad : discovery.Link.ready_dad Effect.Places.placesMem x x.now = ok dad) (hdl : ¬ dad < x.nd.own_len)
    (hns : discovery.Link.ready_ns Effect.Places.placesMem x x.now = ok ns) (hnsl : ns < 8#usize)
    (asked : discovery.Link.nd_ready_len Effect.Places.placesMem x x.now = ok len_)
    (size : len_ ≠ 0#usize → out.length = len_.val) :
    ∃ l2 out', discovery.Link.emit_ns Effect.Places.placesMem x x.now ns out = ok (l2, out') ∧
      PlacesLinkInv l2 ∧ l2.now = x.now := by
  have h14 : (HEADER : Usize).val = 14 := by simp [LinkEffect.header_eq]
  have h40 : ndwire.IPV6_HEADER.val = 40 := by simp [LinkEffect.ipv6_header_eq]
  obtain ⟨i2, hi2, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := HEADER) (y := ndwire.IPV6_HEADER) (by scalar_tac))
  obtain ⟨i3, hi3, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := i2) (y := 24#usize) (by scalar_tac))
  obtain ⟨len, hlen, hlenv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := i3) (y := 8#usize) (by scalar_tac))
  have hlen86 : len.val = 86 := by scalar_tac
  have hlen_pos : len > 0#usize := by scalar_tac
  have hndlen : discovery.Link.nd_ready_len Effect.Places.placesMem x x.now = ok len := by
    unfold discovery.Link.nd_ready_len
    simp only [hdad, hdl, ↓reduceIte, hns, Effect.Interface.places_cache_len_eq, hnsl,
      hi2, hi3, hlen, Std.bind_ok]
  obtain rfl := Library.ok_inj (hndlen.symm.trans asked)
  have hslen := size (by scalar_tac)
  have h8c : x.nd.cache.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, x.nd.cache.property]
  obtain ⟨n, hn, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec x.nd.cache.to_slice ns (by scalar_tac))
  obtain ⟨src, hsrc⟩ := places_nd_assigned_source_ok x.nd hinv.own_len_le
  have hfinish : ∀ (dl : U64) (out2 : Slice U8),
      ∃ l2 s',
        (do
          let (rows, as_mut_back) ←
            Effect.Places.placesMem.coreconvertAsMutSelf_Neighbours6SliceNeighbour6Inst.as_mut x.nd.cache
          let (entry, index_mut_back1) ← Slice.index_mut_usize rows ns
          let s4 := index_mut_back1
            { entry with
              since := x.now,
              deadline := dl,
              sent := core.num.U8.saturating_add entry.sent 1#u8,
              want_ns := nd.Solicit.Nothing,
              ns_spaced_from := When.At x.now }
          let t := as_mut_back s4
          let i1 ← discovery.Link.next_due Effect.Places.placesMem
            { x with nd := { x.nd with cache := t } }
          ok ({ x with nd := { x.nd with cache := t }, due := i1 }, out2)) = ok (l2, s') ∧
        PlacesLinkInv l2 ∧ l2.now = x.now := by
    intro dl out2
    obtain ⟨⟨entry, put⟩, hmut, _, _⟩ := LinkStationSend.ok_of_spec
      (Slice.index_mut_usize_spec x.nd.cache.to_slice ns (by scalar_tac))
    let t := LinkLayerState.arrayMutBack x.nd.cache
      (put { entry with
        since := x.now,
        deadline := dl,
        sent := core.num.U8.saturating_add entry.sent 1#u8,
        want_ns := nd.Solicit.Nothing,
        ns_spaced_from := When.At x.now })
    obtain ⟨due, hdue_ok⟩ := places_next_due_ok { x with nd := { x.nd with cache := t } } hinv.own_len_le
    dsimp only [t] at hdue_ok
    exact ⟨{ x with nd := { x.nd with cache := t }, due := due }, out2,
      by simp only [LinkLayerState.array_as_mut_eq, hmut, hdue_ok, Std.bind_ok, Std.uncurry_apply_pair]; rfl,
      placesLinkInv_copy hinv, rfl⟩
  have hns_body : ∀ (e : nd.Entry) (dst : U128) (toM : Std.Array U8 6#usize),
      ∃ l2 s',
        (do
          let headed ← write_header out toM x.address IPV6
          let (s1s, index_mut_back) ← core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeFromUsizeSlice U8) headed { start := HEADER }
          let s2s ← ndwire.write
            { header := fictionet_proto_link.ndp.Header.NeighborSolicitation n.address,
              source := src, destination := dst, «to» := toM,
              option := ndwire.LinkOption.Source, anycast_at := When.Never } x.address s1s
          let (out2, deadline) ← match e.reach with
            | nd.Reach.Incomplete => do
              let i ← lift (core.num.U64.saturating_add x.now x.nd.retrans_ms)
              let d ← discovery.active_at i
              ok (index_mut_back s2s, d)
            | nd.Reach.Reachable => do
              let i ← lift (core.num.U64.saturating_add x.now x.nd.reachable_ms)
              let d ← discovery.active_at i
              ok (index_mut_back s2s, d)
            | nd.Reach.Stale => ok (index_mut_back s2s, core.num.U64.MAX)
            | nd.Reach.Delay => do
              let i ← lift (core.num.U64.saturating_add x.now nd.DELAY_FIRST_PROBE_TIME_MS)
              let d ← discovery.active_at i
              ok (index_mut_back s2s, d)
            | nd.Reach.Probe => do
              let i ← lift (core.num.U64.saturating_add x.now x.nd.retrans_ms)
              let d ← discovery.active_at i
              ok (index_mut_back s2s, d)
          let (rows, as_mut_back) ←
            Effect.Places.placesMem.coreconvertAsMutSelf_Neighbours6SliceNeighbour6Inst.as_mut x.nd.cache
          let (entry, index_mut_back1) ← Slice.index_mut_usize rows ns
          let i ← lift (core.num.U8.saturating_add entry.sent 1#u8)
          let s4 := index_mut_back1
            { entry with
              since := x.now,
              deadline := deadline,
              sent := i,
              want_ns := nd.Solicit.Nothing,
              ns_spaced_from := When.At x.now }
          let t := as_mut_back s4
          let i1 ← discovery.Link.next_due Effect.Places.placesMem
            { x with nd := { x.nd with cache := t } }
          ok ({ x with nd := { x.nd with cache := t }, due := i1 }, out2)) = ok (l2, s') ∧
        PlacesLinkInv l2 ∧ l2.now = x.now := by
    intro e dst toM
    obtain ⟨headed, hw1, _, hw1len⟩ := LinkLayerNdWire.write_header_spec out toM x.address IPV6 (by omega)
    obtain ⟨⟨sub, back0⟩, hidx0, _, hsublen, _⟩ := LinkStationSend.ok_of_spec
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := HEADER } headed (by dsimp only; omega))
    let nsOut : ndwire.NdOut :=
      { header := fictionet_proto_link.ndp.Header.NeighborSolicitation n.address,
        source := src, destination := dst, «to» := toM,
        option := ndwire.LinkOption.Source, anycast_at := When.Never }
    obtain ⟨pl, pl_post⟩ := LinkLayerNdWire.ndwire_packet_len_spec nsOut
    have hpl72 : pl.val = 72 := by
      have := pl_post.len_val
      simp [nsOut, LinkNdEmitRfc.kindOf, _root_.Link.Nd.Kind.fixedLen, LinkLayerNdWire.optLen] at this
      exact this
    obtain ⟨sub1, hwrite⟩ := places_ndwire_write_ok nsOut x.address sub pl_post.run
      (by rw [hsublen, hw1len, hslen]; dsimp only; omega)
    dsimp only [nsOut] at hwrite
    rw [hw1, Std.bind_ok]
    simp only [core.slice.index.Slice.index_mut, hidx0, Std.bind_ok, Std.uncurry_apply_pair]
    rw [hwrite, Std.bind_ok]
    cases e.reach with
    | Incomplete =>
      obtain ⟨d, hd⟩ := places_active_at_ok (core.num.U64.saturating_add x.now x.nd.retrans_ms)
      simp only [lift, hd, Std.bind_ok, Std.uncurry_apply_pair]
      exact hfinish d (back0 sub1)
    | Reachable =>
      obtain ⟨d, hd⟩ := places_active_at_ok (core.num.U64.saturating_add x.now x.nd.reachable_ms)
      simp only [lift, hd, Std.bind_ok, Std.uncurry_apply_pair]
      exact hfinish d (back0 sub1)
    | Stale =>
      simp only [lift, Std.bind_ok, Std.uncurry_apply_pair]
      exact hfinish core.num.U64.MAX (back0 sub1)
    | Delay =>
      obtain ⟨d, hd⟩ := places_active_at_ok (core.num.U64.saturating_add x.now nd.DELAY_FIRST_PROBE_TIME_MS)
      simp only [lift, hd, Std.bind_ok, Std.uncurry_apply_pair]
      exact hfinish d (back0 sub1)
    | Probe =>
      obtain ⟨d, hd⟩ := places_active_at_ok (core.num.U64.saturating_add x.now x.nd.retrans_ms)
      simp only [lift, hd, Std.bind_ok, Std.uncurry_apply_pair]
      exact hfinish d (back0 sub1)
  unfold discovery.Link.emit_ns
  have hasref :
      Effect.Places.placesMem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref x.nd.cache =
        ok x.nd.cache.to_slice :=
    LinkLayerState.array_as_ref_eq x.nd.cache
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

private theorem places_emit_rs_ok (hinv : PlacesLinkInv x)
    (hdad : discovery.Link.ready_dad Effect.Places.placesMem x x.now = ok dad) (hdl : ¬ dad < x.nd.own_len)
    (hns : discovery.Link.ready_ns Effect.Places.placesMem x x.now = ok ns) (hnsl : ¬ ns < 8#usize)
    (hbrs : discovery.Link.ready_rs Effect.Places.placesMem x x.now = ok true)
    (asked : discovery.Link.nd_ready_len Effect.Places.placesMem x x.now = ok len_)
    (size : len_ ≠ 0#usize → out.length = len_.val) :
    ∃ l2 out', discovery.Link.emit_rs Effect.Places.placesMem x x.now out = ok (l2, out') ∧
      PlacesLinkInv l2 ∧ l2.now = x.now := by
  have h14 : (HEADER : Usize).val = 14 := by simp [LinkEffect.header_eq]
  have h40 : ndwire.IPV6_HEADER.val = 40 := by simp [LinkEffect.ipv6_header_eq]
  obtain ⟨src, hsrc⟩ := places_nd_assigned_source_ok x.nd hinv.own_len_le
  obtain ⟨i3, hi3, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := HEADER) (y := ndwire.IPV6_HEADER) (by scalar_tac))
  obtain ⟨i4, hi4, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := i3) (y := 8#usize) (by scalar_tac))
  set optSz : Usize := if src = 0#u128 then 0#usize else 8#usize
  have hopt : (if src = 0#u128 then ok 0#usize else ok 8#usize) = ok optSz := by
    dsimp only [optSz]; split <;> rfl
  have hoptle : optSz.val ≤ 8 := by dsimp only [optSz]; split <;> decide
  obtain ⟨len, hlen, hlenv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := i4) (y := optSz) (by scalar_tac))
  have hlen_eq : len.val = 62 + optSz.val := by scalar_tac
  have hlen_pos : len > 0#usize := by scalar_tac
  have hndlen : discovery.Link.nd_ready_len Effect.Places.placesMem x x.now = ok len := by
    unfold discovery.Link.nd_ready_len
    simp only [hdad, hdl, ↓reduceIte, hns, Effect.Interface.places_cache_len_eq, hnsl,
      hbrs, hsrc, hopt, hi3, hi4, hlen, Std.bind_ok]
  obtain rfl := Library.ok_inj (hndlen.symm.trans asked)
  have hslen := size (by scalar_tac)
  obtain ⟨_, again, hbrsprop⟩ := places_ready_rs_ok x x.now
  obtain rfl := Library.ok_inj (again.symm.trans hbrs)
  set opt : ndwire.LinkOption := if src = 0#u128 then .Nothing else .Source
  have hopt_ok : (if src = 0#u128 then ok ndwire.LinkOption.Nothing else ok ndwire.LinkOption.Source) = ok opt := by
    dsimp only [opt]; split <;> rfl
  obtain ⟨a, ha, _⟩ := LinkLayerNdWire.group_link_spec nd.ALL_ROUTERS
  obtain ⟨headed, hw1, _, hw1len⟩ := LinkLayerNdWire.write_header_spec out a x.address IPV6 (by omega)
  obtain ⟨⟨sub, back0⟩, hidx0, _, hsublen, _⟩ := LinkStationSend.ok_of_spec
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := HEADER } headed (by dsimp only; omega))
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
  obtain ⟨sub1, hwrite⟩ := places_ndwire_write_ok rsOut x.address sub pl_post.run
    (by rw [hsublen, hw1len, hslen]; dsimp only; omega)
  dsimp only [rsOut] at hwrite
  obtain ⟨ans, hans⟩ : ∃ ans, when_is x.nd.last_rs x.now = ok ans :=
    ⟨_, LinkLayerState.when_is_spec x.nd.last_rs x.now⟩
  have hlt3 := hbrsprop rfl
  obtain ⟨sol1, hsol1, _⟩ := LinkStationSend.ok_of_spec (U8.add_spec (x := x.nd.solicitations) (y := 1#u8) (by scalar_tac))
  have hem_rs : ∃ sat due,
      discovery.Link.emit_rs Effect.Places.placesMem x x.now out =
        ok ({ x with nd := { x.nd with solicitations := sol1, solicit_at := sat, last_rs := When.At x.now }, due := due },
          back0 sub1) := by
    unfold discovery.Link.emit_rs
    rw [hsrc, Std.bind_ok, hopt_ok, Std.bind_ok, ha, Std.bind_ok, hw1, Std.bind_ok]
    simp only [core.slice.index.Slice.index_mut, hidx0, Std.bind_ok, Std.uncurry_apply_pair]
    rw [hwrite, Std.bind_ok, hans, Std.bind_ok, hsol1, Std.bind_ok]
    by_cases hmore : (decide (¬ ans = true) && decide (sol1 < nd.MAX_RTR_SOLICITATIONS)) = true
    · rw [ite_eq_left hmore, lift, Std.bind_ok]
      obtain ⟨sat, hsat⟩ := places_active_at_ok (core.num.U64.saturating_add x.now nd.RTR_SOLICITATION_INTERVAL_MS)
      rw [hsat, Std.bind_ok, Std.bind_ok]
      obtain ⟨due, hdue_ok⟩ := places_next_due_ok
        { x with nd := { x.nd with solicitations := sol1, solicit_at := sat, last_rs := When.At x.now } } hinv.own_len_le
      exact ⟨sat, due, by simp only [Std.uncurry_apply_pair, hdue_ok, Std.bind_ok]⟩
    · rw [ite_eq_right hmore, Std.bind_ok]
      obtain ⟨due, hdue_ok⟩ := places_next_due_ok
        { x with nd := { x.nd with solicitations := sol1, solicit_at := core.num.U64.MAX, last_rs := When.At x.now } }
        hinv.own_len_le
      exact ⟨core.num.U64.MAX, due, by simp only [Std.uncurry_apply_pair, hdue_ok, Std.bind_ok]⟩
  obtain ⟨sat, due, hem_rs⟩ := hem_rs
  exact ⟨_, _, hem_rs, placesLinkInv_copy hinv, rfl⟩

/-- `write_nd_ready` returns on a buffer as long as the frame that is ready, if there is one. -/
theorem places_write_nd_ready_ok (hinv : PlacesLinkInv x)
    (asked : discovery.Link.nd_ready_len Effect.Places.placesMem x x.now = ok len_)
    (size : len_ ≠ 0#usize → out.length = len_.val) :
    ∃ wrote l2 out', discovery.Link.write_nd_ready Effect.Places.placesMem x x.now out = ok (wrote, l2, out') ∧
      PlacesLinkInv l2 ∧ l2.now = x.now := by
  obtain ⟨dad, hdad, -, -⟩ := places_ready_dad_ok x x.now hinv
  obtain ⟨ns, hns⟩ := places_ready_ns_ok x x.now hinv
  obtain ⟨rs, hrs, -⟩ := places_ready_rs_ok x x.now
  unfold discovery.Link.write_nd_ready
  rw [hdad, Std.bind_ok]
  by_cases hdl : dad < x.nd.own_len
  · obtain ⟨l2, out', run, kept⟩ := places_emit_dad_ok hinv hdad hdl asked size
    exact ⟨true, l2, out', by rw [ite_eq_left hdl, run, Std.bind_ok]; rfl, kept⟩
  rw [ite_eq_right hdl, hns, Std.bind_ok, Effect.Interface.places_cache_len_eq, Std.bind_ok]
  by_cases hnsl : ns < 8#usize
  · obtain ⟨l2, out', run, kept⟩ := places_emit_ns_ok hinv hdad hdl hns hnsl asked size
    exact ⟨true, l2, out', by rw [ite_eq_left hnsl, run, Std.bind_ok]; rfl, kept⟩
  rw [ite_eq_right hnsl, hrs, Std.bind_ok]
  cases rs with
  | false => exact ⟨false, x, out, rfl, hinv, rfl⟩
  | true =>
    obtain ⟨l2, out', run, kept⟩ := places_emit_rs_ok hinv hdad hdl hns hnsl hrs asked size
    exact ⟨true, l2, out', by rw [ite_eq_left rfl, run, Std.bind_ok]; rfl, kept⟩

end RouterProofs.Top
