import RouterProofs.Top.GluePlacesArp

/-! # Router `RouterLink` ND receive (`ndwire::read`, `discovery`) totality and invariant

Proves totality, `PlacesLinkInv`, and clock preservation for `ndwire::read`,
`nd::Nd::listens`, `discovery::Link::{found_duplicate,owe_nd,discovery}`
on `RouterLink` arenas (`IS_ROUTER = true`). -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link

open RouterProofs.Effect.Places (PLink)

open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Top

/-! ## 2. `ndwire::read`, `nd::Nd::listens`, and `discovery::Link::discovery` -/

private theorem places_ndwire_read_ok (p : Slice U8) (env : ndwire.Envelope)
    (ownSl : Slice nd.Own) (dests : Slice nd.Dest6) (cache : Slice nd.Neighbour6)
    (routers : Slice nd.Router6) (maxMtu : U32)
    (hstart : 40 ≤ env.start.val) (hlt : env.start.val < env.end.val)
    (hend : env.end.val ≤ p.val.length) (hsize : env.end.val - env.start.val ≤ 65535) :
    ∃ r, ndwire.read p env ownSl dests cache routers maxMtu = ok r := by
  let v : ndwire.View := { max_mtu := maxMtu, own := ownSl, dests, cache, routers }
  have hown_in_ok : ∀ (a : U128) (st : nd.OwnState), ∃ b, nd.own_in ownSl a st = ok b := by
    intro a st; unfold nd.own_in nd.own_place_in
    obtain ⟨idx, hp⟩ := LinkLayerNdCore.own_place_in_loop_spec ownSl a ownSl.val.length 0#usize rfl (Nat.zero_le _)
    rw [hp.run, Std.bind_ok]
    by_cases he : idx = Slice.len ownSl
    · exact ⟨false, by simp [he]⟩
    · have hlti : idx.val < ownSl.length := by
        have hne : idx.val ≠ ownSl.length := fun h => he (UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact h))
        have := hp.idx_le; simp only [Slice.length] at hne ⊢; omega
      obtain ⟨o, ho, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec ownSl idx hlti)
      simp only [he, ↓reduceIte, ho, Std.bind_ok]
      cases o.state <;> cases st <;> exact ⟨_, rfl⟩
  have hfh_ok : ∀ (d : U128), ∃ o, nd.first_hop_router_in dests cache routers d = ok o := by
    intro d; unfold nd.first_hop_router_in
    obtain ⟨hop, hhop, _⟩ := LinkLayerReceive.first_hop_in_spec dests d
    rw [hhop, Std.bind_ok]
    cases hop with
    | none => exact ⟨none, rfl⟩
    | some h =>
      by_cases hs : h = d
      · exact ⟨none, by simp [hs]⟩
      · simp only [hs, ↓reduceIte, LinkLayerReceive.router_in_spec, LinkLayerReceive.cache_is_router_in_spec, Std.bind_ok]
        split <;> exact ⟨_, rfl⟩
  let u128Of : _root_.Link.Nd.Ip6 → U128 := fun ip =>
    UScalar.ofNatCore (Wire.beNat (ip.toList.map _root_.Link.toWire)) (by
      have hlt2 := Wire.beNat_lt (ip.toList.map _root_.Link.toWire)
      simp only [List.length_map, Vector.length_toList] at hlt2
      simp only [UScalarTy.numBits]
      omega)
  have hu128_ip6 : ∀ a : U128, u128Of (LinkWire.ip6 a.val) = a := by
    intro a; apply UScalar.eq_of_val_eq
    change Wire.beNat ((LinkWire.ip6 a.val).toList.map _root_.Link.toWire) = a.val
    exact LinkWire.ip6_value a.val (by have := a.hBounds; simp [UScalarTy.numBits] at this; exact this)
  let rx : _root_.Link.Nd.Receiver :=
    { role := .host
      valid := fun ip => Classical.choose (hown_in_ok (u128Of ip) .Assigned)
      proxied := fun _ => false
      tentative := fun ip => Classical.choose (hown_in_ok (u128Of ip) .Tentative)
      firstHop := fun ip => (Classical.choose (hfh_ok (u128Of ip))).map (fun x => LinkWire.ip6 x.val)
      configuredMtu := some maxMtu.val }
  have hcalls : LinkNdHeader.ReceiverCalls ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView v rx :=
    { role := rfl
      valid := fun a => by
        show nd.own_in ownSl a .Assigned = ok (Classical.choose (hown_in_ok (u128Of (LinkWire.ip6 a.val)) .Assigned))
        rw [hu128_ip6]; exact Classical.choose_spec (hown_in_ok a .Assigned)
      proxied := fun _ => rfl
      tentative := fun a => by
        show nd.own_in ownSl a .Tentative = ok (Classical.choose (hown_in_ok (u128Of (LinkWire.ip6 a.val)) .Tentative))
        rw [hu128_ip6]; exact Classical.choose_spec (hown_in_ok a .Tentative)
      firstHop := fun d => by
        refine ⟨Classical.choose (hfh_ok d), Classical.choose_spec (hfh_ok d), ?_⟩
        show _ = (Classical.choose (hfh_ok (u128Of (LinkWire.ip6 d.val)))).map _
        rw [hu128_ip6] }
  have hans : LinkNdRun.Answers ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView (some v) := by
    intro v' hv'; cases hv'; exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  obtain ⟨ext_len, hext_ok, hext_v⟩ := LinkStationSend.ok_of_spec
    (Usize.sub_spec (x := env.start) (y := 40#usize) (by scalar_tac))
  let codec : fictionet_proto_link.ndp.Envelope :=
    { source := env.source, destination := env.destination, hop_limit := env.hop_limit,
      extension_length := ext_len, security_overhead := 0#usize, checksum_destination := none }
  let ip : _root_.Link.Nd.IpFields :=
    { src := LinkWire.ip6 env.source.val, dst := LinkWire.ip6 env.destination.val,
      hopLimit := env.hop_limit.val,
      extensionHeaders := LinkLayerReceive.wireSlice p 40 env.start.val,
      securityOverhead := 0, checksumDestination := none }
  let icmpU8 : List U8 := (p.val.drop env.start.val).take (env.end.val - env.start.val)
  have hicmp_len : icmpU8.length = env.end.val - env.start.val := by simp [icmpU8]; omega
  have hmax_len : icmpU8.length ≤ LinkNdRun.MAX := by unfold LinkNdRun.MAX; omega
  have hsource : Wire.beBytes 16 codec.source.val = ip.src.toList.map _root_.Link.toWire := by
    exact LinkWire.ip6_bytes codec.source.val
  have hdestination : Wire.beBytes 16 (LinkNdChecksum.destination codec).val =
      ip.pseudoDestination.toList.map _root_.Link.toWire := by
    have hext_eq : ip.extensionHeaders.length = codec.extension_length.val := by
      have h40v : (40#usize).val = 40 := rfl
      simp [ip, codec, LinkLayerReceive.wireSlice_length p 40 env.start.val hstart (by omega)]; omega
    exact (LinkRfc.envelope_fields codec ip rfl rfl hext_eq rfl).2.2.2
  obtain ⟨r, hr_drive, hr_mod⟩ := LinkNdReceive.received_model
    ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView rx v hcalls ⟨some maxMtu, rfl, rfl⟩
    codec ip rfl rfl rfl hsource hdestination icmpU8 hmax_len
  unfold LinkNdDrive.received at hr_drive
  obtain ⟨r0, hr0, hr_after⟩ := Library.bind_ok_inv hr_drive
  unfold ndwire.read
  simp only [LinkEffect.ipv6_header_eq, hext_ok, Std.bind_ok]
  change ∃ res, (do
    let r' ← fictionet_proto_link.ndp.Message.receiving
      ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView codec v
    match r' with | .Ok m => _ | .Err _ => ok none) = ok res
  rw [hr0, Std.bind_ok]
  cases r0 with
  | Err _ => exact ⟨none, rfl⟩
  | Ok m =>
    dsimp only
    have hm_props : m.receiver = some v ∧ m.done = false ∧ m.out = none ∧ m.ended = false ∧ m.total = 0#usize := by
      obtain ⟨_, _, hrecv_eq⟩ := LinkNdDriveHeader.receiving_spec
        ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView codec v
      rw [hrecv_eq] at hr0
      by_cases hop : codec.hop_limit.val = 255
      · simp only [hop, ↓reduceIte, ok.injEq, core.result.Result.Ok.injEq] at hr0
        subst hr0; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · simp only [hop, ↓reduceIte, ok.injEq] at hr0; cases hr0
    obtain ⟨hm_rec, hm_done, hm_out, hm_end, hm_tot⟩ := hm_props
    obtain ⟨final, hfold, hclose⟩ := Library.bind_ok_inv hr_after
    have hrange : env.start ≤ env.end ∧ env.end ≤ p.length := ⟨by scalar_tac, by scalar_tac⟩
    let sl : Slice U8 := Slice.from icmpU8 (by have := p.property; simp [icmpU8]; omega)
    have hsl_idx : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) p
        { start := env.start, «end» := env.end } = ok sl := by
      simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index,
        hrange, and_self, ↓reduceIte, ok.injEq]
      apply Slice.ext; simp [sl, icmpU8, List.slice]
    have hpnew : fictionet_core.piece.Piece.new
        fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 sl =
        ok ⟨sl, 0#usize, Slice.len sl⟩ :=
      CodecMeaning.piece_new fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 sl sl rfl
    let inp : fictionet_core.piece.Piece fictionet_codec.parse.Borrowed := ⟨sl, 0#usize, Slice.len sl⟩
    have hinp_held : CodecMeaning.pieceHeld id inp = icmpU8 := by
      simp [CodecMeaning.pieceHeld, inp, List.slice, sl]
    obtain ⟨res_loop, hloop_eq, hloop_prop⟩ :=
      LinkLayerReceive.read_loop_eq_drive rx v hcalls hans icmpU8.length m inp
        { header := none, slla := none, tlla := none, mtu := 0#u32, nonce_start := 0#usize, nonce_end := 0#usize } [] final
        (by rw [hinp_held]) ⟨Nat.zero_le _, le_refl _⟩ hm_rec hm_done hm_out hm_end
        (by rw [hinp_held, hm_tot]; simp; omega) rfl (hinp_held.symm ▸ hfold)
    rw [hsl_idx, Std.bind_ok, hpnew, Std.bind_ok, hloop_eq, Std.bind_ok]
    rcases res_loop with ⟨e, o, i1, i2, h, f, b, no, i3, i4, i5, f1, o1, b1, b2, b3, got', valid'⟩
    dsimp only at hloop_prop
    cases final with
    | error _ => subst hloop_prop; exact ⟨none, by simp⟩
    | ok pair =>
      rcases pair with ⟨evs', pf⟩
      obtain ⟨rfl, hp_eq, hgot'⟩ := hloop_prop
      have hp_mk : (⟨e, o, i1, i2, h, f, b, no, i3, i4, i5, f1, o1, b1, b2, b3⟩ :
          fictionet_proto_link.ndp.Message ndwire.View) = pf := hp_eq
      unfold LinkNdDrive.close at hclose
      obtain ⟨⟨r1, parser'⟩, hend_eq, hclose2⟩ := Library.bind_ok_inv hclose
      cases r1 with
      | Err _ => exact ⟨none, by simp [hp_mk, hend_eq]⟩
      | Ok _ =>
        obtain ⟨⟨o2, parser2⟩, hnext2, hclose3⟩ := Library.bind_ok_inv hclose2
        simp only [hp_mk, hend_eq, hnext2, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte]
        cases o2 with
        | none => exact ⟨none, rfl⟩
        | some r2 =>
          cases r2 with
          | Err _ => exact ⟨none, rfl⟩
          | Ok f2 =>
            cases f2 with
            | More _ => exact ⟨none, rfl⟩
            | Last e1 =>
              cases e1 with
              | Header _ | Option _ => exact ⟨none, rfl⟩
              | End =>
                dsimp only at hclose3
                obtain rfl := Library.ok_inj hclose3
                obtain ⟨H, os, hevs_eq, _, hsp⟩ := hr_mod
                have hevs' : evs' = .Header H :: os.map .Option :=
                  List.append_cancel_right hevs_eq
                let initGot : ndwire.Gathered :=
                  { header := some H, slla := none, tlla := none, mtu := 0#u32,
                    nonce_start := 0#usize, nonce_end := 0#usize }
                rw [hevs'] at hgot'
                simp only [List.foldl_cons, List.foldl_map] at hgot'
                have hinit : LinkLayerReceive.gatherOne
                    { header := none, slla := none, tlla := none, mtu := 0#u32,
                      nonce_start := 0#usize, nonce_end := 0#usize } (.Header H) = initGot := rfl
                rw [hinit] at hgot'
                have hinv_got : ∀ (xs : List fictionet_proto_link.ndp.NdOption) (acc : ndwire.Gathered),
                    (∀ o ∈ xs, LinkNdOptionRead.UnknownSpansOk icmpU8 o) →
                    (acc.nonce_start = 0#usize ∨
                      (0 < acc.nonce_start.val ∧ acc.nonce_start.val ≤ acc.nonce_end.val ∧
                        acc.nonce_end.val ≤ icmpU8.length)) →
                    let res := xs.foldl (fun g o => LinkLayerReceive.gatherOne g (.Option o)) acc
                    res.nonce_start = 0#usize ∨
                      (0 < res.nonce_start.val ∧ res.nonce_start.val ≤ res.nonce_end.val ∧
                        res.nonce_end.val ≤ icmpU8.length) := by
                  intro xs; induction xs with
                  | nil => intro acc _ hacc; exact hacc
                  | cons x xt ih =>
                    intro acc hxs hacc
                    apply ih _ (fun o ho => hxs o (List.mem_cons_of_mem _ ho))
                    dsimp only [LinkLayerReceive.gatherOne]
                    cases hx : x with
                    | SourceLinkLayer _ =>
                      by_cases h : acc.slla.isNone = true <;> simp only [h, ↓reduceIte] <;> exact hacc
                    | TargetLinkLayer _ =>
                      by_cases h : acc.tlla.isNone = true <;> simp only [h, ↓reduceIte] <;> exact hacc
                    | PrefixInformation _ | Mtu _ | RedirectedHeader _ => exact hacc
                    | Unknown ty sp =>
                      by_cases h : ty = fictionet_proto_link.ndp.option.NONCE ∧ acc.nonce_start = 0#usize
                      · simp only [h]
                        exact Or.inr (hxs x (List.mem_cons_self ..) ty sp hx)
                      · simp only [h, ↓reduceIte]
                        exact hacc
                have hres := hinv_got os initGot hsp (Or.inl rfl)
                dsimp only at hres
                rw [← hgot'] at hres
                have hok_non : ∃ nonce, ndwire.nonce_at sl got'.nonce_start got'.nonce_end = ok nonce := by
                  rcases hres with h0 | ⟨hpos, hle, hend'⟩
                  · exact ⟨0#u64, by rw [h0]; exact LinkLayerReceive.nonce_at_zero sl got'.nonce_end⟩
                  · have hslv : sl.val = icmpU8 := by simp [sl]
                    obtain ⟨n, hn, _⟩ := LinkLayerReceive.nonce_at_spec sl got'.nonce_start got'.nonce_end
                      hpos hle (by rw [hslv]; exact hend')
                    exact ⟨n, hn⟩
                obtain ⟨nonce, hnonce⟩ := hok_non
                dsimp only
                rw [hnonce, Std.bind_ok]
                cases got'.header with
                | none => exact ⟨none, rfl⟩
                | some _ => exact ⟨_, rfl⟩

private theorem places_nd_listens_ok (s : PLink) (dst : U128) (hinv : PlacesLinkInv s) :
    ∃ b, nd.Nd.listens Effect.Places.placesMem s.nd dst = ok b := by
  unfold nd.Nd.listens
  by_cases ha : dst = nd.ALL_NODES
  · exact ⟨true, by simp [ha]⟩
  · simp only [ha, ↓reduceIte]
    obtain ⟨owned, howned, _⟩ := places_nd_owned_ok s.nd hinv.own_len_le
    rw [howned, Std.bind_ok]
    have hloop : ∀ (m : Nat) (at_ : Usize), owned.length - at_.val = m → at_.val ≤ owned.length →
        ∃ b, nd.Nd.listens_loop dst owned at_ = ok b := by
      intro m; induction m with
      | zero => intro at_ _ _; exact ⟨false, by rw [nd.Nd.listens_loop.eq_1, ite_eq_right (by scalar_tac)]⟩
      | succ m ih =>
        intro at_ hm hle
        have hlt : at_ < Slice.len owned := by scalar_tac
        obtain ⟨own, hown, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec owned at_ (by omega))
        obtain ⟨g, g_post⟩ := LinkLayerNdWire.solicited_node_spec own.address
        rw [nd.Nd.listens_loop.eq_1, ite_eq_left hlt, hown, Std.bind_ok]
        cases own.state <;> simp only [Std.bind_ok, Std.uncurry_apply_pair, g_post.run]
        all_goals
          split
          · exact ⟨true, rfl⟩
          · split
            · exact ⟨true, rfl⟩
            · obtain ⟨at1, hat1, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
              rw [hat1, Std.bind_ok]; exact ih at1 (by scalar_tac) (by scalar_tac)
    exact hloop owned.length 0#usize (by scalar_tac) (by scalar_tac)

private theorem places_found_duplicate_ok_inv_now (s : PLink) (at_ : Usize)
    (hlt : at_.val < 8) (hinv : PlacesLinkInv s) :
    ∃ s', discovery.Link.found_duplicate Effect.Places.placesMem s at_ = ok s' ∧
      PlacesLinkInv s' ∧ s'.now = s.now := by
  have h8 : s.nd.own.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, s.nd.own.property]
  obtain ⟨o, ho, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s.nd.own.to_slice at_ (by omega))
  obtain ⟨⟨o1, p1⟩, hm1, _, _⟩ := LinkStationSend.ok_of_spec (Slice.index_mut_usize_spec s.nd.own.to_slice at_ (by omega))
  let t := LinkLayerState.arrayMutBack s.nd.own (p1 { o1 with state := .Duplicate })
  have h8t : t.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, t.property]
  obtain ⟨⟨o2, p2⟩, hm2, _, _⟩ := LinkStationSend.ok_of_spec (Slice.index_mut_usize_spec t.to_slice at_ (by omega))
  let t1 := LinkLayerState.arrayMutBack t (p2 { o2 with deadline := core.num.U64.MAX })
  let g1 := core.num.U64.wrapping_add s.nd.generation 1#u64
  have hpre : PlacesLinkInv { s with nd := { s.nd with own := t1, generation := g1 } } := placesLinkInv_copy hinv
  obtain ⟨_, s1, howe, h1inv, _⟩ := places_owe_up_ok_inv _
    (OwedUp.Address (fictionet_interface_packets.AddressReport.Duplicate o.address false)) hpre
  have h1now : s1.now = s.now := by
    cases (LinkEffect.queue_up_effect Effect.Places.placesMem _ _ _ _ _).mp
      ((LinkEffect.owe_up_run Effect.Places.placesMem).mp howe) <;> rfl
  obtain ⟨due, hdue⟩ := places_next_due_ok s1 h1inv.own_len_le
  unfold discovery.Link.found_duplicate
  change ∃ s', (do
    let sl ← Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.own
    let o ← Slice.index_usize sl at_
    let (s1a, back) ← Array.Insts.CoreConvertAsMutSlice.as_mut s.nd.own
    let (o1, p1) ← Slice.index_mut_usize s1a at_
    let t := back (p1 { o1 with state := .Duplicate })
    let (s3, back1) ← Array.Insts.CoreConvertAsMutSlice.as_mut t
    let (o2, p2) ← Slice.index_mut_usize s3 at_
    let i ← lift (core.num.U64.wrapping_add s.nd.generation 1#u64)
    let t1 := back1 (p2 { o2 with deadline := core.num.U64.MAX })
    let (_, self1) ← Link.owe_up Effect.Places.placesMem
      { s with nd := { s.nd with own := t1, generation := i } }
      (OwedUp.Address (fictionet_interface_packets.AddressReport.Duplicate o.address false))
    let i1 ← discovery.Link.next_due Effect.Places.placesMem self1
    ok { self1 with due := i1 }) = ok s' ∧ _
  dsimp only [t, t1, g1] at hm2 howe
  exact ⟨{ s1 with due := due },
    by simp only [LinkLayerState.array_as_ref_eq, LinkLayerState.array_as_mut_eq, ho, hm1, hm2,
      lift, howe, hdue, Std.bind_ok, Std.uncurry_apply_pair],
    placesLinkInv_copy h1inv, h1now⟩

private theorem places_nd_entry_ok (s : PLink) (addr : U128) :
    ∃ o, nd.Nd.entry Effect.Places.placesMem s.nd addr = ok o := by
  have h8 : s.nd.cache.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, s.nd.cache.property]
  obtain ⟨at_, hat, hatle⟩ : ∃ at_, nd.Nd.place Effect.Places.placesMem s.nd addr = ok at_ ∧ at_.val ≤ 8 := by
    unfold nd.Nd.place
    change ∃ at_, (do
      let cache ← Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache
      if addr = 0#u128 then ok (Slice.len cache) else nd.Nd.place_loop addr cache 0#usize) = ok at_ ∧ at_.val ≤ 8
    simp only [LinkLayerState.array_as_ref_eq, Std.bind_ok]
    by_cases h0 : addr = 0#u128
    · exact ⟨Slice.len s.nd.cache.to_slice, by simp [h0], by rw [Slice.len_val, h8]⟩
    · have hl : ∀ (m : Nat) (j : Usize), 8 - j.val = m → j.val ≤ 8 →
          ∃ idx, nd.Nd.place_loop addr s.nd.cache.to_slice j = ok idx ∧ idx.val ≤ 8 := by
        intro m; induction m with
        | zero => intro j _ _; exact ⟨Slice.len s.nd.cache.to_slice, by rw [nd.Nd.place_loop.eq_1, ite_eq_right (by have := Slice.len_val s.nd.cache.to_slice; scalar_tac)], by rw [Slice.len_val, h8]⟩
        | succ m ih =>
          intro j hm hj
          have hlt : j < Slice.len s.nd.cache.to_slice := by have := Slice.len_val s.nd.cache.to_slice; scalar_tac
          obtain ⟨e, he, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s.nd.cache.to_slice j (by omega))
          by_cases heq : e.address = addr
          · exact ⟨j, by rw [nd.Nd.place_loop.eq_1, ite_eq_left hlt, he, Std.bind_ok, ite_eq_left heq], hj⟩
          · obtain ⟨j1, hj1, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
            obtain ⟨idx, hidx, hidxle⟩ := ih j1 (by scalar_tac) (by scalar_tac)
            exact ⟨idx, by rw [nd.Nd.place_loop.eq_1, ite_eq_left hlt, he, Std.bind_ok, ite_eq_right heq, hj1, Std.bind_ok]; exact hidx, hidxle⟩
      simp only [h0, ↓reduceIte]; exact hl 8 0#usize rfl (by decide)
  unfold nd.Nd.entry
  change ∃ o, (do
    let at1 ← nd.Nd.place Effect.Places.placesMem s.nd addr
    let cache ← Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache
    if at1 = Slice.len cache then ok none
    else do let en ← Slice.index_usize cache at1; if en.failed then ok none else ok (some en.entry)) = ok o
  simp only [hat, LinkLayerState.array_as_ref_eq, Std.bind_ok]
  by_cases he : at_ = Slice.len s.nd.cache.to_slice
  · exact ⟨none, by simp [he]⟩
  · have hlt : at_.val < 8 := by
      have hne : at_.val ≠ 8 := fun h => he (UScalar.eq_of_val_eq (by rw [Slice.len_val, h8]; exact h))
      omega
    obtain ⟨en, hen, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s.nd.cache.to_slice at_ (by omega))
    simp only [he, ↓reduceIte, hen, Std.bind_ok]; split <;> exact ⟨_, rfl⟩

private theorem places_owe_nd_ok_inv_now (s : PLink) (out : ndwire.NdOut) (hinv : PlacesLinkInv s) :
    ∃ b s', discovery.Link.owe_nd Effect.Places.placesMem s out = ok (b, s') ∧
      PlacesLinkInv s' ∧ s'.now = s.now := by
  unfold discovery.Link.owe_nd
  have hwr : ∃ b, ndwire.writable out s.address = ok b := by
    obtain ⟨arr, len, sl, opt_post⟩ := LinkLayerNdWire.option_slice_spec out s.address
    let env : fictionet_proto_link.ndp.Envelope :=
      { source := out.source, destination := out.destination,
        hop_limit := fictionet_proto_link.ndp.HOP_LIMIT,
        extension_length := 0#usize, security_overhead := 0#usize, checksum_destination := none }
    let ip : _root_.Link.Nd.IpFields :=
      ⟨LinkLayerState.ip6Of out.source, LinkLayerState.ip6Of out.destination, 255, [], 0, none⟩
    obtain ⟨r, hr, _⟩ := LinkRfc.nd_put_message_rfc env out.header sl ip
      rfl rfl (by simp [ip, env, LinkWire.hop_limit_eq]) rfl rfl
    unfold ndwire.writable ndwire.sent_envelope
    simp only [opt_post.run, Std.bind_ok, Std.uncurry_apply_pair, opt_post.sliced]
    have hr' : fictionet_proto_link.ndp.PutMessage.new
        { source := out.source, destination := out.destination,
          hop_limit := fictionet_proto_link.ndp.HOP_LIMIT,
          extension_length := 0#usize, security_overhead := 0#usize, checksum_destination := none }
        out.header sl = ok r := hr
    rw [hr', Std.bind_ok]
    cases r <;> exact ⟨_, rfl⟩
  obtain ⟨bw, hbw⟩ := hwr
  rw [hbw, Std.bind_ok]
  cases bw with
  | false => exact ⟨false, s, rfl, hinv, rfl⟩
  | true => exact places_owe_ok_inv_now s (Owed.Nd out) hinv

theorem places_discovery_ok_inv_now (s : PLink) (now : U64) (from_ : Std.Array U8 6#usize)
    (p : Slice U8) (hinv : PlacesLinkInv s) :
    ∃ b s', discovery.Link.discovery Effect.Places.placesMem s now from_ p = ok (b, s') ∧
      PlacesLinkInv s' ∧ s'.now = s.now := by
  have hmcast : ∀ a : U128, ∃ b, nd.is_multicast a = ok b := fun a =>
    let ⟨b, hb, _⟩ := LinkStationSend.ok_of_spec (LinkNdHostRfc.is_multicast_spec a); ⟨b, hb⟩
  have hns_learn : ∀ src slla e, ∃ r, nd.ns_learn src slla e = ok r := fun src slla e =>
    let ⟨r, hr, _⟩ := LinkStationSend.ok_of_spec (LinkNdHostRfc.ns_learn_rfc src slla e); ⟨r, hr⟩
  have hna_upd : ∀ r s_ o tlla e, ∃ res, nd.na_update r s_ o tlla e = ok res := fun r s_ o tlla e =>
    let ⟨res, hres, _⟩ := LinkStationSend.ok_of_spec (LinkNdHostRfc.na_update_rfc r s_ o tlla e); ⟨res, hres⟩
  unfold discovery.Link.discovery
  have hdis : ∃ b, Link.ipv6_disabled Effect.Places.placesMem s = ok b := by unfold Link.ipv6_disabled; exact ⟨_, rfl⟩
  obtain ⟨dis, hdis⟩ := hdis
  rw [hdis, Std.bind_ok]
  cases dis with
  | true => exact ⟨true, s, rfl, hinv, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨envOpt, henv, henv_spec⟩ := LinkLayerReceive.envelope_spec p
    rw [henv, Std.bind_ok]
    cases envOpt with
    | none => exact ⟨false, s, rfl, hinv, rfl⟩
    | some env =>
      dsimp only
      obtain ⟨hstart, hlt, hend, _, hsize, -⟩ := henv_spec
      obtain ⟨s1, hs1, h1inv, h1now⟩ : ∃ s1,
          (if now >= s.due then discovery.Link.timers Effect.Places.placesMem s now else ok s) = ok s1 ∧
          PlacesLinkInv s1 ∧ s1.now = s.now := by
        split
        · exact places_timers_ok_inv_now s now hinv
        · exact ⟨s, rfl, hinv, rfl⟩
      obtain ⟨bl, hbl⟩ := places_nd_listens_ok s1 env.destination h1inv
      obtain ⟨bm, hbm⟩ := hmcast env.source
      rw [hs1, Std.bind_ok, hbl, Std.bind_ok, hbm, Std.bind_ok]
      by_cases hdrop : ((decide (¬ bl = true) || decide (env.source = 1#u128)) || bm) = true
      · exact ⟨true, s1, by rw [ite_eq_left hdrop], h1inv, h1now⟩
      · rw [ite_eq_right hdrop]
        obtain ⟨owned, howned, _⟩ := places_nd_owned_ok s1.nd h1inv.own_len_le
        obtain ⟨rdOpt, hrd⟩ := places_ndwire_read_ok p env owned s1.nd.dests.to_slice
          s1.nd.cache.to_slice s1.nd.routers.to_slice s1.device_mtu hstart hlt hend hsize
        simp only [howned, LinkLayerState.array_as_ref_eq, hrd, Std.bind_ok]
        cases rdOpt with
        | none => exact ⟨true, s1, rfl, h1inv, h1now⟩
        | some read =>
          dsimp only
          obtain ⟨s2, hs2, h2inv, h2now⟩ : ∃ s2,
              (if s1.owed_len > 0#usize then discovery.Link.expire_anycast_owed Effect.Places.placesMem s1 now else ok s1) = ok s2 ∧
              PlacesLinkInv s2 ∧ s2.now = s1.now := by
            split
            · exact places_expire_anycast_owed_ok_inv_now s1 now h1inv
            · exact ⟨s1, rfl, h1inv, rfl⟩
          rw [hs2, Std.bind_ok]
          cases read.header with
          | RouterSolicitation => exact ⟨true, s2, rfl, h2inv, h2now.trans h1now⟩
          | RouterAdvertisement _ _ _ _ _ _ =>
            dsimp only
            have hra : discovery.Link.router_advertised Effect.Places.placesMem s2 now env read = ok s2 := by
              unfold discovery.Link.router_advertised
              rw [Effect.Interface.places_is_router, Std.bind_ok]; simp only [↓reduceIte]
            exact ⟨true, s2, by rw [hra, Std.bind_ok], h2inv, h2now.trans h1now⟩
          | Redirect target dst =>
            dsimp only
            have hred : discovery.Link.redirected Effect.Places.placesMem s2 now target dst read.tlla = ok s2 := by
              unfold discovery.Link.redirected
              rw [Effect.Interface.places_is_router, Std.bind_ok]; simp only [↓reduceIte]
            exact ⟨true, s2, by rw [hred, Std.bind_ok], h2inv, h2now.trans h1now⟩
          | NeighborSolicitation target =>
            dsimp only
            obtain ⟨s3, hs3, h3inv, h3now⟩ : ∃ s3,
                discovery.Link.solicited Effect.Places.placesMem s2 now env target read = ok s3 ∧
                PlacesLinkInv s3 ∧ s3.now = s2.now := by
              unfold discovery.Link.solicited
              obtain ⟨at_, hat, hatle⟩ := places_own_place_ok s2.nd target h2inv.own_len_le
              rw [hat, Std.bind_ok]
              by_cases he : at_ = s2.nd.own_len
              · exact ⟨s2, by simp [he], h2inv, rfl⟩
              · have hatlt : at_.val < 8 := by
                  have hne : at_.val ≠ s2.nd.own_len.val := fun h => he (UScalar.eq_of_val_eq h)
                  have := h2inv.own_len_le; omega
                have h8o : s2.nd.own.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, s2.nd.own.property]
                obtain ⟨own, hown, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s2.nd.own.to_slice at_ (by omega))
                simp only [he, ↓reduceIte, LinkLayerState.array_as_ref_eq, hown, Std.bind_ok]
                cases own.state with
                | Duplicate =>
                  exact ⟨s2, by simp only [Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte], h2inv, rfl⟩
                | Tentative =>
                  simp only [Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte]
                  obtain ⟨vd, hvd, _⟩ := LinkStationSend.ok_of_spec
                    (LinkNdHostRfc.dad_on_ns_rfc env.source read.nonce own.nonce own.dad)
                  rw [hvd, Std.bind_ok]
                  cases vd with
                  | Pending | Unique =>
                    exact ⟨s2, by simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte], h2inv, rfl⟩
                  | Duplicate =>
                    simp only [Std.bind_ok, ↓reduceIte]
                    exact places_found_duplicate_ok_inv_now s2 at_ hatlt h2inv
                | Assigned =>
                  simp only [Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
                  obtain ⟨b2, s2a, hadm, h2ainv, h2anow⟩ : ∃ b2 s2a,
                      discovery.Link.admit_solicited Effect.Places.placesMem s2 now = ok (b2, s2a) ∧
                      PlacesLinkInv s2a ∧ s2a.now = s2.now := by
                    unfold discovery.Link.admit_solicited
                    simp only [LinkLayerState.array_as_ref_eq, Std.bind_ok]
                    split
                    · obtain ⟨s2a, hp, h2ai, h2an⟩ := places_prune_owed_ok_inv_now s2 now h2inv
                      exact ⟨_, s2a, by rw [hp, Std.bind_ok], h2ai, h2an⟩
                    · exact ⟨_, s2, by rw [Std.bind_ok], h2inv, rfl⟩
                  rw [hadm, Std.bind_ok]; simp only [Std.uncurry_apply_pair]
                  cases b2 with
                  | false => exact ⟨s2a, rfl, h2ainv, h2anow⟩
                  | true =>
                    simp only [↓reduceIte]
                    obtain ⟨eo, heo⟩ := places_nd_entry_ok s2a env.source
                    obtain ⟨af1, haf1⟩ := hns_learn env.source read.slla eo
                    obtain ⟨s2b, happ, h2binv, h2bnow⟩ := places_apply6_ok_inv_now s2a now env.source af1 nd.NO_ACTIONS .No h2ainv
                    obtain ⟨rep, hrep, _⟩ := LinkStationSend.ok_of_spec
                      (LinkNdHostRfc.na_reply_rfc true s2b.address env.source env.destination target own.anycast false true)
                    have hrl : ∃ o1, discovery.Link.reply_link Effect.Places.placesMem s2b rep.destination read.slla = ok o1 := by
                      unfold discovery.Link.reply_link
                      by_cases ha : rep.destination = nd.ALL_NODES
                      · obtain ⟨a, ha_ok, _⟩ := LinkLayerNdWire.group_link_spec nd.ALL_NODES
                        exact ⟨some a, by simp [ha, ha_ok]⟩
                      · simp only [ha, ↓reduceIte]
                        cases read.slla with
                        | some l => exact ⟨some l, rfl⟩
                        | none => exact places_nd_resolved_ok s2b.nd rep.destination
                    obtain ⟨o1, ho1⟩ := hrl
                    simp only [heo, haf1, happ,
                      memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32.IS_ROUTER,
                      hrep, ho1, Std.bind_ok]
                    cases o1 with
                    | none => exact ⟨s2b, rfl, h2binv, h2bnow.trans h2anow⟩
                    | some toM =>
                      dsimp only
                      set opt : ndwire.LinkOption := if core.option.Option.is_some rep.tlla then .Target else .Nothing
                      have hopt : (if core.option.Option.is_some rep.tlla then ok ndwire.LinkOption.Target else ok ndwire.LinkOption.Nothing) = ok opt := by
                        dsimp only [opt]; split <;> rfl
                      rw [hopt, Std.bind_ok]
                      cases own.anycast with
                      | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte]
                        let out : ndwire.NdOut :=
                          { header := .NeighborAdvertisement rep.router rep.solicited rep.overrides target,
                            source := target, destination := rep.destination, «to» := toM,
                            option := opt, anycast_at := .Never }
                        obtain ⟨_, s3, howe, h3inv, h3now⟩ := places_owe_nd_ok_inv_now s2b out h2binv
                        dsimp only [out] at howe
                        exact ⟨s3, by simp only [howe, Std.bind_ok, Std.uncurry_apply_pair],
                          h3inv, h3now.trans (h2bnow.trans h2anow)⟩
                      | true =>
                        simp only [↓reduceIte]
                        let out : ndwire.NdOut :=
                          { header := .NeighborAdvertisement rep.router rep.solicited rep.overrides target,
                            source := target, destination := rep.destination, «to» := toM,
                            option := opt, anycast_at := .At now }
                        obtain ⟨_, s3, howe, h3inv, h3now⟩ := places_owe_nd_ok_inv_now s2b out h2binv
                        dsimp only [out] at howe
                        exact ⟨s3, by simp only [howe, Std.bind_ok, Std.uncurry_apply_pair],
                          h3inv, h3now.trans (h2bnow.trans h2anow)⟩
            exact ⟨true, s3, by rw [hs3, Std.bind_ok], h3inv, h3now.trans (h2now.trans h1now)⟩
          | NeighborAdvertisement r so ov target =>
            dsimp only
            obtain ⟨s3, hs3, h3inv, h3now⟩ : ∃ s3,
                discovery.Link.advertised Effect.Places.placesMem s2 now target (r, so, ov) read.tlla = ok s3 ∧
                PlacesLinkInv s3 ∧ s3.now = s2.now := by
              unfold discovery.Link.advertised
              obtain ⟨at_, hat, hatle⟩ := places_own_place_ok s2.nd target h2inv.own_len_le
              rw [hat, Std.bind_ok]
              have hna_branch : ∃ s3, (do
                  let before ← nd.Nd.entry Effect.Places.placesMem s2.nd target
                  let (after1, actions) ← nd.na_update r so ov read.tlla before
                  let confirmed ← if so then ok discovery.Confirmed.Yes else ok discovery.Confirmed.No
                  discovery.Link.apply6 Effect.Places.placesMem s2 now target after1 actions confirmed) = ok s3 ∧
                  PlacesLinkInv s3 ∧ s3.now = s2.now := by
                obtain ⟨bef, hbef⟩ := places_nd_entry_ok s2 target
                obtain ⟨⟨af1, acts⟩, hup⟩ := hna_upd r so ov read.tlla bef
                set cf : discovery.Confirmed := if so then .Yes else .No
                have hcf : (if so then ok discovery.Confirmed.Yes else ok discovery.Confirmed.No) = ok cf := by
                  dsimp only [cf]; split <;> rfl
                obtain ⟨s3, happ, h3i, h3n⟩ := places_apply6_ok_inv_now s2 now target af1 acts cf h2inv
                exact ⟨s3, by simp only [hbef, hup, hcf, happ, Std.bind_ok, Std.uncurry_apply_pair], h3i, h3n⟩
              by_cases hlt_own : at_ < s2.nd.own_len
              · have hatlt : at_.val < 8 := by have := h2inv.own_len_le; scalar_tac
                have h8o : s2.nd.own.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, s2.nd.own.property]
                obtain ⟨o, ho, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s2.nd.own.to_slice at_ (by omega))
                simp only [hlt_own, ↓reduceIte, LinkLayerState.array_as_ref_eq, ho, Std.bind_ok]
                cases o.state with
                | Tentative =>
                  simp only [Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte]
                  exact places_found_duplicate_ok_inv_now s2 at_ hatlt h2inv
                | Assigned =>
                  exact ⟨s2, by simp only [Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte], h2inv, rfl⟩
                | Duplicate =>
                  simp only [Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
                  exact hna_branch
              · simp only [hlt_own, ↓reduceIte]; exact hna_branch
            exact ⟨true, s3, by rw [hs3, Std.bind_ok], h3inv, h3now.trans (h2now.trans h1now)⟩

end RouterProofs.Top
