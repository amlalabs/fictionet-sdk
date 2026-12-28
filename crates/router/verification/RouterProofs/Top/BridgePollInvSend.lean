import RouterProofs.Top.BridgePollInvSteps

/-! # `PollInv` totality for `send_from`, `send_waiting`, and `go`

Proves `PollInv`-preserving totality for `send_from_loop`, `send_from`,
and `send_waiting` over `PollPlacesContract`. -/

open Aeneas Aeneas.Std Result Counted fictionet_router fictionet_router.interface RouterAccept

open RouterProofs.Effect.Places (placesMem)

open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Top

private theorem send_usize_max_ge_65600 : 65600 ≤ Usize.max := by scalar_tac

private theorem send_ordUsize_max_ge (a b : Usize) :
    a.val ≤ (core.cmp.impls.OrdUsize.max a b).val ∧ b.val ≤ (core.cmp.impls.OrdUsize.max a b).val := by
  simp only [core.cmp.impls.OrdUsize.max]
  split <;> constructor <;> scalar_tac

private theorem send_slice_index_mut_range_ok (x : Slice U8) (a b : Usize)
    (h1 : a.val ≤ b.val) (h2 : b.val ≤ x.length) :
    ∃ sub bk, core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) x
      { start := a, «end» := b } = ok (sub, bk) ∧
    sub.length = b.val - a.val ∧ ∀ sub' : Slice U8, (bk sub').length = x.length := by
  obtain ⟨⟨sub, bk⟩, hm, _, hl, hbk⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec { start := a, «end» := b } x (by scalar_tac) h2)
  exact ⟨sub, bk, by rw [Slice.index_mut_SliceIndexRangeUsizeSliceInst]; exact hm, hl,
    fun sub' => by rw [hbk sub']; simp only [Slice.length, Slice.setSlice!_val, List.length_setSlice!]⟩

section PollSend

variable {D R Ports Routes Slots : Type} {MTU : Usize}
  (driver : fictionet_stack.device.Device D)
  (portRoom : room.Room Ports (Port (Recorded D)))
  (routeRoom : room.Room Routes RouteBy)
  (slotRoom : room.Room Slots (memory.Slot MTU))
  (portsIn : Ports → List (Port (Recorded D)))
  (routesIn : Routes → List RouteBy)
  (slotsIn : Slots → List (memory.Slot MTU))
  (slots : Slots)
  (rule : rules.Rule R)

theorem send_from_poll_ok {numPorts : Nat} {routes : Routes}
    (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    (hWork : Working driver) (hPlaces : PollPlacesContract)
    {s : router.Router Ports Routes Slots R} (at_ : Usize) (held : memory.Held)
    (hs : PollInv portsIn slotsIn slots numPorts routes s)
    (hat_lt : at_.val < (slotsIn s.queue.slots).length)
    (hat_len : ((slotsIn s.queue.slots)[at_.val]'hat_lt).len.val ≤ MTU.val)
    (hat_valid : WaitingSlotValid { (slotsIn s.queue.slots)[at_.val]'hat_lt with held }) :
    ∃ res after,
      router.Router.send_from portRoom routeRoom slotRoom rule (recording driver) s at_ held = ok (res, after) ∧
      PollInv portsIn slotsIn slots numPorts routes after ∧
      after.is_lent = s.is_lent ∧
      (∀ place, ValidPlace slotsIn s place → ValidPlace slotsIn after place) := by
  have hWr := Recording.working_recording hWork
  obtain ⟨ms, hms, hmsVal⟩ := Table.now_ms_spec portRoom routeRoom s.table
  let InvTQ (t : table.Table Ports Routes) (q : queue.Queue Slots) : Prop :=
    PollInv portsIn slotsIn slots numPorts routes { s with table := t, queue := q } ∧
    t.now = s.table.now ∧
    (∀ place, ValidPlace slotsIn s place → ValidPlace slotsIn { s with table := t, queue := q } place) ∧
    ∃ hlt : at_.val < (slotsIn q.slots).length,
      ((slotsIn q.slots)[at_.val]'hlt).len.val ≤ MTU.val ∧
      ((slotsIn q.slots)[at_.val]'hlt).len = ((slotsIn s.queue.slots)[at_.val]'hat_lt).len ∧
      ((slotsIn q.slots)[at_.val]'hlt).octets = ((slotsIn s.queue.slots)[at_.val]'hat_lt).octets
  have hbaseInv : InvTQ s.table s.queue :=
    ⟨hs, rfl, fun _ h => h, hat_lt, hat_len, rfl, rfl⟩
  have hsent_valid : ∀ (t : table.Table Ports Routes) (q : queue.Queue Slots) (sent : Usize)
      (port : Usize) (nh : fictionet_core.addresses.Address),
      held.hop = .Port port nh →
      InvTQ t q →
      (let sl0 := (slotsIn s.queue.slots)[at_.val]'hat_lt
       (sl0.octets.val[0]!.val / 16 = 4 → (sl0.octets.val[0]!.val % 16) * 4 + sent.val ≤ sl0.len.val) ∧
       (sl0.octets.val[0]!.val / 16 ≠ 4 → sent.val = 0)) →
      ∃ res t' q', router.Router.send_from_loop portRoom routeRoom slotRoom (recording driver)
        t q at_ held.is_asked s.table.now ms port nh sent = ok (res, t', q') ∧ InvTQ t' q' := by
    intro t0 q0 sent0 port nh hhop hinv0 hsent0
    let InvSent (t : table.Table Ports Routes) (q : queue.Queue Slots) (sent : Usize) : Prop :=
      InvTQ t q ∧
      let sl0 := (slotsIn s.queue.slots)[at_.val]'hat_lt
      (sl0.octets.val[0]!.val / 16 = 4 → (sl0.octets.val[0]!.val % 16) * 4 + sent.val ≤ sl0.len.val) ∧
      (sl0.octets.val[0]!.val / 16 ≠ 4 → sent.val = 0)
    have hloop_ind : ∀ (k : Nat) (t : table.Table Ports Routes) (q : queue.Queue Slots) (sent : Usize),
        ((slotsIn s.queue.slots)[at_.val]'hat_lt).len.val - sent.val = k →
        InvSent t q sent →
        ∃ res t' q', router.Router.send_from_loop portRoom routeRoom slotRoom (recording driver)
          t q at_ held.is_asked s.table.now ms port nh sent = ok (res, t', q') ∧ InvTQ t' q' := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro t q sent hk ⟨⟨hsTQ, htnow, hvpKeep, hltq, hlenq, hlenEq, hoctsEq⟩, hv4s, hnon4s⟩
        subst hk
        rw [router.Router.send_from_loop.eq_def]
        have hsl_ok := Queue.slot_spec hSlots q at_ hltq
        set sl := (slotsIn q.slots)[at_.val]'hltq
        obtain ⟨octs, hocts, hoctsVal, hoctsLen⟩ := Effect.Memory.slot_octets_ok sl hlenq
        obtain ⟨o, back, hpm, hnone, hsome⟩ :=
          pollInv_port_mut_update portRoom routeRoom portsIn slotsIn slots hPorts port hsTQ
        dsimp only at hpm
        simp only [hsl_ok, hocts, hpm, Std.bind_ok, Std.uncurry_apply_pair]
        cases o with
        | none =>
          have hnowBack : (back none).now = s.table.now := by
            obtain ⟨_, _, _, _, _, _, _, _, hpm2, _⟩ :=
              Table.port_mut_frame hPorts routeRoom t port (fun sl' => poll_at_mut_frame_ok sl' port)
            obtain ⟨_, hbeq⟩ := Library.ok_pair_inj (hpm.symm.trans hpm2)
            rw [hbeq]; exact htnow
          exact ⟨.Ended .NoAnswer, back none, q, rfl, hnone rfl, hnowBack, hvpKeep, hltq, hlenq, hlenEq, hoctsEq⟩
        | some used =>
          obtain ⟨hmtuU, hlinkU, hextraU, hnowU, hlimU, hupd⟩ := hsome used rfl
          have hnowBack : ∀ u', (back (some u')).now = s.table.now := by
            intro u'
            obtain ⟨_, _, _, _, _, _, _, _, hpm2, _⟩ :=
              Table.port_mut_frame hPorts routeRoom t port (fun sl' => poll_at_mut_frame_ok sl' port)
            obtain ⟨_, hbeq⟩ := Library.ok_pair_inj (hpm.symm.trans hpm2)
            rw [hbeq]; exact htnow
          have hmsEq : ms.val = t.now.micros.val.toNat / 1000 := by rw [htnow, hmsVal]
          have hpos0 : 0 < octs.length := by rw [hoctsLen, hlenEq]; exact hat_valid.len_pos
          have hb0eq : octs.val[0]! = ((slotsIn s.queue.slots)[at_.val]'hat_lt).octets.val[0]! := by
            rw [hoctsVal, ← hoctsEq]
            simp only [List.getElem!_eq_getElem?_getD]
            rw [List.getElem?_take_of_lt (by rw [← hoctsLen]; exact hpos0)]
          have hlen_le_max : octs.length ≤ 65575 := by rw [hoctsLen, hlenEq]; exact hat_valid.len_le_max
          obtain ⟨mtu, hmtu_ok, hmtu_v4⟩ : ∃ mtu, interface.Used.mtu used nh = ok mtu ∧
              (∀ a, nh = .V4 a → mtu = used.link.device_mtu) :=
            ⟨_, Effect.Interface.mtu_ok used nh, fun a ha => by subst ha; rfl⟩
          obtain ⟨piece, hpiece, hpPost⟩ := Cuts.piece_ok octs sent mtu
            hpos0
            (fun hv4 => by
              obtain ⟨hl, hhl, hhlv, _⟩ := Library.ok_of_spec (Effect.Header.ipv4_header_len_spec octs hpos0)
              refine ⟨hl, hhl, ?_⟩
              rw [hhlv, hb0eq, hoctsLen, hlenEq]
              exact hv4s (hb0eq ▸ hv4))
            (fun hne4 => by
              have h0 := hnon4s (hb0eq ▸ hne4); omega)
          obtain ⟨hpHdrV4, hpHdrNon4⟩ := cuts_piece_header_eq octs sent _ piece hpos0 hpiece
          have hpd_le : piece.header.val + piece.data.val ≤ octs.length := by
            have := hpPost.start_eq; have := hpPost.within; omega
          obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.add_spec (x := piece.header) (y := piece.data)
            (by have := send_usize_max_ge_65600; omega))
          let l := LinkEffect.advancedLink used.link ms
          have hadv : fictionet_layer_link.Link.advance placesMem used.link ms = ok l :=
            LinkEffect.advance_eq placesMem used.link ms
          have hlinv1 : PlacesLinkInv l := Effect.Interface.places_advance_inv hlinkU hadv
          have hextra1 : ExtraSettleInv l := places_advance_extra_inv hextraU hadv
          have hlnow1 : l.now.val ≤ t.now.micros.val.toNat / 1000 := by
            have h1 : l.now.val = max (min ms.val (U64.max - 1)) used.link.now.val :=
              LinkEffect.advancedNow_val used.link.now ms
            dsimp only at hnowU; omega
          let frame : fictionet_interface_packets.Frame U32 :=
            { next_hop := nh, bytes := UScalar.cast .U32 i1, tos := 0#u8 }
          obtain ⟨s1, l1, hhdr, hlinv2, hextra2, hlnow2, hnowWrap⟩ :=
            hPlaces.header_wrap_ok l frame hlinv1 hextra1
          dsimp only [frame] at hhdr hnowWrap
          simp only [hmtu_ok, hpiece, hi1, Std.lift, hadv, hhdr, Std.bind_ok, Std.uncurry_apply_pair]
          cases s1 with
          | Now link =>
            obtain ⟨hlen14, hleast64, hwrapFn⟩ := hnowWrap link rfl
            obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec (Usize.add_spec (x := link.len) (y := piece.header)
              (by have := send_usize_max_ge_65600; omega))
            obtain ⟨end_, hend, hendv⟩ := Library.ok_of_spec (Usize.add_spec (x := i3) (y := piece.data)
              (by have := send_usize_max_ge_65600; omega))
            simp only [hi3, hend, Std.bind_ok]
            set len := core.cmp.impls.OrdUsize.max end_ link.least
            obtain ⟨⟨o1, tback⟩, htr⟩ := hWr.transmit used.device s.table.now len
            rw [htr, Std.bind_ok]
            simp only [Std.uncurry_apply_pair]
            have hdef_step : ∀ (d' : Recorded D),
                ∃ res t' q',
                  (do
                    let l2 ← fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred
                      placesMem l1 ms
                    ok (router.Sent.Blocked, back (some { used with device := d', link := l2, wake := core.num.U64.saturating_add ms 1#u64, is_blocked := true }), q)) =
                    ok (res, t', q') ∧ InvTQ t' q' := by
              intro d'
              let l2 := LinkEffect.markDeferred (LinkEffect.advancedLink l1 ms)
              have hdef : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred
                  placesMem l1 ms = ok l2 := LinkEffect.deferred_eq placesMem l1 ms
              have hlinv3 := Effect.Interface.places_deferred_inv hlinv2 hdef
              have hextra3 := places_deferred_extra_inv hextra2 hdef
              have hlnow3 : l2.now.val ≤ t.now.micros.val.toNat / 1000 := by
                have h1 : l2.now.val = max (min ms.val (U64.max - 1)) l1.now.val :=
                  LinkEffect.advancedNow_val l1.now ms
                rw [hlnow2] at h1; omega
              let u1 := { used with device := d', link := l2, wake := core.num.U64.saturating_add ms 1#u64, is_blocked := true }
              exact ⟨.Blocked, back (some u1), q, by simp only [hdef, Std.bind_ok, u1],
                hupd u1 hmtuU hlinv3 hextra3 hlnow3 hlimU, hnowBack u1, hvpKeep, hltq, hlenq, hlenEq, hoctsEq⟩
            cases o1 with
            | none => exact hdef_step (tback none)
            | some out =>
              dsimp only
              by_cases hge : Slice.len out >= len
              · rw [ite_eq_left hge]
                have hlen_max_ge : end_.val ≤ len.val ∧ link.least.val ≤ len.val :=
                  send_ordUsize_max_ge end_ link.least
                have hout_ge : len.val ≤ out.length := by
                  have : len.val ≤ (Slice.len out).val := hge; rw [Slice.len_val] at this; exact this
                have hfbytes : (UScalar.cast .U32 i1).val = i1.val := by
                  simp only [UScalar.cast_val_eq, UScalarTy.numBits]
                  exact Nat.mod_eq_of_lt (by omega)
                obtain ⟨l2, out1, hwrap, hlinv3, hextra3, hout1Len, hlnow3⟩ :=
                  hwrapFn ms out (by omega) (by omega)
                obtain ⟨s2, bk1, hidx1, hs2len, hbk1Len⟩ := send_slice_index_mut_range_ok out1 link.len end_ (by omega) (by omega)
                have hwritePre : Cuts.WritePre 60 octs piece s2 := by
                  have hfrag_v4 : (piece.start.val > piece.header.val ∨ piece.more = true) →
                      octs.val[0]!.val / 16 = 4 := by
                    intro hf
                    rcases hf with hgt | hm
                    · by_contra hne
                      have h0 := hnon4s (hb0eq ▸ hne); have := hpPost.start_eq; omega
                    · exact hpPost.v4_more hm
                  refine
                    { out_len := by omega
                      hdr_le_octets := by omega
                      hdr_le_start := by have := hpPost.start_eq; omega
                      data_in_octets := hpPost.within
                      frag_hdr_ge := fun hf => by
                        have hv4 := hfrag_v4 hf
                        rw [(hpHdrV4 hv4).1, hb0eq]
                        exact (hat_valid.v4_valid (hb0eq ▸ hv4)).1
                      frag_hdr_bound := fun hf => (hpHdrV4 (hfrag_v4 hf)).2
                      frag_octets_ge := fun hf => by
                        have hv4 := hfrag_v4 hf
                        have h20 := (hat_valid.v4_valid (hb0eq ▸ hv4)).1
                        dsimp only at h20
                        have hle := hv4s (hb0eq ▸ hv4)
                        rw [hoctsLen, hlenEq]; omega
                      frag_sent_bound := fun _ => by have := hpPost.start_eq; have := hpPost.within; omega }
                obtain ⟨s3, hwr3, _⟩ := Cuts.write_ok endOfProgress_60 octs piece s2 hwritePre
                obtain ⟨s4, bk2, hidx2, _, _⟩ := send_slice_index_mut_range_ok (bk1 s3) end_ len (by omega) (by rw [hbk1Len s3]; omega)
                obtain ⟨s5, hfill, -⟩ := Library.ok_of_spec (core.slice.Slice.fill.spec core.clone.CloneU8 s4 0#u8
                  (by simp only [liftFun1, core.clone.impls.CloneU8.clone, WP.spec_ok]))
                obtain ⟨d2, hsend1⟩ := hWr.send (tback (some (bk2 s5)))
                have hlnow3' : l2.now.val ≤ t.now.micros.val.toNat / 1000 := by
                  rw [hlnow2] at hlnow3; omega
                let u1 := { used with device := d2, link := l2 }
                have hsNext := hupd u1 hmtuU hlinv3 hextra3 hlnow3' hlimU
                simp only [hwrap, hidx1, hwr3, hidx2, hfill, hsend1, Std.bind_ok, Std.uncurry_apply_pair]
                cases hm : piece.more with
                | false =>
                  exact ⟨.Ended .Forwarded, back (some u1), q, by simp only [Bool.false_eq_true, ↓reduceIte, u1],
                    hsNext, hnowBack u1, hvpKeep, hltq, hlenq, hlenEq, hoctsEq⟩
                | true =>
                  have hv4 := hpPost.v4_more hm
                  have hv4_0 : ((slotsIn s.queue.slots)[at_.val]'hat_lt).octets.val[0]!.val / 16 = 4 := hb0eq ▸ hv4
                  obtain ⟨a4, ha4⟩ := hat_valid.v4_hop_v4 hv4_0 port nh hhop
                  have hmtu68 : 68 ≤ mtu.val := by
                    rw [hmtu_v4 a4 ha4]; exact hlinkU.device_mtu_min
                  have hd8 : 8 ≤ piece.data.val := hpPost.more_pos hm (by have := (hpHdrV4 hv4).2; omega)
                  obtain ⟨sent1, hsent1, hsent1v⟩ := Library.ok_of_spec (Usize.add_spec (x := sent) (y := piece.data)
                    (by have := hpPost.start_eq; have := hpPost.within; have := send_usize_max_ge_65600; omega))
                  obtain ⟨wQ, fQ, hvQ, hfitQ⟩ := hsNext.reach.base.queue_valid
                  obtain ⟨q1, hhs1, hlen1Q, hv1Q⟩ := Queue.valid_has_sent hSlots q s.read_by_net hvQ at_ sent1 hltq
                  obtain ⟨q1S, hhs1S, hslots1S, hfirst1S, hlast1S, hfree1S, hah1S⟩ := Queue.has_sent_spec hSlots q at_ sent1 hltq
                  have hq1_eq : q1 = q1S := Library.ok_inj (hhs1.symm.trans hhs1S)
                  have hltq1 : at_.val < (slotsIn q1.slots).length := by omega
                  have hget_at1 : (slotsIn q1.slots)[at_.val]'hltq1 = { sl with held := { sl.held with sent := sent1 } } := by
                    simp only [hq1_eq, hslots1S]; exact List.getElem_set_self (by rw [List.length_set]; exact hltq)
                  have hfit1Q : LiveSlotsFit slotsIn q1 s.is_lent s.read_by_net wQ :=
                    RouterInv.liveSlotsFit_set_same_len (q' := q1) (v := { sl with held := { sl.held with sent := sent1 } })
                      hltq hfitQ (by rw [hq1_eq]; exact hslots1S) (by rw [hq1_eq]; exact hah1S) rfl (fun _ h => h)
                  have hlenEqV : sl.len.val = ((slotsIn s.queue.slots)[at_.val]'hat_lt).len.val :=
                    congrArg UScalar.val hlenEq
                  have hwval1Q : ∀ w2 f2, Queue.Valid slotsIn q1 s.read_by_net w2 f2 →
                      ∀ i ∈ w2, ∀ (hi : i < (slotsIn q1.slots).length), WaitingSlotValid ((slotsIn q1.slots)[i]'hi) := by
                    intro w2 f2 hv2 i hi hlti
                    have hw2eq : w2 = wQ := poll_chain_det hv2.wait_chain hv1Q.wait_chain
                    subst w2
                    have horig := hsNext.reach.waiting_valid wQ fQ hvQ i hi (by dsimp only; omega)
                    by_cases heq : at_.val = i
                    · subst i
                      rw [hget_at1]
                      exact
                        { len_pos := horig.len_pos
                          len_le_max := horig.len_le_max
                          v4_valid := fun h4 => ⟨(horig.v4_valid h4).1, by
                            dsimp only
                            have hstart := hpPost.start_eq
                            have hwithin := hpPost.within
                            have hhdrEq : piece.header.val = (sl.octets.val[0]!.val % 16) * 4 := by
                              rw [hoctsEq, ← hb0eq]; exact (hpHdrV4 hv4).1
                            omega⟩
                          v4_hop_v4 := horig.v4_hop_v4
                          non4_sent := fun h4 => by rw [hoctsEq] at h4; exact absurd hv4_0 h4 }
                    · have hget : (slotsIn q1.slots)[i]'hlti = (slotsIn q.slots)[i]'(by omega) := by
                        simp only [hq1_eq, hslots1S]
                        exact List.getElem_set_ne heq (by rw [List.length_set]; omega)
                      rw [hget]; exact horig
                  have hvp1 : ∀ place, ValidPlace slotsIn s place →
                      ValidPlace slotsIn { s with table := back (some u1), queue := q1 } place := by
                    intro place hvp
                    obtain ⟨wP, fP, wP', hvP, hpinP⟩ := hvpKeep place hvp
                    have hsameW : wP = wQ := poll_chain_det hvP.wait_chain hvQ.wait_chain
                    subst wP
                    refine ⟨wQ, fQ, wP', hv1Q, ?_⟩
                    cases hpinP with
                    | head hbef =>
                      dsimp only at hbef
                      exact Queue.PlaceIn.head (by dsimp only; omega)
                    | after hbef hlink =>
                      dsimp only at hbef hlink
                      refine Queue.PlaceIn.after (by dsimp only; omega) ?_
                      by_cases heq : at_.val = place.before.val
                      · have hget : (slotsIn q1.slots)[place.before.val]'(by omega) =
                            { sl with held := { sl.held with sent := sent1 } } := by
                          simpa only [heq] using hget_at1
                        rw [hget]; dsimp only
                        simp only [sl, heq]; exact hlink
                      · have hget : (slotsIn q1.slots)[place.before.val]'(by omega) =
                            (slotsIn q.slots)[place.before.val]'hbef := by
                          simp only [hq1_eq, hslots1S]
                          exact List.getElem_set_ne heq (by rw [List.length_set]; exact hbef)
                        rw [hget]; exact hlink
                  have hsNext1 : PollInv portsIn slotsIn slots numPorts routes
                      { s with table := back (some u1), queue := q1 } :=
                    { reach :=
                      { base :=
                        { slots_len := hlen1Q.trans hsNext.reach.base.slots_len
                          ports_inv := hsNext.reach.base.ports_inv
                          queue_valid := ⟨wQ, fQ, hv1Q, hfit1Q⟩ }
                        waiting_valid := hwval1Q
                        link_now_le := hsNext.reach.link_now_le
                        host_limit_le := hsNext.reach.host_limit_le
                        port_limit_le := hsNext.reach.port_limit_le
                        extra_link := hsNext.reach.extra_link }
                      ports_len := hsNext.ports_len
                      routes_eq := hsNext.routes_eq }
                  have hinv1 : InvSent (back (some u1)) q1 sent1 :=
                    ⟨⟨hsNext1, hnowBack u1, hvp1, hltq1, by rw [hget_at1]; exact hlenq,
                      by rw [hget_at1]; exact hlenEq, by rw [hget_at1]; exact hoctsEq⟩,
                      fun _ => by
                        have hstart := hpPost.start_eq
                        have hwithin := hpPost.within
                        have hhdrEq := (hpHdrV4 hv4).1
                        rw [hb0eq] at hhdrEq
                        omega,
                      fun hne => absurd hv4_0 hne⟩
                  have hdec : ((slotsIn s.queue.slots)[at_.val]'hat_lt).len.val - sent1.val <
                      ((slotsIn s.queue.slots)[at_.val]'hat_lt).len.val - sent.val := by
                    have hstart := hpPost.start_eq; have hwithin := hpPost.within; omega
                  obtain ⟨res, t', q', hih, hinv'⟩ := ih _ hdec (back (some u1)) q1 sent1 rfl hinv1
                  exact ⟨res, t', q', by simp only [↓reduceIte, hsent1, hhs1, Std.bind_ok]; exact hih, hinv'⟩
              · rw [ite_eq_right hge]; exact hdef_step (tback (some out))
          | Later =>
            obtain ⟨l2, hl2, hlinv3, hextra3, hlnow3⟩ : ∃ l2,
                (if held.is_asked then ok l1 else
                  fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
                    placesMem l1 ms { next_hop := nh, bytes := UScalar.cast .U32 i1, tos := 0#u8 }) = ok l2 ∧
                  PlacesLinkInv l2 ∧ ExtraSettleInv l2 ∧
                  l2.now.val ≤ t.now.micros.val.toNat / 1000 := by
              cases _hia : held.is_asked with
              | true => exact ⟨l1, by simp only [↓reduceIte], hlinv2, hextra2, by rw [hlnow2]; exact hlnow1⟩
              | false =>
                obtain ⟨l2, hw, hli, hex, hln⟩ := hPlaces.want_ok l1 ms frame hlinv2 hextra2
                dsimp only [frame] at hw
                exact ⟨l2, by simp only [Bool.false_eq_true, ↓reduceIte, hw], hli, hex, by rw [hlnow2] at hln; omega⟩
            obtain ⟨b1, hres⟩ := hPlaces.resolving_ok l2 nh hlinv3
            let u1 := { used with link := l2 }
            have hsNext := hupd u1 hmtuU hlinv3 hextra3 hlnow3 hlimU
            simp only [hl2, hres, Std.bind_ok]
            cases b1 with
            | false =>
              exact ⟨.Ended .Full, back (some u1), q, by simp only [Bool.false_eq_true, ↓reduceIte, u1],
                hsNext, hnowBack u1, hvpKeep, hltq, hlenq, hlenEq, hoctsEq⟩
            | true =>
              obtain ⟨wQ, fQ, hvQ, hfitQ⟩ := hsNext.reach.base.queue_valid
              obtain ⟨q1, hia1, hlen1Q, hv1Q⟩ := Queue.valid_is_asked hSlots q s.read_by_net hvQ at_ hltq
              obtain ⟨q1S, hia1S, hslots1S, _, _, _, hah1S⟩ := Queue.is_asked_spec hSlots q at_ hltq
              have hq1_eq : q1 = q1S := Library.ok_inj (hia1.symm.trans hia1S)
              have hltq1 : at_.val < (slotsIn q1.slots).length := by omega
              have hget_at1 : (slotsIn q1.slots)[at_.val]'hltq1 = { sl with held := { sl.held with is_asked := true } } := by
                simp only [hq1_eq, hslots1S]; exact List.getElem_set_self (by rw [List.length_set]; exact hltq)
              have hfit1Q : LiveSlotsFit slotsIn q1 s.is_lent s.read_by_net wQ :=
                RouterInv.liveSlotsFit_set_same_len (q' := q1) (v := { sl with held := { sl.held with is_asked := true } })
                  hltq hfitQ (by rw [hq1_eq]; exact hslots1S) (by rw [hq1_eq]; exact hah1S) rfl (fun _ h => h)
              have hwval1Q : ∀ w2 f2, Queue.Valid slotsIn q1 s.read_by_net w2 f2 →
                  ∀ i ∈ w2, ∀ (hi : i < (slotsIn q1.slots).length), WaitingSlotValid ((slotsIn q1.slots)[i]'hi) := by
                intro w2 f2 hv2 i hi hlti
                have hw2eq : w2 = wQ := poll_chain_det hv2.wait_chain hv1Q.wait_chain
                subst w2
                have horig := hsNext.reach.waiting_valid wQ fQ hvQ i hi (by dsimp only; omega)
                by_cases heq : at_.val = i
                · subst i; rw [hget_at1]
                  exact
                    { len_pos := horig.len_pos
                      len_le_max := horig.len_le_max
                      v4_valid := horig.v4_valid
                      v4_hop_v4 := horig.v4_hop_v4
                      non4_sent := horig.non4_sent }
                · have hget : (slotsIn q1.slots)[i]'hlti = (slotsIn q.slots)[i]'(by omega) := by
                    simp only [hq1_eq, hslots1S]
                    exact List.getElem_set_ne heq (by rw [List.length_set]; omega)
                  rw [hget]; exact horig
              have hvp1 : ∀ place, ValidPlace slotsIn s place →
                  ValidPlace slotsIn { s with table := back (some u1), queue := q1 } place := by
                intro place hvp
                obtain ⟨wP, fP, wP', hvP, hpinP⟩ := hvpKeep place hvp
                have hsameW : wP = wQ := poll_chain_det hvP.wait_chain hvQ.wait_chain
                subst wP
                refine ⟨wQ, fQ, wP', hv1Q, ?_⟩
                cases hpinP with
                | head hbef =>
                  dsimp only at hbef
                  exact Queue.PlaceIn.head (by dsimp only; omega)
                | after hbef hlink =>
                  dsimp only at hbef hlink
                  refine Queue.PlaceIn.after (by dsimp only; omega) ?_
                  by_cases heq : at_.val = place.before.val
                  · have hget : (slotsIn q1.slots)[place.before.val]'(by omega) =
                        { sl with held := { sl.held with is_asked := true } } := by
                      simpa only [heq] using hget_at1
                    rw [hget]; dsimp only
                    simp only [sl, heq]; exact hlink
                  · have hget : (slotsIn q1.slots)[place.before.val]'(by omega) = (slotsIn q.slots)[place.before.val]'hbef := by
                      simp only [hq1_eq, hslots1S]
                      exact List.getElem_set_ne heq (by rw [List.length_set]; exact hbef)
                    rw [hget]; exact hlink
              exact ⟨.Waits, back (some u1), q1, by simp only [↓reduceIte, hia1, Std.bind_ok, u1],
                { reach :=
                  { base :=
                    { slots_len := hlen1Q.trans hsNext.reach.base.slots_len
                      ports_inv := hsNext.reach.base.ports_inv
                      queue_valid := ⟨wQ, fQ, hv1Q, hfit1Q⟩ }
                    waiting_valid := hwval1Q
                    link_now_le := hsNext.reach.link_now_le
                    host_limit_le := hsNext.reach.host_limit_le
                    port_limit_le := hsNext.reach.port_limit_le
                    extra_link := hsNext.reach.extra_link }
                  ports_len := hsNext.ports_len
                  routes_eq := hsNext.routes_eq },
                hnowBack u1, hvp1, hltq1, by rw [hget_at1]; exact hlenq,
                by rw [hget_at1]; exact hlenEq, by rw [hget_at1]; exact hoctsEq⟩
          | Never _ =>
            obtain ⟨b1, hrf⟩ := hPlaces.resolution_failed_ok l1 nh hlinv2
            simp only [hrf, Std.bind_ok]
            cases b1 with
            | false =>
              let u1 := { used with link := l1 }
              exact ⟨.Ended .NoAnswer, back (some u1), q, by simp only [Bool.false_eq_true, ↓reduceIte, u1],
                hupd u1 hmtuU hlinv2 hextra2 (by rw [hlnow2]; exact hlnow1) hlimU, hnowBack u1, hvpKeep, hltq, hlenq, hlenEq, hoctsEq⟩
            | true =>
              let u1 := { used with link := l1, wake := core.num.U64.saturating_add ms 1#u64 }
              exact ⟨.Waits, back (some u1), q, by simp only [↓reduceIte, u1],
                hupd u1 hmtuU hlinv2 hextra2 (by rw [hlnow2]; exact hlnow1) hlimU, hnowBack u1, hvpKeep, hltq, hlenq, hlenEq, hoctsEq⟩
    exact hloop_ind _ t0 q0 sent0 rfl ⟨hinv0, hsent0⟩
  unfold router.Router.send_from
  rw [hms, Std.bind_ok]
  cases hhop : held.hop with
  | Host => exact ⟨.Ended .NoAnswer, s, rfl, hs, rfl, fun _ h => h⟩
  | Port port nh =>
    obtain ⟨res, t', q', hloop, hs', _, hvp', _⟩ :=
      hsent_valid s.table s.queue held.sent port nh hhop hbaseInv
        ⟨fun h4 => (hat_valid.v4_valid h4).2, fun hne4 => hat_valid.non4_sent hne4⟩
    exact ⟨res, { s with table := t', queue := q' },
      by simp only [hloop, Std.bind_ok, Std.uncurry_apply_pair], hs', rfl, hvp'⟩

theorem send_waiting_poll_ok {numPorts : Nat} {routes : Routes}
    (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    (hWork : Working driver) (hPlaces : PollPlacesContract)
    {s : router.Router Ports Routes Slots R} (port : Usize)
    (hs : PollInv portsIn slotsIn slots numPorts routes s) :
    ∃ after, router.Router.send_waiting portRoom routeRoom slotRoom rule (recording driver) s port = ok after ∧
      PollInv portsIn slotsIn slots numPorts routes after ∧ after.is_lent = s.is_lent := by
  obtain ⟨sl0, _, _, _, hlen0⟩ := Room.all_spec hSlots slots
  let hc := pollQueueStepContract driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
    hPorts hSlots (numPorts := numPorts) (routes := routes) hlen0
  let InvL (x : router.Router Ports Routes Slots R) : Prop :=
    PollInv portsIn slotsIn slots numPorts routes x ∧ x.is_lent = s.is_lent
  have hcL : Effect.Router.QueueStepContract portRoom routeRoom slotRoom rule (recording driver)
      InvL (ValidPlace slotsIn) (Slice.len sl0) :=
    { len := fun x hx => hc.len x hx.1
      first := fun x hx => hc.first x hx.1
      slot := fun x pl hx hv => hc.slot x pl hx.1 hv
      after := fun x pl hx hv => hc.after x pl hx.1 hv
      drop_for := fun x pl e hx hv => by
        obtain ⟨nxt, x', hdf, hx', hvn⟩ := hc.drop_for x pl e hx.1 hv
        have hl : x'.is_lent = x.is_lent := by
          unfold router.Router.drop_for router.Router.drop_packet at hdf
          obtain ⟨_, _, h1⟩ := Library.bind_ok_inv hdf
          obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
          obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2
          obtain ⟨_, _, h4⟩ := Library.bind_ok_inv h3
          obtain ⟨⟨_, _⟩, _, h5⟩ := Library.bind_ok_inv h4
          simp only [Std.uncurry_apply_pair] at h5
          obtain ⟨_, _, h6⟩ := Library.bind_ok_inv h5
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h6); rfl
        exact ⟨nxt, x', hdf, ⟨hx', hl.trans hx.2⟩, hvn⟩ }
  obtain ⟨o, back, hpm, hnone, hsome⟩ :=
    pollInv_port_mut_update portRoom routeRoom portsIn slotsIn slots hPorts port hs
  have ht : ∃ t,
      (match o with
        | none => ok (back none)
        | some used => ok (back (some { used with wake := core.num.U64.MAX, is_blocked := false }))) = ok t ∧
      InvL { s with table := t } := by
    cases o with
    | none => exact ⟨back none, rfl, hnone rfl, rfl⟩
    | some used =>
      obtain ⟨hm, hl, hex, hn, hli, hupd⟩ := hsome used rfl
      exact ⟨back (some { used with wake := core.num.U64.MAX, is_blocked := false }), rfl,
        hupd { used with wake := core.num.U64.MAX, is_blocked := false } hm hl hex hn hli, rfl⟩
  obtain ⟨t, htEq, hinv1⟩ := ht
  obtain ⟨first, hfirst, hfv⟩ := hcL.first { s with table := t } hinv1
  dsimp only at hfirst
  have hloop : ∀ (k : Nat) (next : Option queue.Place) (x : router.Router Ports Routes Slots R) (steps : Usize),
      (Slice.len sl0).val - steps.val = k → InvL x → (∀ p, next = some p → ValidPlace slotsIn x p) →
      ∃ after, router.Router.send_waiting_loop portRoom routeRoom slotRoom rule (recording driver)
        next x port steps = ok after ∧ InvL after := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro next x steps hk hx hnext
      subst hk
      rw [router.Router.send_waiting_loop.eq_def]
      cases next with
      | none => exact ⟨x, rfl, hx⟩
      | some place =>
        dsimp only
        rw [hcL.len x hx, Std.bind_ok]
        by_cases hlt : steps < Slice.len sl0
        · rw [ite_eq_left hlt]
          have hvp := hnext place rfl
          obtain ⟨steps1, hsteps1, hsteps1v⟩ := Loop.loopIndex_next steps (Slice.len sl0) hlt
          have hdec : (Slice.len sl0).val - steps1.val < (Slice.len sl0).val - steps.val := by
            have hltv : steps.val < (Slice.len sl0).val := hlt; omega
          obtain ⟨w, f, _, hv, hpin⟩ := hnext place rfl
          have hmem := poll_placeIn_at_mem hpin
          have hat_lt := Queue.chain_lt hv.wait_chain _ hmem
          have hsl := Queue.slot_spec hSlots x.queue place.at hat_lt
          set slx := (slotsIn x.queue.slots)[place.at.val]'hat_lt
          obtain ⟨b, hb⟩ : ∃ b, router.leaves_by slx.held.hop port = ok b := ⟨_, Effect.Router.leaves_by_ok _ _⟩
          rw [hsteps1, Std.bind_ok, hsl, Std.bind_ok, hb, Std.bind_ok]
          cases b with
          | false =>
            obtain ⟨next1, hafter, hnext1⟩ := hcL.after x place hx hvp
            obtain ⟨after, hih, hafterInv⟩ :=
              ih ((Slice.len sl0).val - steps1.val) hdec next1 x steps1 rfl hx hnext1
            exact ⟨after, by simp only [Bool.false_eq_true, ↓reduceIte, hafter, Std.bind_ok, hih], hafterInv⟩
          | true =>
            obtain ⟨w0, f0, hv0, hfit0⟩ := hx.1.reach.base.queue_valid
            have hweq : w = w0 := poll_chain_det hv.wait_chain hv0.wait_chain
            have hlen_at : slx.len.val ≤ MTU.val := hfit0.waiting_fit place.at.val (hweq ▸ hmem) hat_lt
            have hwv_at : WaitingSlotValid slx := hx.1.reach.waiting_valid w f hv place.at.val hmem hat_lt
            obtain ⟨res, x1, hsf, hx1, hl1, hvp1⟩ := send_from_poll_ok driver portRoom routeRoom slotRoom
              portsIn slotsIn slots rule hPorts hSlots hWork hPlaces place.at slx.held hx.1 hat_lt hlen_at hwv_at
            have hx1L : InvL x1 := ⟨hx1, hl1.trans hx.2⟩
            cases res with
            | Ended end_ =>
              obtain ⟨next1, x2, hdf, hx2, hnext2⟩ := hcL.drop_for x1 place end_ hx1L (hvp1 place hvp)
              obtain ⟨after, hih, hafterInv⟩ :=
                ih ((Slice.len sl0).val - steps1.val) hdec next1 x2 steps1 rfl hx2 hnext2
              exact ⟨after, by simp only [↓reduceIte, hsf, hdf, Std.bind_ok, Std.uncurry_apply_pair, hih], hafterInv⟩
            | Waits =>
              obtain ⟨next1, hafter, hnext1⟩ := hcL.after x1 place hx1L (hvp1 place hvp)
              obtain ⟨after, hih, hafterInv⟩ :=
                ih ((Slice.len sl0).val - steps1.val) hdec next1 x1 steps1 rfl hx1L hnext1
              exact ⟨after, by simp only [↓reduceIte, hsf, hafter, Std.bind_ok, Std.uncurry_apply_pair, hih], hafterInv⟩
            | Blocked => exact ⟨x1, by simp only [↓reduceIte, hsf, Std.bind_ok, Std.uncurry_apply_pair], hx1L⟩
        · rw [ite_eq_right hlt]; exact ⟨x, rfl, hx⟩
  obtain ⟨after, hloopEq, hafter, hlent⟩ := hloop _ first { s with table := t } 0#usize rfl hinv1 hfv
  refine ⟨after, ?_, hafter, hlent⟩
  unfold router.Router.send_waiting
  rw [hpm, Std.bind_ok]
  simp only [Std.uncurry_apply_pair]
  cases o with
  | none =>
    obtain rfl := Library.ok_inj htEq
    simp only [Std.bind_ok, hfirst, hloopEq]
  | some used =>
    obtain rfl := Library.ok_inj htEq
    simp only [Std.bind_ok, hfirst, hloopEq]

end PollSend

end RouterProofs.Top
