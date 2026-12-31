import RouterProofs.Top.BridgePollInvSend

/-! # `PollInv` totality for `go` and `go_a_hop`

Proves `PollInv`-preserving totality for `router.Router.go` and
`router.Router.go_a_hop`. -/

open Aeneas Aeneas.Std Result Counted fictionet_router fictionet_router.interface RouterAccept

set_option autoImplicit false

namespace RouterProofs.Top

private theorem pass_slice_index_lt {T : Type _} (p : Slice T) (i : Usize) (x : T)
    (h : p.index_usize i = ok x) : i.val < p.val.length := by
  have hget : p.val[i.val]? = some x := by
    simp only [Slice.index_usize] at h
    split at h <;> simp_all
  exact (List.getElem?_eq_some_iff.mp hget).1

private theorem range_mut_byte0 (x sub sub' : Slice U8) (bk : Slice U8 → Slice U8)
    (start end_ : Usize) (hpos : 0 < start.val)
    (hm : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) x
      { start, «end» := end_ } = ok (sub, bk)) :
    (bk sub').val[0]! = x.val[0]! := by
  simp only [core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice.index_mut] at hm
  split at hm
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hm)
    simp only [Slice.from_val, List.getElem!_eq_getElem?_getD,
      List.setSlice!_getElem?_prefix x.val sub'.val start.val 0 hpos]
  · simp at hm

section PollPass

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

/-! ## 1. `go` and `go_a_hop` -/

theorem go_poll_ok {numPorts : Nat} {routes : Routes}
    (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    (hWork : Working driver) (hPlaces : PollPlacesContract)
    {s : router.Router Ports Routes Slots R} (held : memory.Held) (atOnce : Bool)
    (hs : PollInv portsIn slotsIn slots numPorts routes s) (hlent : s.is_lent = false)
    (hat_valid : ∀ sl, queue.Queue.impl.at_hand slotRoom s.queue = ok sl →
      sl.len.val ≤ MTU.val ∧ WaitingSlotValid { sl with held }) :
    ∃ after, router.Router.go portRoom routeRoom slotRoom rule (recording driver) s held atOnce = ok after ∧
      PollInv portsIn slotsIn slots numPorts routes after ∧ after.is_lent = false := by
  obtain ⟨sl, qback, hqmut, _, hqspec⟩ := pollInv_at_hand_mut slotRoom portsIn slotsIn slots hSlots hs
  obtain ⟨w0, _, hv0, _⟩ := hs.reach.base.queue_valid
  have hhand0 : queue.Queue.impl.at_hand slotRoom s.queue = ok sl := by
    have h1 := Queue.at_hand_spec hSlots s.queue hv0.at_hand_lt
    have h2 := Queue.at_hand_mut_spec hSlots s.queue hv0.at_hand_lt
    obtain ⟨_, hmut2, _⟩ := h2
    obtain ⟨hslEq, _⟩ := Library.ok_pair_inj (hqmut.symm.trans hmut2)
    rw [hslEq]; exact h1
  obtain ⟨hlen_sl, hwv_sl⟩ := hat_valid sl hhand0
  obtain ⟨hslots0, hah0, hathand0, hs0⟩ := hqspec { sl with held } (fun hc => by rw [hlent] at hc; cases hc)
  have hat_valid0 : ∀ sl', queue.Queue.impl.at_hand slotRoom (qback { sl with held }) = ok sl' →
      sl'.len.val ≤ MTU.val ∧ WaitingSlotValid sl' := by
    intro sl' hsl'; obtain rfl := Library.ok_inj (hathand0.symm.trans hsl'); exact ⟨hlen_sl, hwv_sl⟩
  unfold router.Router.go
  rw [hqmut, Std.bind_ok]
  simp only [Std.uncurry_apply_pair]
  cases hhop : held.hop with
  | Host =>
    exact enter_poll_ok driver portRoom routeRoom slotRoom portsIn slotsIn slots rule hPorts hSlots hs0 hlent hat_valid0
  | Port port addr =>
    dsimp only
    obtain ⟨t, ht⟩ := turn_poll_ok driver portRoom routeRoom slotRoom portsIn rule hPorts
      { s with queue := qback { sl with held } } port atOnce
    rw [ht, Std.bind_ok]
    cases t with
    | Now =>
      dsimp only
      obtain ⟨w1, _, hv1, _⟩ := hs0.reach.base.queue_valid
      have hget0 : (slotsIn (qback { sl with held }).slots)[(qback { sl with held }).at_hand.val]'hv1.at_hand_lt =
          { sl with held } := by
        have h1 := Queue.at_hand_spec hSlots (qback { sl with held }) hv1.at_hand_lt
        exact Library.ok_inj (h1.symm.trans hathand0)
      obtain ⟨res, s1, hsf, hs1, hl1, _, _, _⟩ := send_from_poll_ok driver portRoom routeRoom slotRoom
        portsIn slotsIn slots rule hPorts hSlots hWork hPlaces (qback { sl with held }).at_hand held false hs0
        hv1.at_hand_lt (by rw [hget0]; exact hlen_sl) (by rw [hget0]; exact hwv_sl)
      rw [hsf, Std.bind_ok]
      simp only [Std.uncurry_apply_pair]
      have hsf_ah : ∀ (sA sB : router.Router Ports Routes Slots R) (allowF : Bool) (resA : router.Sent),
          (∀ slL, queue.Queue.impl.at_hand slotRoom sA.queue = ok slL →
            slL.len = sl.len ∧ slL.octets = sl.octets ∧ slL.held.hop = held.hop ∧
            (sl.octets.val[0]!.val / 16 = 4 → (sl.octets.val[0]!.val % 16) * 4 + slL.held.sent.val ≤ sl.len.val) ∧
            (sl.octets.val[0]!.val / 16 ≠ 4 → slL.held.sent.val = 0)) →
          router.Router.send_from portRoom routeRoom slotRoom rule (recording driver) sA sA.queue.at_hand held allowF = ok (resA, sB) →
          ∀ sl', queue.Queue.impl.at_hand slotRoom sB.queue = ok sl' →
            sl'.len = sl.len ∧ sl'.octets = sl.octets ∧ sl'.held.hop = held.hop ∧
            (sl.octets.val[0]!.val / 16 = 4 → (sl.octets.val[0]!.val % 16) * 4 + sl'.held.sent.val ≤ sl.len.val) ∧
            (sl.octets.val[0]!.val / 16 ≠ 4 → sl'.held.sent.val = 0) := by
        intro sA sB allowF resA hcurA hsfA sl' hsl'
        have hloop_ah : ∀ (tL : table.Table Ports Routes) (qL : queue.Queue Slots) (sentL : Usize)
              (resL : router.Sent) (tL' : table.Table Ports Routes) (qL' : queue.Queue Slots)
              (nh : fictionet_core.addresses.Address) (ms : U64),
              qL.at_hand = sA.queue.at_hand →
              (∀ slL, queue.Queue.impl.at_hand slotRoom qL = ok slL →
                slL.len = sl.len ∧ slL.octets = sl.octets ∧ slL.held.hop = held.hop ∧
                (sl.octets.val[0]!.val / 16 = 4 → (sl.octets.val[0]!.val % 16) * 4 + slL.held.sent.val ≤ sl.len.val) ∧
                (sl.octets.val[0]!.val / 16 ≠ 4 → slL.held.sent.val = 0)) →
              (sl.octets.val[0]!.val / 16 = 4 → (sl.octets.val[0]!.val % 16) * 4 + sentL.val ≤ sl.len.val) →
              (sl.octets.val[0]!.val / 16 ≠ 4 → sentL.val = 0) →
              router.Router.send_from_loop portRoom routeRoom slotRoom (recording driver)
                tL qL sA.queue.at_hand held.is_asked allowF sA.table.now ms port nh sentL =
                ok (resL, tL', qL') →
              ∀ slL', queue.Queue.impl.at_hand slotRoom qL' = ok slL' →
                slL'.len = sl.len ∧ slL'.octets = sl.octets ∧ slL'.held.hop = held.hop ∧
                (sl.octets.val[0]!.val / 16 = 4 → (sl.octets.val[0]!.val % 16) * 4 + slL'.held.sent.val ≤ sl.len.val) ∧
                (sl.octets.val[0]!.val / 16 ≠ 4 → slL'.held.sent.val = 0) := by
            intro tL qL sentL resL tL' qL' nh ms
            have hmain : ∀ (tA : table.Table Ports Routes) (qA : queue.Queue Slots) (sentA : Usize),
                Counted.OkThen (router.Router.send_from_loop portRoom routeRoom slotRoom (recording driver)
                  tA qA sA.queue.at_hand held.is_asked allowF sA.table.now ms port nh sentA)
                  (fun res =>
                    qA.at_hand = sA.queue.at_hand →
                    (∀ slL, queue.Queue.impl.at_hand slotRoom qA = ok slL →
                      slL.len = sl.len ∧ slL.octets = sl.octets ∧ slL.held.hop = held.hop ∧
                      (sl.octets.val[0]!.val / 16 = 4 → (sl.octets.val[0]!.val % 16) * 4 + slL.held.sent.val ≤ sl.len.val) ∧
                      (sl.octets.val[0]!.val / 16 ≠ 4 → slL.held.sent.val = 0)) →
                    (sl.octets.val[0]!.val / 16 = 4 → (sl.octets.val[0]!.val % 16) * 4 + sentA.val ≤ sl.len.val) →
                    (sl.octets.val[0]!.val / 16 ≠ 4 → sentA.val = 0) →
                    ∀ slL', queue.Queue.impl.at_hand slotRoom res.2.2 = ok slL' →
                      slL'.len = sl.len ∧ slL'.octets = sl.octets ∧ slL'.held.hop = held.hop ∧
                      (sl.octets.val[0]!.val / 16 = 4 → (sl.octets.val[0]!.val % 16) * 4 + slL'.held.sent.val ≤ sl.len.val) ∧
                      (sl.octets.val[0]!.val / 16 ≠ 4 → slL'.held.sent.val = 0)) := by
              apply router.Router.send_from_loop.fixpoint_induct
                (motive := fun f => ∀ (tA : table.Table Ports Routes) (qA : queue.Queue Slots) (sentA : Usize),
                  Counted.OkThen (f tA qA sentA) (fun res =>
                    qA.at_hand = sA.queue.at_hand →
                    (∀ slL, queue.Queue.impl.at_hand slotRoom qA = ok slL →
                      slL.len = sl.len ∧ slL.octets = sl.octets ∧ slL.held.hop = held.hop ∧
                      (sl.octets.val[0]!.val / 16 = 4 → (sl.octets.val[0]!.val % 16) * 4 + slL.held.sent.val ≤ sl.len.val) ∧
                      (sl.octets.val[0]!.val / 16 ≠ 4 → slL.held.sent.val = 0)) →
                    (sl.octets.val[0]!.val / 16 = 4 → (sl.octets.val[0]!.val % 16) * 4 + sentA.val ≤ sl.len.val) →
                    (sl.octets.val[0]!.val / 16 ≠ 4 → sentA.val = 0) →
                    ∀ slL', queue.Queue.impl.at_hand slotRoom res.2.2 = ok slL' →
                      slL'.len = sl.len ∧ slL'.octets = sl.octets ∧ slL'.held.hop = held.hop ∧
                      (sl.octets.val[0]!.val / 16 = 4 → (sl.octets.val[0]!.val % 16) * 4 + slL'.held.sent.val ≤ sl.len.val) ∧
                      (sl.octets.val[0]!.val / 16 ≠ 4 → slL'.held.sent.val = 0)))
              · (iterate 2 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
                apply Counted.okThen_func_admissible
              · intro _ ih tA qA sentA
                rw [Counted.okThen_iff]
                intro res hrun hahA hcur hv4A hnon4A slL' hslL'
                obtain ⟨slA, hslA, h1⟩ := Library.bind_ok_inv hrun
                obtain ⟨octA, hoctA, h2⟩ := Library.bind_ok_inv h1
                obtain ⟨⟨oP, backA⟩, _, h3⟩ := Library.bind_ok_inv h2
                simp only [Std.uncurry_apply_pair] at h3
                cases oP with
                | none => obtain rfl := Library.ok_inj h3; exact hcur slL' hslL'
                | some usedA =>
                  obtain ⟨mtuA, _, h4⟩ := Library.bind_ok_inv h3
                  obtain ⟨pieceA, hpA, h5⟩ := Library.bind_ok_inv h4
                  obtain ⟨_, _, h6⟩ := Library.bind_ok_inv h5
                  obtain ⟨_, _, h7⟩ := Library.bind_ok_inv h6
                  obtain ⟨_, _, h8⟩ := Library.bind_ok_inv h7
                  obtain ⟨⟨s1A, _⟩, _, h9⟩ := Library.bind_ok_inv h8
                  simp only [Std.uncurry_apply_pair] at h9
                  cases s1A with
                  | Now _ =>
                    obtain ⟨_, _, h10⟩ := Library.bind_ok_inv h9
                    obtain ⟨_, _, h11⟩ := Library.bind_ok_inv h10
                    obtain ⟨_, _, h12⟩ := Library.bind_ok_inv h11
                    obtain ⟨⟨o1A, _⟩, _, h13⟩ := Library.bind_ok_inv h12
                    simp only [Std.uncurry_apply_pair] at h13
                    cases o1A with
                    | none =>
                      obtain ⟨_, _, h14⟩ := Library.bind_ok_inv h13
                      obtain ⟨_, _, h15⟩ := Library.bind_ok_inv h14
                      obtain rfl := Library.ok_inj h15; exact hcur slL' hslL'
                    | some _ =>
                      dsimp only at h13; split at h13
                      · obtain ⟨⟨_, _⟩, _, h14⟩ := Library.bind_ok_inv h13
                        simp only [Std.uncurry_apply_pair] at h14
                        obtain ⟨⟨_, _⟩, _, h15⟩ := Library.bind_ok_inv h14
                        simp only [Std.uncurry_apply_pair] at h15
                        obtain ⟨_, _, h16⟩ := Library.bind_ok_inv h15
                        obtain ⟨⟨_, _⟩, _, h17⟩ := Library.bind_ok_inv h16
                        simp only [Std.uncurry_apply_pair] at h17
                        obtain ⟨_, _, h18⟩ := Library.bind_ok_inv h17
                        obtain ⟨_, _, h19⟩ := Library.bind_ok_inv h18
                        cases hmA : pieceA.more with
                        | false =>
                          rw [hmA] at h19; simp only [Bool.false_eq_true, ↓reduceIte] at h19
                          obtain rfl := Library.ok_inj h19; exact hcur slL' hslL'
                        | true =>
                          rw [hmA] at h19; simp only [↓reduceIte] at h19
                          obtain ⟨sent1A, hsent1A, h20⟩ := Library.bind_ok_inv h19
                          obtain ⟨q1A, hhs1A, h21⟩ := Library.bind_ok_inv h20
                          have hltA : qA.at_hand.val < (slotsIn qA.slots).length := by
                            unfold queue.Queue.slot at hslA
                            obtain ⟨slq, hsq, hidx⟩ := Library.bind_ok_inv hslA
                            obtain ⟨slq', hsq', hslq'v, _, _⟩ := Room.all_spec hSlots qA.slots
                            obtain rfl := Library.ok_inj (hsq.symm.trans hsq')
                            rw [hahA, ← hslq'v]
                            exact pass_slice_index_lt slq _ slA hidx
                          have hslA_at : queue.Queue.impl.at_hand slotRoom qA = ok slA := by
                            rw [Queue.at_hand_spec hSlots qA hltA]
                            have h1' := Queue.slot_spec hSlots qA sA.queue.at_hand (hahA ▸ hltA)
                            have h2' := Library.ok_inj (hslA.symm.trans h1')
                            rw [h2']; congr 1; simp [hahA]
                          obtain ⟨hlA, hoA, hhA, _, _⟩ := hcur slA hslA_at
                          obtain ⟨octA', hoctA', hoctA'v, hoctA'l⟩ := Effect.Memory.slot_octets_ok slA (hlA ▸ hlen_sl)
                          obtain rfl := Library.ok_inj (hoctA.symm.trans hoctA')
                          have hposA : 0 < octA.length := by rw [hoctA'l, hlA]; exact hwv_sl.len_pos
                          have hb0A : octA.val[0]! = sl.octets.val[0]! := by
                            rw [hoctA'v, hoA]; simp only [List.getElem!_eq_getElem?_getD]
                            rw [List.getElem?_take_of_lt (by rw [← hoctA'l]; exact hposA)]
                          obtain ⟨pA', hpA', hpPostA⟩ := Cuts.piece_ok octA sentA mtuA hposA
                            (fun h4 => by
                              obtain ⟨hl0, hhl0, hhl0v, _⟩ := Library.ok_of_spec (Effect.Header.ipv4_header_len_spec octA hposA)
                              exact ⟨hl0, hhl0, by rw [hhl0v, hb0A, hoctA'l, hlA]; exact hv4A (hb0A ▸ h4)⟩)
                            (fun h4 => by have := hnon4A (hb0A ▸ h4); omega)
                          obtain rfl := Library.ok_inj (hpA.symm.trans hpA')
                          have hv4A' : sl.octets.val[0]!.val / 16 = 4 := hb0A ▸ hpPostA.v4_more hmA
                          have hsent1v := Library.add_val hsent1A
                          obtain ⟨q1S, hhs1S, hslots1S, _, _, _, hah1S⟩ := Queue.has_sent_spec hSlots qA sA.queue.at_hand sent1A (hahA ▸ hltA)
                          obtain rfl := Library.ok_inj (hhs1S.symm.trans hhs1A)
                          have hlt1A : q1S.at_hand.val < (slotsIn q1S.slots).length := by
                            rw [hah1S, hslots1S, List.length_set]; exact hltA
                          have hget1A : queue.Queue.impl.at_hand slotRoom q1S = ok { slA with held := { slA.held with sent := sent1A } } := by
                            rw [Queue.at_hand_spec hSlots q1S hlt1A]
                            congr 1; simp only [hah1S, hslots1S, hahA]
                            have h1' := Queue.slot_spec hSlots qA sA.queue.at_hand (hahA ▸ hltA)
                            have h2' := Library.ok_inj (hslA.symm.trans h1')
                            rw [List.getElem_set_self (by rw [List.length_set, ← hahA]; exact hltA), ← h2']
                          have hs1b : (sl.octets.val[0]!.val % 16) * 4 + sent1A.val ≤ sl.len.val := by
                            have h1' := ((cuts_piece_header_eq octA sentA mtuA pieceA hposA hpA).1 (hb0A.symm ▸ hv4A')).1
                            have h2' := hpPostA.start_eq; have h3' := hpPostA.within
                            rw [hb0A] at h1'; rw [hoctA'l, hlA] at h3'; omega
                          exact (Counted.okThen_iff _ _).mp (ih _ q1S sent1A) res h21 (hah1S.trans hahA)
                            (fun slX hslX => by
                              obtain rfl := Library.ok_inj (hget1A.symm.trans hslX)
                              exact ⟨hlA, hoA, hhA, fun _ => hs1b, fun hc => absurd hv4A' hc⟩)
                            (fun _ => hs1b) (fun hc => absurd hv4A' hc) slL' hslL'
                      · obtain ⟨_, _, h14⟩ := Library.bind_ok_inv h13
                        obtain ⟨_, _, h15⟩ := Library.bind_ok_inv h14
                        obtain rfl := Library.ok_inj h15; exact hcur slL' hslL'
                  | Later =>
                    have htailA : ∀ l2,
                        (do
                          let b1 ← fictionet_layer_link.Link.resolving Effect.Places.placesMem l2 nh
                          if b1 then
                            let q1 ← queue.Queue.is_asked slotRoom qA sA.queue.at_hand
                            let t1 := backA (some { usedA with link := l2 })
                            ok (router.Sent.Waits, t1, q1)
                          else
                            let t1 := backA (some { usedA with link := l2 })
                            ok (router.Sent.Ended table.End.Full, t1, qA)) = ok res →
                        slL'.len = sl.len ∧ slL'.octets = sl.octets ∧ slL'.held.hop = held.hop ∧
                        (sl.octets.val[0]!.val / 16 = 4 → (sl.octets.val[0]!.val % 16) * 4 + slL'.held.sent.val ≤ sl.len.val) ∧
                        (sl.octets.val[0]!.val / 16 ≠ 4 → slL'.held.sent.val = 0) := fun l2 h10 => by
                      obtain ⟨b1A, _, h11⟩ := Library.bind_ok_inv h10
                      cases b1A with
                      | false => simp only [Bool.false_eq_true, ↓reduceIte] at h11; obtain rfl := Library.ok_inj h11; exact hcur slL' hslL'
                      | true =>
                        simp only [↓reduceIte] at h11
                        obtain ⟨q1A, hia1A, h12⟩ := Library.bind_ok_inv h11
                        obtain rfl := Library.ok_inj h12
                        have hltA : qA.at_hand.val < (slotsIn qA.slots).length := by
                          unfold queue.Queue.slot at hslA
                          obtain ⟨slq, hsq, hidx⟩ := Library.bind_ok_inv hslA
                          obtain ⟨slq', hsq', hslq'v, _, _⟩ := Room.all_spec hSlots qA.slots
                          obtain rfl := Library.ok_inj (hsq.symm.trans hsq')
                          rw [hahA, ← hslq'v]
                          exact pass_slice_index_lt slq _ slA hidx
                        obtain ⟨q1S, hia1S, hslots1S, _, _, _, hah1S⟩ := Queue.is_asked_spec hSlots qA sA.queue.at_hand (hahA ▸ hltA)
                        obtain rfl := Library.ok_inj (hia1S.symm.trans hia1A)
                        have hlt1A : q1S.at_hand.val < (slotsIn q1S.slots).length := by
                          rw [hah1S, hslots1S, List.length_set]; exact hltA
                        have hslA_at : queue.Queue.impl.at_hand slotRoom qA = ok slA := by
                          rw [Queue.at_hand_spec hSlots qA hltA]
                          have h1' := Queue.slot_spec hSlots qA sA.queue.at_hand (hahA ▸ hltA)
                          have h2' := Library.ok_inj (hslA.symm.trans h1')
                          rw [h2']; congr 1; simp [hahA]
                        have hget1A : queue.Queue.impl.at_hand slotRoom q1S = ok { slA with held := { slA.held with is_asked := true } } := by
                          rw [Queue.at_hand_spec hSlots q1S hlt1A]
                          congr 1; simp only [hah1S, hslots1S, hahA]
                          have h1' := Queue.slot_spec hSlots qA sA.queue.at_hand (hahA ▸ hltA)
                          have h2' := Library.ok_inj (hslA.symm.trans h1')
                          rw [List.getElem_set_self (by rw [List.length_set, ← hahA]; exact hltA), ← h2']
                        obtain rfl := Library.ok_inj (hget1A.symm.trans hslL')
                        exact hcur slA hslA_at
                    cases ha : held.is_asked with
                    | true => simp only [ha, ↓reduceIte] at h9; exact htailA _ h9
                    | false =>
                      simp only [ha, Bool.false_eq_true, ↓reduceIte] at h9
                      cases allowF with
                      | true =>
                        simp only [↓reduceIte] at h9
                        obtain ⟨_, _, h10⟩ := Library.bind_ok_inv h9; exact htailA _ h10
                      | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte] at h9
                        by_cases hsent0 : sentA = 0#usize
                        · simp only [ite_eq_left hsent0] at h9
                          obtain ⟨b0A, _, h10⟩ := Library.bind_ok_inv h9
                          cases b0A with
                          | false => simp only [Bool.false_eq_true, ↓reduceIte] at h10; obtain rfl := Library.ok_inj h10; exact hcur slL' hslL'
                          | true =>
                            simp only [↓reduceIte] at h10
                            obtain ⟨_, _, h11⟩ := Library.bind_ok_inv h10; exact htailA _ h11
                        · simp only [ite_eq_right hsent0] at h9
                          obtain ⟨_, _, h10⟩ := Library.bind_ok_inv h9; exact htailA _ h10
                  | Never _ =>
                    cases ha : held.is_asked with
                    | true =>
                      simp only [ha, ↓reduceIte] at h9
                      obtain rfl := Library.ok_inj h9; exact hcur slL' hslL'
                    | false =>
                      simp only [ha, Bool.false_eq_true, ↓reduceIte] at h9
                      obtain ⟨_, _, h9a⟩ := Library.bind_ok_inv h9
                      obtain ⟨_, _, h9b⟩ := Library.bind_ok_inv h9a
                      obtain ⟨i5, _, h9c⟩ := Library.bind_ok_inv h9b
                      by_cases hlt : ms < i5
                      · rw [ite_eq_left hlt] at h9c
                        obtain ⟨b1A, _, h10⟩ := Library.bind_ok_inv h9c
                        cases b1A with
                        | false => simp only [Bool.false_eq_true, ↓reduceIte] at h10; obtain rfl := Library.ok_inj h10; exact hcur slL' hslL'
                        | true =>
                          simp only [↓reduceIte] at h10
                          obtain ⟨_, _, h11⟩ := Library.bind_ok_inv h10
                          obtain rfl := Library.ok_inj h11; exact hcur slL' hslL'
                      · rw [ite_eq_right hlt] at h9c
                        obtain rfl := Library.ok_inj h9c; exact hcur slL' hslL'
            intro hahL hcurL hv4L hnon4L hrunL
            exact (Counted.okThen_iff _ _).mp (hmain tL qL sentL) (resL, tL', qL') hrunL hahL hcurL hv4L hnon4L
        unfold router.Router.send_from at hsfA
        obtain ⟨ms0, _, hsf1⟩ := Library.bind_ok_inv hsfA
        rw [hhop] at hsf1
        dsimp only at hsf1
        obtain ⟨⟨_, t', q'⟩, hsfLoop, hsf3⟩ := Library.bind_ok_inv hsf1
        simp only [Std.uncurry_apply_pair] at hsf3
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hsf3)
        exact hloop_ah _ _ held.sent _ t' q' addr ms0 rfl hcurA
          (fun h4 => (hwv_sl.v4_valid h4).2) (fun h4 => hwv_sl.non4_sent h4) hsfLoop sl' hsl'
      have mkValid : ∀ sl',
          sl'.len = sl.len ∧ sl'.octets = sl.octets ∧ sl'.held.hop = held.hop ∧
          (sl.octets.val[0]!.val / 16 = 4 → (sl.octets.val[0]!.val % 16) * 4 + sl'.held.sent.val ≤ sl.len.val) ∧
          (sl.octets.val[0]!.val / 16 ≠ 4 → sl'.held.sent.val = 0) →
          sl'.len.val ≤ MTU.val ∧ WaitingSlotValid sl' := by
        intro sl' ⟨hlEq, hoEq, hhEq, hv4', hnon4'⟩
        exact ⟨hlEq ▸ hlen_sl,
          { len_pos := hlEq ▸ hwv_sl.len_pos
            len_le_max := hlEq ▸ hwv_sl.len_le_max
            v4_valid := fun h4 =>
              ⟨by rw [hoEq]; exact (hwv_sl.v4_valid (hoEq ▸ h4)).1, by rw [hlEq, hoEq]; exact hv4' (hoEq ▸ h4)⟩
            v4_hop_v4 := fun h4 p' a' hhp => hwv_sl.v4_hop_v4 (hoEq ▸ h4) p' a' (hhEq ▸ hhp)
            non4_sent := fun h4 => hnon4' (hoEq ▸ h4) }⟩
      have hcur0 : ∀ slL, queue.Queue.impl.at_hand slotRoom { s with queue := qback { sl with held } }.queue = ok slL →
          slL.len = sl.len ∧ slL.octets = sl.octets ∧ slL.held.hop = held.hop ∧
          (sl.octets.val[0]!.val / 16 = 4 → (sl.octets.val[0]!.val % 16) * 4 + slL.held.sent.val ≤ sl.len.val) ∧
          (sl.octets.val[0]!.val / 16 ≠ 4 → slL.held.sent.val = 0) := fun slL hslL => by
        obtain rfl := Library.ok_inj (hathand0.symm.trans hslL)
        exact ⟨rfl, rfl, rfl, fun h4 => (hwv_sl.v4_valid h4).2, fun h4 => hwv_sl.non4_sent h4⟩
      have hs1_cur := hsf_ah { s with queue := qback { sl with held } } s1 false res hcur0 hsf
      have hs1_ah : ∀ sl', queue.Queue.impl.at_hand slotRoom s1.queue = ok sl' →
          sl'.len.val ≤ MTU.val ∧ WaitingSlotValid sl' :=
        fun sl' hsl' => mkValid sl' (hs1_cur sl' hsl')
      cases res with
      | Ended end_ =>
        dsimp only
        cases _him : held.is_made with
        | true => exact ⟨s1, by simp only [↓reduceIte], hs1, hl1.trans hlent⟩
        | false =>
          obtain ⟨w2, _, hv2, _⟩ := hs1.reach.base.queue_valid
          have hhand1 := Queue.at_hand_spec hSlots s1.queue hv2.at_hand_lt
          obtain ⟨t1, hcnt, hs2⟩ := table_count_poll_ok portRoom routeRoom portsIn slotsIn slots hPorts
            ((slotsIn s1.queue.slots)[s1.queue.at_hand.val]'hv2.at_hand_lt).origin end_ hs1
          exact ⟨{ s1 with table := t1 }, by simp only [Bool.false_eq_true, ↓reduceIte, hhand1, hcnt, Std.bind_ok],
            hs2, hl1.trans hlent⟩
      | Waits =>
        exact enter_poll_ok driver portRoom routeRoom slotRoom portsIn slotsIn slots rule hPorts hSlots hs1
          (hl1.trans hlent) hs1_ah
      | Ask =>
        dsimp only
        obtain ⟨bSw, s2, hswf, hs2, hl2, hah2, hget2⟩ :=
          send_waiting_for_poll_ok driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
            hPorts hSlots hWork hPlaces port true hs1
        rw [hswf, Std.bind_ok]; simp only [Std.uncurry_apply_pair]
        have hs2_ah_eq : ∀ sl', queue.Queue.impl.at_hand slotRoom s2.queue = ok sl' →
            queue.Queue.impl.at_hand slotRoom s1.queue = ok sl' := by
          intro sl' hsl'
          obtain ⟨_, _, hv1', _⟩ := hs1.reach.base.queue_valid
          obtain ⟨_, _, hv2', _⟩ := hs2.reach.base.queue_valid
          have h1' := Queue.at_hand_spec hSlots s1.queue hv1'.at_hand_lt
          have h2' := Queue.at_hand_spec hSlots s2.queue hv2'.at_hand_lt
          obtain rfl := Library.ok_inj (hsl'.symm.trans h2')
          rw [h1']; congr 1
          have hg := hget2
          rw [List.getElem?_eq_getElem (hah2 ▸ hv2'.at_hand_lt), List.getElem?_eq_getElem hv1'.at_hand_lt] at hg
          have := Option.some.inj hg
          simpa only [hah2] using this.symm
        have hs2_cur : ∀ slL, queue.Queue.impl.at_hand slotRoom s2.queue = ok slL →
            slL.len = sl.len ∧ slL.octets = sl.octets ∧ slL.held.hop = held.hop ∧
            (sl.octets.val[0]!.val / 16 = 4 → (sl.octets.val[0]!.val % 16) * 4 + slL.held.sent.val ≤ sl.len.val) ∧
            (sl.octets.val[0]!.val / 16 ≠ 4 → slL.held.sent.val = 0) :=
          fun slL hslL => hs1_cur slL (hs2_ah_eq slL hslL)
        have hs2_ah : ∀ sl', queue.Queue.impl.at_hand slotRoom s2.queue = ok sl' →
            sl'.len.val ≤ MTU.val ∧ WaitingSlotValid sl' :=
          fun sl' hsl' => mkValid sl' (hs2_cur sl' hsl')
        cases bSw with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact enter_poll_ok driver portRoom routeRoom slotRoom portsIn slotsIn slots rule hPorts hSlots hs2
            (hl2.trans (hl1.trans hlent)) hs2_ah
        | true =>
          simp only [↓reduceIte]
          obtain ⟨_, _, hv2', _⟩ := hs2.reach.base.queue_valid
          have hhand2 := Queue.at_hand_spec hSlots s2.queue hv2'.at_hand_lt
          obtain ⟨hlen2, hwv2⟩ := hs2_ah _ hhand2
          obtain ⟨res2, s3, hsf2, hs3, hl3, _, _, _⟩ := send_from_poll_ok driver portRoom routeRoom slotRoom
            portsIn slotsIn slots rule hPorts hSlots hWork hPlaces s2.queue.at_hand held true hs2
            hv2'.at_hand_lt hlen2
            { len_pos := hwv2.len_pos
              len_le_max := hwv2.len_le_max
              v4_valid := fun h4 => ⟨(hwv2.v4_valid h4).1, by
                have := (hs2_cur _ hhand2).2.1; rw [this] at h4 ⊢
                rw [(hs2_cur _ hhand2).1]; exact (hwv_sl.v4_valid h4).2⟩
              v4_hop_v4 := fun h4 p' a' hhp => hwv_sl.v4_hop_v4 ((hs2_cur _ hhand2).2.1 ▸ h4) p' a' hhp
              non4_sent := fun h4 => hwv_sl.non4_sent ((hs2_cur _ hhand2).2.1 ▸ h4) }
          rw [hsf2, Std.bind_ok]; simp only [Std.uncurry_apply_pair]
          have hs3_ah : ∀ sl', queue.Queue.impl.at_hand slotRoom s3.queue = ok sl' →
              sl'.len.val ≤ MTU.val ∧ WaitingSlotValid sl' :=
            fun sl' hsl' => mkValid sl' (hsf_ah s2 s3 true res2 hs2_cur hsf2 sl' hsl')
          cases res2 with
          | Ended end_ =>
            dsimp only
            cases _him : held.is_made with
            | true => exact ⟨s3, by simp only [↓reduceIte], hs3, hl3.trans (hl2.trans (hl1.trans hlent))⟩
            | false =>
              obtain ⟨_, _, hv3', _⟩ := hs3.reach.base.queue_valid
              have hhand3 := Queue.at_hand_spec hSlots s3.queue hv3'.at_hand_lt
              obtain ⟨t1, hcnt, hs4⟩ := table_count_poll_ok portRoom routeRoom portsIn slotsIn slots hPorts
                ((slotsIn s3.queue.slots)[s3.queue.at_hand.val]'hv3'.at_hand_lt).origin end_ hs3
              exact ⟨{ s3 with table := t1 }, by simp only [Bool.false_eq_true, ↓reduceIte, hhand3, hcnt, Std.bind_ok],
                hs4, hl3.trans (hl2.trans (hl1.trans hlent))⟩
          | Waits | Ask | Blocked =>
            exact enter_poll_ok driver portRoom routeRoom slotRoom portsIn slotsIn slots rule hPorts hSlots hs3
              (hl3.trans (hl2.trans (hl1.trans hlent))) hs3_ah
      | Blocked =>
        exact enter_poll_ok driver portRoom routeRoom slotRoom portsIn slotsIn slots rule hPorts hSlots hs1
          (hl1.trans hlent) hs1_ah
    | AfterOthers =>
      obtain ⟨s1, he1, hs1, hl1⟩ :=
        enter_poll_ok driver portRoom routeRoom slotRoom portsIn slotsIn slots rule hPorts hSlots hs0 hlent hat_valid0
      obtain ⟨s2, hsw, hs2, hl2⟩ :=
        send_waiting_poll_ok driver portRoom routeRoom slotRoom portsIn slotsIn slots rule hPorts hSlots hWork hPlaces port hs1
      exact ⟨s2, by simp only [he1, hsw, Std.bind_ok], hs2, hl2.trans hl1⟩
    | Later =>
      obtain ⟨s1, he1, hs1, hl1⟩ :=
        enter_poll_ok driver portRoom routeRoom slotRoom portsIn slotsIn slots rule hPorts hSlots hs0 hlent hat_valid0
      obtain ⟨s2, hmg, hs2, hl2⟩ :=
        may_go_poll_ok driver portRoom routeRoom slotRoom portsIn slotsIn slots rule hPorts port hs1
      exact ⟨s2, by simp only [he1, hmg, Std.bind_ok], hs2, hl2.trans hl1⟩

theorem go_a_hop_poll_ok {numPorts : Nat} {routes : Routes}
    (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    {s : router.Router Ports Routes Slots R} (from_ : rules.Origin) (hop : rules.Hop)
    (hs : PollInv portsIn slotsIn slots numPorts routes s) (hlent : s.is_lent = false)
    (hfit : AtHandFit slotRoom s) (hv4o : AtHandV4Opts slotRoom s)
    (h20 : ∀ sl, queue.Queue.impl.at_hand slotRoom s.queue = ok sl → 20 ≤ sl.len.val) :
    ∃ after, router.Router.go_a_hop portRoom routeRoom slotRoom rule (recording driver) s from_ hop = ok after ∧
      PollInv portsIn slotsIn slots numPorts routes after ∧ after.is_lent = false ∧
      ∀ sl0 sl1, queue.Queue.impl.at_hand slotRoom s.queue = ok sl0 →
        queue.Queue.impl.at_hand slotRoom after.queue = ok sl1 →
        sl1.len = sl0.len ∧ sl1.octets.val[0]! = sl0.octets.val[0]! ∧ sl1.held = sl0.held := by
  obtain ⟨sl, qback, hqmut, _, hqspec⟩ := pollInv_at_hand_mut slotRoom portsIn slotsIn slots hSlots hs
  obtain ⟨w0, _, hv0, _⟩ := hs.reach.base.queue_valid
  have hhand0 : queue.Queue.impl.at_hand slotRoom s.queue = ok sl := by
    obtain ⟨_, hmut2, _⟩ := Queue.at_hand_mut_spec hSlots s.queue hv0.at_hand_lt
    obtain ⟨hslEq, _⟩ := Library.ok_pair_inj (hqmut.symm.trans hmut2)
    rw [hslEq]; exact Queue.at_hand_spec hSlots s.queue hv0.at_hand_lt
  obtain ⟨hlen_sl, hmax_sl⟩ := hfit.2 sl hhand0
  have h20_sl : 20 ≤ sl.len.val := h20 sl hhand0
  obtain ⟨octs, oback, homut, hoctsVal, hoctsLen, hoback⟩ := Effect.Memory.slot_octets_mut_ok sl hlen_sl
  have hb0_octs : octs.val[0]! = sl.octets.val[0]! := by
    rw [hoctsVal]; simp only [List.getElem!_eq_getElem?_getD]
    rw [List.getElem?_take_of_lt (by omega : 0 < sl.len.val)]
  unfold router.Router.go_a_hop
  have h0u : (0#usize).val = 0 := by decide
  obtain ⟨b0, hb0, hb0get⟩ := Library.ok_of_spec (Slice.index_usize_spec octs 0#usize (by omega))
  obtain ⟨ver, hver, hverv, _⟩ := Library.ok_of_spec
    (U8.ShiftRight_IScalar_spec (x := b0) (y := 4#i32) (by decide) (by decide))
  have hver_eq : ver.val = sl.octets.val[0]!.val / 16 := by
    have h16 : 2 ^ (4#i32).toNat = 16 := by decide
    rw [hverv, hb0get, ← getElem!_pos octs.val (0#usize).val (by show (0#usize).val < octs.length; omega),
      h0u, hb0_octs, Nat.shiftRight_eq_div_pow, h16]
  simp only [hqmut, homut, hb0, hver, Std.bind_ok, Std.uncurry_apply_pair]
  have hfinish : ∀ (octs' : Slice U8), octs'.length = octs.length → octs'.val[0]! = octs.val[0]! →
      PollInv portsIn slotsIn slots numPorts routes { s with queue := qback (oback octs') } ∧
      ({ s with queue := qback (oback octs') } : router.Router Ports Routes Slots R).is_lent = false ∧
      ∀ sl0 sl1, queue.Queue.impl.at_hand slotRoom s.queue = ok sl0 →
        queue.Queue.impl.at_hand slotRoom (qback (oback octs')) = ok sl1 →
        sl1.len = sl0.len ∧ sl1.octets.val[0]! = sl0.octets.val[0]! ∧ sl1.held = sl0.held := by
    intro octs' hlen' hb0'
    obtain ⟨htake', hlenOb, _, _, _, hheldOb, _⟩ := hoback octs' (hlen'.trans hoctsLen)
    obtain ⟨_, _, hathand', hs'⟩ := hqspec (oback octs') (fun hc => by rw [hlent] at hc; cases hc)
    refine ⟨hs', hlent, fun sl0 sl1 hsl0 hsl1 => ?_⟩
    obtain rfl := Library.ok_inj (hhand0.symm.trans hsl0)
    obtain rfl := Library.ok_inj (hathand'.symm.trans hsl1)
    have h0eq : (oback octs').octets.val[0]! = sl.octets.val[0]! := by
      have h1 : ((oback octs').octets.val.take sl.len.val)[0]! = octs'.val[0]! := by rw [htake']
      rw [← hb0_octs, ← hb0', ← h1]
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : 0 < sl.len.val)]
    exact ⟨hlenOb, h0eq, hheldOb⟩
  by_cases hne : (ver != 4#u8) = true
  · rw [ite_eq_left hne]
    have h7u : (7#usize).val = 7 := by decide
    obtain ⟨b7, hb7, -⟩ := Library.ok_of_spec (Slice.index_usize_spec octs 7#usize (by omega))
    obtain ⟨octs1, hupd, hupdVal⟩ := Library.ok_of_spec
      (Slice.update_spec octs 7#usize (core.num.U8.saturating_sub b7 1#u8) (by omega))
    have ho1len : octs1.length = octs.length := by rw [Slice.length, hupdVal, Slice.set_val_eq, List.length_set]
    have ho1b0 : octs1.val[0]! = octs.val[0]! := by
      rw [hupdVal, Slice.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega),
        ← List.getElem!_eq_getElem?_getD]
    exact ⟨_, by simp only [hb7, Std.lift, hupd, Std.bind_ok], hfinish octs1 ho1len ho1b0⟩
  · rw [ite_eq_right hne]
    have hv4 : sl.octets.val[0]!.val / 16 = 4 := by
      rw [← hver_eq]; simpa using hne
    have h8u : (8#usize).val = 8 := by decide
    obtain ⟨b8, hb8, -⟩ := Library.ok_of_spec (Slice.index_usize_spec octs 8#usize (by omega))
    obtain ⟨octs1, hupd, hupdVal⟩ := Library.ok_of_spec
      (Slice.update_spec octs 8#usize (core.num.U8.saturating_sub b8 1#u8) (by omega))
    have ho1len : octs1.length = octs.length := by rw [Slice.length, hupdVal, Slice.set_val_eq, List.length_set]
    have ho1k : ∀ k, k ≠ 8 → octs1.val[k]! = octs.val[k]! := fun k hk => by
      rw [hupdVal, Slice.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega),
        ← List.getElem!_eq_getElem?_getD]
    obtain ⟨_, hihl20, hihl_le, hoptsFn⟩ := hv4o sl hhand0 hlen_sl hv4
    obtain ⟨len, hlen, hlenEq, hlen60⟩ := Library.ok_of_spec (Effect.Header.ipv4_header_len_spec octs1 (by omega))
    have hlenV : len.val = (sl.octets.val[0]!.val % 16) * 4 := by rw [hlenEq, ho1k 0 (by decide), hb0_octs]
    have hlenLeO1 : len.val ≤ octs1.length := by omega
    have hrangeTo : ∀ (x : Slice U8), len.val ≤ x.length →
        ∃ sub bk, core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8) x
          { «end» := len } = ok (sub, bk) ∧ sub.length = len.val ∧ sub.val = x.val.take len.val ∧
        ∀ sub' : Slice U8, sub'.length = len.val →
          (bk sub').length = x.length ∧ (bk sub').val[0]! = sub'.val[0]! := by
      intro x hx
      simp only [core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
        hx, ↓reduceIte]
      refine ⟨_, _, rfl, by simp [Slice.length, List.slice, Nat.min_eq_left hx],
        by simp [List.slice], fun sub' hs' => ⟨by simp [Slice.length, List.length_setSlice!], ?_⟩⟩
      simp only [Slice.from_val, List.setSlice!, List.take_zero, List.nil_append,
        List.getElem!_eq_getElem?_getD]
      have hmin : min sub'.val.length (x.val.length - 0) = sub'.val.length := by
        have : sub'.val.length = len.val := hs'
        have : x.val.length = x.length := rfl
        omega
      have hposL : 0 < sub'.val.length := by have : sub'.val.length = len.val := hs'; omega
      rw [hmin, List.take_length, List.getElem?_append_left hposL]
    obtain ⟨octs0, hocts0, hocts0v, hocts0l⟩ := Effect.Memory.slot_octets_ok sl hlen_sl
    obtain ⟨hdr0, hhdr0, hhdr0l, _, hhdr0v⟩ := Library.ok_of_spec
      (Effect.Header.header4_spec octs0 (by omega) (by
        have : octs0.val[0]! = sl.octets.val[0]! := by
          rw [hocts0v]; simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : 0 < sl.len.val)]
        rw [this, hocts0l]; exact hihl_le))
    have hok0 : Effect.Options.OptionsOk hdr0 := hoptsFn octs0 hdr0 hocts0 hhdr0
    obtain ⟨octs2, hoct2Eq, ho2len, ho2b0⟩ : ∃ octs2,
        (if len > 20#usize then do
          let (s1, idxBack) ← core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeToUsizeSlice U8) octs1 { «end» := len }
          let s2 ← table.Table.write_options portRoom routeRoom s.table s1 from_ hop
          ok (idxBack s2)
        else ok octs1) = ok octs2 ∧ octs2.length = octs.length ∧ octs2.val[0]! = octs.val[0]! := by
      by_cases hgt : len > 20#usize
      · rw [ite_eq_left hgt]
        obtain ⟨s1, bk1, hidx1, hs1l, hs1v, hbk1⟩ := hrangeTo octs1 hlenLeO1
        have hs1Ok : Effect.Options.OptionsOk s1 := by
          have h0eq : octs0.val = octs.val := by rw [hocts0v, hoctsVal]
          have hhdr0_len : hdr0.length = len.val := by
            rw [hhdr0l, hlenV]
            have : octs0.val[0]! = sl.octets.val[0]! := by rw [h0eq]; exact hb0_octs
            rw [this]
          refine ⟨by omega, by omega, ?_⟩
          -- `s1` agrees with `hdr0` on all indices `≥ 20` since `octs1` only changed byte `8`.
          have hcongr : ∀ (hA hB : Slice U8) (j : Nat), hA.length = hB.length →
              (∀ idx, j ≤ idx → idx < hA.length → hA.val[idx]! = hB.val[idx]!) →
              Effect.Options.OptionsOkFrom hA j → Effect.Options.OptionsOkFrom hB j := by
            intro hA hB j
            generalize hk : hA.length - j = k
            induction k using Nat.strong_induction_on generalizing j with
            | _ k ih =>
              subst hk; intro hlenAB heqAB hokA
              unfold Effect.Options.OptionsOkFrom at hokA ⊢
              by_cases hj : j < hA.length
              · have hjB : j < hB.length := by omega
                simp only [hj, ↓reduceDIte] at hokA; simp only [hjB, ↓reduceDIte]
                rw [← heqAB j (Nat.le_refl _) hj]
                split at hokA <;> rename_i hk0
                · simp only [hk0, ↓reduceIte]
                · simp only [hk0, ↓reduceIte]
                  split at hokA <;> rename_i hk1
                  · simp only [hk1, ↓reduceIte]
                    exact ih (hA.length - (j + 1)) (by omega) (j + 1) rfl hlenAB
                      (fun idx hge hlt => heqAB idx (by omega) hlt) hokA
                  · simp only [hk1, ↓reduceIte]
                    obtain ⟨h1lt, h2sz, hle, hrt, hts, hrest⟩ := hokA
                    rw [← heqAB (j + 1) (by omega) h1lt]
                    refine ⟨by omega, h2sz, by omega, fun hrk => ?_, fun htk => ?_, fun _ => ?_⟩
                    · have hrt' := hrt hrk; rw [← heqAB (j + 2) (by omega) (by have := hrt'.1; omega)]; exact hrt'
                    · have hts' := hts htk
                      rw [← heqAB (j + 2) (by omega) (by have := hts'.1; omega),
                          ← heqAB (j + 3) (by omega) (by have := hts'.1; omega)]; exact hts'
                    · exact ih (hA.length - (j + hA.val[j + 1]!.val)) (by omega) _ rfl hlenAB
                        (fun idx hge hlt => heqAB idx (by omega) hlt) (hrest h2sz)
              · simp only [show ¬ j < hB.length by omega, ↓reduceDIte]
          refine hcongr hdr0 s1 20 (by omega) (fun idx hge hlt => ?_) hok0.2.2
          rw [hhdr0v, hs1v, h0eq]
          simp only [List.getElem!_eq_getElem?_getD,
            List.getElem?_take_of_lt (by omega : idx < hdr0.length),
            List.getElem?_take_of_lt (by omega : idx < len.val)]
          have := ho1k idx (by omega)
          simpa only [List.getElem!_eq_getElem?_getD] using this.symm
        obtain ⟨s2, hs2, hs2l⟩ := table_write_options_poll_ok portRoom routeRoom portsIn hPorts s.table s1 from_ hop hs1Ok
        -- `options.record` and `options.follow_route` never modify byte `0` (only bytes `16..20` and `≥ 20`).
        have hs2b0 : s2.val[0]! = s1.val[0]! := by
          have hrec0 : ∀ (h : Slice U8) (ports : Slice (Port (Recorded D))) (me : Array U8 4#usize) (clk : U32) (h' : Slice U8),
              Effect.Options.OptionsOk h → options.record h ports from_ me clk = ok h' → h'.val[0]! = h.val[0]! := by
            intro h ports me clk h' hokH hrecH
            have hOwns : Effect.Options.OwnsTotal (Recorded D) := fun s f a =>
              Effect.Interface.owns_ok Effect.Interface.kindsTotal s f a
            obtain ⟨h'', hh'', _, hpre, _⟩ := Library.ok_of_spec
              (Effect.Options.record_loop_spec hOwns h ports from_ me clk 20#usize hokH.1 hokH.2.1 (by decide) hokH.2.2)
            unfold options.record at hrecH
            obtain rfl := Library.ok_inj (hrecH.symm.trans hh'')
            exact hpre 0 (by decide)
          have hfol0 : ∀ (h : Slice U8) (ports : Slice (Port (Recorded D))) (me : Array U8 4#usize) (h' : Slice U8),
              options.follow_route h ports from_ me = ok h' → h'.val[0]! = h.val[0]! := by
            intro h ports me h' hfolH
            have hloop0 : ∀ (j : Usize) (x : Slice U8),
                Counted.OkThen (options.follow_route_loop x ports from_ me j)
                  (fun y => 20 ≤ j.val → y.val[0]! = x.val[0]!) := by
              intro j
              apply options.follow_route_loop.fixpoint_induct
                (motive := fun f => ∀ x, Counted.OkThen (f x) (fun y => 20 ≤ j.val → y.val[0]! = x.val[0]!))
              · repeat' (apply Lean.Order.admissible_pi; intro)
                apply Counted.okThen_func_admissible
              · intro _ ih x
                rw [Counted.okThen_iff]
                intro y hy hj20
                obtain ⟨⟨b, x1⟩, hfo, hy1⟩ := Library.bind_ok_inv hy
                simp only [Std.uncurry_apply_pair] at hy1
                have hx1_0 : x1.val[0]! = x.val[0]! := by
                  unfold options.follow_one at hfo
                  obtain ⟨i, hi, hf1⟩ := Library.bind_ok_inv hfo
                  obtain ⟨_, _, hf2⟩ := Library.bind_ok_inv hf1
                  obtain ⟨_, _, hf3⟩ := Library.bind_ok_inv hf2
                  obtain ⟨_, _, hf4⟩ := Library.bind_ok_inv hf3
                  dsimp only at hf4; split at hf4
                  · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hf4); rfl
                  · obtain ⟨_, _, hf5⟩ := Library.bind_ok_inv hf4
                    obtain ⟨bOwn, _, hf6⟩ := Library.bind_ok_inv hf5
                    split at hf6
                    · obtain ⟨_, _, hf7⟩ := Library.bind_ok_inv hf6
                      obtain ⟨i5, _, hf8⟩ := Library.bind_ok_inv hf7
                      obtain ⟨i6, hi6, hf9⟩ := Library.bind_ok_inv hf8
                      obtain ⟨slot, hslot, hf10⟩ := Library.bind_ok_inv hf9
                      obtain ⟨_, _, hf11⟩ := Library.bind_ok_inv hf10
                      obtain ⟨_, _, hf12⟩ := Library.bind_ok_inv hf11
                      obtain ⟨⟨sA, bkA⟩, hmA, hf13⟩ := Library.bind_ok_inv hf12
                      simp only [Std.uncurry_apply_pair] at hf13
                      obtain ⟨_, _, hf14⟩ := Library.bind_ok_inv hf13
                      obtain ⟨sB, _, hf15⟩ := Library.bind_ok_inv hf14
                      obtain ⟨_, _, hf16⟩ := Library.bind_ok_inv hf15
                      obtain ⟨_, _, hf17⟩ := Library.bind_ok_inv hf16
                      obtain ⟨x2, hupd2, hf18⟩ := Library.bind_ok_inv hf17
                      obtain ⟨⟨sC, bkC⟩, hmC, hf19⟩ := Library.bind_ok_inv hf18
                      simp only [Std.uncurry_apply_pair] at hf19
                      obtain ⟨_, _, hf20⟩ := Library.bind_ok_inv hf19
                      obtain ⟨sD, _, hf21⟩ := Library.bind_ok_inv hf20
                      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hf21)
                      have hi_pos : 0 < i.val := by
                        have h2u : (2#usize).val = 2 := by decide
                        have hiv := Library.add_val hi; omega
                      have hslot_pos : 0 < slot.val := by
                        have h1u : (1#usize).val = 1 := by decide
                        have hi6v := Library.add_val hi6
                        have hslotv := Library.sub_val hslot; omega
                      have hmA0 : (bkA sB).val[0]! = x.val[0]! :=
                        range_mut_byte0 x sA sB bkA slot _ hslot_pos hmA
                      have hupd0 : x2.val[0]! = (bkA sB).val[0]! := by
                        unfold Slice.update at hupd2
                        split at hupd2
                        · simp at hupd2
                        · obtain rfl := Library.ok_inj hupd2
                          simp only [Slice.from_val, List.getElem!_eq_getElem?_getD]
                          rw [List.getElem?_set_ne (by omega)]
                      have hmC0 : (bkC sD).val[0]! = x2.val[0]! :=
                        range_mut_byte0 x2 sC sD bkC 16#usize 20#usize (by decide) hmC
                      exact hmC0.trans (hupd0.trans hmA0)
                    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hf6); rfl
                cases b with
                | false => simp only [Bool.false_eq_true, ↓reduceIte] at hy1; obtain rfl := Library.ok_inj hy1; exact hx1_0
                | true => simp only [↓reduceIte] at hy1; exact ((Counted.okThen_iff _ _).mp (ih x1) y hy1 hj20).trans hx1_0
            unfold options.follow_route at hfolH
            obtain ⟨op, hop, hfol1⟩ := Library.bind_ok_inv hfolH
            cases op with
            | none => obtain rfl := Library.ok_inj hfol1; rfl
            | some pos =>
              have hpos20 : 20 ≤ pos.val := by
                unfold options.route_of at hop
                have hloopPos : ∀ (a : Usize), Counted.OkThen (options.route_of_loop h a)
                    (fun o => 20 ≤ a.val → ∀ q, o = some q → 20 ≤ q.val) := by
                  apply options.route_of_loop.fixpoint_induct
                    (motive := fun f => ∀ a, Counted.OkThen (f a) (fun o => 20 ≤ a.val → ∀ q, o = some q → 20 ≤ q.val))
                  · repeat' (apply Lean.Order.admissible_pi; intro); apply Counted.okThen_func_admissible
                  · intro _ ih a
                    rw [Counted.okThen_iff]
                    intro o ho ha20 q hq
                    dsimp only at ho; split at ho
                    · rename_i hc
                      obtain ⟨kind, _, ho1⟩ := Library.bind_ok_inv ho
                      split at ho1
                      · obtain rfl := Option.some.inj ((Library.ok_inj ho1).trans hq); exact ha20
                      · obtain ⟨e, he, ho2⟩ := Library.bind_ok_inv ho1
                        have hltA : a.val < h.length := by
                          have : a.val < (Slice.len h).val := hc; rw [Slice.len_val] at this; exact this
                        have hprog := Effect.Options.end_of_ok_progress h a e hltA he
                        exact (Counted.okThen_iff _ _).mp (ih e) o ho2 (by omega) q hq
                    · cases (Library.ok_inj ho).trans hq
                exact (Counted.okThen_iff _ _).mp (hloopPos 20#usize) (some pos) hop (by decide) pos rfl
              exact (Counted.okThen_iff _ _).mp (hloop0 pos h) h' hfol1 hpos20
          unfold table.Table.write_options at hs2
          cases hop with
          | Host => obtain rfl := Library.ok_inj hs2; rfl
          | Port _ _ =>
            dsimp only at hs2
            obtain ⟨o, _, hw2⟩ := Library.bind_ok_inv hs2
            cases o with
            | none => obtain rfl := Library.ok_inj hw2; rfl
            | some a1 =>
              cases a1 with
              | V6 _ => obtain rfl := Library.ok_inj hw2; rfl
              | V4 me =>
                obtain ⟨ports, _, hw3⟩ := Library.bind_ok_inv hw2
                obtain ⟨_, _, hw4⟩ := Library.bind_ok_inv hw3
                obtain ⟨_, _, hw5⟩ := Library.bind_ok_inv hw4
                obtain ⟨clk, _, hw6⟩ := Library.bind_ok_inv hw5
                obtain ⟨h1, hh1, hw7⟩ := Library.bind_ok_inv hw6
                exact (hfol0 h1 ports me s2 hw7).trans (hrec0 s1 ports me clk h1 hs1Ok hh1)
        obtain ⟨hblen, hbb0⟩ := hbk1 s2 (hs2l.trans hs1l)
        have hs1b0 : s1.val[0]! = octs.val[0]! := by
          rw [hs1v]; simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : 0 < len.val)]
          simpa only [List.getElem!_eq_getElem?_getD] using ho1k 0 (by decide)
        exact ⟨bk1 s2, by simp only [hidx1, hs2, Std.bind_ok, Std.uncurry_apply_pair],
          hblen.trans ho1len, hbb0.trans (hs2b0.trans hs1b0)⟩
      · rw [ite_eq_right hgt]; exact ⟨octs1, rfl, ho1len, ho1k 0 (by decide)⟩
    obtain ⟨s1, bk2, hidx2, hs1l2, hs1v2, hbk2⟩ := hrangeTo octs2 (by omega)
    obtain ⟨s2, hseal, hs2l⟩ := Cuts.seal_ok s1 (by omega)
    have hseal0 : s2.val[0]! = s1.val[0]! := by
      unfold cuts.seal at hseal
      obtain ⟨⟨sub1, bkA⟩, hmA, hs1'⟩ := Library.bind_ok_inv hseal
      simp only [Std.uncurry_apply_pair] at hs1'
      obtain ⟨_, _, hs2'⟩ := Library.bind_ok_inv hs1'
      obtain ⟨sub2, _, hs3'⟩ := Library.bind_ok_inv hs2'
      obtain ⟨_, _, hs4'⟩ := Library.bind_ok_inv hs3'
      obtain ⟨⟨sub3, bkB⟩, hmB, hs5'⟩ := Library.bind_ok_inv hs4'
      simp only [Std.uncurry_apply_pair] at hs5'
      obtain ⟨_, _, hs6'⟩ := Library.bind_ok_inv hs5'
      obtain ⟨_, _, hs7'⟩ := Library.bind_ok_inv hs6'
      obtain ⟨sub4, _, hs8'⟩ := Library.bind_ok_inv hs7'
      obtain rfl := Library.ok_inj hs8'
      exact (range_mut_byte0 _ sub3 sub4 bkB 10#usize 12#usize (by decide) hmB).trans
        (range_mut_byte0 _ sub1 sub2 bkA 10#usize 12#usize (by decide) hmA)
    obtain ⟨hblen2, hbb02⟩ := hbk2 s2 (hs2l.trans hs1l2)
    have hs1b02 : s1.val[0]! = octs.val[0]! := by
      rw [hs1v2]; simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : 0 < len.val)]
      simpa only [List.getElem!_eq_getElem?_getD] using ho2b0
    exact ⟨_, by simp only [hb8, Std.lift, hupd, hlen, hoct2Eq, hidx2, hseal, Std.bind_ok, Std.uncurry_apply_pair],
      hfinish (bk2 s2) (hblen2.trans ho2len) (hbb02.trans (hseal0.trans hs1b02))⟩

end PollPass

end RouterProofs.Top
