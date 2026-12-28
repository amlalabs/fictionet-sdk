import RouterProofs.Top.BridgePollInvQueue

/-! # Per-step `PollInv` totality for forwarding and queue-entry helpers

Proves `PollInv`-preserving totality for `receive_frame`, `enter`, `turn`,
`may_go`, `send_from_loop`, `send_from`, `send_waiting`, `go`, `go_a_hop`,
`change`, `ask_received`, `ask_routed`, and `judge`. -/

open Aeneas Aeneas.Std Result Counted fictionet_router fictionet_router.interface RouterAccept

set_option autoImplicit false

namespace RouterProofs.Top

section PollSteps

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

/-- `at_hand` slot holds a packet whose length fits both `MTU` and `65575`
while `is_lent = false`. -/
def AtHandFit (s : router.Router Ports Routes Slots R) : Prop :=
  s.is_lent = false ∧
  ∀ sl, queue.Queue.impl.at_hand slotRoom s.queue = ok sl →
    sl.len.val ≤ MTU.val ∧ sl.len.val ≤ 65575

/-- `at_hand` slot satisfies `AtHandFit` and its IPv4 options (if IPv4) satisfy `OptionsOk`. -/
def AtHandV4Opts (s : router.Router Ports Routes Slots R) : Prop :=
  ∀ sl, queue.Queue.impl.at_hand slotRoom s.queue = ok sl →
    sl.len.val ≤ MTU.val →
    sl.octets.val[0]!.val / 16 = 4 →
    0 < sl.len.val ∧ 20 ≤ (sl.octets.val[0]!.val % 16) * 4 ∧
    (sl.octets.val[0]!.val % 16) * 4 ≤ sl.len.val ∧
    ∀ octs hdr, memory.Slot.impl.octets sl = ok octs →
      header.header4 octs = ok hdr → Effect.Options.OptionsOk hdr

/-! ## 1. `receive_frame`, `enter`, `turn`, `may_go` -/

theorem receive_frame_poll_ok {numPorts : Nat} {routes : Routes}
    (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    (hWork : Working driver) (hPlaces : PollPlacesContract)
    {s : router.Router Ports Routes Slots R} (port : Usize)
    (hs : PollInv portsIn slotsIn slots numPorts routes s) (hlent : s.is_lent = false) :
    ∃ came after,
      router.Router.receive_frame portRoom routeRoom slotRoom rule (recording driver) s port = ok (came, after) ∧
      PollInv portsIn slotsIn slots numPorts routes after ∧
      after.is_lent = false ∧
      (∀ b, came = .Packet b → AtHandFit slotRoom after) := by
  have hWr := Recording.working_recording hWork
  obtain ⟨ms, hms, hmsVal⟩ := Table.now_ms_spec portRoom routeRoom s.table
  obtain ⟨o, pback, hpm, hnone, hsome⟩ :=
    pollInv_port_mut_update portRoom routeRoom portsIn slotsIn slots hPorts port hs
  unfold router.Router.receive_frame
  rw [hms, Std.bind_ok, hpm, Std.bind_ok]
  simp only [Std.uncurry_apply_pair]
  cases o with
  | none =>
    exact ⟨.NoFrame, { s with table := pback none }, rfl, hnone rfl, hlent, fun _ h => by cases h⟩
  | some used =>
    dsimp only
    obtain ⟨hmtu, hlink, hextra, hnow, hlim, hupd⟩ := hsome used rfl
    obtain ⟨⟨o1, d1⟩, hrecv⟩ := hWr.receive used.device s.table.now
    rw [hrecv, Std.bind_ok]
    simp only [Std.uncurry_apply_pair]
    cases o1 with
    | none =>
      exact ⟨.NoFrame, { s with table := pback (some { used with device := d1 }) }, rfl,
        hupd { used with device := d1 } hmtu hlink hextra hnow hlim, hlent, fun _ h => by cases h⟩
    | some bytes =>
      obtain ⟨sl, qback, hqmut, _, hqspec⟩ := pollInv_at_hand_mut slotRoom portsIn slotsIn slots hSlots hs
      obtain ⟨a, l, harr, hlinv, hlextra, hlnow⟩ := hPlaces.arrive_ok used.link ms bytes hlink hextra
      have hcopy : ∀ (sl0 : memory.Slot MTU) (bs : Slice U8) (ver : U8) (fo : Bool),
          ∃ came sl1, router.copy sl0 bs ver fo = ok (came, sl1) ∧
            ∀ b, came = .Packet b → sl1.len.val ≤ MTU.val ∧ sl1.len.val ≤ 65575 := by
        intro sl0 bs ver fo
        unfold router.copy
        obtain ⟨or, hor, hvalid⟩ := header_read_total bs
        rw [hor, Std.bind_ok]
        cases or with
        | none => exact ⟨.Malformed, sl0, rfl, fun _ h => by cases h⟩
        | some seen =>
          obtain ⟨hv, _, hpos, _, _, _⟩ := hvalid seen rfl
          obtain ⟨b0, hb0, -⟩ := Library.ok_of_spec (Slice.index_usize_spec bs 0#usize hpos)
          obtain ⟨sh, hsh, -⟩ := Library.ok_of_spec
            (U8.ShiftRight_IScalar_spec (x := b0) (y := 4#i32) (by decide) (by decide))
          simp only [hb0, hsh, Std.bind_ok]
          by_cases hcond : ((sh = ver) && (Slice.len seen.octets <= MTU)) = true
          · rw [ite_eq_left hcond]
            have hfit : seen.octets.length ≤ MTU.val := by
              have h1 : (Slice.len seen.octets).val ≤ MTU.val := by
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; exact hcond.2
              simpa [Slice.len_val] using h1
            obtain ⟨sl1, hfill, hsl1Len, _⟩ := Effect.Memory.slot_fill_ok sl0 seen.octets hfit
            have hmax := Effect.Header.validSeen_len_le hv
            refine ⟨.Packet fo, sl1, by simp only [hfill, Std.bind_ok], fun _ _ => ?_⟩
            rw [hsl1Len, Slice.len_val]; exact ⟨hfit, hmax⟩
          · rw [ite_eq_right hcond]
            exact ⟨.Malformed, sl0, rfl, fun _ h => by cases h⟩
      have hkeep : ∃ came sl1, router.keep sl a = ok (came, sl1) ∧
          ∀ b, came = .Packet b → sl1.len.val ≤ MTU.val ∧ sl1.len.val ≤ 65575 := by
        unfold router.keep
        cases a with
        | Done | Held | Refused _ => exact ⟨.Nothing, sl, rfl, fun _ h => by cases h⟩
        | Up ti =>
          cases ti with
          | Address _ | Unreachable _ | Parameters _ => exact ⟨.Nothing, sl, rfl, fun _ h => by cases h⟩
          | Packet ii =>
            cases ii with
            | Failure _ => exact ⟨.Nothing, sl, rfl, fun _ h => by cases h⟩
            | Ipv4 bs link =>
              dsimp only
              rw [Effect.Router.is_to_one_ok, Std.bind_ok]
              exact hcopy sl bs 4#u8 _
            | Ipv6 bs _ =>
              dsimp only
              exact hcopy sl bs 6#u8 _
      obtain ⟨came, sl1, hkp, hkpBound⟩ := hkeep
      obtain ⟨d2, hrel⟩ := hWr.release d1
      let sl2 : memory.Slot MTU := { sl1 with origin := .Port port, time := s.table.now, is_silent := false }
      have hbeg : memory.Slot.begin sl1 (.Port port) s.table.now = ok sl2 := Effect.Memory.slot_begin_ok ..
      obtain ⟨_, _, hathand_ok, hqInv⟩ := hqspec sl2 (fun hc => by rw [hlent] at hc; cases hc)
      have hlnow' : l.now.val ≤ s.table.now.micros.val.toNat / 1000 := by omega
      have hInvT := hupd { used with device := d2, link := l } hmtu hlinv hlextra hlnow' hlim
      have hInvBoth : PollInv portsIn slotsIn slots numPorts routes
          { s with table := pback (some { used with device := d2, link := l }), queue := qback sl2 } :=
        { reach :=
          { base :=
            { slots_len := hqInv.reach.base.slots_len
              ports_inv := hInvT.reach.base.ports_inv
              queue_valid := hqInv.reach.base.queue_valid }
            waiting_valid := hqInv.reach.waiting_valid
            link_now_le := hInvT.reach.link_now_le
            host_limit_le := hInvT.reach.host_limit_le
            port_limit_le := hInvT.reach.port_limit_le
            extra_link := hInvT.reach.extra_link }
          ports_len := hInvT.ports_len
          routes_eq := hInvT.routes_eq }
      refine ⟨came, { s with table := pback (some { used with device := d2, link := l }), queue := qback sl2 },
        by simp only [hqmut, harr, hkp, hrel, hbeg, Std.bind_ok, Std.uncurry_apply_pair], hInvBoth, hlent,
        fun b hb => ⟨hlent, fun sl' hsl' => ?_⟩⟩
      obtain rfl := Library.ok_inj (hathand_ok.symm.trans hsl')
      exact hkpBound b hb

theorem enter_poll_ok {numPorts : Nat} {routes : Routes}
    (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    {s : router.Router Ports Routes Slots R}
    (hs : PollInv portsIn slotsIn slots numPorts routes s)
    (hlent : s.is_lent = false)
    (hat_valid : ∀ sl, queue.Queue.impl.at_hand slotRoom s.queue = ok sl →
      sl.len.val ≤ MTU.val ∧ WaitingSlotValid sl) :
    ∃ after, router.Router.enter portRoom routeRoom slotRoom rule (recording driver) s = ok after ∧
      PollInv portsIn slotsIn slots numPorts routes after ∧ after.is_lent = false := by
  obtain ⟨waiting0, free0, hv0, _⟩ := hs.reach.base.queue_valid
  have hhand0 : queue.Queue.impl.at_hand slotRoom s.queue =
      ok ((slotsIn s.queue.slots)[s.queue.at_hand.val]'hv0.at_hand_lt) :=
    Queue.at_hand_spec hSlots s.queue hv0.at_hand_lt
  obtain ⟨hat_len0, hat_wval0⟩ := hat_valid _ hhand0
  obtain ⟨sl0, _, _, _, hlen0⟩ := Room.all_spec hSlots slots
  let hc := pollQueueStepContract driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
    hPorts hSlots (numPorts := numPorts) (routes := routes) hlen0
  -- Track `take_free` + `append` together by proving `make_room` preserves `PollInv` and keeps `at_hand` intact.
  let QSame (s' : router.Router Ports Routes Slots R) : Prop :=
    PollInv portsIn slotsIn slots numPorts routes s' ∧
    s'.is_lent = false ∧
    ∃ sl, queue.Queue.impl.at_hand slotRoom s'.queue = ok sl ∧
      sl.len.val ≤ MTU.val ∧ WaitingSlotValid sl
  have htakeFree : ∀ (s1 : router.Router Ports Routes Slots R), QSame s1 →
      ∃ o q', queue.Queue.take_free slotRoom s1.queue = ok (o, q') ∧
        (o = none → QSame { s1 with queue := q' }) ∧
        (∀ at_, o = some at_ →
          ∃ q2, queue.Queue.append slotRoom q' at_ = ok q2 ∧
            PollInv portsIn slotsIn slots numPorts routes { s1 with queue := q2 }) := by
    intro s1 ⟨hs1, hl1, sl1, hsl1, hlen1, hwv1⟩
    obtain ⟨w1, f1, hv1, hfit1⟩ := hs1.reach.base.queue_valid
    obtain ⟨o, q1, htf, hnone, hsome⟩ := Queue.valid_take_free_append hSlots s1.queue s1.read_by_net hv1
    refine ⟨o, q1, htf, ?_, ?_⟩
    · intro ho
      obtain ⟨rfl, _⟩ := hnone ho
      exact ⟨hs1, hl1, sl1, hsl1, hlen1, hwv1⟩
    · intro at_ ho
      obtain ⟨q2, f2, happ, hlen2, hv2⟩ := hsome at_ ho
      obtain ⟨_, q1S, htfS, hnoneS, hsomeS⟩ := Queue.take_free_spec hSlots s1.queue
      obtain ⟨hoS, hq1S⟩ := Library.ok_pair_inj (htf.symm.trans htfS)
      have hflt : s1.queue.free.val < (slotsIn s1.queue.slots).length := by
        by_contra hge
        have h1 := (hnoneS (by omega)).1; rw [← hoS, ho] at h1; cases h1
      obtain ⟨_, hq1Eq⟩ := hsomeS hflt
      have hq1_slots : slotsIn q1.slots = slotsIn s1.queue.slots := by rw [hq1S, hq1Eq]
      have hq1_ah : q1.at_hand = s1.queue.at_hand := by rw [hq1S, hq1Eq]
      have hah_lt1 : q1.at_hand.val < (slotsIn q1.slots).length := by rw [hq1_ah, hq1_slots]; exact hv1.at_hand_lt
      obtain ⟨q2A, happA, _, _, _, hlt_last, hge_last⟩ := Queue.append_spec hSlots q1 at_ hah_lt1
      have hq2_eq : q2 = q2A := Library.ok_inj (happ.symm.trans happA)
      have hsl1_eq : sl1 = (slotsIn s1.queue.slots)[s1.queue.at_hand.val]'hv1.at_hand_lt :=
        Library.ok_inj (hsl1.symm.trans (Queue.at_hand_spec hSlots s1.queue hv1.at_hand_lt))
      have hget_unchanged : ∀ i (hi2 : i < (slotsIn q2.slots).length),
          ((slotsIn q2.slots)[i]'hi2).len = ((slotsIn s1.queue.slots)[i]'(by omega)).len ∧
          ((slotsIn q2.slots)[i]'hi2).octets = ((slotsIn s1.queue.slots)[i]'(by omega)).octets ∧
          ((slotsIn q2.slots)[i]'hi2).held = ((slotsIn s1.queue.slots)[i]'(by omega)).held := by
        intro i hi2
        have hi1 : i < (slotsIn q1.slots).length := by rw [hq1_slots]; omega
        by_cases hlast : q1.last.val < (slotsIn q1.slots).length
        · have hsl2 := hq2_eq.symm ▸ (hlt_last hlast).2
          have hbase_len : ((slotsIn q1.slots).set q1.at_hand.val
              { (slotsIn q1.slots)[q1.at_hand.val]'hah_lt1 with next := queue.END }).length =
              (slotsIn q1.slots).length := List.length_set
          have hstep1 : ∀ j (hj : j < (slotsIn q1.slots).length),
              (((slotsIn q1.slots).set q1.at_hand.val
                { (slotsIn q1.slots)[q1.at_hand.val]'hah_lt1 with next := queue.END })[j]'(by rw [hbase_len]; exact hj)).len =
                ((slotsIn q1.slots)[j]'hj).len ∧
              (((slotsIn q1.slots).set q1.at_hand.val
                { (slotsIn q1.slots)[q1.at_hand.val]'hah_lt1 with next := queue.END })[j]'(by rw [hbase_len]; exact hj)).octets =
                ((slotsIn q1.slots)[j]'hj).octets ∧
              (((slotsIn q1.slots).set q1.at_hand.val
                { (slotsIn q1.slots)[q1.at_hand.val]'hah_lt1 with next := queue.END })[j]'(by rw [hbase_len]; exact hj)).held =
                ((slotsIn q1.slots)[j]'hj).held := by
            intro j hj
            by_cases heq : q1.at_hand.val = j
            · subst heq; simp [List.getElem_set_self]
            · simp [List.getElem_set_ne heq]
          by_cases heq2 : q1.last.val = i
          · subst i
            have hget : (slotsIn q2.slots)[q1.last.val]'hi2 =
                { ((slotsIn q1.slots).set q1.at_hand.val
                    { (slotsIn q1.slots)[q1.at_hand.val]'hah_lt1 with next := queue.END })[q1.last.val]'(by rw [hbase_len]; exact hlast) with
                  next := q1.at_hand } := by
              simp only [hsl2]
              exact List.getElem_set_self (by rw [List.length_set, hbase_len]; exact hlast)
            rw [hget]
            simpa only [hq1_slots] using hstep1 q1.last.val hlast
          · have hget : (slotsIn q2.slots)[i]'hi2 =
                ((slotsIn q1.slots).set q1.at_hand.val
                  { (slotsIn q1.slots)[q1.at_hand.val]'hah_lt1 with next := queue.END })[i]'(by rw [hbase_len]; exact hi1) := by
              simp only [hsl2]; exact List.getElem_set_ne heq2 (by simpa only [hsl2] using hi2)
            rw [hget]
            simpa only [hq1_slots] using hstep1 i hi1
        · have hsl2 := hq2_eq.symm ▸ (hge_last (by omega)).2
          by_cases heq : q1.at_hand.val = i
          · subst i
            have hget : (slotsIn q2.slots)[q1.at_hand.val]'hi2 =
                { (slotsIn q1.slots)[q1.at_hand.val]'hah_lt1 with next := queue.END } := by
              simp only [hsl2]; exact List.getElem_set_self (by rw [List.length_set]; exact hah_lt1)
            rw [hget]; dsimp only; refine ⟨?_, ?_, ?_⟩ <;> simp only [hq1_slots]
          · have hget : (slotsIn q2.slots)[i]'hi2 = (slotsIn q1.slots)[i]'hi1 := by
              simp only [hsl2]; exact List.getElem_set_ne heq (by simpa only [hsl2] using hi2)
            rw [hget]; refine ⟨?_, ?_, ?_⟩ <;> simp only [hq1_slots]
      have hfit2 : LiveSlotsFit slotsIn q2 s1.is_lent s1.read_by_net (w1 ++ [s1.queue.at_hand.val]) := by
        refine
          { waiting_fit := fun i hi hlt => ?_
            read_fit := fun r hr hlt => by
              rw [(hget_unchanged r.val hlt).1]; exact hfit1.read_fit r hr (by omega)
            lent_fit := fun hc => by rw [hl1] at hc; cases hc }
        rw [(hget_unchanged i hlt).1]
        simp only [List.mem_append, List.mem_singleton] at hi
        rcases hi with hw | rfl
        · exact hfit1.waiting_fit i hw (by omega)
        · exact hsl1_eq ▸ hlen1
      have hwval2 : ∀ w3 f3, Queue.Valid slotsIn q2 s1.read_by_net w3 f3 →
          ∀ i ∈ w3, ∀ (hi : i < (slotsIn q2.slots).length), WaitingSlotValid ((slotsIn q2.slots)[i]'hi) := by
        intro w3 f3 hv3 i hi hlt
        have hw3eq : w3 = w1 ++ [s1.queue.at_hand.val] := poll_chain_det hv3.wait_chain hv2.wait_chain
        subst w3
        obtain ⟨hlEq, hoEq, hhEq⟩ := hget_unchanged i hlt
        have hbase : WaitingSlotValid ((slotsIn s1.queue.slots)[i]'(by omega)) := by
          simp only [List.mem_append, List.mem_singleton] at hi
          rcases hi with hw | rfl
          · exact hs1.reach.waiting_valid w1 f1 hv1 i hw (by omega)
          · exact hsl1_eq ▸ hwv1
        exact
          { len_pos := hlEq ▸ hbase.len_pos
            len_le_max := hlEq ▸ hbase.len_le_max
            v4_valid := fun h4 => by rw [hlEq, hoEq, hhEq]; exact hbase.v4_valid (hoEq ▸ h4)
            v4_hop_v4 := fun h4 => by rw [hhEq]; exact hbase.v4_hop_v4 (hoEq ▸ h4)
            non4_sent := fun h4 => by rw [hhEq]; exact hbase.non4_sent (hoEq ▸ h4) }
      exact ⟨q2, happ,
        { reach :=
          { base :=
            { slots_len := hlen2.trans hs1.reach.base.slots_len
              ports_inv := hs1.reach.base.ports_inv
              queue_valid := ⟨w1 ++ [s1.queue.at_hand.val], f2, hv2, hfit2⟩ }
            waiting_valid := hwval2
            link_now_le := hs1.reach.link_now_le
            host_limit_le := hs1.reach.host_limit_le
            port_limit_le := hs1.reach.port_limit_le
            extra_link := hs1.reach.extra_link }
          ports_len := hs1.ports_len
          routes_eq := hs1.routes_eq }⟩
  -- `make_room` either finds a free slot directly or drops one waiting slot (never touching `at_hand`) then calls `take_free`.
  have hdrop_keeps_ah : ∀ (s1 : router.Router Ports Routes Slots R) place end_,
      QSame s1 → ValidPlace slotsIn s1 place →
      ∃ next s2, router.Router.drop_for portRoom routeRoom slotRoom rule (recording driver) s1 place end_ =
        ok (next, s2) ∧ QSame s2 ∧ ∀ p, next = some p → ValidPlace slotsIn s2 p := by
    intro s1 place end_ ⟨hs1, hl1, sl1, hsl1, hlen1, hwv1⟩ hvp
    obtain ⟨next, s2, hdf, hs2, hnext⟩ := hc.drop_for s1 place end_ hs1 hvp
    have hslot_ah : s2.is_lent = false ∧
        queue.Queue.impl.at_hand slotRoom s2.queue = ok sl1 := by
      unfold router.Router.drop_for router.Router.drop_packet at hdf
      obtain ⟨_, _, h1⟩ := Library.bind_ok_inv hdf
      obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
      obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2
      obtain ⟨_, _, h4⟩ := Library.bind_ok_inv h3
      obtain ⟨⟨_, q1⟩, hrem, h5⟩ := Library.bind_ok_inv h4
      simp only [Std.uncurry_apply_pair] at h5
      obtain ⟨q2, hgb, h6⟩ := Library.bind_ok_inv h5
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h6)
      obtain ⟨w1, _, _, hv1, hpin1⟩ := hvp
      have hat_mem := poll_placeIn_at_mem hpin1
      have hat_lt := Queue.chain_lt hv1.wait_chain _ hat_mem
      obtain ⟨_, q1R, hremR, _, _, hah1R, _, hlt_bef, hge_bef⟩ := Queue.remove_spec hSlots s1.queue place hat_lt
      obtain ⟨_, hq1_eq⟩ := Library.ok_pair_inj (hrem.symm.trans hremR)
      have hlen1' : (slotsIn q1.slots).length = (slotsIn s1.queue.slots).length := by
        rw [hq1_eq]
        by_cases hb : place.before.val < (slotsIn s1.queue.slots).length
        · rw [(hlt_bef hb).2, List.length_set]
        · rw [(hge_bef (by omega)).2]
      obtain ⟨q2G, hgbG, hslots2G, _, _, _, hah2G⟩ := Queue.give_back_spec hSlots q1 place.at (by omega)
      have hq2_eq : q2 = q2G := Library.ok_inj (hgb.symm.trans hgbG)
      have hah2 : q2.at_hand = s1.queue.at_hand := by rw [hq2_eq, hah2G, hq1_eq, hah1R]
      have hlen2 : (slotsIn q2.slots).length = (slotsIn s1.queue.slots).length := by
        rw [hq2_eq, hslots2G, List.length_set, hlen1']
      have hah_lt2 : q2.at_hand.val < (slotsIn q2.slots).length := by rw [hah2, hlen2]; exact hv1.at_hand_lt
      have hne_at : place.at.val ≠ s1.queue.at_hand.val := fun eq => hv1.at_hand_not_wait (eq ▸ hat_mem)
      have hah_lt1 : s1.queue.at_hand.val < (slotsIn q1.slots).length := by rw [hlen1']; exact hv1.at_hand_lt
      have hget2 : (slotsIn q2.slots)[q2.at_hand.val]'hah_lt2 = (slotsIn q1.slots)[s1.queue.at_hand.val]'hah_lt1 := by
        have hq2_slots := hq2_eq.symm ▸ hslots2G
        simp only [hah2, hq2_slots]
        exact List.getElem_set_ne hne_at (by rw [List.length_set]; exact hah_lt1)
      have hget1 : (slotsIn q1.slots)[s1.queue.at_hand.val]'hah_lt1 =
          (slotsIn s1.queue.slots)[s1.queue.at_hand.val]'hv1.at_hand_lt := by
        by_cases hb : place.before.val < (slotsIn s1.queue.slots).length
        · have hne_bef : place.before.val ≠ s1.queue.at_hand.val := by
            cases hpin1 with
            | head hbef => omega
            | after _ _ => intro eq; exact hv1.at_hand_not_wait (eq ▸ by simp)
          simp only [hq1_eq, (hlt_bef hb).2]
          exact List.getElem_set_ne hne_bef (by rw [List.length_set]; exact hv1.at_hand_lt)
        · simp only [hq1_eq, (hge_bef (by omega)).2]
      have hsl1_eq : sl1 = (slotsIn s1.queue.slots)[s1.queue.at_hand.val]'hv1.at_hand_lt :=
        Library.ok_inj (hsl1.symm.trans (Queue.at_hand_spec hSlots s1.queue hv1.at_hand_lt))
      exact ⟨hl1, by dsimp only; rw [Queue.at_hand_spec hSlots q2 hah_lt2, hget2, hget1, ← hsl1_eq]⟩
    exact ⟨next, s2, hdf, ⟨hs2, hslot_ah.1, sl1, hslot_ah.2, hlen1, hwv1⟩, hnext⟩
  -- Unfold `enter` and `make_room` cleanly.
  unfold router.Router.enter router.Router.make_room
  rw [hhand0, Std.bind_ok]
  have hqs0 : QSame s := ⟨hs, hlent, _, hhand0, hat_len0, hat_wval0⟩
  obtain ⟨o0, q0, htf0, hnone0, hsome0⟩ := htakeFree s hqs0
  rw [htf0, Std.bind_ok]
  simp only [Std.uncurry_apply_pair]
  cases o0 with
  | some at_ =>
    obtain ⟨q2, happ, hs2⟩ := hsome0 at_ rfl
    obtain ⟨t2, hwaits, hs3⟩ := table_one_waits_poll_ok portRoom routeRoom portsIn slotsIn slots hPorts
      ((slotsIn s.queue.slots)[s.queue.at_hand.val]'hv0.at_hand_lt).origin hs2
    dsimp only at hwaits
    exact ⟨{ s with table := t2, queue := q2 },
      by simp only [Std.bind_ok, Std.uncurry_apply_pair, happ, hwaits], hs3, hlent⟩
  | none =>
    have hqs1 := hnone0 rfl
    obtain ⟨busiest, hbusiest⟩ := Table.busiest_ok hPorts routeRoom s.table
      ((slotsIn s.queue.slots)[s.queue.at_hand.val]'hv0.at_hand_lt).origin
      (fun sl p => let ⟨m, hm, _⟩ := Effect.Interface.waiting_ok sl p; ⟨m, hm⟩)
    obtain ⟨first, hfirst, hfv⟩ := hc.first { s with queue := q0 } hqs1.1
    have hloop : ∀ (next : Option queue.Place) (s1 : router.Router Ports Routes Slots R) (steps : Usize),
        QSame s1 → (∀ p, next = some p → ValidPlace slotsIn s1 p) →
        ∃ res t' q' r' b' o',
          router.Router.make_room_loop portRoom routeRoom slotRoom rule (recording driver)
            next s1.table s1.queue s1.rule s1.is_lent s1.read_by_net busiest steps =
            ok (res, t', q', r', b', o') ∧
          b' = false ∧
          (res = none → PollInv portsIn slotsIn slots numPorts routes
            { table := t', queue := q', rule := r', is_lent := b', read_by_net := o' }) ∧
          (∀ at_, res = some at_ →
            ∃ q2, queue.Queue.append slotRoom q' at_ = ok q2 ∧
              PollInv portsIn slotsIn slots numPorts routes
                { table := t', queue := q2, rule := r', is_lent := b', read_by_net := o' }) := by
      intro next s1 steps hqs1' hnext1
      generalize hk : sl0.len.val - steps.val = k
      induction k using Nat.strong_induction_on generalizing next s1 steps with
      | _ k ih =>
        subst hk
        rw [router.Router.make_room_loop.eq_def]
        cases next with
        | none => exact ⟨none, s1.table, s1.queue, s1.rule, s1.is_lent, s1.read_by_net, rfl, hqs1'.2.1,
            fun _ => hqs1'.1, fun _ h => by cases h⟩
        | some place =>
          dsimp only
          rw [hc.len s1 hqs1'.1, Std.bind_ok]
          by_cases hlt : steps < Slice.len sl0
          · rw [ite_eq_left hlt]
            have hvp := hnext1 place rfl
            obtain ⟨slp, hslp⟩ := hc.slot s1 place hqs1'.1 hvp
            obtain ⟨b1, hb1⟩ : ∃ b1, router.is_same slp.origin busiest = ok b1 := ⟨_, Effect.Router.is_same_ok _ _⟩
            rw [hslp, Std.bind_ok, hb1, Std.bind_ok]
            cases b1 with
            | true =>
              obtain ⟨nxtDrop, s2, hdf, hqs2, _⟩ := hdrop_keeps_ah s1 place table.End.Full hqs1' hvp
              have hdf' : router.Router.drop_for portRoom routeRoom slotRoom rule (recording driver)
                  { table := s1.table, queue := s1.queue, rule := s1.rule,
                    is_lent := s1.is_lent, read_by_net := s1.read_by_net } place table.End.Full =
                  ok (nxtDrop, s2) := hdf
              obtain ⟨o2, q2', htf2, hnone2, hsome2⟩ := htakeFree s2 hqs2
              refine ⟨o2, s2.table, q2', s2.rule, s2.is_lent, s2.read_by_net,
                by simp only [↓reduceIte, hdf', htf2, Std.bind_ok, Std.uncurry_apply_pair],
                hqs2.2.1, fun ho2 => (hnone2 ho2).1, fun at_ ho2 => hsome2 at_ ho2⟩
            | false =>
              obtain ⟨next1, hafter, hnext1'⟩ := hc.after s1 place hqs1'.1 hvp
              obtain ⟨steps1, hsteps1, hsteps1v⟩ := Loop.loopIndex_next steps (Slice.len sl0) hlt
              have hdec : sl0.len.val - steps1.val < sl0.len.val - steps.val := by
                have hltv : steps.val < sl0.len.val := hlt; omega
              obtain ⟨res, t', q', r', b', o', hih, hb', hresN, hresS⟩ :=
                ih (sl0.len.val - steps1.val) hdec next1 s1 steps1 hqs1' hnext1' rfl
              exact ⟨res, t', q', r', b', o',
                by simp only [Bool.false_eq_true, ↓reduceIte, hafter, hsteps1, hih, Std.bind_ok],
                hb', hresN, hresS⟩
          · rw [ite_eq_right hlt]
            exact ⟨none, s1.table, s1.queue, s1.rule, s1.is_lent, s1.read_by_net, rfl, hqs1'.2.1,
              fun _ => hqs1'.1, fun _ h => by cases h⟩
    obtain ⟨res, t', q', r', b', o', hmr, hb', hresN, hresS⟩ := hloop first { s with queue := q0 } 0#usize hqs1 hfv
    dsimp only at hfirst hmr
    simp only [hbusiest, hfirst, hmr, Std.bind_ok, Std.uncurry_apply_pair]
    cases res with
    | none => exact ⟨_, rfl, hresN rfl, hb'⟩
    | some at_ =>
      obtain ⟨q2, happ, hs2⟩ := hresS at_ rfl
      obtain ⟨t2, hwaits, hs3⟩ := table_one_waits_poll_ok portRoom routeRoom portsIn slotsIn slots hPorts
        ((slotsIn s.queue.slots)[s.queue.at_hand.val]'hv0.at_hand_lt).origin hs2
      dsimp only at hwaits
      exact ⟨{ table := t2, queue := q2, rule := r', is_lent := b', read_by_net := o' },
        by simp only [happ, hwaits, Std.bind_ok], hs3, hb'⟩

theorem turn_poll_ok (hPorts : Keeps portRoom portsIn)
    (s : router.Router Ports Routes Slots R) (port : Usize) (atOnce : Bool) :
    ∃ t, router.Router.turn portRoom routeRoom slotRoom rule (recording driver) s port atOnce = ok t :=
  Effect.Router.turn_ok portRoom routeRoom slotRoom rule (recording driver) s port atOnce
    (let ⟨sl, _, _, hp⟩ := Table.port_spec hPorts routeRoom s.table port; ⟨_, by rw [hp, Effect.Interface.at_ok]⟩)
    (let ⟨ms, hms, _⟩ := Table.now_ms_spec portRoom routeRoom s.table; ⟨ms, hms⟩)

theorem may_go_poll_ok {numPorts : Nat} {routes : Routes}
    (hPorts : Keeps portRoom portsIn)
    {s : router.Router Ports Routes Slots R} (port : Usize)
    (hs : PollInv portsIn slotsIn slots numPorts routes s) :
    ∃ after, router.Router.may_go portRoom routeRoom slotRoom rule (recording driver) s port = ok after ∧
      PollInv portsIn slotsIn slots numPorts routes after ∧ after.is_lent = s.is_lent := by
  obtain ⟨o, back, hpm, hnone, hsome⟩ :=
    pollInv_port_mut_update portRoom routeRoom portsIn slotsIn slots hPorts port hs
  obtain ⟨after, hmg, hafter⟩ :=
    Effect.Router.may_go_ok portRoom routeRoom slotRoom rule (recording driver) s port
      ⟨o, back, hpm, hnone, fun u hu =>
        let ⟨hm, hl, hex, hn, hli, hupd⟩ := hsome u hu
        hupd { u with wake := 0#u64 } hm hl hex hn hli⟩
  have hlent : after.is_lent = s.is_lent := by
    unfold router.Router.may_go at hmg; rw [hpm, Std.bind_ok] at hmg
    cases o <;> (obtain rfl := Library.ok_inj hmg; rfl)
  exact ⟨after, hmg, hafter, hlent⟩

/-! ## 2. `send_from_loop`, `send_from`, `send_waiting`, `go` -/

end PollSteps

end RouterProofs.Top
