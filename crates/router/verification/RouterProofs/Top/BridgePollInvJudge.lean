import RouterProofs.Top.BridgePollInvChange
import RouterProofs.Effect.Message.AnswerEcho

/-! # `PollInv` totality for `report`, `send_made`, `pass_made`, `pass`, `fail`, `end_waits`, and `run_timers`

Proves `PollInv`-preserving totality for `report`, `send_made`, `pass_made`,
`leave`, `leave_and_tell`, `pass`, `fail`, `end_waits`, and `run_timers`,
together with `ValidPlace` preservation across `pass_made(..., false)` when a
free slot is available (as established by `drop_for` inside `fail`). -/

open Aeneas Aeneas.Std Result Counted fictionet_router fictionet_router.interface RouterAccept

set_option autoImplicit false

namespace RouterProofs.Top

section PollJudge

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

/-! ## 1. `report`, `send_made`, `pass_made` -/

theorem report_poll_ok {numPorts : Nat} {routes : Routes}
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    {s : router.Router Ports Routes Slots R} (from_ : rules.Origin)
    (rep : message.Report) (out : Array U8 1280#usize)
    (hs : PollInv portsIn slotsIn slots numPorts routes s) (hfit : AtHandFit slotRoom s) :
    ∃ o after out', router.Router.report portRoom routeRoom slotRoom rule (recording driver) s from_ rep out =
      ok (o, after, out') ∧
      (∀ len, o = some len → len.val ≤ 1280 ∧ len.val ≤ MTU.val) ∧
      PollInv portsIn slotsIn slots numPorts routes after ∧
      after.queue = s.queue ∧ after.is_lent = s.is_lent ∧ after.read_by_net = s.read_by_net := by
  unfold router.Router.report
  obtain ⟨_, _, hv0, _⟩ := hs.reach.base.queue_valid
  have hhand0 := Queue.at_hand_spec hSlots s.queue hv0.at_hand_lt
  rw [hhand0, Std.bind_ok]
  cases ((slotsIn s.queue.slots)[s.queue.at_hand.val]'hv0.at_hand_lt).is_silent with
  | true => exact ⟨none, s, out, rfl, (fun _ h => nomatch h), hs, rfl, rfl, rfl⟩
  | false =>
    obtain ⟨hlen, _⟩ := hfit.2 _ hhand0
    obtain ⟨octs, hocts, _, _⟩ := Effect.Memory.slot_octets_ok _ hlen
    obtain ⟨o, hread, hreadSpec⟩ := header_read_total octs
    simp only [Bool.false_eq_true, ↓reduceIte, hocts, hread, Std.bind_ok]
    cases o with
    | none => exact ⟨none, s, out, rfl, (fun _ h => nomatch h), hs, rfl, rfl, rfl⟩
    | some seen =>
      obtain ⟨o1, t1, out1, hrep, hbound, hs1⟩ :=
        table_report_poll_ok portRoom routeRoom portsIn routesIn slotsIn slots hPorts hRoutes from_ seen rep out hs
          (hreadSpec seen rfl).1
      exact ⟨o1, { s with table := t1 }, out1, by simp [hrep], hbound, hs1, rfl, rfl, rfl⟩

theorem send_made_poll_ok {numPorts : Nat} {routes : Routes}
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (hRep : Replying rule) (hWork : Working driver) (hPlaces : PollPlacesContract)
    {s : router.Router Ports Routes Slots R} (atOnce : Bool)
    (hs : PollInv portsIn slotsIn slots numPorts routes s) (hfit : AtHandFit slotRoom s) :
    ∃ after, router.Router.send_made portRoom routeRoom slotRoom rule (recording driver) s atOnce = ok after ∧
      PollInv portsIn slotsIn slots numPorts routes after ∧ after.is_lent = false := by
  unfold router.Router.send_made
  obtain ⟨_, _, hv0, _⟩ := hs.reach.base.queue_valid
  have hhand0 := Queue.at_hand_spec hSlots s.queue hv0.at_hand_lt
  obtain ⟨sl, qback, hqmut, _, hqspec⟩ := pollInv_at_hand_mut slotRoom portsIn slotsIn slots hSlots hs
  have hsl_eq : sl = (slotsIn s.queue.slots)[s.queue.at_hand.val]'hv0.at_hand_lt := by
    obtain ⟨_, hmut2, _⟩ := Queue.at_hand_mut_spec hSlots s.queue hv0.at_hand_lt
    exact (Library.ok_pair_inj (hqmut.symm.trans hmut2)).1
  obtain ⟨_, _, hathand1, hs1⟩ := hqspec { sl with time := s.table.now } (fun hc => by rw [hfit.1] at hc; cases hc)
  have hfit1 : AtHandFit slotRoom { s with queue := qback { sl with time := s.table.now } } :=
    ⟨hfit.1, fun sl' hsl' => by
      obtain rfl := Library.ok_inj (hathand1.symm.trans hsl')
      dsimp only; rw [hsl_eq]; exact hfit.2 _ hhand0⟩
  obtain ⟨fate, s2, hjudge, hs2, hfit2, hpass, _⟩ :=
    judge_poll_ok driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
      hPorts hRoutes hSlots hRep hPlaces true hs1 hfit1
  rw [hqmut, Std.bind_ok]
  simp only [Std.uncurry_apply_pair]
  rw [hjudge, Std.bind_ok]
  simp only [Std.uncurry_apply_pair]
  cases fate with
  | Answer _ | Tell _ _ | Drop _ => exact ⟨s2, rfl, hs2, hfit2.1⟩
  | Pass held =>
    obtain ⟨_, hvalid⟩ := hpass held rfl
    exact go_poll_ok driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
      hPorts hSlots hWork hPlaces held atOnce hs2 hfit2.1
      (fun sl' hsl' => ⟨(hfit2.2 sl' hsl').1, (hvalid sl' hsl').2⟩)

theorem pass_made_poll_ok {numPorts : Nat} {routes : Routes}
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (hRep : Replying rule) (hWork : Working driver) (hPlaces : PollPlacesContract)
    {s : router.Router Ports Routes Slots R} (from_ : rules.Origin) (octets : Slice U8) (atOnce : Bool)
    (hs : PollInv portsIn slotsIn slots numPorts routes s) (hlent : s.is_lent = false)
    (hlen : octets.length ≤ MTU.val) (hmax : octets.length ≤ 65575) :
    ∃ after, router.Router.pass_made portRoom routeRoom slotRoom rule (recording driver) s from_ octets atOnce = ok after ∧
      PollInv portsIn slotsIn slots numPorts routes after ∧ after.is_lent = false := by
  unfold router.Router.pass_made
  obtain ⟨sl, qback, hqmut, _, hqspec⟩ := pollInv_at_hand_mut slotRoom portsIn slotsIn slots hSlots hs
  obtain ⟨sl1, hfill, hsl1Len, _, _, _, _, _, _⟩ := Effect.Memory.slot_fill_ok sl octets hlen
  obtain ⟨_, _, hathand1, hs1⟩ := hqspec { sl1 with origin := from_ } (fun hc => by rw [hlent] at hc; cases hc)
  have hfit1 : AtHandFit slotRoom { s with queue := qback { sl1 with origin := from_ } } :=
    ⟨hlent, fun sl' hsl' => by
      obtain rfl := Library.ok_inj (hathand1.symm.trans hsl')
      show sl1.len.val ≤ MTU.val ∧ sl1.len.val ≤ 65575
      rw [hsl1Len]; simpa [Slice.len_val] using ⟨hlen, hmax⟩⟩
  obtain ⟨after, hsm, hsA, hlentA⟩ :=
    send_made_poll_ok driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
      hPorts hRoutes hSlots hRep hWork hPlaces atOnce hs1 hfit1
  exact ⟨after, by simp [hqmut, hfill, hsm], hsA, hlentA⟩

/-! ## 2. `ValidPlace` and link preservation across `pass_made(..., false)` -/

/-- Structural queue equality preserving everything outside the `at_hand` slot. -/
private structure QueueStructEq (q1 q2 : queue.Queue Slots) : Prop where
  len_eq : (slotsIn q2.slots).length = (slotsIn q1.slots).length
  first_eq : q2.first = q1.first
  last_eq : q2.last = q1.last
  free_eq : q2.free = q1.free
  at_hand_eq : q2.at_hand = q1.at_hand
  other_eq : ∀ (j : Nat) (hj1 : j < (slotsIn q1.slots).length) (hj2 : j < (slotsIn q2.slots).length),
    j ≠ q1.at_hand.val → (slotsIn q2.slots)[j]'hj2 = (slotsIn q1.slots)[j]'hj1

private theorem queueStructEq_refl (q : queue.Queue Slots) : QueueStructEq slotsIn q q :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl⟩

private theorem queueStructEq_trans {q1 q2 q3 : queue.Queue Slots}
    (h12 : QueueStructEq slotsIn q1 q2) (h23 : QueueStructEq slotsIn q2 q3) :
    QueueStructEq slotsIn q1 q3 :=
  ⟨h23.len_eq.trans h12.len_eq, h23.first_eq.trans h12.first_eq, h23.last_eq.trans h12.last_eq,
   h23.free_eq.trans h12.free_eq, h23.at_hand_eq.trans h12.at_hand_eq, fun j hj1 hj3 hne =>
    (h23.other_eq j (by rw [h12.len_eq]; exact hj1) hj3 (by rw [h12.at_hand_eq]; exact hne)).trans
      (h12.other_eq j hj1 (by rw [h12.len_eq]; exact hj1) hne)⟩

private theorem queueStructEq_at_hand_mut (hSlots : Keeps slotRoom slotsIn)
    {q : queue.Queue Slots} {sl : memory.Slot MTU} {back : memory.Slot MTU → queue.Queue Slots}
    (hmut : queue.Queue.at_hand_mut slotRoom q = ok (sl, back))
    (hlt : q.at_hand.val < (slotsIn q.slots).length) (v : memory.Slot MTU) :
    QueueStructEq slotsIn q (back v) := by
  obtain ⟨back2, hmut2, hback2⟩ := Queue.at_hand_mut_spec hSlots q hlt
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj (hmut.symm.trans hmut2)
  obtain ⟨hslots, hfirst, hlast, hfree, hah⟩ := hback2 v
  refine ⟨by rw [hslots, List.length_set], hfirst, hlast, hfree, hah, fun j hj1 hj2 hne => ?_⟩
  simp only [hslots]
  exact List.getElem_set_ne hne.symm (by simpa only [hslots] using hj2)

private theorem queueStructEq_validPlace {s1 s2 : router.Router Ports Routes Slots R} {place : queue.Place}
    (hq : QueueStructEq slotsIn s1.queue s2.queue) (_hr : s2.read_by_net = s1.read_by_net)
    (hv2 : ∃ w f, Queue.Valid slotsIn s2.queue s2.read_by_net w f)
    (hvp : ValidPlace slotsIn s1 place) : ValidPlace slotsIn s2 place := by
  obtain ⟨w1, _, w1', hv1, hpin1⟩ := hvp
  obtain ⟨w2, f2, hv2'⟩ := hv2
  have hchain : Queue.Chain (slotsIn s2.queue.slots) s2.queue.first w1 := by
    have haux : ∀ (head : Usize) (xs : List Nat), Queue.Chain (slotsIn s1.queue.slots) head xs →
        s1.queue.at_hand.val ∉ xs → Queue.Chain (slotsIn s2.queue.slots) head xs := by
      intro head xs hc
      induction hc with
      | nil hge => intro _; exact .nil (by rw [hq.len_eq]; exact hge)
      | cons hlt tail ih =>
        intro hnm
        have hne : _ ≠ s1.queue.at_hand.val := fun eq => hnm (eq ▸ List.mem_cons_self ..)
        have hlt2 := hq.len_eq.symm ▸ hlt
        refine .cons hlt2 ?_
        rw [hq.other_eq _ hlt hlt2 hne]
        exact ih (fun hm => hnm (List.mem_cons_of_mem _ hm))
    rw [hq.first_eq]
    exact haux s1.queue.first w1 hv1.wait_chain hv1.at_hand_not_wait
  have hwEq : w2 = w1 := poll_chain_det hv2'.wait_chain hchain
  subst hwEq
  refine ⟨w2, f2, w1', hv2', ?_⟩
  cases hpin1 with
  | head hbef => exact .head (by rw [hq.len_eq]; exact hbef)
  | @after pre suf _ hbef hnext =>
    have hmemBef : place.before.val ∈ pre ++ place.before.val :: place.at.val :: suf := by simp
    have hne : place.before.val ≠ s1.queue.at_hand.val := fun eq => hv1.at_hand_not_wait (eq ▸ hmemBef)
    have hbef2 : place.before.val < (slotsIn s2.queue.slots).length := by rw [hq.len_eq]; exact hbef
    exact .after hbef2 (by rw [hq.other_eq _ hbef hbef2 hne]; exact hnext)

private theorem judge_queueStructEq (hSlots : Keeps slotRoom slotsIn)
    {s after : router.Router Ports Routes Slots R} {isMade : Bool} {fate : table.Fate}
    (hlt : s.queue.at_hand.val < (slotsIn s.queue.slots).length)
    (h : router.Router.judge portRoom routeRoom slotRoom rule (recording driver) s isMade = ok (fate, after)) :
    after.table = s.table ∧ after.read_by_net = s.read_by_net ∧
    QueueStructEq slotsIn s.queue after.queue := by
  have hchg : ∀ (s0 s1 : router.Router Ports Routes Slots R) (flow : flows.Flow) r,
      s0.queue.at_hand.val < (slotsIn s0.queue.slots).length →
      router.Router.change portRoom routeRoom slotRoom rule (recording driver) s0 flow = ok (r, s1) →
      s1.table = s0.table ∧ s1.read_by_net = s0.read_by_net ∧ QueueStructEq slotsIn s0.queue s1.queue := by
    intro s0 s1 flow r hlt0 hc
    unfold router.Router.change at hc
    obtain ⟨_, _, h1⟩ := Library.bind_ok_inv hc
    obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2
    obtain ⟨_, _, h4⟩ := Library.bind_ok_inv h3
    obtain ⟨⟨_, back⟩, hmut, h5⟩ := Library.bind_ok_inv h4
    obtain ⟨⟨_, sl2⟩, _, h6⟩ := Library.bind_ok_inv h5
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h6)
    exact ⟨rfl, rfl, queueStructEq_at_hand_mut slotRoom slotsIn hSlots hmut hlt0 sl2⟩
  have hrec : ∀ (s0 s1 : router.Router Ports Routes Slots R) r,
      s0.queue.at_hand.val < (slotsIn s0.queue.slots).length →
      router.Router.ask_received portRoom routeRoom slotRoom rule (recording driver) s0 = ok (r, s1) →
      s1.table = s0.table ∧ s1.read_by_net = s0.read_by_net ∧ QueueStructEq slotsIn s0.queue s1.queue := by
    intro s0 s1 r hlt0 ha
    unfold router.Router.ask_received at ha
    obtain ⟨_, _, h1⟩ := Library.bind_ok_inv ha
    obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨⟨res, r1, pkt1⟩, _, h3⟩ := Library.bind_ok_inv h2
    simp only [Std.uncurry_apply_pair] at h3
    cases res with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok, Std.bind_ok] at h3
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h3)
      exact ⟨rfl, rfl, queueStructEq_refl slotsIn s0.queue⟩
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, View.changed_eq, Std.bind_ok] at h3
      cases hchP : pkt1.changed with
      | none =>
        rw [hchP] at h3; dsimp only at h3
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h3)
        exact ⟨rfl, rfl, queueStructEq_refl slotsIn s0.queue⟩
      | some flow =>
        rw [hchP] at h3; dsimp only at h3
        exact hchg { s0 with rule := r1 } s1 flow r hlt0 h3
  have hrout : ∀ (s0 s1 : router.Router Ports Routes Slots R) hop hop' r,
      s0.queue.at_hand.val < (slotsIn s0.queue.slots).length →
      router.Router.ask_routed portRoom routeRoom slotRoom rule (recording driver) s0 hop = ok (r, s1, hop') →
      s1.table = s0.table ∧ s1.read_by_net = s0.read_by_net ∧ QueueStructEq slotsIn s0.queue s1.queue := by
    intro s0 s1 hop hop' r hlt0 ha
    unfold router.Router.ask_routed at ha
    obtain ⟨_, _, h1⟩ := Library.bind_ok_inv ha
    obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨⟨res, r1, pkt1, _⟩, _, h3⟩ := Library.bind_ok_inv h2
    simp only [Std.uncurry_apply_pair] at h3
    cases res with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok, Std.bind_ok] at h3
      obtain ⟨_, hEq⟩ := Prod.mk.inj (Library.ok_inj h3)
      obtain ⟨rfl, _⟩ := Prod.mk.inj hEq
      exact ⟨rfl, rfl, queueStructEq_refl slotsIn s0.queue⟩
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, View.changed_eq, Std.bind_ok] at h3
      cases hchP : pkt1.changed with
      | none =>
        rw [hchP] at h3; dsimp only at h3
        obtain ⟨_, hEq⟩ := Prod.mk.inj (Library.ok_inj h3)
        obtain ⟨rfl, _⟩ := Prod.mk.inj hEq
        exact ⟨rfl, rfl, queueStructEq_refl slotsIn s0.queue⟩
      | some flow =>
        rw [hchP] at h3; dsimp only at h3
        obtain ⟨⟨r2, s2⟩, hc, h4⟩ := Library.bind_ok_inv h3
        simp only [Std.uncurry_apply_pair] at h4
        obtain ⟨_, hEq⟩ := Prod.mk.inj (Library.ok_inj h4)
        obtain ⟨hEqS, _⟩ := Prod.mk.inj hEq
        rw [← hEqS]
        exact hchg { s0 with rule := r1 } s2 flow r2 hlt0 hc
  unfold router.Router.judge at h
  obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨⟨r, s1⟩, hr1, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨ht1, hrb1, hq1⟩ := hrec s s1 r hlt hr1
  cases r with
  | Err _ =>
    obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h3); exact ⟨ht1, hrb1, hq1⟩
  | Ok _ =>
    obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2
    obtain ⟨_, _, h4⟩ := Library.bind_ok_inv h3
    obtain ⟨o1, _, h5⟩ := Library.bind_ok_inv h4
    cases o1 with
    | none => obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h5); exact ⟨ht1, hrb1, hq1⟩
    | some _ =>
      obtain ⟨rf, _, h6⟩ := Library.bind_ok_inv h5
      cases rf with
      | Err _ => obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h6); exact ⟨ht1, hrb1, hq1⟩
      | Ok found =>
        have hlt1 : s1.queue.at_hand.val < (slotsIn s1.queue.slots).length := by
          rw [hq1.at_hand_eq, hq1.len_eq]; exact hlt
        obtain ⟨⟨r2, s2, _⟩, hr2, h7⟩ := Library.bind_ok_inv h6
        obtain ⟨ht2, hrb2, hq2⟩ := hrout s1 s2 found.hop _ r2 hlt1 hr2
        cases r2 with
        | Err _ =>
          obtain ⟨_, _, h8⟩ := Library.bind_ok_inv h7
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h8)
          exact ⟨ht2.trans ht1, hrb2.trans hrb1, queueStructEq_trans slotsIn hq1 hq2⟩
        | Ok _ =>
          obtain ⟨_, _, h8⟩ := Library.bind_ok_inv h7
          obtain ⟨_, _, h9⟩ := Library.bind_ok_inv h8
          obtain ⟨o2, _, h10⟩ := Library.bind_ok_inv h9
          cases o2 with
          | none =>
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h10)
            exact ⟨ht2.trans ht1, hrb2.trans hrb1, queueStructEq_trans slotsIn hq1 hq2⟩
          | some _ =>
            obtain ⟨_, _, h11⟩ := Library.bind_ok_inv h10
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h11)
            exact ⟨ht2.trans ht1, hrb2.trans hrb1, queueStructEq_trans slotsIn hq1 hq2⟩

private theorem placeIn_append_tail {q1 q2 : queue.Queue Slots} {at_ : Usize}
    {read : Option Usize} {waiting free waiting' : List Nat} {place : queue.Place}
    (hSlots : Keeps slotRoom slotsIn)
    (hv1 : Queue.Valid slotsIn q1 read waiting free)
    (hlt_free : q1.free.val < (slotsIn q1.slots).length)
    (q1' : queue.Queue Slots)
    (htf : queue.Queue.take_free slotRoom q1 = ok (some at_, q1'))
    (happ : queue.Queue.append slotRoom q1' at_ = ok q2)
    (hpin : Queue.PlaceIn (slotsIn q1.slots) waiting place waiting') :
    Queue.PlaceIn (slotsIn q2.slots) (waiting ++ [q1.at_hand.val]) place (waiting' ++ [q1.at_hand.val]) := by
  obtain ⟨out, q1T, htfT, _, hsomeT⟩ := Queue.take_free_spec hSlots q1
  obtain ⟨hsomeEq, hq1Eq⟩ := hsomeT hlt_free
  obtain ⟨hatEq, hq1'Eq⟩ := Library.ok_pair_inj (htf.symm.trans htfT)
  have hatEq' : at_ = q1.free := Option.some.inj (hatEq.trans hsomeEq)
  subst hatEq'; subst hq1'Eq
  have hq1_slots : slotsIn q1'.slots = slotsIn q1.slots := by rw [hq1Eq]
  have hq1_last : q1'.last = q1.last := by rw [hq1Eq]
  have hq1_ah : q1'.at_hand = q1.at_hand := by rw [hq1Eq]
  obtain ⟨q2A, happA, _, _, _, hlt_last, hge_last⟩ :=
    Queue.append_spec hSlots q1' q1.free (by rw [hq1_ah, hq1_slots]; exact hv1.at_hand_lt)
  obtain rfl := Library.ok_inj (happA.symm.trans happ)
  cases hpin with
  | head hbef =>
    simp only [List.cons_append]
    by_cases hl : q1'.last.val < (slotsIn q1'.slots).length
    · obtain ⟨_, hsl2⟩ := hlt_last hl
      exact .head (by rw [hsl2, List.length_set, List.length_set, hq1_slots]; exact hbef)
    · obtain ⟨_, hsl2⟩ := hge_last (by omega)
      exact .head (by rw [hsl2, List.length_set, hq1_slots]; exact hbef)
  | @after pre suf _ hbef hnext =>
    have hwait_ne : pre ++ place.before.val :: place.at.val :: suf ≠ [] := by simp
    have hlast_lt : q1.last.val < (slotsIn q1.slots).length := by
      have hwl := hv1.wait_last
      cases hwc : pre ++ place.before.val :: place.at.val :: suf with
      | nil => exact absurd hwc hwait_ne
      | cons _ _ => simp only [Queue.LastOf, hwc] at hwl; exact hwl.1
    have hlast_eq : (pre ++ place.before.val :: place.at.val :: suf).getLast? = some q1.last.val := by
      have hwl := hv1.wait_last
      cases hwc : pre ++ place.before.val :: place.at.val :: suf with
      | nil => exact absurd hwc hwait_ne
      | cons _ _ => simp only [Queue.LastOf, hwc] at hwl; exact hwl.2
    have hlast_in_tail : q1.last.val ∈ place.at.val :: suf := by
      have : (place.at.val :: suf).getLast? = some q1.last.val := by
        rw [← hlast_eq]; simp only [List.getLast?_append, List.getLast?_cons_cons]
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]
        rfl
      exact List.mem_of_getLast? this
    have hbef_ne_last : place.before.val ≠ q1.last.val := by
      intro heq
      have hnd := hv1.wait_nodup
      rw [List.nodup_append] at hnd
      have hnd2 := List.nodup_cons.mp hnd.2.1
      exact hnd2.1 (heq ▸ hlast_in_tail)
    have hbef_ne_ah : place.before.val ≠ q1.at_hand.val :=
      fun heq => hv1.at_hand_not_wait (by simp [heq])
    have hl : q1'.last.val < (slotsIn q1'.slots).length := by rw [hq1_last, hq1_slots]; exact hlast_lt
    obtain ⟨_, hsl2⟩ := hlt_last hl
    have hlen2 : (slotsIn q2A.slots).length = (slotsIn q1.slots).length := by
      rw [hsl2, List.length_set, List.length_set, hq1_slots]
    have hbef2 : place.before.val < (slotsIn q2A.slots).length := by rw [hlen2]; exact hbef
    have hget2 : (slotsIn q2A.slots)[place.before.val]'hbef2 = (slotsIn q1.slots)[place.before.val]'hbef := by
      simp only [hsl2, hq1_last, hq1_ah, hq1_slots]
      rw [List.getElem_set_ne hbef_ne_last.symm (by rw [List.length_set, List.length_set]; exact hbef),
          List.getElem_set_ne hbef_ne_ah.symm (by rw [List.length_set]; exact hbef)]
    have hrew : (pre ++ place.before.val :: place.at.val :: suf) ++ [q1.at_hand.val] =
        pre ++ place.before.val :: place.at.val :: (suf ++ [q1.at_hand.val]) := by simp
    have hrew' : (pre ++ place.before.val :: suf) ++ [q1.at_hand.val] =
        pre ++ place.before.val :: (suf ++ [q1.at_hand.val]) := by simp
    rw [hrew, hrew']
    exact .after hbef2 (by rw [hget2]; exact hnext)

theorem pass_made_false_preserves_place {numPorts : Nat} {routes : Routes}
    (hSlots : Keeps slotRoom slotsIn)
    {s after : router.Router Ports Routes Slots R} {from_ : rules.Origin} {octets : Slice U8}
    (hs : PollInv portsIn slotsIn slots numPorts routes s)
    (hfree : s.queue.free.val < (slotsIn s.queue.slots).length)
    (hpm : router.Router.pass_made portRoom routeRoom slotRoom rule (recording driver) s from_ octets false = ok after)
    {place : queue.Place} (hvp : ValidPlace slotsIn s place) :
    ValidPlace slotsIn after place := by
  obtain ⟨_, _, hv0, _⟩ := hs.reach.base.queue_valid
  unfold router.Router.pass_made at hpm
  obtain ⟨⟨sl, qback0⟩, hmut0, h1⟩ := Library.bind_ok_inv hpm
  obtain ⟨sl1, _, h2⟩ := Library.bind_ok_inv h1
  have hqs0 := queueStructEq_at_hand_mut slotRoom slotsIn hSlots hmut0 hv0.at_hand_lt { sl1 with origin := from_ }
  unfold router.Router.send_made at h2
  obtain ⟨⟨sl2, qback1⟩, hmut1, h3⟩ := Library.bind_ok_inv h2
  have hlt1 : (qback0 { sl1 with origin := from_ }).at_hand.val <
      (slotsIn (qback0 { sl1 with origin := from_ }).slots).length := by
    rw [hqs0.at_hand_eq, hqs0.len_eq]; exact hv0.at_hand_lt
  have hqs1 := queueStructEq_at_hand_mut slotRoom slotsIn hSlots hmut1 hlt1 { sl2 with time := s.table.now }
  have hqs01 := queueStructEq_trans slotsIn hqs0 hqs1
  have hlt2 : (qback1 { sl2 with time := s.table.now }).at_hand.val <
      (slotsIn (qback1 { sl2 with time := s.table.now }).slots).length := by
    rw [hqs01.at_hand_eq, hqs01.len_eq]; exact hv0.at_hand_lt
  obtain ⟨⟨fate, sJ⟩, hjudge, h4⟩ := Library.bind_ok_inv h3
  obtain ⟨_, hrbJ, hqsJ⟩ := judge_queueStructEq driver portRoom routeRoom slotRoom slotsIn rule hSlots hlt2 hjudge
  have hqsAll := queueStructEq_trans slotsIn hqs01 hqsJ
  have hvJ : ∃ w f, Queue.Valid slotsIn sJ.queue sJ.read_by_net w f := by
    obtain ⟨w, f, hv, _⟩ := hs.reach.base.queue_valid
    have hch : ∀ head xs, Queue.Chain (slotsIn s.queue.slots) head xs →
        s.queue.at_hand.val ∉ xs → Queue.Chain (slotsIn sJ.queue.slots) head xs := by
      intro head xs hc
      induction hc with
      | nil hge => intro _; exact .nil (by rw [hqsAll.len_eq]; exact hge)
      | cons hlt tail ih =>
        intro hnm
        have hlt' := hqsAll.len_eq.symm ▸ hlt
        refine .cons hlt' ?_
        rw [hqsAll.other_eq _ hlt hlt' (fun eq => hnm (eq ▸ List.mem_cons_self ..))]
        exact ih (fun hm => hnm (List.mem_cons_of_mem _ hm))
    exact ⟨w, f, {
      len_ge_two := by rw [hqsAll.len_eq]; exact hv.len_ge_two
      at_hand_lt := by rw [hqsAll.at_hand_eq, hqsAll.len_eq]; exact hv.at_hand_lt
      wait_chain := by rw [hqsAll.first_eq]; exact hch _ _ hv.wait_chain hv.at_hand_not_wait
      wait_last := by rw [hqsAll.len_eq, hqsAll.last_eq]; exact hv.wait_last
      free_chain := by rw [hqsAll.free_eq]; exact hch _ _ hv.free_chain hv.at_hand_not_free
      wait_nodup := hv.wait_nodup, free_nodup := hv.free_nodup, disjoint_wf := hv.disjoint_wf
      at_hand_not_wait := by rw [hqsAll.at_hand_eq]; exact hv.at_hand_not_wait
      at_hand_not_free := by rw [hqsAll.at_hand_eq]; exact hv.at_hand_not_free
      read_lt := fun r hr => by rw [hqsAll.len_eq]; exact hv.read_lt r (hrbJ ▸ hr)
      read_not_wait := fun r hr => hv.read_not_wait r (hrbJ ▸ hr)
      read_not_free := fun r hr => hv.read_not_free r (hrbJ ▸ hr)
      read_ne_at_hand := fun r hr => by rw [hqsAll.at_hand_eq]; exact hv.read_ne_at_hand r (hrbJ ▸ hr) }⟩
  have hvpJ : ValidPlace slotsIn sJ place := queueStructEq_validPlace slotsIn hqsAll hrbJ hvJ hvp
  cases fate with
  | Answer _ | Tell _ _ | Drop _ => obtain rfl := Library.ok_inj h4; exact hvpJ
  | Pass held =>
    unfold router.Router.go at h4
    obtain ⟨⟨sl3, qback2⟩, hmut2, h5⟩ := Library.bind_ok_inv h4
    simp only [Std.uncurry_apply_pair] at h5
    obtain ⟨wJ, fJ, hvJ'⟩ := hvJ
    have hqs2 := queueStructEq_at_hand_mut slotRoom slotsIn hSlots hmut2 hvJ'.at_hand_lt { sl3 with held }
    let sG : router.Router Ports Routes Slots R := { sJ with queue := qback2 { sl3 with held } }
    have hvG : Queue.Valid slotsIn sG.queue sG.read_by_net wJ fJ := by
      obtain ⟨bk2, hmut2', hbk2⟩ := Queue.valid_at_hand_mut hSlots sJ.queue sJ.read_by_net hvJ'
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj (hmut2.symm.trans hmut2')
      exact (hbk2 { sl3 with held }).2
    have hvpG : ValidPlace slotsIn sG place := queueStructEq_validPlace slotsIn hqs2 rfl ⟨wJ, fJ, hvG⟩ hvpJ
    have hfreeG : sG.queue.free.val < (slotsIn sG.queue.slots).length := by
      rw [hqs2.free_eq, hqs2.len_eq, hqsAll.free_eq, hqsAll.len_eq]; exact hfree
    have henter : ∀ sE, router.Router.enter portRoom routeRoom slotRoom rule (recording driver) sG = ok sE →
        ValidPlace slotsIn sE place := by
      intro sE hE
      unfold router.Router.enter at hE
      obtain ⟨_, _, hE1⟩ := Library.bind_ok_inv hE
      obtain ⟨⟨o, sMR⟩, hMR, hE2⟩ := Library.bind_ok_inv hE1
      unfold router.Router.make_room at hMR
      obtain ⟨⟨oTF, qTF⟩, htf, hMR1⟩ := Library.bind_ok_inv hMR
      obtain ⟨outT, qT, htfT, _, hsomeT⟩ := Queue.take_free_spec hSlots sG.queue
      obtain ⟨hEqOut, hEqQ⟩ := Library.ok_pair_inj (htf.symm.trans htfT)
      obtain ⟨hsomeEq, _⟩ := hsomeT hfreeG
      have hoTF : oTF = some sG.queue.free := hEqOut.trans hsomeEq
      subst hoTF
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hMR1)
      obtain ⟨q2, happ, hE3⟩ := Library.bind_ok_inv hE2
      obtain ⟨_, _, hE4⟩ := Library.bind_ok_inv hE3
      obtain rfl := Library.ok_inj hE4
      obtain ⟨outV, qV, htfV, _, hsomeV⟩ := Queue.valid_take_free_append hSlots sG.queue sG.read_by_net hvG
      obtain ⟨hEqV, hEqQV⟩ := Library.ok_pair_inj (htf.symm.trans htfV)
      obtain ⟨q2V, freeRest, happV, _, hv2V⟩ := hsomeV sG.queue.free hEqV.symm
      obtain rfl := Library.ok_inj (happ.symm.trans (hEqQV ▸ happV))
      obtain ⟨wG, _, wG', hvG2, hpinG⟩ := hvpG
      have hwEq : wG = wJ := poll_chain_det hvG2.wait_chain hvG.wait_chain
      subst hwEq
      exact ⟨wG ++ [sG.queue.at_hand.val], freeRest, wG' ++ [sG.queue.at_hand.val], hv2V,
        placeIn_append_tail slotRoom slotsIn hSlots hvG hfreeG qTF htf happ hpinG⟩
    cases hhop : held.hop with
    | Host =>
      rw [hhop] at h5; dsimp only at h5
      exact henter after h5
    | Port port _ =>
      rw [hhop] at h5; dsimp only at h5
      obtain ⟨t, ht, h6⟩ := Library.bind_ok_inv h5
      have htLater : t = router.Turn.Later := by
        unfold router.Router.turn at ht
        obtain ⟨o, _, ht1⟩ := Library.bind_ok_inv ht
        cases o with
        | none => exact (Library.ok_inj ht1).symm
        | some _ => simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at ht1; exact (Library.ok_inj ht1).symm
      subst htLater
      dsimp only at h6
      obtain ⟨sE, hE, h7⟩ := Library.bind_ok_inv h6
      have hvpE := henter sE hE
      unfold router.Router.may_go at h7
      obtain ⟨⟨oM, _⟩, _, h8⟩ := Library.bind_ok_inv h7
      simp only [Std.uncurry_apply_pair] at h8
      cases oM with
      | none => obtain rfl := Library.ok_inj h8; exact hvpE
      | some _ => obtain rfl := Library.ok_inj h8; exact hvpE

/-! ## 3. `leave`, `leave_and_tell`, `pass`, `fail`, `end_waits`, `run_timers` -/

theorem leave_poll_ok {numPorts : Nat} {routes : Routes}
    (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    (hWork : Working driver) (hPlaces : PollPlacesContract)
    {s : router.Router Ports Routes Slots R} (from_ : rules.Origin) (held : memory.Held) (atOnce : Bool)
    (hs : PollInv portsIn slotsIn slots numPorts routes s) (hfit : AtHandFit slotRoom s)
    (hv4o : AtHandV4Opts slotRoom s)
    (hge9 : ∀ sl, queue.Queue.impl.at_hand slotRoom s.queue = ok sl → 9 ≤ sl.len.val)
    (hvalid : ∀ sl, queue.Queue.impl.at_hand slotRoom s.queue = ok sl → WaitingSlotValid { sl with held }) :
    ∃ after, router.Router.leave portRoom routeRoom slotRoom rule (recording driver) s from_ held atOnce = ok after ∧
      PollInv portsIn slotsIn slots numPorts routes after ∧ after.is_lent = false := by
  unfold router.Router.leave
  cases from_ with
  | Host =>
    simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
    exact go_poll_ok driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
      hPorts hSlots hWork hPlaces held atOnce hs hfit.1 (fun sl hsl => ⟨(hfit.2 sl hsl).1, hvalid sl hsl⟩)
  | Port p =>
    cases held.hop with
    | Host =>
      simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
      exact go_poll_ok driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
        hPorts hSlots hWork hPlaces held atOnce hs hfit.1 (fun sl hsl => ⟨(hfit.2 sl hsl).1, hvalid sl hsl⟩)
    | Port a b =>
      simp only [Std.bind_ok, ↓reduceIte]
      obtain ⟨_, _, hv0, _⟩ := hs.reach.base.queue_valid
      have hhand0 := Queue.at_hand_spec hSlots s.queue hv0.at_hand_lt
      have hge9_0 : 9 ≤ ((slotsIn s.queue.slots)[s.queue.at_hand.val]'hv0.at_hand_lt).len.val := hge9 _ hhand0
      have hvalid0 : WaitingSlotValid { (slotsIn s.queue.slots)[s.queue.at_hand.val]'hv0.at_hand_lt with held } :=
        hvalid _ hhand0
      have hgo_a_hop : ∃ s1, router.Router.go_a_hop portRoom routeRoom slotRoom rule (recording driver)
            s (.Port p) (.Port a b) = ok s1 ∧
          PollInv portsIn slotsIn slots numPorts routes s1 ∧ s1.is_lent = false ∧
          ∀ sl1, queue.Queue.impl.at_hand slotRoom s1.queue = ok sl1 →
            sl1.len = ((slotsIn s.queue.slots)[s.queue.at_hand.val]'hv0.at_hand_lt).len ∧
            sl1.octets.val[0]! = ((slotsIn s.queue.slots)[s.queue.at_hand.val]'hv0.at_hand_lt).octets.val[0]! := by
        by_cases hv4 : ((slotsIn s.queue.slots)[s.queue.at_hand.val]'hv0.at_hand_lt).octets.val[0]!.val / 16 = 4
        · have h20_0 : 20 ≤ ((slotsIn s.queue.slots)[s.queue.at_hand.val]'hv0.at_hand_lt).len.val := by
            have := hvalid0.v4_valid hv4; dsimp only at this; omega
          obtain ⟨s1, hgh, hs1, hl1, hmeta1⟩ :=
            go_a_hop_poll_ok driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
              hPorts hSlots (.Port p) (.Port a b) hs hfit.1 hfit hv4o
              (fun sl' hsl' => by obtain rfl := Library.ok_inj (hhand0.symm.trans hsl'); exact h20_0)
          exact ⟨s1, hgh, hs1, hl1, fun sl1 hsl1 =>
            let hm := hmeta1 _ _ hhand0 hsl1; ⟨hm.1, hm.2.1⟩⟩
        · obtain ⟨sl, qback, hqmut, _, hqspec⟩ := pollInv_at_hand_mut slotRoom portsIn slotsIn slots hSlots hs
          have hsl_eq : sl = (slotsIn s.queue.slots)[s.queue.at_hand.val]'hv0.at_hand_lt := by
            obtain ⟨_, hmut2, _⟩ := Queue.at_hand_mut_spec hSlots s.queue hv0.at_hand_lt
            exact (Library.ok_pair_inj (hqmut.symm.trans hmut2)).1
          obtain ⟨hlen_sl, _⟩ := hfit.2 _ hhand0
          obtain ⟨octs, oback, homut, hoctsVal, hoctsLen, hoback⟩ :=
            Effect.Memory.slot_octets_mut_ok sl (hsl_eq ▸ hlen_sl)
          have h9_sl : 9 ≤ sl.len.val := hsl_eq ▸ hge9_0
          have hb0_octs : octs.val[0]! = sl.octets.val[0]! := by
            rw [hoctsVal]; simp only [List.getElem!_eq_getElem?_getD]
            rw [List.getElem?_take_of_lt (by omega : 0 < sl.len.val)]
          have h0u : (0#usize).val = 0 := by decide
          have h7u : (7#usize).val = 7 := by decide
          obtain ⟨b0, hb0, hb0get⟩ := Library.ok_of_spec (Slice.index_usize_spec octs 0#usize (by omega))
          obtain ⟨ver, hver, hverv, _⟩ := Library.ok_of_spec
            (U8.ShiftRight_IScalar_spec (x := b0) (y := 4#i32) (by decide) (by decide))
          have hver_eq : ver.val = sl.octets.val[0]!.val / 16 := by
            have h16 : 2 ^ (4#i32).toNat = 16 := by decide
            rw [hverv, hb0get, ← getElem!_pos octs.val (0#usize).val (by show (0#usize).val < octs.length; omega),
              h0u, hb0_octs, Nat.shiftRight_eq_div_pow, h16]
          have hne4 : (ver != 4#u8) = true := by
            by_contra h
            have heq : ver.val = 4 := by simpa using h
            exact hv4 (by rw [← hsl_eq, ← hver_eq]; exact heq)
          obtain ⟨b7, hb7, -⟩ := Library.ok_of_spec (Slice.index_usize_spec octs 7#usize (by omega))
          obtain ⟨octs1, hupd, hupdVal⟩ := Library.ok_of_spec
            (Slice.update_spec octs 7#usize (core.num.U8.saturating_sub b7 1#u8) (by omega))
          have ho1len : octs1.length = octs.length := by rw [Slice.length, hupdVal, Slice.set_val_eq, List.length_set]
          have ho1b0 : octs1.val[0]! = octs.val[0]! := by
            rw [hupdVal, Slice.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega),
              ← List.getElem!_eq_getElem?_getD]
          obtain ⟨htake', hlenOb, _, _, _, _, _⟩ := hoback octs1 (ho1len.trans hoctsLen)
          obtain ⟨_, _, hathand', hs'⟩ := hqspec (oback octs1) (fun hc => by rw [hfit.1] at hc; cases hc)
          refine ⟨{ s with queue := qback (oback octs1) }, ?_, hs', hfit.1, fun sl1 hsl1 => ?_⟩
          · unfold router.Router.go_a_hop
            simp only [hqmut, homut, hb0, hver, hne4, ↓reduceIte, hb7, Std.lift, hupd,
              Std.bind_ok, Std.uncurry_apply_pair]
          · obtain rfl := Library.ok_inj (hathand'.symm.trans hsl1)
            have h0eq : (oback octs1).octets.val[0]! = sl.octets.val[0]! := by
              have h1 : ((oback octs1).octets.val.take sl.len.val)[0]! = octs1.val[0]! := by rw [htake']
              rw [← hb0_octs, ← ho1b0, ← h1]
              simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : 0 < sl.len.val)]
            exact ⟨hlenOb.trans (congrArg memory.Slot.len hsl_eq),
              h0eq.trans (congrArg (fun x : memory.Slot MTU => x.octets.val[0]!) hsl_eq)⟩
      obtain ⟨s1, hgh, hs1, hl1, hmeta1⟩ := hgo_a_hop
      obtain ⟨after, hgo, hsA, hlentA⟩ :=
        go_poll_ok driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
          hPorts hSlots hWork hPlaces held atOnce hs1 hl1 (fun sl1 hsl1 => by
            obtain ⟨hlEq, hb0Eq⟩ := hmeta1 sl1 hsl1
            exact ⟨by rw [hlEq]; exact (hfit.2 _ hhand0).1,
              { len_pos := by dsimp only; rw [hlEq]; exact hvalid0.len_pos
                len_le_max := by dsimp only; rw [hlEq]; exact hvalid0.len_le_max
                v4_valid := fun h => by dsimp only at h ⊢; rw [hb0Eq, hlEq]; exact hvalid0.v4_valid (hb0Eq ▸ h)
                v4_hop_v4 := fun h => by dsimp only at h ⊢; exact hvalid0.v4_hop_v4 (hb0Eq ▸ h)
                non4_sent := fun h => by dsimp only at h ⊢; exact hvalid0.non4_sent (hb0Eq ▸ h) }⟩)
      exact ⟨after, by rw [hgh, Std.bind_ok, hgo], hsA, hlentA⟩

private theorem array_1280_range_to_ok (a : Array U8 1280#usize) (len : Usize) (h : len.val ≤ 1280) :
    ∃ s, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U8)) a { «end» := len } = ok s ∧
      s.length = len.val := by
  have hl : len.val ≤ a.to_slice.length := by simp [Array.to_slice, Slice.length, a.property]; omega
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index, hl, ↓reduceIte]
  exact ⟨_, rfl, by simp [Array.to_slice, Slice.length, List.slice, a.property, Nat.min_eq_left h]⟩

theorem leave_and_tell_poll_ok {numPorts : Nat} {routes : Routes}
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (hRep : Replying rule) (hWork : Working driver) (hPlaces : PollPlacesContract)
    {s : router.Router Ports Routes Slots R} (from_ : rules.Origin) (held : memory.Held)
    (better : message.Neighbor) (atOnce : Bool)
    (hs : PollInv portsIn slotsIn slots numPorts routes s) (hfit : AtHandFit slotRoom s)
    (hv4o : AtHandV4Opts slotRoom s)
    (hge9 : ∀ sl, queue.Queue.impl.at_hand slotRoom s.queue = ok sl → 9 ≤ sl.len.val)
    (hvalid : ∀ sl, queue.Queue.impl.at_hand slotRoom s.queue = ok sl → WaitingSlotValid { sl with held }) :
    ∃ after, router.Router.leave_and_tell portRoom routeRoom slotRoom rule (recording driver)
      s from_ held better atOnce = ok after ∧
      PollInv portsIn slotsIn slots numPorts routes after ∧ after.is_lent = false := by
  unfold router.Router.leave_and_tell
  obtain ⟨told, s1, out, hrep, hbound, hs1, hq1, hlent1, _⟩ :=
    report_poll_ok driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
      hPorts hRoutes hSlots from_ (.Redirect better) message.NOTHING hs hfit
  have hfit1 : AtHandFit slotRoom s1 := ⟨hlent1.trans hfit.1, by simpa only [hq1] using hfit.2⟩
  have hv4o1 : AtHandV4Opts slotRoom s1 := by simpa only [AtHandV4Opts, hq1] using hv4o
  have hge9_1 : ∀ sl, queue.Queue.impl.at_hand slotRoom s1.queue = ok sl → 9 ≤ sl.len.val := by
    simpa only [hq1] using hge9
  have hval1 : ∀ sl, queue.Queue.impl.at_hand slotRoom s1.queue = ok sl → WaitingSlotValid { sl with held } := by
    simpa only [hq1] using hvalid
  obtain ⟨s2, hlv, hs2, hlent2⟩ :=
    leave_poll_ok driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
      hPorts hSlots hWork hPlaces from_ held atOnce hs1 hfit1 hv4o1 hge9_1 hval1
  rw [hrep, Std.bind_ok]
  simp only [Std.uncurry_apply_pair]
  rw [hlv, Std.bind_ok]
  cases told with
  | none => exact ⟨s2, rfl, hs2, hlent2⟩
  | some len =>
    obtain ⟨hlen1280, hlenMtu⟩ := hbound len rfl
    obtain ⟨octs, hidx, hoctLen⟩ := array_1280_range_to_ok out len hlen1280
    obtain ⟨s3, hpm, hs3, hlent3⟩ :=
      pass_made_poll_ok driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
        hPorts hRoutes hSlots hRep hWork hPlaces from_ octs atOnce hs2 hlent2
        (by rw [hoctLen]; exact hlenMtu) (by omega)
    exact ⟨s3, by simp [hidx, hpm], hs3, hlent3⟩

theorem pass_poll_ok {numPorts : Nat} {routes : Routes}
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (hRep : Replying rule) (hWork : Working driver) (hPlaces : PollPlacesContract)
    {s : router.Router Ports Routes Slots R} (atOnce : Bool)
    (hs : PollInv portsIn slotsIn slots numPorts routes s) (hfit : AtHandFit slotRoom s) :
    ∃ after, router.Router.pass portRoom routeRoom slotRoom rule (recording driver) s atOnce = ok after ∧
      PollInv portsIn slotsIn slots numPorts routes after ∧ after.is_lent = false := by
  unfold router.Router.pass
  obtain ⟨_, _, hv0, _⟩ := hs.reach.base.queue_valid
  have hhand0 := Queue.at_hand_spec hSlots s.queue hv0.at_hand_lt
  obtain ⟨fate, s1, hjudge, hs1, hfit1, hpass, hans⟩ :=
    judge_poll_ok driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
      hPorts hRoutes hSlots hRep hPlaces false hs hfit
  rw [hhand0, Std.bind_ok, hjudge, Std.bind_ok]
  simp only [Std.uncurry_apply_pair]
  set orig := ((slotsIn s.queue.slots)[s.queue.at_hand.val]'hv0.at_hand_lt).origin
  cases fate with
  | Pass held =>
    dsimp only
    obtain ⟨hv4o1, hval1⟩ := hpass held rfl
    obtain ⟨_, _, hv1, _⟩ := hs1.reach.base.queue_valid
    have hhand1 := Queue.at_hand_spec hSlots s1.queue hv1.at_hand_lt
    obtain ⟨hlen1, _⟩ := hfit1.2 _ hhand1
    obtain ⟨octs1, hocts1, _, _⟩ := Effect.Memory.slot_octets_ok _ hlen1
    obtain ⟨o1, hread1, hread1Spec⟩ := header_read_total octs1
    obtain ⟨ob, hob⟩ : ∃ ob, router.Router.better_hop portRoom routeRoom slotRoom rule (recording driver)
        s1 orig held.hop = ok ob := by
      unfold router.Router.better_hop
      rw [hhand1, Std.bind_ok, hocts1, Std.bind_ok, hread1, Std.bind_ok]
      cases o1 with
      | none => exact ⟨none, rfl⟩
      | some seen1 =>
        exact table_better_hop_poll_ok portRoom routeRoom portsIn hPorts hPlaces s1.table orig seen1 held.hop
          hs1.reach.base.ports_inv (hread1Spec seen1 rfl).1
    rw [hob, Std.bind_ok]
    cases ob with
    | none =>
      exact leave_poll_ok driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
        hPorts hSlots hWork hPlaces orig held atOnce hs1 hfit1 hv4o1
        (fun sl hsl => (hval1 sl hsl).1) (fun sl hsl => (hval1 sl hsl).2)
    | some better =>
      exact leave_and_tell_poll_ok driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
        hPorts hRoutes hSlots hRep hWork hPlaces orig held better atOnce hs1 hfit1 hv4o1
        (fun sl hsl => (hval1 sl hsl).1) (fun sl hsl => (hval1 sl hsl).2)
  | Answer me =>
    let id := core.num.U16.wrapping_add s1.table.identification 1#u16
    obtain ⟨_, _, hv1, _⟩ := hs1.reach.base.queue_valid
    have hhand1 := Queue.at_hand_spec hSlots s1.queue hv1.at_hand_lt
    obtain ⟨hlen1, hmax1⟩ := hfit1.2 _ hhand1
    obtain ⟨h4len, h6len⟩ := hans me rfl _ hhand1
    obtain ⟨sl2, qback, hqmut, _, hqspec⟩ := pollInv_at_hand_mut slotRoom portsIn slotsIn slots hSlots hs1
    have hsl2_eq : sl2 = (slotsIn s1.queue.slots)[s1.queue.at_hand.val]'hv1.at_hand_lt := by
      obtain ⟨_, hmut2, _⟩ := Queue.at_hand_mut_spec hSlots s1.queue hv1.at_hand_lt
      exact (Library.ok_pair_inj (hqmut.symm.trans hmut2)).1
    obtain ⟨s3, oback, homut, _, hs3len, hoback⟩ := Effect.Memory.slot_octets_mut_ok sl2 (hsl2_eq ▸ hlen1)
    obtain ⟨s4, hech, hs4len⟩ := Library.ok_of_spec (Effect.Message.answer_echo_spec s3 me id
      (fun h => by rw [hs3len, hsl2_eq]; exact h4len h)
      (fun h _ => by rw [hs3len, hsl2_eq]; exact h6len h))
    obtain ⟨_, hsl4len, _, _, _, _, _⟩ := hoback s4 (hs4len.trans hs3len)
    obtain ⟨_, _, hathand2, hs2q⟩ := hqspec (oback s4) (fun hc => by rw [hfit1.1] at hc; cases hc)
    have hs2 : PollInv portsIn slotsIn slots numPorts routes
        { s1 with table := { s1.table with identification := id }, queue := qback (oback s4) } :=
      pollInv_with_ports_only_meta portsIn slotsIn slots hs2q (Table.portsOnlyMeta_refl _) rfl rfl
        hs2q.reach.host_limit_le hs2q.reach.port_limit_le
    have hfit2 : AtHandFit slotRoom
        { s1 with table := { s1.table with identification := id }, queue := qback (oback s4) } :=
      ⟨hfit1.1, fun sl' hsl' => by
        obtain rfl := Library.ok_inj (hathand2.symm.trans hsl')
        rw [hsl4len, hsl2_eq]; exact ⟨hlen1, hmax1⟩⟩
    obtain ⟨after, hsm, hsA, hlentA⟩ :=
      send_made_poll_ok driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
        hPorts hRoutes hSlots hRep hWork hPlaces atOnce hs2 hfit2
    exact ⟨after, by simp [Std.lift, id, hqmut, homut, hech, hsm], hsA, hlentA⟩
  | Tell end_ rep =>
    dsimp only
    obtain ⟨t1, hcnt, hs1'⟩ := table_count_poll_ok portRoom routeRoom portsIn slotsIn slots hPorts orig end_ hs1
    have hfit1' : AtHandFit slotRoom { s1 with table := t1 } := hfit1
    obtain ⟨o, s2, out, hrep, hbound, hs2, _, hlent2, _⟩ :=
      report_poll_ok driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
        hPorts hRoutes hSlots orig rep message.NOTHING hs1' hfit1'
    rw [hcnt, Std.bind_ok, hrep, Std.bind_ok]
    simp only [Std.uncurry_apply_pair]
    cases o with
    | none => exact ⟨s2, rfl, hs2, hlent2.trans hfit1.1⟩
    | some len =>
      obtain ⟨hlen1280, hlenMtu⟩ := hbound len rfl
      obtain ⟨octs, hidx, hoctLen⟩ := array_1280_range_to_ok out len hlen1280
      obtain ⟨s3, hpm, hs3, hlent3⟩ :=
        pass_made_poll_ok driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
          hPorts hRoutes hSlots hRep hWork hPlaces orig octs atOnce hs2 (hlent2.trans hfit1.1)
          (by rw [hoctLen]; exact hlenMtu) (by omega)
      exact ⟨s3, by simp [hidx, hpm], hs3, hlent3⟩
  | Drop end_ =>
    obtain ⟨t1, hcnt, hs1'⟩ := table_count_poll_ok portRoom routeRoom portsIn slotsIn slots hPorts orig end_ hs1
    exact ⟨{ s1 with table := t1 }, by simp [hcnt], hs1', hfit1.1⟩

end PollJudge

end RouterProofs.Top
