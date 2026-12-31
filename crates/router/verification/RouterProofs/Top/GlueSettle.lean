import RouterProofs.Top.GlueSettleQuietOps
import RouterProofs.Effect.Router.PollSettleBase

/-! # Router `RouterLink` settling contract and `PlacesLinkExtra` proofs

Defines `PlacesTimersSettled` and discharges all 11 settling obligations of
`PlacesSettleLinkContract` (carrying `ExtraSettleInv` alongside `PlacesLinkInv`
on `unanswered_none`/`unanswered_some`) together with both `PlacesLinkExtra`
properties (`hint_at_lt` and `due_sound`) from `PlacesLinkInv ∧ ExtraSettleInv`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link
open RouterProofs.Effect.Interface (PlacesLinkInv)

open RouterProofs.Effect.Places (PLink)

set_option autoImplicit false

namespace RouterProofs.Top

/-- Settling state carried between `Used::unanswered = none` and `send_own` / `send_from`
for `RouterLink` links. -/
structure PlacesTimersSettled (ms : Nat) (l : PLink) : Prop where
  inv : PlacesLinkInv l
  extra : ExtraSettleInv l
  now_le : l.now.val ≤ ms
  now_lt_max : ms < U64.max - 1
  owed_up_zero : l.owed_up_len.val = 0
  nd_quiet : NdTimersQuiet ms l
  arp_quiet : ArpQuietAt ms l

/-! ## 1. `PlacesLinkExtra` properties from `PlacesLinkInv ∧ ExtraSettleInv` -/

/-- `neighbour_hint.at < 8` under `ExtraSettleInv`. -/
theorem places_extra_hint_at_lt {l : PLink} (hextra : ExtraSettleInv l) :
    l.neighbour_hint.at.val < 8 :=
  hextra.hint_at_lt

/-- `due` soundness under `PlacesLinkInv ∧ ExtraSettleInv`: for any `t` with
`l.now ≤ t < l.due`, no DAD, NS, or RS frame is ready. -/
theorem places_extra_due_sound {l : PLink} {t : U64}
    (hinv : PlacesLinkInv l) (hextra : ExtraSettleInv l)
    (hge : l.now ≤ t) (hlt : t < l.due) :
    discovery.Link.ready_dad Effect.Places.placesMem l t = ok l.nd.own_len ∧
    discovery.Link.ready_ns Effect.Places.placesMem l t = ok 8#usize ∧
    discovery.Link.ready_rs Effect.Places.placesMem l t = ok false :=
  places_due_sound_of_le_now hinv hextra hge hlt

/-! ## 2. All 11 settling obligations on `RouterLink` -/

private theorem places_pull_not_taken {s s' : PLink} {now : U64}
    (h : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      Effect.Places.placesMem s now = ok (.Taken, s')) : False := by
  by_cases hq : LinkEffect.Quiet s now
  · rw [LinkEffect.pull_quiet Effect.Places.placesMem hq] at h
    cases (Library.ok_pair_inj h).1
  · rw [LinkEffect.pull_busy Effect.Places.placesMem hq] at h
    cases (LinkEffect.pull_owed_effect Effect.Places.placesMem s now .Taken s').mp h

private theorem places_pull_nothing_settled {s s' : PLink} {ms : U64}
    (hinv : PlacesLinkInv s) (hextra : ExtraSettleInv s)
    (hnow_le : s.now.val ≤ ms.val) (hlt : ms.val < U64.max - 1)
    (h : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      Effect.Places.placesMem s ms = ok (.Nothing, s')) :
    PlacesTimersSettled ms.val s' := by
  by_cases hq : LinkEffect.Quiet s ms
  · rw [LinkEffect.pull_quiet Effect.Places.placesMem hq] at h
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj h
    simp only [LinkEffect.Quiet, Bool.and_eq_true, decide_eq_true_eq] at hq
    refine {
      inv := hinv
      extra := hextra
      now_le := hnow_le
      now_lt_max := hlt
      owed_up_zero := congrArg UScalar.val hq.1.1
      nd_quiet := ndTimersQuiet_of_lt_due hextra hq.1.2
      arp_quiet := by
        by_cases h0 : s.addresses_len = 0#usize
        · exact Or.inl ⟨h0, hq.2⟩
        · exact Or.inr (arpFailQuiet_of_lt_arp_due hextra hnow_le h0 hq.2) }
  · rw [LinkEffect.pull_busy Effect.Places.placesMem hq] at h
    obtain ⟨s2, htim, harp, hup0⟩ := LinkEffect.pull_owed_nothing Effect.Places.placesMem s ms h
    have hs1_now : (LinkEffect.advancedLink s ms).now.val = ms.val := by
      rw [LinkEffect.advancedLink, LinkEffect.advancedNow_val]; omega
    have hi1 : PlacesLinkInv (LinkEffect.advancedLink s ms) := placesLinkInv_copy hinv
    have hx1 : ExtraSettleInv (LinkEffect.advancedLink s ms) := extraSettleInv_advancedLink hextra
    have h2 : PlacesLinkInv s2 ∧ ExtraSettleInv s2 ∧ s2.now.val = ms.val ∧
        (s2.owed_up_len.val = 0 → NdTimersQuiet ms.val s2) := by
      by_cases hge : (LinkEffect.advancedLink s ms).now ≥ (LinkEffect.advancedLink s ms).due
      · rw [ite_eq_left hge] at htim
        obtain ⟨hi2, hn2⟩ := places_timers_inv hi1 htim
        obtain ⟨hx2, _, _, hq2⟩ := places_timers_extra_inv hi1 hx1 htim
        exact ⟨hi2, hx2, by rw [hn2, hs1_now], fun h0 => hs1_now ▸ hq2 (by omega) h0⟩
      · rw [ite_eq_right hge] at htim; obtain rfl := Library.ok_inj htim
        have hlt_due : ms.val < (LinkEffect.advancedLink s ms).due.val := by
          have : ¬ (LinkEffect.advancedLink s ms).due.val ≤ (LinkEffect.advancedLink s ms).now.val := hge
          omega
        exact ⟨hi1, hx1, hs1_now, fun _ => ndTimersQuiet_of_lt_due hx1 hlt_due⟩
    have hup0v : s'.owed_up_len.val = 0 := congrArg UScalar.val hup0
    by_cases hge_a : (LinkEffect.advancedLink s ms).now ≥ s2.arp_due
    · rw [ite_eq_left hge_a] at harp
      unfold Link.fail_due_arp at harp
      obtain ⟨hge_up, _, _, hzero⟩ :=
        places_fail_due_arp_loop_spec (LinkEffect.advancedLink s ms).now 8 s2 s' 0#usize rfl (by decide)
          h2.1 h2.2.1.arp_sent_le harp
      obtain ⟨rfl, hno_fail⟩ := hzero hup0v
      refine {
        inv := h2.1
        extra := h2.2.1
        now_le := by omega
        now_lt_max := hlt
        owed_up_zero := hup0v
        nd_quiet := h2.2.2.2 hup0v
        arp_quiet := Or.inr fun t ht j hj n hget hp h3 hsp => by
          have hteq : t = (LinkEffect.advancedLink s ms).now := UScalar.eq_of_val_eq (by omega)
          subst hteq
          have := hno_fail j (Nat.zero_le _) hj n hget hp h3 hsp
          omega }
    · rw [ite_eq_right hge_a] at harp; obtain rfl := Library.ok_inj harp
      have hlt_arp : ms.val < s2.arp_due.val := by
        have : ¬ s2.arp_due.val ≤ (LinkEffect.advancedLink s ms).now.val := hge_a
        omega
      refine {
        inv := h2.1
        extra := h2.2.1
        now_le := by omega
        now_lt_max := hlt
        owed_up_zero := hup0v
        nd_quiet := h2.2.2.2 hup0v
        arp_quiet := by
          by_cases h0 : s2.addresses_len = 0#usize
          · exact Or.inl ⟨h0, hlt_arp⟩
          · exact Or.inr (arpFailQuiet_of_lt_arp_due h2.2.1 (by omega) h0 hlt_arp) }

private theorem places_pull_now_le {s s' : PLink} {ms : U64} {p}
    (hinv : PlacesLinkInv s) (hnow_le : s.now.val ≤ ms.val)
    (h : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      Effect.Places.placesMem s ms = ok (p, s')) :
    s'.now.val ≤ ms.val := by
  by_cases hq : LinkEffect.Quiet s ms
  · rw [LinkEffect.pull_quiet Effect.Places.placesMem hq] at h
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj h; exact hnow_le
  · rw [LinkEffect.pull_busy Effect.Places.placesMem hq] at h
    have hadv_le : (LinkEffect.advancedLink s ms).now.val ≤ ms.val := by
      rw [LinkEffect.advancedLink, LinkEffect.advancedNow_val]; omega
    have hsw_now : ∀ {timed swept}, LinkEffect.Swept Effect.Places.placesMem s ms timed swept →
        swept.now = (LinkEffect.advancedLink s ms).now := by
      intro timed swept passes
      have ht : timed.now = (LinkEffect.advancedLink s ms).now := by
        have h1 := passes.timers; split at h1
        · exact (places_timers_inv (placesLinkInv_copy hinv) h1).2
        · obtain rfl := Library.ok_inj h1; rfl
      have ha := passes.arp; split at ha
      · rw [LinkEffect.fail_due_arp_frame Effect.Places.placesMem ha]; exact ht
      · obtain rfl := Library.ok_inj ha; exact ht
    cases (LinkEffect.pull_owed_effect Effect.Places.placesMem s ms p s').mp h with
    | nothing passes _ => rw [hsw_now passes]; exact hadv_le
    | @up _ swept _ _ _ _ start len passes _ _ _ _ _ hretry =>
      let popped : PLink := { swept with owed_up_start := start, owed_up_len := len }
      rw [LinkEffect.retryAfterPop_fields Effect.Places.placesMem (before := swept) (popped := popped) rfl hretry]
      dsimp only [popped]
      rw [hsw_now passes]; exact hadv_le

/-- `Used::unanswered = none` settles the link into `PlacesTimersSettled`. -/
theorem places_unanswered_none_settled {D : Type} (u u' : interface.Used D) (ms : U64)
    (hinv : PlacesLinkInv u.link) (hextra : ExtraSettleInv u.link)
    (hnow_le : u.link.now.val ≤ ms.val) (hlt : ms.val < U64.max - 1)
    (h : interface.Used.unanswered u ms = ok (none, u')) :
    u'.device = u.device ∧ PlacesTimersSettled ms.val u'.link := by
  have hdev : u'.device = u.device := by rw [Effect.Interface.used_unanswered_frame u ms h]
  have hloop : ∀ cur : interface.Used D,
      _root_.Counted.OkThen (interface.Used.unanswered_loop ms cur)
        (fun r => PlacesLinkInv cur.link → ExtraSettleInv cur.link → cur.link.now.val ≤ ms.val →
          r.1 = none → PlacesTimersSettled ms.val r.2.2.1) := by
    apply interface.Used.unanswered_loop.fixpoint_induct
      (motive := fun f => ∀ cur : interface.Used D,
        _root_.Counted.OkThen (f cur)
          (fun r => PlacesLinkInv cur.link → ExtraSettleInv cur.link → cur.link.now.val ≤ ms.val →
            r.1 = none → PlacesTimersSettled ms.val r.2.2.1))
    · apply Lean.Order.admissible_pi; intro; apply _root_.Counted.okThen_func_admissible
    · intro _ ih cur
      rw [_root_.Counted.okThen_iff]
      intro r hrun hi hx hle hnone
      dsimp only at hrun
      obtain ⟨⟨p, l⟩, hp, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
      cases p with
      | Taken => exact absurd hp places_pull_not_taken
      | Nothing =>
        obtain rfl := Library.ok_inj hrun
        exact places_pull_nothing_settled hi hx hle hlt hp
      | Up report =>
        cases report with
        | Unreachable _ => obtain rfl := Library.ok_inj hrun; cases hnone
        | Packet _ | Address _ | Parameters _ =>
          exact (_root_.Counted.okThen_iff _ _).mp (ih { cur with link := l }) r hrun
            (places_pull_inv_full hi hp) (places_pull_extra_inv hi hx hp) (places_pull_now_le hi hle hp) hnone
  unfold interface.Used.unanswered at h
  obtain ⟨r, hlr, hok⟩ := Library.bind_ok_inv h
  have hres := (_root_.Counted.okThen_iff _ _).mp (hloop u) r hlr hinv hextra hnow_le
  rcases r with ⟨o, _, l', _, _, _, _, _, _, _, _⟩
  simp only [Std.uncurry_apply_pair] at hok
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok
  exact ⟨hdev, hres rfl⟩

/-- `Used::unanswered = some hop` preserves `PlacesLinkInv`, `ExtraSettleInv`, and `link.now ≤ ms`. -/
theorem places_unanswered_some_settled {D : Type} (u u' : interface.Used D) (ms : U64) (hop)
    (hinv : PlacesLinkInv u.link) (hextra : ExtraSettleInv u.link)
    (hnow_le : u.link.now.val ≤ ms.val) (_hlt : ms.val < U64.max - 1)
    (h : interface.Used.unanswered u ms = ok (some hop, u')) :
    PlacesLinkInv u'.link ∧ ExtraSettleInv u'.link ∧ u'.link.now.val ≤ ms.val := by
  have hi' := places_used_unanswered_inv_full hinv h
  have hx' := places_used_unanswered_extra_inv hinv hextra h
  have hloop : ∀ cur : interface.Used D,
      _root_.Counted.OkThen (interface.Used.unanswered_loop ms cur)
        (fun r => PlacesLinkInv cur.link → cur.link.now.val ≤ ms.val → r.2.2.1.now.val ≤ ms.val) := by
    apply interface.Used.unanswered_loop.fixpoint_induct
      (motive := fun f => ∀ cur : interface.Used D,
        _root_.Counted.OkThen (f cur) (fun r => PlacesLinkInv cur.link → cur.link.now.val ≤ ms.val → r.2.2.1.now.val ≤ ms.val))
    · apply Lean.Order.admissible_pi; intro; apply _root_.Counted.okThen_func_admissible
    · intro _ ih cur
      rw [_root_.Counted.okThen_iff]
      intro r hrun hi hle
      dsimp only at hrun
      obtain ⟨⟨p, l⟩, hp, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
      have hl_le := places_pull_now_le hi hle hp
      cases p with
      | Taken | Nothing => obtain rfl := Library.ok_inj hrun; exact hl_le
      | Up report =>
        cases report with
        | Unreachable _ => obtain rfl := Library.ok_inj hrun; exact hl_le
        | Packet _ | Address _ | Parameters _ =>
          exact (_root_.Counted.okThen_iff _ _).mp (ih { cur with link := l }) r hrun
            (places_pull_inv_full hi hp) hl_le
  unfold interface.Used.unanswered at h
  obtain ⟨r, hlr, hok⟩ := Library.bind_ok_inv h
  have hle' := (_root_.Counted.okThen_iff _ _).mp (hloop u) r hlr hinv hnow_le
  rcases r with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
  simp only [Std.uncurry_apply_pair] at hok
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj hok
  exact ⟨hi', hx', hle'⟩

theorem places_link_unblocked_settled (l l' : PLink) (ms : Nat)
    (ht : PlacesTimersSettled ms l)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unblocked Effect.Places.placesMem l = ok l') :
    PlacesTimersSettled ms l' := by
  rw [LinkEffect.unblocked_eq] at h; obtain rfl := Library.ok_inj h
  exact {
    inv := placesLinkInv_copy ht.inv
    extra := extraSettleInv_copy ht.extra (h14 := ht.extra.now_lt_max)
    now_le := ht.now_le
    now_lt_max := ht.now_lt_max
    owed_up_zero := ht.owed_up_zero
    nd_quiet := ndTimersQuiet_of_nd_eq ht.nd_quiet rfl
    arp_quiet := arpQuietAt_of_eq ht.arp_quiet rfl rfl rfl }

theorem places_link_advance_settled (l l' : PLink) (ms : U64)
    (ht : PlacesTimersSettled ms.val l)
    (h : Link.advance Effect.Places.placesMem l ms = ok l') :
    PlacesTimersSettled ms.val l' := by
  rw [LinkEffect.advance_eq] at h; obtain rfl := Library.ok_inj h
  exact {
    inv := placesLinkInv_copy ht.inv
    extra := extraSettleInv_advancedLink ht.extra
    now_le := by rw [LinkEffect.advancedLink, LinkEffect.advancedNow_val]; have := ht.now_le; omega
    now_lt_max := ht.now_lt_max
    owed_up_zero := ht.owed_up_zero
    nd_quiet := ndTimersQuiet_of_nd_eq ht.nd_quiet rfl
    arp_quiet := arpQuietAt_of_eq ht.arp_quiet rfl rfl rfl }

theorem places_link_header_settled (l l' : PLink) (ms : Nat) (f s1)
    (ht : PlacesTimersSettled ms l)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header Effect.Places.placesMem l f = ok (s1, l')) :
    PlacesTimersSettled ms l' := by
  obtain ⟨hinv', hfr⟩ := places_header_inv_frame ht.inv h
  have hex' := places_header_extra_inv ht.extra h
  rw [hfr] at hinv' hex' ⊢
  exact {
    inv := hinv'
    extra := hex'
    now_le := ht.now_le
    now_lt_max := ht.now_lt_max
    owed_up_zero := ht.owed_up_zero
    nd_quiet := ndTimersQuiet_of_nd_eq ht.nd_quiet rfl
    arp_quiet := arpQuietAt_of_eq ht.arp_quiet rfl rfl rfl }

theorem places_link_wrap_settled (l l' : PLink) (ms : U64) (f out out')
    (ht : PlacesTimersSettled ms.val l)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Effect.Places.placesMem l ms f out = ok (l', out')) :
    PlacesTimersSettled ms.val l' := by
  have hi' := (places_wrap_inv_owed_up_full ht.inv h).1
  have hx' := places_wrap_extra_inv ht.extra h
  have hdest : ∀ {a b : PLink} {hop o}, PlacesTimersSettled ms.val a →
      Link.destination_for_send Effect.Places.placesMem a hop = ok (o, b) →
      PlacesTimersSettled ms.val b := by
    intro a b hop o hta hd
    have hfr := Effect.Interface.places_destination_for_send_frame hd
    have hxb : ExtraSettleInv b := by
      unfold Link.destination_for_send at hd
      obtain ⟨⟨_, _⟩, _, hd⟩ := Library.bind_ok_inv hd; simp only [Std.uncurry_apply_pair] at hd
      split at hd
      · obtain ⟨_, hrem, hd⟩ := Library.bind_ok_inv hd
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj hd
        exact places_remember_neighbour_extra_inv hta.extra hrem
      · obtain ⟨_, rfl⟩ := Library.ok_pair_inj hd; exact hta.extra
    rw [hfr] at hxb ⊢
    exact {
      inv := placesLinkInv_copy hta.inv
      extra := hxb
      now_le := hta.now_le
      now_lt_max := hta.now_lt_max
      owed_up_zero := hta.owed_up_zero
      nd_quiet := ndTimersQuiet_of_nd_eq hta.nd_quiet rfl
      arp_quiet := arpQuietAt_of_eq hta.arp_quiet rfl rfl rfl }
  cases LinkEffect.wrap_to_run Effect.Places.placesMem h with
  | bare _ => exact ht
  | unknown _ hasked => exact hdest ht hasked
  | @resolved _ next _ _ _ hasked hwrote =>
    have htn := hdest ht hasked
    unfold Link.wrap_resolved at hwrote
    obtain ⟨⟨m, b⟩, hmb, hwrote⟩ := Library.bind_ok_inv hwrote; simp only [Std.uncurry_apply_pair] at hwrote
    have hmeq : m = next.medium := by
      cases hm : next.medium <;> rw [hm] at hmb <;> obtain ⟨rfl, _⟩ := Library.ok_pair_inj hmb <;> rfl
    have htnm : { next with medium := m } = next := by cases next; simp [hmeq]
    rw [htnm] at hwrote
    cases b with
    | true =>
      simp only [↓reduceIte] at hwrote; obtain ⟨rfl, _⟩ := Library.ok_pair_inj hwrote; exact htn
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hwrote
      cases hnh : f.next_hop with
      | V4 _ =>
        rw [hnh] at hwrote; dsimp only at hwrote
        obtain ⟨_, _, hwrote⟩ := Library.bind_ok_inv hwrote
        obtain ⟨_, _, hwrote⟩ := Library.bind_ok_inv hwrote
        obtain ⟨rfl, _⟩ := Library.ok_pair_inj hwrote; exact htn
      | V6 _ =>
        rw [hnh] at hwrote; dsimp only at hwrote
        obtain ⟨tcall, hct, hwrote⟩ := Library.bind_ok_inv hwrote
        rw [Machines.call_time_eq, Machines.callNow_of_lt (by have := ht.now_lt_max; omega)] at hct
        obtain rfl := Library.ok_inj hct
        obtain ⟨_, _, hwrote⟩ := Library.bind_ok_inv hwrote
        obtain ⟨s1, hwrap6, hwrote⟩ := Library.bind_ok_inv hwrote
        obtain ⟨_, _, hwrote⟩ := Library.bind_ok_inv hwrote
        obtain ⟨_, _, hwrote⟩ := Library.bind_ok_inv hwrote
        obtain ⟨rfl, _⟩ := Library.ok_pair_inj hwrote
        unfold Link.wrapping6 at hwrap6
        obtain ⟨s2, hadv, hwrap6⟩ := Library.bind_ok_inv hwrap6
        have ht2 := places_link_advance_settled next s2 ms htn hadv
        have hs2now : s2.now.val = ms.val := by
          rw [LinkEffect.advance_eq] at hadv; obtain rfl := Library.ok_inj hadv
          rw [LinkEffect.advancedLink, LinkEffect.advancedNow_val]; have := htn.now_le; have := ht.now_lt_max; omega
        obtain ⟨_, _, hwrap6⟩ := Library.bind_ok_inv hwrap6
        obtain ⟨hup, hq', harp', hn'⟩ :=
          places_sending6_settled ht2.extra hs2now ht.now_lt_max ht2.nd_quiet ht2.arp_quiet hwrap6
        exact {
          inv := hi'
          extra := hx'
          now_le := by rw [hn']; exact ht2.now_le
          now_lt_max := ht.now_lt_max
          owed_up_zero := by rw [hup]; exact ht2.owed_up_zero
          nd_quiet := hq'
          arp_quiet := harp' }

theorem places_link_want_settled (l l' : PLink) (ms : U64) (f)
    (ht : PlacesTimersSettled ms.val l)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want Effect.Places.placesMem l ms f = ok l') :
    PlacesTimersSettled ms.val l' := by
  have hi' := (places_want_inv_full ht.inv h).1
  have hx' := places_want_extra_inv ht.inv ht.extra h
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want at h
  obtain ⟨⟨m, b⟩, hmb, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  have hmeq : m = l.medium := by
    cases hm : l.medium <;> rw [hm] at hmb <;> obtain ⟨rfl, _⟩ := Library.ok_pair_inj hmb <;> rfl
  have hlm : { l with medium := m } = l := by cases l; simp [hmeq]
  rw [hlm] at h
  cases b with
  | true =>
    simp only [↓reduceIte] at h; obtain rfl := Library.ok_inj h; exact ht
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨s1, hadv, h⟩ := Library.bind_ok_inv h
    have ht1 := places_link_advance_settled l s1 ms ht hadv
    have hs1now : s1.now.val = ms.val := by
      rw [LinkEffect.advance_eq] at hadv; obtain rfl := Library.ok_inj hadv
      rw [LinkEffect.advancedLink, LinkEffect.advancedNow_val]; have := ht.now_le; have := ht.now_lt_max; omega
    cases hnh : f.next_hop with
    | V4 _ =>
      rw [hnh] at h; dsimp only at h
      simp only [lift, Std.bind_ok] at h
      obtain ⟨hup, hnd, harp', hn'⟩ := places_resolve4_settled hs1now ht1.arp_quiet h
      exact {
        inv := hi'
        extra := hx'
        now_le := by rw [hn']; exact ht1.now_le
        now_lt_max := ht.now_lt_max
        owed_up_zero := by rw [hup]; exact ht1.owed_up_zero
        nd_quiet := ndTimersQuiet_of_nd_eq ht1.nd_quiet hnd
        arp_quiet := harp' }
    | V6 _ =>
      rw [hnh] at h; dsimp only at h
      simp only [lift, Std.bind_ok] at h
      unfold discovery.Link.resolve6 at h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      split at h
      · obtain rfl := Library.ok_inj h; exact ht1
      · obtain ⟨s2, htim, hres⟩ := Library.bind_ok_inv h
        have ht2 : PlacesTimersSettled ms.val s2 ∧ s2.now.val = ms.val := by
          split at htim
          · obtain ⟨_, rfl⟩ := places_timers_noop_of_quiet ht1.inv ht1.extra hs1now ht1.nd_quiet htim
            exact ⟨{
              inv := (places_timers_inv ht1.inv htim).1
              extra := (places_timers_extra_inv ht1.inv ht1.extra htim).1
              now_le := ht1.now_le
              now_lt_max := ht1.now_lt_max
              owed_up_zero := ht1.owed_up_zero
              nd_quiet := ndTimersQuiet_of_nd_eq ht1.nd_quiet rfl
              arp_quiet := arpQuietAt_of_eq ht1.arp_quiet rfl rfl rfl }, hs1now⟩
          · obtain rfl := Library.ok_inj htim; exact ⟨ht1, hs1now⟩
        obtain ⟨hup, hq', harp', hn'⟩ :=
          places_resolve6_now_settled ht2.1.inv ht.now_lt_max ht2.1.nd_quiet ht2.1.arp_quiet hres
        exact {
          inv := hi'
          extra := hx'
          now_le := by rw [hn']; exact ht2.1.now_le
          now_lt_max := ht.now_lt_max
          owed_up_zero := by rw [hup]; exact ht2.1.owed_up_zero
          nd_quiet := hq'
          arp_quiet := harp' }

private theorem portLinkSettled_of_places {ms : Nat} {l : PLink}
    (h : Effect.Interface.PlacesLinkSettled ms l) : Effect.Router.PortLinkSettled ms l :=
  ⟨h.now_eq, h.now_lt_max, h.owed_up_zero, h.ready_or_deferred⟩

theorem places_link_deferred_settled (l l' : PLink) (ms : U64)
    (ht : PlacesTimersSettled ms.val l)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred Effect.Places.placesMem l ms = ok l') :
    PlacesTimersSettled ms.val l' ∧ Effect.Router.PortLinkSettled ms.val l' := by
  have hnow : (LinkEffect.advancedNow l.now ms).val = ms.val := by
    rw [LinkEffect.advancedNow_val]; have := ht.now_le; have := ht.now_lt_max; omega
  have hset := portLinkSettled_of_places (Effect.Interface.places_deferred_settled ht.owed_up_zero hnow ht.now_lt_max h)
  rw [LinkEffect.deferred_eq] at h; obtain rfl := Library.ok_inj h
  exact ⟨{
    inv := placesLinkInv_copy ht.inv
    extra := extraSettleInv_copy (extraSettleInv_advancedLink ht.extra)
      (h14 := (extraSettleInv_advancedLink ht.extra).now_lt_max)
    now_le := by rw [LinkEffect.markDeferred, LinkEffect.advancedLink]; exact Nat.le_of_eq hnow
    now_lt_max := ht.now_lt_max
    owed_up_zero := ht.owed_up_zero
    nd_quiet := ndTimersQuiet_of_nd_eq ht.nd_quiet rfl
    arp_quiet := arpQuietAt_of_eq ht.arp_quiet rfl rfl rfl }, hset⟩

private theorem places_prepare_settled_core {l l' : PLink} {ms : U64}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (ht : PlacesTimersSettled ms.val l)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Effect.Places.placesMem l ms = ok (o, l')) :
    PlacesTimersSettled ms.val l' ∧ l'.now.val = ms.val := by
  have hi' := places_prepare_inv_full ht.inv h
  have hx' := places_prepare_extra_inv ht.inv ht.extra h
  have hps : ∀ {s1 s2 s3}, LinkEffect.PrepareSettle Effect.Places.placesMem l ms s1 s2 s3 →
      PlacesTimersSettled ms.val s3 ∧ s3.now.val = ms.val := by
    intro s1 s2 s3 hs
    have ht1 := places_link_advance_settled l s1 ms ht hs.advance
    have hs1now : s1.now.val = ms.val := by
      have hadv := hs.advance
      rw [LinkEffect.advance_eq] at hadv
      have hs1eq : s1 = LinkEffect.advancedLink l ms := (Library.ok_inj hadv).symm
      rw [hs1eq, LinkEffect.advancedLink, LinkEffect.advancedNow_val]
      have := ht.now_le; have := ht.now_lt_max; omega
    have ht2 : PlacesTimersSettled ms.val s2 ∧ s2.now.val = ms.val := by
      cases hs.timers with
      | early _ => exact ⟨ht1, hs1now⟩
      | due _ htim =>
        obtain ⟨_, rfl⟩ := places_timers_noop_of_quiet ht1.inv ht1.extra hs1now ht1.nd_quiet htim
        exact ⟨{
          inv := (places_timers_inv ht1.inv htim).1
          extra := (places_timers_extra_inv ht1.inv ht1.extra htim).1
          now_le := ht1.now_le
          now_lt_max := ht1.now_lt_max
          owed_up_zero := ht1.owed_up_zero
          nd_quiet := ndTimersQuiet_of_nd_eq ht1.nd_quiet rfl
          arp_quiet := arpQuietAt_of_eq ht1.arp_quiet rfl rfl rfl }, hs1now⟩
    cases hs.prune with
    | empty _ => exact ht2
    | owed _ hpr =>
      rw [LinkEffect.prune_owed_eq] at hpr
      obtain ⟨settled, hset, hexp⟩ := Library.bind_ok_inv hpr
      have hts : PlacesTimersSettled ms.val settled ∧ settled.now.val = ms.val := by
        split at hset
        · obtain ⟨_, rfl⟩ := places_timers_noop_of_quiet ht2.1.inv ht2.1.extra hs1now ht2.1.nd_quiet hset
          exact ⟨{
            inv := (places_timers_inv ht2.1.inv hset).1
            extra := (places_timers_extra_inv ht2.1.inv ht2.1.extra hset).1
            now_le := ht2.1.now_le
            now_lt_max := ht2.1.now_lt_max
            owed_up_zero := ht2.1.owed_up_zero
            nd_quiet := ndTimersQuiet_of_nd_eq ht2.1.nd_quiet rfl
            arp_quiet := arpQuietAt_of_eq ht2.1.arp_quiet rfl rfl rfl }, ht2.2⟩
        · obtain rfl := Library.ok_inj hset; exact ht2
      have hk := LinkEffect.expire_anycast_owed_keeps_parts Effect.Places.placesMem hexp
      obtain ⟨hxe, hnd_eq, _, hup_eq, _⟩ := places_expire_anycast_owed_extra_inv hts.1.extra hexp
      exact ⟨{
        inv := (places_prune_owed_inv ht2.1.inv hpr).1
        extra := hxe
        now_le := by rw [hk.now]; exact hts.1.now_le
        now_lt_max := ht.now_lt_max
        owed_up_zero := by rw [hup_eq]; exact hts.1.owed_up_zero
        nd_quiet := ndTimersQuiet_of_nd_eq hts.1.nd_quiet hnd_eq
        arp_quiet := arpQuietAt_of_eq hts.1.arp_quiet hk.addresses_len hk.arp_due hk.neighbours },
        by rw [hk.now]; exact hts.2⟩
  have hreq : ∀ {t u : PLink} {hd}, PlacesTimersSettled ms.val t → t.now.val = ms.val →
      LinkEffect.PrepareArp Effect.Places.placesMem t.now t hd u →
      PlacesTimersSettled ms.val u ∧ u.now.val = ms.val := by
    intro t u hd htt htn ha
    cases ha with
    | quiet _ => exact ⟨htt, htn⟩
    | request hge hr =>
      cases (LinkEffect.request_header_effect Effect.Places.placesMem t hd u).mp hr with
      | early _ => exact ⟨htt, htn⟩
      | @scanned s1 _ _ _ hfail hscan =>
        have hfq : ArpFailQuiet ms.val t := by
          rcases htt.arp_quiet with ⟨_, hlt⟩ | hf
          · have : ¬ t.now.val < t.arp_due.val := hge; omega
          · exact hf
        have hs1eq : s1 = t := places_fail_due_arp_noop_of_quiet htn hfq hfail
        subst s1
        have hxu := places_request_header_extra_inv htt.inv htt.extra hr
        have hiu := Effect.Interface.places_request_header_inv htt.inv hr
        have hfr := hscan.frame
        rw [hfr] at hiu hxu ⊢
        exact ⟨{
          inv := hiu
          extra := hxu
          now_le := htt.now_le
          now_lt_max := htt.now_lt_max
          owed_up_zero := htt.owed_up_zero
          nd_quiet := ndTimersQuiet_of_nd_eq htt.nd_quiet rfl
          arp_quiet := Or.inr hfq }, htn⟩
  cases LinkEffect.prepare_to_run Effect.Places.placesMem l ms o l' h with
  | owed hs _ _ _ _ _ | nd hs _ _ _ _ _ => exact hps hs
  | held hs _ hheld =>
    obtain ⟨ht3, hn3⟩ := hps hs
    cases hheld with
    | owed _ | nd _ _ _ _ | idle _ _ => exact ⟨ht3, hn3⟩
    | due _ _ _ _ =>
      exact ⟨{
        inv := hi'
        extra := hx'
        now_le := ht3.now_le
        now_lt_max := ht3.now_lt_max
        owed_up_zero := ht3.owed_up_zero
        nd_quiet := ndTimersQuiet_of_nd_eq ht3.nd_quiet rfl
        arp_quiet := arpQuietAt_of_eq ht3.arp_quiet rfl rfl rfl }, hn3⟩
  | @due s1 s2 s3 _ _ due _ hs _ _ _ _ _ hnext harp =>
    obtain ⟨ht3, hn3⟩ := hps hs
    have h13 : s1.now = s3.now := by
      have hs1n : s1.now.val = ms.val := by
        have hadv := hs.advance
        rw [LinkEffect.advance_eq] at hadv
        have hs1eq : s1 = LinkEffect.advancedLink l ms := (Library.ok_inj hadv).symm
        rw [hs1eq, LinkEffect.advancedLink, LinkEffect.advancedNow_val]
        have := ht.now_le; have := ht.now_lt_max; omega
      exact UScalar.eq_of_val_eq (hs1n.trans hn3.symm)
    obtain ⟨hdue_dad, hdue_cache, hdue_ns, hdue_ns_t⟩ := places_next_due_le_dad_and_ns ht3.inv.own_len_le hnext
    have ht3d : PlacesTimersSettled ms.val { s3 with due := due } := {
      inv := placesLinkInv_copy ht3.inv
      extra := { ht3.extra with
        due_le_dad := hdue_dad
        due_le_cache := hdue_cache
        due_le_ns := hdue_ns
        due_le_ns_tentative := hdue_ns_t }
      now_le := ht3.now_le
      now_lt_max := ht3.now_lt_max
      owed_up_zero := ht3.owed_up_zero
      nd_quiet := ndTimersQuiet_of_nd_eq ht3.nd_quiet rfl
      arp_quiet := arpQuietAt_of_eq ht3.arp_quiet rfl rfl rfl }
    rw [h13] at harp
    exact hreq ht3d hn3 harp
  | @idle s1 s2 s3 _ _ hs _ _ _ harp =>
    obtain ⟨ht3, hn3⟩ := hps hs
    have h13 : s1.now = s3.now := by
      have hs1n : s1.now.val = ms.val := by
        have hadv := hs.advance
        rw [LinkEffect.advance_eq] at hadv
        have hs1eq : s1 = LinkEffect.advancedLink l ms := (Library.ok_inj hadv).symm
        rw [hs1eq, LinkEffect.advancedLink, LinkEffect.advancedNow_val]
        have := ht.now_le; have := ht.now_lt_max; omega
      exact UScalar.eq_of_val_eq (hs1n.trans hn3.symm)
    rw [h13] at harp
    exact hreq ht3 hn3 harp

theorem places_link_prepare_none_settled (l l' : PLink) (ms : U64)
    (ht : PlacesTimersSettled ms.val l)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Effect.Places.placesMem l ms = ok (none, l')) :
    Effect.Router.PortLinkSettled ms.val l' := by
  obtain ⟨ht', hnow'⟩ := places_prepare_settled_core ht h
  exact portLinkSettled_of_places (places_prepare_none_settled_extra ht.inv ht.extra h hnow' ht.now_lt_max ht'.owed_up_zero)

theorem places_link_prepare_some_settled (l l' : PLink) (ms : U64) (own)
    (ht : PlacesTimersSettled ms.val l)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Effect.Places.placesMem l ms = ok (some own, l')) :
    PlacesTimersSettled ms.val l' :=
  (places_prepare_settled_core ht h).1

theorem places_link_emit_settled (l l' : PLink) (ms : U64) (s s')
    (ht : PlacesTimersSettled ms.val l)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Effect.Places.placesMem l ms s = ok (l', s')) :
    PlacesTimersSettled ms.val l' := by
  obtain ⟨hi', hup, hq', harp', hn'⟩ :=
    places_emit_inv_and_settled ht.inv ht.extra ht.now_le rfl ht.now_lt_max ht.nd_quiet ht.arp_quiet h
  exact {
    inv := hi'
    extra := places_emit_extra_inv ht.inv ht.extra h
    now_le := by omega
    now_lt_max := ht.now_lt_max
    owed_up_zero := by rw [hup]; exact ht.owed_up_zero
    nd_quiet := hq'
    arp_quiet := harp' }

/-! ## 3. Packaged settling contract under `PlacesLinkInv ∧ ExtraSettleInv` -/

/-- Settling contract matching `Top.PlacesSettleLinkContract`, carrying
`ExtraSettleInv` alongside `PlacesLinkInv` on `unanswered_none`/`unanswered_some`. -/
structure PlacesSettleExtraLinkContract
    (TimersSettled : Nat → Effect.Interface.PlacesLink → Prop) : Prop where
  unanswered_none : ∀ {D : Type} (u u' : interface.Used D) (ms : U64),
    PlacesLinkInv u.link → ExtraSettleInv u.link → u.link.now.val ≤ ms.val → ms.val < U64.max - 1 →
    interface.Used.unanswered u ms = ok (none, u') →
    u'.device = u.device ∧ TimersSettled ms.val u'.link
  unanswered_some : ∀ {D : Type} (u u' : interface.Used D) (ms : U64) hop,
    PlacesLinkInv u.link → ExtraSettleInv u.link → u.link.now.val ≤ ms.val → ms.val < U64.max - 1 →
    interface.Used.unanswered u ms = ok (some hop, u') →
    PlacesLinkInv u'.link ∧ ExtraSettleInv u'.link ∧ u'.link.now.val ≤ ms.val
  link_unblocked : ∀ (l l' : Effect.Interface.PlacesLink) (ms : Nat),
    TimersSettled ms l →
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unblocked Effect.Places.placesMem l = ok l' →
    TimersSettled ms l'
  link_advance : ∀ (l l' : Effect.Interface.PlacesLink) (ms : U64),
    TimersSettled ms.val l →
    Link.advance Effect.Places.placesMem l ms = ok l' →
    TimersSettled ms.val l'
  link_header : ∀ (l l' : Effect.Interface.PlacesLink) (ms : Nat) f s1,
    TimersSettled ms l →
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header Effect.Places.placesMem l f = ok (s1, l') →
    TimersSettled ms l'
  link_wrap : ∀ (l l' : Effect.Interface.PlacesLink) (ms : U64) f out out',
    TimersSettled ms.val l →
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Effect.Places.placesMem l ms f out = ok (l', out') →
    TimersSettled ms.val l'
  link_want : ∀ (l l' : Effect.Interface.PlacesLink) (ms : U64) f,
    TimersSettled ms.val l →
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want Effect.Places.placesMem l ms f = ok l' →
    TimersSettled ms.val l'
  link_deferred : ∀ (l l' : Effect.Interface.PlacesLink) (ms : U64),
    TimersSettled ms.val l →
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred Effect.Places.placesMem l ms = ok l' →
    TimersSettled ms.val l' ∧ Effect.Router.PortLinkSettled ms.val l'
  link_prepare_none : ∀ (l l' : Effect.Interface.PlacesLink) (ms : U64),
    TimersSettled ms.val l →
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Effect.Places.placesMem l ms = ok (none, l') →
    Effect.Router.PortLinkSettled ms.val l'
  link_prepare_some : ∀ (l l' : Effect.Interface.PlacesLink) (ms : U64) own,
    TimersSettled ms.val l →
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Effect.Places.placesMem l ms = ok (some own, l') →
    TimersSettled ms.val l'
  link_emit : ∀ (l l' : Effect.Interface.PlacesLink) (ms : U64) s s',
    TimersSettled ms.val l →
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Effect.Places.placesMem l ms s = ok (l', s') →
    TimersSettled ms.val l'

/-- Full `RouterLink` settling contract discharged from `PlacesLinkInv ∧ ExtraSettleInv`. -/
theorem placesSettleExtraLinkContract :
    PlacesSettleExtraLinkContract PlacesTimersSettled where
  unanswered_none := places_unanswered_none_settled
  unanswered_some := places_unanswered_some_settled
  link_unblocked := places_link_unblocked_settled
  link_advance := places_link_advance_settled
  link_header := places_link_header_settled
  link_wrap := places_link_wrap_settled
  link_want := places_link_want_settled
  link_deferred := places_link_deferred_settled
  link_prepare_none := places_link_prepare_none_settled
  link_prepare_some := places_link_prepare_some_settled
  link_emit := places_link_emit_settled

end RouterProofs.Top
