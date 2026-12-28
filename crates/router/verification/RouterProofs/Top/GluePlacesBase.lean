import RouterProofs.Top.BridgePlacesNd6
import RouterProofs.Top.BridgePollInvBase
import LinkLayer.Inv.State.Unheld
import LinkLayer.Lemmas.Nd.Wire.Octets
import LinkLayer.Lemmas.Nd.Core.WithDest
import LinkLayer.Effect.Elapsed
import LinkLayer.Effect.WhenElapsed
import LinkLayer.Effect.WhenReadyAt
import LinkLayer.Effect.Nd.PlaceAge
import LinkLayer.Effect.Nd.RetransTimeout
import LinkLayer.Lemmas.Arp.Rearm

/-! # Base router `Places` totality, clock, and header/wrap proofs

Discharges:
- `places_set_ip_addrs_now_limit` (`Used::set_ip_addrs` clock and limit preservation),
- `places_supports_family_ok`,
- `Link::header`, `Link::destination_slot`, `Link::destination_for_send`,
  `discovery::Link::apply6`, `discovery::Link::neighbour_timer`,
  `discovery::Link::sending6`, `Link::wrapping6`, and `Link::wrap` totality,
  `PlacesLinkInv`, and clock bounds on router `Places`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link

open RouterProofs.Effect.Places (PLink)

open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Top

/-! ## 1. Clock helpers and `Used::set_ip_addrs` now/limit preservation -/

/-- `advancedNow a b` is at most `max a b`. -/
theorem places_advancedNow_le (a b : U64) :
    (LinkEffect.advancedNow a b).val ≤ max a.val b.val := by
  unfold LinkEffect.advancedNow Machines.callNow
  by_cases hb : b.val < U64.max
  · simp only [hb, ↓reduceIte]; split <;> scalar_tac
  · have hmax : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits]
    simp only [hb, ↓reduceIte]; split <;> scalar_tac

/-- `Link::advance` yields `s'.now ≤ max s.now now`. -/
theorem places_advance_now_le {s s' : PLink} {now : U64}
    (h : Link.advance Effect.Places.placesMem s now = ok s') :
    s'.now.val ≤ max s.now.val now.val := by
  rw [LinkEffect.advance_eq] at h
  obtain rfl := Library.ok_inj h
  exact places_advancedNow_le s.now now

private theorem places_drop_owed_arp_now {s s' : PLink} {addr : U32}
    (h : Link.drop_owed_arp Effect.Places.placesMem s addr = ok s') : s'.now = s.now := by
  obtain ⟨_, _, hsweep⟩ := (LinkEffect.drop_owed_arp_effect Effect.Places.placesMem s addr s').mp h
  rw [LinkEffect.sweep_frame hsweep]

private theorem places_drop_owed_na_now {s s' : PLink} {addr : U128}
    (h : discovery.Link.drop_owed_na Effect.Places.placesMem s addr = ok s') : s'.now = s.now := by
  obtain ⟨_, _, hsweep⟩ := (LinkEffect.drop_owed_na_effect Effect.Places.placesMem s addr s').mp h
  rw [LinkEffect.sweep_frame hsweep]

private theorem places_address4_now {s s' : PLink} {req : fictionet_interface_packets.Address4Request}
    (h : Link.address4 Effect.Places.placesMem s req = ok s') : s'.now = s.now := by
  unfold Link.address4 at h
  cases req with
  | Install _ =>
    dsimp only at h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
    split at h
    · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain rfl := Library.ok_inj h; rfl
    · split at h
      · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, rfl⟩ := LinkLayerArp.rearm_arp_frame Effect.Places.placesMem h; rfl
      · obtain rfl := Library.ok_inj h; rfl
  | Withdraw _ =>
    dsimp only at h
    unfold Link.withdraw4 at h
    obtain ⟨s1, hdrop, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    split at h
    · obtain rfl := Library.ok_inj h; exact places_drop_owed_arp_now hdrop
    · obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, rfl⟩ := LinkLayerArp.rearm_arp_frame Effect.Places.placesMem h
      dsimp only; exact places_drop_owed_arp_now hdrop

private theorem places_withdraw_own_now {s s' : PLink} {addr : U128}
    (h : discovery.Link.withdraw_own Effect.Places.placesMem s addr = ok s') : s'.now = s.now := by
  unfold discovery.Link.withdraw_own at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  split at h
  · obtain rfl := Library.ok_inj h; rfl
  · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain rfl := Library.ok_inj h; rfl

private theorem places_request_now {s s' : PLink} {now : U64}
    {req : fictionet_interface_packets.AddressRequest}
    (h : discovery.Link.request Effect.Places.placesMem s now req = ok s') : s'.now = s.now := by
  unfold discovery.Link.request at h
  cases req with
  | Withdraw addr =>
    dsimp only at h
    unfold discovery.Link.withdraw at h
    obtain ⟨s1, h1, h2⟩ := Library.bind_ok_inv h
    exact (places_withdraw_own_now h2).trans (places_drop_owed_na_now h1)
  | Install addr anycast preferred valid =>
    dsimp only at h
    split at h
    · obtain rfl := Library.ok_inj h; rfl
    · unfold discovery.Link.install at h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      split at h
      · obtain rfl := Library.ok_inj h; rfl
      · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨s1, hs1, h⟩ := Library.bind_ok_inv h
        have hs1now : s1.now = s.now := by
          split at hs1
          · obtain rfl := Library.ok_inj hs1; rfl
          · exact places_drop_owed_na_now hs1
        obtain ⟨s2, hs2, h⟩ := Library.bind_ok_inv h
        have hs2now : s2.now = s1.now := places_withdraw_own_now hs2
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        split at h
        · obtain rfl := Library.ok_inj h; exact hs2now.trans hs1now
        · obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
          obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
          obtain ⟨s3, hs3, h⟩ := Library.bind_ok_inv h
          have hs3now : s3.now = s2.now := by
            split at hs3
            · obtain ⟨_, _, hs3⟩ := Library.bind_ok_inv hs3
              obtain ⟨⟨_, _⟩, _, hs3⟩ := Library.bind_ok_inv hs3; simp only [Std.uncurry_apply_pair] at hs3
              obtain ⟨_, _, hs3⟩ := Library.bind_ok_inv hs3
              obtain ⟨_, _, hs3⟩ := Library.bind_ok_inv hs3
              obtain ⟨_, _, hs3⟩ := Library.bind_ok_inv hs3
              exact (LinkEffect.schedule_keeps_parts Effect.Places.placesMem hs3).now
            · obtain rfl := Library.ok_inj hs3; rfl
          obtain ⟨⟨_, s4⟩, hs4, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
          have hs4now : s4.now = s3.now := by
            unfold discovery.Link.new_own at hs4
            obtain ⟨⟨_, _⟩, _, hs4⟩ := Library.bind_ok_inv hs4; simp only [Std.uncurry_apply_pair] at hs4
            obtain ⟨_, _, hs4⟩ := Library.bind_ok_inv hs4
            split at hs4
            · obtain ⟨_, _, hs4⟩ := Library.bind_ok_inv hs4
              obtain ⟨⟨_, _⟩, _, hs4⟩ := Library.bind_ok_inv hs4; simp only [Std.uncurry_apply_pair] at hs4
              obtain ⟨s4', hsch, hs4⟩ := Library.bind_ok_inv hs4
              obtain ⟨_, rfl⟩ := Library.ok_pair_inj hs4
              exact (LinkEffect.schedule_keeps_parts Effect.Places.placesMem hsch).now
            · obtain ⟨_, rfl⟩ := Library.ok_pair_inj hs4; rfl
          obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
          obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
          obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
          obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
          obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
          split at h
          · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
            obtain ⟨⟨_, s5⟩, howe, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
            obtain rfl := Library.ok_inj h
            have hnow5 : s5.now = s4.now := by
              cases (LinkEffect.queue_up_effect Effect.Places.placesMem _ _ _ _ _).mp
                ((LinkEffect.owe_up_run Effect.Places.placesMem).mp howe) <;> rfl
            exact hnow5.trans (hs4now.trans (hs3now.trans (hs2now.trans hs1now)))
          · obtain rfl := Library.ok_inj h
            exact hs4now.trans (hs3now.trans (hs2now.trans hs1now))

private theorem places_call_address_now {s s' : PLink} {now : U64}
    {call : fictionet_interface_packets.LinkCall} {ans : fictionet_interface_packets.LinkAnswer}
    (haddr : (∃ r, call = .Address4 r) ∨ (∃ r, call = .Address r))
    (h : Link.call Effect.Places.placesMem s now call = ok (ans, s')) :
    s'.now.val ≤ max s.now.val now.val := by
  unfold Link.call at h
  obtain ⟨s1, hadv, h⟩ := Library.bind_ok_inv h
  have h1 := places_advance_now_le hadv
  rcases haddr with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · obtain ⟨s2, ha, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj h
    rw [places_address4_now ha]; exact h1
  · obtain ⟨s2, hr, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj h
    rw [places_request_now hr]; exact h1

/-- `Used::set_ip_addrs` preserves `u'.link.now ≤ now` and `u'.limit = u.limit`. -/
theorem places_set_ip_addrs_now_limit {D : Type} (u u' : interface.Used D) (now : U64)
    (cidrs : Slice fictionet_core.addresses.Cidr) (b : Bool)
    (hnow : u.link.now.val ≤ now.val)
    (h : interface.Used.set_ip_addrs u now cidrs = ok (b, u')) :
    u'.link.now.val ≤ now.val ∧ u'.limit = u.limit := by
  have hwd : ∀ (x y : interface.Used D) a, x.link.now.val ≤ now.val →
      interface.Used.withdraw x now a = ok y →
      y.link.now.val ≤ now.val ∧ y.limit = x.limit := by
    intro x y a hx hrun
    unfold interface.Used.withdraw at hrun
    cases a with
    | V4 _ =>
      simp only [lift, Std.bind_ok] at hrun
      obtain ⟨⟨_, l⟩, hc, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
      obtain rfl := Library.ok_inj hrun
      have hle := places_call_address_now (Or.inl ⟨_, rfl⟩) hc
      exact ⟨by dsimp only; omega, rfl⟩
    | V6 _ =>
      simp only [lift, Std.bind_ok] at hrun
      obtain ⟨⟨_, l⟩, hc, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
      obtain rfl := Library.ok_inj hrun
      have hle := places_call_address_now (Or.inr ⟨_, rfl⟩) hc
      exact ⟨by dsimp only; omega, rfl⟩
  have hins : ∀ (x y : interface.Used D) a any, x.link.now.val ≤ now.val →
      interface.Used.install x now a any = ok y →
      y.link.now.val ≤ now.val ∧ y.limit = x.limit := by
    intro x y a any hx hrun
    unfold interface.Used.install at hrun
    cases a with
    | V4 _ =>
      simp only [lift, Std.bind_ok] at hrun
      obtain ⟨⟨_, l⟩, hc, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
      obtain rfl := Library.ok_inj hrun
      have hle := places_call_address_now (Or.inl ⟨_, rfl⟩) hc
      exact ⟨by dsimp only; omega, rfl⟩
    | V6 _ =>
      simp only [lift, Std.bind_ok] at hrun
      obtain ⟨⟨_, l⟩, hc, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
      obtain rfl := Library.ok_inj hrun
      have hle := places_call_address_now (Or.inr ⟨_, rfl⟩) hc
      exact ⟨by dsimp only; omega, rfl⟩
  have hrep0 : ∀ (old new : Slice fictionet_core.addresses.Cidr) (x : interface.Used D) (at_ : Usize),
      _root_.Counted.OkThen (interface.Used.replace_loop0 x now old new at_)
        (fun y => x.link.now.val ≤ now.val → y.link.now.val ≤ now.val ∧ y.limit = x.limit) := by
    intro old new
    apply interface.Used.replace_loop0.fixpoint_induct
      (motive := fun f => ∀ (x : interface.Used D) (at_ : Usize),
        _root_.Counted.OkThen (f x at_) (fun y => x.link.now.val ≤ now.val → y.link.now.val ≤ now.val ∧ y.limit = x.limit))
    · (iterate 1 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
      apply _root_.Counted.okThen_func_admissible
    · intro _ ih x at_
      rw [_root_.Counted.okThen_iff]
      intro y hrun hx
      dsimp only at hrun
      split at hrun
      · obtain ⟨gc, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨addr, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨x1, hx1, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨o, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨x2, hx2, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨at1, _, hrun⟩ := Library.bind_ok_inv hrun
        have h1 : x1.link.now.val ≤ now.val ∧ x1.limit = x.limit := by
          split at hx1
          · obtain rfl := Library.ok_inj hx1; exact ⟨hx, rfl⟩
          · exact hwd x x1 addr hx hx1
        have h2 : x2.link.now.val ≤ now.val ∧ x2.limit = x1.limit := by
          cases o with
          | none => dsimp only at hx2; obtain rfl := Library.ok_inj hx2; exact ⟨h1.1, rfl⟩
          | some any =>
            dsimp only at hx2
            obtain ⟨_, _, hx2⟩ := Library.bind_ok_inv hx2
            split at hx2
            · obtain rfl := Library.ok_inj hx2; exact ⟨h1.1, rfl⟩
            · obtain ⟨_, _, hx2⟩ := Library.bind_ok_inv hx2
              split at hx2
              · obtain rfl := Library.ok_inj hx2; exact ⟨h1.1, rfl⟩
              · exact hwd x1 x2 any h1.1 hx2
        obtain ⟨hn, hl⟩ := ((_root_.Counted.okThen_iff _ _).mp (ih x2 at1)) y hrun h2.1
        exact ⟨hn, hl.trans (h2.2.trans h1.2)⟩
      · obtain rfl := Library.ok_inj hrun; exact ⟨hx, rfl⟩
  have hrep1 : ∀ (old new : Slice fictionet_core.addresses.Cidr) (x : interface.Used D) (at_ : Usize),
      _root_.Counted.OkThen (interface.Used.replace_loop1 x now old new at_)
        (fun y => x.link.now.val ≤ now.val → y.link.now.val ≤ now.val ∧ y.limit = x.limit) := by
    intro old new
    apply interface.Used.replace_loop1.fixpoint_induct
      (motive := fun f => ∀ (x : interface.Used D) (at_ : Usize),
        _root_.Counted.OkThen (f x at_) (fun y => x.link.now.val ≤ now.val → y.link.now.val ≤ now.val ∧ y.limit = x.limit))
    · (iterate 1 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
      apply _root_.Counted.okThen_func_admissible
    · intro _ ih x at_
      rw [_root_.Counted.okThen_iff]
      intro y hrun hx
      dsimp only at hrun
      split at hrun
      · obtain ⟨gc, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨addr, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨x1, hx1, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨o, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨x2, hx2, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨at1, _, hrun⟩ := Library.bind_ok_inv hrun
        have h1 : x1.link.now.val ≤ now.val ∧ x1.limit = x.limit := by
          split at hx1
          · exact hins x x1 addr false hx hx1
          · obtain rfl := Library.ok_inj hx1; exact ⟨hx, rfl⟩
        have h2 : x2.link.now.val ≤ now.val ∧ x2.limit = x1.limit := by
          cases o with
          | none => dsimp only at hx2; obtain rfl := Library.ok_inj hx2; exact ⟨h1.1, rfl⟩
          | some any =>
            dsimp only at hx2
            obtain ⟨_, _, hx2⟩ := Library.bind_ok_inv hx2
            split at hx2
            · obtain rfl := Library.ok_inj hx2; exact ⟨h1.1, rfl⟩
            · exact hins x1 x2 any true h1.1 hx2
        obtain ⟨hn, hl⟩ := ((_root_.Counted.okThen_iff _ _).mp (ih x2 at1)) y hrun h2.1
        exact ⟨hn, hl.trans (h2.2.trans h1.2)⟩
      · obtain rfl := Library.ok_inj hrun; exact ⟨hx, rfl⟩
  have hbcast_now : ∀ {s s' : PLink} {bs : Slice U32},
      Link.set_ipv4_broadcasts Effect.Places.placesMem s bs = ok s' → s'.now = s.now := by
    intro s s' bs hrun
    obtain ⟨w, hw⟩ := LinkEffect.set_ipv4_broadcasts_to_run Effect.Places.placesMem s bs s' hrun
    have hloop_now : ∀ {cur fin : PLink} {at_ : Usize},
        LinkEffect.SetIpv4BroadcastsLoopRun Effect.Places.placesMem cur at_ fin → fin.now = cur.now := by
      intro cur fin at_ r
      induction r with
      | done => rfl
      | clear _ hforgot _ _ _ hforget _ _ _ _ ih =>
        rw [LinkEffect.forget_neighbour_hint_eq, ok.injEq] at hforget; subst hforget
        exact ih.trans (by dsimp only [LinkEffect.forgottenHintLink]; rw [hforgot.frame])
      | keep _ hforgot _ _ _ _ _ ih => exact ih.trans (by rw [hforgot.frame])
    have htrim_fn : ∀ {a b : PLink}, LinkEffect.TrimNeighboursRun Effect.Places.placesMem a b → b.now = a.now := by
      intro a b ht; cases ht; rfl
    have htrim_now : w.afterTrim.now = w.afterLoop.now :=
      htrim_fn ((LinkEffect.trim_neighbours_effect Effect.Places.placesMem w.afterLoop w.afterTrim).mp hw.trimCall)
    have hloop_res := hloop_now hw.loopRun
    rw [hw.outEq]; exact htrim_now.trans hloop_res
  unfold interface.Used.set_ip_addrs at h
  obtain ⟨o, _, h⟩ := Library.bind_ok_inv h
  cases o with
  | none => dsimp only at h; obtain ⟨_, rfl⟩ := Library.ok_pair_inj h; exact ⟨hnow, rfl⟩
  | some _ =>
    dsimp only at h
    obtain ⟨⟨_, _, _, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    split at h
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj h; exact ⟨hnow, rfl⟩
    · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      split at h
      · obtain ⟨u1, hrep, h⟩ := Library.bind_ok_inv h
        obtain ⟨u2, hbcast, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj h
        have hu1 : u1.link.now.val ≤ now.val ∧ u1.limit = u.limit := by
          unfold interface.Used.replace at hrep
          obtain ⟨old, _, hrep⟩ := Library.bind_ok_inv hrep
          obtain ⟨new, _, hrep⟩ := Library.bind_ok_inv hrep
          obtain ⟨r1, hr1, hrep⟩ := Library.bind_ok_inv hrep
          obtain ⟨r2, hr2, hrep⟩ := Library.bind_ok_inv hrep
          obtain rfl := Library.ok_inj hrep
          obtain ⟨hn1, hl1⟩ := ((_root_.Counted.okThen_iff _ _).mp (hrep0 old new u 0#usize)) r1 hr1 hnow
          obtain ⟨hn2, hl2⟩ := ((_root_.Counted.okThen_iff _ _).mp (hrep1 old new r1 0#usize)) r2 hr2 hn1
          exact ⟨hn2, hl2.trans hl1⟩
        unfold interface.Used.answer_broadcasts at hbcast
        obtain ⟨⟨_, _⟩, _, hbcast⟩ := Library.bind_ok_inv hbcast; simp only [Std.uncurry_apply_pair] at hbcast
        obtain ⟨_, _, hbcast⟩ := Library.bind_ok_inv hbcast
        obtain ⟨l', hl', hbcast⟩ := Library.bind_ok_inv hbcast
        obtain rfl := Library.ok_inj hbcast
        exact ⟨by change l'.now.val ≤ now.val; rw [hbcast_now hl']; exact hu1.1, hu1.2⟩
      · obtain ⟨_, rfl⟩ := Library.ok_pair_inj h; exact ⟨hnow, rfl⟩

/-! ## 2. `supports_family`, `destination_slot`, `header` totality on router `Places` -/

/-- `Link::supports_family` is total on router `Places`. -/
theorem places_supports_family_ok (s : PLink) (a : fictionet_core.addresses.Address) :
    ∃ b, Link.supports_family Effect.Places.placesMem s a = ok b :=
  ⟨_, LinkEffect.supports_family_eq Effect.Places.placesMem s a⟩

private theorem places_place_of_loop0_le (used : Usize) (addr : U32) (nbs : Slice Neighbour)
    (hused : used.val ≤ nbs.length) :
    ∀ (k : Nat) (at_ : Usize), used.val - at_.val = k → at_.val ≤ used.val →
      ∃ idx, Link.place_of_loop0 used addr nbs at_ = ok idx ∧ idx.val ≤ nbs.length := by
  intro k; induction k with
  | zero =>
    intro at_ hk hle
    exact ⟨Slice.len nbs, by rw [Link.place_of_loop0.eq_1, ite_eq_right (by scalar_tac)],
      by simp⟩
  | succ k ih =>
    intro at_ hk hle
    have hlt : at_ < used := by scalar_tac
    obtain ⟨n, hn, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec nbs at_ (by omega))
    obtain ⟨b, hb⟩ : ∃ b, neighbour_matches n addr = ok b := by
      unfold neighbour_matches
      cases n.kept with
      | Empty => exact ⟨false, by simp [Std.bind_ok]⟩
      | Wanted | Unresolved | Resolved => exact ⟨decide (n.address = addr), by simp [Std.bind_ok]⟩
    rw [Link.place_of_loop0.eq_1, ite_eq_left hlt, hn, Std.bind_ok, hb, Std.bind_ok]
    cases b with
    | true => exact ⟨at_, rfl, by omega⟩
    | false =>
      obtain ⟨nxt, hnxt, hnxtv⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      simp only [Bool.false_eq_true, ↓reduceIte, hnxt, Std.bind_ok]
      exact ih nxt (by scalar_tac) (by scalar_tac)

private theorem places_place_of_loop1_le (used : Usize) (addr : U32) (nbs : Slice Neighbour)
    (hused : used.val ≤ nbs.length) :
    ∀ (k : Nat) (at_ : Usize), used.val - at_.val = k → at_.val ≤ used.val →
      ∃ idx, Link.place_of_loop1 used addr nbs at_ = ok idx ∧ idx.val ≤ nbs.length := by
  intro k; induction k with
  | zero =>
    intro at_ hk hle
    exact ⟨Slice.len nbs, by rw [Link.place_of_loop1.eq_1, ite_eq_right (by scalar_tac)],
      by simp⟩
  | succ k ih =>
    intro at_ hk hle
    have hlt : at_ < used := by scalar_tac
    obtain ⟨n, hn, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec nbs at_ (by omega))
    obtain ⟨b, hb⟩ : ∃ b, neighbour_matches n addr = ok b := by
      unfold neighbour_matches
      cases n.kept with
      | Empty => exact ⟨false, by simp [Std.bind_ok]⟩
      | Wanted | Unresolved | Resolved => exact ⟨decide (n.address = addr), by simp [Std.bind_ok]⟩
    rw [Link.place_of_loop1.eq_1, ite_eq_left hlt, hn, Std.bind_ok, hb, Std.bind_ok]
    cases b with
    | true => exact ⟨at_, rfl, by omega⟩
    | false =>
      obtain ⟨nxt, hnxt, hnxtv⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      simp only [Bool.false_eq_true, ↓reduceIte, hnxt, Std.bind_ok]
      exact ih nxt (by scalar_tac) (by scalar_tac)

/-- `Link::place_of` returns an index at most `8` when `neighbours_used ≤ 8` and
`neighbour_hint.at < 8`. -/
theorem places_place_of_ok_le (s : PLink) (addr : U32)
    (hused : s.neighbours_used.val ≤ 8) (hhint : s.neighbour_hint.at.val < 8) :
    ∃ idx, Link.place_of Effect.Places.placesMem s addr = ok idx ∧ idx.val ≤ 8 := by
  have h8 : s.neighbours.to_slice.length = 8 := by
    simp [Slice.length, Array.val_to_slice, s.neighbours.property]
  unfold Link.place_of
  change ∃ idx, (do
    let nbs ← Array.Insts.CoreConvertAsRefSlice.as_ref s.neighbours
    if s.neighbour_hint.until != 0#u64 then
      if s.neighbour_hint.address = addr then ok s.neighbour_hint.at
      else Link.place_of_loop0 s.neighbours_used addr nbs 0#usize
    else Link.place_of_loop1 s.neighbours_used addr nbs 0#usize) = ok idx ∧ idx.val ≤ 8
  simp only [LinkLayerState.array_as_ref_eq, Std.bind_ok]
  split
  · split
    · exact ⟨s.neighbour_hint.at, rfl, by omega⟩
    · obtain ⟨idx, hidx, hle⟩ := places_place_of_loop0_le s.neighbours_used addr s.neighbours.to_slice
        (by omega) s.neighbours_used.val 0#usize (by scalar_tac) (by scalar_tac)
      exact ⟨idx, hidx, by omega⟩
  · obtain ⟨idx, hidx, hle⟩ := places_place_of_loop1_le s.neighbours_used addr s.neighbours.to_slice
      (by omega) s.neighbours_used.val 0#usize (by scalar_tac) (by scalar_tac)
    exact ⟨idx, hidx, by omega⟩

/-- `Link::held` is total on router `Places` and implies `at_ < 8` when `true`. -/
theorem places_held_ok (s : PLink) (at_ : Usize) (now : U64) :
    ∃ b, Link.held Effect.Places.placesMem s at_ now = ok b ∧ (b = true → at_.val < 8) := by
  have h8 : s.neighbours.to_slice.length = 8 := by
    simp [Slice.length, Array.val_to_slice, s.neighbours.property]
  unfold Link.held
  change ∃ b, (do
    let nbs ← Array.Insts.CoreConvertAsRefSlice.as_ref s.neighbours
    if at_ >= Slice.len nbs then ok false
    else do
      let n ← Slice.index_usize nbs at_
      let b ← match n.kept with
        | .Empty => ok false
        | .Wanted => ok false
        | .Unresolved => ok false
        | .Resolved => ok true
      ok (b && (now < n.until))) = ok b ∧ (b = true → at_.val < 8)
  simp only [LinkLayerState.array_as_ref_eq, Std.bind_ok]
  by_cases hge : at_ >= Slice.len s.neighbours.to_slice
  · exact ⟨false, by simp [hge], by simp⟩
  · have hlt : at_.val < 8 := by rw [← h8]; scalar_tac
    obtain ⟨n, hn, _⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.neighbours.to_slice at_ (by omega))
    simp only [hge, ↓reduceIte, hn, Std.bind_ok]
    cases n.kept with
    | Empty | Wanted | Unresolved => exact ⟨false, by simp [Std.bind_ok], fun _ => hlt⟩
    | Resolved => exact ⟨decide (now < n.until), by simp [Std.bind_ok], fun _ => hlt⟩

theorem places_lookup_slot_ok (s : PLink) (addr : U32) (now : U64)
    (hused : s.neighbours_used.val ≤ 8) :
    ∃ o, Link.lookup_slot Effect.Places.placesMem s addr now = ok o ∧
      ∀ idx mac, o = some (idx, mac) → idx.val < 8 := by
  have h8 : s.neighbours.to_slice.length = 8 := by
    simp [Slice.length, Array.val_to_slice, s.neighbours.property]
  unfold Link.lookup_slot
  obtain ⟨at_, hat⟩ := places_place_of_ok s addr hused
  obtain ⟨b, hb, hblt⟩ := places_held_ok s at_ now
  change ∃ o, (do
    let at1 ← Link.place_of Effect.Places.placesMem s addr
    let b1 ← Link.held Effect.Places.placesMem s at1 now
    if b1 then do
      let sl ← Array.Insts.CoreConvertAsRefSlice.as_ref s.neighbours
      let n ← Slice.index_usize sl at1
      ok (some (at1, n.link))
    else ok none) = ok o ∧ _
  simp only [hat, hb, Std.bind_ok]
  cases b with
  | false => exact ⟨none, rfl, fun _ _ h => nomatch h⟩
  | true =>
    have hlt := hblt rfl
    obtain ⟨n, hn, _⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.neighbours.to_slice at_ (by omega))
    exact ⟨some (at_, n.link), by simp only [↓reduceIte, LinkLayerState.array_as_ref_eq, hn, Std.bind_ok],
      fun idx mac heq => by cases heq; exact hlt⟩

theorem places_broadcast4_ok (s : PLink) (addr : U32) :
    ∃ b, Link.broadcast4 Effect.Places.placesMem s addr = ok b := by
  obtain ⟨b, hb, _⟩ := LinkStationSend.ok_of_spec
    (LinkStationSend.broadcast4_spec Effect.Places.placesMem s s.ipv4_broadcasts.to_slice
      (LinkLayerState.array_as_ref_eq s.ipv4_broadcasts) addr)
  exact ⟨b, hb⟩

theorem places_remember_neighbour_ok (s : PLink) (at_ : Usize) (hlt : at_.val < 8) :
    ∃ s', Link.remember_neighbour Effect.Places.placesMem s at_ = ok s' ∧
      s' = { s with neighbour_hint := s'.neighbour_hint } := by
  have h8 : s.neighbours.to_slice.length = 8 := by
    simp [Slice.length, Array.val_to_slice, s.neighbours.property]
  obtain ⟨n, hn, _⟩ := LinkStationSend.ok_of_spec
    (Slice.index_usize_spec s.neighbours.to_slice at_ (by omega))
  exact ⟨{ s with neighbour_hint := LinkEffect.hintOf at_ n },
    (LinkEffect.remember_neighbour_effect Effect.Places.placesMem s _ at_).mpr
      (.ok (LinkLayerState.array_as_ref_eq s.neighbours) hn), rfl⟩

theorem places_destination_slot_ok (s : PLink) (hop : fictionet_core.addresses.Address)
    (hinv : PlacesLinkInv s) :
    ∃ o slot, Link.destination_slot Effect.Places.placesMem s hop = ok (o, slot) ∧
      (slot ≠ core.num.Usize.MAX → slot.val < 8) := by
  unfold Link.destination_slot
  cases hop with
  | V4 a =>
    simp only [lift, Std.bind_ok]
    set addr := core.num.U32.from_be_bytes a
    by_cases hll : addr = LINK_LOCAL_BROADCAST
    · exact ⟨some BROADCAST, core.num.Usize.MAX, by simp [hll], fun h => absurd rfl h⟩
    · simp only [hll, ↓reduceIte]
      have hcl : ∃ o, Link.cached_link Effect.Places.placesMem s addr s.now = ok o := by
        unfold Link.cached_link
        by_cases h1 : s.neighbour_hint.address = addr
        · by_cases h2 : s.now < s.neighbour_hint.until
          · exact ⟨some s.neighbour_hint.link, by simp [h1, h2]⟩
          · exact ⟨none, by simp [h1, h2]⟩
        · exact ⟨none, by simp [h1]⟩
      obtain ⟨co, hco⟩ := hcl
      simp only [hco, Std.bind_ok]
      cases co with
      | some mac => exact ⟨some mac, core.num.Usize.MAX, rfl, fun h => absurd rfl h⟩
      | none =>
        by_cases hmax : addr = core.num.U32.MAX
        · exact ⟨some BROADCAST, core.num.Usize.MAX, by simp [hmax], fun h => absurd rfl h⟩
        · simp only [hmax, ↓reduceIte]
          obtain ⟨b0, hb0, _⟩ := LinkStationSend.ok_of_spec (Array.index_usize_spec a 0#usize (by scalar_tac))
          have hsh : (b0 >>> 4#i32) ⦃ fun _ => True ⦄ := by step
          obtain ⟨b0s, hb0s, _⟩ := LinkStationSend.ok_of_spec hsh
          simp only [hb0, hb0s, Std.bind_ok]
          by_cases hm : b0s = 14#u8
          · obtain ⟨b1, hb1, _⟩ := LinkStationSend.ok_of_spec (Array.index_usize_spec a 1#usize (by scalar_tac))
            obtain ⟨b2, hb2, _⟩ := LinkStationSend.ok_of_spec (Array.index_usize_spec a 2#usize (by scalar_tac))
            obtain ⟨b3, hb3, _⟩ := LinkStationSend.ok_of_spec (Array.index_usize_spec a 3#usize (by scalar_tac))
            exact ⟨some (Array.make 6#usize [1#u8, 0#u8, 94#u8, b1 &&& 127#u8, b2, b3]), core.num.Usize.MAX,
              by simp [hm, hb1, hb2, hb3, Std.bind_ok], fun h => absurd rfl h⟩
          · simp only [hm, ↓reduceIte]
            obtain ⟨lo, hlo, hlol⟩ := places_lookup_slot_ok s addr s.now hinv.neighbours_used_le
            simp only [hlo, Std.bind_ok]
            cases lo with
            | some p =>
              exact ⟨some p.2, p.1, rfl, fun _ => hlol p.1 p.2 rfl⟩
            | none =>
              obtain ⟨b3, hb3, _⟩ := LinkStationSend.ok_of_spec (Array.index_usize_spec a 3#usize (by scalar_tac))
              simp only [hb3, Std.bind_ok]
              by_cases h3 : (b3 &&& 3#u8) = 3#u8
              · obtain ⟨bb, hbb⟩ := places_broadcast4_ok s addr
                simp only [h3, ↓reduceIte, hbb, Std.bind_ok]
                cases bb <;> exact ⟨_, core.num.Usize.MAX, rfl, fun h => absurd rfl h⟩
              · exact ⟨none, core.num.Usize.MAX, by simp [h3], fun h => absurd rfl h⟩
  | V6 a =>
    have hdis : ∃ b, Link.ipv6_disabled Effect.Places.placesMem s = ok b := by
      unfold Link.ipv6_disabled; exact ⟨_, rfl⟩
    obtain ⟨dis, hdis⟩ := hdis
    simp only [hdis, Std.bind_ok]
    cases dis with
    | true => exact ⟨none, core.num.Usize.MAX, rfl, fun h => absurd rfl h⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨b0, hb0, _⟩ := LinkStationSend.ok_of_spec (Array.index_usize_spec a 0#usize (by scalar_tac))
      simp only [hb0, Std.bind_ok]
      by_cases hm : b0 = 255#u8
      · obtain ⟨b12, hb12, _⟩ := LinkStationSend.ok_of_spec (Array.index_usize_spec a 12#usize (by scalar_tac))
        obtain ⟨b13, hb13, _⟩ := LinkStationSend.ok_of_spec (Array.index_usize_spec a 13#usize (by scalar_tac))
        obtain ⟨b14, hb14, _⟩ := LinkStationSend.ok_of_spec (Array.index_usize_spec a 14#usize (by scalar_tac))
        obtain ⟨b15, hb15, _⟩ := LinkStationSend.ok_of_spec (Array.index_usize_spec a 15#usize (by scalar_tac))
        exact ⟨some (Array.make 6#usize [51#u8, 51#u8, b12, b13, b14, b15]), core.num.Usize.MAX,
          by simp [hm, hb12, hb13, hb14, hb15, Std.bind_ok], fun h => absurd rfl h⟩
      · obtain ⟨hw, hhw⟩ := places_nd_resolved_ok s.nd (core.num.U128.from_be_bytes a)
        exact ⟨hw, core.num.Usize.MAX, by simp [hm, lift, hhw, Std.bind_ok], fun h => absurd rfl h⟩

theorem places_destination_for_send_ok (s : PLink) (hop : fictionet_core.addresses.Address)
    (hinv : PlacesLinkInv s) :
    ∃ o s', Link.destination_for_send Effect.Places.placesMem s hop = ok (o, s') ∧
      s' = { s with neighbour_hint := s'.neighbour_hint } := by
  obtain ⟨o, slot, hslot, hlt⟩ := places_destination_slot_ok s hop hinv
  by_cases hmax : slot = core.num.Usize.MAX
  · exact ⟨o, s, (LinkEffect.destination_for_send_effect Effect.Places.placesMem s hop (o, s)).mpr
      (.kept hslot hmax), rfl⟩
  · obtain ⟨s', hrem, hfr⟩ := places_remember_neighbour_ok s slot (hlt hmax)
    exact ⟨o, s', (LinkEffect.destination_for_send_effect Effect.Places.placesMem s hop (o, s')).mpr
      (.remembered hslot hmax hrem), hfr⟩

theorem places_header_ok (s : PLink) (f : fictionet_interface_packets.Frame U32)
    (hinv : PlacesLinkInv s) :
    ∃ s1 l',
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
        Effect.Places.placesMem s f = ok (s1, l') ∧
      PlacesLinkInv l' ∧ l'.now = s.now ∧ l'.medium = s.medium ∧
      (∀ link, s1 = .Now link → link.len.val ≤ 14 ∧ link.least.val ≤ 64 ∧
        (s.medium = .Ethernet → link.len.val = 14 ∧ link.least.val = 60)) := by
  have hunres : ∃ r, Link.unresolved Effect.Places.placesMem s f.next_hop = ok r ∧ ∀ hd, r ≠ .Now hd := by
    unfold Link.unresolved
    obtain ⟨rf, hrf⟩ := places_resolution_failed_ok s f.next_hop
    simp only [hrf, Std.bind_ok]
    cases rf with
    | true => exact ⟨.Never .LocalNetwork, rfl, fun _ h => by cases h⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases f.next_hop with
      | V4 _ =>
        dsimp only
        by_cases h0 : s.addresses_len = 0#usize
        · exact ⟨.Never .LocalNetwork, by simp [h0], fun _ h => by cases h⟩
        · exact ⟨.Later, by simp [h0], fun _ h => by cases h⟩
      | V6 _ =>
        dsimp only
        obtain ⟨src, hsrc⟩ := places_nd_assigned_source_ok s.nd hinv.own_len_le
        obtain ⟨tent, htent⟩ := places_nd_has_tentative_ok s.nd hinv.own_len_le
        simp only [hsrc, htent, Std.bind_ok]
        by_cases h1 : src = 0#u128
        · cases tent with
          | false => exact ⟨.Never .LocalNetwork, by simp [h1], fun _ h => by cases h⟩
          | true => exact ⟨.Later, by simp, fun _ h => by cases h⟩
        · exact ⟨.Later, by simp [h1], fun _ h => by cases h⟩
  have hdec : ∃ d, Link.decide Effect.Places.placesMem s f = ok d ∧
      ∀ hd, d = .Now hd → hd.requested.2 ≠ core.num.Usize.MAX → hd.requested.2.val < 8 := by
    unfold Link.decide
    obtain ⟨bs, hbs⟩ := places_supports_family_ok s f.next_hop
    rw [hbs, Std.bind_ok]
    cases bs with
    | false =>
      exact ⟨.Never .LocalNetwork, rfl, fun _ h => by cases h⟩
    | true =>
      simp only [↓reduceIte, LinkEffect.fits_mtu_eq, Std.bind_ok]
      by_cases hmtu : decide (f.bytes ≤ LinkEffect.sendMtu s f.next_hop) = true
      · simp only [hmtu, ↓reduceIte]
        cases hm : s.medium with
        | Ip =>
          simp only [Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte]
          exact ⟨.Now { len := 0#usize, requested := (Array.repeat 6#usize 0#u8, core.num.Usize.MAX), least := 0#usize },
            rfl, fun hd heq hne => by cases heq; exact absurd rfl hne⟩
        | Ethernet =>
          simp only [Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
          have hinv' : PlacesLinkInv { s with medium := .Ethernet } := placesLinkInv_copy hinv
          cases hhop : f.next_hop with
          | V4 a =>
            dsimp only
            obtain ⟨o, slot, hslot, hlt⟩ := places_destination_slot_ok { s with medium := .Ethernet } (.V4 a) hinv'
            simp only [hslot, Std.bind_ok, Std.uncurry_apply_pair]
            cases o with
            | some mac =>
              exact ⟨.Now { len := HEADER, requested := (mac, slot), least := MIN_FRAME },
                rfl, fun hd heq hne => by cases heq; exact hlt hne⟩
            | none =>
              obtain ⟨r, hr, hrne⟩ := hunres
              have hr' : Link.unresolved Effect.Places.placesMem { s with medium := .Ethernet } (.V4 a) = ok r := by
                have hse : { s with medium := .Ethernet } = s := by cases s; simp_all
                rw [hse, ← hhop]; exact hr
              exact ⟨r, hr', fun hd h => absurd h (hrne hd)⟩
          | V6 a =>
            dsimp only
            simp only [lift, Std.bind_ok]
            by_cases hspec : (core.num.U128.from_be_bytes a = 0#u128) || (core.num.U128.from_be_bytes a = 1#u128)
            · exact ⟨.Never .LocalNetwork, by simp [hspec], fun _ h => by cases h⟩
            · simp only [hspec]
              obtain ⟨o, slot, hslot, hlt⟩ := places_destination_slot_ok { s with medium := .Ethernet } (.V6 a) hinv'
              simp only [hslot, Std.bind_ok, Std.uncurry_apply_pair]
              cases o with
              | some mac =>
                exact ⟨.Now { len := HEADER, requested := (mac, slot), least := MIN_FRAME },
                  rfl, fun hd heq hne => by cases heq; exact hlt hne⟩
              | none =>
                obtain ⟨r, hr, hrne⟩ := hunres
                have hr' : Link.unresolved Effect.Places.placesMem { s with medium := .Ethernet } (.V6 a) = ok r := by
                  have hse : { s with medium := .Ethernet } = s := by cases s; simp_all
                  rw [hse, ← hhop]; exact hr
                exact ⟨r, hr', fun hd h => absurd h (hrne hd)⟩
      · simp only [hmtu]
        unfold Link.mtu_for
        cases f.next_hop with
        | V4 _ => exact ⟨.Never (.TooLarge s.device_mtu), by simp [Std.bind_ok], fun _ h => by cases h⟩
        | V6 _ => exact ⟨.Never (.TooLarge s.nd.link_mtu), by simp [Std.bind_ok], fun _ h => by cases h⟩
  obtain ⟨d, hd, hslot_lt⟩ := hdec
  obtain ⟨ans, l', hprep⟩ : ∃ ans l', Link.prepare_header Effect.Places.placesMem s f = ok (ans, l') := by
    unfold Link.prepare_header
    rw [hd, Std.bind_ok]
    cases d with
    | Later => exact ⟨_, s, rfl⟩
    | Never why => exact ⟨_, s, rfl⟩
    | Now h =>
      rcases h with ⟨len, ⟨mac, slot⟩, least⟩
      dsimp only
      by_cases hmax : slot = core.num.Usize.MAX
      · exact ⟨.Now { len, requested := mac, least }, s, by simp [hmax]⟩
      · obtain ⟨l', hrem, _⟩ := places_remember_neighbour_ok s slot (hslot_lt _ rfl hmax)
        have hne_val : slot.val ≠ Usize.max := fun h => hmax (UScalar.eq_of_val_eq h)
        exact ⟨.Now { len, requested := mac, least }, l', by simp [hne_val, hrem, Std.bind_ok]⟩
  have hhdr := (LinkEffect.send_to_header Effect.Places.placesMem s f ans l' hprep).2
  obtain ⟨hinv', hfr⟩ := places_header_inv_frame hinv hhdr
  refine ⟨_, l', hhdr, hinv', by rw [hfr], by rw [hfr], ?_⟩
  intro link hlink
  have hans := LinkEffect.header_answer_of_ok Effect.Places.placesMem s l' f _ hhdr
  rw [hlink] at hans
  cases (LinkEffect.header_effect Effect.Places.placesMem s f (.Now link)).mp hans with
  | bare _ _ hip =>
    exact ⟨by decide, by decide, fun heth => by rw [hip] at heth; cases heth⟩
  | v4 _ _ _ send =>
    cases send with
    | resolved =>
      have h14 : (HEADER : Usize).val = 14 := by simp [LinkEffect.header_eq]
      have h60 : (MIN_FRAME : Usize).val = 60 := by simp [LinkEffect.min_frame_eq]
      exact ⟨by simp [LinkEffect.resolvedHeader, h14], by simp [LinkEffect.resolvedHeader, h60],
        fun _ => ⟨by simp [LinkEffect.resolvedHeader, h14], by simp [LinkEffect.resolvedHeader, h60]⟩⟩
  | v6 _ _ _ _ send =>
    cases send with
    | resolved =>
      have h14 : (HEADER : Usize).val = 14 := by simp [LinkEffect.header_eq]
      have h60 : (MIN_FRAME : Usize).val = 60 := by simp [LinkEffect.min_frame_eq]
      exact ⟨by simp [LinkEffect.resolvedHeader, h14], by simp [LinkEffect.resolvedHeader, h60],
        fun _ => ⟨by simp [LinkEffect.resolvedHeader, h14], by simp [LinkEffect.resolvedHeader, h60]⟩⟩
end RouterProofs.Top
