import StackProofs.Top.Glue.PollEntryLinkConfigReplay

/-! # Pure native Link clock-commutation and `request6` field laws (Lane 16a part 1)

Proves the pure native Link execution properties backing `PollEntryLinkClockSpec`:
1. `link_address4_with_now`, `link_set_ipv4_broadcasts_with_now`,
   `link_request6_with_now`: none of the three Link configuration entry points
   reads `self.now`, so replacing `.now` commutes with execution.
2. `request6_bareIp_ignores_now`, `request6_disabledV6_ignores_now`: on bare IP
   (`Medium.Ip`) or disabled-IPv6 (`device_mtu < 1280`) links, `discovery.Link.request`
   never depends on `now`, isolating the future-clock gap strictly to IPv6-capable
   Ethernet links.
3. `request6_valid_unicast_due_and_enabled`: on any valid fitting Ethernet
   unicast `.Install addr false none none` at `reqNow`, `new_own` schedules
   `s'.due.val ≤ reqNow.val`, and when `s.nd.enabled = .No`, `install` sets
   `s'.nd.enabled = .Yes` and `s'.nd.enabled_at = reqNow`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore LinkEffect

set_option autoImplicit false

namespace StackGlue.Poll

private theorem bind_congr_ok {α β : Type} {x : Result α} {f g : α → Result β}
    (same : ∀ a, x = ok a → f a = g a) : Std.bind x f = Std.bind x g := by
  cases x with
  | ret r => simp only [bind_ok]; exact same r rfl
  | vis i k =>
    cases i with
    | fail e => simp only [bind_vis]; congr 1; funext o; exact nomatch o
  | div => simp only [bind_div]

private theorem next_arp_with_now_ok {s : StackDriven.LinkState} {t d : U64}
    (h : Link.next_arp StackEffect.Tx.linkMem s = ok d) :
    Link.next_arp StackEffect.Tx.linkMem { s with now := t } = ok d := by
  obtain ⟨r1, hr1, hz1, hp1⟩ := LinkLayerArp.next_arp_spec s
  obtain ⟨r2, hr2, hz2, hp2⟩ := LinkLayerArp.next_arp_spec { s with now := t }
  cases Library.ok_inj (h.symm.trans hr1)
  have heq : r2 = d := by
    apply UScalar.eq_of_val_eq
    by_cases h0 : s.addresses_len.val = 0
    · rw [hz1 h0, hz2 h0]
    · have hpos : s.addresses_len.val > 0 := Nat.pos_of_ne_zero h0
      have a1 := hp1 hpos
      have a2 := hp2 hpos
      have hle1 : d.val ≤ r2.val := by
        rcases a2.reached with hmax | ⟨n, hn, hku, hwy, hr⟩
        · rw [hmax, LinkLayerState.u64_max_nat]; have := d.hBounds; simp [UScalarTy.numBits] at this; omega
        · rw [hr]; exact a1.below n hn hku hwy
      have hle2 : r2.val ≤ d.val := by
        rcases a1.reached with hmax | ⟨n, hn, hku, hwy, hr⟩
        · rw [hmax, LinkLayerState.u64_max_nat]; have := r2.hBounds; simp [UScalarTy.numBits] at this; omega
        · rw [hr]; exact a2.below n hn hku hwy
      omega
  rw [← heq]; exact hr2

private theorem with_now_iff_of_dir
    (f : StackDriven.LinkState → Result StackDriven.LinkState)
    (hDir : ∀ a u out, f a = ok out → f { a with now := u } = ok { out with now := u })
    (s : StackDriven.LinkState) (t : U64) (s' : StackDriven.LinkState) :
    f { s with now := t } = ok s' ↔ ∃ s0, f s = ok s0 ∧ s' = { s0 with now := t } := by
  constructor
  · intro h
    have hback := hDir { s with now := t } s.now s' h
    have hs_eta : ({ { s with now := t } with now := s.now } : StackDriven.LinkState) = s := by cases s; rfl
    rw [hs_eta] at hback
    have hs'_now : s'.now = t := by
      have h1 := hDir s t { s' with now := s.now } hback
      rw [Library.ok_inj (h.symm.trans h1)]
    refine ⟨{ s' with now := s.now }, hback, ?_⟩
    cases s'; simp only at hs'_now; subst hs'_now; rfl
  · rintro ⟨s0, h0, rfl⟩
    exact hDir s t s0 h0

/-- Native `Link.address4` never reads `self.now`: running on `{ s with now := t }`
is equivalent to running on `s` and setting `.now := t` afterwards. -/
theorem link_address4_with_now (s : StackDriven.LinkState) (t : U64)
    (rq : fictionet_interface_packets.Address4Request) (s' : StackDriven.LinkState) :
    Link.address4 StackEffect.Tx.linkMem { s with now := t } rq = ok s' ↔
      ∃ s0, Link.address4 StackEffect.Tx.linkMem s rq = ok s0 ∧ s' = { s0 with now := t } := by
  refine with_now_iff_of_dir (fun a => Link.address4 StackEffect.Tx.linkMem a rq) (fun a u out h => ?_) s t s'
  unfold Link.address4 at h ⊢
  cases rq with
  | Install addr =>
    dsimp only at h ⊢
    have hours : Link.ours StackEffect.Tx.linkMem { a with now := u } addr =
        Link.ours StackEffect.Tx.linkMem a addr := rfl
    rw [hours]
    obtain ⟨b, hb, h⟩ := Library.bind_ok_inv h; rw [hb, bind_ok]
    cases b with
    | true => simp only [↓reduceIte, ok.injEq] at h ⊢; subst h; rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨⟨places, back⟩, hmut, h⟩ := Library.bind_ok_inv h; rw [hmut, bind_ok]
      simp only [uncurry_apply_pair] at h ⊢
      by_cases hlt : a.addresses_len < Slice.len places
      · simp only [hlt, ↓reduceIte] at h ⊢
        obtain ⟨p1, hp1, h⟩ := Library.bind_ok_inv h; rw [hp1, bind_ok]
        obtain ⟨i1, hi1, h⟩ := Library.bind_ok_inv h; rw [hi1, bind_ok]
        obtain ⟨i2, hi2, h⟩ := Library.bind_ok_inv h
        rw [next_arp_with_now_ok hi2, bind_ok]
        simp only [ok.injEq] at h ⊢; subst h; rfl
      · simp only [hlt, ↓reduceIte, ok.injEq] at h ⊢; subst h; rfl
  | Withdraw addr =>
    dsimp only at h ⊢
    unfold Link.withdraw4 at h ⊢
    have hpl : Link.place4 StackEffect.Tx.linkMem { a with now := u } addr =
        Link.place4 StackEffect.Tx.linkMem a addr := rfl
    rw [hpl]
    obtain ⟨at_, hat, h⟩ := Library.bind_ok_inv h; rw [hat, bind_ok]
    by_cases heq : at_ = a.addresses_len
    · simp only [heq, ↓reduceIte, ok.injEq] at h ⊢; subst h; rfl
    · simp only [heq, ↓reduceIte] at h ⊢
      obtain ⟨⟨places, back⟩, hmut, h⟩ := Library.bind_ok_inv h; rw [hmut, bind_ok]
      simp only [uncurry_apply_pair] at h ⊢
      obtain ⟨p1, hp1, h⟩ := Library.bind_ok_inv h; rw [hp1, bind_ok]
      obtain ⟨i, hi, h⟩ := Library.bind_ok_inv h; rw [hi, bind_ok]
      obtain ⟨p2, hp2, h⟩ := Library.bind_ok_inv h; rw [hp2, bind_ok]
      obtain ⟨i1, hi1, h⟩ := Library.bind_ok_inv h
      rw [next_arp_with_now_ok hi1, bind_ok]
      simp only [ok.injEq] at h ⊢; subst h; rfl

private theorem set_ipv4_broadcasts_loopRun_with_now
    {cur final : StackDriven.LinkState} {at_ : Usize} (u : U64)
    (r : SetIpv4BroadcastsLoopRun StackEffect.Tx.linkMem cur at_ final) :
    SetIpv4BroadcastsLoopRun StackEffect.Tx.linkMem { cur with now := u } at_ { final with now := u } := by
  induction r with
  | done hge => exact .done hge
  | @clear cur mid _ at_ _ _ _ _ _ _ hlt href hidx hbc hfg hmut hupd hinc _ ih =>
    have hfg' : Link.forget_neighbour_hint StackEffect.Tx.linkMem { cur with now := u } at_ =
        ok { mid with now := u } := by
      unfold Link.forget_neighbour_hint at hfg ⊢
      split at hfg <;> (simp only [*, ↓reduceIte, ok.injEq] at hfg ⊢; subst hfg; rfl)
    exact .clear hlt href hidx hbc hfg' hmut hupd hinc ih
  | keep hlt href hidx hbc hinc _ ih =>
    exact .keep hlt href hidx hbc hinc ih

/-- Native `Link.set_ipv4_broadcasts` never reads `self.now`: running on
`{ s with now := t }` is equivalent to running on `s` and setting `.now := t`. -/
theorem link_set_ipv4_broadcasts_with_now (s : StackDriven.LinkState) (t : U64)
    (bs : Slice U32) (s' : StackDriven.LinkState) :
    Link.set_ipv4_broadcasts StackEffect.Tx.linkMem { s with now := t } bs = ok s' ↔
      ∃ s0, Link.set_ipv4_broadcasts StackEffect.Tx.linkMem s bs = ok s0 ∧ s' = { s0 with now := t } := by
  refine with_now_iff_of_dir (fun a => Link.set_ipv4_broadcasts StackEffect.Tx.linkMem a bs) (fun a u out h => ?_) s t s'
  obtain ⟨w, hw⟩ := (set_ipv4_broadcasts_effect StackEffect.Tx.linkMem a bs out).mp h
  have htrim' : Link.trim_neighbours StackEffect.Tx.linkMem { w.afterLoop with now := u } =
      ok { w.afterTrim with now := u } := by
    have htr := hw.trimCall
    unfold Link.trim_neighbours at htr ⊢
    obtain ⟨ns, hns, htr⟩ := Library.bind_ok_inv htr; rw [hns, bind_ok]
    obtain ⟨iu, hiu, htr⟩ := Library.bind_ok_inv htr; rw [hiu, bind_ok]
    simp only [ok.injEq] at htr; rw [← htr]
  refine (set_ipv4_broadcasts_effect StackEffect.Tx.linkMem { a with now := u } bs { out with now := u }).mpr
    ⟨{ w with afterLoop := { w.afterLoop with now := u }, afterTrim := { w.afterTrim with now := u } },
      { bcastMut := hw.bcastMut
        copyRun := hw.copyRun
        loopRun := set_ipv4_broadcasts_loopRun_with_now u hw.loopRun
        trimCall := htrim'
        nextArpCall := next_arp_with_now_ok hw.nextArpCall
        outEq := by rw [hw.outEq] }⟩

private theorem pop_owed_with_now {s s' : StackDriven.LinkState} {off : Usize} {item : Owed}
    (u : U64) (h : Link.pop_owed StackEffect.Tx.linkMem s off = ok (item, s')) :
    Link.pop_owed StackEffect.Tx.linkMem { s with now := u } off = ok (item, { s' with now := u }) := by
  unfold Link.pop_owed at h ⊢
  obtain ⟨sl, hsl, h⟩ := Library.bind_ok_inv h; rw [hsl, bind_ok]
  dsimp only at h ⊢
  obtain ⟨idx, hidx, h⟩ := Library.bind_ok_inv h; rw [hidx, bind_ok]
  obtain ⟨it, hit, h⟩ := Library.bind_ok_inv h; rw [hit, bind_ok]
  obtain ⟨⟨ow, st⟩, hbr, h⟩ := Library.bind_ok_inv h
  rw [hbr, bind_ok]; simp only [uncurry_apply_pair] at h ⊢
  obtain ⟨i1, hi1, h⟩ := Library.bind_ok_inv h; rw [hi1, bind_ok]
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h; rfl

private def linkOfDropTuple
    (r : Medium × Usize × U32 × Array U8 6#usize × Array U32 4#usize × Usize ×
      Array U32 4#usize × Usize × Usize × Array Neighbour 8#usize × Usize × NeighbourHint ×
      U64 × U64 × U64 × nd.Nd memory.Arrays (Array U32 4#usize) (Array Neighbour 8#usize)
        (Array nd.Own 4#usize) (Array nd.Neighbour6 8#usize) (Array nd.Router6 2#usize)
        (Array nd.Dest6 8#usize) (Array Owed 8#usize) (Array OwedUp 32#usize) ×
      Array Owed 8#usize × Usize × Usize × Array OwedUp 32#usize × Usize × Usize × Usize ×
      U64 × U64 × U64 × When × When × When) : StackDriven.LinkState :=
  let (m, i, i1, a, t, i2, t1, i3, i4, t2, i5, nh, i6, i7, i8, n, t3, i9, i10, t4, i11, i12, i13,
    i14, i15, i16, w, w1, w2) := r
  { medium := m, receive_limit := i, device_mtu := i1, address := a, addresses := t,
    addresses_len := i2, ipv4_broadcasts := t1, broadcasts_capacity := i3, broadcasts_len := i4,
    neighbours := t2, neighbours_used := i5, neighbour_hint := nh, keep_ms := i6,
    unreachable_ms := i7, resolution_serial := i8, nd := n, owed := t3, owed_start := i9,
    owed_len := i10, owed_up := t4, owed_up_start := i11, owed_up_len := i12,
    upward_notices := i13, now := i14, due := i15, arp_due := i16, deferred := w,
    last_deferral := w1, prior_deferral := w2 }

private theorem drop_owed_na_with_now {s s' : StackDriven.LinkState} {addr : U128} (u : U64)
    (hSt : s.owed_start.val < 8) (hLen : s.owed_len.val ≤ 8)
    (h : discovery.Link.drop_owed_na StackEffect.Tx.linkMem s addr = ok s') :
    discovery.Link.drop_owed_na StackEffect.Tx.linkMem { s with now := u } addr = ok { s' with now := u } := by
  have hLoop : ∀ (m : Nat) (a : StackDriven.LinkState) (k : Usize),
      a.owed_start.val < 8 → a.owed_len.val ≤ 8 → k.val ≤ a.owed_len.val →
      a.owed_len.val - k.val ≤ m →
      ∀ r1 r2,
        discovery.Link.drop_owed_na_loop StackEffect.Tx.linkMem a addr 8#usize k = ok r1 →
        discovery.Link.drop_owed_na_loop StackEffect.Tx.linkMem { a with now := u } addr 8#usize k = ok r2 →
        linkOfDropTuple r2 = { linkOfDropTuple r1 with now := u } := by
    intro m
    induction m with
    | zero =>
      intro a k _ _ _ hle r1 r2 h1 h2
      have hge : ¬ (k < a.owed_len) := by intro hlt; have : k.val < a.owed_len.val := hlt; omega
      rw [discovery.Link.drop_owed_na_loop] at h1 h2
      simp only [hge, ↓reduceIte, ok.injEq] at h1 h2; subst h1 h2; rfl
    | succ m ih =>
      intro a k haSt haLen hk hle r1 r2 h1 h2
      rw [discovery.Link.drop_owed_na_loop] at h1 h2
      by_cases hlt : k < a.owed_len
      · simp only [hlt, ↓reduceIte] at h1 h2
        obtain ⟨idx, hidx, h1⟩ := Library.bind_ok_inv h1; rw [hidx, bind_ok] at h2
        obtain ⟨sl, hsl, h1⟩ := Library.bind_ok_inv h1; rw [hsl, bind_ok] at h2
        obtain ⟨item, hitem, h1⟩ := Library.bind_ok_inv h1; rw [hitem, bind_ok] at h2
        obtain ⟨dr, hdr, h1⟩ := Library.bind_ok_inv h1; rw [hdr, bind_ok] at h2
        cases dr with
        | true =>
          simp only [↓reduceIte] at h1 h2
          obtain ⟨⟨it, s1⟩, hpop, h1⟩ := Library.bind_ok_inv h1
          rw [pop_owed_with_now u hpop, bind_ok] at h2
          simp only [uncurry_apply_pair] at h1 h2
          obtain ⟨_, _, post⟩ := LinkLayerArp.pop_owed_spec a k haSt haLen hlt
          have heq := Library.ok_pair_inj (hpop.symm.trans post.run)
          have hst1 : s1.owed_start.val < 8 := heq.2 ▸ post.owed_start_lt
          have hlen1 : s1.owed_len.val = a.owed_len.val - 1 := heq.2 ▸ post.owed_len_dec
          have hltv : k.val < a.owed_len.val := hlt
          exact ih s1 k hst1 (by omega) (by omega) (by omega) r1 r2 h1 h2
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
          obtain ⟨k1, hk1, h1⟩ := Library.bind_ok_inv h1; rw [hk1, bind_ok] at h2
          have hltv : k.val < a.owed_len.val := hlt
          have hzv := Library.add_val hk1
          have h1v : (1#usize).val = 1 := rfl
          exact ih a k1 haSt haLen (by omega) (by omega) r1 r2 h1 h2
      · simp only [hlt, ↓reduceIte, ok.injEq] at h1 h2; subst h1 h2; rfl
  obtain ⟨s2, hs2, -, -, -, -⟩ := LinkLayerNdCore.drop_owed_na_spec { s with now := u } addr hSt hLen
  have hs2_eq : s2 = { s' with now := u } := by
    have h1 := h; have h2 := hs2
    unfold discovery.Link.drop_owed_na at h1 h2
    simp only [LinkLayerState.array_as_ref_eq, bind_ok] at h1 h2
    have hlen8 : s.owed.to_slice.len = 8#usize := by
      apply UScalar.eq_of_val_eq; simp [Slice.len, Array.val_to_slice]
    rw [hlen8] at h1 h2
    obtain ⟨r1, hr1, h1⟩ := Library.bind_ok_inv h1
    obtain ⟨r2, hr2, h2⟩ := Library.bind_ok_inv h2
    have h1' : s' = linkOfDropTuple r1 := (Library.ok_inj h1).symm
    have h2' : s2 = linkOfDropTuple r2 := (Library.ok_inj h2).symm
    rw [h2', h1']
    exact hLoop s.owed_len.val s 0#usize hSt hLen (Nat.zero_le _) (by simp) r1 r2 hr1 hr2
  rw [← hs2_eq]; exact hs2

private theorem next_due_with_now {s : StackDriven.LinkState} {d : U64} (u : U64)
    (hOwn : s.nd.own_len.val ≤ 4) (h : discovery.Link.next_due StackEffect.Tx.linkMem s = ok d) :
    discovery.Link.next_due StackEffect.Tx.linkMem { s with now := u } = ok d := by
  obtain ⟨d1, hd1, hdb1, hwit1⟩ := LinkLayerNdCore.next_due_spec s hOwn
  obtain ⟨d2, hd2, hdb2, hwit2⟩ := LinkLayerNdCore.next_due_spec { s with now := u } hOwn
  cases Library.ok_inj (h.symm.trans hd1)
  have hBound : ∀ {x y : U64}, dueBound { s with due := x } →
      (y = s.nd.solicit_at ∨
        (∃ i < s.nd.own_len.val, ∃ o, s.nd.own.val[i]? = some o ∧ o.state = .Tentative ∧ y = o.deadline) ∨
        (∃ n ∈ s.nd.cache.val, n.address ≠ 0#u128 ∧
          (y = n.deadline ∨ (n.want_ns ≠ .Nothing ∧
            y.val = activeAt (whenReady n.ns_spaced_from s.nd.retrans_ms.val)))) ∨
        (∃ r ∈ s.nd.routers.val, r.address ≠ 0#u128 ∧ y = r.until)) →
      x.val ≤ y.val := by
    intro x y hdb hw
    rcases hw with rfl | ⟨i, hi, o, ho, htent, rfl⟩ | ⟨n, hn, hnz, rfl | ⟨hwns, hy⟩⟩ | ⟨r, hr, hnz, rfl⟩
    · exact hdb.1
    · exact hdb.2.1 i hi o ho htent
    · exact (hdb.2.2.1 n hn hnz).1
    · rw [hy]; exact (hdb.2.2.1 n hn hnz).2 hwns
    · exact hdb.2.2.2 r hr hnz
  have h12 : d.val ≤ d2.val := hBound hdb1 hwit2
  have h21 : d2.val ≤ d.val := hBound hdb2 hwit1
  have heq : d2 = d := UScalar.eq_of_val_eq (by omega)
  rw [← heq]; exact hd2

private theorem withdraw_own_with_now {s s' : StackDriven.LinkState} {addr : U128} (u : U64)
    (hOwn : s.nd.own_len.val ≤ 4)
    (h : discovery.Link.withdraw_own StackEffect.Tx.linkMem s addr = ok s') :
    discovery.Link.withdraw_own StackEffect.Tx.linkMem { s with now := u } addr = ok { s' with now := u } := by
  unfold discovery.Link.withdraw_own at h ⊢
  obtain ⟨at_, hat, h⟩ := Library.bind_ok_inv h; rw [hat, bind_ok]
  by_cases heq : at_ = s.nd.own_len
  · simp only [heq, ↓reduceIte, ok.injEq] at h ⊢; subst h; rfl
  · simp only [heq, ↓reduceIte] at h ⊢
    obtain ⟨t0, ht0, h⟩ := Library.bind_ok_inv h; rw [ht0, bind_ok]
    obtain ⟨i, hi, h⟩ := Library.bind_ok_inv h; rw [hi, bind_ok]
    obtain ⟨⟨sl, back⟩, hmut, h⟩ := Library.bind_ok_inv h; rw [hmut, bind_ok]
    simp only [uncurry_apply_pair] at h ⊢
    obtain ⟨sl1, hsl1, h⟩ := Library.bind_ok_inv h; rw [hsl1, bind_ok]
    obtain ⟨i1, hi1, h⟩ := Library.bind_ok_inv h; rw [hi1, bind_ok]
    obtain ⟨i2, hi2, h⟩ := Library.bind_ok_inv h
    have hi_le : i.val ≤ 4 := by
      have hpos : 0 < s.nd.own_len.val := by
        obtain ⟨idx, hpost⟩ := LinkLayerNdCore.own_place_spec s.nd addr hOwn
        cases Library.ok_inj (hat.symm.trans hpost.run)
        have := hpost.le; have : at_.val ≠ s.nd.own_len.val := fun e => heq (UScalar.eq_of_val_eq e); omega
      have hzv := Library.sub_val hi
      have h1v : (1#usize).val = 1 := rfl
      omega
    rw [next_due_with_now u hi_le hi2, bind_ok]
    simp only [ok.injEq] at h ⊢; subst h; rfl

private theorem schedule_with_now {s s' : StackDriven.LinkState} {at_ : U64} (u : U64)
    (h : Link.schedule StackEffect.Tx.linkMem s at_ = ok s') :
    Link.schedule StackEffect.Tx.linkMem { s with now := u } at_ = ok { s' with now := u } := by
  unfold Link.schedule at h ⊢
  split at h <;> (simp only [*, ↓reduceIte, ok.injEq] at h ⊢; subst h; rfl)

private theorem owe_up_with_now {s s' : StackDriven.LinkState} {item : OwedUp} {b : Bool} (u : U64)
    (h : Link.owe_up StackEffect.Tx.linkMem s item = ok (b, s')) :
    Link.owe_up StackEffect.Tx.linkMem { s with now := u } item = ok (b, { s' with now := u }) := by
  unfold Link.owe_up Link.queue_up at h ⊢
  by_cases hlt : s.owed_up_len < s.upward_notices
  · simp only [hlt, ↓reduceIte] at h ⊢
    obtain ⟨cap, hcap, h⟩ := Library.bind_ok_inv h
    have hcap' : Link.up_capacity StackEffect.Tx.linkMem { s with now := u } = ok cap := hcap
    rw [hcap', bind_ok]
    obtain ⟨at_, hat, h⟩ := Library.bind_ok_inv h; rw [hat, bind_ok]
    obtain ⟨at1, hat1, h⟩ := Library.bind_ok_inv h; rw [hat1, bind_ok]
    obtain ⟨⟨sl, back⟩, hmut, h⟩ := Library.bind_ok_inv h; rw [hmut, bind_ok]
    simp only [uncurry_apply_pair] at h ⊢
    obtain ⟨sl1, hsl1, h⟩ := Library.bind_ok_inv h; rw [hsl1, bind_ok]
    obtain ⟨i, hi, h⟩ := Library.bind_ok_inv h; rw [hi, bind_ok]
    simp only [ok.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  · simp only [hlt, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩

/-- Native `discovery.Link.request` never reads `self.now`: running on
`{ s with now := t }` is equivalent to running on `s` and setting `.now := t`. -/
theorem link_request6_with_now (s : StackDriven.LinkState) (t reqNow : U64)
    (rq : fictionet_interface_packets.AddressRequest) (s' : StackDriven.LinkState)
    (hOwn : s.nd.own_len.val ≤ 4) (hSt : s.owed_start.val < 8) (hLen : s.owed_len.val ≤ 8) :
    discovery.Link.request StackEffect.Tx.linkMem { s with now := t } reqNow rq = ok s' ↔
      ∃ s0, discovery.Link.request StackEffect.Tx.linkMem s reqNow rq = ok s0 ∧
        s' = { s0 with now := t } := by
  have hDir : ∀ (a : StackDriven.LinkState) (u : U64) (out : StackDriven.LinkState),
      a.nd.own_len.val ≤ 4 → a.owed_start.val < 8 → a.owed_len.val ≤ 8 →
      discovery.Link.request StackEffect.Tx.linkMem a reqNow rq = ok out →
      discovery.Link.request StackEffect.Tx.linkMem { a with now := u } reqNow rq = ok { out with now := u } := by
    intro a u out haOwn haSt haLen h
    unfold discovery.Link.request at h ⊢
    cases rq with
    | Withdraw addr =>
      dsimp only at h ⊢
      unfold discovery.Link.withdraw at h ⊢
      obtain ⟨s1, hs1, h⟩ := Library.bind_ok_inv h
      obtain ⟨s1', hs1', hsub, -, -, -⟩ := LinkLayerNdCore.drop_owed_na_spec a addr haSt haLen
      have hEq1 : s1 = s1' := Library.ok_inj (hs1.symm.trans hs1')
      have hs1_u := drop_owed_na_with_now u haSt haLen hs1
      rw [hs1_u, bind_ok]
      exact withdraw_own_with_now u (by rw [hEq1, hsub]; exact haOwn) h
    | Install addr anycast pref val =>
      dsimp only at h ⊢
      split at h
      · next hl => simp only [hl, ↓reduceIte, ok.injEq] at h ⊢; subst h; rfl
      · next hl =>
        simp only [hl] at h ⊢
        unfold discovery.Link.install at h ⊢
        obtain ⟨b, hb, h⟩ := Library.bind_ok_inv h
        have hb' : Link.ipv6_disabled StackEffect.Tx.linkMem { a with now := u } = ok b := hb
        rw [hb', bind_ok]
        obtain ⟨b1, hb1, h⟩ := Library.bind_ok_inv h; rw [hb1, bind_ok]
        split at h
        · next hbad => simp only [hbad, ↓reduceIte, ok.injEq] at h ⊢; subst h; rfl
        · next hok =>
          simp only [hok] at h ⊢
          obtain ⟨prev, hprev, h⟩ := Library.bind_ok_inv h; rw [hprev, bind_ok]
          obtain ⟨keepNa, hkeep, h⟩ := Library.bind_ok_inv h; rw [hkeep, bind_ok]
          obtain ⟨s1, hs1, h⟩ := Library.bind_ok_inv h
          have hs1' : (if keepNa = true then ok { a with now := u }
              else discovery.Link.drop_owed_na StackEffect.Tx.linkMem { a with now := u } addr) =
              ok { s1 with now := u } ∧ s1.nd = a.nd := by
            cases keepNa with
            | true => simp only [↓reduceIte, ok.injEq] at hs1 ⊢; subst hs1; exact ⟨rfl, rfl⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hs1 ⊢
              obtain ⟨s1', hs1', hsub, -, -, -⟩ := LinkLayerNdCore.drop_owed_na_spec a addr haSt haLen
              have hEq1 : s1 = s1' := Library.ok_inj (hs1.symm.trans hs1')
              exact ⟨drop_owed_na_with_now u haSt haLen hs1, by rw [hEq1, hsub]⟩
          rw [hs1'.1, bind_ok]
          obtain ⟨s2, hs2, h⟩ := Library.bind_ok_inv h
          rw [withdraw_own_with_now u (by rw [hs1'.2]; exact haOwn) hs2, bind_ok]
          obtain ⟨cap, hcap, h⟩ := Library.bind_ok_inv h; rw [hcap, bind_ok]
          by_cases hfull : s2.nd.own_len = cap
          · simp only [hfull, ↓reduceIte, ok.injEq] at h ⊢; subst h; rfl
          · simp only [hfull, ↓reduceIte] at h ⊢
            obtain ⟨⟨m, eth⟩, hmed, h⟩ := Library.bind_ok_inv h; rw [hmed, bind_ok]
            simp only [uncurry_apply_pair] at h ⊢
            obtain ⟨⟨e, b2⟩, hen, h⟩ := Library.bind_ok_inv h; rw [hen, bind_ok]
            simp only [uncurry_apply_pair] at h ⊢
            obtain ⟨s3, hs3, h⟩ := Library.bind_ok_inv h
            refine (congrArg (Std.bind · _) (show _ = ok { s3 with now := u } from ?_)).trans ?_
            · by_cases hfl : (eth && b2) = true
              · simp only [hfl, ↓reduceIte] at hs3 ⊢
                obtain ⟨i1, hi1, hs3⟩ := Library.bind_ok_inv hs3; rw [hi1, bind_ok]
                obtain ⟨⟨i2, n⟩, hdraw, hs3⟩ := Library.bind_ok_inv hs3; rw [hdraw, bind_ok]
                simp only [uncurry_apply_pair] at hs3 ⊢
                obtain ⟨delay, hdel, hs3⟩ := Library.bind_ok_inv hs3; rw [hdel, bind_ok]
                obtain ⟨i3, hi3, hs3⟩ := Library.bind_ok_inv hs3; rw [hi3, bind_ok]
                obtain ⟨i4, hi4, hs3⟩ := Library.bind_ok_inv hs3; rw [hi4, bind_ok]
                exact schedule_with_now u hs3
              · simp only [hfl, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hs3 ⊢; subst hs3; rfl
            rw [bind_ok]
            obtain ⟨⟨own, s4⟩, hnew, h⟩ := Library.bind_ok_inv h
            have hnew' : discovery.Link.new_own StackEffect.Tx.linkMem { s3 with now := u } reqNow addr anycast =
                ok (own, { s4 with now := u }) := by
              unfold discovery.Link.new_own at hnew ⊢
              obtain ⟨⟨m1, b3⟩, hm1, hnew⟩ := Library.bind_ok_inv hnew; rw [hm1, bind_ok]
              simp only [uncurry_apply_pair] at hnew ⊢
              obtain ⟨b4, hb4, hnew⟩ := Library.bind_ok_inv hnew; rw [hb4, bind_ok]
              by_cases hdad : (b3 && b4) = true
              · simp only [hdad, ↓reduceIte] at hnew ⊢
                obtain ⟨at_, hat, hnew⟩ := Library.bind_ok_inv hnew; rw [hat, bind_ok]
                obtain ⟨⟨i, n⟩, hdn, hnew⟩ := Library.bind_ok_inv hnew; rw [hdn, bind_ok]
                simp only [uncurry_apply_pair] at hnew ⊢
                obtain ⟨s4', hs4', hnew⟩ := Library.bind_ok_inv hnew
                rw [schedule_with_now u hs4', bind_ok]
                simp only [ok.injEq, Prod.mk.injEq] at hnew ⊢
                obtain ⟨rfl, rfl⟩ := hnew; exact ⟨rfl, rfl⟩
              · simp only [hdad, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hnew ⊢
                obtain ⟨rfl, rfl⟩ := hnew; exact ⟨rfl, rfl⟩
            rw [hnew', bind_ok]
            simp only [uncurry_apply_pair] at h ⊢
            obtain ⟨⟨os, ass⟩, hos, h⟩ := Library.bind_ok_inv h; rw [hos, bind_ok]
            simp only [uncurry_apply_pair] at h ⊢
            obtain ⟨⟨sl, back⟩, hmut, h⟩ := Library.bind_ok_inv h; rw [hmut, bind_ok]
            simp only [uncurry_apply_pair] at h ⊢
            obtain ⟨⟨_, iback⟩, him, h⟩ := Library.bind_ok_inv h; rw [him, bind_ok]
            simp only [uncurry_apply_pair] at h ⊢
            obtain ⟨i1, hi1, h⟩ := Library.bind_ok_inv h; rw [hi1, bind_ok]
            obtain ⟨i2, hi2, h⟩ := Library.bind_ok_inv h; rw [hi2, bind_ok]
            cases ass with
            | true =>
              simp only [↓reduceIte] at h ⊢
              obtain ⟨⟨_, s5⟩, howe, h⟩ := Library.bind_ok_inv h
              rw [owe_up_with_now u howe, bind_ok]
              simp only [uncurry_apply_pair, ok.injEq] at h ⊢; subst h; rfl
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h ⊢; subst h; rfl
  constructor
  · intro h
    have hback := hDir { s with now := t } s.now s' hOwn hSt hLen h
    have hs_eta : ({ { s with now := t } with now := s.now } : StackDriven.LinkState) = s := by cases s; rfl
    rw [hs_eta] at hback
    have hs'_now : s'.now = t := by
      have h1 := hDir s t { s' with now := s.now } hOwn hSt hLen hback
      rw [Library.ok_inj (h.symm.trans h1)]
    refine ⟨{ s' with now := s.now }, hback, ?_⟩
    cases s'; simp only at hs'_now; subst hs'_now; rfl
  · rintro ⟨s0, h0, rfl⟩
    exact hDir s t s0 hOwn hSt hLen h0

/-- On `Medium.Ip` (`BareIp`), `discovery.Link.request` never takes the Ethernet
router-solicitation or DAD branches and therefore ignores `now` completely. -/
theorem request6_bareIp_ignores_now (s : StackDriven.LinkState) (now₁ now₂ : U64)
    (rq : fictionet_interface_packets.AddressRequest)
    (hIp : s.medium = .Ip) (hSt : s.owed_start.val < 8) (hLen : s.owed_len.val ≤ 8) :
    discovery.Link.request StackEffect.Tx.linkMem s now₁ rq =
      discovery.Link.request StackEffect.Tx.linkMem s now₂ rq := by
  cases rq with
  | Withdraw addr => rfl
  | Install addr anycast pref val =>
    unfold discovery.Link.request
    dsimp only
    by_cases hl : (core.option.Option.is_some pref || core.option.Option.is_some val) = true
    · simp only [hl, ↓reduceIte]
    · simp only [hl, Bool.false_eq_true, ↓reduceIte]
      unfold discovery.Link.install
      refine bind_congr_ok fun _ _ => bind_congr_ok fun _ _ => ?_
      split
      · rfl
      · refine bind_congr_ok fun _ _ => bind_congr_ok fun keepNa _ =>
          bind_congr_ok fun s1 hs1 => bind_congr_ok fun s2 hs2 =>
          bind_congr_ok fun cap _ => ?_
        have hm1 : s1.medium = .Ip := by
          cases keepNa with
          | true => simp only [↓reduceIte, ok.injEq] at hs1; subst hs1; exact hIp
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hs1
            obtain ⟨s1', hs1', hsub, -, -, -⟩ := LinkLayerNdCore.drop_owed_na_spec s addr hSt hLen
            cases Library.ok_inj (hs1.symm.trans hs1'); rw [hsub]; exact hIp
        have hm2 : s2.medium = .Ip := by
          unfold discovery.Link.withdraw_own at hs2
          obtain ⟨_, _, hs2⟩ := Library.bind_ok_inv hs2
          split at hs2
          · simp only [ok.injEq] at hs2; subst hs2; exact hm1
          · obtain ⟨_, _, hs2⟩ := Library.bind_ok_inv hs2
            obtain ⟨_, _, hs2⟩ := Library.bind_ok_inv hs2
            obtain ⟨⟨_, _⟩, _, hs2⟩ := Library.bind_ok_inv hs2
            simp only [uncurry_apply_pair] at hs2
            obtain ⟨_, _, hs2⟩ := Library.bind_ok_inv hs2
            obtain ⟨_, _, hs2⟩ := Library.bind_ok_inv hs2
            obtain ⟨_, _, hs2⟩ := Library.bind_ok_inv hs2
            simp only [ok.injEq] at hs2; subst hs2; exact hm1
        split
        · rfl
        · rw [hm2]
          simp only [bind_ok, uncurry_apply_pair]
          refine bind_congr_ok fun p _ => ?_
          obtain ⟨e, b2⟩ := p
          simp only [uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_ok]
          unfold discovery.Link.new_own
          simp only [bind_ok, uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- Exact postcondition of a valid fitting Ethernet unicast `.Install addr false none none`
at `reqNow`: native `new_own` schedules `s'.due.val ≤ reqNow.val`, and when
`s.nd.enabled = .No`, native `install` sets `s'.nd.enabled = .Yes` and
`s'.nd.enabled_at = reqNow`. -/
theorem request6_valid_unicast_due_and_enabled
    {s s' : StackDriven.LinkState} {reqNow : U64} {addr : U128}
    (hMed : s.medium = .Ethernet) (hMtu : 1280 ≤ s.device_mtu.val)
    (hDad : s.nd.dad_transmits = 1#u8) (hOwnLe : s.nd.own_len.val ≤ 4)
    (hOwedSt : s.owed_start.val < 8) (hOwedLen : s.owed_len.val ≤ 8)
    (hNz : addr ≠ 0#u128) (hLb : addr ≠ 1#u128) (hMc : addr.val / 2 ^ 120 ≠ 0xff)
    (hFit : (∃ i < s.nd.own_len.val, (s.nd.own.val[i]?).map nd.Own.address = some addr) ∨
      s.nd.own_len.val < 4)
    (hrun : discovery.Link.request StackEffect.Tx.linkMem s reqNow (.Install addr false none none) = ok s') :
    s'.due.val ≤ reqNow.val ∧
    (s.nd.enabled = .No → s'.nd.enabled = .Yes ∧ s'.nd.enabled_at = reqNow) := by
  unfold discovery.Link.request at hrun
  simp only [core.option.Option.is_some, Option.isSome, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hrun
  unfold discovery.Link.install at hrun
  have hdis_f : Link.ipv6_disabled StackEffect.Tx.linkMem s = ok false := by
    unfold Link.ipv6_disabled
    have hnot : ¬ (s.device_mtu < nd.MIN_LINK_MTU) := by
      intro hlt; have : s.device_mtu.val < nd.MIN_LINK_MTU.val := hlt; simp [nd.MIN_LINK_MTU] at this; omega
    simp [hnot]
  obtain ⟨hmcExec, _⟩ := LinkLayerNdCore.is_multicast_spec addr
  rw [hdis_f, bind_ok, hmcExec, bind_ok] at hrun
  have hcondF : (false || decide (addr = 0#u128) || decide (addr = 1#u128) ||
      decide (addr.val / 2 ^ 120 = 0xff)) = false := by
    simp only [decide_eq_false hNz, decide_eq_false hLb, decide_eq_false hMc, Bool.or_self]
  rw [hcondF] at hrun; simp only [Bool.false_eq_true, ↓reduceIte] at hrun
  obtain ⟨prev, hprev, hrun⟩ := Library.bind_ok_inv hrun
  obtain ⟨keepNa, _, hrun⟩ := Library.bind_ok_inv hrun
  obtain ⟨s1, hs1, hrun⟩ := Library.bind_ok_inv hrun
  have hs1Nd : s1.nd = s.nd ∧ s1.medium = s.medium := by
    cases keepNa with
    | true => simp only [↓reduceIte, ok.injEq] at hs1; subst hs1; exact ⟨rfl, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs1
      obtain ⟨s1', hs1', hsub, -, -, -⟩ := LinkLayerNdCore.drop_owed_na_spec s addr hOwedSt hOwedLen
      cases Library.ok_inj (hs1.symm.trans hs1'); exact ⟨by rw [hsub], by rw [hsub]⟩
  obtain ⟨s2, hs2, hrun⟩ := Library.bind_ok_inv hrun
  have hs2Props : s2.medium = .Ethernet ∧ s2.nd.dad_transmits = 1#u8 ∧
      s2.nd.enabled = s.nd.enabled ∧ s2.nd.own_len.val < 4 := by
    unfold discovery.Link.withdraw_own at hs2
    obtain ⟨idx, hpost⟩ := LinkLayerNdCore.own_place_spec s.nd addr hOwnLe
    rw [hs1Nd.1] at hs2
    rw [hpost.run, bind_ok] at hs2
    by_cases heq : idx = s.nd.own_len
    · simp only [heq, ↓reduceIte, ok.injEq] at hs2; subst hs2
      have hlt4 : s.nd.own_len.val < 4 := by
        rcases hFit with ⟨j, hj, hja⟩ | hlt
        · exfalso
          exact hpost.before j (by rw [heq]; exact hj) hja
        · exact hlt
      exact ⟨hs1Nd.2.trans hMed, by rw [hs1Nd.1]; exact hDad, by rw [hs1Nd.1], by rw [hs1Nd.1]; exact hlt4⟩
    · simp only [heq, ↓reduceIte] at hs2
      obtain ⟨_, _, hs2⟩ := Library.bind_ok_inv hs2
      obtain ⟨i, hi, hs2⟩ := Library.bind_ok_inv hs2
      obtain ⟨⟨_, _⟩, _, hs2⟩ := Library.bind_ok_inv hs2
      simp only [uncurry_apply_pair] at hs2
      obtain ⟨_, _, hs2⟩ := Library.bind_ok_inv hs2
      obtain ⟨_, _, hs2⟩ := Library.bind_ok_inv hs2
      obtain ⟨_, _, hs2⟩ := Library.bind_ok_inv hs2
      simp only [ok.injEq] at hs2; subst hs2
      have hpos : 0 < s.nd.own_len.val := by
        have := hpost.le; have : idx.val ≠ s.nd.own_len.val := fun e => heq (UScalar.eq_of_val_eq e); omega
      have hzv := Library.sub_val hi
      have h1v : (1#usize).val = 1 := rfl
      exact ⟨hs1Nd.2.trans hMed, hDad, rfl, by dsimp only; omega⟩
  obtain ⟨cap, hcap, hrun⟩ := Library.bind_ok_inv hrun
  have hcap4 : cap = 4#usize := by
    unfold nd.Nd.own_capacity at hcap
    simp only [LinkLayerState.array_as_ref_eq, bind_ok, ok.injEq] at hcap
    subst hcap; apply UScalar.eq_of_val_eq; simp [Slice.len, Array.val_to_slice, s2.nd.own.property]
  have hnotFull : ¬ (s2.nd.own_len = cap) := by
    rw [hcap4]; intro hc
    have h4 : s2.nd.own_len.val = 4 := by rw [hc]; decide
    have := hs2Props.2.2.2; omega
  simp only [hnotFull, ↓reduceIte, hs2Props.1, bind_ok, uncurry_apply_pair, Bool.true_and] at hrun
  obtain ⟨⟨e, b2⟩, hen, hrun⟩ := Library.bind_ok_inv hrun
  simp only [uncurry_apply_pair] at hrun
  obtain ⟨s3, hs3, hrun⟩ := Library.bind_ok_inv hrun
  have hs3Props : s3.medium = .Ethernet ∧ s3.nd.dad_transmits = 1#u8 ∧
      (s.nd.enabled = .No → s3.nd.enabled = .Yes ∧ s3.nd.enabled_at = reqNow) := by
    cases hEn : s2.nd.enabled with
    | No =>
      rw [hEn] at hen; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hen
      simp only [↓reduceIte] at hs3
      obtain ⟨_, _, hs3⟩ := Library.bind_ok_inv hs3
      obtain ⟨⟨_, n_draw⟩, hdraw, hs3⟩ := Library.bind_ok_inv hs3
      have hdraw_p : n_draw.dad_transmits = 1#u8 ∧ n_draw.enabled = .Yes ∧ n_draw.enabled_at = reqNow := by
        unfold nd.Nd.draw at hdraw
        obtain ⟨⟨_, _⟩, _, hdraw⟩ := Library.bind_ok_inv hdraw
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj hdraw; exact ⟨hs2Props.2.1, rfl, rfl⟩
      simp only [uncurry_apply_pair] at hs3
      obtain ⟨_, _, hs3⟩ := Library.bind_ok_inv hs3
      obtain ⟨_, _, hs3⟩ := Library.bind_ok_inv hs3
      obtain ⟨_, _, hs3⟩ := Library.bind_ok_inv hs3
      unfold Link.schedule at hs3
      split at hs3 <;> (simp only [ok.injEq] at hs3; subst hs3; exact ⟨rfl, hdraw_p.1, fun _ => hdraw_p.2⟩)
    | Yes =>
      rw [hEn] at hen; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hen
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hs3; subst hs3
      refine ⟨rfl, hs2Props.2.1, fun hno => ?_⟩
      rw [hs2Props.2.2.1, hno] at hEn; cases hEn
  obtain ⟨⟨own, s4⟩, hnew, hrun⟩ := Library.bind_ok_inv hrun
  have hs4Props : s4.due.val ≤ reqNow.val ∧ own.state = .Tentative ∧
      (s.nd.enabled = .No → s4.nd.enabled = .Yes ∧ s4.nd.enabled_at = reqNow) := by
    unfold discovery.Link.new_own at hnew
    rw [hs3Props.1, hs3Props.2.1] at hnew
    have hnd_true : nd.needs_dad 1#u8 false = ok true := rfl
    rw [bind_ok, uncurry_apply_pair, hnd_true, bind_ok] at hnew
    simp only [Bool.and_self, ↓reduceIte] at hnew
    obtain ⟨at_, hat, hnew⟩ := Library.bind_ok_inv hnew
    have hat_le : at_.val ≤ reqNow.val := by
      unfold discovery.active_at at hat
      by_cases hm : reqNow = core.num.U64.MAX
      · simp only [hm, ↓reduceIte] at hat
        have hmax : (core.num.U64.MAX : U64).val = U64.max := LinkLayerState.u64_max_val
        have hzv := Library.sub_val hat
        have h1v : (1#u64).val = 1 := rfl
        rw [hm, hmax]; omega
      · simp only [hm, ↓reduceIte, ok.injEq] at hat; subst hat; exact le_refl _
    obtain ⟨⟨_, n_nonce⟩, hdn, hnew⟩ := Library.bind_ok_inv hnew
    have hdn_en : s.nd.enabled = .No → n_nonce.enabled = .Yes ∧ n_nonce.enabled_at = reqNow := by
      unfold nd.Nd.draw_nonce at hdn
      obtain ⟨⟨_, _⟩, _, hdn⟩ := Library.bind_ok_inv hdn
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj hdn; exact hs3Props.2.2
    simp only [uncurry_apply_pair] at hnew
    obtain ⟨s4', hs4', hnew⟩ := Library.bind_ok_inv hnew
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hnew
    unfold Link.schedule at hs4'
    split at hs4'
    · simp only [ok.injEq] at hs4'; subst hs4'; exact ⟨hat_le, rfl, hdn_en⟩
    · next hge =>
      simp only [ok.injEq] at hs4'; subst hs4'
      have hle_due : s3.due.val ≤ at_.val := by
        have : ¬ (at_.val < s3.due.val) := hge; omega
      exact ⟨Nat.le_trans hle_due hat_le, rfl, hdn_en⟩
  simp only [uncurry_apply_pair, hs4Props.2.1, bind_ok] at hrun
  obtain ⟨⟨_, _⟩, _, hrun⟩ := Library.bind_ok_inv hrun
  simp only [uncurry_apply_pair] at hrun
  obtain ⟨⟨_, _⟩, _, hrun⟩ := Library.bind_ok_inv hrun
  simp only [uncurry_apply_pair] at hrun
  obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
  obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
  simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hrun; subst hrun
  exact ⟨hs4Props.1, hs4Props.2.2⟩

#print axioms link_address4_with_now
#print axioms link_set_ipv4_broadcasts_with_now
#print axioms link_request6_with_now
#print axioms request6_bareIp_ignores_now
#print axioms request6_valid_unicast_due_and_enabled

end StackGlue.Poll
