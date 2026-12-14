import LinkLayer.Step.DisabledV6Eth.Tick


/-! # Disabled Ethernet proof: Mtu -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerTop
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerDisabledV6Eth

/-! ## Section 4: Commutation between `s` and `shadowLink s` under `NdEmpty` -/

theorem wake_eq_shadow (s : ArrayLink) :
    linkLayer.wake s = linkLayer.wake (shadowLink s) := rfl

theorem nd_ready_idle_raw {s : ArrayLink} {now : U64}
    (hown0 : s.nd.own_len = 0#usize)
    (hce : ∀ nb ∈ s.nd.cache.val, nb.address = 0#u128)
    (hsol : s.nd.solicit_at = core.num.U64.MAX) :
    discovery.Link.ready_dad Mem s now = ok 0#usize ∧
    discovery.Link.ready_ns Mem s now = ok 8#usize ∧
    discovery.Link.ready_rs Mem s now = ok false ∧
    discovery.Link.nd_ready_len Mem s now = ok 0#usize := by
  have hlen4 : s.nd.own_len.val ≤ 4 := by rw [hown0]; decide
  obtain ⟨dad, p_dad⟩ := LinkLayerNdWire.ready_dad_spec s now hlen4
  have hdad0 : dad = 0#usize := by
    have hle := p_dad.le; rw [hown0] at hle
    exact UScalar.eq_of_val_eq (by have h0 : (0#usize).val = 0 := rfl; omega)
  obtain ⟨ns, src, p_ns⟩ := LinkLayerNdWire.ready_ns_spec s now hlen4
  have hns8 : ns = 8#usize := by
    apply UScalar.eq_of_val_eq
    by_contra hne8
    have hlt8 : ns.val < 8 := by have hle := p_ns.idx_le; have h8 : (8#usize).val = 8 := rfl; omega
    obtain ⟨-, n, hget, hpred⟩ := p_ns.found hlt8
    exact hpred.1 (hce n (List.mem_of_getElem? hget))
  obtain ⟨rs, hrs_run, hrs_iff⟩ := LinkLayerNdWire.ready_rs_spec s now
  have hrsf : rs = false := by
    cases rs with
    | false => rfl
    | true => exact absurd hsol (hrs_iff.mp rfl).1
  have hdad_run : discovery.Link.ready_dad Mem s now = ok 0#usize := by
    have h := p_dad.run; rw [hdad0] at h; exact h
  have hns_run : discovery.Link.ready_ns Mem s now = ok 8#usize := by
    have h := p_ns.run; rw [hns8] at h; exact h
  have hrs_run' : discovery.Link.ready_rs Mem s now = ok false := by
    rw [hrsf] at hrs_run; exact hrs_run
  obtain ⟨len, dad', ns', _, rs', post⟩ := LinkLayerNdWire.nd_ready_len_spec s now hlen4
  have hd_eq : dad' = 0#usize := ok.injEq.mp (post.dad_run.symm.trans hdad_run)
  have hn_eq : ns' = 8#usize := ok.injEq.mp (post.ns_run.symm.trans hns_run)
  have hr_eq : rs' = false := ok.injEq.mp (post.rs_run.symm.trans hrs_run')
  have hlen0 : len = 0#usize := UScalar.eq_of_val_eq <|
    post.len_idle (by rw [hd_eq, hown0]) (by rw [hn_eq]; rfl) hr_eq
  have hlen_run : discovery.Link.nd_ready_len Mem s now = ok 0#usize := by
    have h := post.len_run; rw [hlen0] at h; exact h
  exact ⟨hdad_run, hns_run, hrs_run', hlen_run⟩

theorem nd_ready_len_zero {s : ArrayLink} {now : U64} {q : _root_.Link.Calls.State}
    (hne : NdEmpty s q) :
    discovery.Link.nd_ready_len Mem s now = ok 0#usize :=
  (nd_ready_idle_raw hne.own_len_zero hne.cache_empty hne.solicit_at_max).2.2.2

theorem ready_dad_zero {s : ArrayLink} {now : U64} {q : _root_.Link.Calls.State}
    (hne : NdEmpty s q) :
    discovery.Link.ready_dad Mem s now = ok 0#usize :=
  (nd_ready_idle_raw hne.own_len_zero hne.cache_empty hne.solicit_at_max).1

theorem ring_at_mem {s : ArrayLink} {k idx : Usize} {item : Owed}
    (hklt : k.val < s.owed_len.val)
    (hidxv : idx.val = (s.owed_start.val + k.val) % 8)
    (hitem : Slice.index_usize s.owed.to_slice idx = ok item) :
    item ∈ ringElems s.owed.val s.owed_start.val s.owed_len.val 8 := by
  have hlt8 : (s.owed_start.val + k.val) % 8 < s.owed.val.length := by
    rw [owed_len_8]; exact Nat.mod_lt _ (by decide)
  have hget : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[k.val]? = some item := by
    simp only [ringElems, List.getElem?_map, List.getElem?_range hklt, Option.map_some, List.getD_eq_getElem _ _ hlt8]
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, Array.val_to_slice, hidxv, List.getElem?_eq_getElem hlt8] at hitem
    rw [ok.injEq] at hitem; rw [hitem]
  exact List.mem_of_getElem? hget

theorem prune_owed_noop {s : ArrayLink} {now : U64}
    (hnot_due : ¬ (now >= s.due))
    (hst : s.owed_start.val < 8) (hlen : s.owed_len.val ≤ 8)
    (hno_nd : ∀ out, Owed.Nd out ∉ ringElems s.owed.val s.owed_start.val s.owed_len.val 8) :
    discovery.Link.prune_owed Mem s now = ok s := by
  have h8 : s.owed.to_slice.len = 8#usize :=
    UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, s.owed.property])
  have arpAt (k : Usize) (inRing : k.val < s.owed_len.val) :
      ∃ idx a next,
        ring_at s.owed_start k 8#usize = ok idx ∧
        Slice.index_usize s.owed.to_slice idx = ok (Owed.Arp a) ∧
        k + 1#usize = ok next ∧ next.val = k.val + 1 := by
    have kBelowCapacity : k.val < 8 := by omega
    obtain ⟨idx, index, indexVal⟩ := ring_at_spec s.owed_start k 8#usize hst kBelowCapacity (by decide)
    have idxVal : idx.val = (s.owed_start.val + k.val) % 8 := by simpa using indexVal
    have idxBelowCapacity : idx.val < 8 := by rw [idxVal]; exact Nat.mod_lt _ (by decide)
    obtain ⟨item, read, -⟩ := Library.ok_of_spec
      (Slice.index_usize_spec s.owed.to_slice idx (by simpa [Slice.length, Array.val_to_slice, s.owed.property] using idxBelowCapacity))
    cases item with
    | Nd out => exact (hno_nd out (ring_at_mem inRing idxVal read)).elim
    | Arp a =>
      obtain ⟨next, advance, advanceVal⟩ := Library.ok_of_spec
        (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      exact ⟨idx, a, next, index, read, advance, by simpa using advanceVal⟩
  have hexp_loop : ∀ (m : Nat) (k : Usize),
      k.val ≤ s.owed_len.val → s.owed_len.val - k.val = m →
      discovery.Link.expire_anycast_owed_loop Mem s now 8#usize k =
        ok (s.medium, s.receive_limit, s.device_mtu, s.address, s.addresses, s.addresses_len,
          s.ipv4_broadcasts, s.broadcasts_capacity, s.broadcasts_len, s.neighbours,
          s.neighbours_used, s.neighbour_hint, s.keep_ms, s.unreachable_ms, s.resolution_serial, s.nd, s.owed,
          s.owed_start, s.owed_len, s.owed_up, s.owed_up_start, s.owed_up_len,
          s.upward_notices, s.now, s.due, s.arp_due, s.deferred, s.last_deferral, s.prior_deferral) := by
    intro m; induction m with
    | zero =>
      intro k hk hm
      have hge : ¬ (k < s.owed_len) := fun h => by have : k.val < s.owed_len.val := h; omega
      rw [discovery.Link.expire_anycast_owed_loop.eq_1, ite_eq_right hge]
    | succ m ih =>
      intro k hk hm
      have hklt : k.val < s.owed_len.val := by omega
      have hlt : k < s.owed_len := hklt
      obtain ⟨idx, a, next, index, read, advance, advanceVal⟩ := arpAt k hklt
      rw [discovery.Link.expire_anycast_owed_loop.eq_1, ite_eq_left hlt, index, Std.bind_ok]
      simp only [array_as_ref_eq, Std.bind_ok, read, Bool.false_eq_true, ↓reduceIte, advance]
      exact ih next (by omega) (by omega)
  have hexp : discovery.Link.expire_anycast_owed Mem s now = ok s := by
    unfold discovery.Link.expire_anycast_owed
    simp only [array_as_ref_eq, Std.bind_ok, h8]
    rw [hexp_loop s.owed_len.val 0#usize (Nat.zero_le _) (by simp), Std.bind_ok]
    rfl
  rw [LinkEffect.prune_owed_eq, ite_eq_right hnot_due, Std.bind_ok]
  exact hexp

theorem up_capacity_withMtu (mtu : U32) (s : ArrayLink) :
    Link.up_capacity Mem (withMtu mtu s) = Link.up_capacity Mem s := rfl

theorem neighbours_len_withMtu (mtu : U32) (s : ArrayLink) :
    Link.neighbours_len Mem (withMtu mtu s) = Link.neighbours_len Mem s := rfl

theorem wanted_withMtu (mtu : U32) (s : ArrayLink) (now : U64) :
    Link.wanted Mem (withMtu mtu s) now = Link.wanted Mem s now := rfl

theorem arp_group4_withMtu (mtu : U32) (s : ArrayLink) (a : U32) :
    Link.arp_group4 Mem (withMtu mtu s) a = Link.arp_group4 Mem s a := by
  obtain ⟨b1, h1, iff1⟩ := LinkStationSend.ok_of_spec
    (LinkStationSend.arp_group4_spec (mi := Mem) (withMtu mtu s) s.ipv4_broadcasts.to_slice rfl a)
  obtain ⟨b2, h2, iff2⟩ := LinkStationSend.ok_of_spec
    (LinkStationSend.arp_group4_spec (mi := Mem) s s.ipv4_broadcasts.to_slice rfl a)
  rw [h1, h2]; congr 1
  exact Bool.eq_iff_iff.mpr (iff1.trans iff2.symm)

theorem ours_withMtu (mtu : U32) (s : ArrayLink) (a : U32) :
    Link.ours Mem (withMtu mtu s) a = Link.ours Mem s a := rfl

theorem place_of_withMtu (mtu : U32) (s : ArrayLink) (a : U32) :
    Link.place_of Mem (withMtu mtu s) a = Link.place_of Mem s a := rfl

theorem held_withMtu (mtu : U32) (s : ArrayLink) (k : Usize) (now : U64) :
    Link.held Mem (withMtu mtu s) k now = Link.held Mem s k now := rfl

private theorem first_free_loop_withMtu (mtu : U32) (s : ArrayLink) (now : U64) (count : Usize) :
    ∀ (m : Nat) (k : Usize), k.val ≤ count.val → count.val - k.val = m →
      Link.first_free_loop Mem (withMtu mtu s) now count k = Link.first_free_loop Mem s now count k := by
  intro m; induction m with
  | zero =>
    intro k hk hm
    have hge : ¬ (k < count) := fun h => by have : k.val < count.val := h; omega
    rw [Link.first_free_loop.eq_1, Link.first_free_loop.eq_1, ite_eq_right hge, ite_eq_right hge]
  | succ m ih =>
    intro k hk hm
    have hklt : k.val < count.val := by omega
    have hlt : k < count := hklt
    rw [Link.first_free_loop.eq_1, Link.first_free_loop.eq_1, ite_eq_left hlt, ite_eq_left hlt]
    have hfree : Link.free Mem (withMtu mtu s) k now = Link.free Mem s k now := rfl
    rw [hfree]
    congr 1; funext b
    cases b with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := k) (y := 1#usize) (by have := count.hBounds; scalar_tac))
      simp only [hk1, Std.bind_ok]
      exact ih k1 (by scalar_tac) (by scalar_tac)

theorem free_place_withMtu (mtu : U32) (s : ArrayLink) (now : U64) :
    Link.free_place Mem (withMtu mtu s) now = Link.free_place Mem s now := by
  unfold Link.free_place Link.first_empty Link.first_free Link.neighbours_len
  dsimp only [withMtu]
  congr 1; funext empty; congr 1; funext i
  split_ifs
  · rfl
  · congr 1; funext count
    exact first_free_loop_withMtu mtu s now count count.val 0#usize (Nat.zero_le _) (by simp)

theorem place_for_withMtu (mtu : U32) (s : ArrayLink) (now : U64) (orig : Origin) :
    Link.place_for Mem (withMtu mtu s) now orig = Link.place_for Mem s now orig := by
  unfold Link.place_for Link.oldest_of
  rw [neighbours_len_withMtu, free_place_withMtu]
  rfl

theorem place4_withMtu (mtu : U32) (s : ArrayLink) (a : U32) :
    Link.place4 Mem (withMtu mtu s) a = Link.place4 Mem s a := rfl

theorem next_arp_withMtu (mtu : U32) (s : ArrayLink) :
    Link.next_arp Mem (withMtu mtu s) = Link.next_arp Mem s := by
  obtain ⟨r1, hr1, h01, ha1⟩ := next_arp_spec (withMtu mtu s)
  obtain ⟨r2, hr2, h02, ha2⟩ := next_arp_spec s
  rw [hr1, hr2]; congr 1
  apply UScalar.eq_of_val_eq
  by_cases h0 : s.addresses_len.val = 0
  · rw [h01 h0, h02 h0]
  · have hpos : s.addresses_len.val > 0 := Nat.pos_of_ne_zero h0
    have p1 := ha1 hpos
    have p2 := ha2 hpos
    have hmax_val := u64_max_nat
    have hle1 : r1.val ≤ r2.val := by
      rcases p2.reached with hmax | ⟨n, hmem, hk, hw, heq⟩
      · have := r1.hBounds; rw [hmax]; scalar_tac
      · rw [heq]; exact p1.below n hmem hk hw
    have hle2 : r2.val ≤ r1.val := by
      rcases p1.reached with hmax | ⟨n, hmem, hk, hw, heq⟩
      · have := r2.hBounds; rw [hmax]; scalar_tac
      · rw [heq]; exact p2.below n hmem hk hw
    omega

theorem write_arp_withMtu (mtu : U32) (s : ArrayLink) (arp : ArpOut) (out : Slice U8) :
    Link.write_arp Mem (withMtu mtu s) arp out = Link.write_arp Mem s arp out := rfl

theorem failed4_withMtu (mtu : U32) (s : ArrayLink) (now : U64) (a : U32) :
    Link.failed4 Mem (withMtu mtu s) now a = Link.failed4 Mem s now a := rfl

theorem freed_at_withMtu (mtu : U32) (s : ArrayLink) :
    Link.freed_at Mem (withMtu mtu s) = Link.freed_at Mem s := by
  obtain ⟨r1, hr1, hall1, hex1⟩ := freed_at_spec (withMtu mtu s)
  obtain ⟨r2, hr2, hall2, hex2⟩ := freed_at_spec s
  dsimp only [withMtu] at hall1 hex1
  rw [hr1, hr2]; congr 1
  apply UScalar.eq_of_val_eq
  obtain ⟨n1, hn1, heq1⟩ := hex1
  obtain ⟨n2, hn2, heq2⟩ := hex2
  have h1 := hall1 n2 hn2
  have h2 := hall2 n1 hn1
  omega

theorem ready_at_withMtu (mtu : U32) (s : ArrayLink) (p : Usize) :
    Link.ready_at Mem (withMtu mtu s) p = Link.ready_at Mem s p := rfl

theorem has_resolution_credit_withMtu (mtu : U32) (s : ArrayLink) (ipv6 : Bool) :
    Link.has_resolution_credit Mem (withMtu mtu s) ipv6 = Link.has_resolution_credit Mem s ipv6 := rfl

theorem ask_at_withMtu (mtu : U32) (s : ArrayLink) (at_ : U64) :
    ∀ s', Link.ask_at Mem s at_ = ok s' →
      Link.ask_at Mem (withMtu mtu s) at_ = ok (withMtu mtu s') ∧
      s'.device_mtu = s.device_mtu ∧ s'.nd = s.nd ∧ s'.due = s.due ∧
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len := by
  intro s' h
  unfold Link.ask_at at h ⊢
  obtain ⟨at1, hat1, h⟩ := bind_ok_elim h; rw [hat1, Std.bind_ok]
  by_cases hlt : at1 < s.arp_due
  · rw [ite_eq_left hlt] at h
    have hlt' : at1 < (withMtu mtu s).arp_due := hlt
    rw [ite_eq_left hlt']
    rw [ok.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [ite_eq_right hlt] at h
    have hlt' : ¬ (at1 < (withMtu mtu s).arp_due) := hlt
    rw [ite_eq_right hlt']
    rw [ok.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem queue_up_withMtu (mtu : U32) (s : ArrayLink) (item : OwedUp) (limit : Usize) :
    ∀ b s', Link.queue_up Mem s item limit = ok (b, s') →
      Link.queue_up Mem (withMtu mtu s) item limit = ok (b, withMtu mtu s') ∧
      s'.device_mtu = s.device_mtu ∧ s'.nd = s.nd ∧ s'.due = s.due ∧
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len := by
  intro b s' h
  unfold Link.queue_up at h ⊢
  rw [up_capacity_withMtu]
  by_cases hlt : s.owed_up_len < limit
  · rw [ite_eq_left hlt] at h
    have hlt' : (withMtu mtu s).owed_up_len < limit := hlt
    rw [ite_eq_left hlt']
    dsimp only [withMtu]
    obtain ⟨cap, hcap, h⟩ := bind_ok_elim h; rw [hcap, Std.bind_ok]
    obtain ⟨at0, hat0, h⟩ := bind_ok_elim h; rw [hat0, Std.bind_ok]
    obtain ⟨at1, hat1, h⟩ := bind_ok_elim h; rw [hat1, Std.bind_ok]
    simp only [array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at h ⊢
    obtain ⟨s1, hs1, h⟩ := bind_ok_elim h; rw [hs1, Std.bind_ok]
    obtain ⟨nlen, hnlen, h⟩ := bind_ok_elim h; rw [hnlen, Std.bind_ok]
    rw [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [ite_eq_right hlt] at h
    have hlt' : ¬ ((withMtu mtu s).owed_up_len < limit) := hlt
    rw [ite_eq_right hlt']
    rw [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem pop_owed_withMtu (mtu : U32) (s : ArrayLink) (off : Usize) :
    ∀ item s', Link.pop_owed Mem s off = ok (item, s') →
      Link.pop_owed Mem (withMtu mtu s) off = ok (item, withMtu mtu s') ∧
      s'.device_mtu = s.device_mtu ∧ s'.nd = s.nd ∧ s'.due = s.due := by
  intro item s' h
  unfold Link.pop_owed at h ⊢
  dsimp only [withMtu]
  simp only [array_as_ref_eq, Std.bind_ok] at h ⊢
  obtain ⟨idx, hidx, h⟩ := bind_ok_elim h; rw [hidx, Std.bind_ok]
  obtain ⟨it, hit, h⟩ := bind_ok_elim h; rw [hit, Std.bind_ok]
  obtain ⟨⟨p1, p2⟩, hp, h⟩ := bind_ok_elim h
  have hp' : (if off = 0#usize then do let i1 ← after s.owed_start s.owed.to_slice.len; ok (s.owed, i1)
      else do let (s1, as_mut_back) ← Mem.coreconvertAsMutSelf_OwedSliceOwedInst.as_mut s.owed
              let s2 ← shift_owed s1 s.owed_start s.owed_len off
              ok (as_mut_back s2, s.owed_start)) = ok (p1, p2) := hp
  rw [hp', Std.bind_ok]
  simp only [uncurry_apply_pair] at h ⊢
  obtain ⟨nlen, hnlen, h⟩ := bind_ok_elim h; rw [hnlen, Std.bind_ok]
  rw [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem fail_due_arp_withMtu (mtu : U32) (now : U64) :
    ∀ (m : Nat) (k : Usize) (s s' : ArrayLink),
      k.val ≤ 8 → 8 - k.val = m →
      Link.fail_due_arp_loop Mem s now k = ok s' →
      Link.fail_due_arp_loop Mem (withMtu mtu s) now k = ok (withMtu mtu s') ∧
      s'.device_mtu = s.device_mtu ∧ s'.nd = s.nd ∧ s'.due = s.due ∧
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len := by
  intro m; induction m with
  | zero =>
    intro k s s' hk hm h
    have hge : ¬ (k < 8#usize) := fun hlt => by have : k.val < 8 := hlt; omega
    have h8 : Link.neighbours_len Mem s = ok 8#usize := by
      unfold Link.neighbours_len; simp only [array_as_ref_eq, Std.bind_ok]
      congr 1; exact UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, s.neighbours.property])
    rw [Link.fail_due_arp_loop.eq_1] at h ⊢
    rw [neighbours_len_withMtu, h8, Std.bind_ok, ite_eq_right hge]
    rw [h8, Std.bind_ok, ite_eq_right hge] at h
    rw [ok.injEq] at h; subst h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ m ih =>
    intro k s s' hk hm h
    have hk8 : k.val < 8 := by omega
    have hlt : k < 8#usize := hk8
    have h8 : Link.neighbours_len Mem s = ok 8#usize := by
      unfold Link.neighbours_len; simp only [array_as_ref_eq, Std.bind_ok]
      congr 1; exact UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, s.neighbours.property])
    rw [Link.fail_due_arp_loop.eq_1] at h ⊢
    rw [neighbours_len_withMtu, h8, Std.bind_ok, ite_eq_left hlt]
    rw [h8, Std.bind_ok, ite_eq_left hlt] at h
    have hnb_ref : Mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref (withMtu mtu s).neighbours = ok s.neighbours.to_slice := array_as_ref_eq _
    rw [hnb_ref, Std.bind_ok]
    simp only [array_as_ref_eq, Std.bind_ok] at h
    obtain ⟨n, hn, h⟩ := bind_ok_elim h; rw [hn, Std.bind_ok]
    obtain ⟨b, hb, h⟩ := bind_ok_elim h; rw [hb, Std.bind_ok]
    obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
    have hs1_comm :
        (if b = true then
          if n.sent = ARP_ATTEMPTS then do
            let b1 ← spaced n.asked now
            if b1 = true then do
              let i1 ← Link.up_capacity Mem (withMtu mtu s)
              let (b2, self2) ← Link.queue_up Mem (withMtu mtu s) (OwedUp.Unreachable4 n.address) i1
              if b2 = true then do
                let (s1, as_mut_back) ← Mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut self2.neighbours
                let (n1, index_mut_back) ← Slice.index_mut_usize s1 k
                let i2 ← lift (core.num.U64.saturating_add now self2.unreachable_ms)
                let s2 := index_mut_back { n1 with kept := Kept.Empty, «until» := i2, want := Want.No }
                ok { self2 with neighbours := as_mut_back s2 }
              else ok self2
            else ok (withMtu mtu s)
          else ok (withMtu mtu s)
        else ok (withMtu mtu s)) = ok (withMtu mtu s1) ∧
        s1.device_mtu = s.device_mtu ∧ s1.nd = s.nd ∧ s1.due = s.due ∧
        s1.owed = s.owed ∧ s1.owed_start = s.owed_start ∧ s1.owed_len = s.owed_len := by
      split_ifs at hs1 ⊢
      · obtain ⟨b1, hb1, hs1⟩ := bind_ok_elim hs1; rw [hb1, Std.bind_ok]
        split_ifs at hs1 ⊢
        · rw [up_capacity_withMtu]
          obtain ⟨i1, hi1, hs1⟩ := bind_ok_elim hs1; rw [hi1, Std.bind_ok]
          obtain ⟨b2, s2, hqu, hs1⟩ := bind_pair_ok_elim hs1
          obtain ⟨hqu', hd2, hnd2, hdue2, ho2, hos2, hol2⟩ := queue_up_withMtu mtu s _ i1 b2 s2 hqu
          rw [hqu', Std.bind_ok]
          simp only [uncurry_apply_pair] at hs1 ⊢
          split_ifs at hs1 ⊢
          · simp only [array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at hs1 ⊢
            dsimp only [withMtu] at hs1 ⊢
            obtain ⟨⟨n1, bk⟩, hmut, hs1⟩ := bind_ok_elim hs1; rw [hmut, Std.bind_ok]
            simp only [uncurry_apply_pair] at hs1 ⊢
            obtain ⟨i2, hi2, hs1⟩ := bind_ok_elim hs1
            rw [hi2, Std.bind_ok]
            rw [ok.injEq] at hs1; subst hs1
            exact ⟨rfl, hd2, hnd2, hdue2, ho2, hos2, hol2⟩
          · rw [ok.injEq] at hs1; subst hs1
            exact ⟨rfl, hd2, hnd2, hdue2, ho2, hos2, hol2⟩
        · rw [ok.injEq] at hs1; subst hs1
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rw [ok.injEq] at hs1; subst hs1
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rw [ok.injEq] at hs1; subst hs1
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨k1, hk1, h⟩ := bind_ok_elim h
    have hk1_val : k1.val = k.val + 1 := by
      obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      rw [hr, ok.injEq] at hk1; subst hk1; simpa using hrv
    have hrec := ih k1 s1 s' (by omega) (by omega) h
    rw [hs1_comm.1, Std.bind_ok, hk1, Std.bind_ok]
    exact ⟨hrec.1, hrec.2.1.trans hs1_comm.2.1, hrec.2.2.1.trans hs1_comm.2.2.1,
      hrec.2.2.2.1.trans hs1_comm.2.2.2.1, hrec.2.2.2.2.1.trans hs1_comm.2.2.2.2.1,
      hrec.2.2.2.2.2.1.trans hs1_comm.2.2.2.2.2.1, hrec.2.2.2.2.2.2.trans hs1_comm.2.2.2.2.2.2⟩

theorem request_header_withMtu (mtu : U32) (s : ArrayLink) :
    ∀ o s', Link.request_header Mem s = ok (o, s') →
      Link.request_header Mem (withMtu mtu s) = ok (o, withMtu mtu s') ∧
      s'.device_mtu = s.device_mtu ∧ s'.nd = s.nd ∧ s'.due = s.due ∧
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len := by
  intro o s' h
  cases (LinkEffect.request_header_effect Mem s o s').mp h with
  | early hlt =>
    exact ⟨(LinkEffect.request_header_effect Mem (withMtu mtu s) none (withMtu mtu s)).mpr (.early hlt),
      rfl, rfl, rfl, rfl, rfl, rfl⟩
  | @scanned s_mid _ _ hge hfail hscan =>
    unfold Link.fail_due_arp at hfail
    obtain ⟨hfail', hd1, hnd1, hdue1, ho1, hos1, hol1⟩ :=
      fail_due_arp_withMtu mtu s.now 8 0#usize s s_mid (by decide) rfl hfail
    cases hscan with
    | ready hw hl hne =>
      exact ⟨(LinkEffect.request_header_effect Mem (withMtu mtu s) _ (withMtu mtu _)).mpr
          (.scanned hge hfail' (.ready hw hl hne)),
        hd1, hnd1, hdue1, ho1, hos1, hol1⟩
    | idle hw hl heq hna hfp =>
      exact ⟨(LinkEffect.request_header_effect Mem (withMtu mtu s) none (withMtu mtu _)).mpr
          (.scanned hge hfail' (.idle hw hl heq (by rw [next_arp_withMtu]; exact hna) (by rw [free_place_withMtu]; exact hfp))),
        hd1, hnd1, hdue1, ho1, hos1, hol1⟩

theorem write_request_withMtu (mtu : U32) (s : ArrayLink) (out : Slice U8) :
    ∀ s' out', Link.write_request Mem s out = ok (s', out') →
      Link.write_request Mem (withMtu mtu s) out = ok (withMtu mtu s', out') ∧
      s'.device_mtu = s.device_mtu ∧ s'.nd = s.nd ∧ s'.due = s.due ∧
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len := by
  intro s' out' h
  unfold Link.write_request at h ⊢
  rw [wanted_withMtu, neighbours_len_withMtu]
  dsimp only [withMtu]
  obtain ⟨idx, hidx, h⟩ := bind_ok_elim h; rw [hidx, Std.bind_ok]
  obtain ⟨nlen, hnlen, h⟩ := bind_ok_elim h; rw [hnlen, Std.bind_ok]
  split_ifs at h ⊢
  · rw [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [array_as_mut_eq, array_as_ref_eq, Std.bind_ok, uncurry_apply_pair] at h ⊢
    obtain ⟨n, hn, h⟩ := bind_ok_elim h; rw [hn, Std.bind_ok]
    obtain ⟨⟨n1, bk⟩, hmut, h⟩ := bind_ok_elim h; rw [hmut, Std.bind_ok]
    simp only [uncurry_apply_pair] at h ⊢
    obtain ⟨sent1, hsent1, h⟩ := bind_ok_elim h; rw [hsent1, Std.bind_ok]
    obtain ⟨sender, hsender, h⟩ := bind_ok_elim h; rw [hsender, Std.bind_ok]
    let t := arrayMutBack s.neighbours (bk { n1 with sent := sent1, asked := When.At s.now })
    let req : ArpOut := { operation := 1#u16, target_link := Array.repeat 6#usize 0#u8, target := n.address, sender := sender }
    obtain ⟨out1, hout1, h⟩ := bind_ok_elim h
    have hout1' : Link.write_arp Mem { s with device_mtu := mtu, nd := { s.nd with link_mtu := mtu }, neighbours := t } req out = ok out1 := by
      exact (write_arp_withMtu mtu { s with neighbours := t } req out).trans hout1
    rw [hout1', Std.bind_ok]
    obtain ⟨due1, hdue1, h⟩ := bind_ok_elim h
    have hdue1' : Link.next_arp Mem { s with device_mtu := mtu, nd := { s.nd with link_mtu := mtu }, neighbours := t } = ok due1 := by
      exact (next_arp_withMtu mtu { s with neighbours := t }).trans hdue1
    rw [hdue1', Std.bind_ok]
    rw [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem remember_neighbour_withMtu (mtu : U32) (s : ArrayLink) (slot : Usize) :
    ∀ s', Link.remember_neighbour Mem s slot = ok s' →
      Link.remember_neighbour Mem (withMtu mtu s) slot = ok (withMtu mtu s') ∧
      s'.device_mtu = s.device_mtu ∧ s'.nd = s.nd ∧ s'.due = s.due ∧ s'.now = s.now ∧
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
      s'.owed_up = s.owed_up ∧ s'.owed_up_start = s.owed_up_start ∧ s'.owed_up_len = s.owed_up_len := by
  intro s' h
  unfold Link.remember_neighbour at h ⊢
  simp only [withMtu, array_as_ref_eq, Std.bind_ok] at h ⊢
  obtain ⟨nb, hnb, h⟩ := bind_ok_elim h
  rw [hnb, Std.bind_ok]
  rw [ok.injEq] at h; subst h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem forget_neighbour_hint_withMtu (mtu : U32) (s : ArrayLink) (slot : Usize) :
    ∀ s', Link.forget_neighbour_hint Mem s slot = ok s' →
      Link.forget_neighbour_hint Mem (withMtu mtu s) slot = ok (withMtu mtu s') ∧
      s'.device_mtu = s.device_mtu ∧ s'.nd = s.nd ∧ s'.due = s.due ∧ s'.now = s.now ∧
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
      s'.owed_up = s.owed_up ∧ s'.owed_up_start = s.owed_up_start ∧ s'.owed_up_len = s.owed_up_len := by
  intro s' h
  unfold Link.forget_neighbour_hint at h ⊢
  by_cases hslot : s.neighbour_hint.at = slot
  · have hslot' : (withMtu mtu s).neighbour_hint.at = slot := hslot
    rw [ite_eq_left hslot] at h
    rw [ite_eq_left hslot']
    rw [ok.injEq] at h; subst h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hslot' : ¬ (withMtu mtu s).neighbour_hint.at = slot := hslot
    rw [ite_eq_right hslot] at h
    rw [ite_eq_right hslot']
    rw [ok.injEq] at h; subst h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem learn_withMtu (mtu : U32) (s : ArrayLink) (addr : U32) (link : Std.Array U8 6#usize)
    (now : U64) (ins : Insert) (ann : Announced) :
    ∀ b s', Link.learn Mem s addr link now ins ann = ok (b, s') →
      Link.learn Mem (withMtu mtu s) addr link now ins ann = ok (b, withMtu mtu s') ∧
      s'.device_mtu = s.device_mtu ∧ s'.nd = s.nd ∧ s'.due = s.due ∧ s'.now = s.now ∧
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
      s'.owed_up = s.owed_up ∧ s'.owed_up_start = s.owed_up_start ∧ s'.owed_up_len = s.owed_up_len := by
  intro b s' h
  unfold Link.learn at h ⊢
  rw [arp_group4_withMtu]
  obtain ⟨bg, hbg, h⟩ := bind_ok_elim h; rw [hbg, Std.bind_ok]
  by_cases hbg_t : bg = true
  · rw [ite_eq_left hbg_t] at h ⊢
    rw [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [ite_eq_right hbg_t] at h ⊢
    have hunt_eq : (withMtu mtu s).keep_ms = s.keep_ms := rfl
    rw [hunt_eq]
    obtain ⟨unt, hunt, h⟩ := bind_ok_elim h; rw [hunt, Std.bind_ok]
    rw [neighbours_len_withMtu]
    obtain ⟨cnt, hcnt, h⟩ := bind_ok_elim h; rw [hcnt, Std.bind_ok]
    rw [place_of_withMtu]
    obtain ⟨at0, hat0, h⟩ := bind_ok_elim h; rw [hat0, Std.bind_ok]
    rw [held_withMtu]
    obtain ⟨b1, hb1, h⟩ := bind_ok_elim h; rw [hb1, Std.bind_ok]
    by_cases hb1_t : b1 = true
    · rw [ite_eq_left hb1_t] at h ⊢
      simp only [array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at h ⊢
      dsimp only [withMtu] at h ⊢
      obtain ⟨⟨n0, bk⟩, hmut, h⟩ := bind_ok_elim h; rw [hmut, Std.bind_ok]
      simp only [uncurry_apply_pair] at h ⊢
      obtain ⟨b2, hb2, h⟩ := bind_ok_elim h; rw [hb2, Std.bind_ok]
      obtain ⟨b3, hb3, h⟩ := bind_ok_elim h; rw [hb3, Std.bind_ok]
      obtain ⟨i0, hi0, h⟩ := bind_ok_elim h; rw [hi0, Std.bind_ok]
      split_ifs at h ⊢
      · rw [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · obtain ⟨s1, hrem, h⟩ := bind_ok_elim h
        obtain ⟨hrem', hd, hnd, hdue, hnow, ho, hos, hol, hou, hous, houl⟩ :=
          remember_neighbour_withMtu mtu _ at0 s1 hrem
        dsimp only [withMtu] at hrem'
        rw [hrem', Std.bind_ok]
        rw [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
        exact ⟨rfl, hd, hnd, hdue, hnow, ho, hos, hol, hou, hous, houl⟩
    · rw [ite_eq_right hb1_t] at h ⊢
      obtain ⟨b2, hb2, h⟩ := bind_ok_elim h; rw [hb2, Std.bind_ok]
      by_cases hb2_t : b2 = true
      · rw [ite_eq_left hb2_t] at h ⊢
        rw [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rw [ite_eq_right hb2_t] at h ⊢
        obtain ⟨⟨asked, origin⟩, hao, h⟩ := bind_ok_elim h
        have hao' : (if at0 < cnt then do
            let s0 ← Mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref (withMtu mtu s).neighbours
            let before ← Slice.index_usize s0 at0
            ok (before.asked, before.origin)
          else ok (When.Never, Origin.Peer)) = ok (asked, origin) := hao
        rw [hao', Std.bind_ok]
        simp only [uncurry_apply_pair] at h ⊢
        rw [show (if at0 = cnt then Link.place_for Mem (withMtu mtu s) now Origin.Peer else ok at0) =
            (if at0 = cnt then Link.place_for Mem s now Origin.Peer else ok at0) by rw [place_for_withMtu]]
        obtain ⟨at1, hat1, h⟩ := bind_ok_elim h; rw [hat1, Std.bind_ok]
        by_cases hat1_eq : at1 = cnt
        · rw [ite_eq_left hat1_eq] at h ⊢
          rw [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · rw [ite_eq_right hat1_eq] at h ⊢
          obtain ⟨i0, hi0, h⟩ := bind_ok_elim h; rw [hi0, Std.bind_ok]
          obtain ⟨i1, hi1, h⟩ := bind_ok_elim h
          have hi1' : (if i0 > (withMtu mtu s).neighbours_used then ok i0 else ok (withMtu mtu s).neighbours_used) = ok i1 := hi1
          rw [hi1', Std.bind_ok]
          simp only [withMtu, array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at h ⊢
          obtain ⟨s1, hs1, h⟩ := bind_ok_elim h; rw [hs1, Std.bind_ok]
          obtain ⟨s2, hrem, h⟩ := bind_ok_elim h
          obtain ⟨hrem', hd, hnd, hdue, hnow, ho, hos, hol, hou, hous, houl⟩ :=
            remember_neighbour_withMtu mtu _ at1 s2 hrem
          dsimp only [withMtu] at hrem'
          rw [hrem', Std.bind_ok]
          rw [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
          exact ⟨rfl, hd, hnd, hdue, hnow, ho, hos, hol, hou, hous, houl⟩

theorem owe_withMtu (mtu : U32) (s : ArrayLink) (item : Owed) :
    ∀ b s', Link.owe Mem s item = ok (b, s') →
      Link.owe Mem (withMtu mtu s) item = ok (b, withMtu mtu s') ∧
      s'.device_mtu = s.device_mtu ∧ s'.nd = s.nd ∧ s'.due = s.due ∧ s'.now = s.now ∧
      s'.owed_up = s.owed_up ∧ s'.owed_up_start = s.owed_up_start ∧ s'.owed_up_len = s.owed_up_len ∧
      s'.resolution_serial = s.resolution_serial := by
  intro b s' h
  unfold Link.owe at h ⊢
  dsimp only [withMtu]
  simp only [array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at h ⊢
  by_cases hlt : s.owed_len < s.owed.to_slice.len
  · simp only [hlt, ↓reduceIte] at h ⊢
    obtain ⟨at0, hat0, h⟩ := bind_ok_elim h; rw [hat0, Std.bind_ok]
    obtain ⟨at1, hat1, h⟩ := bind_ok_elim h; rw [hat1, Std.bind_ok]
    obtain ⟨sl, hsl, h⟩ := bind_ok_elim h; rw [hsl, Std.bind_ok]
    obtain ⟨nlen, hnlen, h⟩ := bind_ok_elim h; rw [hnlen, Std.bind_ok]
    rw [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [hlt, ↓reduceIte] at h ⊢
    rw [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem arp_withMtu (mtu : U32) (s : ArrayLink) (now : U64) (p : Slice U8) :
    ∀ s', Link.arp Mem s now p = ok s' →
      Link.arp Mem (withMtu mtu s) now p = ok (withMtu mtu s') ∧
      s'.device_mtu = s.device_mtu ∧ s'.nd = s.nd ∧ s'.due = s.due ∧ s'.now = s.now ∧
      s'.owed_up = s.owed_up ∧ s'.owed_up_start = s.owed_up_start ∧ s'.owed_up_len = s.owed_up_len ∧
      s'.resolution_serial = s.resolution_serial ∧
      ((∀ out, Owed.Nd out ∉ ringElems s.owed.val s.owed_start.val s.owed_len.val 8) →
        s.owed_start.val < 8 → s.owed_len.val ≤ 8 →
        ∀ out, Owed.Nd out ∉ ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8) := by
  intro s' h
  have learns {start finish : ArrayLink} {sender : U32} {addr : Std.Array U8 6#usize}
      {insert : Insert} {announced : Announced} {merged : Bool}
      (run : Link.learn Mem start sender addr now insert announced = ok (merged, finish)) :
      finish.resolution_serial = start.resolution_serial :=
    congrArg (·.resolution_serial) ((LinkEffect.learn_effect Mem start sender addr now insert announced merged finish).mp run).frame
  cases (LinkEffect.arp_effect Mem s now p s').mp h with
  | undecoded hdec =>
    exact ⟨(LinkEffect.arp_effect Mem (withMtu mtu s) now p _).mpr (.undecoded hdec),
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun hno _ _ => hno⟩
  | refused hdec hhw hpr href =>
    exact ⟨(LinkEffect.arp_effect Mem (withMtu mtu s) now p _).mpr (.refused hdec hhw hpr href),
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun hno _ _ => hno⟩
  | unaddressed hdec hhw hpr hacc h0 =>
    exact ⟨(LinkEffect.arp_effect Mem (withMtu mtu s) now p _).mpr (.unaddressed hdec hhw hpr hacc h0),
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun hno _ _ => hno⟩
  | badSender hdr hbad =>
    exact ⟨(LinkEffect.arp_effect Mem (withMtu mtu s) now p _).mpr (.badSender { hdr with } hbad),
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun hno _ _ => hno⟩
  | groupSender hdr hok hspa htpa hg =>
    exact ⟨(LinkEffect.arp_effect Mem (withMtu mtu s) now p _).mpr
        (.groupSender { hdr with } hok hspa htpa (by rw [arp_group4_withMtu]; exact hg)),
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun hno _ _ => hno⟩
  | groupTarget hdr hok hspa htpa hgs hgt =>
    exact ⟨(LinkEffect.arp_effect Mem (withMtu mtu s) now p _).mpr
        (.groupTarget { hdr with } hok hspa htpa
          (by rw [arp_group4_withMtu]; exact hgs) (by rw [arp_group4_withMtu]; exact hgt)),
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun hno _ _ => hno⟩
  | elsewhere hdr hok hspa htpa hgs hgt hlearn hours =>
    obtain ⟨hl', hd1, hnd1, hdue1, hnow1, ho1, hos1, hol1, hou1, hous1, houl1⟩ :=
      learn_withMtu mtu s _ _ now .No _ _ _ hlearn
    exact ⟨(LinkEffect.arp_effect Mem (withMtu mtu s) now p _).mpr
        (.elsewhere { hdr with } hok hspa htpa
          (by rw [arp_group4_withMtu]; exact hgs) (by rw [arp_group4_withMtu]; exact hgt) hl' hours),
      hd1, hnd1, hdue1, hnow1, hou1, hous1, houl1, learns hlearn, fun hno _ _ => by rw [ho1, hos1, hol1]; exact hno⟩
  | @toUs d hardware protocol senderLink sender target merged s1 s2 s3_out hdr hok hspa htpa hgs hgt hlearn hours hadd hans =>
    obtain ⟨hl', hd1, hnd1, hdue1, hnow1, ho1, hos1, hol1, hou1, hous1, houl1⟩ :=
      learn_withMtu mtu s sender senderLink now .No (LinkEffect.arpAnnounced sender target) merged s1 hlearn
    have hadd' : LinkEffect.ArpAdd Mem (withMtu mtu s1) now sender senderLink
          (LinkEffect.arpAnnounced sender target) merged (withMtu mtu s2) ∧
        s2.device_mtu = s1.device_mtu ∧ s2.nd = s1.nd ∧ s2.due = s1.due ∧ s2.now = s1.now ∧
        s2.owed = s1.owed ∧ s2.owed_start = s1.owed_start ∧ s2.owed_len = s1.owed_len ∧
        s2.owed_up = s1.owed_up ∧ s2.owed_up_start = s1.owed_up_start ∧ s2.owed_up_len = s1.owed_up_len ∧
        s2.resolution_serial = s1.resolution_serial := by
      cases hadd with
      | merged => exact ⟨.merged, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | added hlearn2 =>
        obtain ⟨hl2', hd2, hnd2, hdue2, hnow2, ho2, hos2, hol2, hou2, hous2, houl2⟩ :=
          learn_withMtu mtu s1 sender senderLink now .Yes (LinkEffect.arpAnnounced sender target) _ s2 hlearn2
        exact ⟨.added hl2', hd2, hnd2, hdue2, hnow2, ho2, hos2, hol2, hou2, hous2, houl2, learns hlearn2⟩
    obtain ⟨hadd_r, hd2, hnd2, hdue2, hnow2, ho2, hos2, hol2, hou2, hous2, houl2, serial2⟩ := hadd'
    cases hans with
    | request hop howe =>
      obtain ⟨howe', hd3, hnd3, hdue3, hnow3, hou3, hous3, houl3, serial3⟩ := owe_withMtu mtu s2 _ _ _ howe
      refine ⟨(LinkEffect.arp_effect Mem (withMtu mtu s) now p (withMtu mtu _)).mpr
          (.toUs { hdr with } hok hspa htpa
            (by rw [arp_group4_withMtu]; exact hgs) (by rw [arp_group4_withMtu]; exact hgt)
            hl' hours hadd_r (.request hop howe')),
        hd3.trans (hd2.trans hd1), hnd3.trans (hnd2.trans hnd1),
        hdue3.trans (hdue2.trans hdue1), hnow3.trans (hnow2.trans hnow1),
        hou3.trans (hou2.trans hou1), hous3.trans (hous2.trans hous1), houl3.trans (houl2.trans houl1), serial3.trans (serial2.trans (learns hlearn)), ?_⟩
      intro hno hst hlen out hout
      have hst2 : s2.owed_start.val < 8 := by rw [hos2, hos1]; exact hst
      have hlen2 : s2.owed_len.val ≤ 8 := by rw [hol2, hol1]; exact hlen
      by_cases hfull : s2.owed_len.val < 8
      · obtain ⟨s_out, post⟩ := owe_spec s2 (LinkEffect.arpReply senderLink sender target) hst2 hfull
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok.injEq.mp (post.run.symm.trans howe))
        rw [post.ring, List.mem_append, List.mem_singleton] at hout
        rcases hout with h1 | h2
        · rw [ho2, hos2, hol2, ho1, hos1, hol1] at h1
          exact hno out h1
        · cases h2
      · unfold Link.owe at howe
        simp only [array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at howe
        have hplen : s2.owed.to_slice.len.val = 8 := by simp [Slice.len, Array.val_to_slice, s2.owed.property]
        have hnotlt : ¬ (s2.owed_len < s2.owed.to_slice.len) := fun hc => by
          have : s2.owed_len.val < s2.owed.to_slice.len.val := hc; omega
        rw [ite_eq_right hnotlt, ok.injEq, Prod.mk.injEq] at howe
        rcases howe with ⟨-, rfl⟩
        have hmb : (arrayMutBack s2.owed s2.owed.to_slice).val = s2.owed.val :=
          (arrayMutBack_val s2.owed s2.owed.to_slice (by simp [Array.val_to_slice, s2.owed.property])).trans
            (Array.val_to_slice s2.owed)
        dsimp only at hout
        rw [hmb, ho2, hos2, hol2, ho1, hos1, hol1] at hout
        exact hno out hout
    | other hop hne =>
      exact ⟨(LinkEffect.arp_effect Mem (withMtu mtu s) now p (withMtu mtu _)).mpr
          (.toUs { hdr with } hok hspa htpa
            (by rw [arp_group4_withMtu]; exact hgs) (by rw [arp_group4_withMtu]; exact hgt)
            hl' hours hadd_r (.other hop hne)),
        hd2.trans hd1, hnd2.trans hnd1, hdue2.trans hdue1, hnow2.trans hnow1,
        hou2.trans hou1, hous2.trans hous1, houl2.trans houl1, serial2.trans (learns hlearn),
        fun hno _ _ => by rw [ho2, hos2, hol2, ho1, hos1, hol1]; exact hno⟩

private theorem resolve4Credit_withMtu (mtu : U32) {s : ArrayLink} {pend : Bool}
    (h : LinkEffect.Resolve4Credit Mem s pend) :
    LinkEffect.Resolve4Credit Mem (withMtu mtu s) pend := by
  cases h with
  | pending => exact .pending
  | credit hc => exact .credit hc

theorem resolve4_withMtu (mtu : U32) (s : ArrayLink) (now : U64) (addr : U32) :
    ∀ s', Link.resolve4 Mem s now addr = ok s' →
      Link.resolve4 Mem (withMtu mtu s) now addr = ok (withMtu mtu s') ∧
      s'.device_mtu = s.device_mtu ∧ s'.nd = s.nd ∧ s'.due = s.due ∧
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len := by
  intro s' h
  cases (LinkEffect.resolve4_effect Mem s now addr s').mp h with
  | group hg =>
    exact ⟨(LinkEffect.resolve4_effect Mem (withMtu mtu s) now addr _).mpr
        (.group (by rw [arp_group4_withMtu]; exact hg)),
      rfl, rfl, rfl, rfl, rfl, rfl⟩
  | failed hg hf =>
    exact ⟨(LinkEffect.resolve4_effect Mem (withMtu mtu s) now addr _).mpr
        (.failed (by rw [arp_group4_withMtu]; exact hg) hf),
      rfl, rfl, rfl, rfl, rfl, rfl⟩
  | unaddressed hg hf h0 =>
    exact ⟨(LinkEffect.resolve4_effect Mem (withMtu mtu s) now addr _).mpr
        (.unaddressed (by rw [arp_group4_withMtu]; exact hg) hf h0),
      rfl, rfl, rfl, rfl, rfl, rfl⟩
  | held hg hf hpos hlen hpl hne hheld =>
    exact ⟨(LinkEffect.resolve4_effect Mem (withMtu mtu s) now addr _).mpr
        (.held (by rw [arp_group4_withMtu]; exact hg) hf hpos hlen hpl hne hheld),
      rfl, rfl, rfl, rfl, rfl, rfl⟩
  | full hg hf hpos hlen hpl heq hnone hfr hna hask =>
    obtain ⟨hask', hd', hnd', hdue', ho', hos', hol'⟩ := ask_at_withMtu mtu _ _ _ hask
    exact ⟨(LinkEffect.resolve4_effect Mem (withMtu mtu s) now addr _).mpr
        (.full (by rw [arp_group4_withMtu]; exact hg) hf hpos hlen hpl heq
          (by rw [place_for_withMtu]; exact hnone)
          (by rw [freed_at_withMtu]; exact hfr)
          (by rw [next_arp_withMtu]; exact hna) hask'),
      hd', hnd', hdue', ho', hos', hol'⟩
  | @taken count at_ p _ hg hf hpos hlen hpl hspot htail =>
    have hspot' : LinkEffect.Resolve4Spot Mem (withMtu mtu s) now at_ count p := by
      cases hspot with
      | fresh hl hoff hroom => exact .fresh hl (by rw [place_for_withMtu]; exact hoff) hroom
      | own hhas hnh => exact .own hhas hnh
    cases htail with
    | write href hread hcred hnext hforg hmut hwr hready hask =>
      obtain ⟨hforg', hd1, hnd1, hdue1, -, ho1, hos1, hol1, -, -, -⟩ :=
        forget_neighbour_hint_withMtu mtu _ _ _ hforg
      obtain ⟨hask', hd2, hnd2, hdue2, ho2, hos2, hol2⟩ := ask_at_withMtu mtu _ _ _ hask
      exact ⟨(LinkEffect.resolve4_effect Mem (withMtu mtu s) now addr (withMtu mtu _)).mpr
          (.taken (by rw [arp_group4_withMtu]; exact hg) hf hpos hlen hpl hspot'
            (.write href hread (resolve4Credit_withMtu mtu hcred) hnext hforg' hmut hwr hready hask')),
        hd2.trans hd1, hnd2.trans hnd1, hdue2.trans hdue1, ho2.trans ho1, hos2.trans hos1, hol2.trans hol1⟩
    | noCredit href hread hset hnc =>
      exact ⟨(LinkEffect.resolve4_effect Mem (withMtu mtu s) now addr _).mpr
          (.taken (by rw [arp_group4_withMtu]; exact hg) hf hpos hlen hpl hspot'
            (.noCredit href hread hset hnc)),
        rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem address4_withMtu (mtu : U32) (s : ArrayLink) (rq : fictionet_interface_packets.Address4Request) :
    ∀ s', Link.address4 Mem s rq = ok s' →
      Link.address4 Mem (withMtu mtu s) rq = ok (withMtu mtu s') ∧
      s'.device_mtu = s.device_mtu ∧ s'.nd = s.nd ∧ s'.due = s.due ∧
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len := by
  intro s' h
  cases rq with
  | Install a =>
    unfold Link.address4 at h ⊢
    dsimp only at h ⊢
    rw [ours_withMtu]
    dsimp only [withMtu]
    obtain ⟨b, hb, h⟩ := bind_ok_elim h; rw [hb, Std.bind_ok]
    by_cases hb_t : b = true
    · rw [ite_eq_left hb_t] at h ⊢
      rw [ok.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [ite_eq_right hb_t] at h ⊢
      simp only [array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at h ⊢
      by_cases hlt : s.addresses_len < s.addresses.to_slice.len
      · simp only [hlt, ↓reduceIte] at h ⊢
        obtain ⟨pl, hpl, h⟩ := bind_ok_elim h; rw [hpl, Std.bind_ok]
        obtain ⟨nl, hnl, h⟩ := bind_ok_elim h; rw [hnl, Std.bind_ok]
        obtain ⟨due1, hdue1, h⟩ := bind_ok_elim h
        have hdue1' : Link.next_arp Mem { s with device_mtu := mtu, nd := { s.nd with link_mtu := mtu }, addresses := arrayMutBack s.addresses pl, addresses_len := nl } = ok due1 :=
          (next_arp_withMtu mtu { s with addresses := arrayMutBack s.addresses pl, addresses_len := nl }).trans hdue1
        rw [hdue1', Std.bind_ok]
        rw [ok.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · simp only [hlt, ↓reduceIte] at h ⊢
        rw [ok.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | Withdraw a =>
    unfold Link.address4 Link.withdraw4 at h ⊢
    dsimp only at h ⊢
    rw [place4_withMtu]
    dsimp only [withMtu]
    obtain ⟨at', hat', h⟩ := bind_ok_elim h; rw [hat', Std.bind_ok]
    by_cases hat_eq : at' = s.addresses_len
    · simp only [hat_eq, ↓reduceIte] at h ⊢
      rw [ok.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [hat_eq, ↓reduceIte] at h ⊢
      simp only [array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at h ⊢
      obtain ⟨pl, hpl, h⟩ := bind_ok_elim h; rw [hpl, Std.bind_ok]
      obtain ⟨nl, hnl, h⟩ := bind_ok_elim h; rw [hnl, Std.bind_ok]
      obtain ⟨pl2, hpl2, h⟩ := bind_ok_elim h; rw [hpl2, Std.bind_ok]
      obtain ⟨due1, hdue1, h⟩ := bind_ok_elim h
      have hdue1' : Link.next_arp Mem { s with device_mtu := mtu, nd := { s.nd with link_mtu := mtu }, addresses := arrayMutBack s.addresses pl2, addresses_len := nl } = ok due1 :=
        (next_arp_withMtu mtu { s with addresses := arrayMutBack s.addresses pl2, addresses_len := nl }).trans hdue1
      rw [hdue1', Std.bind_ok]
      rw [ok.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩


end LinkLayerDisabledV6Eth
