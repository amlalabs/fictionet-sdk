import RouterProofs.Top.BridgePlacesTimersWork
import FictionetLayerLinkCounted.discovery_Link_prune_owed
import FictionetLayerLinkCounted.Link_Insts_Fictionet_coreLayerLayerFrameU32DeviceSendRefusal_prepare

/-! # Router `RouterLink` `Link::prepare` amortized work step

Defines `sendOwnPot` (`≤ 145940`) and proves amortized step, invariant,
header-length (`≤ 102`), and frame-kind theorems for `expire_anycast_owed`,
`prune_owed`, `request_header`, and `Link::prepare` on `RouterLink`. -/

open Aeneas Aeneas.Std Result _root_.Counted fictionet_router fictionet_layer_link

open RouterProofs.Effect.Places (PLink)

set_option autoImplicit false

namespace RouterProofs.Top

/-- Weighted send-own potential at fixed effective time `t` (`≤ 145940`). -/
noncomputable def sendOwnPot (t : U64) (l : PLink) : Nat :=
  5400 * l.owed_len.val +
  4460 * (dadReadyCount l t + nsPendingCount l t + rsReadyCount l t) +
  2600 * arpWantedCount l t +
  timerPot l t

theorem sendOwnPot_le (t : U64) (l : PLink) (hinv : Effect.Interface.PlacesLinkInv l) :
    sendOwnPot t l ≤ 145940 := by
  have ho := hinv.owed_len_le
  have ⟨hd, hn, hr, ha⟩ := sendOwn_counts_le l t
  have ht := timerPot_le l t
  unfold sendOwnPot; omega

private theorem sendOwnPot_mono_of_sendOwnMono {t : U64} {s s' : PLink}
    (hmo : SendOwnMono t s s') :
    sendOwnPot t s' + timerPot s t ≤ sendOwnPot t s + timerPot s' t := by
  have := hmo.owed_le; have := hmo.dad_le; have := hmo.ns_le
  have := hmo.rs_le; have := hmo.arp_le
  unfold sendOwnPot; omega

private theorem places_expire_anycast_owed_step {s s' : PLink} {t : U64} {c : Nat}
    (hinv : Effect.Interface.PlacesLinkInv s)
    (hrun : (fictionet_layer_link.Counted.discovery.Link.expire_anycast_owed
      Effect.Places.placesMem s t).run = ok (s', c)) :
    c ≤ 285 ∧ Effect.Interface.PlacesLinkInv s' ∧ s'.nd = s.nd ∧ timerPot s' t = timerPot s t ∧
    SendOwnMono t s s' := by
  have hbd := (places_emit_expire_anycast_owed_work s t hinv.owed_len_le).run_le hrun
  have hnat := (fictionet_layer_link.Counted.discovery.Link.expire_anycast_owed.erase
    Effect.Places.placesMem s t s').mpr ⟨c, hrun⟩
  have hloop : ∀ (size : Usize) (l : PLink) (k : Usize),
      _root_.Counted.OkThen (discovery.Link.expire_anycast_owed_loop Effect.Places.placesMem l t size k)
        (fun tup => Effect.Interface.PlacesLinkInv l →
          let l' : PLink := owedLoopLink l tup.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            tup.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 tup.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          tup = linkTuple l' ∧ Effect.Interface.PlacesLinkInv l' ∧ l'.owed_len.val ≤ l.owed_len.val) := by
    intro size
    apply discovery.Link.expire_anycast_owed_loop.fixpoint_induct
      (motive := fun f => ∀ l k, _root_.Counted.OkThen (f l k) fun tup =>
        Effect.Interface.PlacesLinkInv l →
          let l' : PLink := owedLoopLink l tup.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            tup.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 tup.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          tup = linkTuple l' ∧ Effect.Interface.PlacesLinkInv l' ∧ l'.owed_len.val ≤ l.owed_len.val)
    · (iterate 1 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
      apply _root_.Counted.okThen_func_admissible
    · intro _ ih l k
      rw [_root_.Counted.okThen_iff]
      intro tup hr hl
      dsimp only at hr
      split at hr
      · obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
        obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
        obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
        obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
        split at hr
        · obtain ⟨⟨it, l1⟩, hpop, hr⟩ := Library.bind_ok_inv hr
          simp only [Std.uncurry_apply_pair] at hr
          obtain ⟨hl1, hdec, _, _, _, _, _⟩ := places_pop_owed_step hl hpop
          obtain ⟨htup, hl', hle'⟩ := (_root_.Counted.okThen_iff _ _).mp (ih l1 k) tup hr hl1
          have hl'eq : owedLoopLink l1 tup.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              tup.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 tup.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 =
              owedLoopLink l tup.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                tup.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 tup.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 := by
            cases (LinkEffect.pop_owed_effect Effect.Places.placesMem l k it l1).mp hpop <;> rfl
          rw [hl'eq] at htup hl' hle'
          exact ⟨htup, hl', by omega⟩
        · obtain ⟨k1, _, hr⟩ := Library.bind_ok_inv hr
          exact (_root_.Counted.okThen_iff _ _).mp (ih l k1) tup hr hl
      · obtain rfl := Library.ok_inj hr
        exact ⟨rfl, hl, Nat.le_refl _⟩
  unfold discovery.Link.expire_anycast_owed at hnat
  obtain ⟨rows, _, hnat⟩ := Library.bind_ok_inv hnat
  obtain ⟨tup, ht, hnat⟩ := Library.bind_ok_inv hnat
  obtain ⟨htup, hl', hle'⟩ := (_root_.Counted.okThen_iff _ _).mp (hloop (Slice.len rows) s 0#usize) tup ht hinv
  rw [htup] at hnat
  obtain rfl := Library.ok_inj hnat
  exact ⟨hbd, hl', rfl, rfl, ⟨rfl, rfl, rfl, hle', Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩

private theorem places_prune_owed_step {s s' : PLink} {t : U64} {c : Nat}
    (hinv : Effect.Interface.PlacesLinkInv s) (hex : PlacesPollWorkExtra s)
    (hrun : (fictionet_layer_link.Counted.discovery.Link.prune_owed
      Effect.Places.placesMem s t).run = ok (s', c)) :
    c + timerPot s' t ≤ timerPot s t + 1410 ∧ Effect.Interface.PlacesLinkInv s' ∧
    PlacesPollWorkExtra s' ∧ SendOwnMono t s s' := by
  unfold fictionet_layer_link.Counted.discovery.Link.prune_owed at hrun
  obtain ⟨_, c0, c1, h0, hrun, he0⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc0 : c0 ≤ 1 := Bounded.tick.run_le h0
  obtain ⟨s1, c2, c3, h2, hrun, he2⟩ := _root_.Counted.run_bind_inv_explicit hrun
  obtain ⟨hc2, hs1inv, hs1ex, hs1mo⟩ : c2 + timerPot s1 t ≤ timerPot s t + 1120 ∧ Effect.Interface.PlacesLinkInv s1 ∧
      PlacesPollWorkExtra s1 ∧ SendOwnMono t s s1 := by
    split at h2
    · obtain ⟨hc, hi, hx, _, hm⟩ := places_timers_step hinv hex h2; exact ⟨hc, hi, hx, hm⟩
    · obtain ⟨hs1', hc⟩ := _root_.Counted.run_pure_value_ok h2; subst s1
      exact ⟨by omega, hinv, hex, SendOwnMono.refl t s⟩
  obtain ⟨hc3, hinv', hnd', htp', hmo'⟩ := places_expire_anycast_owed_step hs1inv hrun
  exact ⟨by omega, hinv', places_extra_of_nd_eq hs1ex hnd', hs1mo.trans hmo'⟩

private theorem places_request_header_step {s s' : PLink}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)} {c : Nat}
    (hinv : Effect.Interface.PlacesLinkInv s)
    (hrun : (fictionet_layer_link.Counted.Link.request_header
      Effect.Places.placesMem s).run = ok ((o, s'), c)) :
    c ≤ 360 ∧ Effect.Interface.PlacesLinkInv s' ∧ timerPot s' s.now = timerPot s s.now ∧
    SendOwnMono s.now s s' ∧ s'.nd = s.nd ∧
    (∀ own, o = some own → own.len.val ≤ 102 ∧
      ∃ w, Link.wanted Effect.Places.placesMem s' s'.now = ok w ∧ w.val < 8) := by
  have hbd := (places_request_header_work s).run_le hrun
  have hnat := (fictionet_layer_link.Counted.Link.request_header.erase
    Effect.Places.placesMem s (o, s')).mpr ⟨c, hrun⟩
  have hinv' := Effect.Interface.places_request_header_inv hinv hnat
  unfold Link.request_header at hnat
  split at hnat
  · obtain ⟨ho, hs'⟩ := Library.ok_pair_inj hnat; subst o; subst s'
    exact ⟨hbd, hinv, rfl, SendOwnMono.refl s.now s, rfl, fun _ h => by cases h⟩
  · obtain ⟨s1, hf, hnat⟩ := Library.bind_ok_inv hnat
    obtain ⟨cf, hcf⟩ := (fictionet_layer_link.Counted.Link.fail_due_arp.erase
      Effect.Places.placesMem s s.now s1).mp hf
    obtain ⟨_, _, hs1nd, htp1, _, hmo1⟩ := places_fail_due_arp_step hinv hcf
    obtain ⟨w, hw, hnat⟩ := Library.bind_ok_inv hnat
    obtain ⟨nlen, hnlen, hnat⟩ := Library.bind_ok_inv hnat
    rw [Effect.Interface.places_neighbours_len_eq] at hnlen; obtain rfl := Library.ok_inj hnlen
    split at hnat
    · obtain ⟨_, _, hnat⟩ := Library.bind_ok_inv hnat
      obtain ⟨_, _, hnat⟩ := Library.bind_ok_inv hnat
      obtain ⟨_, _, hnat⟩ := Library.bind_ok_inv hnat
      split at hnat <;>
        (obtain ⟨ho, hs'⟩ := Library.ok_pair_inj hnat; subst o; subst s';
         exact ⟨hbd, hinv', htp1,
           hmo1.trans ⟨rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩,
           hs1nd, fun _ h => by cases h⟩)
    · rename_i hne8
      obtain ⟨ho, hs'⟩ := Library.ok_pair_inj hnat; subst o; subst s'
      have hwlt : w.val < 8 := by
        have hle8 : w.val ≤ 8 := by
          unfold Link.wanted at hw
          obtain ⟨cnt, hcnt, hw⟩ := Library.bind_ok_inv hw
          rw [Effect.Interface.places_neighbours_len_eq] at hcnt; obtain rfl := Library.ok_inj hcnt
          split at hw
          · obtain rfl := Library.ok_inj hw; decide
          · have hwl : ∀ (k : Nat) (at_ : Usize), 8 - at_.val = k → at_.val ≤ 8 →
                Link.wanted_loop Effect.Places.placesMem s1.neighbours s.now 8#usize at_ = ok w → w.val ≤ 8 := by
              intro k; induction k with
              | zero =>
                intro at_ hk hle h
                rw [Link.wanted_loop.eq_1, ite_eq_right (by scalar_tac)] at h
                obtain rfl := Library.ok_inj h; decide
              | succ k ih =>
                intro at_ hk hle h
                rw [Link.wanted_loop.eq_1, ite_eq_left (by scalar_tac)] at h
                obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
                obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
                obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
                obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
                obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
                split at h
                · obtain rfl := Library.ok_inj h; omega
                · obtain ⟨at1, hat1, h⟩ := Library.bind_ok_inv h
                  have := Library.add_val hat1
                  exact ih at1 (by scalar_tac) (by scalar_tac) h
            exact hwl 8 0#usize (by decide) (by decide) hw
        have hnev : w.val ≠ 8 := fun h => hne8 (UScalar.eq_of_val_eq h)
        omega
      refine ⟨hbd, hinv', htp1, hmo1, hs1nd, fun own h => ?_⟩
      obtain rfl := Option.some.inj h
      exact ⟨by simp [MIN_FRAME], w, by rw [hmo1.now_eq]; exact hw, hwlt⟩

/-- Upper bound `dad ≤ s.nd.own_len` for `discovery::Link::ready_dad`. -/
theorem places_ready_dad_le {s : PLink} {t : U64} {dad : Usize}
    (hdad : discovery.Link.ready_dad Effect.Places.placesMem s t = ok dad) :
    dad.val ≤ s.nd.own_len.val := by
  unfold discovery.Link.ready_dad at hdad
  obtain ⟨tr, _, hdad⟩ := Library.bind_ok_inv hdad
  obtain ⟨rows, hrows, hdad⟩ := Library.bind_ok_inv hdad
  have hrl : rows.length = s.nd.own_len.val := by
    have hlen : s.nd.own_len.val ≤ 8 := (Work.Interface.places_owned_success_bounds s.nd rows hrows).1
    unfold nd.Nd.owned at hrows
    change (do
      let sl ← Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.own
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice nd.Own) sl
        { «end» := s.nd.own_len }) = ok rows at hrows
    rw [LinkLayerState.array_as_ref_eq, Std.bind_ok] at hrows
    simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index] at hrows
    have hbounds : s.nd.own_len.val ≤ s.nd.own.to_slice.length := by
      simp [Slice.length, Array.val_to_slice, s.nd.own.property]; exact hlen
    rw [ite_eq_left hbounds] at hrows
    obtain rfl := Library.ok_inj hrows
    simp [Slice.length, List.slice, Array.val_to_slice, s.nd.own.property, hlen]
  have hloop : ∀ (k : Nat) (at_ : Usize), rows.length - at_.val = k → at_.val ≤ rows.length →
      discovery.Link.ready_dad_loop t tr s.nd.retrans_ms rows at_ = ok dad → dad.val ≤ rows.length := by
    intro k; induction k with
    | zero =>
      intro at_ hk hle hr
      rw [discovery.Link.ready_dad_loop.eq_1, ite_eq_right (by scalar_tac)] at hr
      obtain rfl := Library.ok_inj hr; scalar_tac
    | succ k ih =>
      intro at_ hk hle hr
      rw [discovery.Link.ready_dad_loop.eq_1, ite_eq_left (by scalar_tac)] at hr
      obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
      split at hr
      · obtain rfl := Library.ok_inj hr; omega
      · obtain ⟨at1, hat1, hr⟩ := Library.bind_ok_inv hr
        have := Library.add_val hat1; exact ih at1 (by scalar_tac) (by scalar_tac) hr
  have := hloop rows.length 0#usize (by scalar_tac) (by scalar_tac) hdad
  omega

abbrev readyNsLoop (s : PLink) (t : U64) (count : Usize) (cache : Slice nd.Neighbour6) (pl : Usize) :=
  discovery.Link.ready_ns_loop Effect.Places.placesMem s.medium
    s.receive_limit s.device_mtu s.address s.addresses
    s.addresses_len s.ipv4_broadcasts s.broadcasts_capacity
    s.broadcasts_len s.neighbours s.neighbours_used
    s.neighbour_hint s.keep_ms s.unreachable_ms s.nd.own
    s.nd.own_len s.nd.cache s.nd.routers s.nd.base_reachable_ms
    s.nd.reachable_ms s.nd.retrans_ms s.nd.cur_hop_limit
    s.nd.link_mtu s.nd.dad_transmits s.nd.solicitations
    s.nd.solicit_at s.nd.random s.nd.nonces s.nd.generation
    s.nd.router_told s.nd.router_next s.nd.dests s.nd.enabled
    s.nd.enabled_at s.nd.rs_delay s.nd.last_rs s.nd.ns_unheld
    s.nd.dest_next s.owed s.owed_start s.owed_len s.owed_up
    s.owed_up_start s.owed_up_len s.upward_notices s.now
    s.due s.arp_due s.deferred s.last_deferral
    s.prior_deferral t count cache pl

private theorem ready_ns_congr_nd {a b : PLink} {t : U64} (hnd : a.nd = b.nd) :
    discovery.Link.ready_ns Effect.Places.placesMem a t =
    discovery.Link.ready_ns Effect.Places.placesMem b t := by
  have hbind : ∀ {α β : Type} {x y : Result α} {f g : α → Result β},
      x = y → (∀ v, f v = g v) → (do let v ← x; f v) = (do let v ← y; g v) := by
    rintro _ _ _ _ _ _ rfl h; congr 1; funext v; exact h v
  have hloop : ∀ (k : Nat) (pl : Usize) (cache : Slice nd.Neighbour6),
      8 - pl.val = k → pl.val ≤ 8 →
      readyNsLoop a t 8#usize cache pl = readyNsLoop b t 8#usize cache pl := by
    intro k; induction k with
    | zero =>
      intro pl cache hk hle
      unfold readyNsLoop
      rw [discovery.Link.ready_ns_loop.eq_1, discovery.Link.ready_ns_loop.eq_1,
        ite_eq_right (by scalar_tac), ite_eq_right (by scalar_tac)]
    | succ k ih =>
      intro pl cache hk hle
      unfold readyNsLoop
      rw [discovery.Link.ready_ns_loop.eq_1, discovery.Link.ready_ns_loop.eq_1,
        ite_eq_left (by scalar_tac), ite_eq_left (by scalar_tac)]
      refine hbind rfl fun n => hbind rfl fun br => hbind ?_ fun b1 => ?_
      · unfold discovery.Link.ns_ready; dsimp only; rw [hnd]
      · split
        · rfl
        · obtain ⟨pl1, hpl1, hpl1v⟩ := LinkStationSend.ok_of_spec
            (Usize.add_spec (x := pl) (y := 1#usize) (by scalar_tac))
          rw [hpl1, Std.bind_ok, Std.bind_ok]
          exact ih pl1 cache (by scalar_tac) (by scalar_tac)
  unfold discovery.Link.ready_ns
  simp only [Effect.Interface.places_cache_len_eq, Std.bind_ok]
  refine hbind (by rw [hnd]) fun src => ?_
  split
  · rfl
  · refine hbind (by rw [hnd]) fun cache => ?_
    exact hloop 8 0#usize cache (by decide) (by decide)

/-- Upper bound `ns ≤ 8` for `discovery::Link::ready_ns`. -/
theorem places_ready_ns_le {s : PLink} {t : U64} {ns : Usize}
    (hns : discovery.Link.ready_ns Effect.Places.placesMem s t = ok ns) :
    ns.val ≤ 8 := by
  unfold discovery.Link.ready_ns at hns
  obtain ⟨cl2, hcl2, hns⟩ := Library.bind_ok_inv hns
  rw [Effect.Interface.places_cache_len_eq] at hcl2; obtain rfl := Library.ok_inj hcl2
  obtain ⟨_, _, hns⟩ := Library.bind_ok_inv hns
  split at hns
  · obtain rfl := Library.ok_inj hns; decide
  · obtain ⟨cache, _, hns⟩ := Library.bind_ok_inv hns
    have hloop : ∀ (k : Nat) (pl : Usize), 8 - pl.val = k → pl.val ≤ 8 →
        readyNsLoop s t 8#usize cache pl = ok ns → ns.val ≤ 8 := by
      intro k; induction k with
      | zero =>
        intro pl hk hle hr
        unfold readyNsLoop at hr
        rw [discovery.Link.ready_ns_loop.eq_1, ite_eq_right (by scalar_tac)] at hr
        obtain rfl := Library.ok_inj hr; decide
      | succ k ih =>
        intro pl hk hle hr
        unfold readyNsLoop at hr
        rw [discovery.Link.ready_ns_loop.eq_1, ite_eq_left (by scalar_tac)] at hr
        obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
        obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
        obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
        split at hr
        · obtain rfl := Library.ok_inj hr; omega
        · obtain ⟨pl1, hpl1, hr⟩ := Library.bind_ok_inv hr
          have := Library.add_val hpl1; exact ih pl1 (by scalar_tac) (by scalar_tac) hr
    exact hloop 8 0#usize (by decide) (by decide) hns

private theorem places_nd_ready_len_cases {s : PLink} {t : U64} {len : Usize}
    (h : discovery.Link.nd_ready_len Effect.Places.placesMem s t = ok len) :
    (len = 0#usize ∧
      discovery.Link.ready_dad Effect.Places.placesMem s t = ok s.nd.own_len ∧
      discovery.Link.ready_ns Effect.Places.placesMem s t = ok 8#usize ∧
      discovery.Link.ready_rs Effect.Places.placesMem s t = ok false) ∨
    (len ≠ 0#usize ∧ len.val ≤ 102 ∧
      ((∃ d, discovery.Link.ready_dad Effect.Places.placesMem s t = ok d ∧ d < s.nd.own_len) ∨
       (∃ ns, discovery.Link.ready_ns Effect.Places.placesMem s t = ok ns ∧ ns < 8#usize) ∨
       discovery.Link.ready_rs Effect.Places.placesMem s t = ok true)) := by
  have hle := places_nd_ready_len_le h
  unfold discovery.Link.nd_ready_len at h
  obtain ⟨dad, hdad, h⟩ := Library.bind_ok_inv h
  by_cases hd : dad < s.nd.own_len
  · rw [ite_eq_left hd] at h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    have h14 : HEADER.val = 14 := by unfold HEADER; decide
    have hnv := Library.add_val h
    have hne0 : len ≠ 0#usize := fun hz => by subst hz; scalar_tac
    exact Or.inr ⟨hne0, hle, Or.inl ⟨dad, hdad, hd⟩⟩
  · rw [ite_eq_right hd] at h
    have hdeq : dad = s.nd.own_len := UScalar.eq_of_val_eq (by have := places_ready_dad_le hdad; scalar_tac)
    obtain ⟨ns, hns, h⟩ := Library.bind_ok_inv h
    obtain ⟨cl, hcl, h⟩ := Library.bind_ok_inv h
    rw [Effect.Interface.places_cache_len_eq] at hcl; obtain rfl := Library.ok_inj hcl
    by_cases hnslt : ns < 8#usize
    · rw [ite_eq_left hnslt] at h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      have h4 := Library.add_val h
      have hne0 : len ≠ 0#usize := fun hz => by subst hz; scalar_tac
      exact Or.inr ⟨hne0, hle, Or.inr (Or.inl ⟨ns, hns, hnslt⟩)⟩
    · rw [ite_eq_right hnslt] at h
      have hnseq : ns = 8#usize := UScalar.eq_of_val_eq (by have := places_ready_ns_le hns; scalar_tac)
      obtain ⟨brs, hbrs, h⟩ := Library.bind_ok_inv h
      cases brs with
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, hi4, h⟩ := Library.bind_ok_inv h
        have h4 := Library.add_val hi4; have h5 := Library.add_val h
        have hne0 : len ≠ 0#usize := fun hz => by subst hz; scalar_tac
        exact Or.inr ⟨hne0, hle, Or.inr (Or.inr hbrs)⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain rfl := Library.ok_inj h
        exact Or.inl ⟨rfl, hdeq ▸ hdad, hnseq ▸ hns, hbrs⟩

/-- Amortized work, invariant, and frame-kind step for `Link::prepare` at fixed clock `ms`. -/
theorem places_prepare_step {s l : PLink} {ms : U64}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)} {c : Nat}
    (hinv : Effect.Interface.PlacesLinkInv s) (hex : PlacesPollWorkExtra s)
    (hrun : (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      Effect.Places.placesMem s ms).run = ok ((o, l), c)) :
    let t := LinkEffect.advancedNow s.now ms
    l.now = t ∧ Effect.Interface.PlacesLinkInv l ∧ PlacesPollWorkExtra l ∧
    SendOwnMono t (LinkEffect.advancedLink s ms) l ∧
    match o with
    | none => c ≤ sendOwnPot t s + 2000
    | some own => own.len.val ≤ 102 ∧
      ((l.owed_len ≠ 0#usize ∧ c + sendOwnPot t l ≤ sendOwnPot t s + 2580) ∨
       (l.owed_len = 0#usize ∧ c + sendOwnPot t l ≤ sendOwnPot t s + 1320 ∧
         ((∃ d, discovery.Link.ready_dad Effect.Places.placesMem l t = ok d ∧ d < l.nd.own_len) ∨
          (∃ ns, discovery.Link.ready_ns Effect.Places.placesMem l t = ok ns ∧ ns < 8#usize) ∨
          discovery.Link.ready_rs Effect.Places.placesMem l t = ok true)) ∨
       (l.owed_len = 0#usize ∧ c + sendOwnPot t l ≤ sendOwnPot t s + 1520 ∧
         ∃ w, Link.wanted Effect.Places.placesMem l t = ok w ∧ w.val < 8) ∨
       (l.owed_len = 0#usize ∧ c + sendOwnPot t l ≤ sendOwnPot t s + 1950 ∧
         (discovery.Link.ready_dad Effect.Places.placesMem l t = ok l.nd.own_len ∧
          discovery.Link.ready_ns Effect.Places.placesMem l t = ok 8#usize ∧
          discovery.Link.ready_rs Effect.Places.placesMem l t = ok false) ∧
         ∃ w, Link.wanted Effect.Places.placesMem l t = ok w ∧ w.val < 8)) := by
  have hadvC : fictionet_layer_link.Counted.Link.advance.cost ≤ 8 := by cost_norm; omega
  have hdefC : fictionet_layer_link.Counted.Link.deferred_now.cost ≤ 6 := by cost_norm; omega
  have holC : fictionet_layer_link.Counted.Link.owed_len_of.cost ≤ 8 := by cost_norm; omega
  have hdueC : Work.Interface.placesDueCost ≤ 265 := by unfold Work.Interface.placesDueCost; cost_norm; omega
  dsimp only
  unfold fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare at hrun
  obtain ⟨_, c0, c1, h0, hrun, he0⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc0 : c0 ≤ 1 := Bounded.tick.run_le h0
  obtain ⟨s1, c2, c3, h2, hrun, he2⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc2 := ((fictionet_layer_link.Counted.Link.advance.bounded _ _ _).mono hadvC).run_le h2
  have hs1eq : s1 = LinkEffect.advancedLink s ms := by
    have hn := (fictionet_layer_link.Counted.Link.advance.erase Effect.Places.placesMem s ms s1).mpr ⟨c2, h2⟩
    rw [LinkEffect.advance_eq] at hn; exact (Library.ok_inj hn).symm
  have hs1inv : Effect.Interface.PlacesLinkInv s1 := by rw [hs1eq]; exact places_advancedLink_inv hinv
  have hs1ex : PlacesPollWorkExtra s1 := places_extra_of_nd_eq hex (by rw [hs1eq]; rfl)
  have ht1 : s1.now = LinkEffect.advancedNow s.now ms := by rw [hs1eq]; rfl
  have hpot1 : sendOwnPot (LinkEffect.advancedNow s.now ms) s1 =
      sendOwnPot (LinkEffect.advancedNow s.now ms) s := by rw [hs1eq]; rfl
  obtain ⟨s2, c4, c5, h4, hrun, he4⟩ := _root_.Counted.run_bind_inv_explicit hrun
  obtain ⟨hc4, hs2inv, hs2ex, hs2mo⟩ :
      c4 + timerPot s2 (LinkEffect.advancedNow s.now ms) ≤
      timerPot s1 (LinkEffect.advancedNow s.now ms) + 1120 ∧
      Effect.Interface.PlacesLinkInv s2 ∧ PlacesPollWorkExtra s2 ∧
      SendOwnMono (LinkEffect.advancedNow s.now ms) s1 s2 := by
    split at h4
    · rw [ht1] at h4; obtain ⟨hc, hi, hx, _, hm⟩ := places_timers_step hs1inv hs1ex h4; exact ⟨hc, hi, hx, hm⟩
    · obtain ⟨hs2', hc⟩ := _root_.Counted.run_pure_value_ok h4; subst s2
      exact ⟨by omega, hs1inv, hs1ex, SendOwnMono.refl _ _⟩
  have hpot2 := sendOwnPot_mono_of_sendOwnMono hs2mo
  obtain ⟨s3, c6, c7, h6, hrun, he6⟩ := _root_.Counted.run_bind_inv_explicit hrun
  obtain ⟨hs3inv, hs3ex, hs3mo, hs3z, hs3nz⟩ :
      Effect.Interface.PlacesLinkInv s3 ∧ PlacesPollWorkExtra s3 ∧
      SendOwnMono (LinkEffect.advancedNow s.now ms) s2 s3 ∧
      (s3.owed_len = 0#usize → c6 + sendOwnPot (LinkEffect.advancedNow s.now ms) s3 ≤
        sendOwnPot (LinkEffect.advancedNow s.now ms) s2) ∧
      (s3.owed_len ≠ 0#usize → c6 + timerPot s3 (LinkEffect.advancedNow s.now ms) ≤
        timerPot s2 (LinkEffect.advancedNow s.now ms) + 1410) := by
    by_cases ho2 : s2.owed_len > 0#usize
    · rw [ite_eq_left ho2, ht1] at h6
      obtain ⟨hc6, hi3, hx3, hm3⟩ := places_prune_owed_step hs2inv hs2ex h6
      refine ⟨hi3, hx3, hm3, fun hz3 => ?_, fun _ => hc6⟩
      have hdrop : s3.owed_len.val + 1 ≤ s2.owed_len.val := by rw [hz3]; scalar_tac
      have : sendOwnPot (LinkEffect.advancedNow s.now ms) s3 + 5400 +
          timerPot s2 (LinkEffect.advancedNow s.now ms) ≤
          sendOwnPot (LinkEffect.advancedNow s.now ms) s2 +
          timerPot s3 (LinkEffect.advancedNow s.now ms) := by
        have := hm3.dad_le; have := hm3.ns_le; have := hm3.rs_le; have := hm3.arp_le
        unfold sendOwnPot; omega
      omega
    · rw [ite_eq_right ho2] at h6
      obtain ⟨hs3', hc6⟩ := _root_.Counted.run_pure_value_ok h6; subst s3
      exact ⟨hs2inv, hs2ex, SendOwnMono.refl _ _, fun _ => by omega, fun _ => by omega⟩
  have hmo13 : SendOwnMono (LinkEffect.advancedNow s.now ms) (LinkEffect.advancedLink s ms) s3 := by
    rw [← hs1eq]; exact hs2mo.trans hs3mo
  have ht3 : s3.now = LinkEffect.advancedNow s.now ms :=
    hs3mo.now_eq.trans (hs2mo.now_eq.trans ht1)
  by_cases hz3 : s3.owed_len = 0#usize
  · rw [ite_eq_left hz3] at hrun
    have hbase : c0 + c2 + c4 + c6 + sendOwnPot (LinkEffect.advancedNow s.now ms) s3 ≤
        sendOwnPot (LinkEffect.advancedNow s.now ms) s + 1129 := by
      have := hs3z hz3; omega
    by_cases hdue3 : s1.now >= s3.due
    · rw [ite_eq_left hdue3] at hrun
      obtain ⟨len, d0, d1, hd0, hrun, hde0⟩ := _root_.Counted.run_bind_inv_explicit hrun
      have hd0' := (places_nd_ready_len_work s3 s1.now).run_le hd0
      have hlenNat := (fictionet_layer_link.Counted.discovery.Link.nd_ready_len.erase
        Effect.Places.placesMem s3 s1.now len).mpr ⟨d0, hd0⟩
      rw [ht1] at hlenNat
      by_cases hlenPos : len > 0#usize
      · rw [ite_eq_left hlenPos] at hrun
        obtain ⟨b, d2, d3, hd2, hrun, hde2⟩ := _root_.Counted.run_bind_inv_explicit hrun
        have hd2' := ((fictionet_layer_link.Counted.Link.deferred_now.bounded _ _).mono hdefC).run_le hd2
        cases b with
        | true =>
          simp only [↓reduceIte] at hrun
          obtain ⟨heq, hd3'⟩ := _root_.Counted.run_pure_value_ok hrun
          obtain ⟨ho, hl⟩ := Prod.mk.inj heq; subst o; subst l
          exact ⟨ht3, hs3inv, hs3ex, hmo13, by omega⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hrun
          obtain ⟨heq, hd3'⟩ := _root_.Counted.run_pure_value_ok hrun
          obtain ⟨ho, hl⟩ := Prod.mk.inj heq; subst o; subst l
          rcases places_nd_ready_len_cases hlenNat with ⟨hz, _⟩ | ⟨_, hle102, hnd⟩
          · exact absurd hz (by scalar_tac)
          · exact ⟨ht3, hs3inv, hs3ex, hmo13, hle102, Or.inr (Or.inl ⟨hz3, by omega, hnd⟩)⟩
      · rw [ite_eq_right hlenPos] at hrun
        have hlen0 : len = 0#usize := UScalar.eq_of_val_eq (by scalar_tac)
        rcases places_nd_ready_len_cases hlenNat with ⟨_, hnd0⟩ | ⟨hne0, _⟩
        · obtain ⟨ndue, d2, d3, hd2, hrun, hde2⟩ := _root_.Counted.run_bind_inv_explicit hrun
          have hd2' := ((Work.Interface.places_next_due_work s3).mono hdueC).run_le hd2
          let s3d : PLink := { s3 with due := ndue }
          have hmoDue : SendOwnMono (LinkEffect.advancedNow s.now ms) s3 s3d :=
            ⟨rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
          split at hrun
          · obtain ⟨heq, hd3'⟩ := _root_.Counted.run_pure_value_ok hrun
            obtain ⟨ho, hl⟩ := Prod.mk.inj heq; subst o; subst l
            exact ⟨ht3, { hs3inv with device_mtu_min := hs3inv.device_mtu_min },
              places_extra_of_nd_eq hs3ex rfl, hmo13.trans hmoDue, by omega⟩
          · obtain ⟨b, d4, d5, hd4, hrun, hde4⟩ := _root_.Counted.run_bind_inv_explicit hrun
            have hd4' := ((fictionet_layer_link.Counted.Link.deferred_now.bounded _ _).mono hdefC).run_le hd4
            cases b with
            | true =>
              simp only [↓reduceIte] at hrun
              obtain ⟨heq, hd5'⟩ := _root_.Counted.run_pure_value_ok hrun
              obtain ⟨ho, hl⟩ := Prod.mk.inj heq; subst o; subst l
              exact ⟨ht3, { hs3inv with device_mtu_min := hs3inv.device_mtu_min },
                places_extra_of_nd_eq hs3ex rfl, hmo13.trans hmoDue, by omega⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hrun
              have hinvDue : Effect.Interface.PlacesLinkInv s3d :=
                { hs3inv with device_mtu_min := hs3inv.device_mtu_min }
              obtain ⟨hd5', hinv', htp', hmo', hnd', hown'⟩ :=
                places_request_header_step (s := s3d) hinvDue hrun
              have ht3d : s3d.now = LinkEffect.advancedNow s.now ms := ht3
              rw [ht3d] at htp' hmo'
              have hnd'' : l.nd = s3.nd := hnd'
              have hex' : PlacesPollWorkExtra l := places_extra_of_nd_eq hs3ex hnd''
              have hnow' : l.now = LinkEffect.advancedNow s.now ms := hmo'.now_eq.trans ht3d
              have hpm' := sendOwnPot_mono_of_sendOwnMono hmo'
              have hspDue : sendOwnPot (LinkEffect.advancedNow s.now ms) s3d =
                  sendOwnPot (LinkEffect.advancedNow s.now ms) s3 := rfl
              cases o with
              | none => exact ⟨hnow', hinv', hex', hmo13.trans (hmoDue.trans hmo'), by omega⟩
              | some own =>
                obtain ⟨hle102, w, hw, hwlt⟩ := hown' own rfl
                have hz' : l.owed_len = 0#usize := UScalar.eq_of_val_eq (by
                  have := hmo'.owed_le; rw [hz3] at this; scalar_tac)
                have hnd0' : discovery.Link.ready_dad Effect.Places.placesMem l (LinkEffect.advancedNow s.now ms) = ok l.nd.own_len ∧
                    discovery.Link.ready_ns Effect.Places.placesMem l (LinkEffect.advancedNow s.now ms) = ok 8#usize ∧
                    discovery.Link.ready_rs Effect.Places.placesMem l (LinkEffect.advancedNow s.now ms) = ok false := by
                  refine ⟨?_, ?_, ?_⟩
                  · unfold discovery.Link.ready_dad; rw [hnd'']; exact hnd0.1
                  · rw [ready_ns_congr_nd hnd'']; exact hnd0.2.1
                  · unfold discovery.Link.ready_rs; rw [hnd'']; exact hnd0.2.2
                rw [hnow'] at hw
                exact ⟨hnow', hinv', hex', hmo13.trans (hmoDue.trans hmo'), hle102,
                  Or.inr (Or.inr (Or.inr ⟨hz', by omega, hnd0', w, hw, hwlt⟩))⟩
        · exact absurd hlen0 hne0
    · rw [ite_eq_right hdue3] at hrun
      split at hrun
      · obtain ⟨heq, hc7⟩ := _root_.Counted.run_pure_value_ok hrun
        obtain ⟨ho, hl⟩ := Prod.mk.inj heq; subst o; subst l
        exact ⟨ht3, hs3inv, hs3ex, hmo13, by omega⟩
      · obtain ⟨b, d0, d1, hd0, hrun, hde0⟩ := _root_.Counted.run_bind_inv_explicit hrun
        have hd0' := ((fictionet_layer_link.Counted.Link.deferred_now.bounded _ _).mono hdefC).run_le hd0
        cases b with
        | true =>
          simp only [↓reduceIte] at hrun
          obtain ⟨heq, hd1'⟩ := _root_.Counted.run_pure_value_ok hrun
          obtain ⟨ho, hl⟩ := Prod.mk.inj heq; subst o; subst l
          exact ⟨ht3, hs3inv, hs3ex, hmo13, by omega⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hrun
          obtain ⟨hd1', hinv', htp', hmo', hnd', hown'⟩ := places_request_header_step hs3inv hrun
          rw [ht3] at htp' hmo'
          have hex' : PlacesPollWorkExtra l := places_extra_of_nd_eq hs3ex hnd'
          have hnow' : l.now = LinkEffect.advancedNow s.now ms := hmo'.now_eq.trans ht3
          have hpm' := sendOwnPot_mono_of_sendOwnMono hmo'
          cases o with
          | none => exact ⟨hnow', hinv', hex', hmo13.trans hmo', by omega⟩
          | some own =>
            obtain ⟨hle102, w, hw, hwlt⟩ := hown' own rfl
            have hz' : l.owed_len = 0#usize := UScalar.eq_of_val_eq (by
              have := hmo'.owed_le; rw [hz3] at this; scalar_tac)
            rw [hnow'] at hw
            exact ⟨hnow', hinv', hex', hmo13.trans hmo', hle102,
              Or.inr (Or.inr (Or.inl ⟨hz', by omega, w, hw, hwlt⟩))⟩
  · rw [ite_eq_right hz3] at hrun
    have hc6 := hs3nz hz3
    have hpm3 := sendOwnPot_mono_of_sendOwnMono hs3mo
    obtain ⟨b, d0, d1, hd0, hrun, hde0⟩ := _root_.Counted.run_bind_inv_explicit hrun
    have hd0' := ((fictionet_layer_link.Counted.Link.deferred_now.bounded _ _).mono hdefC).run_le hd0
    cases b with
    | true =>
      simp only [↓reduceIte] at hrun
      obtain ⟨heq, hd1'⟩ := _root_.Counted.run_pure_value_ok hrun
      obtain ⟨ho, hl⟩ := Prod.mk.inj heq; subst o; subst l
      have howGe : 1 ≤ s3.owed_len.val := by
        have : s3.owed_len.val ≠ 0 := fun h => hz3 (UScalar.eq_of_val_eq h); omega
      have hpotGe : 5400 ≤ sendOwnPot (LinkEffect.advancedNow s.now ms) s3 := by
        unfold sendOwnPot; omega
      exact ⟨ht3, hs3inv, hs3ex, hmo13, by omega⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hrun
      obtain ⟨_, d2, d3, hd2, hrun, hde2⟩ := _root_.Counted.run_bind_inv_explicit hrun
      have hd2' : d2 ≤ 1 := (Bounded.storage _).run_le hd2
      obtain ⟨ow, d4, d5, hd4, hrun, hde4⟩ := _root_.Counted.run_bind_inv_explicit hrun
      have hd4' : d4 = 0 := by have := (Bounded.lift _).run_le hd4; omega
      obtain ⟨len, d6, d7, hd6, hrun, hde6⟩ := _root_.Counted.run_bind_inv_explicit hrun
      have hd6' := ((fictionet_layer_link.Counted.Link.owed_len_of.bounded _ _).mono holC).run_le hd6
      obtain ⟨heq, hd7'⟩ := _root_.Counted.run_pure_value_ok hrun
      obtain ⟨ho, hl⟩ := Prod.mk.inj heq; subst o; subst l
      have hle102 := places_owed_len_of_le
        ((fictionet_layer_link.Counted.Link.owed_len_of.erase Effect.Places.placesMem ow len).mpr ⟨d6, hd6⟩)
      exact ⟨ht3, hs3inv, hs3ex, hmo13, hle102, Or.inl ⟨hz3, by omega⟩⟩

end RouterProofs.Top
