import RouterProofs.Effect.Interface.PlacesAsks
import RouterProofs.Top.BridgePlacesTimersWork
import RouterProofs.Top.BridgePlacesNdReady
import FictionetLayerLinkCounted.discovery_Link_prune_owed
import FictionetLayerLinkCounted.Link_Insts_Fictionet_coreLayerLayerFrameU32DeviceSendRefusal_prepare

/-! # Router `RouterLink` `Link::prepare` amortized work step

Defines `sendOwnPot` (`≤ 185520`) and proves amortized step, invariant,
header-length (`≤ 102`), and frame-kind theorems for `expire_anycast_owed`,
`prune_owed`, `request_header`, and `Link::prepare` on `RouterLink`. -/

open Aeneas Aeneas.Std Result _root_.Counted fictionet_router fictionet_layer_link

open RouterProofs.Effect.Places (PLink)

set_option autoImplicit false

namespace RouterProofs.Top

/-- Weighted send-own potential at fixed effective time `t` (`≤ 185520`). -/
noncomputable def sendOwnPot (t : U64) (l : PLink) : Nat :=
  6490 * l.owed_len.val +
  5640 * (dadReadyCount l t + nsPendingCount l t + rsReadyCount l t) +
  3950 * arpWantedCount l t +
  timerPot l t

theorem sendOwnPot_le (t : U64) (l : PLink) (hinv : Effect.Interface.PlacesLinkInv l) :
    sendOwnPot t l ≤ 185520 := by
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
    c ≤ 424 ∧ Effect.Interface.PlacesLinkInv s' ∧ timerPot s' s.now = timerPot s s.now ∧
    SendOwnMono s.now s s' ∧ s'.nd = s.nd ∧
    (∀ own, o = some own → own.len.val ≤ 102 ∧ s'.arp_due ≤ s.now ∧
      Link.wanted Effect.Places.placesMem s' s.now ≠ ok 8#usize) := by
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
      refine ⟨hbd, hinv', htp1, hmo1, hs1nd, fun own h => ?_⟩
      obtain rfl := Option.some.inj h
      refine ⟨by simp [MIN_FRAME], ?_, fun none_ => hne8 (Library.ok_inj (hw.symm.trans none_))⟩
      rw [LinkEffect.fail_due_arp_frame _ hf]
      scalar_tac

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

/-- No frame of Neighbor Discovery is ready at `t`. -/
def NoNd (t : U64) (l : PLink) : Prop :=
  discovery.Link.ready_dad Effect.Places.placesMem l t = ok l.nd.own_len ∧
    discovery.Link.ready_ns Effect.Places.placesMem l t = ok 8#usize ∧
    discovery.Link.ready_rs Effect.Places.placesMem l t = ok false

private theorem noNd_congr {t : U64} {a b : PLink} (same : a.nd = b.nd) : NoNd t a ↔ NoNd t b := by
  have ns : discovery.Link.ready_ns Effect.Places.placesMem a t = ok 8#usize ↔
      discovery.Link.ready_ns Effect.Places.placesMem b t = ok 8#usize :=
    ⟨Effect.Interface.places_ready_ns_same same.symm, Effect.Interface.places_ready_ns_same same⟩
  unfold NoNd discovery.Link.ready_dad discovery.Link.ready_rs
  rw [ns, same]

/-- A frame of Neighbor Discovery goes at `t`. -/
def OwnNd (t : U64) (l : PLink) : Prop := l.due ≤ t ∧ ¬ NoNd t l

/-- An ARP request is due at `t`. -/
def OwnArp (t : U64) (l : PLink) : Prop :=
  l.arp_due ≤ t ∧ Link.wanted Effect.Places.placesMem l t ≠ ok 8#usize

/-- The link has a frame of its own to send at `t`. -/
def OwnReady (t : U64) (l : PLink) : Prop := OwnNd t l ∨ OwnArp t l ∨ l.owed_len ≠ 0#usize

private theorem places_nd_ready_len_cases {s : PLink} {t : U64} {len : Usize}
    (h : discovery.Link.nd_ready_len Effect.Places.placesMem s t = ok len) :
    (len = 0#usize ∧ NoNd t s) ∨ (len ≠ 0#usize ∧ len.val ≤ 102 ∧ ¬ NoNd t s) := by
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
    exact Or.inr ⟨hne0, hle, fun none_ => by rw [Library.ok_inj (hdad.symm.trans none_.1)] at hd; scalar_tac⟩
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
      exact Or.inr ⟨hne0, hle, fun none_ => by rw [Library.ok_inj (hns.symm.trans none_.2.1)] at hnslt; scalar_tac⟩
    · rw [ite_eq_right hnslt] at h
      have hnseq : ns = 8#usize := UScalar.eq_of_val_eq (by have := Effect.Interface.places_ready_ns_le hns; scalar_tac)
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
        exact Or.inr ⟨hne0, hle, fun none_ => by cases Library.ok_inj (hbrs.symm.trans none_.2.2)⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain rfl := Library.ok_inj h
        exact Or.inl ⟨rfl, hdeq ▸ hdad, hnseq ▸ hns, hbrs⟩

private theorem places_ask_arp_step {s l : PLink}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)} {c : Nat}
    (hinv : Effect.Interface.PlacesLinkInv s)
    (hrun : (if s.now < s.arp_due then _root_.Counted.C.pure (none, s) else counted_do
      let b ← fictionet_layer_link.Counted.Link.deferred_now Effect.Places.placesMem s
      if b then _root_.Counted.C.pure (none, s)
      else fictionet_layer_link.Counted.Link.request_header Effect.Places.placesMem s).run = ok ((o, l), c)) :
    c ≤ 430 ∧ Effect.Interface.PlacesLinkInv l ∧ timerPot l s.now = timerPot s s.now ∧ SendOwnMono s.now s l ∧
    l.nd = s.nd ∧ l.due = s.due ∧ (∀ own, o = some own → own.len.val ≤ 102 ∧ OwnArp s.now l) := by
  have hdefC : fictionet_layer_link.Counted.Link.deferred_now.cost ≤ 6 := by cost_norm; omega
  have quiet : ∀ {c'}, (_root_.Counted.C.pure (none, s)).run = ok ((o, l), c') → c' = 0 ∧
      Effect.Interface.PlacesLinkInv l ∧ timerPot l s.now = timerPot s s.now ∧ SendOwnMono s.now s l ∧
      l.nd = s.nd ∧ l.due = s.due ∧ (∀ own, o = some own → own.len.val ≤ 102 ∧ OwnArp s.now l) := by
    intro c' run
    obtain ⟨heq, hc⟩ := _root_.Counted.run_pure_value_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ⟨hc, hinv, rfl, SendOwnMono.refl _ _, rfl, rfl, fun _ h => nomatch h⟩
  split at hrun
  · exact (quiet hrun).imp_left fun h => by omega
  · obtain ⟨b, d0, d1, hd0, hrun, rfl⟩ := _root_.Counted.run_bind_inv_explicit hrun
    have hd0' := ((fictionet_layer_link.Counted.Link.deferred_now.bounded _ _).mono hdefC).run_le hd0
    cases b with
    | true => exact (quiet hrun).imp_left fun h => by omega
    | false =>
      obtain ⟨hd1, hinv', htp, hmo, hnd, hown⟩ := places_request_header_step hinv hrun
      have hnat := (fictionet_layer_link.Counted.Link.request_header.erase
        Effect.Places.placesMem s (o, l)).mpr ⟨d1, hrun⟩
      have hdue : l.due = s.due := by rw [LinkEffect.request_header_frame _ hnat]
      exact ⟨by omega, hinv', htp, hmo, hnd, hdue, hown⟩

/-- Work, invariant, and frame kind of `Link::prepare_ask`. When a frame of Neighbor Discovery goes, it looks no further. -/
private theorem places_prepare_ask_step {s l : PLink}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)} {c : Nat}
    (hinv : Effect.Interface.PlacesLinkInv s)
    (hrun : (fictionet_layer_link.Counted.Link.prepare_ask Effect.Places.placesMem s).run = ok ((o, l), c)) :
    c ≤ 836 ∧ (OwnNd s.now l → c ≤ 147) ∧ Effect.Interface.PlacesLinkInv l ∧ timerPot l s.now = timerPot s s.now ∧
    SendOwnMono s.now s l ∧ l.nd = s.nd ∧
    (∀ own, o = some own → own.len.val ≤ 102 ∧ OwnReady s.now l) := by
  have hdefC : fictionet_layer_link.Counted.Link.deferred_now.cost ≤ 6 := by cost_norm; omega
  have hdueC : Work.Interface.placesDueCost ≤ 265 := by unfold Work.Interface.placesDueCost; cost_norm; omega
  unfold fictionet_layer_link.Counted.Link.prepare_ask at hrun
  obtain ⟨_, c0, c1, h0, hrun, he0⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc0 : c0 ≤ 1 := Bounded.tick.run_le h0
  by_cases hdue : s.now >= s.due
  · rw [ite_eq_left hdue] at hrun
    obtain ⟨len, d0, d1, hd0, hrun, hde0⟩ := _root_.Counted.run_bind_inv_explicit hrun
    have hd0' := (places_nd_ready_len_work s s.now).run_le hd0
    have hlen := places_nd_ready_len_cases ((fictionet_layer_link.Counted.discovery.Link.nd_ready_len.erase
      Effect.Places.placesMem s s.now len).mpr ⟨d0, hd0⟩)
    by_cases hpos : len > 0#usize
    · rw [ite_eq_left hpos] at hrun
      obtain ⟨_, hle, hnd⟩ := hlen.resolve_left fun h => by scalar_tac
      obtain ⟨b, d2, d3, hd2, hrun, hde2⟩ := _root_.Counted.run_bind_inv_explicit hrun
      have hd2' := ((fictionet_layer_link.Counted.Link.deferred_now.bounded _ _).mono hdefC).run_le hd2
      cases b <;>
        (obtain ⟨heq, hd3⟩ := _root_.Counted.run_pure_value_ok hrun
         obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
         refine ⟨by omega, fun _ => by omega, hinv, rfl, SendOwnMono.refl _ _, rfl, fun own h => ?_⟩
         cases h
         try exact ⟨hle, .inl ⟨hdue, hnd⟩⟩)
    · rw [ite_eq_right hpos] at hrun
      obtain ⟨_, hnd⟩ := hlen.resolve_right fun h => h.1 (UScalar.eq_of_val_eq (by scalar_tac))
      obtain ⟨ndue, d2, d3, hd2, hrun, hde2⟩ := _root_.Counted.run_bind_inv_explicit hrun
      have hd2' := ((Work.Interface.places_next_due_work s).mono hdueC).run_le hd2
      obtain ⟨hd3, hinv', htp, hmo, hnd', -, hown⟩ := places_ask_arp_step (s := { s with due := ndue })
        { hinv with device_mtu_min := hinv.device_mtu_min } hrun
      exact ⟨by omega, fun own => absurd ((noNd_congr (show l.nd = s.nd from hnd')).mpr hnd) own.2, hinv', htp,
        ⟨hmo.now_eq, hmo.retrans_eq, hmo.reachable_eq, hmo.owed_le, hmo.dad_le, hmo.ns_le, hmo.rs_le, hmo.arp_le⟩, hnd',
        fun own h => (hown own h).imp_right (.inr ∘ .inl)⟩
  · rw [ite_eq_right hdue] at hrun
    obtain ⟨hd, hinv', htp, hmo, hnd', hdue', hown⟩ := places_ask_arp_step hinv hrun
    exact ⟨by omega, fun own => absurd (hdue' ▸ own.1) hdue, hinv', htp, hmo, hnd',
      fun own h => (hown own h).imp_right (.inr ∘ .inl)⟩

/-- Amortized work, invariant, and frame-kind step for `Link::prepare` at fixed clock `ms`. -/
theorem places_prepare_step {s l : PLink} {ms : U64}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)} {c : Nat}
    (hinv : Effect.Interface.PlacesLinkInv s) (hex : PlacesPollWorkExtra s)
    (hrun : (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      Effect.Places.placesMem s ms).run = ok ((o, l), c)) :
    let t := LinkEffect.advancedNow s.now ms
    l.now = t ∧ Effect.Interface.PlacesLinkInv l ∧ PlacesPollWorkExtra l ∧
    c + sendOwnPot t l ≤ sendOwnPot t s + 3404 ∧
    (OwnNd t l → c + sendOwnPot t l ≤ sendOwnPot t s + 2710) ∧
    ∀ own, o = some own → own.len.val ≤ 102 ∧ OwnReady t l := by
  have hadvC : fictionet_layer_link.Counted.Link.advance.cost ≤ 8 := by cost_norm; omega
  have hdefC : fictionet_layer_link.Counted.Link.deferred_now.cost ≤ 6 := by cost_norm; omega
  have holC : fictionet_layer_link.Counted.Link.owed_len_of.cost ≤ 8 := by cost_norm; omega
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
  obtain ⟨hc6, hs3inv, hs3ex, hs3mo⟩ :
      c6 + timerPot s3 (LinkEffect.advancedNow s.now ms) ≤
      timerPot s2 (LinkEffect.advancedNow s.now ms) + 1410 ∧
      Effect.Interface.PlacesLinkInv s3 ∧ PlacesPollWorkExtra s3 ∧
      SendOwnMono (LinkEffect.advancedNow s.now ms) s2 s3 := by
    split at h6
    · rw [ht1] at h6; exact places_prune_owed_step hs2inv hs2ex h6
    · obtain ⟨hs3', hc6⟩ := _root_.Counted.run_pure_value_ok h6; subst s3
      exact ⟨by omega, hs2inv, hs2ex, SendOwnMono.refl _ _⟩
  have hpot3 := sendOwnPot_mono_of_sendOwnMono hs3mo
  have ht3 : s3.now = LinkEffect.advancedNow s.now ms := hs3mo.now_eq.trans (hs2mo.now_eq.trans ht1)
  obtain ⟨⟨asks, s4⟩, c8, c9, h8, hrun, he8⟩ := _root_.Counted.run_bind_inv_explicit hrun
  obtain ⟨hc8, hc8nd, hs4inv, htp, hmo, hnd, hown⟩ := places_prepare_ask_step hs3inv h8
  have hs4ex := places_extra_of_nd_eq hs3ex hnd
  have hpot4 := sendOwnPot_mono_of_sendOwnMono hmo
  have ht4 := hmo.now_eq.trans ht3
  rw [ht3] at hc8nd htp hpot4 hown
  have hasks : ∀ {c'}, (_root_.Counted.C.pure (asks, s4)).run = ok ((o, l), c') → c' = 0 ∧ o = asks ∧ l = s4 := by
    intro c' run
    obtain ⟨heq, hc⟩ := _root_.Counted.run_pure_value_ok run
    exact ⟨hc, Prod.mk.inj heq⟩
  dsimp only at hrun
  split at hrun
  · obtain ⟨hc9, rfl, rfl⟩ := hasks hrun
    exact ⟨ht4, hs4inv, hs4ex, by omega, fun nd => by have := hc8nd nd; omega, hown⟩
  · split at hrun
    · obtain ⟨hc9, rfl, rfl⟩ := hasks hrun
      exact ⟨ht4, hs4inv, hs4ex, by omega, fun nd => by have := hc8nd nd; omega, hown⟩
    · next howed =>
      obtain ⟨b, d0, d1, hd0, hrun, hde0⟩ := _root_.Counted.run_bind_inv_explicit hrun
      have hd0' := ((fictionet_layer_link.Counted.Link.deferred_now.bounded _ _).mono hdefC).run_le hd0
      cases b with
      | true =>
        obtain ⟨hc9, rfl, rfl⟩ := hasks hrun
        exact ⟨ht4, hs4inv, hs4ex, by omega, fun nd => by have := hc8nd nd; omega, hown⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hrun
        obtain ⟨_, d2, d3, hd2, hrun, hde2⟩ := _root_.Counted.run_bind_inv_explicit hrun
        have hd2' : d2 ≤ 1 := (Bounded.storage _).run_le hd2
        obtain ⟨ow, d4, d5, hd4, hrun, hde4⟩ := _root_.Counted.run_bind_inv_explicit hrun
        have hd4' : d4 = 0 := by have := (Bounded.lift _).run_le hd4; omega
        obtain ⟨len, d6, d7, hd6, hrun, hde6⟩ := _root_.Counted.run_bind_inv_explicit hrun
        have hd6' := ((fictionet_layer_link.Counted.Link.owed_len_of.bounded _ _).mono holC).run_le hd6
        obtain ⟨heq, hd7'⟩ := _root_.Counted.run_pure_value_ok hrun
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have hle102 := places_owed_len_of_le
          ((fictionet_layer_link.Counted.Link.owed_len_of.erase Effect.Places.placesMem ow len).mpr ⟨d6, hd6⟩)
        exact ⟨ht4, hs4inv, hs4ex, by omega, fun nd => by have := hc8nd nd; omega,
          fun own h => by cases h; exact ⟨hle102, .inr (.inr howed)⟩⟩

end RouterProofs.Top
