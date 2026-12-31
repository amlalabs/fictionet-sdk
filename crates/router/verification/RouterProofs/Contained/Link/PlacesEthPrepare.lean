import RouterProofs.Contained.Link.PlacesEthTimers
import RouterProofs.Contained.Messages.Encode6
import RouterProofs.Top.GlueSettlePresOps
import RouterProofs.Top.GluePlacesEmit
import LinkLayer.Effect.Prepare
import LinkLayer.Effect.RequestHeader
import LinkLayer.Effect.Wanted
import LinkLayer.Lemmas.Arp.Emit
import LinkNdEncode

/-! # Ethernet `Link::prepare` preservation, spacing, and ND wire helpers on `Places`

Proves:
1. Clock bounds (`places_view_ms_lt_max`, `places_advancedNow_eq_of_le_ms`) and
   `RequestSpacing` preservation across appending `(p, a, v.ms)` to `v.asked`.
2. `PlacesLinkStateRel` preservation across `PrepareSettle`, `Link::request_header`,
   and `Link::prepare` on Ethernet router `Places` links, together with the exact
   three-way readiness classification (`PlacesPrepareReady`) when `prepare` returns
   `some own`.
3. ND wire-format helpers (`places_solicited_node_octets`, `places_group_link_octets`,
   `places_reaches_solicited_node`, `places_ndwire_write_octets`, `places_sendOpts_*`). -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link RouterAccept
open RouterProofs.Effect.Places (PLink)
open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Contained.Link

/-! ## 1. Clock bounds and request-spacing helpers -/

/-- The millisecond view clock derived from an `I64` microsecond instant stays
strictly below `U64.max - 1`. -/
theorem places_view_ms_lt_max {R : Type} (v : View R) : v.ms < U64.max - 1 := by
  unfold View.ms msOf
  have hmax : v.now.micros.val < 2 ^ 63 := by
    have := v.now.micros.hmax; simpa [IScalarTy.numBits] using this
  have hu64 : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
  omega

/-- Advancing a clock that is at most `v.ms` to `now` (with `now.val = v.ms`)
lands exactly at `now`. -/
theorem places_advancedNow_eq_of_le_ms {R : Type} {v : View R} {cur now : U64}
    (hle : cur.val ≤ v.ms) (hms : now.val = v.ms) :
    LinkEffect.advancedNow cur now = now := by
  have hlt : now.val < U64.max - 1 := by rw [hms]; exact places_view_ms_lt_max v
  have hcall : Machines.callNow now = now :=
    UScalar.eq_of_val_eq (by rw [Machines.callNow_val]; omega)
  unfold LinkEffect.advancedNow
  rw [hcall]
  by_cases hgt : now > cur
  · rw [ite_eq_left hgt]
  · rw [ite_eq_right hgt]
    apply UScalar.eq_of_val_eq
    have : ¬ (cur.val < now.val) := hgt
    omega

/-- Advancing an Ethernet `Places` link already at `now` (with `now.val = v.ms`)
is a no-op. -/
theorem places_advance_idem_of_now_eq {R : Type} {v : View R} {l : PLink} {now : U64}
    (hnow : l.now = now) (hms : now.val = v.ms) :
    Link.advance Effect.Places.placesMem l now = ok l := by
  rw [LinkEffect.advance_eq]; congr 1
  have hEq : LinkEffect.advancedNow l.now now = l.now := by
    rw [hnow]; exact places_advancedNow_eq_of_le_ms (by rw [hms]) hms
  cases l; simp only [LinkEffect.advancedLink, hEq]

private theorem sublist_map_append_singleton {α β : Type} (f : α → β) {xs : List α}
    {ys : List β} {z : β} (hsub : (xs.map f).Sublist (ys ++ [z])) :
    (xs.map f).Sublist ys ∨
      ∃ pre x, xs = pre ++ [x] ∧ f x = z ∧ (pre.map f).Sublist ys := by
  induction xs generalizing ys with
  | nil => exact Or.inl (List.nil_sublist ys)
  | cons a t ih =>
    simp only [List.map_cons] at hsub
    have hstep : ∀ {l1 l2 : List β} {u : β}, (u :: l1).Sublist (l2 ++ [z]) →
        (u :: l1).Sublist l2 ∨ (l1 = [] ∧ u = z) ∨
        (∃ b rest, l2 = b ++ u :: rest ∧ l1.Sublist (rest ++ [z])) := by
      intro l1 l2 u hs
      induction l2 with
      | nil =>
        simp only [List.nil_append] at hs
        cases hs with
        | cons _ htail => cases htail
        | cons_cons _ htail => cases htail; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      | cons y ys' ihl =>
        simp only [List.cons_append] at hs
        cases hs with
        | cons _ htail =>
          rcases ihl htail with h1 | h2 | ⟨b, rest, rfl, hrest⟩
          · exact Or.inl (.cons _ h1)
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr ⟨y :: b, rest, rfl, hrest⟩)
        | cons_cons _ htail => exact Or.inr (Or.inr ⟨[], ys', rfl, htail⟩)
    rcases hstep hsub with h1 | ⟨htnil, hfz⟩ | ⟨b, rest, rfl, hrest⟩
    · exact Or.inl h1
    · cases t with
      | nil => exact Or.inr ⟨[], a, rfl, hfz, List.nil_sublist ys⟩
      | cons _ _ => simp at htnil
    · rcases ih hrest with h1 | ⟨pre, x, rfl, hfx, hpre⟩
      · exact Or.inl (by simp only [List.map_cons]; exact (List.Sublist.cons_cons (f a) h1).trans (List.sublist_append_right b _))
      · exact Or.inr ⟨a :: pre, x, rfl, hfx, by
          simp only [List.map_cons]; exact (List.Sublist.cons_cons (f a) hpre).trans (List.sublist_append_right b _)⟩

/-- Appending `(p, a, v.ms)` to `v.asked` preserves `Link.Arp.RequestSpacing`
for every address on port `p` whenever every prior ask for `a` on port `p`
is at least 1000 ms earlier than `v.ms`. -/
theorem places_request_spacing_all_append {R : Type} {p : Nat} {v : View R} {l : PLink}
    {a : Octets} (ha : PlacesAskedInv p v l)
    (hspaced : ∀ t, (p, a, t) ∈ v.asked → t + 1000 ≤ v.ms) :
    ∀ (b : Octets) (times : List Nat),
      (times.map (p, b, ·)).Sublist (v.asked ++ [(p, a, v.ms)]) →
      _root_.Link.Arp.RequestSpacing times := by
  intro b times hsub
  rcases sublist_map_append_singleton (fun t => (p, b, t)) hsub with h1 | ⟨pre, x, rfl, hfx, hpre⟩
  · exact ha.spacing b times h1
  · have hba : b = a := congrArg (fun u => u.2.1) hfx
    have hxv : x = v.ms := congrArg (fun u => u.2.2) hfx
    subst hba hxv
    exact LinkLayerArp.request_spacing_append pre v.ms (ha.spacing b pre hpre)
      fun t ht => hspaced t (hpre.subset (List.mem_map_of_mem ht))

/-! ## 2. Readiness classification and `Link::prepare` preservation on Ethernet -/

/-- Exact readiness witness carried from a `some own` result of Ethernet `Link::prepare`
into the matching `Link::emit` call at the same timestamp `now`. -/
inductive PlacesPrepareReady (l' : PLink) (now : U64)
    (own : fictionet_core.layer.Header fictionet_interface_frames.Device) : Prop where
  | owed (hne : l'.owed_len ≠ 0#usize) (item : Owed)
      (hget : l'.owed.val[l'.owed_start.val]? = some item)
      (hlen : Link.owed_len_of Effect.Places.placesMem item = ok own.len)
  | nd (hz : l'.owed_len = 0#usize)
      (hnd : discovery.Link.nd_ready_len Effect.Places.placesMem l' now = ok own.len)
      (hpos : own.len > 0#usize)
  | arp (hz : l'.owed_len = 0#usize)
      (hdad : discovery.Link.ready_dad Effect.Places.placesMem l' now = ok l'.nd.own_len)
      (hns : discovery.Link.ready_ns Effect.Places.placesMem l' now = ok 8#usize)
      (hrs : discovery.Link.ready_rs Effect.Places.placesMem l' now = ok false)
      (hlen : own.len = MIN_FRAME)
      (idx : Usize)
      (hw : Link.wanted Effect.Places.placesMem l' now = ok idx)
      (hne : idx ≠ 8#usize)

private theorem places_ready_ns_congr_nd (x y : PLink) (now : U64) (hxy : x.nd = y.nd) :
    discovery.Link.ready_ns Effect.Places.placesMem x now =
      discovery.Link.ready_ns Effect.Places.placesMem y now := by
  have hrl : ∀ (m : Nat) (pl : Usize), 8 - pl.val = m → pl.val ≤ 8 →
      discovery.Link.ready_ns_loop Effect.Places.placesMem x.medium x.receive_limit x.device_mtu x.address x.addresses x.addresses_len x.ipv4_broadcasts x.broadcasts_capacity x.broadcasts_len x.neighbours x.neighbours_used x.neighbour_hint x.keep_ms x.unreachable_ms x.nd.own x.nd.own_len x.nd.cache x.nd.routers x.nd.base_reachable_ms x.nd.reachable_ms x.nd.retrans_ms x.nd.cur_hop_limit x.nd.link_mtu x.nd.dad_transmits x.nd.solicitations x.nd.solicit_at x.nd.random x.nd.nonces x.nd.generation x.nd.router_told x.nd.router_next x.nd.dests x.nd.enabled x.nd.enabled_at x.nd.rs_delay x.nd.last_rs x.nd.ns_unheld x.nd.dest_next x.owed x.owed_start x.owed_len x.owed_up x.owed_up_start x.owed_up_len x.upward_notices x.now x.due x.arp_due x.deferred x.last_deferral x.prior_deferral now 8#usize x.nd.cache.to_slice pl =
      discovery.Link.ready_ns_loop Effect.Places.placesMem y.medium y.receive_limit y.device_mtu y.address y.addresses y.addresses_len y.ipv4_broadcasts y.broadcasts_capacity y.broadcasts_len y.neighbours y.neighbours_used y.neighbour_hint y.keep_ms y.unreachable_ms y.nd.own y.nd.own_len y.nd.cache y.nd.routers y.nd.base_reachable_ms y.nd.reachable_ms y.nd.retrans_ms y.nd.cur_hop_limit y.nd.link_mtu y.nd.dad_transmits y.nd.solicitations y.nd.solicit_at y.nd.random y.nd.nonces y.nd.generation y.nd.router_told y.nd.router_next y.nd.dests y.nd.enabled y.nd.enabled_at y.nd.rs_delay y.nd.last_rs y.nd.ns_unheld y.nd.dest_next y.owed y.owed_start y.owed_len y.owed_up y.owed_up_start y.owed_up_len y.upward_notices y.now y.due y.arp_due y.deferred y.last_deferral y.prior_deferral now 8#usize y.nd.cache.to_slice pl := by
    intro m; induction m with
    | zero =>
      intro pl _ _
      rw [discovery.Link.ready_ns_loop.eq_1, discovery.Link.ready_ns_loop.eq_1,
        ite_eq_right (by scalar_tac), ite_eq_right (by scalar_tac)]
    | succ m ih =>
      intro pl _ _
      have hlt : pl < 8#usize := by scalar_tac
      have h8x : x.nd.cache.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, x.nd.cache.property]
      obtain ⟨n, hn, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec x.nd.cache.to_slice pl (by omega))
      have hny : Slice.index_usize y.nd.cache.to_slice pl = ok n := by rw [← hxy]; exact hn
      obtain ⟨b1, hb1⟩ : ∃ b1, when_elapsed n.ns_spaced_from now x.nd.retrans_ms = ok b1 :=
        ⟨_, LinkLayerState.when_elapsed_spec n.ns_spaced_from now x.nd.retrans_ms⟩
      have hb1y : when_elapsed n.ns_spaced_from now y.nd.retrans_ms = ok b1 := by rw [← hxy]; exact hb1
      obtain ⟨p1, hp1, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := pl) (y := 1#usize) (by scalar_tac))
      rw [discovery.Link.ready_ns_loop.eq_1, discovery.Link.ready_ns_loop.eq_1, ite_eq_left hlt, ite_eq_left hlt]
      simp only [hn, hny, Std.bind_ok]
      cases n.want_ns <;> (
        dsimp only [discovery.Link.ns_ready]
        simp only [Std.bind_ok, hb1, hb1y]
        refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
        simp only [hp1, Std.bind_ok]; exact ih p1 (by scalar_tac) (by scalar_tac))
  unfold discovery.Link.ready_ns; simp only [Effect.Interface.places_cache_len_eq, Std.bind_ok]
  rw [show nd.Nd.assigned_source Effect.Places.placesMem x.nd = nd.Nd.assigned_source Effect.Places.placesMem y.nd by rw [hxy]]
  congr 1; funext src; refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
  simp only [LinkLayerState.array_as_ref_eq, Std.bind_ok]; exact hrl 8 0#usize rfl (by decide)

private theorem places_nd_quiet_of_ready_len_zero {s : PLink} {now : U64} {len : Usize}
    (hinv : PlacesLinkInv s) (hextra : Top.ExtraSettleInv s)
    (hnd : discovery.Link.nd_ready_len Effect.Places.placesMem s now = ok len)
    (hnotpos : ¬ (len > 0#usize)) :
    discovery.Link.ready_dad Effect.Places.placesMem s now = ok s.nd.own_len ∧
    discovery.Link.ready_ns Effect.Places.placesMem s now = ok 8#usize ∧
    discovery.Link.ready_rs Effect.Places.placesMem s now = ok false := by
  have hlen0 : len.val = 0 := by have : ¬ (0 < len.val) := hnotpos; omega
  obtain ⟨dad, hdad, hdadle, _⟩ := Top.places_ready_dad_ok s now hinv
  obtain ⟨ns, hns, hnsle⟩ := Top.places_ready_ns_ok s now hinv
  have hrs := Top.places_ready_rs_false (now := now) hextra
  unfold discovery.Link.nd_ready_len at hnd; rw [hdad, Std.bind_ok] at hnd
  by_cases hdl : dad < s.nd.own_len
  · rw [ite_eq_left hdl] at hnd
    change Std.bind (Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.own) _ = _ at hnd
    rw [LinkLayerState.array_as_ref_eq, Std.bind_ok] at hnd
    obtain ⟨_, _, hnd⟩ := Library.bind_ok_inv hnd
    obtain ⟨msg, _, hnd⟩ := Library.bind_ok_inv hnd
    obtain ⟨pl, hpl, hadd⟩ := Library.bind_ok_inv hnd
    obtain ⟨_, pl_post⟩ := LinkLayerNdWire.ndwire_packet_len_spec msg
    obtain rfl := Library.ok_inj (hpl.symm.trans pl_post.run)
    have hv := Library.add_val hadd; have hge := pl_post.len_ge
    have h14 : (HEADER : Usize).val = 14 := by simp [LinkEffect.header_eq]
    omega
  · have hdad_eq : dad = s.nd.own_len := UScalar.eq_of_val_eq (by scalar_tac)
    rw [ite_eq_right hdl, hns, Std.bind_ok, Effect.Interface.places_cache_len_eq, Std.bind_ok] at hnd
    by_cases hnsl : ns < 8#usize
    · rw [ite_eq_left hnsl] at hnd
      obtain ⟨i2, hi2, hnd⟩ := Library.bind_ok_inv hnd
      obtain ⟨i3, hi3, hadd⟩ := Library.bind_ok_inv hnd
      have hv1 := Library.add_val hi2; have hv2 := Library.add_val hi3; have hv3 := Library.add_val hadd
      have h14 : (HEADER : Usize).val = 14 := by simp [LinkEffect.header_eq]
      omega
    · have hns_eq : ns = 8#usize := UScalar.eq_of_val_eq (by scalar_tac)
      rw [hdad_eq] at hdad; rw [hns_eq] at hns; exact ⟨hdad, hns, hrs⟩

private theorem places_prepare_settle_eth {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {l s1 s2 s3 : PLink} {now : U64}
    (h : PlacesLinkStateRel p set v l) (heth : l.medium = .Ethernet) (hms : now.val = v.ms)
    (hsettle : LinkEffect.PrepareSettle Effect.Places.placesMem l now s1 s2 s3) :
    PlacesLinkStateRel p set v s3 ∧ s3.medium = .Ethernet ∧ s3.now = now ∧ s1.now = now := by
  have hadv := hsettle.advance
  have hs1_now : s1.now = now := by
    rw [LinkEffect.advance_eq] at hadv; obtain rfl := Library.ok_inj hadv
    exact places_advancedNow_eq_of_le_ms (h.asked_inv heth).now_le_ms hms
  have hs1_rel : PlacesLinkStateRel p set v s1 := by
    have hfr : s1 = { l with now := s1.now, deferred := s1.deferred, last_deferral := s1.last_deferral, prior_deferral := s1.prior_deferral } := by
      rw [LinkEffect.advance_eq] at hadv; obtain rfl := Library.ok_inj hadv; rfl
    exact places_clock_deferral_preserves h (Effect.Interface.places_advance_inv h.inv hadv)
      (Top.places_advance_extra_inv h.extra hadv) hfr
      (by rw [hs1_now, hms]; exact (h.asked_inv heth).now_le_ms) (fun _ => by rw [hs1_now, hms])
  have hs1_eth : s1.medium = .Ethernet := by
    rw [LinkEffect.advance_eq] at hadv; obtain rfl := Library.ok_inj hadv; exact heth
  have h2 : PlacesLinkStateRel p set v s2 ∧ s2.medium = .Ethernet ∧ s2.now = now := by
    cases hsettle.timers with
    | early _ => exact ⟨hs1_rel, hs1_eth, hs1_now⟩
    | due _ htm =>
      obtain ⟨h2r, h2e, h2n⟩ := places_timers_eth_preserves hs1_rel hs1_eth htm (hs1_now ▸ (hs1_rel.asked_inv hs1_eth).now_le_ms)
      exact ⟨h2r, h2e, h2n.trans hs1_now⟩
  have h3 : PlacesLinkStateRel p set v s3 ∧ s3.medium = .Ethernet ∧ s3.now = now := by
    cases hsettle.prune with
    | empty _ => exact h2
    | owed _ hpr =>
      obtain ⟨h3r, h3e, h3n⟩ := places_prune_owed_eth_preserves h2.1 h2.2.1 hpr (hs1_rel.asked_inv hs1_eth).now_le_ms
      exact ⟨h3r, h3e, h3n.trans h2.2.2⟩
  exact ⟨h3.1, h3.2.1, h3.2.2, hs1_now⟩

private theorem places_with_due_eth_preserves {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s : PLink} {due : U64}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet)
    (hnext : discovery.Link.next_due Effect.Places.placesMem s = ok due) :
    PlacesLinkStateRel p set v { s with due := due } := by
  obtain ⟨hdue_dad, hdue_cache, hdue_ns, hdue_ns_t⟩ := Top.places_next_due_le_dad_and_ns h.inv.own_len_le hnext
  exact places_eth_rel_of_core_eq h heth (Top.placesLinkInv_copy h.inv)
    { h.extra with due_le_dad := hdue_dad, due_le_cache := hdue_cache, due_le_ns := hdue_ns, due_le_ns_tentative := hdue_ns_t }
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (h.owed_inv heth)

private theorem places_request_header_eth_preserves {R : Type} {p : Nat} {set : PortSet}
    {v : View R} {s s' : PLink}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet)
    (hrun : Link.request_header Effect.Places.placesMem s = ok (o, s')) :
    PlacesLinkStateRel p set v s' ∧ s'.medium = .Ethernet ∧ s'.now = s.now ∧
    s'.nd = s.nd ∧ s'.owed_len = s.owed_len ∧ s'.due = s.due ∧
    (∀ own, o = some own →
      own.len = MIN_FRAME ∧ ∃ idx, Link.wanted Effect.Places.placesMem s' s'.now = ok idx ∧ idx ≠ 8#usize) := by
  cases (LinkEffect.request_header_effect Effect.Places.placesMem s o s').mp hrun with
  | early _ => exact ⟨h, heth, rfl, rfl, rfl, rfl, fun _ hc => by cases hc⟩
  | scanned _ hfail hscan =>
    obtain ⟨hs1_rel, hs1_eth, hs1_now⟩ := places_fail_due_arp_eth_preserves h heth rfl hfail
    have hff := LinkEffect.fail_due_arp_frame Effect.Places.placesMem hfail
    have hsf := hscan.frame
    have hs'_extra := Top.places_request_header_extra_inv h.inv h.extra hrun
    have hs'_inv : PlacesLinkInv s' := by rw [hsf]; exact Top.placesLinkInv_copy hs1_rel.inv
    have hs'_rel : PlacesLinkStateRel p set v s' :=
      places_eth_rel_of_core_eq hs1_rel hs1_eth hs'_inv hs'_extra
        (by rw [hsf]) (by rw [hsf]) (by rw [hsf]) (by rw [hsf]) (by rw [hsf]) (by rw [hsf])
        (by rw [hsf]) (by rw [hsf]) (by rw [hsf]) (by rw [hsf]) (by rw [hsf]) (by rw [hsf])
        (by rw [hsf]) (by rw [hsf]) (by rw [hsf]) (by rw [hsf]) (by rw [hsf]) (by rw [hsf]) (by rw [hsf])
        (places_owed_inv_of_ring_eq (hs1_rel.owed_inv hs1_eth) (by rw [hsf]) (by rw [hsf]) (by rw [hsf]))
    refine ⟨hs'_rel, by rw [hsf]; exact hs1_eth, by rw [hsf]; exact hs1_now,
      by rw [hsf]; dsimp only; rw [hff], by rw [hsf]; dsimp only; rw [hff],
      by rw [hsf]; dsimp only; rw [hff], fun own hown => ?_⟩
    subst hown
    obtain ⟨rfl, hown_eq, idx, cnt, hw, hcnt, hne⟩ := hscan.ready_of_some
    rw [Effect.Interface.places_neighbours_len_eq] at hcnt; obtain rfl := Library.ok_inj hcnt
    exact ⟨congrArg fictionet_core.layer.Header.len hown_eq, idx, by rw [hs1_now]; exact hw, hne⟩

/-- Ethernet `Link::prepare` on router `Places` is total, preserves `PlacesLinkStateRel`,
leaves `l'.now = now`, and when it returns `some own`, establishes `PlacesPrepareReady l' now own`. -/
theorem places_prepare_eth_step {R : Type} {p : Nat} {set : PortSet} {v : View R} {l : PLink}
    (now : U64) (h : PlacesLinkStateRel p set v l) (heth : l.medium = .Ethernet)
    (hms : now.val = v.ms) :
    ∃ o l',
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
        Effect.Places.placesMem l now = ok (o, l') ∧
      PlacesLinkStateRel p set v l' ∧ l'.medium = .Ethernet ∧ l'.now = now ∧
      ∀ own, o = some own → PlacesPrepareReady l' now own := by
  obtain ⟨o, l', hprep, _, _, _⟩ :=
    Top.places_prepare_emit_ok_inv_now l now h.inv (fun x t ⟨o0, hp0⟩ hxinv hge hlt =>
      Top.places_due_sound_of_le_now hxinv (Top.places_prepare_extra_inv h.inv h.extra hp0) hge hlt)
  refine ⟨o, l', hprep, ?_⟩
  cases LinkEffect.prepare_to_run Effect.Places.placesMem l now o l' hprep with
  | owed hsettle _ hne hslice hidx hlen =>
    obtain ⟨hs3_rel, hs3_eth, hs3_now, _⟩ := places_prepare_settle_eth h heth hms hsettle
    change Array.Insts.CoreConvertAsRefSlice.as_ref _ = ok _ at hslice
    rw [LinkLayerState.array_as_ref_eq] at hslice; obtain rfl := Library.ok_inj hslice
    obtain ⟨_, hget⟩ := places_slice_get_eq l'.owed hidx
    exact ⟨hs3_rel, hs3_eth, hs3_now, fun own hown => by obtain rfl := Option.some.inj hown; exact .owed hne _ hget hlen⟩
  | nd hsettle _ hz _ hnd hpos =>
    obtain ⟨hs3_rel, hs3_eth, hs3_now, hs1_now⟩ := places_prepare_settle_eth h heth hms hsettle
    rw [hs1_now] at hnd
    exact ⟨hs3_rel, hs3_eth, hs3_now, fun own hown => by obtain rfl := Option.some.inj hown; exact .nd hz hnd hpos⟩
  | @due s1 s2 s3 _ len due _ hsettle _ hz _ hnd hnotpos hnext harp =>
    obtain ⟨hs3_rel, hs3_eth, hs3_now, hs1_now⟩ := places_prepare_settle_eth h heth hms hsettle
    rw [hs1_now] at hnd harp
    obtain ⟨hdad3, hns3, hrs3⟩ := places_nd_quiet_of_ready_len_zero hs3_rel.inv hs3_rel.extra hnd hnotpos
    have hs3d_rel := places_with_due_eth_preserves hs3_rel hs3_eth hnext
    cases harp with
    | quiet _ => exact ⟨hs3d_rel, hs3_eth, hs3_now, fun _ hc => by cases hc⟩
    | request _ hreq =>
      obtain ⟨hl'_rel, hl'_eth, hl'_now, hl'_nd, hl'_owed, _, hl'_some⟩ :=
        places_request_header_eth_preserves hs3d_rel hs3_eth hreq
      have hl'_now_eq : l'.now = now := hl'_now.trans hs3_now
      refine ⟨hl'_rel, hl'_eth, hl'_now_eq, fun own hown => ?_⟩
      obtain ⟨hlen, idx, hw, hne⟩ := hl'_some own hown; rw [hl'_now_eq] at hw
      exact .arp (hl'_owed.trans hz) (by unfold discovery.Link.ready_dad; rw [hl'_nd]; exact hdad3)
        (by rw [places_ready_ns_congr_nd l' s3 now hl'_nd]; exact hns3)
        (by unfold discovery.Link.ready_rs; rw [hl'_nd]; exact hrs3) hlen idx hw hne
  | @idle s1 s2 s3 _ _ hsettle _ hz hnotdue harp =>
    obtain ⟨hs3_rel, hs3_eth, hs3_now, hs1_now⟩ := places_prepare_settle_eth h heth hms hsettle
    rw [hs1_now] at hnotdue harp
    cases harp with
    | quiet _ => exact ⟨hs3_rel, hs3_eth, hs3_now, fun _ hc => by cases hc⟩
    | request _ hreq =>
      obtain ⟨hl'_rel, hl'_eth, hl'_now, _, hl'_owed, hl'_due, hl'_some⟩ :=
        places_request_header_eth_preserves hs3_rel hs3_eth hreq
      have hl'_now_eq : l'.now = now := hl'_now.trans hs3_now
      refine ⟨hl'_rel, hl'_eth, hl'_now_eq, fun own hown => ?_⟩
      obtain ⟨hlen, idx, hw, hne⟩ := hl'_some own hown; rw [hl'_now_eq] at hw
      have hlt_due : now < l'.due := by rw [hl'_due]; have : ¬ (s3.due.val ≤ now.val) := hnotdue; scalar_tac
      obtain ⟨hdad', hns', hrs'⟩ :=
        Top.places_due_sound_of_le_now hl'_rel.inv hl'_rel.extra (by rw [hl'_now_eq]) hlt_due
      exact .arp (hl'_owed.trans hz) hdad' hns' hrs' hlen idx hw hne
  | held hsettle _ hheld =>
    obtain ⟨hs3_rel, hs3_eth, hs3_now, _⟩ := places_prepare_settle_eth h heth hms hsettle
    cases hheld with
    | owed _ | nd _ _ _ _ | idle _ _ => exact ⟨hs3_rel, hs3_eth, hs3_now, fun _ hc => by cases hc⟩
    | due _ _ _ _ hnext => exact ⟨places_with_due_eth_preserves hs3_rel hs3_eth hnext, hs3_eth, hs3_now, fun _ hc => by cases hc⟩

/-! ## 3. Solicited-node, multicast MAC, and ND wire-encoding helpers -/

private theorem link_toWire_ofWire_list (l : Octets) :
    (l.map _root_.Link.ofWire).map _root_.Link.toWire = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [_root_.Link.toWire, _root_.Link.ofWire, ih]

private theorem ip6Of_toList_eq (x : U128) :
    (LinkLayerState.ip6Of x).toList = (core.num.U128.to_be_bytes x).val.map _root_.Link.ofWire := by
  rw [LinkLayerNdWire.to_be_bytes16_eq]; rfl

private theorem link_pseudo_toWire_nd (src dst : U128) (len : Nat) :
    (_root_.Link.Nd.pseudoHeader
        (LinkLayerState.ip6Of src) (LinkLayerState.ip6Of dst) len).map _root_.Link.toWire =
      pseudo len (core.num.U128.to_be_bytes src).val (core.num.U128.to_be_bytes dst).val := by
  have hstep : ∀ (x : U128), (LinkLayerState.ip6Of x).toList.map _root_.Link.toWire = (core.num.U128.to_be_bytes x).val :=
    fun x => by rw [ip6Of_toList_eq, link_toWire_ofWire_list]
  have hu32 : (_root_.Link.u32 len).map _root_.Link.toWire = Wire.beBytes 4 len := link_toWire_ofWire_list (Wire.beBytes 4 len)
  have h58 : ([0, 0, 0, 58] : _root_.Link.Bytes).map _root_.Link.toWire = Wire.beBytes 4 58 := by decide
  unfold _root_.Link.Nd.pseudoHeader pseudo; simp only [List.map_append, hstep, hu32, h58, List.append_assoc]

theorem places_solicited_node_octets (a : U128) :
    ∃ g, nd.solicited_node a = ok g ∧
      g = (338963523518870617245727861372719464448#u128 ||| (a &&& 16777215#u128)) ∧
      (core.num.U128.to_be_bytes g).val = RouterAccept.solicitedNode (core.num.U128.to_be_bytes a).val ∧
      g ≠ 0#u128 ∧ g ≠ 1#u128 ∧ _root_.Link.Nd.isSolicitedNode (LinkWire.ip6 g.val) = true := by
  obtain ⟨g, g_post⟩ := LinkLayerNdWire.solicited_node_spec a
  have hg_eq : g = (338963523518870617245727861372719464448#u128 ||| (a &&& 16777215#u128)) := by
    have hr := g_post.run; unfold nd.solicited_node at hr; simp only [lift, Std.bind_ok, ok.injEq] at hr; exact hr.symm
  have hbytes : (core.num.U128.to_be_bytes g).val =
      RouterAccept.solicitedNode (core.num.U128.to_be_bytes a).val := by
    have hmap := congrArg (fun v : _root_.Link.Nd.Ip6 => v.toList.map _root_.Link.toWire) g_post.ip6_eq
    rw [ip6Of_toList_eq, link_toWire_ofWire_list] at hmap
    have hget : ∀ k (hk : k < 16), _root_.Link.toWire ((LinkLayerState.ip6Of a)[k]'hk) =
        (core.num.U128.to_be_bytes a).val[k]'(by rw [(core.num.U128.to_be_bytes a).property]; exact hk) := by
      intro k hk
      have h3 := congrArg (fun l => l[k]?) (ip6Of_toList_eq a)
      rw [List.getElem?_eq_getElem (by simp; exact hk),
        List.getElem?_eq_getElem (by simp [(core.num.U128.to_be_bytes a).property]; exact hk),
        Vector.getElem_toList, List.getElem_map] at h3
      rw [Option.some.inj h3]; rfl
    have hpref_eq : [0xff#u8, 2#u8] ++ List.replicate 9 0#u8 ++ [1#u8, 0xff#u8] =
        ([255, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 255] : List UInt8).map _root_.Link.toWire := by decide
    have hal : (core.num.U128.to_be_bytes a).val.length = 16 := (core.num.U128.to_be_bytes a).property
    rw [hmap, RouterAccept.solicitedNode, hpref_eq]
    apply List.ext_getElem (by simp [_root_.Link.Nd.solicitedNode, hal])
    intro k hk1 _
    have hk16 : k < 16 := by simp at hk1; exact hk1
    simp only [List.getElem_map, Vector.getElem_toList, _root_.Link.Nd.solicitedNode, Vector.getElem_ofFn]
    by_cases hk13 : k < 13
    · rw [ite_eq_left hk13, List.getElem_append_left (by simp; omega), List.getElem_map,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some]
    · rw [ite_eq_right hk13, List.getElem_append_right (by simp; omega), List.getElem_drop,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hk16),
        Option.getD_some, Vector.getElem_toList, hget k hk16]
      congr 1; simp; omega
  have hsol : _root_.Link.Nd.isSolicitedNode (LinkWire.ip6 g.val) = true := by
    rw [← LinkLayerNdWire.ip6Of_eq_ip6, g_post.ip6_eq]
    simp only [_root_.Link.Nd.isSolicitedNode, beq_iff_eq]
    apply Vector.ext; intro i hi
    simp only [_root_.Link.Nd.solicitedNode, Vector.getElem_ofFn]
    by_cases h13 : i < 13
    · rw [ite_eq_left h13, ite_eq_left h13]
    · rw [ite_eq_right h13, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hi),
        Option.getD_some, Vector.getElem_toList, Vector.getElem_ofFn, ite_eq_right h13]
  exact ⟨g, g_post.run, hg_eq, hbytes, g_post.ne_zero, g_post.ne_one, hsol⟩

theorem places_group_link_octets (g : U128) :
    ∃ m, nd.group_link g = ok m ∧
      m.val = [0x33#u8, 0x33#u8] ++ (core.num.U128.to_be_bytes g).val.drop 12 := by
  unfold nd.group_link; simp only [lift, Std.bind_ok]
  let bs := core.num.U128.to_be_bytes g
  have hbs_len : bs.val.length = 16 := bs.property
  obtain ⟨b12, hb12, hb12v⟩ := LinkStationSend.ok_of_spec (Std.Array.index_usize_spec bs 12#usize (by scalar_tac))
  obtain ⟨b13, hb13, hb13v⟩ := LinkStationSend.ok_of_spec (Std.Array.index_usize_spec bs 13#usize (by scalar_tac))
  obtain ⟨b14, hb14, hb14v⟩ := LinkStationSend.ok_of_spec (Std.Array.index_usize_spec bs 14#usize (by scalar_tac))
  obtain ⟨b15, hb15, hb15v⟩ := LinkStationSend.ok_of_spec (Std.Array.index_usize_spec bs 15#usize (by scalar_tac))
  rw [hb12, Std.bind_ok, hb13, Std.bind_ok, hb14, Std.bind_ok, hb15, Std.bind_ok]
  refine ⟨Std.Array.make 6#usize [51#u8, 51#u8, b12, b13, b14, b15], rfl, ?_⟩
  have hdrop12 : bs.val.drop 12 = [b12, b13, b14, b15] := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
      List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
      List.drop_of_length_le (by omega), hb12v, hb13v, hb14v, hb15v]; rfl
  change [51#u8, 51#u8, b12, b13, b14, b15] = [0x33#u8, 0x33#u8] ++ bs.val.drop 12
  rw [hdrop12]; rfl

theorem places_reaches_solicited_node {R : Type} (v : View R) (p : Nat) (a : Octets)
    (ha16 : a.length = 16) :
    v.Reaches p (RouterAccept.solicitedNode a)
      ([0x33#u8, 0x33#u8] ++ (RouterAccept.solicitedNode a).drop 12) := by
  have hlen : (RouterAccept.solicitedNode a).length = 16 := by simp [RouterAccept.solicitedNode, ha16]
  exact Or.inr (Or.inl ⟨Or.inr ⟨hlen, rfl⟩, hlen, rfl⟩)

theorem places_isMulticast_false_of_byte0_ne {a : U128}
    (h : (core.num.U128.to_be_bytes a).val.getD 0 0#u8 ≠ 255#u8) :
    _root_.Link.Nd.isMulticast (LinkWire.ip6 a.val) = false := by
  rw [← LinkLayerNdWire.ip6Of_eq_ip6, LinkLayerState.isMulticast_ip6Of]
  have hb0 : (core.num.U128.to_be_bytes a).val.getD 0 0#u8 = Wire.byte (a.val / 2 ^ 120) := by
    rw [LinkLayerNdWire.to_be_bytes16_val, List.getD_eq_getElem?_getD,
      Wire.beBytes_getElem? 16 a.val 0 (by decide), Option.getD_some]; rfl
  have hne : a.val / 2 ^ 120 ≠ 255 := fun h255 => h (by rw [hb0, h255]; rfl)
  exact decide_eq_false hne

theorem places_sendOpts_nil (H : fictionet_proto_link.ndp.Header) (src : U128) :
    ∃ opts, LinkNdEncode.sendOpts H src [] = some opts := ⟨[], by rw [LinkNdEncode.sendOpts.eq_def]⟩

theorem places_sendOpts_six (H : fictionet_proto_link.ndp.Header) (src : U128)
    (kind : U8) (data : Std.Array U8 6#usize)
    (hk : kind = 1#u8 ∨ kind = 2#u8 ∨ kind = 14#u8)
    (hsrc : kind = 1#u8 → src ≠ 0#u128) :
    ∃ opts, LinkNdEncode.sendOpts H src ([kind, 1#u8] ++ data.val) = some opts := by
  have hlen : data.val.length = 6 := data.property
  let o : _root_.Link.Nd.RawOption := ⟨kind.val, 1, data.val.map _root_.Link.ofWire⟩
  have hok : _root_.Link.Nd.optionSenderOk o := by
    rcases hk with rfl | rfl | rfl <;>
      refine ⟨by simp [o], by simp [o], by simp [o], by simp [o, hlen],
        fun h => by rcases h with h1 | h1 <;> simp [o, hlen, _root_.Link.Nd.optSourceLinkAddr, _root_.Link.Nd.optTargetLinkAddr] at h1 ⊢,
        fun h => by simp [o, _root_.Link.Nd.optPrefixInfo] at h,
        fun h => by simp [o, _root_.Link.Nd.optRedirectedHeader] at h,
        fun h => by simp [o, _root_.Link.Nd.optMtu] at h⟩
  refine ⟨[o], (LinkNdEncode.sendOpts_iff H src ([kind, 1#u8] ++ data.val) [o]).mpr ⟨?_, ?_, ?_⟩⟩
  · rcases hk with rfl | rfl | rfl <;> simp [o, _root_.Link.Nd.RawOption.bytes, _root_.Link.ofWire]
  · intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact hok
  · intro h0 _
    rcases hk with rfl | rfl | rfl
    · exact absurd h0 (hsrc rfl)
    · simp [o, _root_.Link.Nd.hasOption, _root_.Link.Nd.optSourceLinkAddr]
    · simp [o, _root_.Link.Nd.hasOption, _root_.Link.Nd.optSourceLinkAddr]

private theorem holds_of_nd_checksum (src dst : U128) (W : Octets) (hW4 : 4 ≤ W.length)
    (hcsum : _root_.Link.be16At (W.map _root_.Link.ofWire) 2 =
      _root_.Link.Nd.checksumFor ⟨LinkLayerState.ip6Of src, LinkLayerState.ip6Of dst, 255, [], 0, none⟩
        (W.map _root_.Link.ofWire)) :
    Holds (pseudo W.length (core.num.U128.to_be_bytes src).val (core.num.U128.to_be_bytes dst).val ++ W) := by
  have hbyte : ∀ j (hj : j < W.length), (W[j]'hj).val = _root_.Link.byteAt (W.map _root_.Link.ofWire) j := by
    intro j hj
    simp only [_root_.Link.byteAt, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp; omega : j < (W.map _root_.Link.ofWire).length),
      Option.getD_some, List.getElem_map, _root_.Link.ofWire]; rfl
  have htake4 : W.take 4 = W.take 2 ++ [W[2]'(by omega), W[3]'(by omega)] := by
    rcases W with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, t⟩⟩⟩⟩ <;> simp at hW4 ⊢
  have hdecomp : pseudo W.length (core.num.U128.to_be_bytes src).val (core.num.U128.to_be_bytes dst).val ++ W =
      (pseudo W.length (core.num.U128.to_be_bytes src).val (core.num.U128.to_be_bytes dst).val ++ W.take 2) ++
        [W[2]'(by omega), W[3]'(by omega)] ++ W.drop 4 := by
    rw [List.append_assoc, List.append_assoc]; congr 1
    rw [← List.append_assoc, ← htake4, List.take_append_drop]
  rw [hdecomp]
  apply Messages.holds_of_internetChecksum (by
    simp [pseudo, Wire.length_beBytes, (core.num.U128.to_be_bytes src).property,
      (core.num.U128.to_be_bytes dst).property, List.length_take]; omega)
  have hbe16 : _root_.Link.be16At (W.map _root_.Link.ofWire) 2 = (W[2]'(by omega)).val * 256 + (W[3]'(by omega)).val := by
    unfold _root_.Link.be16At; rw [← hbyte 2 (by omega), ← hbyte 3 (by omega)]
  rw [← hbe16, hcsum, _root_.Link.Nd.checksumFor, _root_.Link.Nd.onesSum, Wire.internetChecksum]
  apply congrArg (fun l => 65535 - Wire.onesSum l)
  simp only [_root_.Link.Nd.IpFields.pseudoDestination, List.isEmpty_nil, ↓reduceIte]
  rw [List.length_map, List.map_append, link_pseudo_toWire_nd src dst W.length,
    List.map_append, List.map_append, ← List.map_take, ← List.map_drop,
    link_toWire_ofWire_list, link_toWire_ofWire_list]
  have hz00 : ([0, 0] : _root_.Link.Bytes).map _root_.Link.toWire = [0#u8, 0#u8] := by decide
  rw [hz00]; simp only [List.append_assoc]

/-- Writing an Ethernet + IPv6 + ND frame via `write_header` and `ndwire.write`
when `PutMessage.new` succeeds produces the exact `ether ++ header6 ++ W` octets
and a valid `RouterAccept.Icmp true` message for both NA and NS headers. -/
theorem places_ndwire_write_octets (me : Std.Array U8 6#usize) (msg : ndwire.NdOut)
    (data : Std.Array U8 6#usize) (out : Slice U8)
    (hlen : out.length = 14 + 40 + (LinkNdEmitRfc.kindOf msg.header).fixedLen + LinkLayerNdWire.optLen msg)
    (hok : ∀ sl : Slice U8, sl.val = LinkLayerNdWire.optBytes msg data →
      ∃ pm, fictionet_proto_link.ndp.PutMessage.new
        { source := msg.source, destination := msg.destination,
          hop_limit := fictionet_proto_link.ndp.HOP_LIMIT,
          extension_length := 0#usize, security_overhead := 0#usize,
          checksum_destination := none } msg.header sl = ok (.Ok pm)) :
    ∃ (out' : Slice U8) (W : Octets),
      (do
        let out1 ← write_header out msg.to me IPV6
        let (sl, back) ← core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeFromUsizeSlice U8) out1 { start := HEADER }
        let sl1 ← ndwire.write msg data sl
        ok (back sl1)) = ok out' ∧
      out'.length = out.length ∧
      W.length = (LinkNdEmitRfc.kindOf msg.header).fixedLen + LinkLayerNdWire.optLen msg ∧
      out'.val = ether msg.to.val me.val 0x86dd ++
        header6 0 W.length 255 (core.num.U128.to_be_bytes msg.source).val
          (core.num.U128.to_be_bytes msg.destination).val ++ W ∧
      (∀ (r s o : Bool) (t : U128), msg.header = .NeighborAdvertisement r s o t →
        Icmp true 136 0
          (Wire.byte (((if r then 4 else 0) + (if s then 2 else 0) + (if o then 1 else 0)) * 32) :: Wire.beBytes 3 0)
          ((core.num.U128.to_be_bytes t).val ++ LinkLayerNdWire.optBytes msg data)
          (core.num.U128.to_be_bytes msg.source).val (core.num.U128.to_be_bytes msg.destination).val W) ∧
      (∀ (t : U128), msg.header = .NeighborSolicitation t →
        Icmp true 135 0 (Wire.byte 0 :: Wire.beBytes 3 0)
          ((core.num.U128.to_be_bytes t).val ++ LinkLayerNdWire.optBytes msg data)
          (core.num.U128.to_be_bytes msg.source).val (core.num.U128.to_be_bytes msg.destination).val W) := by
  have hfl_ge8 : 8 ≤ (LinkNdEmitRfc.kindOf msg.header).fixedLen := by cases msg.header <;> simp [LinkNdEmitRfc.kindOf, _root_.Link.Nd.Kind.fixedLen]
  have hfl_le40 : (LinkNdEmitRfc.kindOf msg.header).fixedLen ≤ 40 := by cases msg.header <;> simp [LinkNdEmitRfc.kindOf, _root_.Link.Nd.Kind.fixedLen]
  have hol_le8 : LinkLayerNdWire.optLen msg ≤ 8 := by cases ho : msg.option <;> simp [LinkLayerNdWire.optLen, ho]
  obtain ⟨out1, hout1, hout1v, hout1l⟩ := LinkLayerNdWire.write_header_spec out msg.to me IPV6 (by omega)
  obtain ⟨⟨p, backEth⟩, hidxEth, _, hpl, hbackEth⟩ := LinkStationSend.ok_of_spec
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := HEADER } out1 (by simp [LinkEffect.header_eq, hout1l, hlen]; omega))
  have hp_len : p.val.length = 40 + (LinkNdEmitRfc.kindOf msg.header).fixedLen + LinkLayerNdWire.optLen msg := by
    have : p.length = 40 + (LinkNdEmitRfc.kindOf msg.header).fixedLen + LinkLayerNdWire.optLen msg := by rw [hpl, hout1l, hlen]; simp [LinkEffect.header_eq]; omega
    exact this
  obtain ⟨_, _, sl, opt_post⟩ := LinkLayerNdWire.option_slice_spec msg data
  let env : fictionet_proto_link.ndp.Envelope :=
    { source := msg.source, destination := msg.destination, hop_limit := fictionet_proto_link.ndp.HOP_LIMIT,
      extension_length := 0#usize, security_overhead := 0#usize, checksum_destination := none }
  let ip : _root_.Link.Nd.IpFields := ⟨LinkLayerState.ip6Of msg.source, LinkLayerState.ip6Of msg.destination, 255, [], 0, none⟩
  have hsrc_ip : Wire.beBytes 16 env.source.val = ip.src.toList.map _root_.Link.toWire := by
    rw [← LinkLayerNdWire.to_be_bytes16_val, ip6Of_toList_eq, link_toWire_ofWire_list]
  have hpdst_ip : Wire.beBytes 16 (LinkNdChecksum.destination env).val = ip.pseudoDestination.toList.map _root_.Link.toWire := by
    simp only [LinkNdChecksum.destination, env, ip, _root_.Link.Nd.IpFields.pseudoDestination, List.isEmpty_nil, ↓reduceIte]
    rw [← LinkLayerNdWire.to_be_bytes16_val, ip6Of_toList_eq, link_toWire_ofWire_list]
  obtain ⟨r, hr, hrspec⟩ := LinkNdEncode.put_message_refines env msg.header sl ip
    (LinkLayerNdWire.ip6Of_eq_ip6 msg.source) (LinkLayerNdWire.ip6Of_eq_ip6 msg.destination)
    (by simp [ip, env, LinkWire.hop_limit_eq]) hsrc_ip hpdst_ip
  obtain ⟨pm, hpm_ok⟩ := hok sl opt_post.bytes_eq
  rw [hpm_ok, ok.injEq] at hr; subst hr
  obtain ⟨_, _, _, _, _, c, _, hwrites, _, _, _, _, _, _, hcsum, _⟩ := hrspec
  let W : Octets := LinkNdFixed.wireOf c msg.header ++ sl.val
  have hW_len : W.length = (LinkNdEmitRfc.kindOf msg.header).fixedLen + LinkLayerNdWire.optLen msg := by
    simp only [W, List.length_append, LinkNdFixed.wireOf_length, LinkNdEmitRfc.wireLen_val,
      opt_post.bytes_eq, LinkLayerNdWire.optBytes_length]
  obtain ⟨i1, hi1, hi1v⟩ := LinkStationSend.ok_of_spec
    (Usize.sub_spec (x := p.len) (y := ndwire.IPV6_HEADER)
      (by rw [Slice.len_val]; simp [Slice.length, hp_len, LinkEffect.ipv6_header_eq]; omega))
  let payload : U16 := UScalar.cast .U16 i1
  have hpay_val : payload.val = W.length := by
    have hi1_eq : i1.val = W.length := by
      rw [Slice.len_val] at hi1v; simp [Slice.length, hp_len, LinkEffect.ipv6_header_eq] at hi1v; omega
    rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; rw [Nat.mod_eq_of_lt (by omega), hi1_eq]
  have hss : ∀ (s : Slice U8) (k : Nat) (x : Slice U8), (s.setSlice! k x).val = s.val.setSlice! k x.val :=
    fun _ _ _ => by simp [Slice.setSlice!]
  obtain ⟨⟨s1, b0⟩, hidx0, _, hs1l, hb0⟩ := LinkStationSend.ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec { start := 0#usize, «end» := 4#usize } p (by decide) (by simp [Slice.length, hp_len]; omega))
  let a0 := core.num.U32.to_be_bytes 1610612736#u32
  have ha0v : a0.val = [96#u8, 0#u8, 0#u8, 0#u8] := by rw [LinkLayerArp.to_be_bytes4_val]; decide
  obtain ⟨s3, hcp0, hs3v⟩ := LinkLayerNdWire.copy_from_slice_u8_spec s1 a0.to_slice
    (by simp [Slice.length, Array.val_to_slice, a0.property] at hs1l ⊢; omega)
  let p1 := b0 s3
  have hp1v : p1.val = [96#u8, 0#u8, 0#u8, 0#u8] ++ p.val.drop 4 := by
    dsimp only [p1]; rw [hb0 s3, hss, show s3.val = [96#u8, 0#u8, 0#u8, 0#u8] by simpa [Array.val_to_slice, ha0v] using hs3v,
      LinkStationSend.setSlice_eq p.val _ (0#usize).val (by simp [hp_len]; omega)]; simp
  have hp1l : p1.val.length = p.val.length := by rw [hp1v]; simp [hp_len]; omega
  obtain ⟨⟨s4, b1⟩, hidx1, _, hs4l, hb1⟩ := LinkStationSend.ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec { start := 4#usize, «end» := 6#usize } p1 (by decide) (by simp [Slice.length, hp1l, hp_len]; omega))
  let a1 := core.num.U16.to_be_bytes payload
  have ha1v : a1.val = Wire.beBytes 2 W.length := by rw [LinkStationSend.to_be16, hpay_val]
  obtain ⟨s6, hcp1, hs6v⟩ := LinkLayerNdWire.copy_from_slice_u8_spec s4 a1.to_slice (by simp [Slice.length, Array.val_to_slice, a1.property] at hs4l ⊢; omega)
  let p2 := b1 s6
  have hp2v : p2.val = [96#u8, 0#u8, 0#u8, 0#u8] ++ a1.val ++ p.val.drop 6 := by
    dsimp only [p2]; rw [hb1 s6, hss, show s6.val = a1.val by simpa [Array.val_to_slice] using hs6v,
      LinkStationSend.setSlice_eq p1.val a1.val (4#usize).val (by rw [hp1l, a1.property]; simp [hp_len]; omega), hp1v]
    simp [a1.property, List.drop_drop]
  have hp2l : p2.val.length = p.val.length := by rw [hp2v]; simp [a1.property, hp_len]; omega
  have hset_app : ∀ (l1 : List U8) (x y : U8) (l2 : List U8), (l1 ++ x :: l2).set l1.length y = l1 ++ y :: l2 :=
    fun l1 x y l2 => by induction l1 with | nil => rfl | cons _ _ ih => exact congrArg (_ :: ·) ih
  obtain ⟨p3, hp3, hp3v⟩ := LinkStationSend.ok_of_spec (Slice.update_spec p2 6#usize ndwire.ICMP6 (by simp [Slice.length, hp2l, hp_len]; omega))
  have hp3v' : p3.val = [96#u8, 0#u8, 0#u8, 0#u8] ++ a1.val ++ [58#u8] ++ p.val.drop 7 := by
    rw [hp3v, LinkLayerArp.slice_set_val, hp2v]
    let x6 : U8 := p.val[6]'(by omega)
    have h6 : p.val.drop 6 = x6 :: p.val.drop 7 := List.drop_eq_getElem_cons (by omega)
    have hl6 : ([96#u8, 0#u8, 0#u8, 0#u8] ++ a1.val).length = 6 := by simp [a1.property]
    rw [h6, show (6#usize).val = 6 from rfl, ← hl6, hset_app]; simp [LinkEffect.icmp6_eq, List.append_assoc]
  have hp3l : p3.val.length = p.val.length := by rw [hp3v']; simp [a1.property, hp_len]; omega
  obtain ⟨p4, hp4, hp4v⟩ := LinkStationSend.ok_of_spec (Slice.update_spec p3 7#usize fictionet_proto_link.ndp.HOP_LIMIT (by simp [Slice.length, hp3l, hp_len]; omega))
  have hp4v' : p4.val = [96#u8, 0#u8, 0#u8, 0#u8] ++ a1.val ++ [58#u8, 255#u8] ++ p.val.drop 8 := by
    rw [hp4v, LinkLayerArp.slice_set_val, hp3v']
    let x7 : U8 := p.val[7]'(by omega)
    have h7 : p.val.drop 7 = x7 :: p.val.drop 8 := List.drop_eq_getElem_cons (by omega)
    have hl7 : ([96#u8, 0#u8, 0#u8, 0#u8] ++ a1.val ++ [58#u8]).length = 7 := by simp [a1.property]
    rw [h7, show (7#usize).val = 7 from rfl, ← hl7, hset_app]; simp [LinkWire.hop_limit_eq, List.append_assoc]
  have hp4l : p4.val.length = p.val.length := by rw [hp4v']; simp [a1.property, hp_len]; omega
  obtain ⟨⟨s7, b2⟩, hidx2, _, hs7l, hb2⟩ := LinkStationSend.ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec { start := 8#usize, «end» := 24#usize } p4 (by decide) (by simp [Slice.length, hp4l, hp_len]; omega))
  let a2 := core.num.U128.to_be_bytes msg.source
  obtain ⟨s9, hcp2, hs9v⟩ := LinkLayerNdWire.copy_from_slice_u8_spec s7 a2.to_slice (by simp [Slice.length, Array.val_to_slice, a2.property] at hs7l ⊢; omega)
  let p5 := b2 s9
  have hp5v : p5.val = [96#u8, 0#u8, 0#u8, 0#u8] ++ a1.val ++ [58#u8, 255#u8] ++ a2.val ++ p.val.drop 24 := by
    dsimp only [p5]; rw [hb2 s9, hss, show s9.val = a2.val by simpa [Array.val_to_slice] using hs9v,
      LinkStationSend.setSlice_eq p4.val a2.val (8#usize).val (by rw [hp4l, a2.property]; simp [hp_len]; omega), hp4v']
    have hl8 : ([96#u8, 0#u8, 0#u8, 0#u8] ++ a1.val ++ [58#u8, 255#u8]).length = 8 := by simp [a1.property]
    rw [show (8#usize).val = 8 from rfl, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      List.drop_append, List.drop_of_length_le (by omega), List.nil_append, hl8, List.drop_drop]; simp [a2.property]
  have hp5l : p5.val.length = p.val.length := by rw [hp5v]; simp [a1.property, a2.property, hp_len]; omega
  obtain ⟨⟨s10, b3⟩, hidx3, _, hs10l, hb3⟩ := LinkStationSend.ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec { start := 24#usize, «end» := 40#usize } p5 (by decide) (by simp [Slice.length, hp5l, hp_len]; omega))
  let a3 := core.num.U128.to_be_bytes msg.destination
  obtain ⟨s12, hcp3, hs12v⟩ := LinkLayerNdWire.copy_from_slice_u8_spec s10 a3.to_slice (by simp [Slice.length, Array.val_to_slice, a3.property] at hs10l ⊢; omega)
  let p6 := b3 s12
  let hdrU8 : Octets := [96#u8, 0#u8, 0#u8, 0#u8] ++ a1.val ++ [58#u8, 255#u8] ++ a2.val ++ a3.val
  have hhdr_eq : hdrU8 = header6 0 W.length 255 a2.val a3.val := by
    unfold header6; simp only [hdrU8, ha1v]
    have h6000 : Wire.beBytes 2 (0x6000 + 0 * 16) ++ [0#u8, 0#u8] = [96#u8, 0#u8, 0#u8, 0#u8] := by decide
    have h255 : Wire.byte 255 = 255#u8 := by decide
    rw [h6000, h255]
  have hhdr_len : hdrU8.length = 40 := by simp [hdrU8, a1.property, a2.property, a3.property]
  have hp6v : p6.val = hdrU8 ++ p.val.drop 40 := by
    dsimp only [p6]; rw [hb3 s12, hss, show s12.val = a3.val by simpa [Array.val_to_slice] using hs12v,
      LinkStationSend.setSlice_eq p5.val a3.val (24#usize).val (by rw [hp5l, a3.property]; simp [hp_len]; omega), hp5v]
    have hl24 : ([96#u8, 0#u8, 0#u8, 0#u8] ++ a1.val ++ [58#u8, 255#u8] ++ a2.val).length = 24 := by simp [a1.property, a2.property]
    rw [show (24#usize).val = 24 from rfl, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      List.drop_append, List.drop_of_length_le (by omega), List.nil_append, hl24, List.drop_drop]; simp [hdrU8, a3.property]
  have hp6l : p6.val.length = p.val.length := by rw [hp6v, List.length_append, hhdr_len]; simp [hp_len]; omega
  obtain ⟨⟨s13, b4⟩, hidx4, hs13v, _, hb4⟩ := LinkStationSend.ok_of_spec
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec
      { start := ndwire.IPV6_HEADER } p6 (by simp [Slice.length, hp6l, hp_len, LinkEffect.ipv6_header_eq]; omega))
  have hs13l : s13.val.length = W.length := by
    rw [hs13v, List.length_drop, hp6l, hp_len]; simp [LinkEffect.ipv6_header_eq]; omega
  obtain ⟨R, hR0, hRstep⟩ := (LinkRfc.writes_iff _ _ _).mp hwrites
  obtain ⟨n, done, pm', s14, hemit, hn, hs14v, -, -⟩ := hRstep pm W hR0 s13
  have hs14_eq : s14.val = W := by
    have hn_eq : n.val = W.length := by rw [hn, hs13l, Nat.min_self]
    rw [hs14v, hn_eq, List.take_of_length_le (le_refl _), List.drop_of_length_le (by rw [hs13l]), List.append_nil]
  let p' := b4 s14
  have hp'v : p'.val = hdrU8 ++ W := by
    dsimp only [p']; rw [hb4 s14, hs14_eq]
    have h40 : ndwire.IPV6_HEADER.val = 40 := by simp [LinkEffect.ipv6_header_eq]
    rw [LinkStationSend.setSlice_eq p6.val W ndwire.IPV6_HEADER.val (by rw [h40, hp6l, hp_len]; omega),
      h40, List.drop_of_length_le (by rw [hp6l, hp_len]; omega), List.append_nil, hp6v,
      List.take_append_of_le_length (by rw [hhdr_len]), List.take_of_length_le (by rw [hhdr_len])]
  have hwrite_run : ndwire.write msg data p = ok p' := by
    unfold ndwire.write ndwire.sent_envelope
    rw [opt_post.run, Std.bind_ok, Std.uncurry_apply_pair, opt_post.sliced]
    simp only [Std.bind_ok]
    change Std.bind (fictionet_proto_link.ndp.PutMessage.new env msg.header sl) _ = _
    rw [hpm_ok, Std.bind_ok]; dsimp only
    rw [hi1, Std.bind_ok]; simp only [lift, Std.bind_ok]
    have hidx0' : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) p { start := 0#usize, «end» := 4#usize } = ok (s1, b0) := hidx0
    have hidx1' : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) p1 { start := 4#usize, «end» := 6#usize } = ok (s4, b1) := hidx1
    have hidx2' : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) p4 { start := 8#usize, «end» := 24#usize } = ok (s7, b2) := hidx2
    have hidx3' : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) p5 { start := 24#usize, «end» := 40#usize } = ok (s10, b3) := hidx3
    have hidx4' : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8) p6 { start := ndwire.IPV6_HEADER } = ok (s13, b4) := hidx4
    have hemit' : fictionet_proto_link.ndp.PutMessage.Insts.Fictionet_codecEmitEmit.emit pm s13 = ok ((n, done), pm', s14) := hemit
    simp only [hidx0', hcp0, hidx1', hcp1, hp3, hp4, hidx2', hcp2, hidx3', hcp3, hidx4', hemit',
      Std.bind_ok, Std.uncurry_apply_pair, p', p6, p5, p2, p1, payload, a0, a1, a2, a3]
  let out' := backEth p'
  have hout1vl : out1.val.length = out.length := hout1l
  have hout'v : out'.val = ether msg.to.val me.val 0x86dd ++ header6 0 W.length 255 a2.val a3.val ++ W := by
    dsimp only [out']; rw [hbackEth p']
    have h14 : HEADER.val = 14 := by simp [LinkEffect.header_eq]
    have hp'l : p'.val.length = p.val.length := by rw [hp'v, List.length_append, hhdr_len]; omega
    rw [LinkStationSend.setSlice_eq out1.val p'.val HEADER.val (by rw [h14, hp'l, hp_len, hout1vl, hlen]; omega)]
    have htake : out1.val.take 14 = ether msg.to.val me.val 0x86dd := by
      rw [hout1v]
      have h14l : (msg.to.val ++ me.val ++ (core.num.U16.to_be_bytes IPV6).val).length = 14 := by
        simp [msg.to.property, me.property, (core.num.U16.to_be_bytes IPV6).property]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      unfold ether; rw [LinkStationSend.to_be16 IPV6, show (IPV6 : U16).val = 0x86dd by simp [LinkEffect.ipv6_eq]]
    rw [h14, htake, List.drop_of_length_le (by rw [hp'l, hp_len, hout1vl, hlen]; omega), List.append_nil,
      hp'v, hhdr_eq, List.append_assoc]
  have hout'l : out'.length = out.length := by
    dsimp only [out']; rw [Slice.length, hbackEth p', List.length_setSlice!]; exact hout1vl
  have hholds : Holds (pseudo W.length a2.val a3.val ++ W) :=
    holds_of_nd_checksum msg.source msg.destination W (by omega) hcsum
  refine ⟨out', W, ?_, hout'l, hW_len, hout'v, ?_, ?_⟩
  · have hidxEth' : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8) out1 { start := HEADER } = ok (p, backEth) := hidxEth
    rw [hout1, Std.bind_ok, hidxEth', Std.bind_ok, Std.uncurry_apply_pair, hwrite_run, Std.bind_ok]
  · intro r s o t hhdr
    have hflags : (core.num.U32.to_be_bytes (LinkNdFixed.naFlags r s o)).val =
        Wire.byte (((if r then 4 else 0) + (if s then 2 else 0) + (if o then 1 else 0)) * 32) :: Wire.beBytes 3 0 := by
      rw [LinkLayerArp.to_be_bytes4_val]; cases r <;> cases s <;> cases o <;> (simp only [LinkNdFixed.naFlags, CodecMeaning.uintOf]; decide)
    refine ⟨(core.num.U16.to_be_bytes c).val, (core.num.U16.to_be_bytes c).property, ?_, hholds⟩
    simp only [W, hhdr, opt_post.bytes_eq, LinkNdFixed.wireOf, fictionet_proto_link.ndp.fixed.Neighbor.bytes, hflags]
    have h136 : fictionet_proto_link.ndp.kind.NEIGHBOR_ADVERTISEMENT = Wire.byte 136 := by unfold fictionet_proto_link.ndp.kind.NEIGHBOR_ADVERTISEMENT; decide
    have h0 : (0#u8 : U8) = Wire.byte 0 := rfl
    rw [h136, h0]; simp only [List.append_assoc, List.cons_append, List.nil_append]
  · intro t hhdr
    have hflags : (core.num.U32.to_be_bytes 0#u32).val = Wire.byte 0 :: Wire.beBytes 3 0 := by rw [LinkLayerArp.to_be_bytes4_val]; decide
    refine ⟨(core.num.U16.to_be_bytes c).val, (core.num.U16.to_be_bytes c).property, ?_, hholds⟩
    simp only [W, hhdr, opt_post.bytes_eq, LinkNdFixed.wireOf, fictionet_proto_link.ndp.fixed.Neighbor.bytes, hflags]
    have h135 : fictionet_proto_link.ndp.kind.NEIGHBOR_SOLICITATION = Wire.byte 135 := by unfold fictionet_proto_link.ndp.kind.NEIGHBOR_SOLICITATION; decide
    have h0 : (0#u8 : U8) = Wire.byte 0 := rfl
    rw [h135, h0]; simp only [List.append_assoc, List.cons_append, List.nil_append]

end RouterProofs.Contained.Link
