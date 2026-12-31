import RouterProofs.Contained.Link.PlacesOwedUpOps

/-! # `PlacesOwedUpInvWith` preservation across `prepare`, `emit`, and `want` -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link RouterAccept
open RouterProofs.Effect.Places (PLink placesMem)
open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Contained.Link

theorem placesOwedUpInv_prepare {mode : NoSourceMode} {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s s' : PLink} {now : U64} {o}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet) (hou : PlacesOwedUpInvWith mode p v s)
    (hguard : mode = .normal → NoDueForgetNoSource v.ms s) (hms : now.val = v.ms)
    (hprep : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare placesMem s now = ok (o, s')) :
    PlacesOwedUpInvWith mode p v s' := by
  have hsettle : ∀ {s1 s2 s3 : PLink}, LinkEffect.PrepareSettle placesMem s now s1 s2 s3 →
      PlacesLinkStateRel p set v s3 ∧ s3.medium = .Ethernet ∧ s3.now = s1.now ∧ PlacesOwedUpInvWith mode p v s3 := by
    intro s1 s2 s3 ps
    have hs1_eq : s1 = LinkEffect.advancedLink s now := Library.ok_inj (ps.advance.symm.trans (LinkEffect.advance_eq placesMem s now))
    subst hs1_eq
    have hs1_now : (LinkEffect.advancedLink s now).now.val = v.ms := by
      rw [show (LinkEffect.advancedLink s now).now = now from places_advancedNow_eq_of_le_ms (h.asked_inv heth).now_le_ms hms]; exact hms
    have hs1_rel : PlacesLinkStateRel p set v (LinkEffect.advancedLink s now) :=
      places_clock_deferral_preserves h
        (Effect.Interface.places_advance_inv h.inv ps.advance)
        (Top.places_advance_extra_inv h.extra ps.advance) rfl
        (by change s.now.val ≤ (LinkEffect.advancedNow s.now now).val; rw [LinkEffect.advancedNow_val]; exact Nat.le_max_right _ _)
        (fun _ => by omega)
    have h2 : PlacesLinkStateRel p set v s2 ∧ s2.medium = .Ethernet ∧ s2.now = (LinkEffect.advancedLink s now).now ∧
        PlacesOwedUpInvWith mode p v s2 ∧ (mode = .normal → NoDueForgetNoSource v.ms s2) := by
      cases ps.timers with
      | early _ => exact ⟨hs1_rel, heth, rfl, hou, hguard⟩
      | due _ htim =>
        obtain ⟨hr2, he2, hn2⟩ := places_timers_eth_preserves hs1_rel heth htim (by omega)
        exact ⟨hr2, he2, hn2, placesOwedUpInv_timers hs1_rel heth hou
            (fun hnorm => ⟨hguard hnorm, by have := hs1_rel.extra.now_lt_max; omega⟩) (by omega) htim,
          fun hnorm => places_noDueForgetNoSource_timers hs1_rel.inv hs1_rel.extra (hguard hnorm)
            (by have := hs1_rel.extra.now_lt_max; omega) htim⟩
    cases ps.prune with
    | empty _ => exact ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1⟩
    | owed _ hpr =>
      rw [LinkEffect.prune_owed_eq] at hpr
      obtain ⟨settled, hst, hexp⟩ := Library.bind_ok_inv hpr
      have hst' : PlacesLinkStateRel p set v settled ∧ settled.medium = .Ethernet ∧ settled.now = s2.now ∧ PlacesOwedUpInvWith mode p v settled := by
        split at hst
        · obtain ⟨hr, he, hn⟩ := places_timers_eth_preserves h2.1 h2.2.1 hst (by omega)
          exact ⟨hr, he, hn, placesOwedUpInv_timers h2.1 h2.2.1 h2.2.2.2.1
            (fun hnorm => ⟨h2.2.2.2.2 hnorm, by have := hs1_rel.extra.now_lt_max; omega⟩) (by omega) hst⟩
        · obtain rfl := Library.ok_inj hst; exact ⟨h2.1, h2.2.1, rfl, h2.2.2.2.1⟩
      obtain ⟨hr3, he3, hn3⟩ := places_expire_anycast_owed_eth_preserves hst'.1 hst'.2.1 hexp
      have hke := LinkEffect.expire_anycast_owed_keeps_parts placesMem hexp
      exact ⟨hr3, he3, hn3.trans (hst'.2.2.1.trans h2.2.2.1),
        placesOwedUpInv_of_fields hst'.2.2.2 hke.owed_up hke.owed_up_start hke.owed_up_len
          hke.neighbours hke.ipv4_broadcasts hke.broadcasts_len (congrArg nd.Nd.cache hke.nd)⟩
  have harp : ∀ {t l : PLink} {o'}, PlacesLinkStateRel p set v t → t.medium = .Ethernet → PlacesOwedUpInvWith mode p v t →
      LinkEffect.PrepareArp placesMem t.now t o' l → PlacesOwedUpInvWith mode p v l := by
    intro t l o' ht het hout ha
    cases ha with
    | quiet _ => exact hout
    | request _ hreq =>
      cases (LinkEffect.request_header_effect placesMem t o' l).mp hreq with
      | early _ => exact hout
      | scanned _ hfail hscan =>
        have houA := placesOwedUpInv_fail_due_arp ht het hout rfl hfail
        have hfr := hscan.frame
        exact placesOwedUpInv_of_fields houA (by rw [hfr]) (by rw [hfr]) (by rw [hfr])
          (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr])
  cases (LinkEffect.prepare_effect placesMem s now o s').mp hprep with
  | owed ps _ _ _ _ _ => exact (hsettle ps).2.2.2
  | nd ps _ _ _ _ _ => exact (hsettle ps).2.2.2
  | held ps _ hh =>
    have hs3 := (hsettle ps).2.2.2
    cases hh <;> exact placesOwedUpInv_of_fields hs3 rfl rfl rfl rfl rfl rfl rfl
  | @due _ _ s3 _ _ d _ ps _ _ _ _ _ hnext ha =>
    obtain ⟨hr3, he3, hn3, hou3⟩ := hsettle ps
    obtain ⟨hdue_dad, hdue_cache, hdue_ns, hdue_ns_t⟩ := Top.places_next_due_le_dad_and_ns hr3.inv.own_len_le hnext
    have hr3' : PlacesLinkStateRel p set v { s3 with due := d } :=
      places_eth_rel_of_core_eq hr3 he3 (Top.placesLinkInv_copy hr3.inv)
        { hr3.extra with due_le_dad := hdue_dad, due_le_cache := hdue_cache, due_le_ns := hdue_ns, due_le_ns_tentative := hdue_ns_t }
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (hr3.owed_inv he3)
    have ha' : LinkEffect.PrepareArp placesMem ({ s3 with due := d } : PLink).now { s3 with due := d } o s' := by
      rw [← hn3] at ha; exact ha
    exact harp hr3' he3 hou3 ha'
  | idle ps _ _ _ ha =>
    obtain ⟨hr3, he3, hn3, hou3⟩ := hsettle ps
    rw [← hn3] at ha; exact harp hr3 he3 hou3 ha

theorem placesOwedUpInv_emit {mode : NoSourceMode} {R : Type} {p : Nat} {v v' : View R}
    {s s' : PLink} {now : U64} {out out' : Slice U8}
    (hou : PlacesOwedUpInvWith mode p v s) (hmv : LinkEmittedMove p out'.val v v')
    (hemit : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit placesMem s now out = ok (s', out')) :
    PlacesOwedUpInvWith mode p v' s' := by
  have hlk_zero : ∀ lk ∈ v.lookups, lk.left = 0 → lk ∈ v'.lookups := by
    intro lk hlk h0
    cases hmv with
    | tests _ _ _ | answers _ _ _ => exact hlk
    | asks _ hmay _ _ =>
      cases hmay with
      | again _ => exact hlk
      | @first before others last left hruns =>
        rw [hruns] at hlk; simp only [List.mem_append, List.mem_cons] at hlk
        rcases hlk with hm1 | rfl | hm2
        · exact List.mem_append_left _ hm1
        · simp at h0
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hm2)
  have hlk_hop : ∀ hop, (∃ lk ∈ v.lookups, lk.hop = hop) → ∃ lk ∈ v'.lookups, lk.hop = hop := by
    intro hop ⟨lk, hlk, hhop⟩
    cases hmv with
    | tests _ _ _ | answers _ _ _ => exact ⟨lk, hlk, hhop⟩
    | asks _ hmay _ _ =>
      cases hmay with
      | again _ => exact ⟨lk, hlk, hhop⟩
      | @first before others last left hruns =>
        rw [hruns] at hlk; simp only [List.mem_append, List.mem_cons] at hlk
        rcases hlk with hm1 | rfl | hm2
        · exact ⟨lk, List.mem_append_left _ hm1, hhop⟩
        · exact ⟨{ hop := _, last := v.ms, left := left },
            List.mem_append_right _ (List.mem_cons_self ..), hhop⟩
        · exact ⟨lk, List.mem_append_right _ (List.mem_cons_of_mem _ hm2), hhop⟩
  have hheld_eq : v'.held = v.held := by cases hmv with | asks _ hmay _ _ => cases hmay <;> rfl | tests | answers => rfl
  have hms_eq : v'.ms = v.ms := by cases hmv with | asks _ hmay _ _ => cases hmay <;> rfl | tests | answers => rfl
  have hstep : s'.owed_up = s.owed_up ∧ s'.owed_up_start = s.owed_up_start ∧ s'.owed_up_len = s.owed_up_len ∧
      s'.ipv4_broadcasts = s.ipv4_broadcasts ∧ s'.broadcasts_len = s.broadcasts_len ∧
      (∀ addr, (∀ n ∈ s.neighbours.val, n.address = addr → n.kept = .Empty) →
        ∀ n ∈ s'.neighbours.val, n.address = addr → n.kept = .Empty) ∧
      (∀ addr, (∀ n ∈ s.nd.cache.val, n.address = addr → n.failed = true) →
        ∀ n ∈ s'.nd.cache.val, n.address = addr → n.failed = true) ∧
      (∀ addr, (∃ n ∈ s.nd.cache.val, n.address = addr ∧ n.failed = false ∧ n.entry.reach ≠ .Incomplete) →
        ∃ n ∈ s'.nd.cache.val, n.address = addr ∧ n.failed = false ∧ n.entry.reach ≠ .Incomplete) :=
    places_emit_pres (P := fun t => t.owed_up = s.owed_up ∧ t.owed_up_start = s.owed_up_start ∧ t.owed_up_len = s.owed_up_len ∧
      t.ipv4_broadcasts = s.ipv4_broadcasts ∧ t.broadcasts_len = s.broadcasts_len ∧
      (∀ addr, (∀ n ∈ s.neighbours.val, n.address = addr → n.kept = .Empty) →
        ∀ n ∈ t.neighbours.val, n.address = addr → n.kept = .Empty) ∧
      (∀ addr, (∀ n ∈ s.nd.cache.val, n.address = addr → n.failed = true) →
        ∀ n ∈ t.nd.cache.val, n.address = addr → n.failed = true) ∧
      (∀ addr, (∃ n ∈ s.nd.cache.val, n.address = addr ∧ n.failed = false ∧ n.entry.reach ≠ .Incomplete) →
        ∃ n ∈ t.nd.cache.val, n.address = addr ∧ n.failed = false ∧ n.entry.reach ≠ .Incomplete))
      ⟨rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun _ h => h, fun _ h => h⟩
      (fun ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ e1 e2 e3 e4 _ _ e6 e7 _ _ e10 _ =>
        ⟨e1.trans a1, e2.trans a2, e3.trans a3, e6.trans a4, e7.trans a5,
         fun addr h0 => e4 ▸ a6 addr h0, fun addr h0 => e10 ▸ a7 addr h0, fun addr h0 => e10 ▸ a8 addr h0⟩)
      (fun _ hed => by
        obtain ⟨_, _, e1, e2, e3, e4, _, _, e6, e7, _, e10, _, _⟩ := places_emit_dad_frame hed
        exact ⟨e1, e2, e3, e6, e7, fun _ h => e4 ▸ h, fun _ h => e10 ▸ h, fun _ h => e10 ▸ h⟩)
      (fun {ns _ _} _ _ hens => by
        obtain ⟨_, _, e1, e2, e3, e4, _, _, e6, e7, _, _, _, _, en, dl, hget, hback, _⟩ := places_emit_ns_frame hens
        let en' : nd.Neighbour6 := { en with since := (LinkEffect.advancedLink s now).now, deadline := dl, sent := core.num.U8.saturating_add en.sent 1#u8, want_ns := .Nothing, ns_spaced_from := .At (LinkEffect.advancedLink s now).now }
        refine ⟨e1, e2, e3, e6, e7, fun _ h => e4 ▸ h, fun addr hf n hn hna => ?_, fun addr ⟨n, hn, hna, hnf, hnr⟩ => ?_⟩
        · rw [hback] at hn; rcases List.mem_or_eq_of_mem_set hn with hm | rfl
          · exact hf n hm hna
          · exact hf en (List.mem_of_getElem? hget) hna
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
          by_cases hji : j = ns.val
          · subst hji
            have heq : (s.nd.cache.val[ns.val]'hj) = en := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hget)
            exact ⟨en', by rw [hback]; exact List.mem_of_getElem? (by dsimp only [LinkEffect.advancedLink]; exact List.getElem?_set_self hj),
              show en.address = addr from heq ▸ hna, show en.failed = false from heq ▸ hnf, show en.entry.reach ≠ .Incomplete from heq ▸ hnr⟩
          · exact ⟨s.nd.cache.val[j]'hj, by rw [hback]; exact List.mem_of_getElem? (by dsimp only [LinkEffect.advancedLink]; rw [List.getElem?_set_ne (Ne.symm hji), List.getElem?_eq_getElem hj]), hna, hnf, hnr⟩)
      (fun {s2 _ _ _} h2 _ hwr => by
        obtain ⟨at', count, hwant, hlen, hsame, hoth⟩ := LinkEffect.write_request_effect placesMem hwr
        by_cases heq : at' = count
        · rw [hsame heq]; exact h2
        · have hw := hoth heq
          obtain ⟨_, back, hasMut, n1, put, sent1, him, hrows⟩ := hw.rows
          change Array.Insts.CoreConvertAsMutSlice.as_mut _ = ok (_, back) at hasMut
          rw [LinkLayerState.array_as_mut_eq] at hasMut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hasMut
          let n1' : Neighbour := { n1 with kept := .Unresolved, sent := sent1, asked := .At s2.now }
          obtain ⟨_, hget, hback⟩ := places_slice_index_mut_set _ him n1'
          have hpend : LinkEffect.isPending n1.kept = true := by
            cases (LinkEffect.wanted_effect placesMem _ _ at').mp hwant with
            | unaddressed hlen2 _ => rw [hlen] at hlen2; exact absurd (Library.ok_inj hlen2).symm heq
            | scan hlen2 _ hfirst =>
              rw [hlen] at hlen2; obtain rfl := Library.ok_inj hlen2
              cases hfirst with
              | none _ => exact absurd rfl heq
              | hit _ _ _ hhit =>
                cases hhit with
                | hit asRef read asks =>
                  change Array.Insts.CoreConvertAsRefSlice.as_ref _ = ok _ at asRef
                  rw [LinkLayerState.array_as_ref_eq] at asRef; obtain rfl := Library.ok_inj asRef
                  obtain ⟨_, hget2⟩ := places_slice_get_eq _ read
                  rw [hget] at hget2; obtain rfl := Option.some.inj hget2
                  exact (LinkEffect.asksNow_eq_true n1 _).mp asks |>.1
          refine ⟨hw.keeps.owed_up.trans h2.1, hw.keeps.owed_up_start.trans h2.2.1,
            hw.keeps.owed_up_len.trans h2.2.2.1, hw.keeps.ipv4_broadcasts.trans h2.2.2.2.1,
            hw.keeps.broadcasts_len.trans h2.2.2.2.2.1, fun addr hemp n hn hna => ?_,
            fun addr hf => by rw [hw.keeps.nd]; exact h2.2.2.2.2.2.2.1 addr hf,
            fun addr hl => by rw [hw.keeps.nd]; exact h2.2.2.2.2.2.2.2 addr hl⟩
          rw [hrows, hback] at hn
          rcases List.mem_or_eq_of_mem_set hn with hm | rfl
          · exact h2.2.2.2.2.2.1 addr hemp n hm hna
          · have he := h2.2.2.2.2.2.1 addr hemp n1 (List.mem_of_getElem? hget) hna
            rw [he] at hpend; simp [LinkEffect.isPending] at hpend)
      hemit
  intro k hk item hget
  rw [hstep.1, hstep.2.1] at hget; rw [hstep.2.2.1] at hk
  have h1 := hou k hk item hget
  cases item with
  | Unreachable4 addr =>
    obtain ⟨⟨lk, hlk, hhop, hleft, hlast⟩, hbh, hmc, hemp⟩ := h1
    exact ⟨⟨lk, hlk_zero lk hlk hleft, hhop, hleft, hms_eq ▸ hlast⟩,
      by unfold Link.broadcast_hop4 Link.broadcast4 at hbh ⊢; rw [hstep.2.2.2.1, hstep.2.2.2.2.1]; exact hbh,
      hmc, hstep.2.2.2.2.2.1 addr hemp⟩
  | Unreachable addr =>
    obtain ⟨⟨lk, hlk, hhop, hleft, hlast⟩, ha0, hmc, hf⟩ := h1
    exact ⟨⟨lk, hlk_zero lk hlk hleft, hhop, hleft, hms_eq ▸ hlast⟩,
      ha0, hmc, hstep.2.2.2.2.2.2.1 addr hf⟩
  | NoSource addr =>
    obtain ⟨hor, ha0, hmc⟩ := h1
    refine ⟨hor.elim (fun himp => Or.inl fun hpkt => hlk_hop _ (himp (hheld_eq ▸ hpkt))) (fun hr => Or.inr ?_), ha0, hmc⟩
    cases mode with
    | normal => exact hstep.2.2.2.2.2.2.2 addr hr
    | backed | snapshot _ => exact hr
  | Address _ | Parameters _ | GivenUp _ => trivial

theorem placesOwedUpInv_want {mode : NoSourceMode} {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s s' : PLink} {now : U64} {req : fictionet_interface_packets.Frame U32}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet) (hou : PlacesOwedUpInvWith mode p v s)
    (hguard : mode = .normal → NoDueForgetNoSource v.ms s) (hms : now.val = v.ms)
    (hwant : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want placesMem s now req = ok s') :
    PlacesOwedUpInvWith mode p v s' := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want at hwant
  rw [heth] at hwant; simp only [Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hwant
  obtain ⟨s1, hadv, hwant⟩ := Library.bind_ok_inv hwant
  have hs1_eq : s1 = LinkEffect.advancedLink s now := by
    have hmeq : { s with medium := .Ethernet } = s := by cases s; simp only at heth; subst heth; rfl
    rw [hmeq, LinkEffect.advance_eq] at hadv; exact (Library.ok_inj hadv).symm
  subst hs1_eq
  have hs1_now : (LinkEffect.advancedLink s now).now.val = v.ms := by
    rw [show (LinkEffect.advancedLink s now).now = now from places_advancedNow_eq_of_le_ms (h.asked_inv heth).now_le_ms hms]; exact hms
  have hs1_rel : PlacesLinkStateRel p set v (LinkEffect.advancedLink s now) :=
    places_clock_deferral_preserves h
      (Effect.Interface.places_advance_inv h.inv (LinkEffect.advance_eq placesMem s now))
      (Top.places_advance_extra_inv h.extra (LinkEffect.advance_eq placesMem s now)) rfl
      (by change s.now.val ≤ (LinkEffect.advancedNow s.now now).val; rw [LinkEffect.advancedNow_val]; exact Nat.le_max_right _ _)
      (fun _ => by omega)
  cases hnh : req.next_hop with
  | V4 a =>
    rw [hnh] at hwant; simp only [lift, Std.bind_ok] at hwant
    have hdue_ok : ∀ {s2 : PLink},
        LinkEffect.Resolve4Due placesMem (LinkEffect.advancedLink s now) (LinkEffect.advancedLink s now).now s2 →
        PlacesLinkStateRel p set v s2 ∧ s2.medium = .Ethernet ∧ PlacesOwedUpInvWith mode p v s2 := fun hd => by
      cases hd with
      | skip _ => exact ⟨hs1_rel, heth, hou⟩
      | fail _ hfail =>
        obtain ⟨hr2, he2, _⟩ := places_fail_due_arp_eth_preserves hs1_rel heth rfl hfail
        exact ⟨hr2, he2, placesOwedUpInv_fail_due_arp hs1_rel heth hou rfl hfail⟩
    cases (LinkEffect.resolve4_effect placesMem _ _ (core.num.U32.from_be_bytes a) s').mp hwant with
    | group _ => exact hou
    | failed _ _ hdue | unaddressed _ _ _ hdue | held _ _ _ _ _ _ _ hdue => exact (hdue_ok hdue).2.2
    | full _ _ _ _ _ _ _ _ _ hask hdue =>
      have hou2 := (hdue_ok hdue).2.2
      have hka := places_ask_at_frame hask
      exact placesOwedUpInv_of_fields hou2 (by rw [hka]) (by rw [hka]) (by rw [hka])
        (by rw [hka]) (by rw [hka]) (by rw [hka]) (by rw [hka])
    | @taken s2 _ count at_ pSlot _ hopen _ hlen hpl hspot htail hdue =>
      obtain ⟨hs2_rel, hs2_eth, hou2⟩ := hdue_ok hdue
      rw [Effect.Interface.places_neighbours_len_eq] at hlen; obtain rfl := Library.ok_inj hlen
      cases htail with
      | noCredit _ _ _ _ => exact hou2
      | @write _ _ before n back put used1 ready s1m _ _ _ _ _ hforg hmut himut _ hask =>
        have hka := places_ask_at_frame hask
        rw [LinkEffect.forget_neighbour_hint_eq] at hforg; obtain rfl := Library.ok_inj hforg
        change Array.Insts.CoreConvertAsMutSlice.as_mut _ = ok (_, back) at hmut
        rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
        let newRow := LinkEffect.lookupRow at_ 8#usize (LinkEffect.pendingAt at_ 8#usize before) (core.num.U32.from_be_bytes a) n
        obtain ⟨_, hget_n, hback⟩ := places_slice_index_mut_set s2.neighbours himut newRow
        have hnew_addr : newRow.address = core.num.U32.from_be_bytes a := by
          dsimp only [newRow]; unfold LinkEffect.lookupRow; rw [LinkEffect.roundRow_address]
          unfold LinkEffect.startRow
          cases hspot with
          | fresh hlacks _ _ => rw [ite_eq_left hlacks]
          | own hhas _ =>
            rw [ite_eq_right hhas]
            obtain ⟨_, hfound, _⟩ := places_place_of_spec hs2_rel hs2_eth hpl
            obtain ⟨r0, hgr0, _, hra0⟩ := hfound (by have : at_.val ≠ 8 := fun h8 => hhas (UScalar.eq_of_val_eq h8); have := (places_place_of_spec hs2_rel hs2_eth hpl).1; omega)
            rw [hget_n] at hgr0; obtain rfl := Option.some.inj hgr0; exact hra0
        intro k hk' item hget
        rw [show s'.owed_up = s2.owed_up by rw [hka]; rfl, show s'.owed_up_start = s2.owed_up_start by rw [hka]; rfl] at hget
        rw [show s'.owed_up_len = s2.owed_up_len by rw [hka]; rfl] at hk'
        have h1 := hou2 k hk' item hget
        cases item with
        | Unreachable4 addr =>
          obtain ⟨hlk, hbh, hmc, hemp⟩ := h1
          have htold := hopen.told; rw [AddressOctets.u32_to_from] at htold
          have hne_a : addr ≠ core.num.U32.from_be_bytes a :=
            places_owes_failure_false_v4 hs2_rel.inv htold hk' hget
          refine ⟨hlk, by rw [hka]; exact hbh, hmc, fun r hr hra => ?_⟩
          rw [show s'.neighbours.val = s2.neighbours.val.set pSlot.val newRow by rw [hka]; exact hback] at hr
          rcases List.mem_or_eq_of_mem_set hr with hm | rfl
          · exact hemp r hm hra
          · exact absurd (hnew_addr.symm.trans hra).symm hne_a
        | Unreachable addr =>
          obtain ⟨hlk, ha0, hmc, hf⟩ := h1
          exact ⟨hlk, ha0, hmc, by rw [show s'.nd.cache = s2.nd.cache by rw [hka]; rfl]; exact hf⟩
        | NoSource addr =>
          obtain ⟨hor, ha0, hmc⟩ := h1
          refine ⟨hor.elim Or.inl (fun hr => Or.inr ?_), ha0, hmc⟩
          cases mode with
          | normal => rw [show s'.nd.cache = s2.nd.cache by rw [hka]; rfl]; exact hr
          | backed | snapshot _ => exact hr
        | Address _ | Parameters _ | GivenUp _ => trivial
  | V6 a =>
    rw [hnh] at hwant; simp only [lift, Std.bind_ok] at hwant
    unfold discovery.Link.resolve6 at hwant
    obtain ⟨_, _, hwant⟩ := Library.bind_ok_inv hwant
    obtain ⟨_, _, hwant⟩ := Library.bind_ok_inv hwant
    split at hwant
    · obtain rfl := Library.ok_inj hwant; exact hou
    · rename_i hcond
      have hne0 : core.num.U128.from_be_bytes a ≠ 0#u128 := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hcond
        exact hcond.1.1.2
      obtain ⟨s2, hs2, hwant⟩ := Library.bind_ok_inv hwant
      have h2 : PlacesLinkStateRel p set v s2 ∧ s2.medium = .Ethernet ∧ PlacesOwedUpInvWith mode p v s2 ∧
          (mode = .normal → NoDueForgetNoSource v.ms s2) := by
        split at hs2
        · obtain ⟨hr2, he2, _⟩ := places_timers_eth_preserves hs1_rel heth hs2 (by omega)
          exact ⟨hr2, he2, placesOwedUpInv_timers hs1_rel heth hou
              (fun hnorm => ⟨hguard hnorm, by have := hs1_rel.extra.now_lt_max; omega⟩) (by omega) hs2,
            fun hnorm => places_noDueForgetNoSource_timers hs1_rel.inv hs1_rel.extra (hguard hnorm)
              (by have := hs1_rel.extra.now_lt_max; omega) hs2⟩
        · obtain rfl := Library.ok_inj hs2; exact ⟨hs1_rel, heth, hou, hguard⟩
      cases (LinkEffect.resolve6_now_effect placesMem s2 _ (core.num.U128.from_be_bytes a) s').mp hwant with
      | stays _ => exact h2.2.2.1
      | asks hall _ _ _ _ happ =>
        exact placesOwedUpInv_apply6 h2.1 h2.2.1 h2.2.2.1
          (fun hc => by simp [LinkEffect.lookupActions, LinkEffect.no_actions_eq] at hc)
          (fun _ _ k hk hg => by
            have ht := hall.wanted.told; rw [AddressOctets.u128_to_from] at ht
            exact places_owes_failure_false_v6 h2.1.inv ht hk hg rfl)
          (fun hnorm => ⟨(fun hc => by cases hc), fun _ _ => ⟨fun _ _ _ k hk a0 hg0 => by
            have h0 := (h2.2.2.2 hnorm k hk a0 hg0).2.1
            obtain ⟨src, hsrc, hsrc_ne⟩ := hall.source
            exact hsrc_ne (Library.ok_inj (hsrc.symm.trans h0)),
            fun _ n hn hna _ => by
              obtain ⟨at_, hpl, hnotlt⟩ := hall.wanted.absent
              have hlen8 : _ = 8#usize := Library.ok_inj (hall.wanted.size.symm.trans (Effect.Interface.places_cache_len_eq s2.nd))
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
              have hj8 : j < 8 := by rw [s2.nd.cache.property] at hj; exact hj
              have hskip := (Top.places_nd_place_spec hpl).2.2 hall.wanted.specified
              have hge8 : 8 ≤ at_.val := by
                have : ¬ at_.val < 8 := by rw [hlen8] at hnotlt; intro hlt; exact hnotlt (by scalar_tac)
                omega
              exact absurd hna (hskip j (by omega) _ (List.getElem?_eq_getElem hj))⟩⟩)
          happ

/-! ## Ethernet `Link::pull` containment on `Places` -/

private theorem placesOwedUpInv_pop_head {mode : NoSourceMode} {R : Type} {p : Nat} {v : View R}
    {s : PLink} {start len : Usize}
    (hstart_lt : s.owed_up_start.val < 32)
    (hafter : after s.owed_up_start 32#usize = ok start)
    (hlen : len.val + 1 = s.owed_up_len.val)
    (hou : PlacesOwedUpInvWith mode p v s) :
    PlacesOwedUpInvWith mode p v { s with owed_up_start := start, owed_up_len := len } := by
  obtain ⟨st', hst', hst'v⟩ := LinkLayerState.after_spec s.owed_up_start 32#usize hstart_lt (by scalar_tac)
  obtain rfl := Library.ok_inj (hafter.symm.trans hst')
  have hst_mod : start.val = (s.owed_up_start.val + 1) % 32 := by simpa using hst'v
  intro k hk item hget
  dsimp only at hk hget
  have hidx : (start.val + k) % 32 = (s.owed_up_start.val + (k + 1)) % 32 := by
    rw [hst_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 k]
  rw [hidx] at hget
  exact hou (k + 1) (by omega) item hget

private theorem placesOwedUpInv_retryAfterPop {mode : NoSourceMode} {R : Type} {p : Nat} {v : View R}
    {before popped out : PLink}
    (hinv : PlacesLinkInv popped) (heth : before.medium = .Ethernet) (hmed : popped.medium = .Ethernet)
    (hou : PlacesOwedUpInvWith mode p v popped)
    (hrun : LinkEffect.retryAfterPop placesMem before popped = ok out) :
    PlacesOwedUpInvWith mode p v out := by
  rw [LinkEffect.retryAfterPop_ethernet placesMem heth (hmed.trans heth.symm)] at hrun
  split at hrun
  · obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
    split at hrun
    · unfold discovery.Link.owe_parameters at hrun
      obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨⟨_, s1⟩, howe, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
      split at hrun
      · obtain rfl := Library.ok_inj hrun
        have h1 := (places_owe_up_non_unreach_preserves hinv trivial howe).2 hou
        exact placesOwedUpInv_of_fields h1 rfl rfl rfl rfl rfl rfl rfl
      · obtain rfl := Library.ok_inj hrun
        exact (places_owe_up_non_unreach_preserves hinv trivial howe).2 hou
    · obtain rfl := Library.ok_inj hrun; exact hou
  · obtain rfl := Library.ok_inj hrun; exact hou

/-- Unconditional discharge of Ethernet `Link::pull` on router `Places` links
under `.snapshot ks` mode. -/
theorem places_pull_eth {R : Type} {p : Nat} {set : PortSet} {v : View R} {l : PLink}
    {ks : List U128} (now : U64)
    (h : PlacesLinkStateRel p set v l) (heth : l.medium = .Ethernet)
    (hou : PlacesOwedUpInvWith (.snapshot ks) p v l) (hms : now.val = v.ms) :
    ∃ pulled l' lookups',
      Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
        placesMem l now = ok (pulled, l') ∧
      UnawaitedLookupShrink p v lookups' ∧
      (pulled = .Nothing ∨ pulled = .Taken → l'.owed_up_len = 0#usize) ∧
      (∀ u, pulled = .Up (.Unreachable u) →
        match u.reason with
        | .NoAnswer =>
          (∃ lk ∈ lookups', lk.hop = (p, octetsOf u.next_hop) ∧ lk.left = 0 ∧ lk.last + 1000 ≤ v.ms) ∨
          match u.next_hop with
          | .V4 _ => ∀ own ∈ v.own p, own.length ≠ 4
          | .V6 _ => nd.Nd.assigned_source placesMem l'.nd = ok 0#u128
        | .NoSource =>
          set.device.medium = .Ethernet ∧
          ∃ a : Std.Array U8 16#usize, u.next_hop = .V6 a ∧
            core.num.U128.from_be_bytes a ≠ 0#u128 ∧
            (((∃ k ∈ v.held, k.Asked (p, a.val)) → ∃ lk ∈ lookups', lk.hop = (p, a.val)) ∨
              core.num.U128.from_be_bytes a ∈ ks)
        | .PlaceNeeded => True) ∧
      PlacesLinkStateRel p set { v with lookups := lookups' } l' ∧
      PlacesOwedUpInvWith (.snapshot ks) p { v with lookups := lookups' } l' := by
  obtain ⟨pulled, l', hpull, hl'inv, hl'extra, _, _, _⟩ := places_pull_bridge l now h.inv h.extra
  refine ⟨pulled, l', v.lookups, hpull, ⟨List.Sublist.refl _, fun _ _ hnin => False.elim (hnin ‹_›)⟩, ?_⟩
  by_cases hq : LinkEffect.Quiet l now
  · rw [LinkEffect.pull_quiet placesMem hq] at hpull
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hpull
    exact ⟨(fun _ => by simp [LinkEffect.Quiet] at hq; exact hq.1), (fun _ hc => by cases hc), h, hou⟩
  · rw [LinkEffect.pull_busy placesMem hq] at hpull
    have hadv_now : (LinkEffect.advancedLink l now).now.val = v.ms := by
      rw [show (LinkEffect.advancedLink l now).now = now from places_advancedNow_eq_of_le_ms (h.asked_inv heth).now_le_ms hms]; exact hms
    have hadv_rel : PlacesLinkStateRel p set v (LinkEffect.advancedLink l now) :=
      places_clock_deferral_preserves h
        (Effect.Interface.places_advance_inv h.inv (LinkEffect.advance_eq placesMem l now))
        (Top.places_advance_extra_inv h.extra (LinkEffect.advance_eq placesMem l now)) rfl
        (by change l.now.val ≤ (LinkEffect.advancedNow l.now now).val; rw [LinkEffect.advancedNow_val]; exact Nat.le_max_right _ _)
        (fun _ => by omega)
    have hswept : ∀ {timed swept : PLink}, LinkEffect.Swept placesMem l now timed swept →
        PlacesLinkStateRel p set v swept ∧ swept.medium = .Ethernet ∧ PlacesOwedUpInvWith (.snapshot ks) p v swept := by
      intro timed swept hp
      have htim : PlacesLinkStateRel p set v timed ∧ timed.medium = .Ethernet ∧
          timed.now = (LinkEffect.advancedLink l now).now ∧ PlacesOwedUpInvWith (.snapshot ks) p v timed := by
        have ht := hp.timers
        split at ht
        · obtain ⟨hr, he, hn⟩ := places_timers_eth_preserves hadv_rel heth ht (by omega)
          exact ⟨hr, he, hn, placesOwedUpInv_timers hadv_rel heth hou (fun hc => by cases hc) (by omega) ht⟩
        · obtain rfl := Library.ok_inj ht; exact ⟨hadv_rel, heth, rfl, hou⟩
      have ha := hp.arp
      split at ha
      · obtain ⟨hr, he, _⟩ := places_fail_due_arp_eth_preserves htim.1 htim.2.1 htim.2.2.1.symm ha
        exact ⟨hr, he, placesOwedUpInv_fail_due_arp htim.1 htim.2.1 htim.2.2.2 htim.2.2.1.symm ha⟩
      · obtain rfl := Library.ok_inj ha; exact ⟨htim.1, htim.2.1, htim.2.2.2⟩
    cases (LinkEffect.pull_owed_effect placesMem l now pulled l').mp hpull with
    | nothing passes hemp =>
      obtain ⟨hsw, _, housw⟩ := hswept passes
      exact ⟨fun _ => hemp, (fun _ hc => by cases hc), hsw, housw⟩
    | @up timed swept _ ring item cap start len passes hring hread hcap hstart hlen hretry =>
      obtain ⟨hsw, heth_sw, housw⟩ := hswept passes
      have hcap32 : cap = 32#usize := Library.ok_inj (hcap.symm.trans (Effect.Interface.places_up_capacity_eq swept))
      subst hcap32
      let popped : PLink := { swept with owed_up_start := start, owed_up_len := len }
      have hfr := LinkEffect.retryAfterPop_fields placesMem (before := swept) (popped := popped) rfl hretry
      have hl'_rel : PlacesLinkStateRel p set v l' :=
        places_eth_rel_of_core_eq hsw heth_sw hl'inv hl'extra
          (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr])
          (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr])
          (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr])
          (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr])
          (by rw [hfr]) (by rw [hfr]) (by rw [hfr])
          (by unfold PlacesOwedInv owedList; rw [show l'.owed = swept.owed by rw [hfr],
                show l'.owed_start = swept.owed_start by rw [hfr],
                show l'.owed_len = swept.owed_len by rw [hfr]]; exact hsw.owed_inv heth_sw)
      have hpop_inv : PlacesLinkInv popped :=
        { hsw.inv with
          owed_up_start_lt := by
            obtain ⟨st', hst', hst'v⟩ := LinkLayerState.after_spec swept.owed_up_start 32#usize hsw.inv.owed_up_start_lt (by clear * -; scalar_tac)
            have hseq : start = st' := Library.ok_inj (hstart.symm.trans hst')
            have h32 : (32#usize).val = 32 := rfl
            change start.val < 32; rw [hseq, hst'v, h32]; exact Nat.mod_lt _ (by decide)
          owed_up_len_le := by change len.val ≤ 32; have := hsw.inv.owed_up_len_le; omega }
      have hpop_ou := placesOwedUpInv_pop_head hsw.inv.owed_up_start_lt hstart hlen housw
      have hl'_ou := placesOwedUpInv_retryAfterPop hpop_inv heth_sw heth_sw hpop_ou hretry
      change Array.Insts.CoreConvertAsRefSlice.as_ref swept.owed_up = ok ring at hring
      have hring_eq : ring = swept.owed_up.to_slice := Library.ok_inj (hring.symm.trans (LinkLayerState.array_as_ref_eq swept.owed_up))
      have hhead : swept.owed_up.val[(swept.owed_up_start.val + 0) % 32]? = some item := by
        rw [Nat.add_zero, Nat.mod_eq_of_lt hsw.inv.owed_up_start_lt]
        exact (places_slice_get_eq swept.owed_up (hring_eq ▸ hread)).2
      have hpos : 0 < swept.owed_up_len.val := by omega
      refine ⟨(fun hnt => by rcases hnt with hc | hc <;> cases hc), fun u hu => ?_, hl'_rel, hl'_ou⟩
      cases item with
      | Address _ | Parameters _ => simp [LinkLayerState.queuedNotice] at hu
      | Unreachable4 addr =>
        obtain rfl := fictionet_interface_packets.ToIp.Unreachable.inj (fictionet_core.layer.Pulled.Up.inj hu)
        exact Or.inl (housw 0 hpos (.Unreachable4 addr) hhead).1
      | Unreachable addr =>
        obtain rfl := fictionet_interface_packets.ToIp.Unreachable.inj (fictionet_core.layer.Pulled.Up.inj hu)
        exact Or.inl (housw 0 hpos (.Unreachable addr) hhead).1
      | NoSource addr =>
        obtain rfl := fictionet_interface_packets.ToIp.Unreachable.inj (fictionet_core.layer.Pulled.Up.inj hu)
        have hset_eth : set.device.medium = .Ethernet := by
          rcases h.medium_eq with ⟨hip, _⟩ | ⟨_, hdev, _⟩
          · rw [heth] at hip; cases hip
          · exact hdev
        refine ⟨hset_eth, core.num.U128.to_be_bytes addr, rfl, ?_, ?_⟩
        · rw [AddressOctets.u128_from_to]; exact (housw 0 hpos (.NoSource addr) hhead).2.1
        · rw [AddressOctets.u128_from_to]; exact (housw 0 hpos (.NoSource addr) hhead).1
      | GivenUp hop =>
        obtain rfl := fictionet_interface_packets.ToIp.Unreachable.inj (fictionet_core.layer.Pulled.Up.inj hu)
        trivial

end RouterProofs.Contained.Link
