import LinkLayer.Inv.State.FrameTactic
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Recv.Advertised
import LinkLayer.Lemmas.Nd.Recv.Deps
import LinkLayer.Lemmas.Nd.Recv.Lift
import LinkLayer.Lemmas.Nd.Recv.OweNd
import LinkLayer.Lemmas.Nd.Recv.SilentAt
import LinkLayer.Record.Clause.Calls
import LinkLayer.Effect.Nd.NoActions
import LinkLayer.Effect.Discovery.RouterAdvertised
import LinkLayer.Lemmas.Nd.Recv.AdvertisedTime
import LinkLayer.Inv.State.DeferredNowFresh

/-! # The RFC run of a Router Advertisement before its deadlines

`router_advertised_nd_and_lift`: the `Step.nd` event of an accepted Router
Advertisement and the run of its observation, lifted to the advertised
values (a step of `router_advertised_spec`).
-/

open Aeneas Aeneas.Std Result fictionet_layer_link LinkLayerState
open LinkLayerNdCore
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerNdRecv

theorem router_advertised_nd_and_lift
    (c : Link.Calls.Config)
    (s : ArrayLink)
    (q : Link.Calls.State)
    (inv : StateInv c s q)
    (b : Link.Bytes)
    (f : Frame)
    (ip : IpFields)
    (icmp : Link.Bytes)
    (env : ndwire.Envelope)
    (rd : ndwire.Read)
    (hop : U8)
    (managed other : Bool)
    (lifetime : U16)
    (reachable_time retrans_timer : U32)
    (os : List Option')
    (hcarries : Link.Calls.CarriesNd b f ip icmp)
    (hrecog : c.station.recog.Recognizes f.dst)
    (hident : Identifies q.nd.own (fun _ => false) ip.dst)
    (hnlb : isLoopback ip.src = false)
    (hnmc : isMulticast ip.src = false)
    (hip_src : ip.src = ip6Of env.source)
    (hrd_hdr : rd.header =
        fictionet_proto_link.ndp.Header.RouterAdvertisement hop managed other lifetime reachable_time retrans_timer)
    (hrec : ReceivesConfiguredFor true (Link.Calls.NdState.rx c q.nd s.now.val) ip icmp
        (Outcome.accept (LinkNdValidate.bodyView rd.header) os))
    (m0 : Bool)
    (hm0 : Link.Calls.missedAt c q.nd (s.now.val) m0)
    (hqat : q.at s.now.val = q)
    (after : Option nd.Entry)
    (hra_eq : Option.map readEntry after = raLearn (Link.Calls.slla os) (q.nd.cache (ip6Of env.source)))
    (s1 : ArrayLink)
    (es1 : List Link.Calls.Ev)
    (q1 : Link.Calls.State)
    (hkind1 : ∀ e ∈ es1,
        (∃ (cl : Link.Calls.EvictClaim) (a : Ip6), a ≠ ip6Of env.source ∧ e = Link.Calls.Ev.evict (s.now.val) cl a) ∨
          (∃ (act : Action), e = Link.Calls.Ev.nsUnsendable (s.now.val) (ip6Of env.source) act) ∨
            ∃ (sol : Link.Calls.Solicited) (mac : Mac), e = Link.Calls.Ev.retargetNa sol mac)
    (htail1 : ∀ e ∈ es1.tail, ¬∃ (cl : Link.Calls.EvictClaim) (a : Ip6), e = Link.Calls.Ev.evict (s.now.val) cl a)
    (declined : Bool)
    (hdeclined : declined = true →
            ({ q with nd := { q.nd with missedDeadline := m0 } } : _root_.Link.Calls.State).nd.CanDecline c
              (ip6Of env.source) (after.map readEntry) ∧ es1 = [])
    (canDecline : declined = true → q.nd.CanDecline c ip.src
        (_root_.Link.Nd.Host.raLearn (_root_.Link.Calls.slla os) (q.nd.cache ip.src))) :
    let hop_new : U8 := if hop != 0#u8 then hop else s1.nd.cur_hop_limit
    ∀ (base_new reach_new : U64),
    (ReachableTimeOk base_new.val reach_new.val) →
    let retrans_most : U64 := core.convert.num.FromU64U32.from core.num.U32.MAX
    let retrans_new : U64 :=
      if retrans_timer != 0#u32 then LinkEffect.clampMs retrans_timer retrans_most else s1.nd.retrans_ms
    let mtu_new : U32 :=
      if rd.mtu != 0#u32 then rd.mtu else s1.nd.link_mtu
    let vars' : _root_.Link.Nd.Host.Variables :=
      ⟨mtu_new.val, hop_new.val, base_new.val, reach_new.val, retrans_new.val⟩
    (vars' = _root_.Link.Nd.Host.raVariables q.nd.vars
        ((if hop.val = 0 then none else some hop.val).getD 0)
        ((if reachable_time.val = 0 then none else some reachable_time.val).getD 0)
        ((if retrans_timer.val = 0 then none else some retrans_timer.val).getD 0)
        (_root_.Link.Calls.mtus os) c.station.deviceMtu reach_new.val) →
    ∀ (fullOmit : Bool),
    ∀ (s3 : ArrayLink),
    let q_app0 : _root_.Link.Calls.State :=
      { q with nd :=
          (({ q with nd := { q.nd with missedDeadline := m0 } }).nd.observe s.now.val (ip6Of env.source)
            (after.map readEntry) declined) }
    (Machines.Rfc.Runs (fun x => x = q_app0) (_root_.Link.Calls.Step c) es1 q1) →
    (q1.nd.routerNext = q.nd.routerNext) →
    (fullOmit = true ↔
        q.nd.routers (ip6Of env.source) = none ∧ 0 < lifetime.val ∧
        _root_.Link.Calls.routersFull c q.nd s.now.val) →
    let dl_ra := _root_.Link.Nd.Host.routerUpdate s.now.val lifetime.val (q.nd.routers (ip6Of env.source))
    let routers_ra : _root_.Link.Nd.Ip6 → Option Nat :=
      if fullOmit then q.nd.routers else fun x => if x = ip6Of env.source then dl_ra else q.nd.routers x
    let places_ra : List (Option _root_.Link.Nd.Ip6) :=
      if fullOmit then q.nd.routerPlaces
      else if dl_ra.isNone then _root_.Link.Calls.unlistRouter q.nd.routerPlaces (ip6Of env.source)
      else if (q.nd.routers (ip6Of env.source)).isNone then
        _root_.Link.Calls.listRouter q.nd.routerPlaces (ip6Of env.source)
      else q.nd.routerPlaces
    let dest_ra : _root_.Link.Nd.Host.DestinationCache :=
      if fullOmit then q.nd.dest
      else if (q.nd.routers (ip6Of env.source)).isSome && dl_ra = none then
        q.nd.dest.dropRouter (ip6Of env.source)
      else q.nd.dest
    let ras_ra : List Nat := if lifetime.val = 0 then q.nd.ras else q.nd.ras ++ [s.now.val]
    let rca_ra : Nat :=
      if vars'.retransTimer ≠ q.nd.vars.retransTimer then
        s.now.val
      else q.nd.retransChangedAt
    let selected := routerOf (selectedRouter s3.nd)
    let routerTold := routerOf s3.nd.router_told
    let owedUp_ra : List _root_.Link.Calls.Up :=
      (ringElems s3.owed_up.val s3.owed_up_start.val s3.owed_up_len.val 32).map readOwedUp
    (∀ (n : _root_.Link.Calls.NdState), n.routers = routers_ra → n.cache = q1.nd.cache →
        n.routerPlaces = places_ra → n.routerNext = q1.nd.routerNext → n.DefaultRouter selected) →
    let changed := vars'.linkMtu ≠ q.nd.vars.linkMtu ∨ vars'.curHopLimit ≠ q.nd.vars.curHopLimit
    let listed := fullOmit = false ∧ (q.nd.routers (ip6Of env.source)).isSome ≠ dl_ra.isSome
    (q1.nd.routerTold = q.nd.routerTold) →
    (∀ (n : _root_.Link.Calls.NdState), n.vars = vars' → n.owedUp = q1.nd.owedUp →
        n.routerTold = q1.nd.routerTold → { n with owedUp := owedUp_ra, routerTold := routerTold } =
          if changed ∨ (listed ∧ selected ≠ n.routerTold) then n.tell c.maxOwedUp selected else n) →
    ((q.nd.missedDeadline || m0) = m0) →
    (c.station.deviceMtu = c.deviceMtu) →
    (_root_.Link.Nd.Host.raBaseReachableTime q.nd.vars
        ((if reachable_time.val = 0 then none else some reachable_time.val).getD 0) = base_new.val) →
    (q_app0.nd.Overdue c s.now.val → m0 = true) →
    (q_app0.nd.missedDeadline = m0) →
    (q_app0.nd.Overdue c s.now.val → q_app0.nd.missedDeadline = true ∨ OverdueAnycastNa q_app0.nd s.now.val) →
    (∀ {qa qb : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev},
        Machines.Rfc.Runs (fun x => x = qa) (_root_.Link.Calls.Step c) es qb →
        (∀ e ∈ es,
          (∃ act, e = .nsUnsendable s.now.val (ip6Of env.source) act) ∨
          (∃ sol mac, e = .retargetNa sol mac)) →
        qb.nd.owedUp = qa.nd.owedUp ∧ qb.nd.cache = qa.nd.cache ∧ qb.nd.routerTold = qa.nd.routerTold) →
    (∀ {qa qb : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev} {es : List _root_.Link.Calls.Ev},
        Machines.Rfc.Runs (fun x => x = qa) (_root_.Link.Calls.Step c) (e :: es) qb →
        ∃ qm, _root_.Link.Calls.Step c qa e qm ∧ Machines.Rfc.Runs (fun x => x = qm) (_root_.Link.Calls.Step c) es qb) →

          ∃ es_pre m1_ra,
            (q1.nd.missedDeadline = true → m1_ra = true) ∧
            (q1.nd.Overdue c s.now.val → q1.nd.missedDeadline = true ∨ OverdueAnycastNa q1.nd s.now.val) ∧
            Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es_pre
              { q1 with nd := { q1.nd with
                vars := vars', routers := routers_ra, routerPlaces := places_ra, dest := dest_ra,
                ras := ras_ra, retransChangedAt := rca_ra, owedUp := owedUp_ra, routerTold := routerTold, missedDeadline := m1_ra } } ∧
            es_pre.flatMap (_root_.Link.Calls.rfc c).below = [.frame b] ∧
            es_pre.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
            es_pre.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
            es_pre.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
            (∀ e ∈ es_pre, (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
            (∀ e ∈ es_pre, IsRecvCleanEv s.now.val e) := by
  intro hop_new base_new reach_new hreach_rok retrans_most retrans_new mtu_new vars' hvars'_eq fullOmit s3 q_app0 hrun1' hq1_next hfull_q dl_ra routers_ra places_ra dest_ra ras_ra rca_ra selected routerTold owedUp_ra hdefault_of_cache changed listed hq1_told hnotice hm0_or deviceMtuMatch hbase_match hov_app0 hmd_app0 hov_app0' hno_evict_fields hruns_cons
  let ev_nd := _root_.Link.Calls.Ev.nd b f s.now.val ip icmp
    (.accept (LinkNdValidate.bodyView rd.header) os) false declined selected
  have hno_ev_branch : (∀ e ∈ es1,
        (∃ act, e = .nsUnsendable s.now.val (ip6Of env.source) act) ∨
        (∃ sol mac, e = .retargetNa sol mac)) →
      ∃ es_pre m1_ra,
        (q1.nd.missedDeadline = true → m1_ra = true) ∧
        (q1.nd.Overdue c s.now.val → q1.nd.missedDeadline = true ∨ OverdueAnycastNa q1.nd s.now.val) ∧
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es_pre
          { q1 with nd := { q1.nd with
            vars := vars', routers := routers_ra, routerPlaces := places_ra, dest := dest_ra,
            ras := ras_ra, retransChangedAt := rca_ra, owedUp := owedUp_ra, routerTold := routerTold, missedDeadline := m1_ra } } ∧
        es_pre.flatMap (_root_.Link.Calls.rfc c).below = [.frame b] ∧
        es_pre.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
        es_pre.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
        es_pre.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
        (∀ e ∈ es_pre, (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
        (∀ e ∈ es_pre, IsRecvCleanEv s.now.val e) := by
    intro hnoev
    obtain ⟨hq1_up_app, hq1_cache, _⟩ := hno_evict_fields hrun1' hnoev
    have hq1_up : q1.nd.owedUp = q.nd.owedUp := by
      cases declined <;> simpa [q_app0, _root_.Link.Calls.NdState.observe,
        _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry] using hq1_up_app
    let n_nd : _root_.Link.Calls.NdState :=
      { q.nd.observe s.now.val (ip6Of env.source) (after.map readEntry) declined with
        vars := vars', routers := routers_ra, routerPlaces := places_ra, dest := dest_ra,
        ras := ras_ra, retransChangedAt := rca_ra, owedUp := owedUp_ra, routerTold := routerTold }
    have n_nd_default : n_nd.DefaultRouter selected := hdefault_of_cache n_nd rfl
      ((by rw [hq1_cache]; cases declined <;> rfl)) rfl (by rw [hq1_next]; cases declined <;> rfl)
    let n_base := { n_nd with owedUp := q.nd.owedUp, routerTold := q.nd.routerTold }
    have hreported := hnotice n_base rfl hq1_up.symm hq1_told.symm
    change n_nd = _ at hreported
    let q_nd : _root_.Link.Calls.State := { q with nd := { n_nd with missedDeadline := m0 } }
    have hstep_nd : _root_.Link.Calls.Step c q ev_nd q_nd := by
      refine LinkStep.nd_iff.mpr ⟨m0, { clock_le := by rw [inv.clock_eq], ethernet := inv.bareIp_false, carries := hcarries, recognized := hrecog, receives := ?_, missed := hm0, outcome := ⟨n_nd, ?_, ?_, ?_⟩ }⟩
      · simp only [inv.ipv6_enabled, inv.configured_mtu_bound, inv.enhancedDad_c, Bool.true_or, hident, hnlb, hnmc, and_self, ↓reduceIte]; exact hrec
      · simp only [hrd_hdr, LinkNdValidate.bodyView, _root_.Link.Calls.Accepts,
          inv.configured_mtu_bound, ↓reduceIte]
        refine ⟨reach_new.val, vars', hbase_match ▸ hreach_rok, deviceMtuMatch ▸ hvars'_eq, ?_⟩
        rw [_root_.Link.Calls.NdState.WithObservation]
        refine ⟨canDecline, ?_⟩
        cases hfo : fullOmit
        · right
          have hnot : ¬ (q.nd.routers ip.src = none ∧ 0 < lifetime.val ∧
              _root_.Link.Calls.routersFull c q.nd s.now.val) := by
            rw [hip_src]; intro h; have := hfull_q.mpr h; rw [hfo] at this; cases this
          refine ⟨hnot, ?_, ?_⟩
          · apply defaultRouter_congr n_nd_default
            · simp [n_nd, hip_src, routers_ra, dl_ra, hfo]
            · intro a _
              simp only [n_nd, hip_src, hra_eq]
            · simp [n_nd, hip_src, places_ra, dl_ra, hfo]
            · cases declined <;> rfl
          · cases declined <;>
              simpa [n_base, n_nd, hip_src, hra_eq, dl_ra, routers_ra, places_ra, dest_ra, ras_ra, rca_ra, hfo, listed,
              changed, _root_.Link.Calls.NdState.observe, _root_.Link.Calls.NdState.setObservedEntry,
              _root_.Link.Calls.NdState.setEntry] using! hreported
        · left
          obtain ⟨hnone, hpos, hrf⟩ := hfull_q.mp hfo
          refine ⟨hip_src ▸ hnone, hpos, hrf, ?_, ?_⟩
          · apply defaultRouter_congr n_nd_default
            · simp [n_nd, routers_ra, hfo]
            · intro a _
              simp only [n_nd, hip_src, hra_eq]
            · cases declined <;> simp [n_nd, places_ra, hfo, _root_.Link.Calls.NdState.observe,
                _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry]
            · cases declined <;> rfl
          · cases declined <;>
              simpa [n_base, n_nd, hip_src, hra_eq, routers_ra, places_ra, dest_ra, ras_ra, rca_ra, hfo, listed, changed,
              _root_.Link.Calls.NdState.observe, _root_.Link.Calls.NdState.setObservedEntry,
              _root_.Link.Calls.NdState.setEntry] using! hreported
      · cases declined <;> simp [n_nd, _root_.Link.Calls.NdState.observe,
        _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry]
      · simp only [hrd_hdr, LinkNdValidate.bodyView, q_nd, hqat]
        cases declined <;> simp [n_nd, _root_.Link.Calls.NdState.observe,
          _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, hm0_or]
    obtain ⟨m1_ra, hm1_ra, hov1_ra, hrun1_lift⟩ :=
      lift_runs_ra_fields vars' routers_ra places_ra dest_ra ras_ra rca_ra owedUp_ra routerTold m0 (hmd_app0 ▸ id) hov_app0' hrun1'
        (fun e he => by
          rcases hnoev e he with ⟨act, rfl⟩ | ⟨sol, mac, rfl⟩
          · exact Or.inl ⟨ip6Of env.source, act, rfl⟩
          · exact Or.inr ⟨sol, mac, rfl⟩)
    have hq_nd : { q_app0 with nd := { q_app0.nd with
        vars := vars', routers := routers_ra, routerPlaces := places_ra, dest := dest_ra, ras := ras_ra,
        retransChangedAt := rca_ra, owedUp := owedUp_ra, routerTold := routerTold, missedDeadline := m0 } } = q_nd := by
      cases declined <;> rfl
    rw [hq_nd] at hrun1_lift
    have hsil1 : ∀ e ∈ es1, SilentAt c s.now.val e := fun e he => by
      rcases hnoev e he with ⟨act, rfl⟩ | ⟨sol, mac, rfl⟩
      · exact nd_step_silent_of_nsUnsendable
      · exact nd_step_silent_of_retargetNa
    refine ⟨[ev_nd] ++ es1, m1_ra, hm1_ra, hov1_ra,
      runs_append (runs_single hstep_nd) hrun1_lift,
      by rw [List.flatMap_append, flatMap_silent_below hsil1]; rfl,
      by rw [List.flatMap_append, flatMap_silent_above hsil1]; rfl,
      by rw [List.flatMap_append, flatMap_silent_up hsil1]; rfl,
      by rw [List.flatMap_append, flatMap_silent_down hsil1]; rfl, ?_, ?_⟩
    · intro e he
      rcases List.mem_append.mp he with h1 | h2
      · simp only [List.mem_singleton] at h1; subst h1; exact Or.inr rfl
      · exact (hsil1 e h2).time_eq
    · intro e he
      rcases List.mem_append.mp he with h1 | h2
      · simp only [List.mem_singleton] at h1; subst h1; rfl
      · rcases hnoev e h2 with ⟨act, rfl⟩ | ⟨sol, mac, rfl⟩ <;> first | rfl | trivial
  cases hes1 : es1 with
  | nil => exact hno_ev_branch (fun _ h => by rw [hes1] at h; cases h)
  | cons e0 es_rest =>
    have hk0 := hkind1 e0 (by rw [hes1]; exact List.mem_cons_self)
    have hrest_noev : ∀ e ∈ es_rest,
        (∃ act, e = .nsUnsendable s.now.val (ip6Of env.source) act) ∨
        (∃ sol mac, e = .retargetNa sol mac) := by
      intro e he
      rcases hkind1 e (by rw [hes1]; exact List.mem_cons_of_mem _ he) with ⟨cl, a, _, evict⟩ | rest
      · exact absurd ⟨cl, a, evict⟩ (htail1 e (by rw [hes1]; exact he))
      · exact rest
    rcases hk0 with ⟨cl, v, hv_ne, rfl⟩ | rest
    · -- Leading `.evict s.now.val cl v`: commute before `Step.nd` so `owedUp` matches Rust order!
      rw [hes1] at hrun1'
      obtain ⟨q_mid, hstep_ev, hrun_rest⟩ := hruns_cons hrun1'
      have hdeclinedFalse : declined = false := by
        cases hd : declined
        · rfl
        · have empty := (hdeclined hd).2
          rw [hes1] at empty
          cases empty
      subst declined
      obtain ⟨hq1_up_mid, hq1_cache_mid, hq1_told_mid⟩ := hno_evict_fields hrun_rest hrest_noev
      obtain ⟨q_ev, hstep_ev0, hqev_arp, _, _, _, hqev_own, hqev_routers, hqev_dest, hqev_vars,
        _, hqev_ras, hqev_rca, hqev_dis, hqev_cache_src, hqev_up, hqev_md, hqev_next, hqev_places, hcomm⟩ :=
        commute_evict_before_setObserved inv.clock_eq hm0 hv_ne hstep_ev
      obtain ⟨m_nd, hm_nd⟩ := _root_.Link.Calls.exists_missedAt c q_ev.nd s.now.val
      have hm0_to_mnd : m0 = true → m_nd = true := fun h => hm_nd.mpr (Or.inl (hqev_md.symm ▸ h))
      have hqmid_md_to_mnd : q_mid.nd.missedDeadline = true → m_nd = true := by
        intro hmd
        replace hstep_ev' := LinkStep.evict_iff.mp hstep_ev
        obtain ⟨m_ev, hstep_ev'⟩ := hstep_ev'
        have hmev_t : m_ev = true := by
          have hb := hstep_ev'.body
          cases cl with
          | peer => obtain ⟨_, _, _, _, _, hq⟩ := hb; rw [hq] at hmd; exact hmd
          | send => rcases hb with ⟨_, _, _, _, _, hq⟩ | ⟨_, _, _, _, hq⟩ <;> (rw [hq] at hmd; exact hmd)
          | router => rcases hb with ⟨_, _, _, _, hq⟩ | ⟨_, _, _, hq⟩ | ⟨_, _, hq⟩ <;> (rw [hq] at hmd; exact hmd)
        rcases hstep_ev'.missed.mp hmev_t with h1 | h2
        · exact hm0_to_mnd h1
        · exact hm0_to_mnd (hov_app0 h2)
      have hov_mid : q_mid.nd.Overdue c s.now.val → q_mid.nd.missedDeadline = true ∨ OverdueAnycastNa q_mid.nd s.now.val := by
        intro hov
        replace hstep_ev' := LinkStep.evict_iff.mp hstep_ev
        obtain ⟨m_ev, hstep_ev'⟩ := hstep_ev'
        have hb := hstep_ev'.body
        have hov_qapp : q_app0.nd.Overdue c s.now.val := by
          cases cl with
          | peer => obtain ⟨_, _, _, _, _, hq⟩ := hb; rw [hq] at hov; exact overdue_after_collect (m := m_ev) hov
          | send =>
            rcases hb with ⟨_, _, _, _, _, hq⟩ | ⟨_, _, _, _, hq⟩
            · rw [hq] at hov; exact overdue_after_collect (m := m_ev) hov
            · rw [hq] at hov
              have hov' : ({ (q_app0.nd.setEntry s.now.val v none false) with missedDeadline := m_ev } : _root_.Link.Calls.NdState).Overdue c s.now.val := hov
              exact overdue_after_collect (m := m_ev) hov'
          | router =>
            rcases hb with ⟨_, _, _, _, hq⟩ | ⟨_, _, _, hq⟩ | ⟨_, _, hq⟩
            · rw [hq] at hov; exact overdue_after_collect (m := m_ev) hov
            · rw [hq] at hov
              have hov' : ({ (q_app0.nd.setEntry s.now.val v none false) with missedDeadline := m_ev } : _root_.Link.Calls.NdState).Overdue c s.now.val := hov
              exact overdue_after_collect (m := m_ev) hov'
            · rw [hq] at hov; exact overdue_after_failed_cleared hov
        have hmev_t : m_ev = true := hstep_ev'.missed.mpr (Or.inr hov_qapp)
        left
        cases cl with
        | peer => obtain ⟨_, _, _, _, _, hq⟩ := hb; rw [hq]; exact hmev_t
        | send => rcases hb with ⟨_, _, _, _, _, hq⟩ | ⟨_, _, _, _, hq⟩ <;> (rw [hq]; exact hmev_t)
        | router => rcases hb with ⟨_, _, _, _, hq⟩ | ⟨_, _, _, hq⟩ | ⟨_, _, hq⟩ <;> (rw [hq]; exact hmev_t)
      have hqev_at : q_ev.at s.now.val = q_ev := state_at_eq (by rw [hqev_arp, inv.clock_eq])
      have hqev_rec : _root_.Link.Nd.ReceivesConfiguredFor true (q_ev.nd.rx c s.now.val) ip icmp
          (.accept (LinkNdValidate.bodyView rd.header) os) := by
        have hrx_parts : (q_ev.nd.rx c s.now.val).role = (q.nd.rx c s.now.val).role ∧
            (q_ev.nd.rx c s.now.val).valid = (q.nd.rx c s.now.val).valid ∧
            (q_ev.nd.rx c s.now.val).proxied = (q.nd.rx c s.now.val).proxied ∧
            (q_ev.nd.rx c s.now.val).tentative = (q.nd.rx c s.now.val).tentative ∧
            (q_ev.nd.rx c s.now.val).configuredMtu = (q.nd.rx c s.now.val).configuredMtu :=
          ⟨rfl, by funext a; simp [_root_.Link.Calls.NdState.rx, _root_.Link.Calls.NdState.assigned, hqev_own],
            rfl, by funext a; simp [_root_.Link.Calls.NdState.rx, _root_.Link.Calls.NdState.tentative,
              _root_.Link.Calls.NdState.test, hqev_own], rfl⟩
        obtain ⟨rxRole, rxValid, rxProxied, rxTentative, rxMtu⟩ := hrx_parts
        obtain ⟨hwf, hbody⟩ := hrec
        have hrole_h : (q.nd.rx c s.now.val).role = .host := rfl
        have hrole_ev : (q_ev.nd.rx c s.now.val).role = .host := rfl
        simp only [hrole_h, reduceCtorEq, false_and, ↓reduceIte] at hbody
        rcases hbody with ⟨_, hdisc⟩ | ⟨m, ⟨hwf_m, k, hk, hbr, hredir, hdec⟩, hrest⟩
        · cases hdisc
        · rcases hrest with ⟨ign, hign, hacc⟩ | ⟨_, hdisc⟩
          · have hm_body : m.body = LinkNdValidate.bodyView rd.header := by
              exact (_root_.Link.Nd.Outcome.accept.inj hacc).1.symm
            have hbody_ra : ∃ a b c d e f, m.body = .ra a b c d e f := by
              rw [hm_body, hrd_hdr]; exact ⟨_, _, _, _, _, _, rfl⟩
            have hwf_ev : (q_ev.nd.rx c s.now.val).WellFormed := by
              simpa [_root_.Link.Nd.Receiver.WellFormed, rxRole, rxValid,
                rxProxied, rxTentative, rxMtu] using hwf
            have hbr_ev : _root_.Link.Nd.broken (q_ev.nd.rx c s.now.val) k ip icmp = [] := by
              unfold _root_.Link.Nd.decodeFields at hdec
              split at hdec
              · cases hdec
              · rename_i hlen_ge
                cases hpo : _root_.Link.Nd.parseOptions (icmp.drop k.fixedLen) with
                | error _ => rw [hpo] at hdec; cases hdec
                | ok opts =>
                  rw [hpo, Option.some.injEq] at hdec; subst hdec
                  obtain ⟨_, _, _, _, _, _, hba⟩ := hbody_ra
                  dsimp only at hba
                  unfold _root_.Link.Nd.broken at hbr ⊢
                  simp only [rxRole, hlen_ge, ↓reduceIte, hba] at hbr ⊢
                  exact hbr
            refine ⟨hwf_ev, ?_⟩
            simp only [hrole_ev, reduceCtorEq, false_and, ↓reduceIte]
            refine Or.inr ⟨m, ⟨hwf_ev, k, hk, hbr_ev, fun hr => by rw [rxRole]; exact hredir hr, hdec⟩,
              Or.inl ⟨ign, ?_, ?_⟩⟩
            · intro o ho; simpa [_root_.Link.Nd.mayIgnore, rxRole] using hign o ho
            · simpa [_root_.Link.Nd.mustIgnoreConfigured, rxRole, rxMtu] using hacc
          · cases hdisc
      let n_nd_ev : _root_.Link.Calls.NdState :=
        { q_ev.nd.setObservedEntry s.now.val (ip6Of env.source) (after.map readEntry) false with
          vars := vars', routers := routers_ra, routerPlaces := places_ra, dest := dest_ra,
          ras := ras_ra, retransChangedAt := rca_ra, owedUp := owedUp_ra, routerTold := routerTold }
      have hcache_comm : (q_ev.nd.setObservedEntry s.now.val (ip6Of env.source)
          (after.map readEntry) false).cache = q_mid.nd.cache :=
        congrArg (fun st : _root_.Link.Calls.State => st.nd.cache)
          (hcomm vars' routers_ra places_ra dest_ra ras_ra rca_ra owedUp_ra m_nd)
      have n_nd_ev_default : n_nd_ev.DefaultRouter selected :=
        hdefault_of_cache n_nd_ev rfl (hcache_comm.trans hq1_cache_mid.symm) rfl
          (by rw [hq1_next]; exact hqev_next)
      have hqev_told_mid : q_ev.nd.routerTold = q_mid.nd.routerTold := by
        have ht := congrArg (fun st : _root_.Link.Calls.State => st.nd.routerTold)
          (hcomm vars' routers_ra places_ra dest_ra ras_ra rca_ra owedUp_ra m_nd)
        simpa [_root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry] using ht
      have hqev_told := hqev_told_mid.trans hq1_told_mid.symm
      let n_base_ev := { n_nd_ev with owedUp := q_ev.nd.owedUp, routerTold := q_ev.nd.routerTold }
      have hreported_ev := hnotice n_base_ev rfl (hqev_up.trans hq1_up_mid.symm) hqev_told
      change n_nd_ev = _ at hreported_ev
      let q_nd_ev : _root_.Link.Calls.State := { q_ev with nd := { n_nd_ev with missedDeadline := m_nd } }
      have hstep_nd_ev : _root_.Link.Calls.Step c q_ev ev_nd q_nd_ev := by
        refine LinkStep.nd_iff.mpr ⟨m_nd, { clock_le := by rw [hqev_arp, inv.clock_eq], ethernet := inv.bareIp_false, carries := hcarries, recognized := hrecog, receives := ?_, missed := hm_nd, outcome := ⟨n_nd_ev, ?_, ?_, ?_⟩ }⟩
        · simp only [hqev_dis, inv.ipv6_enabled, hqev_own, hident, hnlb, hnmc, and_self, inv.configured_mtu_bound, inv.enhancedDad_c, Bool.true_or, ↓reduceIte]; exact hqev_rec
        · simp only [hrd_hdr, LinkNdValidate.bodyView, _root_.Link.Calls.Accepts,
            inv.configured_mtu_bound, _root_.Link.Calls.NdState.WithObservation, _root_.Link.Calls.NdState.observe,
            Bool.false_eq_true, false_implies, true_and, ↓reduceIte]
          refine ⟨reach_new.val, vars', by rw [hqev_vars]; exact hbase_match ▸ hreach_rok,
            by rw [hqev_vars, ← deviceMtuMatch]; exact hvars'_eq, ?_⟩
          have hrf_ev : _root_.Link.Calls.routersFull c q_ev.nd s.now.val ↔ _root_.Link.Calls.routersFull c q.nd s.now.val := by
            simp [_root_.Link.Calls.routersFull, hqev_routers]
          cases hfo : fullOmit
          · right
            have hnot : ¬ (q_ev.nd.routers ip.src = none ∧ 0 < lifetime.val ∧
                _root_.Link.Calls.routersFull c q_ev.nd s.now.val) := by
              rw [hip_src, hqev_routers, hrf_ev]; intro h; have := hfull_q.mpr h; rw [hfo] at this; cases this
            refine ⟨hnot, ?_, ?_⟩
            · apply defaultRouter_congr n_nd_ev_default
              · simp [n_nd_ev, hip_src, hqev_routers, routers_ra, dl_ra, hfo]
              · intro a _
                simp only [n_nd_ev, hip_src, hqev_cache_src, hra_eq]
              · simp [n_nd_ev, hip_src, hqev_routers, hqev_places, places_ra, dl_ra, hfo]
              · rfl
            · simpa [n_base_ev, n_nd_ev, hip_src, hra_eq, hqev_cache_src, hqev_routers, hqev_dest, hqev_places,
                hqev_ras, hqev_rca, hqev_vars, dl_ra, routers_ra, places_ra, dest_ra, ras_ra, rca_ra, hfo, listed, changed,
                hqev_told.trans hq1_told, _root_.Link.Calls.NdState.setObservedEntry,
                _root_.Link.Calls.NdState.setEntry] using! hreported_ev
          · left
            obtain ⟨hnone, hpos, hrf⟩ := hfull_q.mp hfo
            refine ⟨by rw [hqev_routers, hip_src]; exact hnone, hpos, hrf_ev.mpr hrf, ?_, ?_⟩
            · apply defaultRouter_congr n_nd_ev_default
              · simp [n_nd_ev, hqev_routers, routers_ra, hfo]
              · intro a _
                simp only [n_nd_ev, hip_src, hqev_cache_src, hra_eq]
              · simp [n_nd_ev, hqev_places, places_ra, hfo, _root_.Link.Calls.NdState.setObservedEntry,
                  _root_.Link.Calls.NdState.setEntry]
              · rfl
            · simpa [n_base_ev, n_nd_ev, hip_src, hra_eq, hqev_cache_src, hqev_routers, hqev_dest, hqev_places,
                hqev_ras, hqev_rca, hqev_vars, routers_ra, places_ra, dest_ra, ras_ra, rca_ra, hfo, listed, changed,
                _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry] using! hreported_ev
        · simp [n_nd_ev, hqev_dis, inv.ipv6_enabled, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry]
        · have hm_or_ev : (q_ev.nd.missedDeadline || m_nd) = m_nd := by
            rw [hqev_md]; cases hm0v : m0 with | false => simp | true => simp [hm0_to_mnd hm0v]
          simp only [hrd_hdr, LinkNdValidate.bodyView, q_nd_ev, hqev_at]
          simp [n_nd_ev, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, hm_or_ev]
      have hqnd_eq_mid : q_nd_ev =
          { q_mid with nd := { q_mid.nd with
            vars := vars', routers := routers_ra, routerPlaces := places_ra, dest := dest_ra,
            ras := ras_ra, retransChangedAt := rca_ra, owedUp := owedUp_ra, routerTold := routerTold, missedDeadline := m_nd } } :=
        congrArg (fun st : _root_.Link.Calls.State => { st with nd := { st.nd with routerTold := routerTold } })
          (hcomm vars' routers_ra places_ra dest_ra ras_ra rca_ra owedUp_ra m_nd)
      obtain ⟨m1_ra, hm1_ra, hov1_ra, hrun_rest_lift⟩ :=
        lift_runs_ra_fields vars' routers_ra places_ra dest_ra ras_ra rca_ra owedUp_ra routerTold m_nd hqmid_md_to_mnd hov_mid hrun_rest
          (fun e he => by
            rcases hrest_noev e he with ⟨act, rfl⟩ | ⟨sol, mac, rfl⟩
            · exact Or.inl ⟨ip6Of env.source, act, rfl⟩
            · exact Or.inr ⟨sol, mac, rfl⟩)
      have hsil_rest : ∀ e ∈ es_rest, SilentAt c s.now.val e := fun e he => by
        rcases hrest_noev e he with ⟨act, rfl⟩ | ⟨sol, mac, rfl⟩
        · exact nd_step_silent_of_nsUnsendable
        · exact nd_step_silent_of_retargetNa
      refine ⟨[.evict s.now.val cl v, ev_nd] ++ es_rest, m1_ra, hm1_ra, hov1_ra,
        runs_append (runs_append (runs_single hstep_ev0) (runs_single (hqnd_eq_mid ▸ hstep_nd_ev))) hrun_rest_lift,
        by rw [List.flatMap_append, flatMap_silent_below hsil_rest]; rfl,
        by rw [List.flatMap_append, flatMap_silent_above hsil_rest]; rfl,
        by rw [List.flatMap_append, flatMap_silent_up hsil_rest]; rfl,
        by rw [List.flatMap_append, flatMap_silent_down hsil_rest]; rfl, ?_, ?_⟩
      · intro e he
        rcases List.mem_append.mp he with h1 | h2
        · rcases List.mem_cons.mp h1 with rfl | h1'
          · exact Or.inr rfl
          · simp only [List.mem_singleton] at h1'; subst h1'; exact Or.inr rfl
        · exact (hsil_rest e h2).time_eq
      · intro e he
        rcases List.mem_append.mp he with h1 | h2
        · rcases List.mem_cons.mp h1 with rfl | h1'
          · rfl
          · simp only [List.mem_singleton] at h1'; subst h1'; rfl
        · rcases hrest_noev e h2 with ⟨act, rfl⟩ | ⟨sol, mac, rfl⟩ <;> first | rfl | trivial
    · exact hno_ev_branch fun e he => by
        rw [hes1] at he
        rcases List.mem_cons.mp he with rfl | ht
        · exact rest
        · exact hrest_noev e ht

end LinkLayerNdRecv
