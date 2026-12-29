import LinkLayer.Effect.Discovery.ClampMs
import LinkLayer.Lemmas.Nd.Core.RemoveRouter
import LinkLayer.Lemmas.Nd.Recv.Deps
import LinkLayer.Lemmas.Nd.Recv.MessageStep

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

variable {lm : _root_.Link.Calls.LinkMemory}

theorem router_advertised_nd_and_lift
    (c : Link.Calls.Config)
    (s : lm.State)
    (q : Link.Calls.State)
    (inv : StateInv c s q)
    (fresh : NoExpiredAnycast s)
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
    (marked : Late c q.nd s.now.val → m0 = true)
    (after : Option nd.Entry)
    (hra_eq : Option.map readEntry after = raLearn (Link.Calls.slla os) (q.nd.cache (ip6Of env.source)))
    (s1 : lm.State)
    (es1 : List Link.Calls.Ev)
    (q1 : Link.Calls.State)
    (hkind1 : ∀ e ∈ es1,
        (∃ (cl : Link.Calls.EvictClaim) (a : Ip6), TakesFor q.nd.cache (ip6Of env.source) after cl a ∧ e = Link.Calls.Ev.evict (s.now.val) cl a) ∨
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
    ∀ (s3 : lm.State),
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
      (ringElems s3.owed_up.val s3.owed_up_start.val s3.owed_up_len.val s3.owed_up.val.length).map readOwedUp
    (∀ (n : _root_.Link.Calls.NdState), n.routers = routers_ra → n.cache = q1.nd.cache →
        n.routerPlaces = places_ra → n.routerNext = q1.nd.routerNext → n.DefaultRouter selected) →
    let changed := vars'.linkMtu ≠ q.nd.vars.linkMtu ∨ vars'.curHopLimit ≠ q.nd.vars.curHopLimit
    let listed := fullOmit = false ∧ (q.nd.routers (ip6Of env.source)).isSome ≠ dl_ra.isSome
    (∀ (n : _root_.Link.Calls.NdState), n.vars = vars' → n.owedUp = q1.nd.owedUp →
        n.routerTold = q1.nd.routerTold → { n with owedUp := owedUp_ra, routerTold := routerTold } =
          if changed ∨ (listed ∧ selected ≠ n.routerTold) then n.tell c.maxOwedUp selected else n) →
    (c.station.deviceMtu = c.deviceMtu) →
    (_root_.Link.Nd.Host.raBaseReachableTime q.nd.vars
        ((if reachable_time.val = 0 then none else some reachable_time.val).getD 0) = base_new.val) →
    (q1.nd.missedDeadline = true → m0 = true) ∧ ∃ es_pre, MessageRead c q s.now.val b es_pre ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es_pre
        { q1 with nd := { q1.nd with
          vars := vars', routers := routers_ra, routerPlaces := places_ra, dest := dest_ra,
          ras := ras_ra, retransChangedAt := rca_ra, owedUp := owedUp_ra, routerTold := routerTold
          missedDeadline := m0 } } := by
  intro hop_new base_new reach_new hreach_rok retrans_most retrans_new mtu_new vars' hvars'_eq fullOmit s3 q_app0
    observationRun hq1_next hfull_q dl_ra routers_ra places_ra dest_ra ras_ra rca_ra selected routerTold owedUp_ra
    hdefault_of_cache changed listed hnotice deviceMtuMatch hbase_match
  obtain ⟨before, rest, q0, rfl, place, source, retargets, run⟩ := place_first inv.clock_eq hm0 marked
    (marked_of_late_observed inv fresh (fun h => hm0.mpr (.inl h)) marked (hra_eq ▸ raLearn_reach))
    (fun e member => (hkind1 e member).imp_left fun ⟨claim, v, taken, h⟩ => ⟨claim, v, taken.other, h⟩) htail1
    (fun d => (hdeclined d).2) observationRun
  obtain ⟨up1, cache1, told1, mark1⟩ := retarget_run_keeps run retargets
  let learned : _root_.Link.Calls.NdState :=
    { q0.nd.observe s.now.val (ip6Of env.source) (after.map readEntry) declined with
      vars := vars', routers := routers_ra, routerPlaces := places_ra, dest := dest_ra,
      ras := ras_ra, retransChangedAt := rca_ra, owedUp := owedUp_ra, routerTold := routerTold }
  have default : learned.DefaultRouter selected := hdefault_of_cache learned rfl
    (by rw [cache1]; cases declined <;> rfl) rfl
    (by rw [hq1_next]; cases declined <;> exact place.routerNext)
  have reported := hnotice { learned with owedUp := q0.nd.owedUp, routerTold := q0.nd.routerTold } rfl
    (by rw [up1]; cases declined <;> rfl) (by rw [told1]; cases declined <;> rfl)
  change learned = _ at reported
  have declines (d : declined = true) : q0.nd.CanDecline c ip.src
      (raLearn (_root_.Link.Calls.slla os) (q0.nd.cache ip.src)) := by
    obtain rfl : before = [] := (List.append_eq_nil_iff.mp (hdeclined d).2).1
    rw [place.same]
    exact canDecline d
  have full0 : _root_.Link.Calls.routersFull c q0.nd s.now.val ↔ _root_.Link.Calls.routersFull c q.nd s.now.val := by
    simp [_root_.Link.Calls.routersFull, place.routers]
  have accepts : _root_.Link.Calls.Accepts c q0.nd s.now.val ip icmp (LinkNdValidate.bodyView rd.header) os learned
      declined selected := by
    simp only [hrd_hdr, LinkNdValidate.bodyView, _root_.Link.Calls.Accepts, inv.configured_mtu_bound, ↓reduceIte]
    refine ⟨reach_new.val, vars', by rw [place.vars]; exact hbase_match ▸ hreach_rok,
      by rw [place.vars, ← deviceMtuMatch]; exact hvars'_eq, ?_⟩
    rw [_root_.Link.Calls.NdState.WithObservation]
    refine ⟨declines, ?_⟩
    cases hfo : fullOmit
    · right
      refine ⟨?_, ?_, ?_⟩
      · rw [hip_src, place.routers, full0]
        intro h
        cases hfo.symm.trans (hfull_q.mpr h)
      · apply defaultRouter_congr default
        · simp [learned, hip_src, place.routers, routers_ra, dl_ra, hfo]
        · intro a _
          simp only [learned, hip_src, source, hra_eq]
        · simp [learned, hip_src, place.routers, place.routerPlaces, places_ra, dl_ra, hfo]
        · cases declined <;> rfl
      · cases declined <;>
          simpa [learned, hip_src, hra_eq, source, place.routers, place.dest, place.routerPlaces, place.ras,
            place.retransChangedAt, place.vars, place.routerTold, dl_ra, routers_ra, places_ra, dest_ra, ras_ra,
            rca_ra, hfo, listed, changed, _root_.Link.Calls.NdState.observe,
            _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry] using! reported
    · left
      obtain ⟨hnone, hpos, hrf⟩ := hfull_q.mp hfo
      refine ⟨by rw [place.routers, hip_src]; exact hnone, hpos, full0.mpr hrf, ?_, ?_⟩
      · apply defaultRouter_congr default
        · simp [learned, place.routers, routers_ra, hfo]
        · intro a _
          simp only [learned, hip_src, source, hra_eq]
        · cases declined <;> simp [learned, place.routerPlaces, places_ra, hfo, _root_.Link.Calls.NdState.observe,
            _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry]
        · cases declined <;> rfl
      · cases declined <;>
          simpa [learned, hip_src, hra_eq, source, place.routers, place.dest, place.routerPlaces, place.ras,
            place.retransChangedAt, place.vars, routers_ra, places_ra, dest_ra, ras_ra, rca_ra, hfo, listed, changed,
            _root_.Link.Calls.NdState.observe, _root_.Link.Calls.NdState.setObservedEntry,
            _root_.Link.Calls.NdState.setEntry] using! reported
  have step := place.learns (b := b) (f := f) inv hcarries hrecog hident hnlb hnmc
    (by simp [hrd_hdr, LinkNdValidate.bodyView]) hrec (by simp [hrd_hdr, LinkNdValidate.bodyView])
    (by simp [hrd_hdr, LinkNdValidate.bodyView]) accepts (by simp [learned, place.ipv6Disabled])
  have lifted := lift_runs_ra_fields vars' routers_ra places_ra dest_ra ras_ra rca_ra owedUp_ra routerTold m0 run
    retargets
  have taught : { ({ q0.nd with missedDeadline := m0 } : _root_.Link.Calls.NdState).observe s.now.val
        (ip6Of env.source) (after.map readEntry) declined with
        vars := vars', routers := routers_ra, routerPlaces := places_ra, dest := dest_ra,
        ras := ras_ra, retransChangedAt := rca_ra, owedUp := owedUp_ra, routerTold := routerTold
        missedDeadline := m0 } =
      { learned with missedDeadline := learned.missedDeadline || m0 } := by
    have mark := place.marked
    cases declined <;> simp [learned, mark, _root_.Link.Calls.NdState.observe,
      _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry]
  rw [taught] at lifted
  exact ⟨fun h => by rw [mark1, _root_.Link.Calls.NdState.observe_missedDeadline] at h; exact h, _,
    messageRead place hkind1 (.inl hip_src) (.inl retargets),
    runs_append place.runs (runs_append (runs_single step) lifted)⟩

end LinkLayerNdRecv
