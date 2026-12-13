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
import LinkLayer.Lemmas.Nd.Recv.RouterAdvertisedLifetime
import LinkLayer.Lemmas.Nd.Recv.RouterAdvertisedReport
import LinkLayer.Lemmas.Nd.Recv.RouterAdvertisedLift
import LinkLayer.Lemmas.Nd.Recv.RouterAdvertisedInv

/-! # Link layer Neighbor Discovery receive path

This file: `router_advertised_spec`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link LinkLayerState
open LinkLayerNdCore
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerNdRecv

/-- What `router_advertised_spec` gives about `s'`, `es`, `q'`. -/
structure RouterAdvertisedSpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (b : _root_.Link.Bytes) (env : ndwire.Envelope) (rd : ndwire.Read) (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.router_advertised Mem s s.now env rd = ok s'
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  below_eq : es.flatMap (_root_.Link.Calls.rfc c).below = [.frame b]
  above_nil : es.flatMap (_root_.Link.Calls.rfc c).above = []
  up_nil : es.flatMap (_root_.Link.Calls.rfc c).up = []
  down_nil : es.flatMap (_root_.Link.Calls.rfc c).down = []
  time_ok : (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
      (_root_.Link.Calls.rfc c).time e = some s.now.val)
  clean : (∀ e ∈ es, IsRecvCleanEv s.now.val e)
  preserved : RsFieldsPreserved s s'
  inv : StateInv c s' q'

/-- Refinement of `discovery.Link.router_advertised` against
`Step.nd (.accept (.ra ...) os)`. -/
theorem router_advertised_spec {c : _root_.Link.Calls.Config} (deps : NdRecvDeps c)
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (b : _root_.Link.Bytes) (f : _root_.Link.Eth.Frame)
    (ip : _root_.Link.Nd.IpFields) (icmp : _root_.Link.Bytes)
    (env : ndwire.Envelope) (rd : ndwire.Read)
    (hop : U8) (managed other : Bool) (lifetime : U16) (reachable_time retrans_timer : U32)
    (os : List _root_.Link.Nd.Option')
    (_hup_len : s.owed_up_len.val ≤ 32)
    (hlive : ∀ r ∈ s.nd.routers.val, r.address ≠ 0#u128 → s.now.val < r.since.val + r.lifetime_ms.val)
    (hnoexp : NoExpiredAnycast s)
    (hcarries : _root_.Link.Calls.CarriesNd b f ip icmp)
    (hrecog : c.station.recog.Recognizes f.dst)
    (hident : _root_.Link.Nd.Host.Identifies q.nd.own (fun _ => false) ip.dst)
    (hnlb : _root_.Link.Nd.isLoopback ip.src = false)
    (hnmc : _root_.Link.Nd.isMulticast ip.src = false)
    (hip_src : ip.src = ip6Of env.source)
    (hrd_hdr : rd.header = .RouterAdvertisement hop managed other lifetime reachable_time retrans_timer)
    (hrec : _root_.Link.Nd.ReceivesConfiguredFor true (q.nd.rx c s.now.val) ip icmp
      (.accept (LinkNdValidate.bodyView rd.header) os))
    (hslla : rd.slla.map macOf = _root_.Link.Calls.slla os)
    (hmtu_bound : rd.mtu ≠ 0#u32 → 1280 ≤ rd.mtu.val ∧ rd.mtu.val ≤ c.station.deviceMtu)
    (hmtu : ∀ cur : Nat,
      (_root_.Link.Calls.mtus os).foldl (fun m x => if 1280 ≤ x ∧ x ≤ c.station.deviceMtu then x else m) cur =
        if rd.mtu = 0#u32 then cur else rd.mtu.val) :
    ∃ s' es q', RouterAdvertisedSpecPost c s q b env rd s' es q' := by
  have hrec' : _root_.Link.Nd.ReceivesConfiguredFor true (q.nd.rx c s.now.val) ip icmp
      (.accept (.ra (if hop.val = 0 then none else some hop.val) managed other lifetime.val
        (if reachable_time.val = 0 then none else some reachable_time.val)
        (if retrans_timer.val = 0 then none else some retrans_timer.val)) os) := by
    simpa [hrd_hdr, LinkNdValidate.bodyView] using hrec
  have hll : _root_.Link.Nd.isLinkLocal (ip6Of env.source) = true := by
    rw [← hip_src]; exact receives_accept_ra hrec'
  obtain ⟨hsrc_nz, hsrc_nlb, hsrc_nm⟩ := isLinkLocal_props hll
  obtain ⟨m0, hm0⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  have hm0_mono : q.nd.missedDeadline = true → m0 = true := fun h => hm0.mpr (Or.inl h)
  have hqat : q.at s.now.val = q := state_at_eq inv.clock_eq
  -- Step 1: `entry`, `ra_learn`, `apply6`
  obtain ⟨before, hbefore_ok, hbefore_eq⟩ := deps.entry_spec s.nd env.source
  have hbefore_map : before.map readEntry = q.nd.cache (ip6Of env.source) := by
    rw [hbefore_eq, inv.cache_eq]
    cases (s.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of env.source))) with
    | none => rfl
    | some nb => cases h : nb.failed <;> simp [h]
  obtain ⟨after, hra_ok, hra_eq⟩ := ra_learn_ok rd.slla before
  rw [hbefore_map, hslla] at hra_eq
  have inv_m0 : StateInv c s { q with nd := { q.nd with missedDeadline := m0 } } :=
    inv.with_missedDeadline m0 hm0_mono
  have hafter_existing : ∀ en, after = some en →
      (en.reach = .Incomplete ∨ en.reach = .Delay ∨ en.reach = .Probe) →
      ∃ nb ∈ s.nd.cache.val, nb.address = env.source ∧ nb.failed = false ∧ nb.entry.reach = en.reach := by
    apply active_existing_of_find
    intro en ha
    have hreach_inj : ∀ r1 r2 : nd.Reach, readReach r1 = readReach r2 → r1 = r2 := by
      intro r1 r2 h; cases r1 <;> cases r2 <;> simp [readReach] at h <;> rfl
    rw [ha, Option.map_some, ← hbefore_map] at hra_eq
    unfold _root_.Link.Nd.Host.raLearn at hra_eq
    cases hs : _root_.Link.Calls.slla os with
    | none =>
      rw [hs] at hra_eq
      cases hb : before with
      | none => rw [hb] at hra_eq; cases hra_eq
      | some en0 =>
        rw [hb] at hra_eq; simp only [Option.map_some, Option.some.injEq] at hra_eq
        exact Or.inr (Or.inr ⟨en0, by rw [← hbefore_eq, hb], (hreach_inj en.reach en0.reach (congrArg _root_.Link.Nd.Host.Entry.reach hra_eq)).symm⟩)
    | some mac =>
      rw [hs] at hra_eq
      cases hb : before with
      | none =>
        rw [hb] at hra_eq; simp only [Option.map_none, Option.map_some, Option.some.injEq] at hra_eq
        exact Or.inl (hreach_inj en.reach .Stale (by simpa [readEntry, readReach] using congrArg _root_.Link.Nd.Host.Entry.reach hra_eq))
      | some en0 =>
        rw [hb] at hra_eq; simp only [Option.map_some] at hra_eq
        split at hra_eq
        · exact Or.inr (Or.inr ⟨en0, by rw [← hbefore_eq, hb], (hreach_inj en.reach en0.reach (congrArg _root_.Link.Nd.Host.Entry.reach (Option.some.inj hra_eq))).symm⟩)
        · exact Or.inl (hreach_inj en.reach .Stale (by simpa [readEntry, readReach] using congrArg _root_.Link.Nd.Host.Entry.reach (Option.some.inj hra_eq)))
  obtain ⟨_, s1, es1, q1, _, happ_ok, hs1_eq, hs1_noact, hrun1, hkind1, htail1, _, inv1⟩ :=
    deps.apply6_spec inv_m0 (fun h => hm0.mpr (Or.inr h)) env.source after nd.NO_ACTIONS .No
      (fun _ => ⟨hsrc_nz, hsrc_nm⟩) (fun _ _ _ => hsrc_nlb)
      (by simp [LinkEffect.no_actions_eq]) (by simp [LinkEffect.no_actions_eq]) hafter_existing (fun _ _ _ => rfl)
      (by simp [LinkEffect.no_actions_eq])
  obtain ⟨declined, hdeclined, observationRun⟩ := apply6_observation_run (s := s) (s' := s1)
    (q := { q with nd := { q.nd with missedDeadline := m0 } }) (address := env.source) (after := after)
    (by simpa [_root_.Link.Calls.NdState.act] using hrun1)
  have canDecline (hd : declined = true) : q.nd.CanDecline c ip.src
      (_root_.Link.Nd.Host.raLearn (_root_.Link.Calls.slla os) (q.nd.cache ip.src)) := by
    rw [hip_src, ← hra_eq]
    exact (hdeclined hd).1
  obtain ⟨hs1_routers, hs1_dests, hs1_gen, -, -⟩ := hs1_noact rfl
  obtain ⟨hs1_now, hs1_hop, hs1_base, hs1_reach, hs1_retrans, hs1_mtu, hs1_own, hs1_own_len, hs1_solicit_at, hs1_solicitations, hs1_enabled, hs1_enabled_at, hs1_rs_delay, hs1_last_rs, hs1_dad, hs1_loopback, hs1_dest_next⟩ : s1.now = s.now ∧ s1.nd.cur_hop_limit = s.nd.cur_hop_limit ∧
      s1.nd.base_reachable_ms = s.nd.base_reachable_ms ∧ s1.nd.reachable_ms = s.nd.reachable_ms ∧
      s1.nd.retrans_ms = s.nd.retrans_ms ∧ s1.nd.link_mtu = s.nd.link_mtu ∧
      s1.nd.own = s.nd.own ∧ s1.nd.own_len = s.nd.own_len ∧
      s1.nd.solicit_at = s.nd.solicit_at ∧ s1.nd.solicitations = s.nd.solicitations ∧
      s1.nd.enabled = s.nd.enabled ∧ s1.nd.enabled_at = s.nd.enabled_at ∧
      s1.nd.rs_delay = s.nd.rs_delay ∧ s1.nd.last_rs = s.nd.last_rs ∧
      s1.nd.dad_transmits = s.nd.dad_transmits ∧ s1.nd.nonces = s.nd.nonces ∧
      s1.nd.dest_next = s.nd.dest_next := by
    rw [hs1_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hlive1 : ∀ r ∈ s1.nd.routers.val, r.address ≠ 0#u128 → s1.now.val < r.since.val + r.lifetime_ms.val := by
    rw [hs1_routers, hs1_now]; exact hlive
  -- Step 2: Variable updates & `sample_reachable`
  have fromU64U32_val : ∀ x : U32, (core.convert.num.FromU64U32.from x).val = x.val := by
    intro x
    simp only [core.convert.num.FromU64U32.from, UScalar.val, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by have := x.hBounds; simp [UScalarTy.numBits] at this ⊢; omega)
  let hop_new : U8 := if hop != 0#u8 then hop else s1.nd.cur_hop_limit
  have hu32 : U32.max = 4294967295 := by simp [U32.max, U32.numBits, UScalarTy.numBits]
  obtain ⟨adv, hadv⟩ : ∃ a, a = _root_.Link.Nd.Host.advertisedTime reachable_time.val
      _root_.Link.Nd.Host.maxReachableTime := ⟨_, rfl⟩
  have hadv_le : adv ≤ 3600000 := by
    rw [hadv]; exact advertisedTime_le _ (by decide)
  let reachable : U64 := LinkEffect.clampMs reachable_time nd.MAX_REACHABLE_TIME_MS
  have hreach_val : reachable.val = adv := by
    have hmax : nd.MAX_REACHABLE_TIME_MS.val = _root_.Link.Nd.Host.maxReachableTime := by
      simp [nd.MAX_REACHABLE_TIME_MS, _root_.Link.Nd.Host.maxReachableTime]
    rw [LinkEffect.clampMs_val, hmax, hadv]
  have hs1_rand : LinkEffect.Nd.StreamOk s1.nd.random := by rw [hs1_eq]; exact inv.random
  have hreach_changed_spec :
      ∃ base_new reach_new seed_new,
        LinkEffect.RaReachable Mem s1.nd hop_new reachable { s1.nd with
            base_reachable_ms := base_new, reachable_ms := reach_new, cur_hop_limit := hop_new,
            random := seed_new } ∧
        base_new.val = (if adv = 0 then s.nd.base_reachable_ms.val else adv) ∧
        0 < reach_new.val ∧ base_new.val ≤ U32.max ∧
        _root_.Link.Nd.Host.ReachableTimeOk base_new.val reach_new.val ∧
        (base_new.val = s.nd.base_reachable_ms.val → reach_new = s1.nd.reachable_ms) ∧
        LinkEffect.Nd.StreamOk seed_new := by
    by_cases hrc : ((reachable != 0#u64) && (reachable != s1.nd.base_reachable_ms)) = true
    · have hchanged : LinkEffect.raReachableChanged reachable s1.nd.base_reachable_ms = true := hrc
      simp only [Bool.and_eq_true, bne_iff_ne] at hrc
      have hrt_le : adv ≤ U32.max := by rw [hu32]; omega
      obtain ⟨sam, sd', hsr0, hsam_run⟩ := LinkEffect.Nd.sample_reachable_spec Mem
        { s1.nd with base_reachable_ms := reachable, cur_hop_limit := hop_new } reachable
        (by rw [hreach_val]; exact hrt_le) hs1_rand
      have hsam_ok_prop := hsam_run.inRange
      have hsr : nd.Nd.sample_reachable Mem
          { s1.nd with base_reachable_ms := reachable, cur_hop_limit := hop_new } reachable =
          ok (sam, { s1.nd with base_reachable_ms := reachable, cur_hop_limit := hop_new, random := sd' }) :=
        hsr0
      have hrt_nz : adv ≠ 0 := fun h => hrc.1 (UScalar.eq_of_val_eq (by rw [hreach_val, h]; rfl))
      have hsam_pos : 0 < sam.val := by
        unfold _root_.Link.Nd.Host.ReachableTimeOk at hsam_ok_prop
        omega
      refine ⟨reachable, sam, sd', .draw hchanged hsr, by simp [hreach_val, hrt_nz], hsam_pos,
        by rw [hreach_val]; exact hrt_le, hsam_ok_prop, ?_, hsam_run.ok⟩
      intro heq
      exfalso
      apply hrc.2
      exact UScalar.eq_of_val_eq (by rw [hs1_base]; exact heq)
    · have hsame : LinkEffect.raReachableChanged reachable s1.nd.base_reachable_ms = false :=
        Bool.eq_false_iff.mpr hrc
      have hcase : adv = 0 ∨ adv = s.nd.base_reachable_ms.val := by
        by_contra h
        push Not at h
        apply hrc
        simp only [Bool.and_eq_true, bne_iff_ne]
        exact ⟨fun e => h.1 (by rw [← hreach_val, e]; rfl),
               fun e => h.2 (by rw [← hreach_val, e, hs1_base])⟩
      have hbase_eq : s1.nd.base_reachable_ms.val =
          (if adv = 0 then s.nd.base_reachable_ms.val else adv) := by
        rw [hs1_base]
        rcases hcase with h0 | heq
        · simp [h0]
        · simp [heq]
      refine ⟨s1.nd.base_reachable_ms, s1.nd.reachable_ms, s1.nd.random, .keep hsame, hbase_eq,
        by rw [hs1_reach]; exact inv.reachable_bounds.1,
        by rw [hs1_base]; exact inv.reachable_bounds.2.1,
        by rw [hs1_base, hs1_reach]; exact inv.reachable_bounds.2.2,
        fun _ => rfl, hs1_rand⟩
  obtain ⟨base_new, reach_new, seed_new, hreach_run, hbase_val, hreach_pos, hbase_le, hreach_rok, hreach_same,
      hseed_ok⟩ :=
    hreach_changed_spec
  obtain ⟨advR, hadvR⟩ : ∃ a, a = _root_.Link.Nd.Host.advertisedTime retrans_timer.val
      _root_.Link.Nd.Host.maxRetransTimer := ⟨_, rfl⟩
  have hadvR0 : advR = 0 ↔ retrans_timer.val = 0 := by
    rw [hadvR]; exact advertisedTime_eq_zero (by decide)
  have hadvR_le : advR ≤ 4294967295 := by
    rw [hadvR]; exact advertisedTime_le _ (by decide)
  let retrans_most : U64 := core.convert.num.FromU64U32.from core.num.U32.MAX
  let retrans_new : U64 :=
    if retrans_timer != 0#u32 then LinkEffect.clampMs retrans_timer retrans_most else s1.nd.retrans_ms
  have hretrans_val : retrans_new.val = (if advR = 0 then s.nd.retrans_ms.val else advR) := by
    by_cases h0 : retrans_timer = 0#u32
    · have hz : advR = 0 := hadvR0.mpr (by rw [h0]; rfl)
      have hkeep : retrans_new = s1.nd.retrans_ms := by simp [retrans_new, h0]
      rw [hkeep, ite_eq_left hz, hs1_retrans]
    · have hnz : advR ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by rw [hadvR0.mp h]; rfl))
      have hset : retrans_new = LinkEffect.clampMs retrans_timer retrans_most := by
        simp [retrans_new, h0]
      have hmost : retrans_most.val = _root_.Link.Nd.Host.maxRetransTimer := by
        rw [fromU64U32_val]; simp [core.num.U32.MAX, _root_.Link.Nd.Host.maxRetransTimer, U32.rMax]
      rw [hset, ite_eq_right hnz, LinkEffect.clampMs_val, hmost, hadvR]
  have hretrans_run : LinkEffect.RaRetrans retrans_timer s1.nd.retrans_ms retrans_new := by
    by_cases h0 : retrans_timer = 0#u32
    · have hkeep : retrans_new = s1.nd.retrans_ms := by simp [retrans_new, h0]
      rw [hkeep]; exact .kept h0
    · have hset : retrans_new = LinkEffect.clampMs retrans_timer retrans_most := by
        simp [retrans_new, h0]
      rw [hset]; exact .taken h0 (LinkEffect.clamp_ms_eq _ _)
  have hretrans_bounds' : 0 < retrans_new.val ∧ retrans_new.val ≤ U32.max := by
    rw [hretrans_val]
    split
    · exact inv.retrans_bounds
    · rename_i hnz
      exact ⟨by omega, by rw [hu32]; omega⟩
  let mtu_new : U32 :=
    if rd.mtu != 0#u32 then rd.mtu else s1.nd.link_mtu
  have hmtu_val : mtu_new.val =
      (_root_.Link.Calls.mtus os).foldl (fun m x => if 1280 ≤ x ∧ x ≤ c.station.deviceMtu then x else m) s.nd.link_mtu.val := by
    rw [hmtu s.nd.link_mtu.val]
    by_cases hz : rd.mtu = 0#u32
    · simp only [mtu_new, hz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hs1_mtu]
    · simp only [mtu_new, hz, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]
  have hmtu_bounds' : 1280 ≤ mtu_new.val ∧ mtu_new.val ≤ s.device_mtu.val := by
    by_cases hz : rd.mtu = 0#u32
    · simp only [mtu_new, hz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hs1_mtu]
      exact inv.mtu_bounds
    · simp only [mtu_new, hz, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]
      have hb := hmtu_bound hz
      rw [inv.station_device_mtu_eq] at hb
      exact hb
  have hhop_val : hop_new.val = (if hop.val = 0 then s.nd.cur_hop_limit.val else hop.val) := by
    by_cases h0 : hop = 0#u8
    · subst h0; simp [hop_new, hs1_hop]
    · have h0v : hop.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq h)
      simp [hop_new, h0, h0v]
  let vars' : _root_.Link.Nd.Host.Variables :=
    ⟨mtu_new.val, hop_new.val, base_new.val, reach_new.val, retrans_new.val⟩
  have hvars'_eq : vars' = _root_.Link.Nd.Host.raVariables q.nd.vars
      ((if hop.val = 0 then none else some hop.val).getD 0)
      ((if reachable_time.val = 0 then none else some reachable_time.val).getD 0)
      ((if retrans_timer.val = 0 then none else some retrans_timer.val).getD 0)
      (_root_.Link.Calls.mtus os) c.station.deviceMtu reach_new.val := by
    have hh : (if hop.val = 0 then none else some hop.val).getD 0 = hop.val := by
      split <;> simp [*]
    have hr : (if reachable_time.val = 0 then none else some reachable_time.val).getD 0 = reachable_time.val := by
      split <;> simp [*]
    have hrt : (if retrans_timer.val = 0 then none else some retrans_timer.val).getD 0 = retrans_timer.val := by
      split <;> simp [*]
    rw [hh, hr, hrt, inv.vars_eq]
    unfold _root_.Link.Nd.Host.raVariables _root_.Link.Nd.Host.raBaseReachableTime
      _root_.Link.Nd.minLinkMtu
    simp only [← hadv, ← hadvR]
    have hreach_field : reach_new.val =
        if (if adv = 0 then s.nd.base_reachable_ms.val else adv) =
            s.nd.base_reachable_ms.val then
          s.nd.reachable_ms.val
        else reach_new.val := by
      by_cases hbe : (if adv = 0 then s.nd.base_reachable_ms.val else adv) = s.nd.base_reachable_ms.val
      · simp only [hbe, ↓reduceIte]
        have := hreach_same (hbase_val.trans hbe)
        rw [this, hs1_reach]
      · simp only [hbe, ↓reduceIte]
    simp only [vars', _root_.Link.Nd.Host.Variables.mk.injEq]
    exact ⟨hmtu_val, hhop_val, hbase_val, hreach_field, hretrans_val⟩
  -- Install the advertised values before updating the router list.
  let nd_vars : ArrayNd :=
    { s1.nd with
      base_reachable_ms := base_new, reachable_ms := reach_new, retrans_ms := retrans_new,
      cur_hop_limit := hop_new, link_mtu := mtu_new, random := seed_new }
  obtain ⟨s1_rl, fullOmit, hrl1_ok, hs1_rl_eq, hfull_iff, inv1_rl⟩ :=
    deps.router_lifetime_spec inv1 env.source lifetime hsrc_nz hlive1
  obtain ⟨s2, hrl2_ok, hs2_eq, hs2_len, hs2_read⟩ :=
    router_lifetime_with_advertised_values s1 nd_vars s1.now env.source lifetime
      inv1.owed_up_start_lt inv1.owed_up_len_le (inv1.upward_notices_le.trans (by decide)) inv1.router_next.2 hrl1_ok
  have head2 : s2.owed_up_start.val < 32 := by rw [hs2_eq]; exact inv1_rl.owed_up_start_lt
  have len2 : s2.owed_up_len.val ≤ 32 := by rw [hs2_len]; exact inv1_rl.owed_up_len_le
  have limit2 : s2.upward_notices.val ≤ 32 := by
    rw [hs2_eq]
    exact inv1_rl.upward_notices_le.trans (by decide)
  have next2 : s2.nd.router_next.val < 2 := by
    rw [hs2_eq]
    exact inv1_rl.router_next.2
  obtain ⟨s3, hs_report, report_frame, hs3_up_le, hs3_told, hs3_read⟩ :=
    advertisement_report s1 s2 s1.nd.router_told head2 len2 limit2 next2
  have hs3_eq : s3 = { withAdvertisedValues s1_rl nd_vars with
      nd := { (withAdvertisedValues s1_rl nd_vars).nd with router_told := s3.nd.router_told }
      owed_up := s3.owed_up
      owed_up_len := s3.owed_up_len } := by
    conv_lhs => rw [report_frame]
    rw [hs2_eq]
  let q1_rl : _root_.Link.Calls.State :=
    if fullOmit then q1 else
      { q1 with nd := lifetimeTold c.maxOwedUp q1.nd env.source lifetime s1.now.val (selectedRouter s1_rl.nd) }
  -- Step 5: Construct `Step.nd` and lift `es1`
  let q_app0 : _root_.Link.Calls.State :=
    { q with nd :=
        (({ q with nd := { q.nd with missedDeadline := m0 } }).nd.observe s.now.val (ip6Of env.source)
          (after.map readEntry) declined) }
  have hrun1' : Machines.Rfc.Runs (fun x => x = q_app0) (_root_.Link.Calls.Step c) es1 q1 := by
    exact observationRun
  have hq1_rd : q1.nd.routers = q.nd.routers ∧ q1.nd.dest = q.nd.dest ∧ q1.nd.vars = q.nd.vars ∧
      q1.nd.ras = q.nd.ras ∧ q1.nd.retransChangedAt = q.nd.retransChangedAt ∧ q1.nd.routerTold = q.nd.routerTold ∧
      q1.nd.routerPlaces = q.nd.routerPlaces ∧ q1.nd.routerNext = q.nd.routerNext := by
    have haux : ∀ {qa qb : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev},
        Machines.Rfc.Runs (fun x => x = qa) (_root_.Link.Calls.Step c) es qb →
        (∀ e ∈ es,
          (∃ cl a, a ≠ ip6Of env.source ∧ e = .evict s.now.val cl a) ∨
          (∃ act, e = .nsUnsendable s.now.val (ip6Of env.source) act) ∨
          (∃ sol mac, e = .retargetNa sol mac)) →
        qb.nd.routers = qa.nd.routers ∧ qb.nd.dest = qa.nd.dest ∧ qb.nd.vars = qa.nd.vars ∧
        qb.nd.ras = qa.nd.ras ∧ qb.nd.retransChangedAt = qa.nd.retransChangedAt ∧ qb.nd.routerTold = qa.nd.routerTold ∧
        qb.nd.routerPlaces = qa.nd.routerPlaces ∧ qb.nd.routerNext = qa.nd.routerNext := by
      intro qa qb es hr hk
      induction hr with
      | nil h => subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | snoc _ hst ih =>
        have hp := ih (fun e he => hk e (List.mem_append_left _ he))
        rcases hk _ (List.mem_append_right _ (List.mem_singleton_self _)) with
          ⟨cl, a, _, rfl⟩ | ⟨act, rfl⟩ | ⟨sol, mac, rfl⟩
        · replace hst := LinkStep.evict_iff.mp hst; obtain ⟨_, hst⟩ := hst; have hb := hst.body
          cases cl with
          | peer => obtain ⟨_, _, _, _, _, hq'⟩ := hb; subst hq'; exact hp
          | send => rcases hb with ⟨_, _, _, _, _, hq'⟩ | ⟨_, _, _, _, hq'⟩ <;> (subst hq'; exact hp)
          | router => rcases hb with ⟨_, _, _, _, hq'⟩ | ⟨_, _, _, hq'⟩ | ⟨_, _, hq'⟩ <;> (subst hq'; exact hp)
        · replace hst := LinkStep.nsUnsendable_iff.mp hst; obtain ⟨_, hst⟩ := hst; have hq' := hst.next; subst hq'; exact hp
        · replace hst := LinkStep.retargetNa_iff.mp hst; obtain ⟨_, _, hst⟩ := hst; have hq' := hst.next; subst hq'; exact hp
    cases declined <;> simpa [q_app0, _root_.Link.Calls.NdState.observe,
      _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry] using haux hrun1' hkind1
  have hq1_places := hq1_rd.2.2.2.2.2.2.1
  have hq1_next := hq1_rd.2.2.2.2.2.2.2
  have hfull_q : fullOmit = true ↔
      q.nd.routers (ip6Of env.source) = none ∧ 0 < lifetime.val ∧
      _root_.Link.Calls.routersFull c q.nd s.now.val := by
    simpa [hq1_rd.1, hs1_now, _root_.Link.Calls.routersFull] using hfull_iff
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
  have hlisted_eq : lifetimeListed q1.nd env.source lifetime s1.now.val =
      { q1.nd with
        routers := fun x => if x = ip6Of env.source then dl_ra else q.nd.routers x
        routerPlaces := if dl_ra.isNone then _root_.Link.Calls.unlistRouter q.nd.routerPlaces (ip6Of env.source)
          else if (q.nd.routers (ip6Of env.source)).isNone then
            _root_.Link.Calls.listRouter q.nd.routerPlaces (ip6Of env.source)
          else q.nd.routerPlaces
        dest := if (q.nd.routers (ip6Of env.source)).isSome && dl_ra = none then
          q.nd.dest.dropRouter (ip6Of env.source) else q.nd.dest } := by
    by_cases h0 : lifetime = 0#u16
    · subst h0
      have hdl : dl_ra = none := by
        simp only [dl_ra, _root_.Link.Nd.Host.routerUpdate, show (0#u16).val = 0 from rfl, ↓reduceIte]
        cases q.nd.routers (ip6Of env.source) <;> rfl
      simp only [lifetimeListed, ↓reduceIte, hdl, hq1_rd.1, hq1_rd.2.1, hq1_places, decide_true, Bool.and_true,
        Option.isNone_none]
    · have h0v : lifetime.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq h)
      have hdl : dl_ra = some (s.now.val + 1000 * lifetime.val) := by
        simp only [dl_ra, _root_.Link.Nd.Host.routerUpdate, h0v, ↓reduceIte]
        cases q.nd.routers (ip6Of env.source) <;> rfl
      simp only [lifetimeListed, h0, ↓reduceIte, hdl, hq1_rd.1, hq1_rd.2.1, hq1_places, hs1_now,
        reduceCtorEq, decide_false, Bool.and_false, Option.isNone_some, Bool.false_eq_true]
  have hframe : ∃ o r, q1_rl =
      { q1 with nd := { q1.nd with routers := routers_ra, routerPlaces := places_ra, dest := dest_ra, owedUp := o, routerTold := r } } := by
    cases hfo : fullOmit
    · simp only [q1_rl, hfo, Bool.false_eq_true, ↓reduceIte, lifetimeTold, routers_ra, places_ra, dest_ra]
      split
      · refine ⟨q1.nd.owedUp, q1.nd.routerTold, ?_⟩
        rw [hlisted_eq]
      · obtain ⟨o, r, eq⟩ := toldOf_eq c.maxOwedUp
          (lifetimeListed q1.nd env.source lifetime s1.now.val) (routerOf (selectedRouter s1_rl.nd))
        exact ⟨o, r, by rw [eq, hlisted_eq]⟩
    · exact ⟨q1.nd.owedUp, q1.nd.routerTold, by
        simp only [q1_rl, hfo, ↓reduceIte, routers_ra, places_ra, dest_ra, ← hq1_rd.1, ← hq1_rd.2.1,
          ← hq1_places]⟩
  obtain ⟨o_rl, r_rl, hq1_rl_eq⟩ := hframe
  have hselected : selected = routerOf (selectedRouter s1_rl.nd) := by
    unfold selected
    rw [hs3_eq]
    rfl
  have hdefault : q1_rl.nd.DefaultRouter selected := hselected.symm ▸ selectedRouter_default inv1_rl
  have hdefault_of_cache (n : _root_.Link.Calls.NdState)
      (routers : n.routers = routers_ra) (cache : n.cache = q1.nd.cache)
      (places : n.routerPlaces = places_ra) (next : n.routerNext = q1.nd.routerNext) :
      n.DefaultRouter selected :=
    defaultRouter_congr hdefault (routers.trans (by rw [hq1_rl_eq]))
      (fun a _ => congrFun (cache.trans (by rw [hq1_rl_eq])) a)
      (places.trans (by rw [hq1_rl_eq])) (next.trans (by rw [hq1_rl_eq]))
  let changed := vars'.linkMtu ≠ q.nd.vars.linkMtu ∨ vars'.curHopLimit ≠ q.nd.vars.curHopLimit
  let listed := fullOmit = false ∧ (q.nd.routers (ip6Of env.source)).isSome ≠ dl_ra.isSome
  have hq1_told := hq1_rd.2.2.2.2.2.1
  have hlen1 : q1.nd.owedUp.length = s1.owed_up_len.val := by
    rw [inv1.owed_up_eq]
    simp [ringElems]
  have hlenRl : q1_rl.nd.owedUp.length = s1_rl.owed_up_len.val := by
    rw [inv1_rl.owed_up_eq]
    simp [ringElems]
  have hbefore : (s2.owed_up_len.val, routerOf s2.nd.router_told) =
      if (listed ∧ selected ≠ q1.nd.routerTold) ∧ q1.nd.owedUp.length < s1.upward_notices.val then
        (q1.nd.owedUp.length + 1, selected) else (q1.nd.owedUp.length, q1.nd.routerTold) := by
    have ht : s2.nd.router_told = s1_rl.nd.router_told := by rw [hs2_eq]; rfl
    rw [hs2_len, ← hlenRl, ht, ← inv1_rl.router_told]
    change (q1_rl.nd.owedUp.length, q1_rl.nd.routerTold) = _
    by_cases hfo : fullOmit = false
    · by_cases roster : (q.nd.routers (ip6Of env.source)).isSome = dl_ra.isSome
      · simp [q1_rl, hfo, lifetimeTold, hq1_rd.1, roster, hlisted_eq, listed]
      · by_cases same : selected = q1.nd.routerTold
        · simp [q1_rl, hfo, lifetimeTold, hq1_rd.1, roster, hlisted_eq, listed,
            toldOf, ← hselected, same]
        · by_cases room : q1.nd.owedUp.length < s1.upward_notices.val
          · have full : ¬ s1.upward_notices.val ≤ q1.nd.owedUp.length := by omega
            simp [q1_rl, hfo, lifetimeTold, hq1_rd.1, roster, listed, toldOf, ← hselected,
              same, hlisted_eq, inv1.maxOwedUp_eq, _root_.Link.Calls.NdState.tell, room, full]
          · have full : s1.upward_notices.val ≤ q1.nd.owedUp.length := by omega
            simp [q1_rl, hfo, lifetimeTold, hq1_rd.1, roster, listed, toldOf, ← hselected,
              same, hlisted_eq, inv1.maxOwedUp_eq, _root_.Link.Calls.NdState.tell, room, full]
    · have kept : fullOmit = true := Bool.eq_true_of_not_eq_false hfo
      simp [q1_rl, kept, listed]
  let report := (((s2.nd.cur_hop_limit != s1.nd.cur_hop_limit) ||
    (s2.nd.link_mtu != s1.nd.link_mtu)) && (s2.nd.router_told = s1.nd.router_told))
  have report_iff : report = true ↔ changed ∧ routerOf s2.nd.router_told = q1.nd.routerTold := by
    have hhop : s2.nd.cur_hop_limit = hop_new := by rw [hs2_eq]; rfl
    have hmtu : s2.nd.link_mtu = mtu_new := by rw [hs2_eq]; rfl
    have eq_router : ∀ a b : U128, (a = b) ↔ routerOf a = routerOf b :=
      fun _ _ => ⟨congrArg routerOf, routerOf_inj⟩
    have eq_hop : (hop_new = s1.nd.cur_hop_limit) ↔ hop_new.val = s1.nd.cur_hop_limit.val :=
      ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩
    have eq_mtu : (mtu_new = s1.nd.link_mtu) ↔ mtu_new.val = s1.nd.link_mtu.val :=
      ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩
    simp only [report, changed, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, hhop, hmtu,
      decide_eq_true_eq, eq_router, inv1.router_told]
    rw [eq_hop, eq_mtu]
    simp only [inv.vars_eq, hs1_hop, hs1_mtu, vars']
    exact and_congr or_comm Iff.rfl
  have hcap2 : s2.upward_notices = s1.upward_notices := by rw [hs2_eq, hs1_rl_eq]; rfl
  have hselect2 : routerOf (selectedRouter s2.nd) = selected := by
    rw [hselected, hs2_eq]
    rfl
  have hmessage2 : readParameters
      { link_mtu := s2.nd.link_mtu, cur_hop_limit := s2.nd.cur_hop_limit, router := selectedRouter s2.nd } = vars'.parameters selected := by
    rw [readParameters_eq, hselect2, hs2_eq]
    rfl
  have hnotice (n : _root_.Link.Calls.NdState)
      (hnvars : n.vars = vars') (hnup : n.owedUp = q1.nd.owedUp)
      (hntold : n.routerTold = q1.nd.routerTold) :
      { n with owedUp := owedUp_ra, routerTold := routerTold } =
        if changed ∨ (listed ∧ selected ≠ n.routerTold) then n.tell c.maxOwedUp selected else n := by
    let requested := (listed ∧ selected ≠ n.routerTold) ∧ n.owedUp.length < s1.upward_notices.val
    have before : (s2.owed_up_len.val, routerOf s2.nd.router_told) =
        (if requested then n.owedUp.length + 1 else n.owedUp.length,
         if requested then selected else n.routerTold) := by
      rw [hbefore, ← hnup, ← hntold]
      unfold requested
      split <;> rfl
    have notice := ra_notice n selected s1.upward_notices.val changed listed s2.owed_up_len.val
      (routerOf s2.nd.router_told) (congrArg Prod.fst before) (congrArg Prod.snd before)
    dsimp only at notice
    have ring := hs3_read
    change owedUp_ra = _root_.Link.Calls.pushOwedUp (some s2.upward_notices.val)
      ((ringElems s2.owed_up.val s2.owed_up_start.val s2.owed_up_len.val 32).map readOwedUp)
      (if report then [.parameters (readParameters
        { link_mtu := s2.nd.link_mtu, cur_hop_limit := s2.nd.cur_hop_limit, router := selectedRouter s2.nd })]
        else []) at ring
    have last := hs3_told
    change s3.nd.router_told = (if report = true ∧ s2.owed_up_len.val < s2.upward_notices.val then
      selectedRouter s2.nd else s2.nd.router_told) at last
    have message1 : readParameters
        { link_mtu := nd_vars.link_mtu, cur_hop_limit := nd_vars.cur_hop_limit, router := selectedRouter s1_rl.nd } = n.vars.parameters selected := by
      rw [hnvars, readParameters_eq, hselected]
      rfl
    rw [hs2_read, hcap2, hmessage2, message1, ← inv1.owed_up_eq, ← hlen1, ← hnup, ← hs2_len, ← hnvars] at ring
    simp only [report_iff, ← hntold] at ring
    have toldEq : routerTold = if (changed ∧ routerOf s2.nd.router_told = n.routerTold) ∧
        s2.owed_up_len.val < s1.upward_notices.val then selected else routerOf s2.nd.router_told := by
      unfold routerTold
      rw [last, apply_ite routerOf]
      simp only [hcap2, hselect2, report_iff, ← hntold]
    rwa [← ring, ← toldEq, ← inv1.maxOwedUp_eq] at notice
  have hm0_or : (q.nd.missedDeadline || m0) = m0 := by
    cases hqm : q.nd.missedDeadline
    · simp
    · simp [hm0_mono hqm]
  have deviceMtuMatch : c.station.deviceMtu = c.deviceMtu :=
    inv.station_device_mtu_eq.trans inv.device_mtu_eq.symm
  have hbase_match : _root_.Link.Nd.Host.raBaseReachableTime q.nd.vars
      ((if reachable_time.val = 0 then none else some reachable_time.val).getD 0) = base_new.val := by
    have hr : (if reachable_time.val = 0 then none else some reachable_time.val).getD 0 =
        reachable_time.val := by
      split <;> simp [*]
    rw [inv.vars_eq, hbase_val, hr]
    unfold _root_.Link.Nd.Host.raBaseReachableTime
    simp only [← hadv]
  have hov_app0 : q_app0.nd.Overdue c s.now.val → m0 = true := by
    intro hov
    by_cases hd : declined = true
    · apply hm0.mpr ∘ Or.inr
      simpa [q_app0, _root_.Link.Calls.NdState.observe, hd, _root_.Link.Calls.NdState.Overdue,
        _root_.Link.Calls.NdState.test] using hov
    by_cases hm0t : m0 = true
    · exact hm0t
    · exfalso
      have hm0f : m0 = false := Bool.eq_false_iff.mpr hm0t
      have hq_nm : q.nd.missedDeadline = false := by
        cases h : q.nd.missedDeadline with
        | false => rfl
        | true => rw [hm0_mono h] at hm0f; cases hm0f
      have hq_nod : ¬ q.nd.Overdue c s.now.val := fun h => by
        have ht : m0 = true := hm0.mpr (Or.inr h); rw [ht] at hm0f; cases hm0f
      have hov_q : (q.nd.setObservedEntry s.now.val (ip6Of env.source)
          (_root_.Link.Nd.Host.raLearn (_root_.Link.Calls.slla os) (q.nd.cache (ip6Of env.source))) false).Overdue c s.now.val := by
        simpa [q_app0, hra_eq, _root_.Link.Calls.NdState.observe, hd, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, _root_.Link.Calls.NdState.Overdue,
          _root_.Link.Calls.NdState.test] using hov
      rcases overdue_after_raLearn_or_na inv hov_q with hq_ov | hna
      · exact hq_nod hq_ov
      · obtain ⟨-, s0, hs0, hanyc, -, hexp, hmv⟩ := hna
        have : _root_.Link.Nd.Host.maxAnycastDelayTime = 1000 := rfl
        rcases no_expired_of_clean_noExpiredAnycast inv hnoexp hq_nm hq_nod s0 hs0 hanyc with hle | hm
        · omega
        · exact hmv hm
  have hmd_app0 : q_app0.nd.missedDeadline = m0 := by simp [q_app0]
  have hov_app0' : q_app0.nd.Overdue c s.now.val → q_app0.nd.missedDeadline = true ∨ OverdueAnycastNa q_app0.nd s.now.val :=
    fun hov => Or.inl (hmd_app0.trans (hov_app0 hov))
  -- Helper: a run with no `.evict` preserves `owedUp` and lifts across RA fields.
  have hno_evict_fields : ∀ {qa qb : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev},
      Machines.Rfc.Runs (fun x => x = qa) (_root_.Link.Calls.Step c) es qb →
      (∀ e ∈ es,
        (∃ act, e = .nsUnsendable s.now.val (ip6Of env.source) act) ∨
        (∃ sol mac, e = .retargetNa sol mac)) →
      qb.nd.owedUp = qa.nd.owedUp ∧ qb.nd.cache = qa.nd.cache ∧ qb.nd.routerTold = qa.nd.routerTold := by
    intro qa qb es hr hk
    induction hr with
    | nil h => subst h; exact ⟨rfl, rfl, rfl⟩
    | snoc _ hst ih =>
      have hp := ih (fun e he => hk e (List.mem_append_left _ he))
      rcases hk _ (List.mem_append_right _ (List.mem_singleton_self _)) with
        ⟨act, rfl⟩ | ⟨sol, mac, rfl⟩
      · replace hst := LinkStep.nsUnsendable_iff.mp hst; obtain ⟨_, hst⟩ := hst; have hq' := hst.next; subst hq'; exact hp
      · replace hst := LinkStep.retargetNa_iff.mp hst; obtain ⟨_, _, hst⟩ := hst; have hq' := hst.next; subst hq'; exact hp
  have hruns_cons : ∀ {qa qb : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev} {es : List _root_.Link.Calls.Ev},
      Machines.Rfc.Runs (fun x => x = qa) (_root_.Link.Calls.Step c) (e :: es) qb →
      ∃ qm, _root_.Link.Calls.Step c qa e qm ∧ Machines.Rfc.Runs (fun x => x = qm) (_root_.Link.Calls.Step c) es qb := by
    intro qa qb e es hr
    generalize hls : e :: es = ls at hr
    induction hr generalizing es with
    | nil _ => cases hls
    | @snoc es_p qm_p qn_p e_last hpre hst ih =>
      cases es_p with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hls
        obtain ⟨rfl, rfl⟩ := hls
        have hqeq : qm_p = qa := by
          generalize hl0 : ([] : List _root_.Link.Calls.Ev) = l0 at hpre
          cases hpre with
          | nil h => exact h
          | snoc _ _ => simp at hl0
        subst hqeq
        exact ⟨qn_p, hst, .nil rfl⟩
      | cons e0 es0 =>
        simp only [List.cons_append, List.cons.injEq] at hls
        obtain ⟨rfl, rfl⟩ := hls
        obtain ⟨qm, hst0, hrun0⟩ := ih rfl
        exact ⟨qm, hst0, .snoc hrun0 hst⟩
  let ev_nd := _root_.Link.Calls.Ev.nd b f s.now.val ip icmp
    (.accept (LinkNdValidate.bodyView rd.header) os) false declined selected
  have hnd_and_lift :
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
    exact router_advertised_nd_and_lift c s q inv b f ip icmp env rd hop managed other lifetime reachable_time
        retrans_timer os hcarries hrecog hident hnlb hnmc hip_src hrd_hdr hrec m0 hm0 hqat after hra_eq s1 es1
        q1 hkind1 htail1 declined hdeclined canDecline base_new reach_new hreach_rok hvars'_eq fullOmit s3
        hrun1' hq1_next hfull_q hdefault_of_cache hq1_told hnotice hm0_or deviceMtuMatch hbase_match hov_app0
        hmd_app0 hov_app0' hno_evict_fields hruns_cons
  obtain ⟨es_pre, m1_ra, hm1_ra, -, hrun_pre, hpre_bel, hpre_ab, hpre_up, hpre_dn, hpre_tm, hpre_cl⟩ :=
    hnd_and_lift
  have hm_rl_mono : q1_rl.nd.missedDeadline = true → m1_ra = true := by
    rw [hq1_rl_eq]; exact hm1_ra
  let q_final : _root_.Link.Calls.State :=
    { q1_rl with nd := { q1_rl.nd with
      vars := vars', ras := ras_ra, retransChangedAt := rca_ra, owedUp := owedUp_ra, routerTold := routerTold, missedDeadline := m1_ra } }
  have hrun_total : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es_pre q_final := by
    simpa [q_final, hq1_rl_eq] using hrun_pre
  -- Step 6: `solicit_at` update + optional `refresh_deadlines` + `next_due`
  let s4 : ArrayLink :=
    if lifetime != 0#u16 then { s3 with nd := { s3.nd with solicit_at := core.num.U64.MAX } } else s3
  have hs4_fields : RouterRefreshFields s4 s1_rl s3 s4 base_new reach_new retrans_new hop_new mtu_new seed_new ∧
      s4.due = s1_rl.due ∧ s4.nd.own = s1_rl.nd.own ∧ s4.nd.cache = s1_rl.nd.cache := by
    by_cases h0 : (lifetime != 0#u16) = true <;>
      simp only [s4, h0, ↓reduceIte, Bool.false_eq_true] <;>
      rw [hs3_eq] <;> dsimp only [withAdvertisedValues, nd_vars] <;> exact ⟨by constructor <;> first | rfl | frame_same, rfl, rfl, rfl⟩
  obtain ⟨hs4_f, hs4_due, hs4_own, hs4_cache⟩ := hs4_fields
  have hbc4 : s4.ipv4_broadcasts = s1_rl.ipv4_broadcasts := by
    have h3 : s3.ipv4_broadcasts = s1_rl.ipv4_broadcasts := by
      rw [hs3_eq]
      rfl
    by_cases h0 : (lifetime != 0#u16) = true <;> simp only [s4, h0, ↓reduceIte, Bool.false_eq_true] <;> exact h3
  have hbcl4 : s4.broadcasts_len = s1_rl.broadcasts_len := by
    have h3 : s3.broadcasts_len = s1_rl.broadcasts_len := by
      rw [hs3_eq]
      rfl
    by_cases h0 : (lifetime != 0#u16) = true <;> simp only [s4, h0, ↓reduceIte, Bool.false_eq_true] <;> exact h3
  have hs4_sol : s4.nd.solicit_at = if lifetime != 0#u16 then core.num.U64.MAX else s1_rl.nd.solicit_at := by
    have hs3_sol : s3.nd.solicit_at = s1_rl.nd.solicit_at := by
      rw [hs3_eq]
      rfl
    by_cases h0 : (lifetime != 0#u16) = true <;> simp [s4, h0, hs3_sol]
  have hcool4 : NdCooldownInv s4.nd.cache.val s4.now.val q_final.nd := by
    rw [hs4_f.keeps.now, hs4_cache]
    exact inv1_rl.nd_cooldown
  have hs_final_exists :
      ∃ s_fin : ArrayLink,
        LinkEffect.RaDeadlines Mem s4
          (LinkEffect.raTimingChanged reachable s1.nd.base_reachable_ms retrans_timer) s_fin ∧
        RsFieldsPreserved s s_fin ∧
        StateInv c s_fin q_final := by
    -- Helper to assemble `StateInv c sf q_final` once deadlines & due_bound match
    have hmk_inv : ∀ (sf : ArrayLink),
        sf = { s4 with nd := { s4.nd with own := sf.nd.own, cache := sf.nd.cache }, due := sf.due } →
        (∀ j < 4, ∀ o, s4.nd.own.val[j]? = some o →
          ∃ o', sf.nd.own.val[j]? = some o' ∧
            o' = { o with deadline := o'.deadline } ∧
            (j < s4.nd.own_len.val ∧ o.state = .Tentative →
              o'.deadline.val = dadDeadlineVal o retrans_new) ∧
            (¬ (j < s4.nd.own_len.val ∧ o.state = .Tentative) → o' = o)) →
        (∀ j < 8, ∀ n, s4.nd.cache.val[j]? = some n →
          ∃ n', sf.nd.cache.val[j]? = some n' ∧
            n' = { n with deadline := n'.deadline } ∧
            (n.address ≠ 0#u128 ∧ n.failed = false → n'.deadline.val = cacheDeadline sf.nd n') ∧
            (n.address = 0#u128 ∨ n.failed = true → n' = n)) →
        dueBound sf →
        NdCooldownInv sf.nd.cache.val sf.now.val q_final.nd →
        StateInv c sf q_final := by
      exact router_advertised_mk_inv c s q inv env rd hop lifetime retrans_timer s1 q1 hs1_eq hs1_now base_new
          reach_new seed_new hreach_pos hbase_le hreach_rok hseed_ok hretrans_bounds' hmtu_bounds' s1_rl
          fullOmit hs1_rl_eq inv1_rl s3 hs3_up_le hs3_eq hq1_rd o_rl r_rl hq1_rl_eq m1_ra hm_rl_mono hs4_f
          hs4_own hs4_cache hbc4 hbcl4 hs4_sol
    have hs4_rs : RsFieldsPreserved s s4 := {
      solicitations := by rw [hs4_f.keeps.nd_solicitations, hs1_rl_eq, hs1_solicitations]
      enabled_at := by rw [hs4_f.keeps.nd_enabled_at, hs1_rl_eq, hs1_enabled_at]
      rs_delay := by rw [hs4_f.keeps.nd_rs_delay, hs1_rl_eq, hs1_rs_delay]
      last_rs := by rw [hs4_f.keeps.nd_last_rs, hs1_rl_eq, hs1_last_rs]
      solicit_at := by
        rw [hs4_sol]
        split
        · exact Or.inr rfl
        · exact Or.inl (by rw [hs1_rl_eq, hs1_solicit_at]) }
    by_cases htc : (((reachable != 0#u64) && (reachable != s1.nd.base_reachable_ms)) || (retrans_timer != 0#u32)) = true
    · have hown4 : s4.nd.own_len.val ≤ 4 := by rw [hs4_f.keeps.nd_own_len]; exact inv1_rl.own_len_le
      obtain ⟨s5, refresh_deadlines_post⟩ := deps.refresh_deadlines_spec s4 hown4
      have href_ok := refresh_deadlines_post.run
      have hs5_eq := refresh_deadlines_post.frame
      have hown5 := refresh_deadlines_post.own_deadlines
      have hcache5 := refresh_deadlines_post.cache_deadlines
      have hown5_le : s5.nd.own_len.val ≤ 4 := by rw [hs5_eq]; exact hown4
      obtain ⟨d_next, hnd_ok, hdue5, -⟩ := deps.next_due_spec s5 hown5_le
      have hcool5 : NdCooldownInv s5.nd.cache.val s5.now.val q_final.nd :=
        LinkLayerNdCore.refresh_deadlines_cooldown hown4 href_ok hcool4 rfl
      refine ⟨{ s5 with due := d_next }, .refresh htc href_ok hnd_ok, {
        solicitations := by dsimp only; rw [hs5_eq]; exact hs4_rs.solicitations
        enabled_at := by dsimp only; rw [hs5_eq]; exact hs4_rs.enabled_at
        rs_delay := by dsimp only; rw [hs5_eq]; exact hs4_rs.rs_delay
        last_rs := by dsimp only; rw [hs5_eq]; exact hs4_rs.last_rs
        solicit_at := by dsimp only; rw [hs5_eq]; exact hs4_rs.solicit_at },
        hmk_inv { s5 with due := d_next } (by rw [hs5_eq]) ?_ ?_ hdue5 hcool5⟩
      · intro j hj o ho
        obtain ⟨o', ho', heq, h1, h2⟩ := hown5 j hj o ho
        exact ⟨o', ho', heq, by rw [hs4_f.nd_retrans_ms] at h1; exact h1, h2⟩
      · intro j hj n hn
        obtain ⟨n', hn', heq, h1, h2⟩ := hcache5 j hj n hn
        refine ⟨n', hn', heq, ?_, h2⟩
        intro hnz
        have hdl := h1 hnz
        have hcd_eq : cacheDeadline s4.nd n = cacheDeadline s5.nd n' := by
          rw [hs5_eq, heq]; simp [cacheDeadline]
        rw [← hcd_eq]; exact hdl
    · have hno_rc : ¬ (((reachable != 0#u64) && (reachable != s1.nd.base_reachable_ms)) = true) := by
        intro h; apply htc; simp [h]
      have hrt0 : retrans_timer = 0#u32 := by
        by_contra hne; apply htc; simp [hne]
      have hreach_eq_old : reach_new = s1_rl.nd.reachable_ms := by
        have h1 : base_new.val = s.nd.base_reachable_ms.val := by
          rw [hbase_val]
          by_cases hz : adv = 0
          · simp [hz]
          · simp only [hz, ↓reduceIte]
            by_contra hne
            apply hno_rc
            simp only [Bool.and_eq_true, bne_iff_ne]
            exact ⟨fun e => hz (by rw [← hreach_val, e]; rfl),
                   fun e => hne (by rw [← hreach_val, e, hs1_base])⟩
        have := hreach_same h1
        rw [hs1_rl_eq]; exact this
      have hretrans_eq_old : retrans_new = s1_rl.nd.retrans_ms := by
        simp only [retrans_new, hrt0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        rw [hs1_rl_eq]
      refine ⟨s4, .keep (Bool.eq_false_iff.mpr htc), hs4_rs,
        hmk_inv s4 rfl ?_ ?_ ?_ hcool4⟩
      · intro j hj o ho
        refine ⟨o, ho, rfl, ?_, fun _ => rfl⟩
        rintro ⟨hjlt, htent⟩
        rw [hs4_own] at ho
        rw [hs4_f.keeps.nd_own_len] at hjlt
        rw [hretrans_eq_old]; exact inv1_rl.own_deadline hjlt ho htent
      · intro j hj n hn
        refine ⟨n, hn, rfl, ?_, fun _ => rfl⟩
        rintro ⟨hnz, hnf⟩
        rw [hs4_cache] at hn
        have hcf := inv1_rl.cache_fields n (List.mem_of_getElem? hn) hnz
        have hcd_eq : cacheDeadline s4.nd n = cacheDeadline s1_rl.nd n := by
          simp [cacheDeadline, hs4_f.nd_reachable_ms,
            hs4_f.nd_retrans_ms, hreach_eq_old, hretrans_eq_old]
        rw [hcd_eq]; exact hcf.deadline_eq hnf
      · refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hs4_due, hs4_sol]
          split
          · rw [u64_max_val]; exact s1_rl.due.hBounds.le |> fun _ => by
              have := s1_rl.due.hBounds; have := u64_max_nat; simp [UScalarTy.numBits] at *; omega
          · exact inv1_rl.due_bound.1
        · rw [hs4_due, hs4_own,
            hs4_f.keeps.nd_own_len]
          exact inv1_rl.due_bound.2.1
        · rw [hs4_due, hs4_cache,
            hs4_f.nd_retrans_ms,
            hretrans_eq_old]
          exact inv1_rl.due_bound.2.2.1
        · rw [hs4_due, hs4_f.keeps.nd_routers]
          exact inv1_rl.due_bound.2.2.2
  obtain ⟨s_fin, hs_fin_run, hrs_fin, inv_fin⟩ := hs_final_exists
  refine ⟨s_fin, es_pre, q_final,
    { run := ?_,
      runs := hrun_total,
      below_eq := hpre_bel,
      above_nil := hpre_ab,
      up_nil := hpre_up,
      down_nil := hpre_dn,
      time_ok := hpre_tm,
      clean := hpre_cl,
      preserved := hrs_fin,
      inv := inv_fin }⟩
  rw [hs1_now] at hrl2_ok
  exact (LinkEffect.router_advertised_effect Mem s s.now env rd s_fin).mpr (.advertised
    { header := hrd_hdr, entry := hbefore_ok, learn := hra_ok, apply6 := happ_ok,
      reachable := LinkEffect.clamp_ms_eq _ _,
      draw := hreach_run, retrans := hretrans_run, report := hs_report,
      lifetime := hrl2_ok, deadlines := hs_fin_run })

end LinkLayerNdRecv
