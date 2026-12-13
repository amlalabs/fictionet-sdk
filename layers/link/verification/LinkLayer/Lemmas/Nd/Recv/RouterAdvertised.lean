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

/-! # Link layer Neighbor Discovery receive path

This file: `router_advertised_spec`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link LinkLayerState
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerNdRecv

theorem drop_router_congr (n1 n2 : ArrayNd) (router : U128) (hdeq : n1.dests = n2.dests)
    {n1' : ArrayNd} (hok : nd.Nd.drop_router Mem n1 router = ok n1') :
    nd.Nd.drop_router Mem n2 router = ok { n2 with dests := n1'.dests } ∧
    n1' = { n1 with dests := n1'.dests } := by
  unfold nd.Nd.drop_router at hok ⊢
  by_cases h0 : router = 0#u128
  · simp only [h0, ↓reduceIte, ok.injEq] at hok ⊢
    subst hok
    exact ⟨by cases n2; simp [hdeq], rfl⟩
  · simp only [h0, ↓reduceIte, array_as_mut_eq, Std.bind_ok, Std.uncurry_apply_pair] at hok ⊢
    cases hloop : nd.Nd.drop_router_loop router 0#usize n1.dests.to_slice with
    | div => simp [hloop] at hok
    | vis _ _ => simp [hloop] at hok
    | ret d1 =>
      rw [hloop, Std.bind_ok, ok.injEq] at hok
      subst hok
      rw [← hdeq, hloop, Std.bind_ok]
      exact ⟨rfl, rfl⟩

theorem router_lifetime_congr (s1 s2 : ArrayLink) (now : U64) (router : U128) (seconds : U16)
    (hr : s1.nd.routers = s2.nd.routers) (hd : s1.nd.dests = s2.nd.dests)
    (hg : s1.nd.generation = s2.nd.generation) (hdue : s1.due = s2.due)
    {s1' : ArrayLink}
    (hok : discovery.Link.router_lifetime Mem s1 now router seconds = ok s1')
    (heq1 : s1' = { s1 with
      nd := { s1.nd with routers := s1'.nd.routers, dests := s1'.nd.dests, generation := s1'.nd.generation }
      due := s1'.due }) :
    discovery.Link.router_lifetime Mem s2 now router seconds =
      ok { s2 with
        nd := { s2.nd with routers := s1'.nd.routers, dests := s1'.nd.dests, generation := s1'.nd.generation }
        due := s1'.due } := by
  have hplace : ∀ x, discovery.Link.router_place Mem s2 x = discovery.Link.router_place Mem s1 x := by
    intro x
    unfold discovery.Link.router_place
    simp only [array_as_ref_eq, hr]
  have hlen : nd.Nd.routers_len Mem s2.nd = nd.Nd.routers_len Mem s1.nd := by
    unfold nd.Nd.routers_len
    simp only [array_as_ref_eq, hr]
  have hvic : discovery.Link.router_victim Mem s2 now = discovery.Link.router_victim Mem s1 now := by
    unfold discovery.Link.router_victim
    simp only [hplace, hlen, array_as_ref_eq, hr]
  unfold discovery.Link.router_lifetime at hok ⊢
  rw [hplace]
  obtain ⟨at0, hp, hok⟩ := LinkLayerReceive.bind_eq_ok_iff hok
  rw [hp, Std.bind_ok]
  by_cases hsec : seconds = 0#u16
  · simp only [hsec, ↓reduceIte] at hok ⊢
    rw [hlen]
    obtain ⟨rl, hl, hok⟩ := LinkLayerReceive.bind_eq_ok_iff hok
    rw [hl, Std.bind_ok]
    by_cases hlt : at0 < rl
    · simp only [hlt, ↓reduceIte, array_as_mut_eq, bind_ok_pair] at hok ⊢
      rw [← hr]
      obtain ⟨sl1, hu, hok⟩ := LinkLayerReceive.bind_eq_ok_iff hok
      rw [hu, Std.bind_ok]
      obtain ⟨n1', hdr, hok⟩ := LinkLayerReceive.bind_eq_ok_iff hok
      obtain ⟨hdr2, hn1'_eq⟩ := drop_router_congr
        { s1.nd with routers := arrayMutBack s1.nd.routers sl1 }
        { s2.nd with routers := arrayMutBack s1.nd.routers sl1 } router hd hdr
      rw [hdr2, Std.bind_ok]
      simp only [lift, Std.bind_ok, ok.injEq] at hok ⊢
      rw [← hok]
      have hgen_eq : n1'.generation = s2.nd.generation := by rw [hn1'_eq]; exact hg
      have hrou_eq : n1'.routers = arrayMutBack s1.nd.routers sl1 := by rw [hn1'_eq]
      simp [hgen_eq, hrou_eq, hdue]
    · simp only [hlt, ↓reduceIte, ok.injEq] at hok ⊢
      subst hok; cases s2; simp [hr, hd, hg, hdue]
  · simp only [hsec, ↓reduceIte, lift, Std.bind_ok] at hok ⊢
    obtain ⟨lms, hm, hok⟩ := LinkLayerReceive.bind_eq_ok_iff hok
    rw [hm, Std.bind_ok]
    obtain ⟨unt, ha, hok⟩ := LinkLayerReceive.bind_eq_ok_iff hok
    rw [ha, Std.bind_ok, hlen]
    obtain ⟨rl, hl, hok⟩ := LinkLayerReceive.bind_eq_ok_iff hok
    rw [hl, Std.bind_ok]
    have hstep_tail : ∀ (n1' n2' : ArrayNd) (at1 : Usize),
        n1'.routers = n2'.routers → n1'.dests = n2'.dests → n1'.generation = n2'.generation →
        n2' = { s2.nd with routers := n2'.routers, dests := n2'.dests, generation := n2'.generation } →
        (do
          let (s, as_mut_back) ← Mem.coreconvertAsMutSelf_Routers6SliceRouter6Inst.as_mut n1'.routers
          let s1_ ← Slice.update s at1 ({ address := router, since := now, lifetime_ms := lms, «until» := unt } : nd.Router6)
          let t := as_mut_back s1_
          fictionet_layer_link.Link.schedule Mem { s1 with nd := { n1' with routers := t } } unt) = ok s1' →
        (do
          let (s, as_mut_back) ← Mem.coreconvertAsMutSelf_Routers6SliceRouter6Inst.as_mut n2'.routers
          let s1_ ← Slice.update s at1 ({ address := router, since := now, lifetime_ms := lms, «until» := unt } : nd.Router6)
          let t := as_mut_back s1_
          fictionet_layer_link.Link.schedule Mem { s2 with nd := { n2' with routers := t } } unt) =
        ok { s2 with nd := { s2.nd with routers := s1'.nd.routers, dests := s1'.nd.dests, generation := s1'.nd.generation }, due := s1'.due } := by
      intro n1' n2' at1 hr' hd' hg' hn2' htail
      simp only [array_as_mut_eq, bind_ok_pair] at htail ⊢
      rw [← hr']
      obtain ⟨sl1, hu, htail⟩ := LinkLayerReceive.bind_eq_ok_iff htail
      rw [hu, Std.bind_ok]
      unfold fictionet_layer_link.Link.schedule at htail ⊢
      simp only [← hdue] at htail ⊢
      by_cases hlt_d : unt < s1.due
      · simp only [hlt_d, ↓reduceIte, ok.injEq] at htail ⊢
        rw [← htail, hn2']; simp [hd', hg']
      · simp only [hlt_d, ↓reduceIte, ok.injEq] at htail ⊢
        rw [← htail, hn2']; simp [hd', hg', hdue]
    by_cases heq_at : at0 = rl
    · simp only [heq_at, ↓reduceIte, hvic] at hok ⊢
      obtain ⟨at2, hv, hok⟩ := LinkLayerReceive.bind_eq_ok_iff hok
      rw [hv, Std.bind_ok]
      by_cases heq_vic : at2 = rl
      · simp only [heq_vic, ↓reduceIte, ok.injEq] at hok ⊢
        subst hok; cases s2; simp [hr, hd, hg, hdue]
      · simp only [heq_vic, ↓reduceIte, array_as_ref_eq, Std.bind_ok] at hok ⊢
        rw [← hr]
        obtain ⟨r, hi, hok⟩ := LinkLayerReceive.bind_eq_ok_iff hok
        rw [hi, Std.bind_ok]
        by_cases hrz : r.address != 0#u128
        · simp only [hrz, ↓reduceIte] at hok ⊢
          obtain ⟨n1', hdr, hok⟩ := LinkLayerReceive.bind_eq_ok_iff hok
          obtain ⟨hdr2, hn1'_eq⟩ := drop_router_congr s1.nd s2.nd r.address hd hdr
          rw [hdr2, Std.bind_ok]
          have hr1 : n1'.routers = s2.nd.routers := by rw [hn1'_eq]; exact hr
          have hg1 : n1'.generation = s2.nd.generation := by rw [hn1'_eq]; exact hg
          exact hstep_tail { n1' with generation := core.num.U64.wrapping_add n1'.generation 1#u64 }
            { s2.nd with dests := n1'.dests, generation := core.num.U64.wrapping_add s2.nd.generation 1#u64 }
            at2 hr1 rfl (by simp [hg1]) rfl hok
        · simp only [hrz, Bool.false_eq_true, ↓reduceIte, Std.bind_ok] at hok ⊢
          exact hstep_tail { s1.nd with generation := core.num.U64.wrapping_add s1.nd.generation 1#u64 }
            { s2.nd with generation := core.num.U64.wrapping_add s2.nd.generation 1#u64 }
            at2 hr hd (by simp [hg]) rfl hok
    · simp only [heq_at, ↓reduceIte] at hok ⊢
      exact hstep_tail s1.nd s2.nd at0 hr hd hg rfl hok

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
  obtain ⟨s1, es1, q1, happ_ok, hs1_eq, hs1_noact, hrun1, hkind1, htail1, _, inv1⟩ :=
    deps.apply6_spec inv_m0 (fun h => hm0.mpr (Or.inr h)) env.source after nd.NO_ACTIONS .No
      (fun _ => ⟨hsrc_nz, hsrc_nm⟩) (fun _ _ _ => hsrc_nlb)
      (by simp [LinkEffect.no_actions_eq]) (by simp [LinkEffect.no_actions_eq]) hafter_existing (fun _ _ _ => rfl)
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
  -- Step 3: Parameters upward report if `hop` or `mtu` changed
  let nd_vars : ArrayNd :=
    { s1.nd with
      base_reachable_ms := base_new, reachable_ms := reach_new, retrans_ms := retrans_new,
      cur_hop_limit := hop_new, link_mtu := mtu_new, random := seed_new }
  let s1_vars : ArrayLink := { s1 with nd := nd_vars }
  have hparams_changed_iff :
      ((hop_new != s1.nd.cur_hop_limit) || (mtu_new != s1.nd.link_mtu)) = true ↔
        vars'.parameters ≠ q.nd.vars.parameters := by
    rw [inv.vars_eq]
    simp only [vars', _root_.Link.Nd.Host.Variables.parameters, Bool.or_eq_true, bne_iff_ne, ne_eq,
      StackBoundary.LinkParameters.mk.injEq, not_and_or, hs1_hop, hs1_mtu]
    constructor
    · rintro (h | h)
      · exact Or.inr (fun e => h (UScalar.eq_of_val_eq e))
      · exact Or.inl (fun e => h (UScalar.eq_of_val_eq e))
    · rintro (h | h)
      · exact Or.inr (fun e => h (congrArg UScalar.val e))
      · exact Or.inl (fun e => h (congrArg UScalar.val e))
  have hs2_exists :
      ∃ s2 : ArrayLink,
        LinkEffect.RaReport Mem s1 nd_vars s2 ∧
        s2 = { s1_vars with owed_up := s2.owed_up, owed_up_len := s2.owed_up_len } ∧
        s2.owed_up_len.val ≤ 32 ∧
        (ringElems s2.owed_up.val s2.owed_up_start.val s2.owed_up_len.val 32).map readOwedUp =
          _root_.Link.Calls.pushOwedUp c.maxOwedUp q1.nd.owedUp
            (if vars'.parameters = q.nd.vars.parameters then [] else [.parameters vars'.parameters]) := by
    by_cases hpc : ((hop_new != s1.nd.cur_hop_limit) || (mtu_new != s1.nd.link_mtu)) = true
    · have hne_p : vars'.parameters ≠ q.nd.vars.parameters := hparams_changed_iff.mp hpc
      simp only [↓reduceIte, hne_p]
      have upperHeadBound : s1_vars.owed_up_start.val < 32 := inv1.owed_up_start_lt
      have upperLengthBound : s1_vars.owed_up_len.val ≤ 32 := inv1.owed_up_len_le
      obtain ⟨_, s2, owe_up_any_post⟩ :=
        deps.owe_up_any_spec s1_vars (OwedUp.Parameters { link_mtu := mtu_new, cur_hop_limit := hop_new }) upperHeadBound upperLengthBound
          (Nat.le_trans (by change s1.upward_notices.val ≤ 16; rw [hs1_eq]; exact inv.upward_notices_le) (by decide))
      have howe_ok := owe_up_any_post.run
      have hlen2 := owe_up_any_post.len_le
      have hs2_eq := owe_up_any_post.frame
      have hring2 := owe_up_any_post.ring
      refine ⟨s2, .report hpc (by unfold discovery.Link.parameters; rfl) howe_ok, hs2_eq, hlen2, ?_⟩
      · rw [hring2, inv.maxOwedUp_eq]
        have hprev : (ringElems s1_vars.owed_up.val s1_vars.owed_up_start.val s1_vars.owed_up_len.val 32).map readOwedUp = q1.nd.owedUp :=
          inv1.owed_up_eq.symm
        have hup_eq : s1_vars.upward_notices = s.upward_notices := by
          change s1.upward_notices = s.upward_notices; rw [hs1_eq]
        rw [hprev, hup_eq]; rfl
    · have heq_p : vars'.parameters = q.nd.vars.parameters := by
        by_contra hne; exact hpc (hparams_changed_iff.mpr hne)
      simp only [↓reduceIte, heq_p, _root_.Link.Calls.pushOwedUp, List.append_nil]
      refine ⟨s1_vars, .quiet (Bool.eq_false_iff.mpr hpc), rfl, inv1.owed_up_len_le, ?_⟩
      simp only [s1_vars, ite_self]
      exact inv1.owed_up_eq.symm
  obtain ⟨s2, hs2_run, hs2_eq, hs2_up_le, hs2_up_ring⟩ := hs2_exists
  -- Step 4: `router_lifetime` via `deps.router_lifetime_spec` on `inv1` + `router_lifetime_congr`
  obtain ⟨s1_rl, fullOmit, hrl1_ok, hs1_rl_eq, hfull_iff, inv1_rl⟩ :=
    deps.router_lifetime_spec inv1 env.source lifetime hsrc_nz hlive1
  let q1_rl : _root_.Link.Calls.State :=
    if fullOmit then q1
    else if lifetime = 0#u16 then
      { q1 with nd := { q1.nd with
          routers := fun x => if x = ip6Of env.source then none else q1.nd.routers x
          dest := if (q1.nd.routers (ip6Of env.source)).isSome then q1.nd.dest.dropRouter (ip6Of env.source) else q1.nd.dest } }
    else
      { q1 with nd := { q1.nd with
          routers := fun x => if x = ip6Of env.source then some (s1.now.val + 1000 * lifetime.val) else q1.nd.routers x } }
  have hs2_congr_eqs : s1.nd.routers = s2.nd.routers ∧ s1.nd.dests = s2.nd.dests ∧
      s1.nd.generation = s2.nd.generation ∧ s1.due = s2.due := by
    rw [hs2_eq]; exact ⟨rfl, rfl, rfl, rfl⟩
  let s3 : ArrayLink :=
    { s2 with
      nd := { s2.nd with routers := s1_rl.nd.routers, dests := s1_rl.nd.dests, generation := s1_rl.nd.generation }
      due := s1_rl.due }
  have hrl2_ok : discovery.Link.router_lifetime Mem s2 s2.now env.source lifetime = ok s3 := by
    have hnow2 : s2.now = s1.now := by rw [hs2_eq]
    rw [hnow2]
    exact router_lifetime_congr s1 s2 s1.now env.source lifetime
      hs2_congr_eqs.1 hs2_congr_eqs.2.1 hs2_congr_eqs.2.2.1 hs2_congr_eqs.2.2.2 hrl1_ok hs1_rl_eq
  -- Step 5: Construct `Step.nd` and lift `es1`
  let q_app0 : _root_.Link.Calls.State :=
    { q with nd :=
        (({ q with nd := { q.nd with missedDeadline := m0 } }).nd.observe s.now.val (ip6Of env.source)
          (after.map readEntry) declined) }
  have hrun1' : Machines.Rfc.Runs (fun x => x = q_app0) (_root_.Link.Calls.Step c) es1 q1 := by
    exact observationRun
  have hq1_rd : q1.nd.routers = q.nd.routers ∧ q1.nd.dest = q.nd.dest ∧ q1.nd.vars = q.nd.vars ∧
      q1.nd.ras = q.nd.ras ∧ q1.nd.retransChangedAt = q.nd.retransChangedAt := by
    have haux : ∀ {qa qb : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev},
        Machines.Rfc.Runs (fun x => x = qa) (_root_.Link.Calls.Step c) es qb →
        (∀ e ∈ es,
          (∃ cl a, a ≠ ip6Of env.source ∧ e = .evict s.now.val cl a) ∨
          (∃ act, e = .nsUnsendable s.now.val (ip6Of env.source) act) ∨
          (∃ sol mac, e = .retargetNa sol mac)) →
        qb.nd.routers = qa.nd.routers ∧ qb.nd.dest = qa.nd.dest ∧ qb.nd.vars = qa.nd.vars ∧
        qb.nd.ras = qa.nd.ras ∧ qb.nd.retransChangedAt = qa.nd.retransChangedAt := by
      intro qa qb es hr hk
      induction hr with
      | nil h => subst h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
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
  have hfull_q : fullOmit = true ↔
      q.nd.routers (ip6Of env.source) = none ∧ 0 < lifetime.val ∧
      _root_.Link.Calls.routersFull c q.nd s.now.val := by
    simpa [hq1_rd.1, hs1_now, _root_.Link.Calls.routersFull] using hfull_iff
  let dl_ra := _root_.Link.Nd.Host.routerUpdate s.now.val lifetime.val (q.nd.routers (ip6Of env.source))
  let routers_ra : _root_.Link.Nd.Ip6 → Option Nat :=
    if fullOmit then q.nd.routers else fun x => if x = ip6Of env.source then dl_ra else q.nd.routers x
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
  let owedUp_ra : List _root_.Link.Calls.Up :=
    _root_.Link.Calls.pushOwedUp c.maxOwedUp q1.nd.owedUp
      (if vars'.parameters = q.nd.vars.parameters then [] else [.parameters vars'.parameters])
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
  have hno_evict_owedUp : ∀ {qa qb : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev},
      Machines.Rfc.Runs (fun x => x = qa) (_root_.Link.Calls.Step c) es qb →
      (∀ e ∈ es,
        (∃ act, e = .nsUnsendable s.now.val (ip6Of env.source) act) ∨
        (∃ sol mac, e = .retargetNa sol mac)) →
      qb.nd.owedUp = qa.nd.owedUp := by
    intro qa qb es hr hk
    induction hr with
    | nil h => subst h; rfl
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
    (.accept (LinkNdValidate.bodyView rd.header) os) false declined
  have hnd_and_lift :
      ∃ es_pre m1_ra,
        (q1.nd.missedDeadline = true → m1_ra = true) ∧
        (q1.nd.Overdue c s.now.val → q1.nd.missedDeadline = true ∨ OverdueAnycastNa q1.nd s.now.val) ∧
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es_pre
          { q1 with nd := { q1.nd with
            vars := vars', routers := routers_ra, dest := dest_ra,
            ras := ras_ra, retransChangedAt := rca_ra, owedUp := owedUp_ra, missedDeadline := m1_ra } } ∧
        es_pre.flatMap (_root_.Link.Calls.rfc c).below = [.frame b] ∧
        es_pre.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
        es_pre.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
        es_pre.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
        (∀ e ∈ es_pre, (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
        (∀ e ∈ es_pre, IsRecvCleanEv s.now.val e) := by
    have hno_ev_branch : (∀ e ∈ es1,
          (∃ act, e = .nsUnsendable s.now.val (ip6Of env.source) act) ∨
          (∃ sol mac, e = .retargetNa sol mac)) →
        ∃ es_pre m1_ra,
          (q1.nd.missedDeadline = true → m1_ra = true) ∧
          (q1.nd.Overdue c s.now.val → q1.nd.missedDeadline = true ∨ OverdueAnycastNa q1.nd s.now.val) ∧
          Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es_pre
            { q1 with nd := { q1.nd with
              vars := vars', routers := routers_ra, dest := dest_ra,
              ras := ras_ra, retransChangedAt := rca_ra, owedUp := owedUp_ra, missedDeadline := m1_ra } } ∧
          es_pre.flatMap (_root_.Link.Calls.rfc c).below = [.frame b] ∧
          es_pre.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
          es_pre.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
          es_pre.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
          (∀ e ∈ es_pre, (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
          (∀ e ∈ es_pre, IsRecvCleanEv s.now.val e) := by
      intro hnoev
      have hq1_up : q1.nd.owedUp = q.nd.owedUp := by
        cases declined <;> simpa [q_app0, _root_.Link.Calls.NdState.observe,
          _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry] using
          hno_evict_owedUp hrun1' hnoev
      let n_nd : _root_.Link.Calls.NdState :=
        { q.nd.observe s.now.val (ip6Of env.source) (after.map readEntry) declined with
          vars := vars', routers := routers_ra, dest := dest_ra,
          ras := ras_ra, retransChangedAt := rca_ra, owedUp := owedUp_ra }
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
            exact ⟨hnot, by simp only [n_nd, hip_src, hra_eq, dl_ra, routers_ra, dest_ra, ras_ra, rca_ra, owedUp_ra, hq1_up, hfo, Bool.false_eq_true, ↓reduceIte]⟩
          · left
            obtain ⟨hnone, hpos, hrf⟩ := hfull_q.mp hfo
            refine ⟨hip_src ▸ hnone, hpos, hrf, ?_⟩
            simp only [n_nd, hip_src, hra_eq, routers_ra, dest_ra, ras_ra, rca_ra, owedUp_ra, hq1_up, hfo, ↓reduceIte]
        · cases declined <;> simp [n_nd, _root_.Link.Calls.NdState.observe,
          _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry]
        · simp only [hrd_hdr, LinkNdValidate.bodyView, q_nd, hqat]
          cases declined <;> simp [n_nd, _root_.Link.Calls.NdState.observe,
            _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, hm0_or]
      obtain ⟨m1_ra, hm1_ra, hov1_ra, hrun1_lift⟩ :=
        lift_runs_ra_fields vars' routers_ra dest_ra ras_ra rca_ra owedUp_ra m0 (hmd_app0 ▸ id) hov_app0' hrun1'
          (fun e he => by
            rcases hnoev e he with ⟨act, rfl⟩ | ⟨sol, mac, rfl⟩
            · exact Or.inl ⟨ip6Of env.source, act, rfl⟩
            · exact Or.inr ⟨sol, mac, rfl⟩)
      have hq_nd : { q_app0 with nd := { q_app0.nd with
          vars := vars', routers := routers_ra, dest := dest_ra, ras := ras_ra,
          retransChangedAt := rca_ra, owedUp := owedUp_ra, missedDeadline := m0 } } = q_nd := by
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
        have hq1_up_mid : q1.nd.owedUp = q_mid.nd.owedUp := hno_evict_owedUp hrun_rest hrest_noev
        obtain ⟨q_ev, hstep_ev0, hqev_arp, _, _, _, hqev_own, hqev_routers, hqev_dest, hqev_vars,
          _, hqev_ras, hqev_rca, hqev_dis, hqev_cache_src, hqev_up, hqev_md, hcomm⟩ :=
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
              · rw [hq] at hov; exact hov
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
                injection hacc with hbm _; exact hbm.symm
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
            vars := vars', routers := routers_ra, dest := dest_ra,
            ras := ras_ra, retransChangedAt := rca_ra, owedUp := owedUp_ra }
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
              exact ⟨hnot, by simp only [n_nd_ev, hip_src, hqev_cache_src, hra_eq, hqev_routers, hqev_dest, hqev_ras,
                hqev_rca, hqev_vars, hqev_up, ← hq1_up_mid, dl_ra, routers_ra, dest_ra, ras_ra, rca_ra, owedUp_ra,
                hfo, Bool.false_eq_true, ↓reduceIte]⟩
            · left
              obtain ⟨hnone, hpos, hrf⟩ := hfull_q.mp hfo
              refine ⟨by rw [hqev_routers, hip_src]; exact hnone, hpos, hrf_ev.mpr hrf, ?_⟩
              simp only [n_nd_ev, hip_src, hqev_cache_src, hra_eq, hqev_routers, hqev_dest, hqev_ras,
                hqev_rca, hqev_vars, hqev_up, ← hq1_up_mid, routers_ra, dest_ra, ras_ra, rca_ra, owedUp_ra,
                hfo, ↓reduceIte]
          · simp [n_nd_ev, hqev_dis, inv.ipv6_enabled, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry]
          · have hm_or_ev : (q_ev.nd.missedDeadline || m_nd) = m_nd := by
              rw [hqev_md]; cases hm0v : m0 with | false => simp | true => simp [hm0_to_mnd hm0v]
            simp only [hrd_hdr, LinkNdValidate.bodyView, q_nd_ev, hqev_at]
            simp [n_nd_ev, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, hm_or_ev]
        have hqnd_eq_mid : q_nd_ev =
            { q_mid with nd := { q_mid.nd with
              vars := vars', routers := routers_ra, dest := dest_ra,
              ras := ras_ra, retransChangedAt := rca_ra, owedUp := owedUp_ra, missedDeadline := m_nd } } :=
          hcomm vars' routers_ra dest_ra ras_ra rca_ra owedUp_ra m_nd
        obtain ⟨m1_ra, hm1_ra, hov1_ra, hrun_rest_lift⟩ :=
          lift_runs_ra_fields vars' routers_ra dest_ra ras_ra rca_ra owedUp_ra m_nd hqmid_md_to_mnd hov_mid hrun_rest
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
  obtain ⟨es_pre, m1_ra, hm1_ra, -, hrun_pre, hpre_bel, hpre_ab, hpre_up, hpre_dn, hpre_tm, hpre_cl⟩ :=
    hnd_and_lift
  have hq1_rl_eq : q1_rl = { q1 with nd := { q1.nd with routers := routers_ra, dest := dest_ra } } := by
    cases hfo : fullOmit
    · by_cases h0 : lifetime = 0#u16
      · subst h0
        have hdl : dl_ra = none := by
          simp only [dl_ra, _root_.Link.Nd.Host.routerUpdate, show (0#u16).val = 0 from rfl, ↓reduceIte]
          cases q.nd.routers (ip6Of env.source) <;> rfl
        simp only [q1_rl, hfo, Bool.false_eq_true, ↓reduceIte, routers_ra, dest_ra, hdl, hq1_rd.1, hq1_rd.2.1,
          decide_true, Bool.and_true]
      · have h0v : lifetime.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq h)
        have hdl : dl_ra = some (s.now.val + 1000 * lifetime.val) := by
          simp only [dl_ra, _root_.Link.Nd.Host.routerUpdate, h0v, ↓reduceIte]
          cases q.nd.routers (ip6Of env.source) <;> rfl
        simp only [q1_rl, hfo, Bool.false_eq_true, h0, ↓reduceIte, routers_ra, dest_ra, hdl, hq1_rd.1, hq1_rd.2.1, hs1_now,
          reduceCtorEq, decide_false, Bool.and_false]
    · simp only [q1_rl, hfo, ↓reduceIte, routers_ra, dest_ra, ← hq1_rd.1, ← hq1_rd.2.1]
  have hm_rl_mono : q1_rl.nd.missedDeadline = true → m1_ra = true := by
    rw [hq1_rl_eq]; exact hm1_ra
  let q_final : _root_.Link.Calls.State :=
    { q1_rl with nd := { q1_rl.nd with
      vars := vars', ras := ras_ra, retransChangedAt := rca_ra, owedUp := owedUp_ra, missedDeadline := m1_ra } }
  have hrun_total : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es_pre q_final := by
    simpa [q_final, hq1_rl_eq] using hrun_pre
  -- Step 6: `solicit_at` update + optional `refresh_deadlines` + `next_due`
  let s4 : ArrayLink :=
    if lifetime != 0#u16 then { s3 with nd := { s3.nd with solicit_at := core.num.U64.MAX } } else s3
  have hs4_fields : RouterRefreshFields s4 s1_rl s2 s4 base_new reach_new retrans_new hop_new mtu_new seed_new ∧
      s4.due = s1_rl.due ∧ s4.nd.own = s1_rl.nd.own ∧ s4.nd.cache = s1_rl.nd.cache := by
    by_cases h0 : (lifetime != 0#u16) = true <;>
      simp only [s4, h0, ↓reduceIte, Bool.false_eq_true] <;>
      dsimp only [s3] <;> rw [hs2_eq] <;> dsimp only [s1_vars, nd_vars] <;>
      rw [hs1_rl_eq] <;> exact ⟨by constructor <;> first | rfl | frame_same, rfl, rfl, rfl⟩
  obtain ⟨hs4_f, hs4_due, hs4_own, hs4_cache⟩ := hs4_fields
  have hbc4 : s4.ipv4_broadcasts = s1_rl.ipv4_broadcasts := by
    have h3 : s3.ipv4_broadcasts = s1_rl.ipv4_broadcasts := by
      dsimp only [s3]; rw [hs2_eq]; dsimp only [s1_vars, nd_vars]
      rw [hs1_rl_eq]
    by_cases h0 : (lifetime != 0#u16) = true <;> simp only [s4, h0, ↓reduceIte, Bool.false_eq_true] <;> exact h3
  have hbcl4 : s4.broadcasts_len = s1_rl.broadcasts_len := by
    have h3 : s3.broadcasts_len = s1_rl.broadcasts_len := by
      dsimp only [s3]; rw [hs2_eq]; dsimp only [s1_vars, nd_vars]
      rw [hs1_rl_eq]
    by_cases h0 : (lifetime != 0#u16) = true <;> simp only [s4, h0, ↓reduceIte, Bool.false_eq_true] <;> exact h3
  have hs4_sol : s4.nd.solicit_at = if lifetime != 0#u16 then core.num.U64.MAX else s1_rl.nd.solicit_at := by
    have hs3_sol : s3.nd.solicit_at = s1_rl.nd.solicit_at := by
      rw [hs1_rl_eq]; simp only [s3]; rw [hs2_eq]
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
      intro sf hsf_eq hown_ref hcache_ref hdue_sf hcool
      have hsf_f : RouterRefreshFields sf s1_rl s2 s4 base_new reach_new retrans_new hop_new mtu_new seed_new := by
        rw [hsf_eq]
        exact {
          keeps := by frame_same using hs4_f.keeps
          owed_up := hs4_f.owed_up
          owed_up_len := hs4_f.owed_up_len
          nd_base_reachable_ms := hs4_f.nd_base_reachable_ms
          nd_reachable_ms := hs4_f.nd_reachable_ms
          nd_retrans_ms := hs4_f.nd_retrans_ms
          nd_cur_hop_limit := hs4_f.nd_cur_hop_limit
          nd_link_mtu := hs4_f.nd_link_mtu
          nd_solicit_at := rfl
          nd_random := hs4_f.nd_random }
      have hown_get : ∀ j < 4, ∀ o', sf.nd.own.val[j]? = some o' →
          ∃ o, s1_rl.nd.own.val[j]? = some o ∧ o' = { o with deadline := o'.deadline } ∧
            (j < s1_rl.nd.own_len.val ∧ o.state = .Tentative →
              o'.deadline.val = dadDeadlineVal o retrans_new) ∧
            (¬ (j < s1_rl.nd.own_len.val ∧ o.state = .Tentative) → o' = o) := by
        intro j hj o' ho'
        have hlen4 : s4.nd.own.val.length = 4 := s4.nd.own.property
        let o := s4.nd.own.val[j]'(by omega)
        have ho : s4.nd.own.val[j]? = some o := List.getElem?_eq_getElem (by omega)
        obtain ⟨o'', ho'', heq1, h1, h2⟩ := hown_ref j hj o ho
        rw [ho'] at ho''; cases ho''
        rw [hs4_own] at ho
        rw [hs4_f.keeps.nd_own_len] at h1 h2
        exact ⟨o, ho, heq1, h1, h2⟩
      have hcache_get : ∀ j < 8, ∀ n', sf.nd.cache.val[j]? = some n' →
          ∃ n, s1_rl.nd.cache.val[j]? = some n ∧ n' = { n with deadline := n'.deadline } ∧
            (n.address ≠ 0#u128 ∧ n.failed = false → n'.deadline.val = cacheDeadline sf.nd n') ∧
            (n.address = 0#u128 ∨ n.failed = true → n' = n) := by
        intro j hj n' hn'
        have hlen8 : s4.nd.cache.val.length = 8 := s4.nd.cache.property
        let n := s4.nd.cache.val[j]'(by omega)
        have hn : s4.nd.cache.val[j]? = some n := List.getElem?_eq_getElem (by omega)
        obtain ⟨n'', hn'', heq1, h1, h2⟩ := hcache_ref j hj n hn
        rw [hn'] at hn''; cases hn''
        rw [hs4_cache] at hn
        exact ⟨n, hn, heq1, h1, h2⟩
      have hown_len_eq : sf.nd.own_len = s1_rl.nd.own_len := hsf_f.keeps.nd_own_len
      have hown_addr_map : (sf.nd.own.val.take sf.nd.own_len.val).map nd.Own.address =
          (s1_rl.nd.own.val.take s1_rl.nd.own_len.val).map nd.Own.address := by
        apply List.ext_getElem
        · simp [hown_len_eq, sf.nd.own.property, s1_rl.nd.own.property]
        · intro i h1 h2
          simp only [List.getElem_map, List.getElem_take]
          have hi4 : i < 4 := by
            have := inv1_rl.own_len_le
            simp only [List.length_map, List.length_take, sf.nd.own.property, hown_len_eq] at h1; omega
          have ho' := List.getElem?_eq_getElem (by rw [sf.nd.own.property]; exact hi4)
          obtain ⟨o, ho, heq, -, -⟩ := hown_get i hi4 _ ho'
          have ho_g := List.getElem?_eq_getElem (by rw [s1_rl.nd.own.property]; exact hi4)
          rw [ho] at ho_g; cases ho_g
          rw [heq]
      have hown_fm : (sf.nd.own.val.take sf.nd.own_len.val).filterMap ((fun o =>
            match o.state with
            | .Tentative => some ⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, 0⟩, none, none⟩
            | .Assigned => some ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩
            | .Duplicate => none) : nd.Own → Option _root_.Link.Nd.Host.OwnAddress) =
          (s1_rl.nd.own.val.take s1_rl.nd.own_len.val).filterMap ((fun o =>
            match o.state with
            | .Tentative => some ⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, 0⟩, none, none⟩
            | .Assigned => some ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩
            | .Duplicate => none) : nd.Own → Option _root_.Link.Nd.Host.OwnAddress) := by
        have hlen_t : (sf.nd.own.val.take sf.nd.own_len.val).length =
            (s1_rl.nd.own.val.take s1_rl.nd.own_len.val).length := by
          simp [hown_len_eq, sf.nd.own.property, s1_rl.nd.own.property]
        have hgen : ∀ (l1 l2 : List nd.Own), l1.length = l2.length →
            (∀ i (h1 : i < l1.length) (h2 : i < l2.length),
              (l1[i]'h1).address = (l2[i]'h2).address ∧
              (l1[i]'h1).anycast = (l2[i]'h2).anycast ∧
              (l1[i]'h1).state = (l2[i]'h2).state ∧
              (l1[i]'h1).dad = (l2[i]'h2).dad) →
            l1.filterMap ((fun o =>
              match o.state with
              | .Tentative => some ⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, 0⟩, none, none⟩
              | .Assigned => some ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩
              | .Duplicate => none) : nd.Own → Option _root_.Link.Nd.Host.OwnAddress) =
            l2.filterMap ((fun o =>
              match o.state with
              | .Tentative => some ⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, 0⟩, none, none⟩
              | .Assigned => some ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩
              | .Duplicate => none) : nd.Own → Option _root_.Link.Nd.Host.OwnAddress) := by
          intro l1
          induction l1 with
          | nil => intro l2 hl _; cases l2 <;> [rfl; simp at hl]
          | cons a1 t1 ih =>
            intro l2 hl hall
            cases l2 with
            | nil => simp at hl
            | cons a2 t2 =>
              have h0 := hall 0 (by simp) (by simp)
              simp only [List.getElem_cons_zero] at h0
              have htl := ih t2 (by simpa using hl) (fun i h1 h2 => by
                have h := hall (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
                simpa only [List.getElem_cons_succ] using h)
              simp only [List.filterMap_cons, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, htl]
        apply hgen _ _ hlen_t
        intro i h1 h2
        have hi4 : i < 4 := by
          have := inv1_rl.own_len_le
          simp only [List.length_take, sf.nd.own.property, hown_len_eq] at h1; omega
        have ho' := List.getElem?_eq_getElem (by rw [sf.nd.own.property]; exact hi4)
        obtain ⟨o, ho, heq, -, -⟩ := hown_get i hi4 _ ho'
        have ho_g := List.getElem?_eq_getElem (by rw [s1_rl.nd.own.property]; exact hi4)
        rw [ho] at ho_g; cases ho_g
        simp only [List.getElem_take]; rw [heq]; exact ⟨rfl, rfl, rfl, rfl⟩
      have hcache_equiv : ∀ (f1 : nd.Neighbour6 → Bool), (∀ n d, f1 { n with deadline := d } = f1 n) →
          sf.nd.cache.val.countP f1 = s1_rl.nd.cache.val.countP f1 := by
        intro f1 hinv_d
        have hgen : ∀ (l1 l2 : List nd.Neighbour6), l1.length = l2.length →
            (∀ i (h1 : i < l1.length) (h2 : i < l2.length), f1 (l1[i]'h1) = f1 (l2[i]'h2)) →
            l1.countP f1 = l2.countP f1 := by
          intro l1
          induction l1 with
          | nil => intro l2 hl _; cases l2 <;> [rfl; simp at hl]
          | cons a1 t1 ih =>
            intro l2 hl hall
            cases l2 with
            | nil => simp at hl
            | cons a2 t2 =>
              have h0 := hall 0 (by simp) (by simp)
              simp only [List.getElem_cons_zero] at h0
              have htl := ih t2 (by simpa using hl) (fun i h1 h2 => by
                have h := hall (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
                simpa only [List.getElem_cons_succ] using h)
              simp only [List.countP_cons, h0, htl]
        apply hgen _ _ (by rw [sf.nd.cache.property, s1_rl.nd.cache.property])
        intro i h1 h2
        have hi8 : i < 8 := by rw [sf.nd.cache.property] at h1; exact h1
        have hn' := List.getElem?_eq_getElem h1
        obtain ⟨n, hn, heq, -, -⟩ := hcache_get i hi8 _ hn'
        have hn_g := List.getElem?_eq_getElem h2
        rw [hn] at hn_g; cases hn_g
        rw [heq, hinv_d]
      have hcache_find : ∀ a : _root_.Link.Nd.Ip6,
          (sf.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a))).bind (fun n => if n.failed then none else some (readEntry n.entry)) =
          (s1_rl.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a))).bind (fun n => if n.failed then none else some (readEntry n.entry)) := by
        intro a
        have hgen : ∀ (l1 l2 : List nd.Neighbour6), l1.length = l2.length →
            (∀ i (h1 : i < l1.length) (h2 : i < l2.length),
              (l1[i]'h1).address = (l2[i]'h2).address ∧ (l1[i]'h1).entry = (l2[i]'h2).entry ∧
                (l1[i]'h1).failed = (l2[i]'h2).failed) →
            (l1.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a))).bind (fun n => if n.failed then none else some (readEntry n.entry)) =
            (l2.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a))).bind (fun n => if n.failed then none else some (readEntry n.entry)) := by
          intro l1
          induction l1 with
          | nil => intro l2 hl _; cases l2 <;> [rfl; simp at hl]
          | cons a1 t1 ih =>
            intro l2 hl hall
            cases l2 with
            | nil => simp at hl
            | cons a2 t2 =>
              have h0 := hall 0 (by simp) (by simp)
              simp only [List.getElem_cons_zero] at h0
              simp only [List.find?_cons, h0.1]
              split
              · simp only [Option.bind_some, h0.2.1, h0.2.2]
              · exact ih t2 (by simpa using hl) (fun i h1 h2 => by
                  have h := hall (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
                  simpa only [List.getElem_cons_succ] using h)
        apply hgen _ _ (by rw [sf.nd.cache.property, s1_rl.nd.cache.property])
        intro i h1 h2
        have hi8 : i < 8 := by rw [sf.nd.cache.property] at h1; exact h1
        have hn' := List.getElem?_eq_getElem h1
        obtain ⟨n, hn, heq, -, -⟩ := hcache_get i hi8 _ hn'
        have hn_g := List.getElem?_eq_getElem h2
        rw [hn] at hn_g; cases hn_g
        rw [heq]; exact ⟨rfl, rfl, rfl⟩
      have hcache_owedNs :
          (sf.nd.cache.val.filterMap fun n =>
            if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)) =
          (s1_rl.nd.cache.val.filterMap fun n =>
            if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)) := by
        have hgen : ∀ (l1 l2 : List nd.Neighbour6), l1.length = l2.length →
            (∀ i (h1 : i < l1.length) (h2 : i < l2.length),
              (l1[i]'h1).address = (l2[i]'h2).address ∧ (l1[i]'h1).want_ns = (l2[i]'h2).want_ns) →
            (l1.filterMap fun n =>
              if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)) =
            (l2.filterMap fun n =>
              if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)) := by
          intro l1
          induction l1 with
          | nil => intro l2 hl _; cases l2 <;> [rfl; simp at hl]
          | cons a1 t1 ih =>
            intro l2 hl hall
            cases l2 with
            | nil => simp at hl
            | cons a2 t2 =>
              have h0 := hall 0 (by simp) (by simp)
              simp only [List.getElem_cons_zero] at h0
              have htl := ih t2 (by simpa using hl) (fun i h1 h2 => by
                have h := hall (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
                simpa only [List.getElem_cons_succ] using h)
              simp only [List.filterMap_cons, h0.1, h0.2, htl]
        apply hgen _ _ (by rw [sf.nd.cache.property, s1_rl.nd.cache.property])
        intro i h1 h2
        have hi8 : i < 8 := by rw [sf.nd.cache.property] at h1; exact h1
        have hn' := List.getElem?_eq_getElem h1
        obtain ⟨n, hn, heq, -, -⟩ := hcache_get i hi8 _ hn'
        have hn_g := List.getElem?_eq_getElem h2
        rw [hn] at hn_g; cases hn_g
        rw [heq]; exact ⟨rfl, rfl⟩
      have hnow_eq : sf.now = s.now := hsf_f.keeps.now.trans (by rw [hs1_rl_eq]; exact hs1_now)
      refine
        (LinkStateFrame.inv_frame inv1_rl [.medium, .ipv4Broadcasts, .owed, .owedStart, .owedLen, .owedUp, .owedUpStart, .owedUpLen, .due, .ndOwn, .ndOwnLen, .ndCache, .ndRouters, .ndBaseReachableMs, .ndReachableMs, .ndRetransMs, .ndCurHopLimit, .ndLinkMtu, .ndSolicitations, .ndSolicitAt, .ndRandom, .ndGeneration, .ndDests, .ndEnabled, .ndEnabledAt, .ndRsDelay, .ndLastRs, .ndNsUnheld, .ndDestNext] [.ndCache, .ndOwn, .ndRouters, .ndVars, .ndRas, .ndEnabled, .ndOwedUp, .ndRetransChangedAt, .ndMissedDeadline]
          (by frame_same using hsf_f.keeps)
          (by frame_same [hq1_rl_eq, hq1_rd.2.2.2.1])
          (by
            state_frame_rest
            case random =>
              rw [hsf_f.nd_random]; exact hseed_ok
            case medium =>
              exact hsf_f.keeps.medium.trans inv1_rl.medium
            case stationBroadcasts =>
              rw [hsf_eq]; show ArpBroadcastsAgree s4 c.station; unfold ArpBroadcastsAgree; rw [hbc4, hbcl4]
              exact inv1_rl.station_broadcasts
            case owedStartLt =>
              rw [hsf_f.keeps.owed_start]; exact inv1_rl.owed_start_lt
            case owedLenLe =>
              rw [hsf_f.keeps.owed_len]; exact inv1_rl.owed_len_le
            case deferredNowFresh =>
              exact deferredNowFresh_of_sublist inv1_rl.deferred_now_fresh hsf_f.keeps.now
                hsf_f.keeps.last_deferral hsf_f.keeps.prior_deferral
                (fun o ho => by rwa [hsf_f.keeps.owed, hsf_f.keeps.owed_start, hsf_f.keeps.owed_len] at ho)
            case owedArpRel =>
              rw [hsf_f.keeps.address, hsf_f.keeps.owed, hsf_f.keeps.owed_start, hsf_f.keeps.owed_len]
              exact inv1_rl.owed_arp_rel
            case owedNdRel =>
              obtain ⟨dr, lv, hperm, hdrop, hlive_nd⟩ := inv1_rl.owed_nd_rel
              refine ⟨dr, lv, hperm, ?_, ?_⟩
              · intro x hx
                rcases hdrop x hx with hmd | hright
                · exact Or.inl (hm_rl_mono hmd)
                · exact Or.inr (by rw [hsf_f.keeps.now]; exact hright)
              · rw [hsf_f.keeps.address, hsf_f.keeps.owed, hsf_f.keeps.owed_start, hsf_f.keeps.owed_len]
                exact hlive_nd.imp fun _ _ h => by simpa [NdNaRel, _root_.Link.Calls.NdState.assigned] using h
            case owedUpStartLt =>
              rw [hsf_f.keeps.owed_up_start]; exact inv1_rl.owed_up_start_lt
            case owedUpLenLe =>
              rw [hsf_f.owed_up_len]; exact hs2_up_le
            case owedUpEq =>
              have hst_eq : sf.owed_up_start = s2.owed_up_start := by
                rw [hsf_f.keeps.owed_up_start, hs1_rl_eq]; simp only; rw [hs2_eq]
              rw [hsf_f.owed_up, hsf_f.owed_up_len, hst_eq]
              exact hs2_up_ring.symm
            case ownLenLe =>
              rw [hown_len_eq]; exact inv1_rl.own_len_le
            case ownNonzero =>
              intro i hi o' ho'
              rw [hown_len_eq] at hi
              have hi4 : i < 4 := by have := inv1_rl.own_len_le; omega
              obtain ⟨o, ho, heq, -, -⟩ := hown_get i hi4 o' ho'
              rw [heq]; exact inv1_rl.own_nonzero i hi o ho
            case ownNodup =>
              rw [hown_addr_map]; exact inv1_rl.own_nodup
            case ownEq =>
              exact inv1_rl.own_eq.trans hown_fm.symm
            case dupsMem =>
              intro a
              rw [inv1_rl.dups_mem a]
              have hlen_t : (sf.nd.own.val.take sf.nd.own_len.val).length =
                  (s1_rl.nd.own.val.take s1_rl.nd.own_len.val).length := by
                simp [hown_len_eq, sf.nd.own.property, s1_rl.nd.own.property]
              constructor
              · rintro ⟨o, hom, hst, ha⟩
                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hom
                have hi4 : i < 4 := by
                  have := inv1_rl.own_len_le
                  simp only [List.length_take, s1_rl.nd.own.property] at hi; omega
                have ho_g : s1_rl.nd.own.val[i]? = some ((s1_rl.nd.own.val.take s1_rl.nd.own_len.val)[i]'hi) := by
                  rw [List.getElem_take, List.getElem?_eq_getElem (by rw [s1_rl.nd.own.property]; exact hi4)]
                have hi' : i < (sf.nd.own.val.take sf.nd.own_len.val).length := by omega
                let o' := (sf.nd.own.val.take sf.nd.own_len.val)[i]'hi'
                have ho'_g : sf.nd.own.val[i]? = some o' := by
                  simp only [o', List.getElem_take]
                  exact List.getElem?_eq_getElem (by rw [sf.nd.own.property]; exact hi4)
                obtain ⟨o0, ho0, heq, -, -⟩ := hown_get i hi4 o' ho'_g
                rw [ho_g] at ho0; cases ho0
                exact ⟨o', List.getElem_mem hi', by rw [heq]; exact hst, by rw [heq]; exact ha⟩
              · rintro ⟨o', hom', hst', ha'⟩
                obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hom'
                have hi4 : i < 4 := by
                  have := inv1_rl.own_len_le
                  simp only [List.length_take, sf.nd.own.property, hown_len_eq] at hi'; omega
                have ho'_g : sf.nd.own.val[i]? = some ((sf.nd.own.val.take sf.nd.own_len.val)[i]'hi') := by
                  rw [List.getElem_take, List.getElem?_eq_getElem (by rw [sf.nd.own.property]; exact hi4)]
                obtain ⟨o, ho, heq, -, -⟩ := hown_get i hi4 _ ho'_g
                have hi : i < (s1_rl.nd.own.val.take s1_rl.nd.own_len.val).length := by omega
                have ho_m : o ∈ s1_rl.nd.own.val.take s1_rl.nd.own_len.val := by
                  have hteq : (s1_rl.nd.own.val.take s1_rl.nd.own_len.val)[i]'hi = o := by
                    rw [List.getElem_take]
                    exact Option.some.inj (by rw [← ho, List.getElem?_eq_getElem (by rw [s1_rl.nd.own.property]; exact hi4)])
                  rw [← hteq]; exact List.getElem_mem hi
                exact ⟨o, ho_m, by rw [heq] at hst'; exact hst', by rw [heq] at ha'; exact ha'⟩
            case ownDadInv =>
              exact (own_inv_after_refresh inv1_rl retrans_new hown_len_eq
                  hsf_f.keeps.now hsf_f.nd_retrans_ms rfl rfl rfl
                  hown_get).1
            case ownRefusedInv =>
              exact (own_inv_after_refresh inv1_rl retrans_new hown_len_eq
                  hsf_f.keeps.now hsf_f.nd_retrans_ms rfl rfl rfl
                  hown_get).2
            case ownNonceInv =>
              intro i hi o' ho' htent'
              rw [hown_len_eq] at hi
              have hi4 : i < 4 := by have := inv1_rl.own_len_le; omega
              obtain ⟨o, ho, heq, -, -⟩ := hown_get i hi4 o' ho'
              rw [heq] at htent' ⊢
              exact inv1_rl.own_nonce_inv i hi o ho htent'
            case activeCountLt =>
              unfold activeCount
              rw [hcache_equiv _ (fun _ _ => rfl)]
              exact inv1_rl.active_count_le
            case cacheNodup =>
              intro i j hi hj hij n1' n2' hn1' hn2' h1nz h2nz
              obtain ⟨n1, hn1, heq1, -, -⟩ := hcache_get i hi n1' hn1'
              obtain ⟨n2, hn2, heq2, -, -⟩ := hcache_get j hj n2' hn2'
              rw [heq1] at h1nz ⊢; rw [heq2] at h2nz ⊢
              exact inv1_rl.cache_nodup i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
            case cacheNonmcast =>
              intro n' hn' hnz
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn'
              have hj8 : j < 8 := by rw [sf.nd.cache.property] at hj; exact hj
              obtain ⟨n, hn, heq, -, -⟩ := hcache_get j hj8 _ (List.getElem?_eq_getElem hj)
              rw [heq] at hnz ⊢
              exact inv1_rl.cache_nonmcast n (List.mem_of_getElem? hn) hnz
            case cacheEq =>
              intro a; rw [hcache_find a]; exact inv1_rl.cache_eq a
            case cacheFields =>
              intro n' hn' hnz
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn'
              have hj8 : j < 8 := by rw [sf.nd.cache.property] at hj; exact hj
              obtain ⟨n, hn, heq, hdl, -⟩ := hcache_get j hj8 _ (List.getElem?_eq_getElem hj)
              have hnz0 : n.address ≠ 0#u128 := by rw [heq] at hnz; exact hnz
              have hcf := inv1_rl.cache_fields n (List.mem_of_getElem? hn) hnz0
              rw [hsf_f.keeps.now]
              refine { since_eq := ?_, since_le := ?_, sent_eq := ?_, sent_le := ?_, unicast_resolved := ?_,
                       multicast_incomplete := ?_, want_ns_sent := ?_, not_loopback := ?_, spaced_le := ?_,
                       deadline_eq := fun hnf => hdl ⟨hnz0, by rw [heq] at hnf; exact hnf⟩ } <;> rw [heq]
              exacts [hcf.since_eq, hcf.since_le, hcf.sent_eq, hcf.sent_le, hcf.unicast_resolved,
                hcf.multicast_incomplete, hcf.want_ns_sent, hcf.not_loopback, hcf.spaced_le]
            case cacheFailed =>
              intro n' hn' hnz hfl
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn'
              have hj8 : j < 8 := by rw [sf.nd.cache.property] at hj; exact hj
              obtain ⟨n, hn, heq, -, hsame⟩ := hcache_get j hj8 _ (List.getElem?_eq_getElem hj)
              have hfl0 : n.failed = true := by rw [heq] at hfl; exact hfl
              rw [hsame (Or.inr hfl0)] at hnz ⊢
              exact inv1_rl.cache_failed n (List.mem_of_getElem? hn) hnz hfl0
            case ndCooldown =>
              exact hcool
            case owedNsPerm =>
              rw [hcache_owedNs]; exact inv1_rl.owedNs_perm
            case nsTimesBound =>
              intro a t ht
              rcases inv1_rl.nsTimes_bound a t ht with ⟨n, hn, hnz, ha, l, hl, hle⟩ | h2
              · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
                have hj8 : j < 8 := by rw [s1_rl.nd.cache.property] at hj; exact hj
                have hlt' : j < sf.nd.cache.val.length := by rw [sf.nd.cache.property]; exact hj8
                obtain ⟨n0, hn0, heq, -, -⟩ := hcache_get j hj8 _ (List.getElem?_eq_getElem hlt')
                have hge := List.getElem?_eq_getElem hj
                rw [hn0] at hge; cases hge
                exact Or.inl ⟨sf.nd.cache.val[j]'hlt', List.getElem_mem hlt',
                  by rw [heq]; exact hnz, by rw [heq]; exact ha, l, by rw [heq]; exact hl, hle⟩
              · rw [hsf_f.keeps.nd_ns_unheld]
                refine Or.inr ⟨fun n' hn' hnz' => ?_, h2.2⟩
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn'
                have hj8 : j < 8 := by rw [sf.nd.cache.property] at hj; exact hj
                obtain ⟨n, hn, heq, -, -⟩ := hcache_get j hj8 _ (List.getElem?_eq_getElem hj)
                rw [heq] at hnz' ⊢
                exact h2.1 n (List.mem_of_getElem? hn) hnz'
            case nsUnheldLe =>
              rw [hsf_f.keeps.now,
                hsf_f.keeps.nd_ns_unheld]
              exact inv1_rl.ns_unheld_le
            case cacheSpacedLeSince =>
              intro n' hn' hnz l hl
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn'
              have hj8 : j < 8 := by rw [sf.nd.cache.property] at hj; exact hj
              obtain ⟨n, hn, heq, -, -⟩ := hcache_get j hj8 _ (List.getElem?_eq_getElem hj)
              rw [heq] at hnz hl ⊢
              exact inv1_rl.cache_spaced_le_since n (List.mem_of_getElem? hn) hnz l hl
            case retransChangedAtLe =>
              rw [hnow_eq]
              simp only [q_final, rca_ra]
              split
              · exact le_refl _
              · exact inv.retransChangedAt_le
            case routersNodup =>
              rw [hsf_f.keeps.nd_routers]; exact inv1_rl.routers_nodup
            case routersEq =>
              rw [hsf_f.keeps.nd_routers]; exact inv1_rl.routers_eq
            case routersFields =>
              rw [hsf_f.keeps.nd_routers, hsf_f.keeps.now]
              exact inv1_rl.routers_fields
            case destsNodup =>
              rw [hsf_f.keeps.nd_dests]; exact inv1_rl.dests_nodup
            case destsNonmcast =>
              rw [hsf_f.keeps.nd_dests]; exact inv1_rl.dests_nonmcast
            case destNextLt =>
              rw [hsf_f.keeps.nd_dest_next]; exact inv1_rl.dest_next_lt
            case destsEq =>
              rw [hsf_f.keeps.nd_dests]; exact inv1_rl.dests_eq
            case varsEq =>
              simp only [q_final, vars']
              rw [hsf_f.nd_base_reachable_ms,
                hsf_f.nd_reachable_ms,
                hsf_f.nd_retrans_ms,
                hsf_f.nd_cur_hop_limit,
                hsf_f.nd_link_mtu]
            case mtuBounds =>
              rw [hsf_f.nd_link_mtu, hsf_f.keeps.device_mtu, hs1_rl_eq, hs1_eq]; exact hmtu_bounds'
            case retransBounds =>
              rw [hsf_f.nd_retrans_ms]; exact hretrans_bounds'
            case reachableBounds =>
              rw [hsf_f.nd_base_reachable_ms,
                hsf_f.nd_reachable_ms]
              exact ⟨hreach_pos, hbase_le, hreach_rok⟩
            case enabledEq =>
              rw [hsf_f.keeps.nd_enabled,
                hsf_f.keeps.nd_enabled_at]
              exact inv1_rl.enabled_eq
            case enabledInv =>
              rw [hsf_f.keeps.now,
                hsf_f.keeps.nd_solicitations,
                hsf_f.keeps.nd_enabled,
                hsf_f.keeps.nd_enabled_at,
                hsf_f.keeps.nd_rs_delay]
              exact inv1_rl.enabled_inv
            case rsLen =>
              rw [hsf_f.keeps.nd_solicitations, hnow_eq]
              refine ⟨inv1_rl.rs_len.1, inv1_rl.rs_len.2.1, ?_⟩
              intro a ha
              simp only [q_final, ras_ra] at ha
              split at ha
              · exact inv.rs_len.2.2 a ha
              · rcases List.mem_append.mp ha with h1 | h2
                · exact inv.rs_len.2.2 a h1
                · simp only [List.mem_singleton] at h2; omega
            case rsLast =>
              rw [hsf_f.keeps.now,
                hsf_f.keeps.nd_solicitations,
                hsf_f.keeps.nd_last_rs]
              exact inv1_rl.rs_last
            case rsSolicitAt =>
              intro hne
              rw [hsf_f.nd_solicit_at, hs4_sol] at hne
              by_cases h0 : lifetime = 0#u16
              · subst h0
                simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hne
                have hras_eq : q_final.nd.ras = q1_rl.nd.ras := by
                  have h1 : q1_rl.nd.ras = q1.nd.ras := by rw [hq1_rl_eq]
                  rw [h1, hq1_rd.2.2.2.1]
                  simp only [q_final, ras_ra, show (0#u16).val = 0 from rfl, ↓reduceIte]
                rw [hras_eq,
                  hsf_f.keeps.nd_enabled,
                  hsf_f.keeps.nd_enabled_at,
                  hsf_f.keeps.nd_rs_delay]
                exact inv1_rl.rs_solicit_at hne
              · exfalso
                have ht : (lifetime != 0#u16) = true := bne_iff_ne.mpr h0
                simp [ht] at hne
            case dueBoundFld =>
              exact hdue_sf))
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
  have hnow_s2 : s.now = s2.now := by rw [hs2_eq]; exact hs1_now.symm
  exact (LinkEffect.router_advertised_effect Mem s s.now env rd s_fin).mpr (.advertised
    { header := hrd_hdr, entry := hbefore_ok, learn := hra_ok, apply6 := happ_ok,
      reachable := LinkEffect.clamp_ms_eq _ _,
      draw := hreach_run, retrans := hretrans_run, report := hs2_run,
      lifetime := by rw [hnow_s2]; exact hrl2_ok, deadlines := hs_fin_run })

end LinkLayerNdRecv
