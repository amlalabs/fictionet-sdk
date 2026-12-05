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

/-! # Link layer Neighbor Discovery receive path

This file: `router_advertised_spec`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link LinkLayerState
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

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
    (hup_len : s.owed_up_len.val ≤ 32)
    (hlive : ∀ r ∈ s.nd.routers.val, r.address ≠ 0#u128 → s.now.val < r.since.val + r.lifetime_ms.val)
    (hcarries : _root_.Link.Calls.CarriesNd b f ip icmp)
    (hrecog : c.station.recog.Recognizes f.dst)
    (hident : _root_.Link.Nd.Host.Identifies q.nd.own (fun _ => false) ip.dst)
    (hnlb : _root_.Link.Nd.isLoopback ip.src = false)
    (hnmc : _root_.Link.Nd.isMulticast ip.src = false)
    (hip_src : ip.src = ip6Of env.source)
    (hrd_hdr : rd.header = .RouterAdvertisement hop managed other lifetime reachable_time retrans_timer)
    (hrec : _root_.Link.Nd.Receives (q.nd.rx s.now.val) ip icmp
      (.accept (LinkNdValidate.bodyView rd.header) os))
    (hslla : rd.slla.map macOf = _root_.Link.Calls.slla os)
    (hmtu : ∀ cur : Nat,
      (_root_.Link.Calls.mtus os).foldl (fun m x => if 1280 ≤ x ∧ x ≤ 1500 then x else m) cur =
        if rd.mtu = 0#u32 then cur else rd.mtu.val) :
    ∃ s' es q', RouterAdvertisedSpecPost c s q b env rd s' es q' := by
  have hrec' : _root_.Link.Nd.Receives (q.nd.rx s.now.val) ip icmp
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
  obtain ⟨s1, es1, q1, happ_ok, hs1_eq, hs1_noact, hrun1, hkind1, inv1⟩ :=
    deps.apply6_spec inv_m0 (fun h => hm0.mpr (Or.inr h)) env.source after nd.NO_ACTIONS .No
      (fun _ => ⟨hsrc_nz, hsrc_nm⟩) (fun _ _ _ => hsrc_nlb)
      (by simp [nd.NO_ACTIONS]) (by simp [nd.NO_ACTIONS]) hafter_existing (fun _ _ _ => rfl)
  obtain ⟨hs1_routers, hs1_dests, hs1_gen, hs1_up, hs1_up_len, -, -⟩ := hs1_noact rfl
  have hs1_f : s1.now = s.now ∧ s1.nd.cur_hop_limit = s.nd.cur_hop_limit ∧
      s1.nd.base_reachable_ms = s.nd.base_reachable_ms ∧ s1.nd.reachable_ms = s.nd.reachable_ms ∧
      s1.nd.retrans_ms = s.nd.retrans_ms ∧ s1.nd.link_mtu = s.nd.link_mtu ∧
      s1.nd.own = s.nd.own ∧ s1.nd.own_len = s.nd.own_len ∧
      s1.nd.solicit_at = s.nd.solicit_at ∧ s1.nd.solicitations = s.nd.solicitations ∧
      s1.nd.enabled = s.nd.enabled ∧ s1.nd.enabled_at = s.nd.enabled_at ∧
      s1.nd.rs_delay = s.nd.rs_delay ∧ s1.nd.last_rs = s.nd.last_rs ∧
      s1.nd.dad_transmits = s.nd.dad_transmits ∧ s1.nd.loopback = s.nd.loopback ∧
      s1.nd.dest_next = s.nd.dest_next := by
    rw [hs1_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hlive1 : ∀ r ∈ s1.nd.routers.val, r.address ≠ 0#u128 → s1.now.val < r.since.val + r.lifetime_ms.val := by
    rw [hs1_routers, hs1_f.1]; exact hlive
  -- Step 2: Variable updates & `sample_reachable`
  have fromU64U32_val : ∀ x : U32, (core.convert.num.FromU64U32.from x).val = x.val := by
    intro x
    simp only [core.convert.num.FromU64U32.from, UScalar.val, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by have := x.hBounds; simp [U32.numBits, UScalarTy.numBits] at this ⊢; omega)
  let hop_new : U8 := if hop != 0#u8 then hop else s1.nd.cur_hop_limit
  let reachable : U64 := core.convert.num.FromU64U32.from reachable_time
  have hreach_val : reachable.val = reachable_time.val := fromU64U32_val reachable_time
  have hreach_changed_spec :
      ∃ base_new reach_new seed_new,
        (if (reachable != 0#u64) && (reachable != s1.nd.base_reachable_ms) then do
          let (i15, n) ← nd.Nd.sample_reachable Mem
            { s1.nd with base_reachable_ms := reachable, cur_hop_limit := hop_new } reachable
          ok (n.own, n.own_len, n.cache, n.routers, n.base_reachable_ms, i15,
            n.retrans_ms, n.cur_hop_limit, n.link_mtu, n.dad_transmits,
            n.loopback, n.solicitations, n.solicit_at, n.seed, n.generation,
            n.dests, n.enabled, n.enabled_at, n.rs_delay, n.last_rs, n.ns_unheld,
            n.dest_next)
        else
          ok (s1.nd.own, s1.nd.own_len, s1.nd.cache, s1.nd.routers,
            s1.nd.base_reachable_ms, s1.nd.reachable_ms,
            s1.nd.retrans_ms, hop_new, s1.nd.link_mtu, s1.nd.dad_transmits,
            s1.nd.loopback, s1.nd.solicitations, s1.nd.solicit_at,
            s1.nd.seed, s1.nd.generation, s1.nd.dests, s1.nd.enabled,
            s1.nd.enabled_at, s1.nd.rs_delay, s1.nd.last_rs, s1.nd.ns_unheld,
            s1.nd.dest_next)) =
        ok (s1.nd.own, s1.nd.own_len, s1.nd.cache, s1.nd.routers,
          base_new, reach_new,
          s1.nd.retrans_ms, hop_new, s1.nd.link_mtu, s1.nd.dad_transmits,
          s1.nd.loopback, s1.nd.solicitations, s1.nd.solicit_at,
          seed_new, s1.nd.generation, s1.nd.dests, s1.nd.enabled,
          s1.nd.enabled_at, s1.nd.rs_delay, s1.nd.last_rs, s1.nd.ns_unheld,
          s1.nd.dest_next) ∧
        base_new.val = (if reachable_time.val = 0 then s.nd.base_reachable_ms.val else reachable_time.val) ∧
        0 < reach_new.val ∧ base_new.val ≤ U32.max ∧
        _root_.Link.Nd.Host.ReachableTimeOk base_new.val reach_new.val ∧
        (base_new.val = s.nd.base_reachable_ms.val → reach_new = s1.nd.reachable_ms) := by
    by_cases hrc : ((reachable != 0#u64) && (reachable != s1.nd.base_reachable_ms)) = true
    · simp only [hrc, ↓reduceIte]
      simp only [Bool.and_eq_true, bne_iff_ne] at hrc
      have hrt_le : reachable_time.val ≤ U32.max := by
        have := reachable_time.hBounds
        simp [U32.max, U32.rMax, U32.numBits, UScalar.max, UScalar.size, UScalarTy.numBits] at this ⊢
        omega
      obtain ⟨sam, sd', hsam_ok, hsam_ok_prop⟩ :=
        sample_from_spec s1.nd.seed reachable (by rw [hreach_val]; exact hrt_le)
      have hsr : nd.Nd.sample_reachable Mem
          { s1.nd with base_reachable_ms := reachable, cur_hop_limit := hop_new } reachable =
          ok (sam, { s1.nd with base_reachable_ms := reachable, cur_hop_limit := hop_new, seed := sd' }) := by
        unfold nd.Nd.sample_reachable
        rw [hsam_ok, Std.bind_ok]
        rfl
      rw [hsr, Std.bind_ok]
      have hrt_nz : reachable_time.val ≠ 0 := fun h => hrc.1 (UScalar.eq_of_val_eq (by rw [hreach_val, h]; rfl))
      have hsam_pos : 0 < sam.val := by
        unfold _root_.Link.Nd.Host.ReachableTimeOk at hsam_ok_prop
        omega
      refine ⟨reachable, sam, sd', rfl, by simp [hreach_val, hrt_nz], hsam_pos,
        by rw [hreach_val]; exact hrt_le, hsam_ok_prop, ?_⟩
      intro heq
      exfalso
      apply hrc.2
      exact UScalar.eq_of_val_eq (by rw [hs1_f.2.2.1]; exact heq)
    · simp only [hrc, ↓reduceIte]
      have hcase : reachable_time.val = 0 ∨ reachable_time.val = s.nd.base_reachable_ms.val := by
        by_contra h
        push Not at h
        apply hrc
        simp only [Bool.and_eq_true, bne_iff_ne]
        exact ⟨fun e => h.1 (by rw [← hreach_val, e]; rfl),
               fun e => h.2 (by rw [← hreach_val, e, hs1_f.2.2.1])⟩
      have hbase_eq : s1.nd.base_reachable_ms.val =
          (if reachable_time.val = 0 then s.nd.base_reachable_ms.val else reachable_time.val) := by
        rw [hs1_f.2.2.1]
        rcases hcase with h0 | heq
        · simp [h0]
        · simp [heq]
      refine ⟨s1.nd.base_reachable_ms, s1.nd.reachable_ms, s1.nd.seed, rfl, hbase_eq,
        by rw [hs1_f.2.2.2.1]; exact inv.reachable_bounds.1,
        by rw [hs1_f.2.2.1]; exact inv.reachable_bounds.2.1,
        by rw [hs1_f.2.2.1, hs1_f.2.2.2.1]; exact inv.reachable_bounds.2.2,
        fun _ => rfl⟩
  obtain ⟨base_new, reach_new, seed_new, hreach_eq, hbase_val, hreach_pos, hbase_le, hreach_rok, hreach_same⟩ :=
    hreach_changed_spec
  let retrans_new : U64 :=
    if retrans_timer != 0#u32 then core.convert.num.FromU64U32.from retrans_timer else s1.nd.retrans_ms
  have hretrans_val : retrans_new.val =
      (if retrans_timer.val = 0 then s.nd.retrans_ms.val else retrans_timer.val) := by
    by_cases h0 : retrans_timer = 0#u32
    · subst h0; simp [retrans_new, hs1_f.2.2.2.2.1]
    · have h0v : retrans_timer.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq h)
      simp only [retrans_new, bne_iff_ne, ne_eq, h0, not_false_eq_true, ↓reduceIte, h0v]
      exact fromU64U32_val retrans_timer
  have hretrans_bounds' : 0 < retrans_new.val ∧ retrans_new.val ≤ U32.max := by
    rw [hretrans_val]
    split
    · exact inv.retrans_bounds
    · rename_i hnz
      exact ⟨by omega, by
        have := retrans_timer.hBounds
        simp only [U32.max, U32.rMax, UScalar.max, UScalar.size, U32.numBits] at this ⊢
        omega⟩
  let mtu_new : U32 :=
    if (rd.mtu >= nd.MIN_LINK_MTU) && (rd.mtu <= nd.MAX_ETHERNET_MTU) then rd.mtu else s1.nd.link_mtu
  have hmtu_range : rd.mtu = 0#u32 ∨ (1280 ≤ rd.mtu.val ∧ rd.mtu.val ≤ 1500) := by
    have h0 := hmtu 0
    have hr := foldl_mtu_range (_root_.Link.Calls.mtus os) 0 (Or.inl rfl)
    rw [h0] at hr
    by_cases hz : rd.mtu = 0#u32
    · exact Or.inl hz
    · simp only [hz, ↓reduceIte] at hr
      rcases hr with h0v | hrg
      · exact absurd (UScalar.eq_of_val_eq h0v) hz
      · exact Or.inr hrg
  have hmtu_val : mtu_new.val =
      (_root_.Link.Calls.mtus os).foldl (fun m x => if 1280 ≤ x ∧ x ≤ 1500 then x else m) s.nd.link_mtu.val := by
    rw [hmtu s.nd.link_mtu.val]
    have hmin : (nd.MIN_LINK_MTU : U32).val = 1280 := by simp [nd.MIN_LINK_MTU]
    have hmax : (nd.MAX_ETHERNET_MTU : U32).val = 1500 := by simp [nd.MAX_ETHERNET_MTU]
    have h0v : (0#u32).val = 0 := rfl
    rcases hmtu_range with hz | ⟨hlo, hhi⟩
    · have hcond : ((0#u32 >= nd.MIN_LINK_MTU) && (0#u32 <= nd.MAX_ETHERNET_MTU)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, ge_iff_le]
        left; intro hle; have hle' : nd.MIN_LINK_MTU.val ≤ (0#u32).val := hle; omega
      simp only [mtu_new, hz, hcond, Bool.false_eq_true, ↓reduceIte, hs1_f.2.2.2.2.2.1]
    · have hnz : rd.mtu ≠ 0#u32 := fun e => by rw [e] at hlo; simp at hlo
      have hcond : ((rd.mtu >= nd.MIN_LINK_MTU) && (rd.mtu <= nd.MAX_ETHERNET_MTU)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
        exact ⟨show nd.MIN_LINK_MTU.val ≤ rd.mtu.val by omega,
               show rd.mtu.val ≤ nd.MAX_ETHERNET_MTU.val by omega⟩
      simp only [mtu_new, hnz, hcond, ↓reduceIte]
  have hmtu_bounds' : 1280 ≤ mtu_new.val ∧ mtu_new.val ≤ 1500 := by
    have hmin : (nd.MIN_LINK_MTU : U32).val = 1280 := by simp [nd.MIN_LINK_MTU]
    have hmax : (nd.MAX_ETHERNET_MTU : U32).val = 1500 := by simp [nd.MAX_ETHERNET_MTU]
    have h0v : (0#u32).val = 0 := rfl
    rcases hmtu_range with hz | ⟨hlo, hhi⟩
    · have hcond : ((rd.mtu >= nd.MIN_LINK_MTU) && (rd.mtu <= nd.MAX_ETHERNET_MTU)) = false := by
        rw [hz]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, ge_iff_le]
        left; intro hle; have hle' : nd.MIN_LINK_MTU.val ≤ (0#u32).val := hle; omega
      simp only [mtu_new, hcond, Bool.false_eq_true, ↓reduceIte, hs1_f.2.2.2.2.2.1]
      exact inv.mtu_bounds
    · have hcond : ((rd.mtu >= nd.MIN_LINK_MTU) && (rd.mtu <= nd.MAX_ETHERNET_MTU)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
        exact ⟨show nd.MIN_LINK_MTU.val ≤ rd.mtu.val by omega,
               show rd.mtu.val ≤ nd.MAX_ETHERNET_MTU.val by omega⟩
      simp only [mtu_new, hcond, ↓reduceIte]; exact ⟨hlo, hhi⟩
  have hhop_val : hop_new.val = (if hop.val = 0 then s.nd.cur_hop_limit.val else hop.val) := by
    by_cases h0 : hop = 0#u8
    · subst h0; simp [hop_new, hs1_f.2.1]
    · have h0v : hop.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq h)
      simp [hop_new, h0, h0v]
  let vars' : _root_.Link.Nd.Host.Variables :=
    ⟨mtu_new.val, hop_new.val, base_new.val, reach_new.val, retrans_new.val⟩
  have hvars'_eq : vars' = _root_.Link.Nd.Host.raVariables q.nd.vars
      ((if hop.val = 0 then none else some hop.val).getD 0)
      ((if reachable_time.val = 0 then none else some reachable_time.val).getD 0)
      ((if retrans_timer.val = 0 then none else some retrans_timer.val).getD 0)
      (_root_.Link.Calls.mtus os) _root_.Link.Nd.maxEthernetMtu reach_new.val := by
    have hh : (if hop.val = 0 then none else some hop.val).getD 0 = hop.val := by
      split <;> simp [*]
    have hr : (if reachable_time.val = 0 then none else some reachable_time.val).getD 0 = reachable_time.val := by
      split <;> simp [*]
    have hrt : (if retrans_timer.val = 0 then none else some retrans_timer.val).getD 0 = retrans_timer.val := by
      split <;> simp [*]
    rw [hh, hr, hrt, inv.vars_eq]
    unfold _root_.Link.Nd.Host.raVariables _root_.Link.Nd.minLinkMtu _root_.Link.Nd.maxEthernetMtu
    have hreach_field : reach_new.val =
        if (if reachable_time.val = 0 then s.nd.base_reachable_ms.val else reachable_time.val) =
            s.nd.base_reachable_ms.val then
          s.nd.reachable_ms.val
        else reach_new.val := by
      by_cases hbe : (if reachable_time.val = 0 then s.nd.base_reachable_ms.val else reachable_time.val) = s.nd.base_reachable_ms.val
      · simp only [hbe, ↓reduceIte]
        have := hreach_same (hbase_val.trans hbe)
        rw [this, hs1_f.2.2.2.1]
      · simp only [hbe, ↓reduceIte]
    simp only [vars', _root_.Link.Nd.Host.Variables.mk.injEq]
    exact ⟨hmtu_val, hhop_val, hbase_val, hreach_field, hretrans_val⟩
  -- Step 3: Parameters upward report if `hop` or `mtu` changed
  let nd_vars : ArrayNd :=
    { s1.nd with
      base_reachable_ms := base_new, reachable_ms := reach_new, retrans_ms := retrans_new,
      cur_hop_limit := hop_new, link_mtu := mtu_new, seed := seed_new }
  let s1_vars : ArrayLink := { s1 with nd := nd_vars }
  have hparams_changed_iff :
      ((hop_new != s1.nd.cur_hop_limit) || (mtu_new != s1.nd.link_mtu)) = true ↔
        vars'.parameters ≠ q.nd.vars.parameters := by
    rw [inv.vars_eq]
    simp only [vars', _root_.Link.Nd.Host.Variables.parameters, Bool.or_eq_true, bne_iff_ne, ne_eq,
      StackBoundary.LinkParameters.mk.injEq, not_and_or, hs1_f.2.1, hs1_f.2.2.2.2.2.1]
    constructor
    · rintro (h | h)
      · exact Or.inr (fun e => h (UScalar.eq_of_val_eq e))
      · exact Or.inl (fun e => h (UScalar.eq_of_val_eq e))
    · rintro (h | h)
      · exact Or.inr (fun e => h (congrArg UScalar.val e))
      · exact Or.inl (fun e => h (congrArg UScalar.val e))
  have hs2_exists :
      ∃ s2 : ArrayLink,
        (if (hop_new != s1.nd.cur_hop_limit) || (mtu_new != s1.nd.link_mtu) then do
          let lp ← discovery.Link.parameters Mem s1_vars
          let (_, self3) ← fictionet_layer_link.Link.owe_up Mem s1_vars (OwedUp.Parameters lp)
          ok self3
        else ok s1_vars) = ok s2 ∧
        s2 = { s1_vars with owed_up := s2.owed_up, owed_up_len := s2.owed_up_len } ∧
        s2.owed_up_len.val ≤ 32 ∧
        (ringElems s2.owed_up.val s2.owed_up_start.val s2.owed_up_len.val 32).map readOwedUp =
          _root_.Link.Calls.pushOwedUp c.maxOwedUp q.nd.owedUp
            (if vars'.parameters = q.nd.vars.parameters then [] else [.parameters vars'.parameters]) := by
    by_cases hpc : ((hop_new != s1.nd.cur_hop_limit) || (mtu_new != s1.nd.link_mtu)) = true
    · have hne_p : vars'.parameters ≠ q.nd.vars.parameters := hparams_changed_iff.mp hpc
      simp only [hpc, ↓reduceIte, hne_p]
      have upperHeadBound : s1_vars.owed_up_start.val < 32 := inv1.owed_up_start_lt
      have upperLengthBound : s1_vars.owed_up_len.val ≤ 32 := by simp [s1_vars, hs1_up_len]; exact hup_len
      obtain ⟨_, s2, owe_up_any_post⟩ :=
        deps.owe_up_any_spec s1_vars (OwedUp.Parameters { link_mtu := mtu_new, cur_hop_limit := hop_new }) upperHeadBound upperLengthBound
      have howe_ok := owe_up_any_post.run
      have hlen2 := owe_up_any_post.len_le
      have hs2_eq := owe_up_any_post.frame
      have hring2 := owe_up_any_post.ring
      refine ⟨s2, ?_, hs2_eq, hlen2, ?_⟩
      · unfold discovery.Link.parameters
        simp only [s1_vars, nd_vars, Std.bind_ok, howe_ok]
        rfl
      · rw [hring2, inv.maxOwedUp_eq]
        have hprev : (ringElems s1_vars.owed_up.val s1_vars.owed_up_start.val s1_vars.owed_up_len.val 32).map readOwedUp = q.nd.owedUp := by
          have hs1_st : s1.owed_up_start = s.owed_up_start := by rw [hs1_eq]
          simp only [s1_vars, hs1_up, hs1_up_len, hs1_st]
          exact inv.owed_up_eq.symm
        rw [hprev]; rfl
    · have heq_p : vars'.parameters = q.nd.vars.parameters := by
        by_contra hne; exact hpc (hparams_changed_iff.mpr hne)
      simp only [hpc, ↓reduceIte, heq_p, _root_.Link.Calls.pushOwedUp, List.append_nil]
      refine ⟨s1_vars, rfl, rfl, by simp [s1_vars, hs1_up_len]; exact hup_len, ?_⟩
      have hs1_st : s1.owed_up_start = s.owed_up_start := by rw [hs1_eq]
      simp only [s1_vars, hs1_up, hs1_up_len, hs1_st, ite_self]
      exact inv.owed_up_eq.symm
  obtain ⟨s2, hs2_ok, hs2_eq, hs2_up_le, hs2_up_ring⟩ := hs2_exists
  -- Step 4: `router_lifetime` via `deps.router_lifetime_spec` on `inv1` + `router_lifetime_congr`
  obtain ⟨s1_rl, es_rl, q1_rl, hrl1_ok, hs1_rl_eq, hrun_rl, hkind_rl, ⟨m_rl, hm_rl_mono, hq1_rl_eq⟩, inv1_rl⟩ :=
    deps.router_lifetime_spec inv1 env.source lifetime hsrc_nz hlive1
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
  -- Step 5: Construct `Step.nd` and lift both `es1` and `es_rl`
  let dl_ra := _root_.Link.Nd.Host.routerUpdate s.now.val lifetime.val (q.nd.routers (ip6Of env.source))
  let routers_ra : _root_.Link.Nd.Ip6 → Option Nat :=
    fun x => if x = ip6Of env.source then dl_ra else q.nd.routers x
  let dest_ra : _root_.Link.Nd.Host.DestinationCache :=
    if (q.nd.routers (ip6Of env.source)).isSome && dl_ra = none then
      q.nd.dest.dropRouter (ip6Of env.source)
    else q.nd.dest
  let ras_ra : List Nat := if lifetime.val = 0 then q.nd.ras else q.nd.ras ++ [s.now.val]
  let rca_ra : Nat :=
    if vars'.retransTimer ≠ q.nd.vars.retransTimer then
      s.now.val
    else q.nd.retransChangedAt
  let owedUp_ra : List _root_.Link.Calls.Up :=
    _root_.Link.Calls.pushOwedUp c.maxOwedUp q.nd.owedUp
      (if vars'.parameters = q.nd.vars.parameters then [] else [.parameters vars'.parameters])
  let n_nd : _root_.Link.Calls.NdState :=
    { q.nd.setObservedEntry s.now.val (ip6Of env.source) (after.map readEntry) false with
      vars := vars', routers := routers_ra, dest := dest_ra,
      ras := ras_ra, retransChangedAt := rca_ra, owedUp := owedUp_ra }
  have hm0_or : (q.nd.missedDeadline || m0) = m0 := by
    cases hqm : q.nd.missedDeadline
    · simp
    · simp [hm0_mono hqm]
  let q_nd : _root_.Link.Calls.State := { q with nd := { n_nd with missedDeadline := m0 } }
  have hstep_nd : _root_.Link.Calls.Step c q
      (.nd b f s.now.val ip icmp (.accept (LinkNdValidate.bodyView rd.header) os) false) q_nd := by
    refine LinkStep.nd_iff.mpr ⟨m0, { clock_le := by rw [inv.clock_eq], ethernet := inv.bareIp_false, carries := hcarries, recognized := hrecog, receives := ?_, missed := hm0, outcome := ⟨n_nd, ?_, ?_, ?_⟩ }⟩
    · simp only [inv.ipv6_enabled, hident, hnlb, hnmc, and_self, ↓reduceIte]; exact hrec
    · simp only [hrd_hdr, LinkNdValidate.bodyView, _root_.Link.Calls.Accepts]
      refine ⟨reach_new.val, vars', ?_, hvars'_eq, ?_⟩
      · have hbase_match : (if (if reachable_time.val = 0 then none else some reachable_time.val).getD 0 = 0
            then q.nd.vars.baseReachableTime
            else (if reachable_time.val = 0 then none else some reachable_time.val).getD 0) = base_new.val := by
          rw [inv.vars_eq, hbase_val]
          by_cases h0 : reachable_time.val = 0 <;> simp [h0]
        rw [hbase_match]; exact hreach_rok
      · simp only [n_nd, hip_src, hra_eq, dl_ra, routers_ra, dest_ra, ras_ra, rca_ra, owedUp_ra]
    · simp [n_nd, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry]
    · simp only [hrd_hdr, LinkNdValidate.bodyView, q_nd, hqat]
      simp [n_nd, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, hm0_or]
  -- Lift `es1` (from `apply6`) onto `q_nd`
  let q_app0 : _root_.Link.Calls.State :=
    { q with nd :=
        (({ q with nd := { q.nd with missedDeadline := m0 } }).nd.setObservedEntry s.now.val (ip6Of env.source)
          (after.map readEntry) false) }
  have hrun1' : Machines.Rfc.Runs (fun x => x = q_app0) (_root_.Link.Calls.Step c) es1 q1 := by
    simpa [q_app0, _root_.Link.Calls.NdState.act] using hrun1
  have hov_app0 : q_app0.nd.Overdue c s.now.val → q_app0.nd.missedDeadline = true ∨ OverdueAnycastNa q_app0.nd s.now.val := by
    intro hov
    have hov_q : (q.nd.setObservedEntry s.now.val (ip6Of env.source)
        (_root_.Link.Nd.Host.raLearn (_root_.Link.Calls.slla os) (q.nd.cache (ip6Of env.source))) false).Overdue c s.now.val := by
      simpa [q_app0, hra_eq, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, _root_.Link.Calls.NdState.Overdue,
        _root_.Link.Calls.NdState.test] using hov
    rcases overdue_after_raLearn_or_na inv hov_q with hq_ov | hna
    · exact Or.inl (hm0.mpr (Or.inr hq_ov))
    · exact Or.inr (by simpa [q_app0, hra_eq, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, OverdueAnycastNa] using hna)
  obtain ⟨m1_ra, hm1_ra, hov1_ra, hrun1_lift⟩ :=
    lift_runs_ra_fields vars' routers_ra dest_ra ras_ra rca_ra owedUp_ra m0 id hov_app0 hrun1'
      (fun e he => by
        rcases hkind1 e he with ⟨a, rfl⟩ | ⟨act, rfl⟩
        · exact Or.inl ⟨a, rfl⟩
        · exact Or.inr ⟨ip6Of env.source, act, rfl⟩)
  -- Check that `q1`'s `routers` & `dest` equal `q.nd.routers` & `q.nd.dest`
  have hq1_rd : q1.nd.routers = q.nd.routers ∧ q1.nd.dest = q.nd.dest ∧ q1.nd.vars = q.nd.vars ∧
      q1.nd.ras = q.nd.ras ∧ q1.nd.retransChangedAt = q.nd.retransChangedAt ∧ q1.nd.owedUp = q.nd.owedUp := by
    have haux : ∀ {qa qb : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev},
        Machines.Rfc.Runs (fun x => x = qa) (_root_.Link.Calls.Step c) es qb →
        (∀ e ∈ es, (∃ a, e = .collect s.now.val a) ∨ (∃ act, e = .nsUnsendable s.now.val (ip6Of env.source) act)) →
        qb.nd.routers = qa.nd.routers ∧ qb.nd.dest = qa.nd.dest ∧ qb.nd.vars = qa.nd.vars ∧
        qb.nd.ras = qa.nd.ras ∧ qb.nd.retransChangedAt = qa.nd.retransChangedAt ∧ qb.nd.owedUp = qa.nd.owedUp := by
      intro qa qb es hr hk
      induction hr with
      | nil h => subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      | snoc _ hst ih =>
        have hp := ih (fun e he => hk e (List.mem_append_left _ he))
        rcases hk _ (List.mem_append_right _ (List.mem_singleton_self _)) with ⟨a, rfl⟩ | ⟨act, rfl⟩
        · replace hst := LinkStep.collect_iff.mp hst; obtain ⟨_, _, hst⟩ := hst; have hq' := hst.next; subst hq'; exact hp
        · replace hst := LinkStep.nsUnsendable_iff.mp hst; obtain ⟨_, hst⟩ := hst; have hq' := hst.next; subst hq'; exact hp
    simpa [q_app0, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry] using haux hrun1' hkind1
  -- Show `q1_rl_pre` (starting state of `hrun_rl`) matches `q1` with `routers_ra`, `dest_ra`
  let q1_rl_pre : _root_.Link.Calls.State :=
    if lifetime = 0#u16 then
      { q1 with nd := { q1.nd with
          routers := fun x => if x = ip6Of env.source then none else q1.nd.routers x
          dest := if (q1.nd.routers (ip6Of env.source)).isSome then q1.nd.dest.dropRouter (ip6Of env.source) else q1.nd.dest } }
    else
      { q1 with nd := { q1.nd with
          routers := fun x => if x = ip6Of env.source then some (s1.now.val + 1000 * lifetime.val) else q1.nd.routers x } }
  have hq1_rl_pre_eq : q1_rl_pre = { q1 with nd := { q1.nd with routers := routers_ra, dest := dest_ra } } := by
    by_cases h0 : lifetime = 0#u16
    · subst h0
      have hdl : dl_ra = none := by
        simp only [dl_ra, _root_.Link.Nd.Host.routerUpdate, show (0#u16).val = 0 from rfl, ↓reduceIte]
        cases q.nd.routers (ip6Of env.source) <;> rfl
      simp only [q1_rl_pre, ↓reduceIte, routers_ra, dest_ra, hdl, hq1_rd.1, hq1_rd.2.1,
        decide_true, Bool.and_true]
    · have h0v : lifetime.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq h)
      have hdl : dl_ra = some (s.now.val + 1000 * lifetime.val) := by
        simp only [dl_ra, _root_.Link.Nd.Host.routerUpdate, h0v, ↓reduceIte]
        cases q.nd.routers (ip6Of env.source) <;> rfl
      simp only [q1_rl_pre, h0, ↓reduceIte, routers_ra, dest_ra, hdl, hq1_rd.1, hq1_rd.2.1, hs1_f.1,
        reduceCtorEq, decide_false, Bool.and_false, Bool.false_eq_true]
  have hov_rl_pre : q1_rl_pre.nd.Overdue c s.now.val →
      q1_rl_pre.nd.missedDeadline = true ∨ OverdueAnycastNa q1_rl_pre.nd s.now.val := by
    rw [hq1_rl_pre_eq]
    intro hov
    have hov1 : q1.nd.Overdue c s.now.val := _root_.Link.Calls.overdue_of_routers_update c q1.nd s.now.val routers_ra dest_ra
      (fun a dd h => by
        simp only [routers_ra] at h
        split at h
        · right
          revert h
          simp only [dl_ra, _root_.Link.Nd.Host.routerUpdate]
          cases q.nd.routers (ip6Of env.source) <;> dsimp only <;> split <;> intro h <;> cases h <;> omega
        · left; rw [hq1_rd.1]; exact h) hov
    exact hov1_ra hov1
  -- Lift `es_rl` onto `q1` with RA fields
  have hrun_rl_s : Machines.Rfc.Runs (fun x => x = q1_rl_pre) (_root_.Link.Calls.Step c) es_rl q1_rl := by
    simpa [q1_rl_pre, hs1_f.1] using hrun_rl
  obtain ⟨m2_ra, hm2_ra, hrun_rl_lift⟩ :=
    lift_runs_collectRouter_ra vars' ras_ra rca_ra owedUp_ra m1_ra
      (by rw [hq1_rl_pre_eq]; exact hm1_ra) hov_rl_pre hrun_rl_s
      (by simpa [hs1_f.1] using hkind_rl)
  have hrun_rl_lift' : Machines.Rfc.Runs
      (fun x => x = { q1 with nd := { q1.nd with
        vars := vars', routers := routers_ra, dest := dest_ra,
        ras := ras_ra, retransChangedAt := rca_ra, owedUp := owedUp_ra, missedDeadline := m1_ra } })
      (_root_.Link.Calls.Step c) es_rl
      { q1_rl with nd := { q1_rl.nd with
        vars := vars', ras := ras_ra, retransChangedAt := rca_ra, owedUp := owedUp_ra, missedDeadline := m2_ra } } := by
    simpa [hq1_rl_pre_eq] using hrun_rl_lift
  let q_final : _root_.Link.Calls.State :=
    { q1_rl with nd := { q1_rl.nd with
      vars := vars', ras := ras_ra, retransChangedAt := rca_ra, owedUp := owedUp_ra, missedDeadline := m2_ra } }
  -- Step 6: `solicit_at` update + optional `refresh_deadlines` + `next_due`
  let s4 : ArrayLink :=
    if lifetime != 0#u16 then { s3 with nd := { s3.nd with solicit_at := core.num.U64.MAX } } else s3
  have hs4_ok : (if lifetime != 0#u16 then ok { s3 with nd := { s3.nd with solicit_at := core.num.U64.MAX } } else ok s3) = ok s4 := by
    by_cases h0 : (lifetime != 0#u16) = true <;> simp [s4, h0]
  have hs4_fields : RouterRefreshFields s4 s1_rl s2 s4 base_new reach_new retrans_new hop_new mtu_new ∧
      s4.due = s1_rl.due ∧ s4.nd.own = s1_rl.nd.own ∧ s4.nd.cache = s1_rl.nd.cache := by
    by_cases h0 : (lifetime != 0#u16) = true <;>
      simp only [s4, h0, ↓reduceIte, Bool.false_eq_true] <;>
      dsimp only [s3] <;> rw [hs2_eq] <;> dsimp only [s1_vars, nd_vars] <;>
      rw [hs1_rl_eq] <;> exact ⟨by constructor <;> rfl, rfl, rfl, rfl⟩
  obtain ⟨hs4_f, hs4_due, hs4_own, hs4_cache⟩ := hs4_fields
  have hbc4 : s4.ipv4_broadcasts = s1_rl.ipv4_broadcasts := by
    have h3 : s3.ipv4_broadcasts = s1_rl.ipv4_broadcasts := by
      dsimp only [s3]; rw [hs2_eq]; dsimp only [s1_vars, nd_vars]
      rw [hs1_rl_eq]
    by_cases h0 : (lifetime != 0#u16) = true <;> simp only [s4, h0, ↓reduceIte, Bool.false_eq_true] <;> exact h3
  have hs4_sol : s4.nd.solicit_at = if lifetime != 0#u16 then core.num.U64.MAX else s1_rl.nd.solicit_at := by
    have hs3_sol : s3.nd.solicit_at = s1_rl.nd.solicit_at := by
      rw [hs1_rl_eq]; simp only [s3]; rw [hs2_eq]
    by_cases h0 : (lifetime != 0#u16) = true <;> simp [s4, h0, hs3_sol]
  have hcool4 : NdCooldownInv s4.nd.cache.val s4.now.val q_final.nd := by
    rw [hs4_f.now, hs4_cache]
    exact inv1_rl.nd_cooldown
  have hs_final_exists :
      ∃ s_fin : ArrayLink,
        (if ((reachable != 0#u64) && (reachable != s1.nd.base_reachable_ms)) || (retrans_timer != 0#u32) then do
          let self5 ← discovery.Link.refresh_deadlines Mem s4
          let i17 ← discovery.Link.next_due Mem self5
          ok { self5 with due := i17 }
        else ok s4) = ok s_fin ∧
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
      have hsf_f : RouterRefreshFields sf s1_rl s2 s4 base_new reach_new retrans_new hop_new mtu_new := by
        rw [hsf_eq]
        exact {
          medium := hs4_f.medium
          address := hs4_f.address
          addresses := hs4_f.addresses
          addresses_len := hs4_f.addresses_len
          neighbours := hs4_f.neighbours
          keep_ms := hs4_f.keep_ms
          owed := hs4_f.owed
          owed_start := hs4_f.owed_start
          owed_len := hs4_f.owed_len
          owed_up_start := hs4_f.owed_up_start
          owed_up := hs4_f.owed_up
          owed_up_len := hs4_f.owed_up_len
          now := hs4_f.now
          unheld_since := hs4_f.unheld_since
          arp_due := hs4_f.arp_due
          nd_own_len := hs4_f.nd_own_len
          nd_routers := hs4_f.nd_routers
          nd_base_reachable_ms := hs4_f.nd_base_reachable_ms
          nd_reachable_ms := hs4_f.nd_reachable_ms
          nd_retrans_ms := hs4_f.nd_retrans_ms
          nd_cur_hop_limit := hs4_f.nd_cur_hop_limit
          nd_link_mtu := hs4_f.nd_link_mtu
          nd_dad_transmits := hs4_f.nd_dad_transmits
          nd_loopback := hs4_f.nd_loopback
          nd_solicitations := hs4_f.nd_solicitations
          nd_solicit_at := rfl
          nd_dests := hs4_f.nd_dests
          nd_enabled := hs4_f.nd_enabled
          nd_enabled_at := hs4_f.nd_enabled_at
          nd_rs_delay := hs4_f.nd_rs_delay
          nd_last_rs := hs4_f.nd_last_rs
          nd_ns_unheld := hs4_f.nd_ns_unheld
          nd_dest_next := hs4_f.nd_dest_next }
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
        rw [hs4_f.nd_own_len] at h1 h2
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
      have hown_len_eq : sf.nd.own_len = s1_rl.nd.own_len := hsf_f.nd_own_len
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
            | .Tentative => some ⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, o.dad.received.val⟩, none, none⟩
            | .Assigned => some ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩
            | .Duplicate => none) : nd.Own → Option _root_.Link.Nd.Host.OwnAddress) =
          (s1_rl.nd.own.val.take s1_rl.nd.own_len.val).filterMap ((fun o =>
            match o.state with
            | .Tentative => some ⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, o.dad.received.val⟩, none, none⟩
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
              | .Tentative => some ⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, o.dad.received.val⟩, none, none⟩
              | .Assigned => some ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩
              | .Duplicate => none) : nd.Own → Option _root_.Link.Nd.Host.OwnAddress) =
            l2.filterMap ((fun o =>
              match o.state with
              | .Tentative => some ⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, o.dad.received.val⟩, none, none⟩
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
      have hnow_eq : sf.now = s.now := hsf_f.now.trans (by rw [hs1_rl_eq]; exact hs1_f.1)
      refine
        { medium := hsf_f.medium.trans inv1_rl.medium
          bareIp_false := inv1_rl.bareIp_false
          maxAddrs4_eq := inv1_rl.maxAddrs4_eq
          maxAddrs6_eq := inv1_rl.maxAddrs6_eq
          maxOwedUp_eq := inv1_rl.maxOwedUp_eq
          maxResolutionOwedUp_eq := inv1_rl.maxResolutionOwedUp_eq
          supportsLifetimes_eq := inv1_rl.supportsLifetimes_eq
          station_hrd := inv1_rl.station_hrd
          station_hw := by rw [hsf_f.address]; exact inv1_rl.station_hw
          station_mac := by rw [hsf_f.address]; exact inv1_rl.station_mac
          station_active := inv1_rl.station_active
          station_promisc := inv1_rl.station_promisc
          station_timeout := by rw [hsf_f.keep_ms]; exact inv1_rl.station_timeout
          keep_ms_eq := hsf_f.keep_ms.trans inv1_rl.keep_ms_eq
          transmits_eq := by rw [hsf_f.nd_dad_transmits]; exact inv1_rl.transmits_eq
          dad_one := hsf_f.nd_dad_transmits.trans inv1_rl.dad_one
          loopback_c := inv1_rl.loopback_c
          loopback_s := hsf_f.nd_loopback.trans inv1_rl.loopback_s
          timerSlack_eq := inv1_rl.timerSlack_eq
          clock_eq := by rw [hsf_f.now]; exact inv1_rl.clock_eq
          addrs4_len := by rw [hsf_f.addresses_len]; exact inv1_rl.addrs4_len
          addrs4_nodup := by rw [hsf_f.addresses, hsf_f.addresses_len]; exact inv1_rl.addrs4_nodup
          addrs4_eq := by rw [hsf_f.addresses, hsf_f.addresses_len]; exact inv1_rl.addrs4_eq
          nb_nodup := by rw [hsf_f.neighbours]; exact inv1_rl.nb_nodup
          nb_resolved_in_table := by
            rw [hsf_f.neighbours, hsf_f.keep_ms, hsf_f.now]
            exact inv1_rl.nb_resolved_in_table
          table_in_nb := by
            rw [hsf_f.neighbours, hsf_f.keep_ms, hsf_f.now,
              hsf_f.unheld_since]
            exact inv1_rl.table_in_nb
          table_pro := by rw [hsf_f.now]; exact inv1_rl.table_pro
          table_nodup := inv1_rl.table_nodup
          asked_bound := by rw [hsf_f.neighbours, hsf_f.now]; exact inv1_rl.asked_bound
          asked_spacing := inv1_rl.asked_spacing
          nb_asked_le := by rw [hsf_f.neighbours, hsf_f.now]; exact inv1_rl.nb_asked_le
          unheld_le := by
            rw [hsf_f.now, hsf_f.unheld_since]; exact inv1_rl.unheld_le
          arp_due_bound := by
            rw [hsf_f.addresses_len, hsf_f.neighbours, hsf_f.keep_ms,
              hsf_f.unheld_since, hsf_f.arp_due]
            exact inv1_rl.arp_due_bound
          nb_want_unicast := by rw [hsf_f.neighbours]; exact inv1_rl.nb_want_unicast
          station_broadcasts := by
            rw [hsf_eq]; show ArpBroadcastsAgree s4 c.station; unfold ArpBroadcastsAgree; rw [hbc4]
            exact inv1_rl.station_broadcasts
          nb_arp_unresolved_wanted := by rw [hsf_f.neighbours]; exact inv1_rl.nb_arp_unresolved_wanted
          nb_arp_attempts := by rw [hsf_f.neighbours]; exact inv1_rl.nb_arp_attempts
          nb_arp_waiting := by rw [hsf_f.neighbours, hsf_f.keep_ms, hsf_f.now]; exact inv1_rl.nb_arp_waiting
          nb_arp_cooldown := by rw [hsf_f.neighbours, hsf_f.now]; exact inv1_rl.nb_arp_cooldown
          owed_start_lt := by rw [hsf_f.owed_start]; exact inv1_rl.owed_start_lt
          owed_len_le := by rw [hsf_f.owed_len]; exact inv1_rl.owed_len_le
          owed_arp_rel := by
            rw [hsf_f.address, hsf_f.owed, hsf_f.owed_start, hsf_f.owed_len]
            exact inv1_rl.owed_arp_rel
          owed_nd_rel := by
            obtain ⟨dr, lv, hperm, hdrop, hlive_nd⟩ := inv1_rl.owed_nd_rel
            refine ⟨dr, lv, hperm, ?_, ?_⟩
            · intro x hx
              rcases hdrop x hx with hmd | hright
              · exact Or.inl (hm2_ra hmd)
              · exact Or.inr (by rw [hsf_f.now]; exact hright)
            · rw [hsf_f.address, hsf_f.owed, hsf_f.owed_start, hsf_f.owed_len]
              exact hlive_nd.imp fun _ _ h => by simpa [NdNaRel, _root_.Link.Calls.NdState.assigned] using h
          owed_up_start_lt := by rw [hsf_f.owed_up_start]; exact inv1_rl.owed_up_start_lt
          owed_up_len_le := by rw [hsf_f.owed_up_len]; exact hs2_up_le
          owed_up_eq := by
            have hst_eq : sf.owed_up_start = s2.owed_up_start := by
              rw [hsf_f.owed_up_start, hs1_rl_eq]; simp only [s3]; rw [hs2_eq]
            rw [hsf_f.owed_up, hsf_f.owed_up_len, hst_eq]
            exact hs2_up_ring.symm
          ipv6_enabled := inv1_rl.ipv6_enabled
          own_len_le := by rw [hown_len_eq]; exact inv1_rl.own_len_le
          own_nonzero := by
            intro i hi o' ho'
            rw [hown_len_eq] at hi
            have hi4 : i < 4 := by have := inv1_rl.own_len_le; omega
            obtain ⟨o, ho, heq, -, -⟩ := hown_get i hi4 o' ho'
            rw [heq]; exact inv1_rl.own_nonzero i hi o ho
          own_nodup := by rw [hown_addr_map]; exact inv1_rl.own_nodup
          own_eq := inv1_rl.own_eq.trans hown_fm.symm
          dups_mem := by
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
          dups_false := inv1_rl.dups_false
          own_dad_inv := (own_inv_after_refresh inv1_rl retrans_new hown_len_eq
            hsf_f.now hsf_f.nd_retrans_ms rfl rfl rfl
            hown_get).1
          own_refused_inv := (own_inv_after_refresh inv1_rl retrans_new hown_len_eq
            hsf_f.now hsf_f.nd_retrans_ms rfl rfl rfl
            hown_get).2
          active_count_lt := by
            unfold activeCount
            rw [hcache_equiv _ (fun _ _ => rfl)]
            exact inv1_rl.active_count_lt
          cache_nodup := by
            intro i j hi hj hij n1' n2' hn1' hn2' h1nz h2nz
            obtain ⟨n1, hn1, heq1, -, -⟩ := hcache_get i hi n1' hn1'
            obtain ⟨n2, hn2, heq2, -, -⟩ := hcache_get j hj n2' hn2'
            rw [heq1] at h1nz ⊢; rw [heq2] at h2nz ⊢
            exact inv1_rl.cache_nodup i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
          cache_nonmcast := by
            intro n' hn' hnz
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn'
            have hj8 : j < 8 := by rw [sf.nd.cache.property] at hj; exact hj
            obtain ⟨n, hn, heq, -, -⟩ := hcache_get j hj8 _ (List.getElem?_eq_getElem hj)
            rw [heq] at hnz ⊢
            exact inv1_rl.cache_nonmcast n (List.mem_of_getElem? hn) hnz
          cache_eq := by intro a; rw [hcache_find a]; exact inv1_rl.cache_eq a
          cache_fields := by
            intro n' hn' hnz
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn'
            have hj8 : j < 8 := by rw [sf.nd.cache.property] at hj; exact hj
            obtain ⟨n, hn, heq, hdl, -⟩ := hcache_get j hj8 _ (List.getElem?_eq_getElem hj)
            have hnz0 : n.address ≠ 0#u128 := by rw [heq] at hnz; exact hnz
            have hcf := inv1_rl.cache_fields n (List.mem_of_getElem? hn) hnz0
            rw [hsf_f.now]
            refine ⟨by rw [heq]; exact hcf.1, by rw [heq]; exact hcf.2.1,
              by rw [heq]; exact hcf.2.2.1, by rw [heq]; exact hcf.2.2.2.1,
              by rw [heq]; exact hcf.2.2.2.2.1, by rw [heq]; exact hcf.2.2.2.2.2.1,
              by rw [heq]; exact hcf.2.2.2.2.2.2.1, by rw [heq]; exact hcf.2.2.2.2.2.2.2.1,
              fun hnf => hdl ⟨hnz0, by rw [heq] at hnf; exact hnf⟩,
              by rw [heq]; exact hcf.2.2.2.2.2.2.2.2.2⟩
          cache_failed := by
            intro n' hn' hnz hfl
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn'
            have hj8 : j < 8 := by rw [sf.nd.cache.property] at hj; exact hj
            obtain ⟨n, hn, heq, -, hsame⟩ := hcache_get j hj8 _ (List.getElem?_eq_getElem hj)
            have hfl0 : n.failed = true := by rw [heq] at hfl; exact hfl
            rw [hsame (Or.inr hfl0)] at hnz ⊢
            exact inv1_rl.cache_failed n (List.mem_of_getElem? hn) hnz hfl0
          nd_cooldown := hcool
          owedNs_perm := by rw [hcache_owedNs]; exact inv1_rl.owedNs_perm
          nsTimes_bound := by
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
            · rw [hsf_f.nd_ns_unheld]
              refine Or.inr ⟨fun n' hn' hnz' => ?_, h2.2⟩
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn'
              have hj8 : j < 8 := by rw [sf.nd.cache.property] at hj; exact hj
              obtain ⟨n, hn, heq, -, -⟩ := hcache_get j hj8 _ (List.getElem?_eq_getElem hj)
              rw [heq] at hnz' ⊢
              exact h2.1 n (List.mem_of_getElem? hn) hnz'
          ns_unheld_le := by
            rw [hsf_f.now,
              hsf_f.nd_ns_unheld]
            exact inv1_rl.ns_unheld_le
          cache_spaced_le_since := by
            intro n' hn' hnz l hl
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn'
            have hj8 : j < 8 := by rw [sf.nd.cache.property] at hj; exact hj
            obtain ⟨n, hn, heq, -, -⟩ := hcache_get j hj8 _ (List.getElem?_eq_getElem hj)
            rw [heq] at hnz hl ⊢
            exact inv1_rl.cache_spaced_le_since n (List.mem_of_getElem? hn) hnz l hl
          retransChangedAt_le := by
            rw [hnow_eq]
            simp only [q_final, rca_ra]
            split
            · exact le_refl _
            · exact inv.retransChangedAt_le
          routers_nodup := by rw [hsf_f.nd_routers]; exact inv1_rl.routers_nodup
          routers_eq := by rw [hsf_f.nd_routers]; exact inv1_rl.routers_eq
          routers_fields := by
            rw [hsf_f.nd_routers, hsf_f.now]
            exact inv1_rl.routers_fields
          dests_nodup := by
            rw [hsf_f.nd_dests]; exact inv1_rl.dests_nodup
          dests_nonmcast := by
            rw [hsf_f.nd_dests]; exact inv1_rl.dests_nonmcast
          dest_next_lt := by
            rw [hsf_f.nd_dest_next]; exact inv1_rl.dest_next_lt
          dests_eq := by
            rw [hsf_f.nd_dests]; exact inv1_rl.dests_eq
          vars_eq := by
            simp only [q_final, vars']
            rw [hsf_f.nd_base_reachable_ms,
              hsf_f.nd_reachable_ms,
              hsf_f.nd_retrans_ms,
              hsf_f.nd_cur_hop_limit,
              hsf_f.nd_link_mtu]
          mtu_bounds := by
            rw [hsf_f.nd_link_mtu]; exact hmtu_bounds'
          retrans_bounds := by
            rw [hsf_f.nd_retrans_ms]; exact hretrans_bounds'
          reachable_bounds := by
            rw [hsf_f.nd_base_reachable_ms,
              hsf_f.nd_reachable_ms]
            exact ⟨hreach_pos, hbase_le, hreach_rok⟩
          enabled_eq := by
            rw [hsf_f.nd_enabled,
              hsf_f.nd_enabled_at]
            exact inv1_rl.enabled_eq
          enabled_inv := by
            rw [hsf_f.now,
              hsf_f.nd_solicitations,
              hsf_f.nd_enabled,
              hsf_f.nd_enabled_at,
              hsf_f.nd_rs_delay]
            exact inv1_rl.enabled_inv
          rs_len := by
            rw [hsf_f.nd_solicitations, hnow_eq]
            refine ⟨inv1_rl.rs_len.1, inv1_rl.rs_len.2.1, ?_⟩
            intro a ha
            simp only [q_final, ras_ra] at ha
            split at ha
            · exact inv.rs_len.2.2 a ha
            · rcases List.mem_append.mp ha with h1 | h2
              · exact inv.rs_len.2.2 a h1
              · simp only [List.mem_singleton] at h2; omega
          rs_last := by
            rw [hsf_f.now,
              hsf_f.nd_solicitations,
              hsf_f.nd_last_rs]
            exact inv1_rl.rs_last
          rs_solicit_at := by
            intro hne
            rw [hsf_f.nd_solicit_at, hs4_sol] at hne
            by_cases h0 : lifetime = 0#u16
            · subst h0
              simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hne
              have hras_eq : q_final.nd.ras = q1_rl.nd.ras := by
                have h1 : q1_rl.nd.ras = q1.nd.ras := by
                  rw [hq1_rl_eq]; simp only [q1_rl_pre, ↓reduceIte]
                rw [h1, hq1_rd.2.2.2.1]
                simp only [q_final, ras_ra, show (0#u16).val = 0 from rfl, ↓reduceIte]
              rw [hras_eq,
                hsf_f.nd_enabled,
                hsf_f.nd_enabled_at,
                hsf_f.nd_rs_delay]
              exact inv1_rl.rs_solicit_at hne
            · exfalso
              have ht : (lifetime != 0#u16) = true := bne_iff_ne.mpr h0
              simp [ht] at hne
          due_bound := hdue_sf }
    have hs4_rs : RsFieldsPreserved s s4 := {
      solicitations := by rw [hs4_f.nd_solicitations, hs1_rl_eq, hs1_f.2.2.2.2.2.2.2.2.2.1]
      enabled_at := by rw [hs4_f.nd_enabled_at, hs1_rl_eq, hs1_f.2.2.2.2.2.2.2.2.2.2.2.1]
      rs_delay := by rw [hs4_f.nd_rs_delay, hs1_rl_eq, hs1_f.2.2.2.2.2.2.2.2.2.2.2.2.1]
      last_rs := by rw [hs4_f.nd_last_rs, hs1_rl_eq, hs1_f.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      solicit_at := by
        rw [hs4_sol]
        split
        · exact Or.inr rfl
        · exact Or.inl (by rw [hs1_rl_eq, hs1_f.2.2.2.2.2.2.2.2.1]) }
    by_cases htc : (((reachable != 0#u64) && (reachable != s1.nd.base_reachable_ms)) || (retrans_timer != 0#u32)) = true
    · simp only [htc, ↓reduceIte]
      have hown4 : s4.nd.own_len.val ≤ 4 := by rw [hs4_f.nd_own_len]; exact inv1_rl.own_len_le
      obtain ⟨s5, refresh_deadlines_post⟩ := deps.refresh_deadlines_spec s4 hown4
      have href_ok := refresh_deadlines_post.run
      have hs5_eq := refresh_deadlines_post.frame
      have hown5 := refresh_deadlines_post.own_deadlines
      have hcache5 := refresh_deadlines_post.cache_deadlines
      have hown5_le : s5.nd.own_len.val ≤ 4 := by rw [hs5_eq]; exact hown4
      obtain ⟨d_next, hnd_ok, hdue5, -⟩ := deps.next_due_spec s5 hown5_le
      have hcool5 : NdCooldownInv s5.nd.cache.val s5.now.val q_final.nd :=
        LinkLayerNdCore.refresh_deadlines_cooldown hown4 href_ok hcool4 rfl
      rw [href_ok, Std.bind_ok, hnd_ok, Std.bind_ok]
      refine ⟨{ s5 with due := d_next }, rfl, {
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
    · simp only [htc, ↓reduceIte]
      have hno_rc : ¬ (((reachable != 0#u64) && (reachable != s1.nd.base_reachable_ms)) = true) := by
        intro h; apply htc; simp [h]
      have hrt0 : retrans_timer = 0#u32 := by
        by_contra hne; apply htc; simp [hne]
      have hreach_eq_old : reach_new = s1_rl.nd.reachable_ms := by
        have h1 : base_new.val = s.nd.base_reachable_ms.val := by
          rw [hbase_val]
          by_cases hz : reachable_time.val = 0
          · simp [hz]
          · simp only [hz, ↓reduceIte]
            by_contra hne
            apply hno_rc
            simp only [Bool.and_eq_true, bne_iff_ne]
            exact ⟨fun e => hz (by rw [← hreach_val, e]; rfl),
                   fun e => hne (by rw [← hreach_val, e, hs1_f.2.2.1])⟩
        have := hreach_same h1
        rw [hs1_rl_eq]; exact this
      have hretrans_eq_old : retrans_new = s1_rl.nd.retrans_ms := by
        simp only [retrans_new, hrt0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        rw [hs1_rl_eq]
      refine ⟨s4, rfl, hs4_rs,
        hmk_inv s4 rfl ?_ ?_ ?_ hcool4⟩
      · intro j hj o ho
        refine ⟨o, ho, rfl, ?_, fun _ => rfl⟩
        rintro ⟨hjlt, htent⟩
        rw [hs4_own] at ho
        rw [hs4_f.nd_own_len] at hjlt
        rw [hretrans_eq_old]; exact inv1_rl.own_deadline hjlt ho htent
      · intro j hj n hn
        refine ⟨n, hn, rfl, ?_, fun _ => rfl⟩
        rintro ⟨hnz, hnf⟩
        rw [hs4_cache] at hn
        have hcf := inv1_rl.cache_fields n (List.mem_of_getElem? hn) hnz
        have hcd_eq : cacheDeadline s4.nd n = cacheDeadline s1_rl.nd n := by
          simp [cacheDeadline, hs4_f.nd_reachable_ms,
            hs4_f.nd_retrans_ms, hreach_eq_old, hretrans_eq_old]
        rw [hcd_eq]; exact hcf.2.2.2.2.2.2.2.2.1 hnf
      · refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hs4_due, hs4_sol]
          split
          · rw [u64_max_val]; exact s1_rl.due.hBounds.le |> fun _ => by
              have := s1_rl.due.hBounds; have := u64_max_nat; simp [UScalarTy.numBits] at *; omega
          · exact inv1_rl.due_bound.1
        · rw [hs4_due, hs4_own,
            hs4_f.nd_own_len]
          exact inv1_rl.due_bound.2.1
        · rw [hs4_due, hs4_cache,
            hs4_f.nd_retrans_ms,
            hretrans_eq_old]
          exact inv1_rl.due_bound.2.2.1
        · rw [hs4_due, hs4_f.nd_routers]
          exact inv1_rl.due_bound.2.2.2
  obtain ⟨s_fin, hs_fin_ok, hrs_fin, inv_fin⟩ := hs_final_exists
  have hsil1 : ∀ e ∈ es1, SilentAt c s.now.val e := by
    intro e he
    rcases hkind1 e he with ⟨a, rfl⟩ | ⟨act, rfl⟩
    · exact nd_step_silent_of_collect
    · exact nd_step_silent_of_nsUnsendable
  have hsil_rl : ∀ e ∈ es_rl, SilentAt c s.now.val e := by
    intro e he
    obtain ⟨a, rfl⟩ := hkind_rl e he
    rw [hs1_f.1]
    exact ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩
  have hsil_all := silentAt_append hsil1 hsil_rl
  let ev_nd := _root_.Link.Calls.Ev.nd b f s.now.val ip icmp
    (.accept (LinkNdValidate.bodyView rd.header) os) false
  have hrun_total : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c)
      ([ev_nd] ++ (es1 ++ es_rl)) q_final :=
    runs_append (runs_single hstep_nd) (runs_append hrun1_lift hrun_rl_lift')
  refine ⟨s_fin, [ev_nd] ++ (es1 ++ es_rl), q_final, { run := ?_,
                                                       runs := hrun_total,
                                                       below_eq := by rw [List.flatMap_append, flatMap_silent_below hsil_all]; rfl,
                                                       above_nil := by rw [List.flatMap_append, flatMap_silent_above hsil_all]; rfl,
                                                       up_nil := by rw [List.flatMap_append, flatMap_silent_up hsil_all]; rfl,
                                                       down_nil := by rw [List.flatMap_append, flatMap_silent_down hsil_all]; rfl,
                                                       time_ok := ?_,
                                                       clean := ?_,
                                                       preserved := hrs_fin,
                                                       inv := inv_fin }⟩
  · unfold discovery.Link.router_advertised
    rw [hrd_hdr]
    dsimp only
    rw [hbefore_ok, Std.bind_ok, hra_ok, Std.bind_ok, happ_ok, Std.bind_ok]
    have hhop_ok : (if hop != 0#u8 then ok hop else ok s1.nd.cur_hop_limit) = ok hop_new := by
      by_cases h : (hop != 0#u8) = true <;> simp [hop_new, h]
    have hretrans_ok : (if retrans_timer != 0#u32 then ok (core.convert.num.FromU64U32.from retrans_timer) else ok s1.nd.retrans_ms) = ok retrans_new := by
      by_cases h : (retrans_timer != 0#u32) = true <;> simp [retrans_new, h]
    have hmtu_ok : (if (rd.mtu >= nd.MIN_LINK_MTU) && (rd.mtu <= nd.MAX_ETHERNET_MTU) then ok rd.mtu else ok s1.nd.link_mtu) = ok mtu_new := by
      by_cases h : ((rd.mtu >= nd.MIN_LINK_MTU) && (rd.mtu <= nd.MAX_ETHERNET_MTU)) = true <;>
        simp only [mtu_new, h, ↓reduceIte, Bool.false_eq_true]
    rw [hhop_ok, Std.bind_ok]
    simp only [lift, Std.bind_ok]
    rw [hreach_eq, Std.bind_ok]
    change (do
      let i15 ← if retrans_timer != 0#u32 then ok (core.convert.num.FromU64U32.from retrans_timer) else ok s1.nd.retrans_ms
      let i16 ← if (rd.mtu >= nd.MIN_LINK_MTU) && (rd.mtu <= nd.MAX_ETHERNET_MTU) then ok rd.mtu else ok s1.nd.link_mtu
      let self2 ← if (hop_new != s1.nd.cur_hop_limit) || (i16 != s1.nd.link_mtu) then do
          let lp ← discovery.Link.parameters Mem { s1 with nd := { s1.nd with base_reachable_ms := base_new, reachable_ms := reach_new, retrans_ms := i15, cur_hop_limit := hop_new, link_mtu := i16, seed := seed_new } }
          let (_, self3) ← fictionet_layer_link.Link.owe_up Mem { s1 with nd := { s1.nd with base_reachable_ms := base_new, reachable_ms := reach_new, retrans_ms := i15, cur_hop_limit := hop_new, link_mtu := i16, seed := seed_new } } (OwedUp.Parameters lp)
          ok self3
        else ok { s1 with nd := { s1.nd with base_reachable_ms := base_new, reachable_ms := reach_new, retrans_ms := i15, cur_hop_limit := hop_new, link_mtu := i16, seed := seed_new } }
      let self3 ← discovery.Link.router_lifetime Mem self2 s.now env.source lifetime
      let self4 ← if lifetime != 0#u16 then ok { self3 with nd := { self3.nd with solicit_at := core.num.U64.MAX } } else ok self3
      if ((reachable != 0#u64) && (reachable != s1.nd.base_reachable_ms)) || (retrans_timer != 0#u32) then do
        let self5 ← discovery.Link.refresh_deadlines Mem self4
        let i17 ← discovery.Link.next_due Mem self5
        ok { self5 with due := i17 }
      else ok self4) = ok s_fin
    rw [hretrans_ok, Std.bind_ok, hmtu_ok, Std.bind_ok]
    rw [hs2_ok, Std.bind_ok]
    have hnow_s2 : s.now = s2.now := by rw [hs2_eq]; exact hs1_f.1.symm
    rw [hnow_s2, hrl2_ok, Std.bind_ok, hs4_ok, Std.bind_ok]
    exact hs_fin_ok
  · intro e he
    rcases List.mem_append.mp he with h1 | h2
    · simp only [List.mem_singleton] at h1; subst h1; exact Or.inr rfl
    · exact (hsil_all e h2).time_eq
  · intro e he
    rcases List.mem_append.mp he with h1 | h2
    · simp only [List.mem_singleton] at h1; subst h1; rfl
    · rcases List.mem_append.mp h2 with h2a | h2b
      · rcases hkind1 e h2a with ⟨a, rfl⟩ | ⟨act, rfl⟩ <;> rfl
      · obtain ⟨a, rfl⟩ := hkind_rl e h2b; exact congrArg UScalar.val hs1_f.1

end LinkLayerNdRecv
