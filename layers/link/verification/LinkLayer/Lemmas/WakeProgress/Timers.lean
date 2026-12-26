import LinkLayer.Effect.Discovery.Timers
import LinkLayer.Effect.Discovery.ExpireAnycastOwed
import LinkLayer.Lemmas.Arp.SweepOwed
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Cache
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Core.DadTimer
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Core.Query
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Progress.OnTime
import LinkLayer.Lemmas.Progress.Weight
import LinkLayer.Lemmas.StationSend
import LinkLayer.Lemmas.ResCap.Nd
import LinkLayer.Lemmas.WakeProgress.DadTimer
import LinkLayer.Lemmas.WakeProgress.NeighbourTimer
import LinkLayer.Lemmas.WakeProgress.Rank
import LinkLayer.Effect.Constants

/-! # Progress rank, quiet non-overdue, and wake-step progress for `Link<Arrays>`

This file: `timers_loop2_rank_post`, `timers_rank_post`, `timers_preserves_resolution_capacity`, `timers_rank_le`, `goodKnownCount`, `badKnownNoCacheCount`, and more. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore LinkLayerProgress
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerWakeProgress

/-- What `timers_loop2_rank_post` gives about `n'`, `es`, `q'`. -/
structure TimersLoop2RankPostPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (n' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.timers_loop2 Mem s s.now 0#usize = ok (LinkLayerNdBridge.timerLinkFields n')
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  silent : (∀ e ∈ es, SilentAt c s.now.val e)
  frame : n' = { s with
    nd := { s.nd with
      routers := n'.nd.routers
      dests := n'.nd.dests
      generation := n'.nd.generation
      router_told := n'.nd.router_told }
    owed_up := n'.owed_up
    owed_up_len := n'.owed_up_len }
  notice_len_ge : s.owed_up_len.val ≤ n'.owed_up_len.val
  rank_le : coreWakeRank n' ≤ coreWakeRank s
  routers_eq : (coreWakeRank n' = coreWakeRank s → n'.nd.routers = s.nd.routers)
  inv : StateInv c n' q'

/-- Loop rank & strict-decrease postcondition for `discovery.Link.timers_loop2`. -/
theorem timers_loop2_rank_post {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) :
    ∃ n' es q', TimersLoop2RankPostPost c s q n' es q' := by
  obtain ⟨n', es, q', timers_loop2_post⟩ :=
    timers_loop2_spec 2 inv 0#usize (by decide) rfl
  have hl2 := timers_loop2_post.run
  have hruns := timers_loop2_post.runs
  have hsil := timers_loop2_post.silent
  have hn'_eq := timers_loop2_post.frame
  have inv' := timers_loop2_post.inv
  have hlen2 : s.nd.routers.val.length = 2 := routers_len_2 s.nd
  have hlen2' : n'.nd.routers.val.length = 2 := routers_len_2 n'.nd
  have hpair : ∃ ra rb : nd.Router6, s.nd.routers.val = [ra, rb] := by
    cases h : s.nd.routers.val with
    | nil => simp [h] at hlen2
    | cons a tl =>
      cases tl with
      | nil => simp [h] at hlen2
      | cons b tl2 =>
        cases tl2 with
        | cons _ _ => simp [h] at hlen2
        | nil => exact ⟨a, b, rfl⟩
  have hpair' : ∃ ra' rb' : nd.Router6, n'.nd.routers.val = [ra', rb'] := by
    cases h : n'.nd.routers.val with
    | nil => simp [h] at hlen2'
    | cons a tl =>
      cases tl with
      | nil => simp [h] at hlen2'
      | cons b tl2 =>
        cases tl2 with
        | cons _ _ => simp [h] at hlen2'
        | nil => exact ⟨a, b, rfl⟩
  obtain ⟨ra, rb, hp⟩ := hpair
  obtain ⟨ra', rb', hp'⟩ := hpair'
  have ha' := timers_loop2_post.processed 0 (Nat.zero_le _) (by decide) ra (by rw [hp]; rfl)
  have hb' := timers_loop2_post.processed 1 (Nat.zero_le _) (by decide) rb (by rw [hp]; rfl)
  rw [hp', List.getElem?_cons_zero, Option.some.injEq] at ha'
  rw [hp', show [ra', rb'][1]? = some rb' from rfl, Option.some.injEq] at hb'
  have hcnt_le : (n'.nd.routers.val.countP fun r => r.address != 0#u128) ≤
      (s.nd.routers.val.countP fun r => r.address != 0#u128) := by
    rw [hp, hp', ha', hb']
    simp only [List.countP_cons, List.countP_nil]
    by_cases h1 : ((ra.address != 0#u128) && decide (ra.since.val + ra.lifetime_ms.val ≤ s.now.val)) = true <;>
      by_cases h2 : ((rb.address != 0#u128) && decide (rb.since.val + rb.lifetime_ms.val ≤ s.now.val)) = true <;>
      simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, LinkEffect.no_router6_eq, bne_self_eq_false] <;>
      (cases ra.address != 0#u128 <;> cases rb.address != 0#u128 <;> decide)
  have hcore_eq : ∀ a b : Nat,
      (n'.nd.routers.val.countP fun r => r.address != 0#u128) = a →
      (s.nd.routers.val.countP fun r => r.address != 0#u128) = b →
      coreWakeRank n' + 10 * b = coreWakeRank s + 10 * a := by
    intro a b ha hb
    have hcore_n' : coreWakeRank n' =
        (if s.nd.solicit_at == core.num.U64.MAX then 0 else 10) +
        10 * (n'.nd.routers.val.countP fun r => r.address != 0#u128) +
        10 * ((s.nd.own.val.take s.nd.own_len.val).countP isTentative) +
        (s.nd.cache.val.map cacheSlotWeight).sum +
        100 * knownNdCount s := by
      unfold coreWakeRank knownNdCount
      conv_lhs => rw [hn'_eq]
    rw [hcore_n', ha]; unfold coreWakeRank; rw [hb]; omega
  have hstr_rtr : (∃ r ∈ s.nd.routers.val, r.address ≠ 0#u128 ∧ r.since.val + r.lifetime_ms.val ≤ s.now.val) →
      coreWakeRank n' < coreWakeRank s := by
    rintro ⟨r, hr, hnz, hle⟩
    have hcnt_lt : (n'.nd.routers.val.countP fun r => r.address != 0#u128) <
        (s.nd.routers.val.countP fun r => r.address != 0#u128) := by
      rw [hp] at hr
      rw [hp, hp', ha', hb']
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      simp only [List.countP_cons, List.countP_nil]
      have address_nonzero : r.address.val ≠ 0 := fun h => hnz (UScalar.eq_of_val_eq h)
      rcases hr with rfl | rfl
      · have hca : ((r.address != 0#u128) && decide (r.since.val + r.lifetime_ms.val ≤ s.now.val)) = true := by
          simp [hnz, hle]
        simp only [hca, ↓reduceIte, LinkEffect.no_router6_eq, bne_self_eq_false]
        by_cases h2 : ((rb.address != 0#u128) && decide (rb.since.val + rb.lifetime_ms.val ≤ s.now.val)) = true <;>
          simp only [h2, ↓reduceIte, Bool.false_eq_true, bne_self_eq_false] <;>
          (cases rb.address != 0#u128 <;> simp [address_nonzero])
      · have hcb : ((r.address != 0#u128) && decide (r.since.val + r.lifetime_ms.val ≤ s.now.val)) = true := by
          simp [hnz, hle]
        simp only [hcb, ↓reduceIte, LinkEffect.no_router6_eq, bne_self_eq_false]
        by_cases h1 : ((ra.address != 0#u128) && decide (ra.since.val + ra.lifetime_ms.val ≤ s.now.val)) = true <;>
          simp only [h1, ↓reduceIte, Bool.false_eq_true, bne_self_eq_false] <;>
          (cases ra.address != 0#u128 <;> simp [address_nonzero])
    have := hcore_eq _ _ rfl rfl; omega
  refine ⟨n', es, q', { run := hl2,
                        runs := hruns,
                        silent := hsil,
                        frame := hn'_eq,
                        notice_len_ge := owed_up_len_le_of_silent_runs inv inv' hruns hsil,
                        rank_le := (by have := hcore_eq _ _ rfl rfl; omega),
                        routers_eq := ?_,
                        inv := inv' }⟩
  intro hceq
  have hna : ((ra.address != 0#u128) && decide (ra.since.val + ra.lifetime_ms.val ≤ s.now.val)) = false := by
    cases hc : (ra.address != 0#u128) && decide (ra.since.val + ra.lifetime_ms.val ≤ s.now.val)
    · rfl
    · simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hc
      have := hstr_rtr ⟨ra, by rw [hp]; simp, hc.1, hc.2⟩; omega
  have hnb : ((rb.address != 0#u128) && decide (rb.since.val + rb.lifetime_ms.val ≤ s.now.val)) = false := by
    cases hc : (rb.address != 0#u128) && decide (rb.since.val + rb.lifetime_ms.val ≤ s.now.val)
    · rfl
    · simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hc
      have := hstr_rtr ⟨rb, by rw [hp]; simp, hc.1, hc.2⟩; omega
  rw [hna] at ha'; rw [hnb] at hb'; simp only [Bool.false_eq_true, ↓reduceIte] at ha' hb'
  exact (Std.Array.eq_iff n'.nd.routers s.nd.routers).mpr (by rw [hp', hp, ha', hb'])

/-- The rank after `discovery.Link.timers`, and what else it keeps. -/
structure TimersRankPost (s s' : ArrayLink) : Prop where
  now : s'.now = s.now
  addresses_len : s'.addresses_len = s.addresses_len
  neighbours : s'.neighbours = s.neighbours
  keep_ms : s'.keep_ms = s.keep_ms
  arp_due : s'.arp_due = s.arp_due
  owed_up_len_le : s.owed_up_len.val ≤ s'.owed_up_len.val
  due_eq : s'.due.val = pureNextDue s'
  wake_rank_le : wakeRank s' ≤ wakeRank s
  solicit_at_inv : SolicitAtInv s → SolicitAtInv s'
  strict_decrease : s.due.val < pureNextDue s → wakeRank s' < wakeRank s
  same_rank_fields : wakeRank s' = wakeRank s →
    s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len ∧
    s'.nd.cache = s.nd.cache ∧ s'.nd.routers = s.nd.routers ∧
    s'.nd.ns_unheld = s.nd.ns_unheld ∧
    s'.nd.retrans_ms = s.nd.retrans_ms ∧ s'.nd.reachable_ms = s.nd.reachable_ms ∧
    s'.nd.solicit_at = s.nd.solicit_at ∧ s'.nd.solicitations = s.nd.solicitations ∧
    s'.nd.enabled_at = s.nd.enabled_at ∧ s'.nd.rs_delay = s.nd.rs_delay ∧
    s'.nd.last_rs = s.nd.last_rs

theorem timers_rank_post {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} {s' : ArrayLink}
    (inv : StateInv c s q) (hdue : s.due.val ≤ s.now.val)
    (htm : discovery.Link.timers Mem s s.now = ok s') :
    TimersRankPost s s' := by
  obtain ⟨s1, _, q1, timers_loop0_rank_post_post⟩ :=
    timers_loop0_rank_post s.nd.own_len.val inv 0#usize (Nat.zero_le _) (by simp)
  have hl0 := timers_loop0_rank_post_post.run
  have hs1_eq := timers_loop0_rank_post_post.frame
  have hup1 := timers_loop0_rank_post_post.owed_up_len_le
  have hcore1 := timers_loop0_rank_post_post.rank_le
  have hown_eq0 := timers_loop0_rank_post_post.rank_eq
  have inv1 := timers_loop0_rank_post_post.inv
  have hs1_now : s1.now = s.now := by rw [hs1_eq]
  obtain ⟨s2, _, q2, loop1, pass, lighter⟩ := timers_loop1_rank 8 inv1 0#usize rfl
  have hl1 := loop1.run
  have hs2_eq := loop1.frame
  have hup2 := pass.owed_up_len_le
  have hcore2 := lighter.rank_le
  have inv2 := loop1.inv
  have hs2_now : s2.now = s.now := by rw [hs2_eq, hs1_now]
  obtain ⟨n3, _, q3, timers_loop2_rank_post_post⟩ :=
    timers_loop2_rank_post inv2
  have hl2 := timers_loop2_rank_post_post.run
  have hn3_eq := timers_loop2_rank_post_post.frame
  have hcore3 := timers_loop2_rank_post_post.rank_le
  have hrtr_eq2 := timers_loop2_rank_post_post.routers_eq
  have inv3 := timers_loop2_rank_post_post.inv
  have hs3_now : n3.now = s.now := by rw [hn3_eq, hs2_now]
  have hup3 := timers_loop2_rank_post_post.notice_len_ge
  obtain ⟨d4, hd4, -, -⟩ := LinkLayerNdCore.next_due_spec n3 inv3.own_len_le
  have hd4_pure : d4.val = pureNextDue n3 := next_due_eq_pureNextDue n3 inv3.own_len_le hd4
  let s_out : ArrayLink := { n3 with due := d4 }
  have ht_exec : discovery.Link.timers Mem s s.now = ok s_out :=
    LinkEffect.timers_of_steps Mem hl0 (hs1_now ▸ hl1) (hs2_now ▸ hl2) hd4
  rw [ht_exec, ok.injEq] at htm; subst htm
  -- Unchanged fields
  have hnow' : s_out.now = s.now := hs3_now
  have haddr4' : s_out.addresses_len = s.addresses_len := by dsimp only [s_out]; rw [hn3_eq, hs2_eq, hs1_eq]
  have hnb' : s_out.neighbours = s.neighbours := by dsimp only [s_out]; rw [hn3_eq, hs2_eq, hs1_eq]
  have hkm' : s_out.keep_ms = s.keep_ms := by dsimp only [s_out]; rw [hn3_eq, hs2_eq, hs1_eq]
  have harp' : s_out.arp_due = s.arp_due := by dsimp only [s_out]; rw [hn3_eq, hs2_eq, hs1_eq]
  have hcore4_le : coreWakeRank s_out ≤ coreWakeRank n3 := le_refl _
  have hcore_all : coreWakeRank s_out ≤ coreWakeRank s := by omega
  have harp_pure_eq : pureExactArpDue s_out = pureExactArpDue s := by
    unfold pureExactArpDue arpRetryAt; rw [haddr4', hnb']
  have hwake_out : wakeRank s_out = coreWakeRank s_out +
      (if s.arp_due.val < pureExactArpDue s ∧ s.now.val < U64.max / 2 then 1 else 0) +
      (if s.now.val < U64.max / 2 then 1 else 0) := by
    rw [wakeRank_eq_core, harp_pure_eq, harp', hnow']
    have hd_out : s_out.due.val = pureNextDue s_out := hd4_pure
    rw [hd_out]; simp
  have hwake_s := wakeRank_eq_core s
  -- Unchanged RS fields up to `n3`
  have hn3_rs : n3.nd.solicit_at = s.nd.solicit_at ∧ n3.nd.solicitations = s.nd.solicitations ∧
      n3.nd.enabled_at = s.nd.enabled_at ∧ n3.nd.rs_delay = s.nd.rs_delay ∧ n3.nd.last_rs = s.nd.last_rs := by
    rw [hn3_eq, hs2_eq, hs1_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hsol_pres : SolicitAtInv s → SolicitAtInv s_out := by
    intro hsol
    unfold SolicitAtInv
    change n3.nd.solicit_at ≠ core.num.U64.MAX → (n3.nd.solicitations = 0#u8 ∧
        n3.nd.solicit_at.val = activeAt (n3.nd.enabled_at.val + n3.nd.rs_delay.val)) ∨
      (0 < n3.nd.solicitations.val ∧ n3.nd.solicitations.val < 3 ∧
        ∃ l : U64, n3.nd.last_rs = .At l ∧ n3.nd.solicit_at.val = activeAt (l.val + 4000))
    rw [hn3_rs.1, hn3_rs.2.1, hn3_rs.2.2.1, hn3_rs.2.2.2.1, hn3_rs.2.2.2.2]
    exact hsol
  have hn3_own : n3.nd.own = s1.nd.own ∧ n3.nd.own_len = s.nd.own_len ∧ n3.nd.retrans_ms = s.nd.retrans_ms ∧
      n3.nd.reachable_ms = s.nd.reachable_ms ∧ n3.nd.cache = s2.nd.cache := by
    rw [hn3_eq, hs2_eq, hs1_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨hnow', haddr4', hnb', hkm', harp', by omega, hd4_pure, by omega, hsol_pres, fun early => ?_, ?_⟩
  · have := (ite_eq_left early : (if s.due.val < pureNextDue s then 1 else 0) = 1)
    omega
  · -- Field preservation when `wakeRank s_out = wakeRank s`
    intro hwk_eq
    have hcore_eq : coreWakeRank s_out = coreWakeRank s := by
      rw [hwake_out, hwake_s] at hwk_eq; omega
    have hown1 : s1.nd.own = s.nd.own := hown_eq0 (by omega)
    have hs2_s1 : s2 = s1 := lighter.same (by omega)
    have hcache_s2 : s2.nd.cache = s.nd.cache ∧ s2.nd.ns_unheld = s.nd.ns_unheld ∧ s2.nd.routers = s.nd.routers := by
      rw [hs2_s1, hs1_eq]; exact ⟨rfl, rfl, rfl⟩
    have hrtr3 : n3.nd.routers = s.nd.routers := (hrtr_eq2 (by omega)).trans hcache_s2.2.2
    refine ⟨by change n3.nd.own = _; rw [hn3_own.1, hown1],
      hn3_own.2.1,
      by change n3.nd.cache = _; rw [hn3_own.2.2.2.2, hcache_s2.1],
      by change n3.nd.routers = _; exact hrtr3,
      by change n3.nd.ns_unheld = _; rw [hn3_eq, hcache_s2.2.1],
      hn3_own.2.2.1, hn3_own.2.2.2.1,
      hn3_rs.1,
      hn3_rs.2.1, hn3_rs.2.2.1, hn3_rs.2.2.2.1, hn3_rs.2.2.2.2⟩

/-- The timer pass leaves a slot reserved for each incomplete resolution. -/
theorem timers_preserves_resolution_capacity {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (run : discovery.Link.timers Mem s s.now = ok s') (cap : ResolutionCapacity s) :
    ResolutionCapacity s' :=
  (timers_preserves_resCapInv ⟨cap, inv.cache_nodup, inv.upward_notices_le⟩ run).1

/-- `discovery.Link.timers` never increases `wakeRank`. -/
theorem timers_rank_le {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} {s' : ArrayLink}
    (inv : StateInv c s q) (hdue : s.due.val ≤ s.now.val)
    (htm : discovery.Link.timers Mem s s.now = ok s') :
    wakeRank s' ≤ wakeRank s :=
  (timers_rank_post inv hdue htm).wake_rank_le

/-! ## Section 3: `midRank`, `expire_anycast_owed`, `resolve6_now`, and `prune_owed_rank_le` -/

theorem expire_anycast_owed_rank_post (s : ArrayLink) (hst : s.owed_start.val < 8)
    (hlen : s.owed_len.val ≤ 8) {s' : ArrayLink}
    (hexp : discovery.Link.expire_anycast_owed Mem s s.now = ok s') :
    s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } ∧
    coreWakeRank s' ≤ coreWakeRank s ∧
    wakeRank s' ≤ wakeRank s := by
  obtain ⟨_, read, sweep⟩ := (LinkEffect.expire_anycast_owed_effect Mem s s.now s').mp hexp
  obtain rfl := Library.ok_inj ((mem_owed_ref _).symm.trans read)
  rw [owed_slice_len] at sweep
  have hs'_eq := LinkEffect.sweep_frame sweep
  have hkn' : knownNdCount s' ≤ knownNdCount s := (sweep_sublist sweep hst hlen).2.2.countP_le
  have hcore_le : coreWakeRank s' ≤ coreWakeRank s := by
    have hnd : s'.nd = s.nd := by rw [hs'_eq]
    unfold coreWakeRank
    rw [hnd]; omega
  have hwake_le : wakeRank s' ≤ wakeRank s := by
    have h1 := wakeRank_eq_core s'
    have h2 := wakeRank_eq_core s
    have hnd : s'.nd = s.nd := by rw [hs'_eq]
    have hdue : s'.due = s.due := by rw [hs'_eq]
    have hnow : s'.now = s.now := by rw [hs'_eq]
    have hpnd : pureNextDue s' = pureNextDue s := by unfold pureNextDue; rw [hnd]
    have hpa : pureExactArpDue s' = pureExactArpDue s := by unfold pureExactArpDue arpRetryAt; rw [hs'_eq]
    have harp : s'.arp_due = s.arp_due := by rw [hs'_eq]
    rw [h1, h2, hdue, hpnd, harp, hpa, hnow]; omega
  exact ⟨hs'_eq, hcore_le, hwake_le⟩

theorem sum_map_le_of_forall {l : List Owed} {f g : Owed → Nat}
    (hle : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons b ys ih =>
    simp only [List.map_cons, List.sum_cons]
    have hb := hle b List.mem_cons_self
    have hys := ih (fun z hz => hle z (List.mem_cons_of_mem _ hz))
    omega

end LinkLayerWakeProgress
