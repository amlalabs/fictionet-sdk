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
import LinkLayer.Lemmas.WakeProgress.Apply6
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
  notice_len : n'.owed_up_len.val ≤ max s.owed_up_len.val s.upward_notices.val
  notice_len_ge : s.owed_up_len.val ≤ n'.owed_up_len.val
  routers_live : (∀ r ∈ n'.nd.routers.val, r.address ≠ 0#u128 → s.now.val < r.since.val + r.lifetime_ms.val)
  rank_le : coreWakeRank n' ≤ coreWakeRank s
  rank_lt : ((∃ r ∈ s.nd.routers.val, r.address ≠ 0#u128 ∧ r.since.val + r.lifetime_ms.val ≤ s.now.val) →
      coreWakeRank n' < coreWakeRank s)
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
  have hlive := timers_loop2_post.routers_live
  have inv' := timers_loop2_post.inv
  have hlive_mem : ∀ r ∈ n'.nd.routers.val, r.address ≠ 0#u128 → s.now.val < r.since.val + r.lifetime_ms.val := by
    intro r hr hnz
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    have hj2 : j < 2 := by rw [routers_len_2] at hj; exact hj
    exact hlive j hj2 (Nat.zero_le _) _ (List.getElem?_eq_getElem hj) hnz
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
                        notice_len := timers_loop2_post.notice_len,
                        notice_len_ge := owed_up_len_le_of_silent_runs inv inv' hruns hsil,
                        routers_live := hlive_mem,
                        rank_le := (by have := hcore_eq _ _ rfl rfl; omega),
                        rank_lt := hstr_rtr,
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

/-- Full rank, quiescence, `SolicitAtInv`, and strict-decrease postcondition for `discovery.Link.timers`. -/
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
  own_quiescent : ∀ i < s'.nd.own_len.val, ∀ o, s'.nd.own.val[i]? = some o → o.state = .Tentative →
    o.dad.sent.val = 0 ∨ s'.now.val < o.last.val + s'.nd.retrans_ms.val
  cache_quiescent : ∀ n ∈ s'.nd.cache.val, n.address ≠ 0#u128 →
    (s'.owed_up_len.val = 0 ∨ ResolutionCapacity s) → n.failed = false →
    (n.entry.reach = .Reachable → s'.now.val < n.since.val + s'.nd.reachable_ms.val) ∧
    (n.entry.reach = .Delay → s'.now.val < n.since.val + 5000) ∧
    ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) → n.want_ns = .Nothing →
      s'.now.val < n.since.val + s'.nd.retrans_ms.val) ∧
    (n.want_ns ≠ .Nothing → ∃ asrc, nd.Nd.assigned_source Mem s'.nd = ok asrc ∧ asrc ≠ 0#u128)
  routers_quiescent : ∀ r ∈ s'.nd.routers.val, r.address ≠ 0#u128 → s'.now.val < r.since.val + r.lifetime_ms.val
  rs_quiescent : s'.nd.solicit_at ≠ core.num.U64.MAX → s'.nd.solicitations = 0#u8 →
    s'.nd.solicit_at.val ≤ s'.now.val → s'.now.val < s'.nd.enabled_at.val + 1001
  strict_decrease : s'.owed_up_len.val = 0 →
    (s.due.val < pureNextDue s ∨
      (∃ i < s.nd.own_len.val, ∃ o, s.nd.own.val[i]? = some o ∧
         o.state = .Tentative ∧ o.dad.sent.val = 1 ∧ o.last.val + s.nd.retrans_ms.val ≤ s.now.val) ∨
      (∃ n ∈ s.nd.cache.val, n.address ≠ 0#u128 ∧ n.failed = false ∧
         ((n.want_ns = .Nothing ∧
           ((n.entry.reach = .Reachable ∧ n.since.val + s.nd.reachable_ms.val ≤ s.now.val) ∨
            (n.entry.reach = .Delay ∧ n.since.val + 5000 ≤ s.now.val) ∨
            ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) ∧ n.since.val + s.nd.retrans_ms.val ≤ s.now.val))) ∨
          (n.want_ns ≠ .Nothing ∧ nd.Nd.assigned_source Mem s.nd = ok 0#u128))) ∨
      (∃ r ∈ s.nd.routers.val, r.address ≠ 0#u128 ∧ r.since.val + r.lifetime_ms.val ≤ s.now.val) ∨
      (s.nd.solicit_at ≠ core.num.U64.MAX ∧ s.nd.solicit_at.val ≤ s.now.val ∧
       s.nd.solicitations = 0#u8 ∧ s.nd.enabled_at.val + 1001 ≤ s.now.val)) →
    wakeRank s' < wakeRank s
  same_rank_fields : wakeRank s' = wakeRank s →
    s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len ∧
    s'.nd.cache = s.nd.cache ∧ s'.nd.routers = s.nd.routers ∧
    s'.nd.ns_unheld = s.nd.ns_unheld ∧
    s'.nd.retrans_ms = s.nd.retrans_ms ∧ s'.nd.reachable_ms = s.nd.reachable_ms ∧
    s'.nd.solicit_at = s.nd.solicit_at ∧ s'.nd.solicitations = s.nd.solicitations ∧
    s'.nd.enabled_at = s.nd.enabled_at ∧ s'.nd.rs_delay = s.nd.rs_delay ∧
    s'.nd.last_rs = s.nd.last_rs
  cooldown_future : CooldownFuture s'
  res_cap : ResolutionCapacity s → ResolutionCapacity s'

/-- Full rank, quiescence, `SolicitAtInv`, and strict-decrease postcondition for `discovery.Link.timers`. -/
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
  have hpost0 := timers_loop0_rank_post_post.own_post
  have hstr0 := timers_loop0_rank_post_post.rank_step
  have hown_eq0 := timers_loop0_rank_post_post.rank_eq
  have inv1 := timers_loop0_rank_post_post.inv
  have cap1 := timers_loop0_rank_post_post.capacity
  have hs1_now : s1.now = s.now := by rw [hs1_eq]
  have hs1_due : s1.due = s.due := by rw [hs1_eq]
  obtain ⟨s2, _, q2, timers_loop1_rank_post_post⟩ :=
    timers_loop1_rank_post 8 inv1 0#usize (by decide) rfl (by rw [hs1_due, hs1_now]; exact hdue)
  have hl1 := timers_loop1_rank_post_post.run
  have hs2_eq := timers_loop1_rank_post_post.frame
  have hup2 := timers_loop1_rank_post_post.owed_up_len_le
  have hcore2 := timers_loop1_rank_post_post.rank_le
  have hpost1 := timers_loop1_rank_post_post.post_slots
  have hstr1 := timers_loop1_rank_post_post.strict
  have hrtr_eq1 := timers_loop1_rank_post_post.rank_eq
  have inv2 := timers_loop1_rank_post_post.inv
  have hCool2 := timers_loop1_rank_post_post.cooldown
  have cap2 := timers_loop1_rank_post_post.capacity
  have hs2_now : s2.now = s.now := by rw [hs2_eq, hs1_now]
  obtain ⟨n3, _, q3, timers_loop2_rank_post_post⟩ :=
    timers_loop2_rank_post inv2
  have hl2 := timers_loop2_rank_post_post.run
  have hn3_eq := timers_loop2_rank_post_post.frame
  have hlive3 := timers_loop2_rank_post_post.routers_live
  have hcore3 := timers_loop2_rank_post_post.rank_le
  have hstr2 := timers_loop2_rank_post_post.rank_lt
  have hrtr_eq2 := timers_loop2_rank_post_post.routers_eq
  have inv3 := timers_loop2_rank_post_post.inv
  have hs3_now : n3.now = s.now := by rw [hn3_eq, hs2_now]
  have hup3 := timers_loop2_rank_post_post.notice_len_ge
  have h1001 : nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64 = ok 1001#u64 := by
    have hsp := U64.add_spec (x := nd.MAX_RTR_SOLICITATION_DELAY_MS) (y := 1#u64)
      (by simp [LinkEffect.max_rtr_solicitation_delay_ms_eq]; have := u64_max_nat; omega)
    obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec hsp
    have : r = 1001#u64 := UScalar.eq_of_val_eq (by rw [hrv]; simp [LinkEffect.max_rtr_solicitation_delay_ms_eq])
    rwa [this] at hr
  have hel_rs : elapsed s.now n3.nd.enabled_at 1001#u64 = ok (decide (n3.nd.enabled_at.val + 1001 ≤ s.now.val)) := by
    simpa using elapsed_spec s.now n3.nd.enabled_at 1001#u64
  let sol3 : U64 :=
    if ((n3.nd.solicit_at ≤ s.now) && (n3.nd.solicitations = 0#u8)) && decide (n3.nd.enabled_at.val + 1001 ≤ s.now.val)
    then core.num.U64.MAX else n3.nd.solicit_at
  let s4_pre : ArrayLink := { n3 with nd := { n3.nd with solicit_at := sol3 } }
  obtain ⟨d4, hd4, -, -⟩ := LinkLayerNdCore.next_due_spec s4_pre (by change n3.nd.own_len.val ≤ 4; exact inv3.own_len_le)
  have hd4_pure : d4.val = pureNextDue s4_pre := next_due_eq_pureNextDue s4_pre (by change n3.nd.own_len.val ≤ 4; exact inv3.own_len_le) hd4
  let s_out : ArrayLink := { s4_pre with due := d4 }
  have ht_exec : discovery.Link.timers Mem s s.now = ok s_out := by
    unfold discovery.Link.timers
    rw [hl0, Std.bind_ok]; simp only [uncurry_apply_pair]
    change (do
      let p ← discovery.Link.timers_loop1 Mem s1 s.now 0#usize
      let afterLoop := linkOfFields p
      let routerFields ← discovery.Link.timers_loop2 Mem afterLoop s.now 0#usize
      let afterRouters := linkOfFields routerFields
      let i32 ← nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64
      let b ← elapsed s.now afterRouters.nd.enabled_at i32
      let i33 ← if ((afterRouters.nd.solicit_at ≤ s.now) && (afterRouters.nd.solicitations = 0#u8)) && b then ok core.num.U64.MAX else ok afterRouters.nd.solicit_at
      let prepared := { afterRouters with nd := { afterRouters.nd with solicit_at := i33 } }
      let i34 ← discovery.Link.next_due Mem prepared
      ok { prepared with due := i34 }) = ok s_out
    rw [← hs1_now, hl1, Std.bind_ok]; dsimp only [linkOfFields]
    rw [hs1_now, ← hs2_now, hl2, Std.bind_ok, hs2_now]
    change (do
      let delay ← nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64
      let expired ← elapsed s.now n3.nd.enabled_at delay
      let solicit ← if ((n3.nd.solicit_at ≤ s.now) && (n3.nd.solicitations = 0#u8)) && expired
        then ok core.num.U64.MAX else ok n3.nd.solicit_at
      let prepared := { n3 with nd := { n3.nd with solicit_at := solicit } }
      let due ← discovery.Link.next_due Mem prepared
      ok { prepared with due := due }) = ok s_out
    rw [h1001, Std.bind_ok, hel_rs, Std.bind_ok]
    have hsol_bind : (if ((n3.nd.solicit_at ≤ s.now) && (n3.nd.solicitations = 0#u8)) && decide (n3.nd.enabled_at.val + 1001 ≤ s.now.val)
        then ok core.num.U64.MAX else ok n3.nd.solicit_at) = ok sol3 := by
      dsimp only [sol3]; split_ifs <;> rfl
    rw [hsol_bind, Std.bind_ok]
    change (do let i34 ← discovery.Link.next_due Mem s4_pre; ok { s4_pre with due := i34 }) = ok s_out
    rw [hd4, Std.bind_ok]
  rw [ht_exec, ok.injEq] at htm; subst htm
  -- Unchanged fields
  have hnow' : s_out.now = s.now := hs3_now
  have haddr4' : s_out.addresses_len = s.addresses_len := by dsimp only [s_out, s4_pre]; rw [hn3_eq, hs2_eq, hs1_eq]
  have hnb' : s_out.neighbours = s.neighbours := by dsimp only [s_out, s4_pre]; rw [hn3_eq, hs2_eq, hs1_eq]
  have hkm' : s_out.keep_ms = s.keep_ms := by dsimp only [s_out, s4_pre]; rw [hn3_eq, hs2_eq, hs1_eq]
  have harp' : s_out.arp_due = s.arp_due := by dsimp only [s_out, s4_pre]; rw [hn3_eq, hs2_eq, hs1_eq]
  have hup_out : s2.owed_up_len.val ≤ s_out.owed_up_len.val := hup3
  have empty_before_router_timers (empty : s_out.owed_up_len.val = 0) : s2.owed_up_len.val = 0 := by
    rw [empty] at hup_out
    exact Nat.eq_zero_of_le_zero hup_out
  have hpure_out : pureNextDue s_out = pureNextDue s4_pre := rfl
  -- Core rank across `sol3`
  have hcore4_le : coreWakeRank s_out ≤ coreWakeRank n3 := by
    have h1 : coreWakeRank s_out =
        (if sol3 == core.num.U64.MAX then 0 else 10) +
        10 * (n3.nd.routers.val.countP fun r => r.address != 0#u128) +
        10 * ((n3.nd.own.val.take n3.nd.own_len.val).countP isTentative) +
        (n3.nd.cache.val.map cacheSlotWeight).sum +
        100 * knownNdCount n3 := by
      unfold coreWakeRank knownNdCount; rfl
    rw [h1]; unfold coreWakeRank
    dsimp only [sol3]
    by_cases hc : (((n3.nd.solicit_at ≤ s.now) && (n3.nd.solicitations = 0#u8)) && decide (n3.nd.enabled_at.val + 1001 ≤ s.now.val)) = true
    · simp only [hc, ↓reduceIte, beq_self_eq_true]; omega
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]; omega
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
    intro hsol hne
    change sol3 ≠ core.num.U64.MAX at hne
    have hsol3_eq : sol3 = n3.nd.solicit_at := by
      dsimp only [sol3] at hne ⊢
      split_ifs at hne ⊢
      · exact absurd rfl hne
      · rfl
    have hne0 : s.nd.solicit_at ≠ core.num.U64.MAX := by rw [← hn3_rs.1, ← hsol3_eq]; exact hne
    change (n3.nd.solicitations = 0#u8 ∧ sol3.val = activeAt (n3.nd.enabled_at.val + n3.nd.rs_delay.val)) ∨
      (0 < n3.nd.solicitations.val ∧ n3.nd.solicitations.val < 3 ∧
        ∃ l : U64, n3.nd.last_rs = .At l ∧ sol3.val = activeAt (l.val + 4000))
    rw [hsol3_eq, hn3_rs.1, hn3_rs.2.1, hn3_rs.2.2.1, hn3_rs.2.2.2.1, hn3_rs.2.2.2.2]
    exact hsol hne0
  have hn3_own : n3.nd.own = s1.nd.own ∧ n3.nd.own_len = s.nd.own_len ∧ n3.nd.retrans_ms = s.nd.retrans_ms ∧
      n3.nd.reachable_ms = s.nd.reachable_ms ∧ n3.nd.cache = s2.nd.cache := by
    rw [hn3_eq, hs2_eq, hs1_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨hnow', haddr4', hnb', hkm', harp', by omega, hd4_pure, by omega, hsol_pres, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi o ho hst
    change i < n3.nd.own_len.val at hi
    change n3.nd.own.val[i]? = some o at ho
    rw [hn3_own.1] at ho; rw [hn3_own.2.1] at hi
    have h := hpost0 i (Nat.zero_le _) hi o ho hst
    rw [hnow']; change o.dad.sent.val = 0 ∨ s.now.val < o.last.val + n3.nd.retrans_ms.val
    rw [hn3_own.2.2.1]; exact h
  · intro n hn hnz allowed live
    change n ∈ n3.nd.cache.val at hn; rw [hn3_own.2.2.2.2] at hn
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
    have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
    have allowed2 : s2.owed_up_len.val = 0 ∨ ResolutionCapacity s1 := allowed.imp empty_before_router_timers cap1
    obtain ⟨p1, p2, p3, p4⟩ := hpost1 j (Nat.zero_le _) hj8 _ (List.getElem?_eq_getElem hj) hnz allowed2 live
    rw [hnow']; change (_ → s.now.val < _ + n3.nd.reachable_ms.val) ∧ (_ → s.now.val < _ + 5000) ∧
      (_ → _ → s.now.val < _ + n3.nd.retrans_ms.val) ∧ _
    have hs1_rch : s1.nd.reachable_ms = s.nd.reachable_ms := by rw [hs1_eq]
    have hs1_ret : s1.nd.retrans_ms = s.nd.retrans_ms := by rw [hs1_eq]
    rw [hn3_own.2.2.2.1, hn3_own.2.2.1]
    refine ⟨by rw [hs1_now, hs1_rch] at p1; exact p1, by rw [hs1_now] at p2; exact p2,
      by rw [hs1_now, hs1_ret] at p3; exact p3, fun hwn' => ?_⟩
    obtain ⟨asrc, hasrc, hne⟩ := p4 hwn'
    refine ⟨asrc, ?_, hne⟩
    have hown_eq : s_out.nd.own = s1.nd.own ∧ s_out.nd.own_len = s1.nd.own_len := by
      change n3.nd.own = _ ∧ n3.nd.own_len = _; rw [hn3_own.1, hn3_own.2.1, hs1_eq]; exact ⟨rfl, rfl⟩
    unfold nd.Nd.assigned_source nd.Nd.owned at hasrc ⊢
    rw [hown_eq.1, hown_eq.2]; exact hasrc
  · intro r hr hnz
    rw [hnow', ← hs2_now]; exact hlive3 r hr hnz
  · intro hne hsol0 hle
    change sol3 ≠ core.num.U64.MAX at hne
    change n3.nd.solicitations = 0#u8 at hsol0
    change sol3.val ≤ s_out.now.val at hle
    rw [hnow'] at hle ⊢
    change s.now.val < n3.nd.enabled_at.val + 1001
    by_contra hge
    have hge' : n3.nd.enabled_at.val + 1001 ≤ s.now.val := by omega
    have hle_b : n3.nd.solicit_at ≤ s.now := by
      dsimp only [sol3] at hne hle
      split_ifs at hne hle with hc
      · exact absurd rfl hne
      · exact hle
    have hcond : (((n3.nd.solicit_at ≤ s.now) && (n3.nd.solicitations = 0#u8)) && decide (n3.nd.enabled_at.val + 1001 ≤ s.now.val)) = true := by
      simp [hle_b, hsol0, hge']
    dsimp only [sol3] at hne
    simp only [hcond, ↓reduceIte] at hne
    exact hne rfl
  · -- Strict decrease
    intro empty htrig
    have empty2 : s2.owed_up_len.val = 0 := empty_before_router_timers empty
    rcases htrig with hdue_lt | hdad_t | hcache_t | hrtr_t | hrs_t
    · rw [hwake_out, hwake_s]
      have h1 : (if s.due.val < pureNextDue s then 1 else 0) = 1 := ite_eq_left hdue_lt
      omega
    · obtain ⟨i, hi, o, ho, hst, hs1v, hle⟩ := hdad_t
      have := hstr0 ⟨i, Nat.zero_le _, hi, o, ho, hst, hs1v, hle⟩
      omega
    · obtain ⟨n, hn, hnz, live, hcond⟩ := hcache_t
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
      have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
      have hn1 : s1.nd.cache.val[j]? = some (s.nd.cache.val[j]'hj) := by
        rw [hs1_eq]; exact List.getElem?_eq_getElem hj
      by_cases hcore1_lt : coreWakeRank s1 < coreWakeRank s
      · omega
      · have heq_own : s1.nd.own = s.nd.own := hown_eq0 (by omega)
        have hasrc_eq : nd.Nd.assigned_source Mem s1.nd = nd.Nd.assigned_source Mem s.nd := by
          unfold nd.Nd.assigned_source nd.Nd.owned
          have hlen_eq : s1.nd.own_len = s.nd.own_len := by rw [hs1_eq]
          rw [heq_own, hlen_eq]
        have hcond1 : ((s.nd.cache.val[j]'hj).want_ns = .Nothing ∧
            (((s.nd.cache.val[j]'hj).entry.reach = .Reachable ∧ (s.nd.cache.val[j]'hj).since.val + s1.nd.reachable_ms.val ≤ s1.now.val) ∨
             ((s.nd.cache.val[j]'hj).entry.reach = .Delay ∧ (s.nd.cache.val[j]'hj).since.val + 5000 ≤ s1.now.val) ∨
             (((s.nd.cache.val[j]'hj).entry.reach = .Incomplete ∨ (s.nd.cache.val[j]'hj).entry.reach = .Probe) ∧
               (s.nd.cache.val[j]'hj).since.val + s1.nd.retrans_ms.val ≤ s1.now.val))) ∨
            ((s.nd.cache.val[j]'hj).want_ns ≠ .Nothing ∧ nd.Nd.assigned_source Mem s1.nd = ok 0#u128) := by
          have hs1_rch : s1.nd.reachable_ms = s.nd.reachable_ms := by rw [hs1_eq]
          have hs1_ret : s1.nd.retrans_ms = s.nd.retrans_ms := by rw [hs1_eq]
          rw [hs1_now, hs1_rch, hs1_ret, hasrc_eq]; exact hcond
        have := hstr1 empty2 ⟨j, Nat.zero_le _, hj8, _, hn1, hnz, live, hcond1⟩
        omega
    · obtain ⟨r, hr, hnz, hle⟩ := hrtr_t
      by_cases hcore12_lt : coreWakeRank s2 < coreWakeRank s
      · omega
      · have hrtr2 : s2.nd.routers = s.nd.routers := by
          have h1 : s2 = s1 := hrtr_eq1 (by omega)
          rw [h1, hs1_eq]
        have := hstr2 ⟨r, by rw [hrtr2]; exact hr, hnz, by rw [hs2_now]; exact hle⟩
        omega
    · obtain ⟨hne, hle, hsol0, hge⟩ := hrs_t
      have hcond : (((n3.nd.solicit_at ≤ s.now) && (n3.nd.solicitations = 0#u8)) && decide (n3.nd.enabled_at.val + 1001 ≤ s.now.val)) = true := by
        rw [hn3_rs.1, hn3_rs.2.1, hn3_rs.2.2.1]
        have hle_b : s.nd.solicit_at ≤ s.now := hle
        simp [hle_b, hsol0, hge]
      have hcore4_lt : coreWakeRank s_out < coreWakeRank n3 := by
        have h1 : coreWakeRank s_out =
            (if sol3 == core.num.U64.MAX then 0 else 10) +
            10 * (n3.nd.routers.val.countP fun r => r.address != 0#u128) +
            10 * ((n3.nd.own.val.take n3.nd.own_len.val).countP isTentative) +
            (n3.nd.cache.val.map cacheSlotWeight).sum +
            100 * knownNdCount n3 := by
          unfold coreWakeRank knownNdCount; rfl
        rw [h1]; unfold coreWakeRank
        have hsol3_max : sol3 = core.num.U64.MAX := by dsimp only [sol3]; rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
        have hbn : (n3.nd.solicit_at == core.num.U64.MAX) = false := beq_false_of_ne (hn3_rs.1 ▸ hne)
        rw [hsol3_max, hbn]; simp only [beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]; omega
      omega
  · -- Field preservation when `wakeRank s_out = wakeRank s`
    intro hwk_eq
    have hcore_eq : coreWakeRank s_out = coreWakeRank s := by
      rw [hwake_out, hwake_s] at hwk_eq; omega
    have hown1 : s1.nd.own = s.nd.own := hown_eq0 (by omega)
    have hs2_s1 : s2 = s1 := hrtr_eq1 (by omega)
    have hsol3_eq : sol3 = n3.nd.solicit_at := by
      dsimp only [sol3]
      by_cases hc : (((n3.nd.solicit_at ≤ s.now) && (n3.nd.solicitations = 0#u8)) && decide (n3.nd.enabled_at.val + 1001 ≤ s.now.val)) = true
      · simp only [hc, ↓reduceIte]
        by_cases hm : n3.nd.solicit_at = core.num.U64.MAX
        · exact hm.symm
        · exfalso
          have h1 : coreWakeRank s_out =
              (if sol3 == core.num.U64.MAX then 0 else 10) +
              10 * (n3.nd.routers.val.countP fun r => r.address != 0#u128) +
              10 * ((n3.nd.own.val.take n3.nd.own_len.val).countP isTentative) +
              (n3.nd.cache.val.map cacheSlotWeight).sum +
              100 * knownNdCount n3 := by
            unfold coreWakeRank knownNdCount; rfl
          have hsol3_m : sol3 = core.num.U64.MAX := by dsimp only [sol3]; rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
          have hbn : (n3.nd.solicit_at == core.num.U64.MAX) = false := beq_false_of_ne hm
          rw [hsol3_m] at h1
          have hlt4 : coreWakeRank s_out < coreWakeRank n3 := by
            rw [h1]; unfold coreWakeRank; rw [hbn]; simp only [beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]; omega
          omega
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    have hcache_s2 : s2.nd.cache = s.nd.cache ∧ s2.nd.ns_unheld = s.nd.ns_unheld ∧ s2.nd.routers = s.nd.routers := by
      rw [hs2_s1, hs1_eq]; exact ⟨rfl, rfl, rfl⟩
    have hrtr3 : n3.nd.routers = s.nd.routers := (hrtr_eq2 (by omega)).trans hcache_s2.2.2
    refine ⟨by change n3.nd.own = _; rw [hn3_own.1, hown1],
      hn3_own.2.1,
      by change n3.nd.cache = _; rw [hn3_own.2.2.2.2, hcache_s2.1],
      by change n3.nd.routers = _; exact hrtr3,
      by change n3.nd.ns_unheld = _; rw [hn3_eq, hcache_s2.2.1],
      hn3_own.2.2.1, hn3_own.2.2.2.1,
      by change sol3 = _; rw [hsol3_eq, hn3_rs.1],
      hn3_rs.2.1, hn3_rs.2.2.1, hn3_rs.2.2.2.1, hn3_rs.2.2.2.2⟩

  · intro row member nonzero failed half
    change row ∈ n3.nd.cache.val at member
    rw [hn3_own.2.2.2.2] at member
    obtain ⟨slot, bound, atSlot⟩ := List.getElem_of_mem member
    have below : slot < 8 := by rw [cache_len_8] at bound; exact bound
    rw [hnow', ← hs1_now] at half ⊢
    exact hCool2 slot (by simp) below row (by rw [List.getElem?_eq_getElem bound, atSlot]) nonzero failed half

  · intro cap
    by_cases unchanged : s_out.owed_up_len.val = s2.owed_up_len.val
    · exact (cap2 (cap1 cap)).frame (by change n3.neighbours = s2.neighbours; rw [hn3_eq])
        hn3_own.2.2.2.2 unchanged.le
    · have bounded := timers_loop2_rank_post_post.notice_len
      change s_out.owed_up_len.val ≤ max s2.owed_up_len.val s2.upward_notices.val at bounded
      exact resolution_capacity_of_ordinary_length s_out (by have := inv2.upward_notices_le; omega)

/-- The timer pass leaves a slot reserved for each incomplete resolution. -/
theorem timers_preserves_resolution_capacity {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (hdue : s.due.val ≤ s.now.val)
    (run : discovery.Link.timers Mem s s.now = ok s') (cap : ResolutionCapacity s) :
    ResolutionCapacity s' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, preserves⟩ :=
    timers_rank_post inv hdue run
  exact preserves cap

/-- `discovery.Link.timers` never increases `wakeRank`. -/
theorem timers_rank_le {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} {s' : ArrayLink}
    (inv : StateInv c s q) (hdue : s.due.val ≤ s.now.val)
    (htm : discovery.Link.timers Mem s s.now = ok s') :
    wakeRank s' ≤ wakeRank s :=
  (timers_rank_post inv hdue htm).wake_rank_le

/-! ## Section 3: `midRank`, `expire_anycast_owed`, `resolve6_now`, and `prune_owed_rank_le` -/

private theorem expire_anycast_owed_loop_rank :
    ∀ (m : Nat) (s : ArrayLink) (k : Usize),
      s.owed_start.val < 8 → s.owed_len.val ≤ 8 →
      k.val ≤ s.owed_len.val → s.owed_len.val - k.val ≤ m →
      ∃ s',
        discovery.Link.expire_anycast_owed_loop Mem s s.now 8#usize k = ok
          (s'.medium, s'.receive_limit, s'.device_mtu, s'.address, s'.addresses, s'.addresses_len,
           s'.ipv4_broadcasts, s'.broadcasts_capacity, s'.broadcasts_len,
           s'.neighbours, s'.neighbours_used, s'.neighbour_hint, s'.keep_ms, s'.unreachable_ms, s'.resolution_serial, s'.nd, s'.owed, s'.owed_start,
           s'.owed_len, s'.owed_up, s'.owed_up_start, s'.owed_up_len,
           s'.upward_notices,
           s'.now, s'.due, s'.arp_due, s'.deferred, s'.last_deferral, s'.prior_deferral) ∧
        s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } ∧
        s'.owed_start.val < 8 ∧ s'.owed_len.val ≤ s.owed_len.val ∧
        knownNdCount s' ≤ knownNdCount s := by
  intro m; induction m with
  | zero =>
    intro s k hst hlen hk hm
    have hk_eq : k.val = s.owed_len.val := by omega
    have hge : ¬ (k < s.owed_len) := fun h => by have : k.val < s.owed_len.val := h; omega
    refine ⟨s, ?_, rfl, hst, le_refl _, le_refl _⟩
    rw [discovery.Link.expire_anycast_owed_loop, ite_eq_right hge]
  | succ m ih =>
    intro s k hst hlen hk hm
    by_cases hlt : k < s.owed_len
    · have hk_lt : k.val < s.owed_len.val := hlt
      have hk8 : k.val < 8 := by omega
      obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s.owed_start k 8#usize hst hk8 (by decide)
      have hidx_val : idx.val = (s.owed_start.val + k.val) % 8 := by simpa using hidxv
      have hidx8 : idx.val < 8 := by rw [hidx_val]; omega
      have howed8 : s.owed.val.length = 8 := owed_len_8 s
      obtain ⟨item, hitem, -⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, howed8]; exact hidx8))
      cases hitem_c : item with
      | Arp a =>
        obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := k) (y := 1#usize) (usize_add1_bound (by omega)))
        have hk1_val : k1.val = k.val + 1 := by simpa using hk1v
        obtain ⟨s', hloop, hs'_eq, hst', hlen', hkn'⟩ :=
          ih s k1 hst hlen (by omega) (by omega)
        refine ⟨s', ?_, hs'_eq, hst', hlen', hkn'⟩
        rw [discovery.Link.expire_anycast_owed_loop, ite_eq_left hlt]
        simp only [hidx, Std.bind_ok, array_as_ref_eq, hitem, hitem_c, Bool.false_eq_true, ↓reduceIte, hk1]
        exact hloop
      | Nd out =>
        have h1001 : nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64 = ok 1001#u64 := by
          have hsp := U64.add_spec (x := nd.MAX_RTR_SOLICITATION_DELAY_MS) (y := 1#u64)
            (by simp [LinkEffect.max_rtr_solicitation_delay_ms_eq]; have := u64_max_nat; omega)
          obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec hsp
          have : r = 1001#u64 := UScalar.eq_of_val_eq (by rw [hrv]; simp [LinkEffect.max_rtr_solicitation_delay_ms_eq])
          rwa [this] at hr
        have hexp_comp : ∃ expired : Bool,
            (match out.anycast_at with
             | .Never => ok false
             | .At t => do
                 let i ← nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64
                 let b ← elapsed s.now t i
                 if b then
                   let b1 ← Link.deferred_before Mem s s.now
                   ok (¬ b1)
                 else ok false) = ok expired := by
          cases out.anycast_at with
          | Never => exact ⟨false, rfl⟩
          | At t =>
            have hel : elapsed s.now t 1001#u64 = ok (decide (t.val + 1001 ≤ s.now.val)) := by
              simpa using elapsed_spec s.now t 1001#u64
            by_cases hle : t.val + 1001 ≤ s.now.val
            · exact ⟨!LinkEffect.deferredBefore s s.now,
                by simp [h1001, hel, hle, LinkEffect.deferred_before_eq]⟩
            · exact ⟨false, by simp [h1001, hel, hle]⟩
        obtain ⟨expired, hexp_exec⟩ := hexp_comp
        by_cases hexp_t : expired = true
        · obtain ⟨_, s1, pop_owed_post⟩ :=
            pop_owed_spec s k hst hlen hk_lt
          have hpop := pop_owed_post.run
          have hs1_st := pop_owed_post.owed_start_lt
          have hs1_len := pop_owed_post.owed_len_dec
          have hs1_eq := pop_owed_post.frame
          have hpop_split := pop_owed_post.split
          have hpop_ring := pop_owed_post.ring
          have hs1_now : s1.now = s.now := by rw [hs1_eq]
          have hkn1 : knownNdCount s1 ≤ knownNdCount s := by
            unfold knownNdCount
            rw [hpop_ring, List.countP_append]
            conv_rhs => rw [hpop_split, List.countP_append, List.countP_cons]
            omega
          obtain ⟨s', hloop, hs'_eq, hst', hlen', hkn'⟩ :=
            ih s1 k hs1_st (by omega) (by omega) (by omega)
          refine ⟨s', ?_, by rw [hs'_eq, hs1_eq], hst', by omega, by omega⟩
          rw [discovery.Link.expire_anycast_owed_loop, ite_eq_left hlt]
          simp only [hidx, Std.bind_ok, array_as_ref_eq, hitem, hitem_c]
          have hstep_b : (do
              let expired_ ← match out.anycast_at with
                | When.Never => ok false
                | When.At t => do
                    let i ← nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64
                    let b ← elapsed s.now t i
                    if b then
                      let b1 ← Link.deferred_before Mem s s.now
                      ok (¬ b1)
                    else ok false
              if expired_ = true then do let (_, self1) ← Link.pop_owed Mem s k; discovery.Link.expire_anycast_owed_loop Mem self1 s.now 8#usize k
              else do let k1 ← k + 1#usize; discovery.Link.expire_anycast_owed_loop Mem s s.now 8#usize k1) =
              discovery.Link.expire_anycast_owed_loop Mem s1 s.now 8#usize k := by
            rw [hexp_exec, Std.bind_ok, ite_eq_left hexp_t, hpop, Std.bind_ok]; rfl
          exact hstep_b.trans (by rw [← hs1_now]; exact hloop)
        · have hexp_f : expired = false := by cases expired <;> simp at hexp_t ⊢
          obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
            (Usize.add_spec (x := k) (y := 1#usize) (usize_add1_bound (by omega)))
          have hk1_val : k1.val = k.val + 1 := by simpa using hk1v
          obtain ⟨s', hloop, hs'_eq, hst', hlen', hkn'⟩ :=
            ih s k1 hst hlen (by omega) (by omega)
          refine ⟨s', ?_, hs'_eq, hst', hlen', hkn'⟩
          rw [discovery.Link.expire_anycast_owed_loop, ite_eq_left hlt]
          simp only [hidx, Std.bind_ok, array_as_ref_eq, hitem, hitem_c]
          have hstep_b : (do
              let expired_ ← match out.anycast_at with
                | When.Never => ok false
                | When.At t => do
                    let i ← nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64
                    let b ← elapsed s.now t i
                    if b then
                      let b1 ← Link.deferred_before Mem s s.now
                      ok (¬ b1)
                    else ok false
              if expired_ = true then do let (_, self1) ← Link.pop_owed Mem s k; discovery.Link.expire_anycast_owed_loop Mem self1 s.now 8#usize k
              else do let k1_ ← k + 1#usize; discovery.Link.expire_anycast_owed_loop Mem s s.now 8#usize k1_) =
              discovery.Link.expire_anycast_owed_loop Mem s s.now 8#usize k1 := by
            rw [hexp_exec, Std.bind_ok, hexp_f]; simp only [Bool.false_eq_true, ↓reduceIte, hk1, Std.bind_ok]
          exact hstep_b.trans hloop
    · have hge : ¬ (k < s.owed_len) := hlt
      refine ⟨s, ?_, rfl, hst, le_refl _, le_refl _⟩
      rw [discovery.Link.expire_anycast_owed_loop, ite_eq_right hge]

theorem expire_anycast_owed_rank_post (s : ArrayLink) (hst : s.owed_start.val < 8)
    (hlen : s.owed_len.val ≤ 8) {s' : ArrayLink}
    (hexp : discovery.Link.expire_anycast_owed Mem s s.now = ok s') :
    s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } ∧
    coreWakeRank s' ≤ coreWakeRank s ∧
    wakeRank s' ≤ wakeRank s := by
  have hlen8 : s.owed.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Array.val_to_slice]
  obtain ⟨s_out, hloop, hs'_eq, -, -, hkn'⟩ :=
    expire_anycast_owed_loop_rank s.owed_len.val s 0#usize hst hlen (Nat.zero_le _) (by simp)
  have h_exec : discovery.Link.expire_anycast_owed Mem s s.now = ok s_out := by
    unfold discovery.Link.expire_anycast_owed
    simp only [array_as_ref_eq, Std.bind_ok, hlen8, hloop, uncurry_apply_pair]
  rw [h_exec, ok.injEq] at hexp; subst hexp
  have hcore_le : coreWakeRank s_out ≤ coreWakeRank s := by
    have hnd : s_out.nd = s.nd := by rw [hs'_eq]
    unfold coreWakeRank
    rw [hnd]; omega
  have hwake_le : wakeRank s_out ≤ wakeRank s := by
    have h1 := wakeRank_eq_core s_out
    have h2 := wakeRank_eq_core s
    have hnd : s_out.nd = s.nd := by rw [hs'_eq]
    have hdue : s_out.due = s.due := by rw [hs'_eq]
    have hnow : s_out.now = s.now := by rw [hs'_eq]
    have hpnd : pureNextDue s_out = pureNextDue s := by unfold pureNextDue; rw [hnd]
    have hpa : pureExactArpDue s_out = pureExactArpDue s := by unfold pureExactArpDue arpRetryAt; rw [hs'_eq]
    have harp : s_out.arp_due = s.arp_due := by rw [hs'_eq]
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
