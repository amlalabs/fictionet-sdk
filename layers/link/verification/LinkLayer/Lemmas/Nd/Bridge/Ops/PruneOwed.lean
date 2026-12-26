import LinkLayer.Effect.Discovery.Timers
import LinkLayer.Effect.Discovery.ResolveOwedNa
import LinkLayer.Effect.Discovery.DropOwedNaTo
import LinkLayer.Effect.Prepare
import LinkLayer.Inv.State.Builders
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Bridge.Base.CachePass
import LinkLayer.Lemmas.Nd.Bridge.Base.CleanAt
import LinkLayer.Lemmas.Nd.Bridge.Base.LiveRow
import LinkLayer.Lemmas.Nd.Bridge.Base.Quiescent
import LinkLayer.Lemmas.Nd.Bridge.Ops.Request
import LinkLayer.Lemmas.Nd.Core.DadTimer
import LinkLayer.Lemmas.Nd.Core.ExpireAnycastOwed
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.NeighbourTimer
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Core.PruneOwed
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Nd.Wire.NextDue
import LinkLayer.Lemmas.Progress.Encode
import LinkLayer.Lemmas.Progress.Weight
import LinkLayer.Lemmas.StationSend
import Library
import LinkLayer.Lemmas.U64
import LinkLayer.Effect.OweUp
import LinkLayer.Effect.PopOwed

/-! # ND Bridge: Instantiating `LinkLayerNdRecv.NdRecvDeps` and `LinkLayerTop.TopDeps` -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerReceive LinkLayerArp LinkLayerNdCore
open LinkLayerNdRecv LinkLayerProgress

set_option autoImplicit false

namespace LinkLayerNdBridge

/-- `prune_owed` preserves `HasActiveOrTentative`. -/
private theorem prune_owed_preserves_hasActiveOrTentative {c : _root_.Link.Calls.Config}
    {s s' : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (hpr : discovery.Link.prune_owed Mem s s.now = ok s')
    (hhat : HasActiveOrTentative s) :
    HasActiveOrTentative s' := by
  have hphase1 : ∃ s1 q1,
      (if s.now ≥ s.due then discovery.Link.timers Mem s s.now else ok s) = ok s1 ∧
      s1.now = s.now ∧ StateInv c s1 q1 ∧ HasActiveOrTentative s1 := by
    by_cases hdue : s.due ≤ s.now
    · obtain ⟨s1, _, q1, timers_post⟩ := LinkLayerNdCore.timers_spec inv
      have htim := timers_post.run
      have hs1_now := timers_post.now_eq
      have inv1 := timers_post.inv
      exact ⟨s1, q1, by rw [ite_eq_left hdue]; exact htim, hs1_now, inv1,
        timers_preserves_hasActiveOrTentative inv htim hhat
          (UScalar.eq_of_val_eq (Option.some.inj (inv1.maxOwedUp_eq.symm.trans inv.maxOwedUp_eq)))⟩
    · exact ⟨s, q, by rw [ite_eq_right hdue], rfl, inv, hhat⟩
  obtain ⟨s1, q1, hs1_exec, hs1_now, inv1, hhat1⟩ := hphase1
  obtain ⟨s2, _, q2, expire_anycast_owed_post⟩ := LinkLayerNdCore.expire_anycast_owed_spec inv1
  have hexp := expire_anycast_owed_post.run
  have hs2_eq := expire_anycast_owed_post.frame
  rw [LinkEffect.prune_owed_eq] at hpr
  rw [hs1_exec, Std.bind_ok, ← hs1_now, hexp, ok.injEq] at hpr
  subst hpr
  have hnow2 : s2.now = s1.now := by rw [hs2_eq]
  have hnd2 : s2.nd = s1.nd := by rw [hs2_eq]
  have hup2 : s2.upward_notices = s1.upward_notices := by rw [hs2_eq]
  have hol2 : s2.owed_up_len = s1.owed_up_len := by rw [hs2_eq]
  rcases hhat1 with h1 | ⟨j, hj8, n, hn_get, hnz, hlive⟩ | ⟨i, hi, o, ho, ht⟩
  · exact Or.inl (by rw [hol2]; exact h1)
  · exact Or.inr (Or.inl ⟨j, hj8, n, by rw [hnd2]; exact hn_get,
      hnz, (IsLiveActive.of_same ⟨hnz, hlive⟩ hnow2 (by rw [hnd2]) (by rw [hnd2]) (by rw [hnd2])).2⟩)
  · exact Or.inr (Or.inr ⟨i, by rw [hnd2]; exact hi, o,
      by rw [hnd2]; exact ho,
      by simpa [IsLiveTentative, hnow2, hnd2, hup2] using ht⟩)

/-- `linkLayer.prepare s s.now = ok (none, s'')` preserves `StateInv` (modulo `q''`) and `HasActiveOrTentative`
and gives `∃ w, linkLayer.wake s'' = ok w ∧ w.val ≠ U64.max`. -/
theorem prepare_none_wake_ne_max_of_hasActiveOrTentative {c : _root_.Link.Calls.Config}
    {s s'' : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (hhat : HasActiveOrTentative s)
    (hprep : linkLayer.prepare s s.now = ok (none, s'')) :
    ∃ w : U64, linkLayer.wake s'' = ok w ∧ w.val ≠ U64.max := by
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s s.now = ok (none, s'') at hprep
  have run := (LinkEffect.prepare_effect Mem s s.now none s'').mp hprep
  have hng : ¬ (callNow s.now > s.now) := not_callNow_gt (Nat.min_le_left _ _)
  have hadv : fictionet_layer_link.Link.advance Mem s s.now = ok s := by
    rw [advance_spec]; simp only [hng, ↓reduceIte]
  -- Phase 1: `timers`
  have hphase1 : ∃ s2 q2,
      LinkEffect.PrepareTimers Mem s s2 ∧
      s2.now = s.now ∧ StateInv c s2 q2 ∧ HasActiveOrTentative s2 := by
    by_cases hdue : s.due ≤ s.now
    · obtain ⟨s2, _, q2, timers_post⟩ := LinkLayerNdCore.timers_spec inv
      have htim := timers_post.run
      have hs2_now := timers_post.now_eq
      have inv2 := timers_post.inv
      exact ⟨s2, q2, .due hdue htim, hs2_now, inv2,
        timers_preserves_hasActiveOrTentative inv htim hhat
          (UScalar.eq_of_val_eq (Option.some.inj (inv2.maxOwedUp_eq.symm.trans inv.maxOwedUp_eq)))⟩
    · exact ⟨s, q, .early hdue, rfl, inv, hhat⟩
  obtain ⟨s2, q2, hs2_exec, hs2_now, inv2, hhat2⟩ := hphase1
  -- Phase 2: `prune_owed`
  have hphase2 : ∃ s3 q3,
      LinkEffect.PreparePrune Mem s2 s.now s3 ∧
      s3.now = s.now ∧ StateInv c s3 q3 ∧ HasActiveOrTentative s3 := by
    by_cases hpos : s2.owed_len > 0#usize
    · obtain ⟨s3, _, q3, prune_owed_post⟩ := LinkLayerNdCore.prune_owed_spec inv2
      have hpr := prune_owed_post.run
      have hs3_now := prune_owed_post.now_eq
      have inv3 := prune_owed_post.inv
      exact ⟨s3, q3, .owed hpos (by rw [← hs2_now]; exact hpr), hs3_now.trans hs2_now, inv3,
        prune_owed_preserves_hasActiveOrTentative inv2 hpr hhat2⟩
    · exact ⟨s2, q2, .empty hpos, hs2_now, inv2, hhat2⟩
  obtain ⟨s3, q3, hs3_exec, hs3_now, inv3, hhat3⟩ := hphase2
  have settle : LinkEffect.PrepareSettle Mem s s.now s s2 s3 :=
    { advance := hadv, timers := hs2_exec, prune := hs3_exec }
  have hhat_due {s' : ArrayLink} (d : U64) (h : HasActiveOrTentative s') :
      HasActiveOrTentative { s' with due := d } := by
    rcases h with h1 | ⟨j, hj8, n, hn, hnz, hlive⟩ | ⟨i, hi, o, ho, ht⟩
    · exact .inl h1
    · exact .inr (.inl ⟨j, hj8, n, hn, hnz, (IsLiveActive.of_same (s' := { s' with due := d }) ⟨hnz, hlive⟩ rfl rfl rfl rfl).2⟩)
    · exact .inr (.inr ⟨i, hi, o, ho, ht⟩)
  by_cases hheld : LinkEffect.deferredAt s3.deferred s3.now = true
  · obtain ⟨-, held⟩ := run.held_of settle hheld
    rcases held.eq_or_due with h | ⟨len, d, -, -, -, -, hd, h⟩
    · rw [h]; exact wake_ne_max_of_hasActiveOrTentative inv3 hhat3
    · obtain ⟨d', hd', hdb, -⟩ := LinkLayerNdCore.next_due_spec s3 inv3.own_len_le
      rw [hd, ok.injEq] at hd'; subst hd'
      rw [h]; exact wake_ne_max_of_hasActiveOrTentative (inv3.with_due hdb) (hhat_due d hhat3)
  have hdef : LinkEffect.deferredAt s3.deferred s3.now = false := by simpa using hheld
  by_cases hreq_eq : s3.owed_len = 0#usize
  · -- Both branches (`s.now ≥ s3.due` and `¬ s.now ≥ s3.due`) end with optional `due := next_due` + optional `request_header = none`!
    -- Helper: finishing from any `s4` with `StateInv c s4 q3` and `HasActiveOrTentative s4`
    have hfinish : ∀ (s4 : ArrayLink), StateInv c s4 q3 → HasActiveOrTentative s4 →
        LinkEffect.deferredAt s4.deferred s4.now = false →
        LinkEffect.PrepareArp Mem s.now s4 none s'' →
        ∃ w : U64, linkLayer.wake s'' = ok w ∧ w.val ≠ U64.max := by
      intro s4 inv4 hhat4 hdef4 htail
      by_cases harp : s.now < s4.arp_due
      · obtain ⟨-, rfl⟩ := htail.quiet_of harp; exact wake_ne_max_of_hasActiveOrTentative inv4 hhat4
      · have htail := htail.request_of harp
        have hreq_none := request_header_none_exact inv4 htail
        have hs''_eq := hreq_none.fields
        have hquiet_s'' := hreq_none.quiet
        have hw := wake_eval s'' (by rw [hs''_eq]; exact hdef4)
        have hs4_due_lt : s4.owed_up_len.val > 0 ∨ s4.due.val < U64.max := by
          have tested {i : Nat} (hi : i < s4.nd.own_len.val) {o : nd.Own} (ho : s4.nd.own.val[i]? = some o)
              (htent : o.state = .Tentative) : s4.due.val < U64.max := by
            have hdb := inv4.due_bound.2.1 i hi o ho htent
            have hdad := inv4.own_dad_inv i hi o ho htent
            have hlt : o.deadline.val < U64.max := by
              have hle1 : o.dad.sent.val ≤ 1 := hdad.sent_le
              by_cases hs0 : o.dad.sent.val = 0
              · rw [(hdad.unsent hs0).2]; unfold activeAt; have := u64_max_nat; omega
              · rw [(hdad.sent_once (by omega)).2.2]; unfold activeAt; have := u64_max_nat; omega
            omega
          rcases hhat4 with hup | ⟨j, hj8, n, hn_get, hnz, hlive⟩ | ⟨i, hi, o, ho, htent⟩
          · exact Or.inl hup
          · right
            have hn := List.mem_of_getElem? hn_get
            have hdb := inv4.due_bound.2.2.1 n hn hnz
            rcases hlive with ⟨hfl, _⟩ | ⟨hnf, hlive⟩
            · have := (inv4.cache_failed n hn hnz hfl).2.2; omega
            · have hact : n.entry.reach = .Incomplete ∨ n.entry.reach = .Delay ∨ n.entry.reach = .Probe :=
                hlive.imp_right (.imp And.left And.left)
              by_cases hwn : n.want_ns = .Nothing
              · have hdl := (inv4.cache_fields n hn hnz).deadline_eq hnf
                have hlt : n.deadline.val < U64.max := by
                  rw [hdl]; unfold cacheDeadline
                  rcases hact with h | h | h <;> simp only [h, hwn] <;> (unfold activeAt; have := u64_max_nat; omega)
                omega
              · have hwn_le := hdb.2 hwn
                by_cases waits : awaitsTest s4.nd
                · obtain ⟨-, o, member, tests⟩ := waits
                  obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem member
                  have inside' : i < s4.nd.own_len.val := by simp at inside; omega
                  exact tested inside' (by rw [← List.getElem?_take_of_lt inside', List.getElem?_eq_getElem inside]) tests
                · have := u64_max_nat
                  rw [nsDueAt_sends waits, activeAt] at hwn_le
                  omega
          · exact Or.inr (tested hi ho htent.1)
        refine ⟨_, hw, ?_⟩
        split_ifs with h1 h2
        · have h0 : (0#u64).val = 0 := rfl; have := u64_max_nat; omega
        · have hdue_eq : s''.due = s4.due := by rw [hs''_eq]
          have hs''_up0 : s''.owed_up_len.val = 0 := by
            simp only [Bool.or_eq_true, not_or] at h1
            have hng : ¬ (s''.owed_up_len > 0#usize) := fun h => h1.2 (decide_eq_true h)
            have : ¬ (0 < s''.owed_up_len.val) := fun h => hng h
            omega
          have hup_eq : s''.owed_up_len = s4.owed_up_len := by rw [hquiet_s'' hs''_up0]
          have hup0 : s4.owed_up_len.val = 0 := by rw [← hup_eq]; exact hs''_up0
          have hlt_due : s4.due.val < U64.max := hs4_due_lt.elim (fun h => by omega) id
          have : s''.arp_due.val < s''.due.val := h2; rw [hdue_eq] at this; omega
        · have hdue_eq : s''.due = s4.due := by rw [hs''_eq]
          have hs''_up0 : s''.owed_up_len.val = 0 := by
            simp only [Bool.or_eq_true, not_or] at h1
            have hng : ¬ (s''.owed_up_len > 0#usize) := fun h => h1.2 (decide_eq_true h)
            have : ¬ (0 < s''.owed_up_len.val) := fun h => hng h
            omega
          have hup_eq : s''.owed_up_len = s4.owed_up_len := by rw [hquiet_s'' hs''_up0]
          have hup0 : s4.owed_up_len.val = 0 := by rw [← hup_eq]; exact hs''_up0
          have hlt_due : s4.due.val < U64.max := hs4_due_lt.elim (fun h => by omega) id
          rw [hdue_eq]; omega
    by_cases hdue3 : s.now ≥ s3.due
    · obtain ⟨len, _, _, _, _, nd_ready_len_post⟩ := LinkLayerNdWire.nd_ready_len_spec s3 s.now inv3.own_len_le
      have hlen := nd_ready_len_post.len_run
      by_cases hpos : len > 0#usize
      · cases (run.nd_of settle hdef hreq_eq hdue3 hlen hpos).1
      · obtain ⟨d4, hd4, hd4_bound, -⟩ := LinkLayerNdCore.next_due_spec s3 inv3.own_len_le
        let s4 : ArrayLink := { s3 with due := d4 }
        have inv4 : StateInv c s4 q3 :=
          inv3.with_due hd4_bound
        exact hfinish s4 inv4 (hhat_due d4 hhat3) hdef (run.due_of settle hdef hreq_eq hdue3 hlen hpos hd4)
    · exact hfinish s3 inv3 hhat3 hdef (run.idle_of settle hdef hreq_eq hdue3)
  · -- The owed-frame branch answers a header, never `none`.
    exact absurd (run.owed_len_of_none settle hdef) hreq_eq

/-- What `timers_preserves_inactive` gives about `nb1`. -/
structure TimersPreservesInactivePost (s1 : ArrayLink) (k : Nat) (nb : nd.Neighbour6) (nb1 : fictionet_layer_link.nd.Neighbour6) : Prop where
  slot : s1.nd.cache.val[k]? = some nb1
  address_eq : nb1.address = nb.address
  failed_eq : nb1.failed = false
  reach : (nb1.entry.reach = .Stale ∨ nb1.entry.reach = .Reachable)

/-- `timers` preserves any live `.Stale` or `.Reachable` neighbor cache entry at its slot. -/
theorem timers_preserves_inactive {c : _root_.Link.Calls.Config}
    {s s1 : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (htim : discovery.Link.timers Mem s s.now = ok s1)
    {k : Nat} (hk8 : k < 8) {nb : nd.Neighbour6}
    (hnb : s.nd.cache.val[k]? = some nb)
    (hn_live : nb.failed = false)
    (hstale : nb.entry.reach = .Stale ∨ nb.entry.reach = .Reachable) :
    ∃ nb1, TimersPreservesInactivePost s1 k nb nb1 := by
  obtain ⟨s0, _, q0, timers_loop0_quiescent_post⟩ :=
    timers_loop0_quiescent s.nd.own_len.val inv 0#usize (Nat.zero_le _) (by simp)
  have hl0 := timers_loop0_quiescent_post.run
  have hs0_eq := timers_loop0_quiescent_post.frame
  have inv0 := timers_loop0_quiescent_post.inv
  have hs0_now : s0.now = s.now := by rw [hs0_eq]
  have hs0_cache : s0.nd.cache = s.nd.cache := by rw [hs0_eq]
  obtain ⟨s2, hl1, pass⟩ := timers_loop1_pass 8 (cachePure_of_stateInv inv0) 0#usize (by decide)
  have hcp2 := pass.cache_pure
  have limit : s2.upward_notices.val ≤ 32 := by
    rw [pass.notices_eq, hs0_eq]
    exact inv.upward_notices_le.trans (by decide)
  obtain ⟨n3, loop2⟩ := timers_loop2_pure 2 s2 s0.now 0#usize (by decide) rfl
    hcp2.owed_up_start_lt hcp2.owed_up_len_le limit hcp2.router_next_lt
  obtain ⟨_, due_run, -, -⟩ := LinkLayerNdCore.next_due_spec n3
    (by rw [loop2.own_len_eq]; exact hcp2.own_len_le)
  rw [LinkEffect.timers_of_steps Mem hl0 (hs0_now ▸ hl1) (hs0_now ▸ loop2.run) due_run, ok.injEq] at htim
  subst s1
  obtain ⟨nb1, hnb1, hnb1a, hnb1l, hnb1r⟩ := pass.inactive k nb (Nat.zero_le _) hk8 (hs0_cache ▸ hnb) hn_live hstale
  exact ⟨nb1, by change n3.nd.cache.val[k]? = some nb1; rwa [loop2.cache_eq], hnb1a, hnb1l, hnb1r⟩

def HasHole (cache : Std.Array nd.Neighbour6 8#usize) : Prop :=
  ∃ j < 8, ∃ n, cache.val[j]? = some n ∧ n.address = 0#u128

def HasInc (cache : Std.Array nd.Neighbour6 8#usize) : Prop :=
  ∃ j < 8, ∃ n, cache.val[j]? = some n ∧ n.address ≠ 0#u128 ∧ n.failed = false ∧ n.entry.reach = .Incomplete

def NotExpiredProbe (now retrans : U64) (n : nd.Neighbour6) : Prop :=
  n.address ≠ 0#u128 → n.failed = false → n.entry.reach = .Probe → n.want_ns = .Nothing → n.deadline ≤ now →
  n.sent.val < 3 ∨ now.val < n.since.val + retrans.val

theorem queue_up_preserves_nd_now {s s' : ArrayLink} {b : Bool} {item : OwedUp} {limit : Usize}
    (h : Link.queue_up Mem s item limit = ok (b, s')) :
    s'.nd = s.nd ∧ s'.now = s.now ∧ s'.due = s.due := by
  have keep := LinkEffect.queue_up_keeps_parts Mem h
  exact ⟨keep.nd, keep.now, keep.due⟩

theorem owe_up_preserves_nd_now {s s' : ArrayLink} {b : Bool} {item : OwedUp}
    (h : Link.owe_up Mem s item = ok (b, s')) :
    s'.nd = s.nd ∧ s'.now = s.now ∧ s'.due = s.due :=
  queue_up_preserves_nd_now ((LinkEffect.owe_up_run Mem).mp h)

theorem pop_owed_preserves_nd_now {s s' : ArrayLink} {item : Owed} {k : Usize}
    (hpop : Link.pop_owed Mem s k = ok (item, s')) :
    s'.nd = s.nd ∧ s'.now = s.now ∧ s'.due = s.due ∧ s'.owed_len.val + 1 = s.owed_len.val := by
  have keep := LinkEffect.pop_owed_keeps_parts Mem hpop
  exact ⟨keep.nd, keep.now, keep.due, LinkEffect.pop_owed_len Mem hpop⟩

theorem drop_owed_na_to_preserves_nd_now {s s' : ArrayLink} {dst : U128}
    (h : discovery.Link.drop_owed_na_to Mem s dst = ok s') :
    s'.nd = s.nd ∧ s'.now = s.now ∧ s'.due = s.due := by
  have kept := LinkEffect.drop_owed_na_to_keeps_parts Mem h
  exact ⟨kept.nd, kept.now, kept.due⟩

theorem resolve_owed_na_preserves_nd_now {s s' : ArrayLink} {now : U64} {dst : U128} {en : nd.Entry}
    (h : discovery.Link.resolve_owed_na Mem s now dst en = ok s') :
    s'.nd = s.nd ∧ s'.now = s.now ∧ s'.due = s.due := by
  have kept := LinkEffect.resolve_owed_na_keeps_parts Mem h
  exact ⟨kept.nd, kept.now, kept.due⟩

end LinkLayerNdBridge
