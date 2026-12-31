import LinkLayer.Inv.State.NsLate
import LinkLayer.Lemmas.WakeProgress.PruneOwed
import LinkLayer.Lemmas.Nd.Wire.Write

/-! # Nothing overdue the time after a "later" at the link's time

After the layer below answered "later" at the link's time, every frame
owed then is moved to the next time (`NdState.Moved`): a Duplicate Address
Detection solicitation and an anycast advertisement always, a solicitation
when an address was assigned at the "later". A solicitation recorded with no
address is due no earlier than the link's time (`NsLate`), so not overdue the
time after. The timers with no frame (a test's end, the Neighbor Cache, the
routers) have nothing to do (`Settled`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdBridge LinkLayerNdCore LinkLayerProgress
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerWakeProgress

variable {lm : _root_.Link.Calls.LinkMemory}

/-- After a "later" at the link's time nothing is overdue at the next time, under any slack, when a solicitation put off
with no address assigned waits for an address test or is due, with the slack, after the link's time. -/
theorem not_overdue_next_of_held_under {c : _root_.Link.Calls.Config} {s : lm.State} {slack : Nat}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (late : q.nd.deferrals s.now.val = some false → ¬ q.nd.AwaitsTest →
      ∀ p ∈ q.nd.owedNs, s.now.val < nsDue q.nd p.1 + slack)
    (hnoa : q.nd.deferrals s.now.val = some false → ¬ ∃ a, q.nd.assignedUnicast a = true)
    (hdef : (q.nd.deferrals s.now.val).isSome)
    (settled : Settled s) (room : ∀ n ∈ s.nd.cache.val, isPendingNd n = true → s.owed_up_len.val < s.owed_up.val.length) :
    ¬ q.nd.Overdue { c with timerSlack := slack } (s.now.val + 1) := by
  have hvars := inv.vars_eq
  have hret_eq : q.nd.vars.retransTimer = s.nd.retrans_ms.val := by rw [hvars]
  have htr1 : c.transmits = 1 := by rw [inv.transmits_eq, inv.dad_one]; rfl
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hdef
  have hb' : q.nd.deferrals (s.now.val + 1 - 1) = some b := by simpa using hb
  rintro ⟨-, ⟨a, d, htest, hcase⟩ | ⟨a, en, hc, hcase⟩ | ⟨a, act, hmem, hns_case⟩ | ⟨sol, hsol, hany, hready, hlt, hmv⟩ | ⟨a, d, hrt, hlt⟩⟩
  · -- Case 1: tentative address DAD timer
    unfold _root_.Link.Calls.NdState.test at htest
    rw [List.findSome?_eq_some_iff] at htest
    obtain ⟨l₁, ox, l₂, hown_eq, hox, -⟩ := htest
    have hox_mem : ox ∈ q.nd.own := by rw [hown_eq]; simp
    rw [inv.own_eq, List.mem_filterMap] at hox_mem
    obtain ⟨o, ho_take, ho_eq⟩ := hox_mem
    obtain ⟨i, hi_len, ho_get⟩ : ∃ i < s.nd.own_len.val, s.nd.own.val[i]? = some o := by
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ho_take
      have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
      have hown_le := inv.own_len_le
      have hi1 : i < s.nd.own_len.val := by simp only [List.length_take] at hi; omega
      have hi2 : i < s.nd.own.val.length := by omega
      refine ⟨i, hi1, ?_⟩
      rw [List.getElem?_eq_getElem hi2]
      rw [List.getElem_take] at hget
      exact congrArg some hget
    cases hst : o.state with
    | Tentative =>
      simp only [hst, Option.some.injEq] at ho_eq; subst ho_eq
      simp only at hox
      split at hox
      · rename_i haeq
        simp only [Option.some.injEq] at hox; subst hox
        have hsent1 := (inv.own_dad_inv i hi_len o ho_get hst).sent_once
        rcases hcase with ⟨-, hlt2, hmv⟩ | ⟨heq1, hlt2⟩
        · exact hmv ⟨b, hb', by omega, trivial⟩
        · have hs1 : o.dad.sent.val = 1 := by dsimp only at heq1; omega
          have hlt_last := settled.quiescent.1 i hi_len o ho_get hst hs1
          obtain ⟨hdt, -, -⟩ := hsent1 hs1
          rw [← haeq, hdt] at hlt2
          simp only [List.getLast?_singleton, Option.getD_some] at hlt2
          rw [hret_eq] at hlt2; omega
      · cases hox
    | Assigned =>
      simp only [hst, Option.some.injEq] at ho_eq; subst ho_eq
      simp only at hox; split at hox <;> cases hox
    | Duplicate => simp [hst] at ho_eq
  · -- Case 2: Neighbor Cache entry timer
    rw [inv.cache_eq] at hc
    cases hfind : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a)) with
    | none => rw [hfind] at hc; cases hc
    | some n =>
      rw [hfind] at hc
      have hlive : n.failed = false := by
        cases hfl : n.failed
        · rfl
        · simp [hfl] at hc
      simp only [Option.bind_some, hlive, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hc; subst hc
      have hn_mem := List.mem_of_find?_eq_some hfind
      have hn_pred := List.find?_some hfind
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hn_pred
      obtain ⟨hnz, haeq⟩ := hn_pred
      have n_cf := inv.cache_fields n hn_mem hnz
      have hwn_reach := n_cf.want_ns_sent
      obtain ⟨hc_del, hc_ip⟩ := settled.waits inv room hn_mem hnz hlive
      rcases hcase with ⟨hr, hlt⟩ | ⟨hr, hnotM, hnotU, hlt⟩
      · cases hnr : n.entry.reach <;> simp [readEntry, readReach, hnr] at hr
        have hlt_d := hc_del hnr
        have hdp : delayFirstProbeTime = 5000 := rfl
        rw [← haeq, ← n_cf.settled_since hlive (by simp [hnr]), hdp] at hlt; omega
      · have hwn : n.want_ns = .Nothing := by
          have hbz : (n.address == 0#u128) = false := beq_false_of_ne hnz
          cases hwn' : n.want_ns with
          | Nothing => rfl
          | Multicast =>
            have hmem_f : (a, Action.multicastNs) ∈
                s.nd.cache.val.filterMap (fun n =>
                  if n.address == 0#u128 then none
                  else (readSolicit n.want_ns).map (ip6Of n.address, ·)) := by
              rw [List.mem_filterMap]; exact ⟨n, hn_mem, by simp [hbz, hwn', readSolicit, haeq]⟩
            exact absurd (inv.owedNs_perm.mem_iff.mpr hmem_f) hnotM
          | Unicast =>
            have hmem_f : (a, Action.unicastNs) ∈
                s.nd.cache.val.filterMap (fun n =>
                  if n.address == 0#u128 then none
                  else (readSolicit n.want_ns).map (ip6Of n.address, ·)) := by
              rw [List.mem_filterMap]; exact ⟨n, hn_mem, by simp [hbz, hwn', readSolicit, haeq]⟩
            exact absurd (inv.owedNs_perm.mem_iff.mpr hmem_f) hnotU
        cases hnr : n.entry.reach <;> simp [readEntry, readReach, hnr] at hr
        · have hlt_r := hc_ip (Or.inl hnr) hwn
          rw [← haeq, ← n_cf.since_eq hlive hwn, hret_eq] at hlt; omega
        · have hlt_r := hc_ip (Or.inr hnr) hwn
          rw [← haeq, ← n_cf.since_eq hlive hwn, hret_eq] at hlt; omega
  · -- Case 3: owedNs, moved when an address was assigned at the "later",
    -- else due no earlier than the link's time (`NsLate` or three-`RetransTimer` bound)
    rcases hns_case with ⟨sends, hlt, hmv⟩ | ⟨hlt, hmv⟩
    · cases b with
      | true => exact hmv ⟨true, hb', by omega, rfl⟩
      | false =>
        have hdue := late hb sends (a, act) hmem
        unfold LinkLayerProgress.nsDue at hdue
        dsimp only at hdue hlt
        omega
    · cases b with
      | true => exact hmv ⟨true, hb', by omega, rfl⟩
      | false =>
        have hmem_f := inv.owedNs_perm.mem_iff.mp hmem
        rw [List.mem_filterMap] at hmem_f
        obtain ⟨n, hn_mem, hn_eq⟩ := hmem_f
        by_cases hnz : n.address = 0#u128
        · simp [hnz] at hn_eq
        · have hbz : (n.address == 0#u128) = false := beq_false_of_ne hnz
          simp only [hbz, Bool.false_eq_true, ↓reduceIte] at hn_eq
          have hwn : n.want_ns ≠ .Nothing := fun h => by rw [h] at hn_eq; cases hn_eq
          have haeq : ip6Of n.address = a := by
            cases h : n.want_ns <;> rw [h] at hn_eq <;> simp [readSolicit] at hn_eq
            · exact hn_eq.1
            · exact hn_eq.1
          have hlive := live_of_want inv hn_mem hnz hwn
          obtain ⟨hwait_eq, hbase_eq, hwr_le⟩ := inv.unsendable_facts hn_mem hnz hlive hwn
          have h3 : maxMulticastSolicit = 3 := rfl
          dsimp only at hlt; rw [h3, hret_eq, ← haeq, ← hbase_eq] at hlt
          by_cases hwaits : q.nd.AwaitsTest
          · have hlt_t := settled.unready_tentative inv room (inv.awaitsTest_iff.mpr hwaits) hn_mem hnz hwn
            rw [hwait_eq] at hlt_t
            omega
          · have hsrc_eq := assigned_source_eq s.nd inv.own_len_le
            have hsrc0 : sourceIn (s.nd.own.val.take s.nd.own_len.val) = 0#u128 := by
              by_contra hne
              exact hnoa hb ⟨_, (LinkLayerNdWire.assigned_source_iff_assigned inv hsrc_eq).1 hne⟩
            have hlate := (spaced_iff hnz hwn).mpr
              (settled.unready inv room (hsrc0 ▸ hsrc_eq) (inv.awaitsTest_iff.not.mpr hwaits) hn_mem hnz)
            have hlt_w : s.now.val < whenReady n.ns_spaced_from s.nd.retrans_ms.val := by
              cases hsp : n.ns_spaced_from with
              | Never => simp [hsp] at hlate
              | At t0 =>
                simp only [hsp] at hlate
                by_cases hpos : 0 < n.sent.val
                · obtain ⟨t1, ht1, hlast⟩ := (inv.cache_unsendable n hn_mem hnz hlive).sent_pos_spaced hpos
                  rw [hsp] at ht1; obtain rfl := When.At.inj ht1
                  rw [hlast] at hlt
                  simp only [Option.getD_some] at hlt
                  simp only [whenReady]
                  omega
                · have hbase_s : unsendableBaseVal n = n.since.val := by
                    unfold unsendableBaseVal; simp [hpos]
                  have hll := inv.cache_spaced_le_since n hn_mem hnz t0 hsp
                  rw [hbase_s] at hlt
                  simp only [whenReady]
                  omega
            omega
  · -- Case 4: an owed advertisement, moved by the "later" at the link's time
    exact hmv ⟨b, hb', by omega, trivial⟩
  · -- Case 5: a default router, alive at `s.now`
    rw [inv.routers_eq] at hrt
    cases hf : s.nd.routers.val.find? (fun r => r.address != 0#u128 && decide (ip6Of r.address = a)) with
    | none => rw [hf] at hrt; cases hrt
    | some r =>
      rw [hf] at hrt; simp only [Option.map_some, Option.some.injEq] at hrt
      have hr_mem := List.mem_of_find?_eq_some hf
      have hp := List.find?_some hf
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp
      have hal := settled.quiescent.2.2 r hr_mem hp.1
      omega

/-- The same under the slack of the configuration. -/
theorem not_overdue_next_of_held {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (late : NsLate s q)
    (hnoa : q.nd.deferrals s.now.val = some false → ¬ ∃ a, q.nd.assignedUnicast a = true)
    (hdef : (q.nd.deferrals s.now.val).isSome)
    (settled : Settled s) (room : ∀ n ∈ s.nd.cache.val, isPendingNd n = true → s.owed_up_len.val < s.owed_up.val.length) :
    ¬ q.nd.Overdue c (s.now.val + 1) :=
  not_overdue_next_of_held_under (slack := c.timerSlack) inv
    (fun none_ sends p owed => by have := late none_ sends p owed; have := inv.timerSlack_eq; omega)
    hnoa hdef settled room

end LinkLayerWakeProgress
