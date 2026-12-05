import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Bridge.Base.Apply6
import LinkLayer.Lemmas.Nd.Bridge.Base.CleanAt
import LinkLayer.Lemmas.Nd.Bridge.Base.LiveRow
import LinkLayer.Lemmas.Nd.Bridge.Base.Quiescent
import LinkLayer.Lemmas.Nd.Core.ExpireAnycastOwed
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.NeighbourTimer
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Core.Query
import LinkLayer.Lemmas.Nd.Core.Router
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Nd.Core.WithDest
import LinkLayer.Lemmas.Nd.Recv.Deps
import LinkLayer.Lemmas.Nd.Recv.SilentAt
import LinkLayer.Lemmas.Nd.Wire.Octets
import LinkLayer.Lemmas.StationSend
import LinkLayer.Record.Clause.Calls

/-! # ND Bridge: Instantiating `LinkLayerNdRecv.NdRecvDeps` and `LinkLayerTop.TopDeps`

This file: `timers_quiescent_full`, `ndRecvDeps`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerReceive LinkLayerArp LinkLayerNdWire LinkLayerNdCore
open LinkLayerNdRecv LinkLayerProgress

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerNdBridge

attribute [local instance] LinkLayerNdBridge.instDecidableEqSolicit_linkLayer
attribute [local instance] LinkLayerNdBridge.instDecidableEqRouters_linkLayer
attribute [local instance] LinkLayerNdBridge.instDecidableEqQueued_linkLayer
attribute [local instance] LinkLayerNdBridge.instDecidableEqReach_linkLayer

/-- Clearing a single due failed row (`n.failed = true ∧ n.deadline ≤ s.now`) to `NO_NEIGHBOUR6`
with `ns_unheld := whenMax s.nd.ns_unheld n.ns_spaced_from` preserves `StateInv c s' q` with
zero RFC steps (same `q`). -/
private theorem clear_due_failed_slot_stateInv {c : _root_.Link.Calls.Config}
    {s s' : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (place : Nat) (hpl8 : place < 8) (n : nd.Neighbour6)
    (hn_get : s.nd.cache.val[place]? = some n) (hnz : n.address ≠ 0#u128)
    (hfl : n.failed = true) (hdue : n.deadline.val ≤ s.now.val)
    (hs'_eq : s' = { s with nd := { s.nd with cache := s'.nd.cache, ns_unheld := whenMax s.nd.ns_unheld n.ns_spaced_from } })
    (hc_val : s'.nd.cache.val = s.nd.cache.val.set place nd.NO_NEIGHBOUR6) :
    StateInv c s' q := by
  have hn_mem : n ∈ s.nd.cache.val := List.mem_of_getElem? hn_get
  have hcf := inv.cache_fields n hn_mem hnz
  have hfailed := inv.cache_failed n hn_mem hnz hfl
  have hwn0 : n.want_ns = .Nothing := hfailed.2.1
  have hs'_nd : s'.nd = { s.nd with cache := s'.nd.cache, ns_unheld := whenMax s.nd.ns_unheld n.ns_spaced_from } := by rw [hs'_eq]
  have hs'_now : s'.now = s.now := by rw [hs'_eq]
  have huniq : ∀ j < 8, j ≠ place → ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ 0#u128 → nb.address ≠ n.address :=
    fun j hj hne nb hnb hnbz => inv.cache_nodup j place hj hpl8 hne nb n hnb hn_get hnbz hnz
  have hwhenMax_ge_l : ∀ w1 w2 u, w1 = .At u → ∃ u', whenMax w1 w2 = .At u' ∧ u.val ≤ u'.val := by
    intro w1 w2 u hw1; subst hw1
    cases w2 with
    | Never => exact ⟨u, rfl, le_refl _⟩
    | At v =>
      dsimp only [whenMax]
      split_ifs with h
      · exact ⟨u, rfl, le_refl _⟩
      · exact ⟨v, rfl, by omega⟩
  have hwhenMax_ge_r : ∀ w1 w2 u, w2 = .At u → ∃ u', whenMax w1 w2 = .At u' ∧ u.val ≤ u'.val := by
    intro w1 w2 u hw2; subst hw2
    cases w1 with
    | Never => exact ⟨u, rfl, le_refl _⟩
    | At v =>
      dsimp only [whenMax]
      split_ifs with h
      · exact ⟨v, rfl, by omega⟩
      · exact ⟨u, rfl, le_refl _⟩
  have hwhenMax_le : ∀ u, whenMax s.nd.ns_unheld n.ns_spaced_from = .At u → u.val ≤ s.now.val := by
    intro u hu
    cases h1 : s.nd.ns_unheld with
    | Never =>
      rw [h1] at hu
      cases h2 : n.ns_spaced_from with
      | Never => rw [h2] at hu; simp [whenMax] at hu
      | At v => rw [h2] at hu; simp only [whenMax, When.At.injEq] at hu; subst hu; exact hcf.2.2.2.2.2.2.2.2.2 v h2
    | At v1 =>
      rw [h1] at hu
      cases h2 : n.ns_spaced_from with
      | Never => rw [h2] at hu; simp only [whenMax, When.At.injEq] at hu; subst hu; exact inv.ns_unheld_le v1 h1
      | At v2 =>
        rw [h2] at hu; dsimp only [whenMax] at hu
        split_ifs at hu with hge
        · cases hu; exact inv.ns_unheld_le _ h1
        · cases hu; exact hcf.2.2.2.2.2.2.2.2.2 _ h2
  refine
    { inv with
      medium := by rw [hs'_eq]; exact inv.medium
      station_hw := by rw [hs'_eq]; exact inv.station_hw
      station_mac := by rw [hs'_eq]; exact inv.station_mac
      station_timeout := by rw [hs'_eq]; exact inv.station_timeout
      station_broadcasts := by rw [hs'_eq]; exact inv.station_broadcasts
      keep_ms_eq := by rw [hs'_eq]; exact inv.keep_ms_eq
      transmits_eq := by rw [hs'_nd]; exact inv.transmits_eq
      dad_one := by rw [hs'_nd]; exact inv.dad_one
      loopback_s := by rw [hs'_nd]; exact inv.loopback_s
      clock_eq := by rw [hs'_eq]; exact inv.clock_eq
      addrs4_len := by rw [hs'_eq]; exact inv.addrs4_len
      addrs4_nodup := by rw [hs'_eq]; exact inv.addrs4_nodup
      addrs4_eq := by rw [hs'_eq]; exact inv.addrs4_eq
      nb_nodup := by rw [hs'_eq]; exact inv.nb_nodup
      nb_resolved_in_table := by rw [hs'_eq]; exact inv.nb_resolved_in_table
      table_in_nb := by rw [hs'_eq]; exact inv.table_in_nb
      table_pro := by rw [hs'_eq]; exact inv.table_pro
      asked_bound := by rw [hs'_eq]; exact inv.asked_bound
      nb_asked_le := by rw [hs'_eq]; exact inv.nb_asked_le
      nb_want_unicast := by rw [hs'_eq]; exact inv.nb_want_unicast
      nb_arp_unresolved_wanted := by rw [hs'_eq]; exact inv.nb_arp_unresolved_wanted
      nb_arp_attempts := by rw [hs'_eq]; exact inv.nb_arp_attempts
      nb_arp_waiting := by rw [hs'_eq]; exact inv.nb_arp_waiting
      nb_arp_cooldown := by rw [hs'_eq]; exact inv.nb_arp_cooldown
      unheld_le := by rw [hs'_eq]; exact inv.unheld_le
      arp_due_bound := by rw [hs'_eq]; exact inv.arp_due_bound
      owed_start_lt := by rw [hs'_eq]; exact inv.owed_start_lt
      owed_len_le := by rw [hs'_eq]; exact inv.owed_len_le
      owed_arp_rel := by rw [hs'_eq]; exact inv.owed_arp_rel
      owed_nd_rel := by rw [hs'_eq]; exact inv.owed_nd_rel
      owed_up_start_lt := by rw [hs'_eq]; exact inv.owed_up_start_lt
      owed_up_len_le := by rw [hs'_eq]; exact inv.owed_up_len_le
      owed_up_eq := by rw [hs'_eq]; exact inv.owed_up_eq
      own_len_le := by rw [hs'_nd]; exact inv.own_len_le
      own_nonzero := by rw [hs'_nd]; exact inv.own_nonzero
      own_nodup := by rw [hs'_nd]; exact inv.own_nodup
      own_eq := by rw [hs'_nd]; exact inv.own_eq
      dups_mem := by rw [hs'_nd]; exact inv.dups_mem
      own_dad_inv := by rw [hs'_eq, hs'_nd]; exact inv.own_dad_inv
      own_refused_inv := by (try rw [hs'_eq]); (try rw [hs'_nd]); exact inv.own_refused_inv
      active_count_lt := by
        have hlt_len : place < s.nd.cache.val.length := by rw [cache_len_8]; exact hpl8
        have hget : s.nd.cache.val[place]'hlt_len = n := by
          have := List.getElem?_eq_getElem hlt_len; rw [hn_get] at this; exact Option.some.inj this.symm
        have hle : activeCount s'.nd.cache.val ≤ activeCount s.nd.cache.val := by
          unfold activeCount; rw [hc_val]
          have h1 : ∀ (l : List nd.Neighbour6) (k : Nat) (p : nd.Neighbour6 → Bool),
              p nd.NO_NEIGHBOUR6 = false → (l.set k nd.NO_NEIGHBOUR6).countP p ≤ l.countP p := by
            intro l; induction l with
            | nil => intro k p _; simp
            | cons a t ih =>
              intro k p hp0
              cases k with
              | zero => simp [List.countP_cons, hp0]
              | succ k => simp [List.countP_cons]; have := ih k p hp0; omega
          exact h1 s.nd.cache.val place _ (by simp [nd.NO_NEIGHBOUR6])
        exact Nat.lt_of_le_of_lt hle inv.active_count_lt
      cache_nodup := by
        intro i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
        rw [hc_val] at hn1 hn2
        by_cases hip : i = place
        · subst hip; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl8)] at hn1; cases hn1; simp [nd.NO_NEIGHBOUR6] at h1nz
        · by_cases hjp : j = place
          · subst hjp; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl8)] at hn2; cases hn2; simp [nd.NO_NEIGHBOUR6] at h2nz
          · rw [List.getElem?_set_ne (Ne.symm hip)] at hn1; rw [List.getElem?_set_ne (Ne.symm hjp)] at hn2
            exact inv.cache_nodup i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
      cache_nonmcast := by
        intro nb hnb hnbz; rw [hc_val] at hnb
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
        by_cases hjp : j = place
        · subst hjp; rw [List.getElem_set_self] at hnbz; simp [nd.NO_NEIGHBOUR6] at hnbz
        · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz ⊢
          exact inv.cache_nonmcast _ (List.getElem_mem (by simpa using hj)) hnbz
      cache_eq := by
        intro a; rw [inv.cache_eq a, hc_val]
        let p : nd.Neighbour6 → Bool := fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = a)
        by_cases ha : a = ip6Of n.address
        · subst ha
          have hl : (s.nd.cache.val.find? p).bind (fun nb => if nb.failed then none else some (readEntry nb.entry)) = none := by
            cases hf : s.nd.cache.val.find? p with
            | none => rfl
            | some nb =>
              have hpm := List.find?_some hf
              have hmem := List.mem_of_find?_eq_some hf
              simp only [p, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hpm
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
              have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
              have hjp : j = place := by
                by_contra hne
                exact huniq j hj8 hne _ (List.getElem?_eq_getElem hj) hpm.1 (ip6Of_inj hpm.2)
              subst hjp
              have hge := List.getElem?_eq_getElem hj; rw [hn_get, Option.some.injEq] at hge
              simp only [Option.bind_some, ← hge, hfl, ↓reduceIte]
          have hr : (s.nd.cache.val.set place nd.NO_NEIGHBOUR6).find? p = none := by
            rw [List.find?_eq_none]
            intro nb hnb hpt
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
            have hj8 : j < 8 := by rw [List.length_set, cache_len_8] at hj; exact hj
            by_cases hjp : j = place
            · subst hjp; rw [List.getElem_set_self] at hpt; simp [p, nd.NO_NEIGHBOUR6] at hpt
            · rw [List.getElem_set_ne (Ne.symm hjp)] at hpt
              simp only [p, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hpt
              exact huniq j hj8 hjp _ (List.getElem?_eq_getElem (by rw [cache_len_8]; exact hj8)) hpt.1 (ip6Of_inj hpt.2)
          rw [hl, hr]; rfl
        · have hfind_eq : (s.nd.cache.val.set place nd.NO_NEIGHBOUR6).find? p = s.nd.cache.val.find? p := by
            have hgen : ∀ (l : List nd.Neighbour6) (k : Nat) (x : nd.Neighbour6),
                l[k]? = some x → p x = false → p nd.NO_NEIGHBOUR6 = false →
                (l.set k nd.NO_NEIGHBOUR6).find? p = l.find? p := by
              intro l; induction l with
              | nil => intro k x hk; simp at hk
              | cons b t ih =>
                intro k x hk hpx hp0
                cases k with
                | zero => simp at hk; subst hk; simp [List.find?_cons, hpx, hp0]
                | succ k =>
                  simp only [List.set_cons_succ, List.find?_cons]
                  cases p b <;> simp [ih k x (by simpa using hk) hpx hp0]
            exact hgen s.nd.cache.val place n hn_get
              (by simp [p, show ip6Of n.address ≠ a from Ne.symm ha]) (by simp [p, nd.NO_NEIGHBOUR6])
          rw [hfind_eq]
      cache_fields := by
        intro nb hnb hnbz; rw [hc_val] at hnb
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
        by_cases hjp : j = place
        · subst hjp; rw [List.getElem_set_self] at hnbz; simp [nd.NO_NEIGHBOUR6] at hnbz
        · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz ⊢
          have h := inv.cache_fields _ (List.getElem_mem (by simpa using hj)) hnbz
          have hcd : cacheDeadline s'.nd (s.nd.cache.val[j]'(by simpa using hj)) =
              cacheDeadline s.nd (s.nd.cache.val[j]'(by simpa using hj)) := by unfold cacheDeadline; rw [hs'_nd]
          rw [hs'_now, hcd]; exact h
      cache_failed := by
        intro nb hnb hnbz hbf; rw [hc_val] at hnb
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
        by_cases hjp : j = place
        · subst hjp; rw [List.getElem_set_self] at hnbz; simp [nd.NO_NEIGHBOUR6] at hnbz
        · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz hbf ⊢
          exact inv.cache_failed _ (List.getElem_mem (by simpa using hj)) hnbz hbf
      nd_cooldown := by
        rw [hs'_now, hc_val]
        exact inv.nd_cooldown.writeWithoutFailure hn_get (fun _ _ => hdue)
          (fun h => by simp [nd.NO_NEIGHBOUR6] at h) rfl
      owedNs_perm := by
        have hfm_eq : ∀ (l : List nd.Neighbour6) (k : Nat) (x : nd.Neighbour6),
            l[k]? = some x → x.want_ns = .Nothing →
            (l.set k nd.NO_NEIGHBOUR6).filterMap (fun nb => if nb.address == 0#u128 then none else (readSolicit nb.want_ns).map (ip6Of nb.address, ·)) =
            l.filterMap (fun nb => if nb.address == 0#u128 then none else (readSolicit nb.want_ns).map (ip6Of nb.address, ·)) := by
          intro l; induction l with
          | nil => intro k x hk; simp at hk
          | cons b t ih =>
            intro k x hk hxw
            cases k with
            | zero => simp at hk; subst hk; simp [hxw, readSolicit, nd.NO_NEIGHBOUR6]
            | succ k => simp only [List.set_cons_succ, List.filterMap_cons, ih k x (by simpa using hk) hxw]
        rw [hc_val, hfm_eq s.nd.cache.val place n hn_get hwn0]
        exact inv.owedNs_perm
      nsTimes_bound := by
        intro a t ht
        rcases inv.nsTimes_bound a t ht with ⟨nb, hnb, hnbz, ha, l, hl, htl⟩ | ⟨habs, u, hu, htu⟩
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
          have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
          by_cases hjp : j = place
          · subst hjp
            have hge := List.getElem?_eq_getElem hj; rw [hn_get, Option.some.injEq] at hge
            rw [← hge] at ha hl
            right
            refine ⟨?_, ?_⟩
            · intro nb' hnb' hnb'z heq; rw [hc_val] at hnb'
              obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hnb'
              have hk8 : k < 8 := by rw [List.length_set, cache_len_8] at hk; exact hk
              by_cases hkp : k = j
              · subst hkp; rw [List.getElem_set_self] at hnb'z; simp [nd.NO_NEIGHBOUR6] at hnb'z
              · rw [List.getElem_set_ne (Ne.symm hkp)] at hnb'z heq
                exact huniq k hk8 hkp _ (List.getElem?_eq_getElem (by rw [cache_len_8]; exact hk8)) hnb'z
                  (ip6Of_inj (heq.trans ha.symm))
            · rw [hs'_nd]; dsimp only
              obtain ⟨u', hu', hle'⟩ := hwhenMax_ge_r s.nd.ns_unheld n.ns_spaced_from l hl
              exact ⟨u', hu', Nat.le_trans htl hle'⟩
          · left
            have hmem' : s.nd.cache.val[j]'hj ∈ s'.nd.cache.val := by
              rw [hc_val]
              have hk : j < (s.nd.cache.val.set place nd.NO_NEIGHBOUR6).length := by simpa using hj
              have h := List.getElem_mem hk
              rwa [List.getElem_set_ne (Ne.symm hjp)] at h
            exact ⟨_, hmem', hnbz, ha, l, hl, htl⟩
        · right
          refine ⟨?_, ?_⟩
          · intro nb' hnb' hnb'z heq; rw [hc_val] at hnb'
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hnb'
            by_cases hkp : k = place
            · subst hkp; rw [List.getElem_set_self] at hnb'z; simp [nd.NO_NEIGHBOUR6] at hnb'z
            · rw [List.getElem_set_ne (Ne.symm hkp)] at hnb'z heq
              exact habs _ (List.getElem_mem (by simpa using hk)) hnb'z heq
          · rw [hs'_nd]; dsimp only
            obtain ⟨u', hu', hle'⟩ := hwhenMax_ge_l s.nd.ns_unheld n.ns_spaced_from u hu
            exact ⟨u', hu', Nat.le_trans htu hle'⟩
      ns_unheld_le := by
        intro u hu; rw [hs'_nd] at hu; rw [hs'_now]; exact hwhenMax_le u hu
      cache_spaced_le_since := by
        intro nb hnb hnbz l hl; rw [hc_val] at hnb
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
        by_cases hjp : j = place
        · subst hjp; rw [List.getElem_set_self] at hnbz; simp [nd.NO_NEIGHBOUR6] at hnbz
        · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz hl ⊢
          exact inv.cache_spaced_le_since _ (List.getElem_mem (by simpa using hj)) hnbz l hl
      retransChangedAt_le := by rw [hs'_now]; exact inv.retransChangedAt_le
      routers_nodup := by rw [hs'_nd]; exact inv.routers_nodup
      routers_eq := by rw [hs'_nd]; exact inv.routers_eq
      routers_fields := by rw [hs'_now, hs'_nd]; exact inv.routers_fields
      dests_nodup := by rw [hs'_nd]; exact inv.dests_nodup
      dests_nonmcast := by rw [hs'_nd]; exact inv.dests_nonmcast
      dest_next_lt := by rw [hs'_nd]; exact inv.dest_next_lt
      dests_eq := by rw [hs'_nd]; exact inv.dests_eq
      vars_eq := by rw [hs'_nd]; exact inv.vars_eq
      mtu_bounds := by rw [hs'_nd]; exact inv.mtu_bounds
      retrans_bounds := by rw [hs'_nd]; exact inv.retrans_bounds
      reachable_bounds := by rw [hs'_nd]; exact inv.reachable_bounds
      enabled_eq := by rw [hs'_nd]; exact inv.enabled_eq
      enabled_inv := by rw [hs'_now, hs'_nd]; exact inv.enabled_inv
      rs_len := by rw [hs'_now, hs'_nd]; exact inv.rs_len
      rs_last := by rw [hs'_now, hs'_nd]; exact inv.rs_last
      rs_solicit_at := by rw [hs'_nd]; exact inv.rs_solicit_at
      due_bound := by
        obtain ⟨d1, d2, d3, d4⟩ := inv.due_bound
        refine ⟨by rw [hs'_eq]; exact d1, by rw [hs'_eq]; exact d2, ?_, by rw [hs'_eq]; exact d4⟩
        intro nb hnb hnbz; rw [hc_val] at hnb
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
        by_cases hjp : j = place
        · subst hjp; rw [List.getElem_set_self] at hnbz; simp [nd.NO_NEIGHBOUR6] at hnbz
        · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz ⊢
          have h := d3 _ (List.getElem_mem (by simpa using hj)) hnbz
          have hdue_eq : s'.due = s.due := by rw [hs'_eq]
          have hret_eq : s'.nd.retrans_ms = s.nd.retrans_ms := by rw [hs'_nd]
          rw [hdue_eq, hret_eq]; exact h }

/-- When all live (`failed = false`) cache slots on `[place, 8)` satisfy `LiveRowQuiet` and
no `want_ns` is unsendable, `timers_loop1` only clears due `failed = true` rows, updating only
`cache` and `ns_unheld` and preserving `StateInv c s' q` with zero RFC steps (`q' = q`). -/
private theorem timers_loop1_quiet_stateInv {c : _root_.Link.Calls.Config} :
    ∀ (m : Nat) {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q) (place : Usize),
      place.val ≤ 8 → 8 - place.val = m →
      (∀ j, place.val ≤ j → j < 8 → ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ 0#u128 →
        (nb.failed = false → nb.want_ns = .Nothing → LiveRowQuiet s nb) ∧
        (nd.Nd.assigned_source Mem s.nd = ok 0#u128 → nb.want_ns = .Nothing)) →
      ∃ s' : ArrayLink,
        discovery.Link.timers_loop1 Mem s s.now place =
          ok (s'.medium, s'.address, s'.addresses, s'.addresses_len, s'.ipv4_broadcasts,
              s'.neighbours, s'.keep_ms, s'.nd, s'.owed, s'.owed_start,
              s'.owed_len, s'.owed_up, s'.owed_up_start, s'.owed_up_len,
              s'.now, s'.due, s'.unheld_since, s'.arp_due) ∧
        s' = { s with nd := { s.nd with cache := s'.nd.cache, ns_unheld := s'.nd.ns_unheld } } ∧
        StateInv c s' q := by
  intro m; induction m with
  | zero =>
    intro s q inv place hle hm _
    have hnot : ¬ (place < 8#usize) := by scalar_tac
    refine ⟨s, ?_, by cases s with | mk _ _ _ _ _ _ _ nd0 _ _ _ _ _ _ _ _ _ _ => cases nd0; rfl, inv⟩
    rw [discovery.Link.timers_loop1.eq_1, cache_len_eq, Std.bind_ok, ite_eq_right hnot]
  | succ m ih =>
    intro s q inv place hle hm hall
    have hpl8 : place.val < 8 := by omega
    have hlt : place < 8#usize := hpl8
    obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.nd.cache.to_slice place (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hpl8))
    have hn_get : s.nd.cache.val[place.val]? = some n := by
      rw [List.getElem?_eq_getElem (by rw [cache_len_8]; exact hpl8)]; simp only [Array.val_to_slice] at hnv; rw [hnv]
    obtain ⟨asrc, hasrc⟩ := assigned_source_pure s.nd inv.own_len_le
    obtain ⟨pl1, hpl1, hpl1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := place) (y := 1#usize) (usize_add1_bound (by omega)))
    have hpl1e : pl1.val = place.val + 1 := by simpa using hpl1v
    have hstep1 : ∃ s1 : ArrayLink,
        (if n.address != 0#u128 then do
           let (s1_, b) ← match n.want_ns with | .Nothing => ok (nd.Solicit.Nothing, true) | .Multicast => ok (nd.Solicit.Multicast, false) | .Unicast => ok (nd.Solicit.Unicast, false)
           let i1 ← nd.Nd.assigned_source Mem s.nd
           if (¬ b) && (i1 = 0#u128) then do
             let (s2, as_mut_back) ← Mem.coreconvertAsMutSelf_Neighbours6SliceNeighbour6Inst.as_mut s.nd.cache
             let (entry, index_mut_back) ← Slice.index_mut_usize s2 place
             let i2 ← lift (core.num.U8.saturating_add entry.sent 1#u8)
             let b1 ← match n.entry.reach with | .Incomplete => ok true | .Reachable => ok false | .Stale => ok false | .Delay => ok false | .Probe => ok true
             let (i3, back) ← if b1 then do let i4 ← lift (core.num.U64.saturating_add s.now s.nd.retrans_ms); let i5 ← discovery.active_at i4; ok (i5, fun s3 => s3)
               else ok (entry.deadline, fun s3 => s3)
             let s3 := index_mut_back { entry with since := s.now, deadline := i3, sent := i2, want_ns := nd.Solicit.Nothing }
             let s4 := back s3
             let t := as_mut_back s4
             ok { s with nd := { s.nd with cache := t } }
           else do
             let b1 ← match s1_ with | .Nothing => ok true | .Multicast => ok false | .Unicast => ok false
             if b1 && (n.deadline ≤ s.now) then discovery.Link.neighbour_timer Mem s s.now { n with want_ns := s1_ }
             else ok s
         else ok s) = ok s1 ∧
        s1 = { s with nd := { s.nd with cache := s1.nd.cache, ns_unheld := s1.nd.ns_unheld } } ∧
        (∀ j < 8, j ≠ place.val → s1.nd.cache.val[j]? = s.nd.cache.val[j]?) ∧
        StateInv c s1 q := by
      by_cases hnz : n.address ≠ 0#u128
      · have hnz_b : (n.address != 0#u128) = true := by simp [hnz]
        have hd_nt : decide (¬ true = true) = false := by decide
        have hd_nf : decide (¬ false = true) = true := by decide
        have hq_n := hall place.val (le_refl _) hpl8 n hn_get hnz
        cases hwn : n.want_ns with
        | Nothing =>
          have hn_eq : { n with want_ns := nd.Solicit.Nothing } = n := by cases n; simp only at hwn; subst hwn; rfl
          by_cases hdl : n.deadline ≤ s.now
          · obtain ⟨s1, neighbour_timer_quiescent_pure_post⟩ :=
              neighbour_timer_quiescent_pure s (cachePure_of_stateInv inv) place hpl8 n hn_get hnz hwn
            have hnt := neighbour_timer_quiescent_pure_post.run
            have hoth1 := neighbour_timer_quiescent_pure_post.others_kept
            have hfl_clear := neighbour_timer_quiescent_pure_post.failed_clear
            have hnoop1 := neighbour_timer_quiescent_pure_post.noop
            cases hfl : n.failed with
            | true =>
              obtain ⟨hslot0, hs1_eq⟩ := hfl_clear hfl
              have hc_val : s1.nd.cache.val = s.nd.cache.val.set place.val nd.NO_NEIGHBOUR6 := by
                apply List.ext_getElem?; intro j
                by_cases hj8 : j < 8
                · by_cases hjp : j = place.val
                  · subst hjp; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl8)]; exact hslot0
                  · rw [List.getElem?_set_ne (Ne.symm hjp)]; exact hoth1 j hj8 hjp
                · rw [List.getElem?_eq_none (by rw [cache_len_8]; omega),
                    List.getElem?_eq_none (by rw [List.length_set, cache_len_8]; omega)]
              have inv1 := clear_due_failed_slot_stateInv inv place.val hpl8 n hn_get hnz hfl hdl hs1_eq hc_val
              refine ⟨s1, ?_, by rw [hs1_eq], hoth1, inv1⟩
              have hd_nT : decide (¬ True) = false := by decide
              have hn_eq' : nd.Neighbour6.mk n.address n.entry n.since n.deadline n.sent true nd.Solicit.Nothing n.ns_spaced_from = n := by
                cases n; simp only at hwn hfl; subst hwn; subst hfl; rfl
              simp only [hnz_b, ↓reduceIte, hwn, Std.bind_ok, bind_tc_ok, uncurry_apply_pair, hasrc,
                hd_nt, hd_nT, Bool.false_and, Bool.false_eq_true, decide_eq_true hdl, Bool.true_and, hn_eq']
              exact hnt
            | false =>
              have hs1_id : s1 = s := hnoop1 hfl (hq_n.1 hfl hwn)
              rw [hs1_id] at hnt
              refine ⟨s, ?_, by cases s with | mk _ _ _ _ _ _ _ nd0 _ _ _ _ _ _ _ _ _ _ => cases nd0; rfl,
                fun _ _ _ => rfl, inv⟩
              have hd_nT : decide (¬ True) = false := by decide
              have hn_eq' : nd.Neighbour6.mk n.address n.entry n.since n.deadline n.sent false nd.Solicit.Nothing n.ns_spaced_from = n := by
                cases n; simp only at hwn hfl; subst hwn; subst hfl; rfl
              simp only [hnz_b, ↓reduceIte, hwn, Std.bind_ok, bind_tc_ok, uncurry_apply_pair, hasrc,
                hd_nt, hd_nT, Bool.false_and, Bool.false_eq_true, decide_eq_true hdl, Bool.true_and, hn_eq']
              exact hnt
          · refine ⟨s, by simp [hnz_b, hasrc, hdl, uncurry_apply_pair],
              by cases s with | mk _ _ _ _ _ _ _ nd0 _ _ _ _ _ _ _ _ _ _ => cases nd0; rfl,
              fun _ _ _ => rfl, inv⟩
        | Multicast | Unicast =>
          have hne0 : asrc ≠ 0#u128 := by
            intro h0; have := hq_n.2 (h0 ▸ hasrc); rw [hwn] at this; cases this
          refine ⟨s, by simp [hnz_b, hasrc, hne0, uncurry_apply_pair],
            by cases s with | mk _ _ _ _ _ _ _ nd0 _ _ _ _ _ _ _ _ _ _ => cases nd0; rfl,
            fun _ _ _ => rfl, inv⟩
      · have hnz_f : (n.address != 0#u128) = false := by have h0 : n.address = 0#u128 := Classical.not_not.mp hnz; simp [h0]
        refine ⟨s, by simp [hnz_f],
          by cases s with | mk _ _ _ _ _ _ _ nd0 _ _ _ _ _ _ _ _ _ _ => cases nd0; rfl,
          fun _ _ _ => rfl, inv⟩
    obtain ⟨s1, hs1_exec, hs1_eq, hs1_oth, inv1⟩ := hstep1
    have hs1_now : s1.now = s.now := by rw [hs1_eq]
    have hs1_ret : s1.nd.retrans_ms = s.nd.retrans_ms := by rw [hs1_eq]
    have hs1_rch : s1.nd.reachable_ms = s.nd.reachable_ms := by rw [hs1_eq]
    have hs1_up : s1.owed_up_len = s.owed_up_len := by rw [hs1_eq]
    have hasrc1 : nd.Nd.assigned_source Mem s1.nd = nd.Nd.assigned_source Mem s.nd := by
      unfold nd.Nd.assigned_source nd.Nd.owned; rw [hs1_eq]
    obtain ⟨s', hloop', hs'_eq, inv'⟩ := ih inv1 pl1 (by omega) (by omega) (fun j hj1 hj2 nb hnb hnbz => by
      rw [hs1_oth j hj2 (by omega)] at hnb
      have h := hall j (by omega) hj2 nb hnb hnbz
      exact ⟨fun hlive hwn => liveRowQuiet_mono (h.1 hlive hwn) hs1_now hs1_ret hs1_rch (by rw [hs1_up]),
        fun h0 => h.2 (hasrc1.symm.trans h0)⟩)
    refine ⟨s', ?_, by rw [hs'_eq, hs1_eq], inv'⟩
    rw [discovery.Link.timers_loop1.eq_1, cache_len_eq, Std.bind_ok,
      ite_eq_left hlt, mem_cache_ref, Std.bind_ok, hn, Std.bind_ok]
    have hbind_eq : ∀ (x : Result ArrayLink), x = ok s1 →
        (do let self1 ← x; let place1 ← place + 1#usize; discovery.Link.timers_loop1 Mem self1 s.now place1) =
          ok (s'.medium, s'.address, s'.addresses, s'.addresses_len, s'.ipv4_broadcasts,
            s'.neighbours, s'.keep_ms, s'.nd, s'.owed, s'.owed_start,
            s'.owed_len, s'.owed_up, s'.owed_up_start, s'.owed_up_len,
            s'.now, s'.due, s'.unheld_since, s'.arp_due) := by
      intro x hx; rw [hx, Std.bind_ok, hpl1, Std.bind_ok, ← hs1_now]; exact hloop'
    apply hbind_eq
    rw [← hs1_exec]
    cases n.want_ns <;> cases n.entry.reach <;> simp only [Std.bind_ok, bind_tc_ok] <;> rfl

/-- What `timers_quiescent_full` gives about `s'`, `es`, `q'`. -/
structure TimersQuiescentFullPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.timers Mem s s.now = ok s'
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  silent : (∀ e ∈ es, LinkLayerNdRecv.SilentAt c s.now.val e)
  now_eq : s'.now = s.now
  addresses_len_eq : s'.addresses_len = s.addresses_len
  neighbours_eq : s'.neighbours = s.neighbours
  unheld_since_eq : s'.unheld_since = s.unheld_since
  keep_ms_eq : s'.keep_ms = s.keep_ms
  arp_due_eq : s'.arp_due = s.arp_due
  own_len_eq : s'.nd.own_len = s.nd.own_len
  owed_up_len_le : s.owed_up_len.val ≤ s'.owed_up_len.val
  preserved : RsFieldsPreserved s s'
  inv : StateInv c s' q'
  quiescent : TimersQuiescentFull s'
  failed_live : (s.now.val + 1 < U64.max →
      (∀ nb ∈ s'.nd.cache.val, nb.address ≠ 0#u128 → nb.failed = true → s'.now.val < nb.deadline.val) ∧
      discovery.Link.timers Mem s' s'.now = ok s')
  quiet : (TimersQuiescentFull s →
      (nd.Nd.assigned_source Mem s.nd = ok 0#u128 → ∀ nb ∈ s.nd.cache.val, nb.address ≠ 0#u128 → nb.want_ns = .Nothing) →
      s' = { s with nd := { s.nd with cache := s'.nd.cache, ns_unheld := s'.nd.ns_unheld, solicit_at := s'.nd.solicit_at }, due := s'.due } ∧
      StateInv c s' q)

/-- Helper: `timers` unconditionally establishes `TimersQuiescentFull s'`, clears all `want_ns`
when `assigned_source = 0`, leaves all surviving failed rows non-due when `s.now + 1 < U64.max`
(hence is idempotent when `s.now + 1 < U64.max`), and when `TimersQuiescentFull s` already holds
with no unsendable `want_ns`, only clears due failed rows (updating `cache`, `ns_unheld`,
`solicit_at`, `due`) while preserving `StateInv c s' q` with zero RFC steps (`q' = q`). -/
theorem timers_quiescent_full {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (hdue_le : s.due.val ≤ s.now.val) :
    ∃ s' es q', TimersQuiescentFullPost c s q s' es q' := by
  obtain ⟨s', es, q', timers_post⟩ := LinkLayerNdCore.timers_spec inv hdue_le
  have htim := timers_post.run
  have hruns := timers_post.runs
  have hsil := timers_post.silent
  have hnow' := timers_post.now_eq
  have hlive_r := timers_post.routers_live
  obtain ⟨halen, hnb, hunh, hkm, had, hownl, hup_mono, hrs⟩ := timers_post.fields_kept
  have inv' := timers_post.inv
  -- Also run the pure 3-phase decomposition to extract quiescence, no-want_ns, and idempotence!
  obtain ⟨s1, _, q1, timers_loop0_quiescent_post⟩ :=
    timers_loop0_quiescent s.nd.own_len.val inv 0#usize (Nat.zero_le _) (by simp)
  have hl0 := timers_loop0_quiescent_post.run
  have hs1_eq := timers_loop0_quiescent_post.frame
  have hup0 := timers_loop0_quiescent_post.owed_up_len_le
  have hq0 := timers_loop0_quiescent_post.quiescent
  have hnoop0 := timers_loop0_quiescent_post.noop
  have inv1 := timers_loop0_quiescent_post.inv
  have hs1_now : s1.now = s.now := by rw [hs1_eq]
  have hs1_ret : s1.nd.retrans_ms = s.nd.retrans_ms := by rw [hs1_eq]
  have hs1_own_len : s1.nd.own_len = s.nd.own_len := by rw [hs1_eq]
  obtain ⟨s2, timers_loop1_quiescent_pure_post⟩ :=
    timers_loop1_quiescent_pure 8 s1 (cachePure_of_stateInv inv1) 0#usize (by decide) rfl
  have hl1 := timers_loop1_quiescent_pure_post.run
  have hcp2 := timers_loop1_quiescent_pure_post.cache_pure
  have hs2_now := timers_loop1_quiescent_pure_post.now_eq
  have hs2_own := timers_loop1_quiescent_pure_post.nd_own_eq
  have hs2_ownl := timers_loop1_quiescent_pure_post.own_len_eq
  have hs2_ret := timers_loop1_quiescent_pure_post.retrans_ms_eq
  have hs2_reach := timers_loop1_quiescent_pure_post.reachable_ms_eq
  have hup1 := timers_loop1_quiescent_pure_post.owed_up_len_le
  have hq1 := timers_loop1_quiescent_pure_post.after_place
  have hfl1 := timers_loop1_quiescent_pure_post.failed_place
  have hw01 := timers_loop1_quiescent_pure_post.want_place
  have hnoop1 := timers_loop1_quiescent_pure_post.noop
  have hs1_l0 : discovery.Link.timers_loop0 Mem s s.now 0#usize = ok
      (s1.medium, s1.address, s1.addresses, s1.addresses_len, s1.ipv4_broadcasts, s1.neighbours, s1.keep_ms,
       s1.nd.own, s1.nd.own_len, s1.nd.cache, s1.nd.routers, s1.nd.base_reachable_ms,
       s1.nd.reachable_ms, s1.nd.retrans_ms, s1.nd.cur_hop_limit, s1.nd.link_mtu,
       s1.nd.dad_transmits, s1.nd.loopback, s1.nd.solicitations, s1.nd.solicit_at,
       s1.nd.seed, s1.nd.generation, s1.nd.dests, s1.nd.enabled, s1.nd.enabled_at,
       s1.nd.rs_delay, s1.nd.last_rs, s1.nd.ns_unheld, s1.nd.dest_next,
       s1.owed, s1.owed_start, s1.owed_len, s1.owed_up, s1.owed_up_start, s1.owed_up_len,
       s1.now, s1.due, s1.unheld_since, s1.arp_due) := hl0
  have htim_u := htim
  unfold discovery.Link.timers at htim_u
  rw [hs1_l0, Std.bind_ok] at htim_u
  have hs1_repack : ({
      medium := s1.medium, address := s1.address, addresses := s1.addresses,
      addresses_len := s1.addresses_len, ipv4_broadcasts := s1.ipv4_broadcasts,
      neighbours := s1.neighbours, keep_ms := s1.keep_ms,
      nd := {
        own := s1.nd.own, own_len := s1.nd.own_len, cache := s1.nd.cache, routers := s1.nd.routers,
        base_reachable_ms := s1.nd.base_reachable_ms, reachable_ms := s1.nd.reachable_ms,
        retrans_ms := s1.nd.retrans_ms, cur_hop_limit := s1.nd.cur_hop_limit,
        link_mtu := s1.nd.link_mtu, dad_transmits := s1.nd.dad_transmits,
        loopback := s1.nd.loopback, solicitations := s1.nd.solicitations,
        solicit_at := s1.nd.solicit_at, seed := s1.nd.seed, generation := s1.nd.generation,
        dests := s1.nd.dests, enabled := s1.nd.enabled, enabled_at := s1.nd.enabled_at,
        rs_delay := s1.nd.rs_delay, last_rs := s1.nd.last_rs, ns_unheld := s1.nd.ns_unheld,
        dest_next := s1.nd.dest_next }
      owed := s1.owed, owed_start := s1.owed_start, owed_len := s1.owed_len,
      owed_up := s1.owed_up, owed_up_start := s1.owed_up_start, owed_up_len := s1.owed_up_len,
      now := s1.now, due := s1.due, unheld_since := s1.unheld_since, arp_due := s1.arp_due } : ArrayLink) = s1 := by
    cases s1 with | mk _ _ _ _ _ _ _ nd1 _ _ _ _ _ _ _ _ _ _ => cases nd1; rfl
  simp only [uncurry_apply_pair, hs1_repack, ← hs1_now, hl1, Std.bind_ok] at htim_u
  have hl2_ok : ∃ n3 : ArrayNd, discovery.Link.timers_loop2 Mem s2.nd s1.now 0#usize = ok n3 ∧
      n3.own = s2.nd.own ∧ n3.own_len = s2.nd.own_len ∧ n3.cache = s2.nd.cache ∧
      n3.retrans_ms = s2.nd.retrans_ms ∧ n3.reachable_ms = s2.nd.reachable_ms ∧
      n3.solicitations = s2.nd.solicitations ∧ n3.solicit_at = s2.nd.solicit_at ∧
      n3.enabled_at = s2.nd.enabled_at ∧
      s' = { s2 with nd := { n3 with solicit_at := s'.nd.solicit_at }, due := s'.due } ∧
      (s'.nd.solicit_at =
        if ((n3.solicit_at ≤ s1.now) && (n3.solicitations = 0#u8)) &&
            decide (n3.enabled_at.val + 1001 ≤ s1.now.val)
        then core.num.U64.MAX else n3.solicit_at) ∧
      discovery.Link.next_due Mem { s2 with nd := { n3 with solicit_at := s'.nd.solicit_at } } = ok s'.due := by
    obtain ⟨n3, timers_loop2_pure_post⟩ :=
      timers_loop2_pure 2 s2.nd s1.now 0#usize (by decide) rfl
    have hl2 := timers_loop2_pure_post.run
    have h1 := timers_loop2_pure_post.own_eq
    have h2 := timers_loop2_pure_post.own_len_eq
    have h3 := timers_loop2_pure_post.cache_eq
    have h4 := timers_loop2_pure_post.retrans_ms_eq
    have h5 := timers_loop2_pure_post.reachable_ms_eq
    have h6 := timers_loop2_pure_post.solicitations_eq
    have h7 := timers_loop2_pure_post.solicit_at_eq
    have h8 := timers_loop2_pure_post.enabled_at_eq
    rw [hl2, Std.bind_ok] at htim_u
    have h1001 : nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64 = ok 1001#u64 := by
      obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec
        (U64.add_spec (x := nd.MAX_RTR_SOLICITATION_DELAY_MS) (y := 1#u64)
          (by simp [nd.MAX_RTR_SOLICITATION_DELAY_MS]; have := u64_max_nat; omega))
      have : r = 1001#u64 := UScalar.eq_of_val_eq (by rw [hrv]; simp [nd.MAX_RTR_SOLICITATION_DELAY_MS])
      rwa [this] at hr
    let sol3 : U64 :=
      if ((n3.solicit_at ≤ s1.now) && (n3.solicitations = 0#u8)) && decide (n3.enabled_at.val + 1001 ≤ s1.now.val)
      then core.num.U64.MAX else n3.solicit_at
    have h1001v : (1001#u64).val = 1001 := rfl
    have hs2_repack : ({
        medium := s2.medium, address := s2.address, addresses := s2.addresses,
        addresses_len := s2.addresses_len, ipv4_broadcasts := s2.ipv4_broadcasts,
        neighbours := s2.neighbours, keep_ms := s2.keep_ms,
        nd := { n3 with solicit_at := sol3 },
        owed := s2.owed, owed_start := s2.owed_start, owed_len := s2.owed_len,
        owed_up := s2.owed_up, owed_up_start := s2.owed_up_start, owed_up_len := s2.owed_up_len,
        now := s2.now, due := s2.due, unheld_since := s2.unheld_since, arp_due := s2.arp_due } : ArrayLink) =
        { s2 with nd := { n3 with solicit_at := sol3 } } := by cases s2; rfl
    simp only [h1001, Std.bind_ok, bind_tc_ok, elapsed_spec, h1001v] at htim_u
    have hsol_if : (if (((decide (n3.solicit_at ≤ s1.now) && decide (n3.solicitations = 0#u8)) &&
        decide (n3.enabled_at.val + 1001 ≤ s1.now.val)) = true) then ok core.num.U64.MAX else ok n3.solicit_at) = ok sol3 := by
      dsimp only [sol3]; split_ifs <;> rfl
    rw [hsol_if, Std.bind_ok] at htim_u
    obtain ⟨d', hd', -, -⟩ := LinkLayerNdCore.next_due_spec { s2 with nd := { n3 with solicit_at := sol3 } } (by change n3.own_len.val ≤ 4; rw [h2]; exact hcp2.own_len_le)
    let s2' : ArrayLink := { s2 with nd := { n3 with solicit_at := sol3 } }
    have htim_u' : (do
        let i ← discovery.Link.next_due Mem s2'
        ok { s2' with due := i }) = ok s' := by
      simpa [s2', hs2_repack] using htim_u
    rw [hd', Std.bind_ok, ok.injEq] at htim_u'
    subst htim_u'
    exact ⟨n3, hl2, h1, h2, h3, h4, h5, h6, h7, h8, rfl, rfl, hd'⟩
  obtain ⟨n3, hl2, hn3_own, hn3_ownl, hn3_cache, hn3_ret, hn3_reach, hn3_sols, hn3_solat, hn3_enat,
    hs'_eq_s2, hsol_eq, hd'_eq⟩ := hl2_ok
  have hs'_up : s'.owed_up_len = s2.owed_up_len := by rw [hs'_eq_s2]
  have hs'_own : s'.nd.own = s1.nd.own := by rw [hs'_eq_s2]; exact hn3_own.trans hs2_own
  have hs'_ownl : s'.nd.own_len = s1.nd.own_len := by rw [hs'_eq_s2]; exact hn3_ownl.trans hs2_ownl
  have hs'_cache : s'.nd.cache = s2.nd.cache := by rw [hs'_eq_s2]; exact hn3_cache
  have hs'_ret : s'.nd.retrans_ms = s.nd.retrans_ms := by rw [hs'_eq_s2]; exact hn3_ret.trans (hs2_ret.trans hs1_ret)
  have hs'_reach : s'.nd.reachable_ms = s.nd.reachable_ms := by rw [hs'_eq_s2]; exact hn3_reach.trans (hs2_reach.trans (by rw [hs1_eq]))
  have hquiesc' : TimersQuiescentFull s' := by
    refine ⟨?_, ?_, ?_⟩
    · intro i hi o ho ht hs
      rw [hnow', hs'_ret]
      rw [hs'_ownl] at hi; rw [hs'_own] at ho
      have := hq0 i (Nat.zero_le _) hi o ho ht hs
      rwa [hs1_ret] at this
    · intro nb hnb hnbz hlive hnbw
      rw [hs'_cache] at hnb
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
      have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
      have hg : s2.nd.cache.val[j]? = some (s2.nd.cache.val[j]'hj) := List.getElem?_eq_getElem hj
      exact liveRowQuiet_mono (hq1 j (Nat.zero_le _) hj8 _ hg hnbz hlive hnbw)
        (hnow'.trans (hs2_now.trans hs1_now).symm)
        (hs'_ret.trans (hs2_ret.trans hs1_ret).symm)
        (hs'_reach.trans (hs2_reach.trans (by rw [hs1_eq])).symm)
        (by rw [hs'_up])
    · intro r hr hnz; rw [hnow']; exact hlive_r r hr hnz
  refine ⟨s', es, q', { run := htim,
                        runs := hruns,
                        silent := hsil,
                        now_eq := hnow',
                        addresses_len_eq := halen,
                        neighbours_eq := hnb,
                        unheld_since_eq := hunh,
                        keep_ms_eq := hkm,
                        arp_due_eq := had,
                        own_len_eq := hownl,
                        owed_up_len_le := hup_mono,
                        preserved := ⟨hrs.solicitations, hrs.enabled_at, hrs.rs_delay, hrs.last_rs, hrs.solicit_at⟩,
                        inv := inv',
                        quiescent := hquiesc',
                        failed_live := ?_,
                        quiet := ?_ }⟩
  · -- When `s.now + 1 < U64.max`: all surviving failed rows are non-due, and `timers` is idempotent!
    intro hnsat
    have hfl_live : ∀ nb ∈ s'.nd.cache.val, nb.address ≠ 0#u128 → nb.failed = true → s'.now.val < nb.deadline.val := by
      intro nb hnb hnbz hbf
      rw [hs'_cache] at hnb; rw [hnow']
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
      have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
      have hg : s2.nd.cache.val[j]? = some (s2.nd.cache.val[j]'hj) := List.getElem?_eq_getElem hj
      have := hfl1 j (Nat.zero_le _) hj8 _ hg hnbz hbf (hs1_now.symm ▸ hnsat)
      rwa [hs1_now] at this
    refine ⟨hfl_live, ?_⟩
    have hq_s' := hquiesc'
    obtain ⟨s'1, _, _, timers_loop0_quiescent_post⟩ :=
      timers_loop0_quiescent s'.nd.own_len.val inv' 0#usize (Nat.zero_le _) (by simp)
    have hl'0 := timers_loop0_quiescent_post.run
    have hnoop'0 := timers_loop0_quiescent_post.noop
    have hs'1_id : s'1 = s' := hnoop'0 (fun j _ hj o ho ht hs => hq_s'.1 j hj o ho ht hs)
    subst s'1
    obtain ⟨s'2, timers_loop1_quiescent_pure_post⟩ :=
      timers_loop1_quiescent_pure 8 s' (cachePure_of_stateInv inv') 0#usize (by decide) rfl
    have hl'1 := timers_loop1_quiescent_pure_post.run
    have hnoop'1 := timers_loop1_quiescent_pure_post.noop
    have hs'2_id : s'2 = s' := hnoop'1 (fun j _ hj nb hnb hnbz => by
      refine ⟨fun hlive hwn => hq_s'.2.1 nb (List.mem_of_getElem? hnb) hnbz hlive hwn,
        fun hbf => hfl_live nb (List.mem_of_getElem? hnb) hnbz hbf, ?_⟩
      intro has0
      have has0_s1 : nd.Nd.assigned_source Mem s1.nd = ok 0#u128 := by
        unfold nd.Nd.assigned_source nd.Nd.owned at has0 ⊢
        simpa only [hs'_own, hs'_ownl] using has0
      rw [hs'_cache] at hnb
      exact hw01 has0_s1 j (Nat.zero_le _) hj nb hnb hnbz)
    subst s'2
    have hl'2 : discovery.Link.timers_loop2 Mem s'.nd s'.now 0#usize = ok s'.nd :=
      timers_loop2_noop 2 s'.nd s'.now 0#usize (by decide) rfl
        (fun j _ hj rt hrt hnz => hq_s'.2.2 rt (List.mem_of_getElem? hrt) hnz)
    have h1001 : nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64 = ok 1001#u64 := by
      obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec
        (U64.add_spec (x := nd.MAX_RTR_SOLICITATION_DELAY_MS) (y := 1#u64)
          (by simp [nd.MAX_RTR_SOLICITATION_DELAY_MS]; have := u64_max_nat; omega))
      have : r = 1001#u64 := UScalar.eq_of_val_eq (by rw [hrv]; simp [nd.MAX_RTR_SOLICITATION_DELAY_MS])
      rwa [this] at hr
    have hsol_noop : (if (((decide (s'.nd.solicit_at ≤ s'.now) && decide (s'.nd.solicitations = 0#u8)) &&
        decide (s'.nd.enabled_at.val + 1001 ≤ s'.now.val)) = true) then ok core.num.U64.MAX else ok s'.nd.solicit_at) =
        ok s'.nd.solicit_at := by
      have hsols_eq : s'.nd.solicitations = n3.solicitations := by rw [hs'_eq_s2]
      have henat_eq : s'.nd.enabled_at = n3.enabled_at := by rw [hs'_eq_s2]
      have hnow_eq : s'.now = s1.now := hnow'.trans hs1_now.symm
      rw [hsols_eq, henat_eq, hnow_eq]
      by_cases hc : (((decide (n3.solicit_at ≤ s1.now) && decide (n3.solicitations = 0#u8)) &&
          decide (n3.enabled_at.val + 1001 ≤ s1.now.val)) = true)
      · have hmax : s'.nd.solicit_at = core.num.U64.MAX := by rw [hsol_eq]; simp only [hc, ↓reduceIte]
        rw [hmax]; split_ifs <;> rfl
      · have hsame : s'.nd.solicit_at = n3.solicit_at := by rw [hsol_eq]; simp only [hc, Bool.false_eq_true, ↓reduceIte]
        rw [hsame]; simp only [hc, Bool.false_eq_true, ↓reduceIte]
    have hnd_eq : discovery.Link.next_due Mem s' = ok s'.due := by
      obtain ⟨d1, hd1, hdb1, hw1⟩ := LinkLayerNdCore.next_due_spec s' inv'.own_len_le
      obtain ⟨d2, hd2, hdb2, hw2⟩ := LinkLayerNdCore.next_due_spec { s2 with nd := { n3 with solicit_at := s'.nd.solicit_at } }
        (by change n3.own_len.val ≤ 4; rw [hn3_ownl, hs2_ownl]; exact inv1.own_len_le)
      rw [hd'_eq, ok.injEq] at hd2; subst hd2
      have hnd_s' : s'.nd = { n3 with solicit_at := s'.nd.solicit_at } := congrArg Link.nd hs'_eq_s2
      have hle1 : d1.val ≤ s'.due.val := by
        rcases hw2 with h | ⟨i, hi, o, ho, htent, h⟩ | ⟨nb, hnb, hnbz, h | ⟨hwn, h⟩⟩ | ⟨r, hr, hnz, h⟩
        · rw [h]; exact (hnd_s' ▸ hdb1.1)
        · rw [h]; exact hdb1.2.1 i (hnd_s' ▸ hi) o (hnd_s' ▸ ho) htent
        · rw [h]; exact (hdb1.2.2.1 nb (hnd_s' ▸ hnb) hnbz).1
        · rw [h, ← hnd_s']; exact (hdb1.2.2.1 nb (hnd_s' ▸ hnb) hnbz).2 hwn
        · rw [h]; exact hdb1.2.2.2 r (hnd_s' ▸ hr) hnz
      have hle2 : s'.due.val ≤ d1.val := by
        rcases hw1 with h | ⟨i, hi, o, ho, htent, h⟩ | ⟨nb, hnb, hnbz, h | ⟨hwn, h⟩⟩ | ⟨r, hr, hnz, h⟩
        · rw [h, hnd_s']; exact hdb2.1
        · rw [h]; exact hdb2.2.1 i (hnd_s' ▸ hi) o (hnd_s' ▸ ho) htent
        · rw [h]; exact (hdb2.2.2.1 nb (hnd_s' ▸ hnb) hnbz).1
        · rw [h, hnd_s']; exact (hdb2.2.2.1 nb (hnd_s' ▸ hnb) hnbz).2 hwn
        · rw [h]; exact hdb2.2.2.2 r (hnd_s' ▸ hr) hnz
      have hd1_eq : d1 = s'.due := UScalar.eq_of_val_eq (by omega)
      rwa [hd1_eq] at hd1
    have hs'_repack : ({
        medium := s'.medium, address := s'.address, addresses := s'.addresses,
        addresses_len := s'.addresses_len, ipv4_broadcasts := s'.ipv4_broadcasts,
        neighbours := s'.neighbours, keep_ms := s'.keep_ms,
        nd := {
          own := s'.nd.own, own_len := s'.nd.own_len, cache := s'.nd.cache, routers := s'.nd.routers,
          base_reachable_ms := s'.nd.base_reachable_ms, reachable_ms := s'.nd.reachable_ms,
          retrans_ms := s'.nd.retrans_ms, cur_hop_limit := s'.nd.cur_hop_limit,
          link_mtu := s'.nd.link_mtu, dad_transmits := s'.nd.dad_transmits,
          loopback := s'.nd.loopback, solicitations := s'.nd.solicitations,
          solicit_at := s'.nd.solicit_at, seed := s'.nd.seed, generation := s'.nd.generation,
          dests := s'.nd.dests, enabled := s'.nd.enabled, enabled_at := s'.nd.enabled_at,
          rs_delay := s'.nd.rs_delay, last_rs := s'.nd.last_rs, ns_unheld := s'.nd.ns_unheld,
          dest_next := s'.nd.dest_next }
        owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len,
        owed_up := s'.owed_up, owed_up_start := s'.owed_up_start, owed_up_len := s'.owed_up_len,
        now := s'.now, due := s'.due, unheld_since := s'.unheld_since, arp_due := s'.arp_due } : ArrayLink) = s' := by
      cases s' with | mk _ _ _ _ _ _ _ nd' _ _ _ _ _ _ _ _ _ _ => cases nd'; rfl
    have h1001v : (1001#u64).val = 1001 := rfl
    unfold discovery.Link.timers
    rw [hl'0, Std.bind_ok]
    simp only [uncurry_apply_pair, hs'_repack, hl'1, Std.bind_ok, bind_tc_ok, hl'2, h1001, elapsed_spec, h1001v, hsol_noop]
    have hs'_repack2 : ({
        medium := s'.medium, address := s'.address, addresses := s'.addresses,
        addresses_len := s'.addresses_len, ipv4_broadcasts := s'.ipv4_broadcasts,
        neighbours := s'.neighbours, keep_ms := s'.keep_ms,
        nd := { s'.nd with solicit_at := s'.nd.solicit_at },
        owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len,
        owed_up := s'.owed_up, owed_up_start := s'.owed_up_start, owed_up_len := s'.owed_up_len,
        now := s'.now, due := s'.due, unheld_since := s'.unheld_since, arp_due := s'.arp_due } : ArrayLink) = s' := by
      cases s' with | mk _ _ _ _ _ _ _ nd' _ _ _ _ _ _ _ _ _ _ => cases nd'; rfl
    rw [hs'_repack2, hnd_eq, Std.bind_ok]
  · -- Quiet case: when `TimersQuiescentFull s` and no unsendable `want_ns`, only `cache`, `ns_unheld`, `solicit_at`, `due` change, and `StateInv c s' q` holds!
    intro hq_s hnw0
    have hs1_id : s1 = s := hnoop0 (fun j _ hj o ho ht hs => hq_s.1 j hj o ho ht hs)
    subst s1
    obtain ⟨s2_q, hl1_q, hs2_q_eq, inv2_q⟩ :=
      timers_loop1_quiet_stateInv 8 inv 0#usize (by decide) rfl (fun j _ hj nb hnb hnbz =>
        ⟨fun hlive hwn => hq_s.2.1 nb (List.mem_of_getElem? hnb) hnbz hlive hwn,
         fun has0 => hnw0 has0 nb (List.mem_of_getElem? hnb) hnbz⟩)
    rw [hl1, ok.injEq] at hl1_q
    have hs2_same : s2_q = s2 := by
      cases s2_q; cases s2; simp only [Prod.mk.injEq] at hl1_q
      rcases hl1_q with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl
    subst hs2_same
    have hl2_id := timers_loop2_noop 2 s2_q.nd s.now 0#usize (by decide) rfl
      (fun j _ hj rt hrt hnz => by
        have hr_eq : s2_q.nd.routers = s.nd.routers := by rw [hs2_q_eq]
        rw [hr_eq] at hrt
        exact hq_s.2.2 rt (List.mem_of_getElem? hrt) hnz)
    rw [hl2, ok.injEq] at hl2_id; subst hl2_id
    have hs'_field_eq : s' = { s with nd := { s.nd with cache := s'.nd.cache, ns_unheld := s'.nd.ns_unheld, solicit_at := s'.nd.solicit_at }, due := s'.due } := by
      have hc2 : s'.nd.cache = s2_q.nd.cache := by rw [hs'_eq_s2]
      have hns2 : s'.nd.ns_unheld = s2_q.nd.ns_unheld := by rw [hs'_eq_s2]
      rw [hc2, hns2, hs'_eq_s2, hs2_q_eq]
    have hrs_sat : s'.nd.solicit_at = s.nd.solicit_at ∨ s'.nd.solicit_at = core.num.U64.MAX := hrs.solicit_at
    have hs'_from_s2 : s' = { s2_q with nd := { s2_q.nd with solicit_at := s'.nd.solicit_at }, due := s'.due } := hs'_eq_s2
    have hrs_sa' : s'.nd.solicit_at ≠ core.num.U64.MAX →
        s'.nd.enabled = nd.Enabled.Yes ∧
        _root_.Link.Nd.Host.RsTimes s'.nd.enabled_at.val q.nd.rs q.nd.ras ∧
        (∀ a ∈ q.nd.ras, a < s'.nd.enabled_at.val + s'.nd.rs_delay.val) ∧
        ∀ a ∈ q.nd.ras, ∀ t ∈ q.nd.rs, ¬ t ≤ a := by
      intro hne
      rcases hrs_sat with hsame | hmax
      · rw [hs'_field_eq] at hne ⊢; exact inv.rs_solicit_at (hsame ▸ hne)
      · exact absurd hmax hne
    refine ⟨hs'_field_eq,
      { inv2_q with
        medium := by rw [hs'_from_s2]; exact inv2_q.medium
        station_hw := by rw [hs'_from_s2]; exact inv2_q.station_hw
        station_mac := by rw [hs'_from_s2]; exact inv2_q.station_mac
        station_timeout := by rw [hs'_from_s2]; exact inv2_q.station_timeout
        station_broadcasts := by rw [hs'_from_s2]; exact inv2_q.station_broadcasts
        keep_ms_eq := by rw [hs'_from_s2]; exact inv2_q.keep_ms_eq
        transmits_eq := by rw [hs'_from_s2]; exact inv2_q.transmits_eq
        dad_one := by rw [hs'_from_s2]; exact inv2_q.dad_one
        loopback_s := by rw [hs'_from_s2]; exact inv2_q.loopback_s
        clock_eq := by rw [hs'_from_s2]; exact inv2_q.clock_eq
        addrs4_len := by rw [hs'_from_s2]; exact inv2_q.addrs4_len
        addrs4_nodup := by rw [hs'_from_s2]; exact inv2_q.addrs4_nodup
        addrs4_eq := by rw [hs'_from_s2]; exact inv2_q.addrs4_eq
        nb_nodup := by rw [hs'_from_s2]; exact inv2_q.nb_nodup
        nb_resolved_in_table := by rw [hs'_from_s2]; exact inv2_q.nb_resolved_in_table
        table_in_nb := by rw [hs'_from_s2]; exact inv2_q.table_in_nb
        table_pro := by rw [hs'_from_s2]; exact inv2_q.table_pro
        asked_bound := by rw [hs'_from_s2]; exact inv2_q.asked_bound
        nb_asked_le := by rw [hs'_from_s2]; exact inv2_q.nb_asked_le
        nb_want_unicast := by rw [hs'_from_s2]; exact inv2_q.nb_want_unicast
        nb_arp_unresolved_wanted := by rw [hs'_from_s2]; exact inv2_q.nb_arp_unresolved_wanted
        nb_arp_attempts := by rw [hs'_from_s2]; exact inv2_q.nb_arp_attempts
        nb_arp_waiting := by rw [hs'_from_s2]; exact inv2_q.nb_arp_waiting
        nb_arp_cooldown := by rw [hs'_from_s2]; exact inv2_q.nb_arp_cooldown
        unheld_le := by rw [hs'_from_s2]; exact inv2_q.unheld_le
        arp_due_bound := by rw [hs'_from_s2]; exact inv2_q.arp_due_bound
        owed_start_lt := by rw [hs'_from_s2]; exact inv2_q.owed_start_lt
        owed_len_le := by rw [hs'_from_s2]; exact inv2_q.owed_len_le
        owed_arp_rel := by rw [hs'_from_s2]; exact inv2_q.owed_arp_rel
        owed_nd_rel := by rw [hs'_from_s2]; exact inv2_q.owed_nd_rel
        owed_up_start_lt := by rw [hs'_from_s2]; exact inv2_q.owed_up_start_lt
        owed_up_len_le := by rw [hs'_from_s2]; exact inv2_q.owed_up_len_le
        owed_up_eq := by rw [hs'_from_s2]; exact inv2_q.owed_up_eq
        own_len_le := by rw [hs'_from_s2]; exact inv2_q.own_len_le
        own_nonzero := by rw [hs'_from_s2]; exact inv2_q.own_nonzero
        own_nodup := by rw [hs'_from_s2]; exact inv2_q.own_nodup
        own_eq := by rw [hs'_from_s2]; exact inv2_q.own_eq
        dups_mem := by rw [hs'_from_s2]; exact inv2_q.dups_mem
        own_dad_inv := by rw [hs'_from_s2]; exact inv2_q.own_dad_inv
        own_refused_inv := by (try rw [hs'_from_s2]); exact inv2_q.own_refused_inv
        active_count_lt := by rw [hs'_from_s2]; exact inv2_q.active_count_lt
        cache_nodup := by rw [hs'_from_s2]; exact inv2_q.cache_nodup
        cache_nonmcast := by rw [hs'_from_s2]; exact inv2_q.cache_nonmcast
        cache_eq := by rw [hs'_from_s2]; exact inv2_q.cache_eq
        cache_fields := by rw [hs'_from_s2]; exact inv2_q.cache_fields
        cache_failed := by rw [hs'_from_s2]; exact inv2_q.cache_failed
        nd_cooldown := by rw [hs'_from_s2]; exact inv2_q.nd_cooldown
        owedNs_perm := by rw [hs'_from_s2]; exact inv2_q.owedNs_perm
        nsTimes_bound := by rw [hs'_from_s2]; exact inv2_q.nsTimes_bound
        ns_unheld_le := by rw [hs'_from_s2]; exact inv2_q.ns_unheld_le
        cache_spaced_le_since := by rw [hs'_from_s2]; exact inv2_q.cache_spaced_le_since
        retransChangedAt_le := by rw [hs'_from_s2]; exact inv2_q.retransChangedAt_le
        routers_nodup := by rw [hs'_from_s2]; exact inv2_q.routers_nodup
        routers_eq := by rw [hs'_from_s2]; exact inv2_q.routers_eq
        routers_fields := by rw [hs'_from_s2]; exact inv2_q.routers_fields
        dests_nodup := by rw [hs'_from_s2]; exact inv2_q.dests_nodup
        dests_nonmcast := by rw [hs'_from_s2]; exact inv2_q.dests_nonmcast
        dest_next_lt := by rw [hs'_from_s2]; exact inv2_q.dest_next_lt
        dests_eq := by rw [hs'_from_s2]; exact inv2_q.dests_eq
        vars_eq := by rw [hs'_from_s2]; exact inv2_q.vars_eq
        mtu_bounds := by rw [hs'_from_s2]; exact inv2_q.mtu_bounds
        retrans_bounds := by rw [hs'_from_s2]; exact inv2_q.retrans_bounds
        reachable_bounds := by rw [hs'_from_s2]; exact inv2_q.reachable_bounds
        enabled_eq := by rw [hs'_from_s2]; exact inv2_q.enabled_eq
        enabled_inv := by rw [hs'_from_s2]; exact inv2_q.enabled_inv
        rs_len := by rw [hs'_from_s2]; exact inv2_q.rs_len
        rs_last := by rw [hs'_from_s2]; exact inv2_q.rs_last
        rs_solicit_at := hrs_sa'
        due_bound := inv'.due_bound }⟩

/-- `NdRecvDeps.resolve6_spec` bridge: when `TimersQuiescent s`, `∃ a, q.nd.assigned a = true`,
and `(q.nd.cache (ip6Of addr)).all (·.reach == .incomplete) = true`, `resolve6` only modifies
`cache`, `ns_unheld`, `solicit_at`, and `due`, emits only `.collect` / `.resolve`, and preserves
`(q'.nd.cache (ip6Of addr)).all (·.reach == .incomplete) = true`. -/
private theorem resolve6_ndRecv {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (hq : TimersQuiescent s) (hass : ∃ a, q.nd.assigned a = true)
    (addr : U128)
    (hall_inc : (q.nd.cache (ip6Of addr)).all (·.reach == .incomplete) = true) :
    ∃ s' es q',
      discovery.Link.resolve6 Mem s s.now addr = ok s' ∧
      s' = { s with
        nd := { s.nd with cache := s'.nd.cache, ns_unheld := s'.nd.ns_unheld, solicit_at := s'.nd.solicit_at }
        due := s'.due } ∧
      (s'.nd.solicit_at = s.nd.solicit_at ∨ s'.nd.solicit_at = core.num.U64.MAX) ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      (∀ e ∈ es, (∃ a, e = .collect s.now.val a) ∨ e = .resolve s.now.val (ip6Of addr)) ∧
      (q'.nd.cache (ip6Of addr)).all (·.reach == .incomplete) = true ∧
      StateInv c s' q' := by
  have hmcast := (is_multicast_spec addr).1
  by_cases hskip : addr = 0#u128 ∨ addr = 1#u128 ∨ addr.val / 2 ^ 120 = 0xff
  · have hcond : (((decide (addr = 0#u128) || decide (addr = 1#u128)) || decide (addr.val / 2 ^ 120 = 0xff))) = true := by
      rcases hskip with h | h | h
      · simp only [h, decide_true, Bool.true_or]
      · simp only [h, decide_true, Bool.or_true, Bool.true_or]
      · simp only [h, decide_true, Bool.or_true]
    refine ⟨s, [], q, ?_, by cases s with | mk _ _ _ _ _ _ _ nd0 _ _ _ _ _ _ _ _ _ _ => cases nd0; rfl,
      Or.inl rfl, .nil rfl, by simp, hall_inc, inv⟩
    unfold discovery.Link.resolve6; rw [hmcast, Std.bind_ok, ite_eq_left hcond]
  · push Not at hskip
    obtain ⟨haddr_nz, haddr_ne1, haddr_nm⟩ := hskip
    have hcond_f : (((decide (addr = 0#u128) || decide (addr = 1#u128)) || decide (addr.val / 2 ^ 120 = 0xff))) = false := by
      simp only [decide_eq_false haddr_nz, decide_eq_false haddr_ne1, decide_eq_false haddr_nm, Bool.or_false]
    have hasrc_nz : nd.Nd.assigned_source Mem s.nd ≠ ok 0#u128 := by
      obtain ⟨asrc, hasrc, hnz⟩ := assigned_source_ne_zero_of_assigned inv hass
      rw [hasrc]; intro h; rw [ok.injEq] at h; exact hnz h
    -- Phase 1: `if s.now ≥ s.due then timers else ok s` only changes `cache`, `ns_unheld`, `solicit_at`, and `due`, with ZERO RFC steps!
    have hphase1 : ∃ s1 : ArrayLink,
        (if s.now ≥ s.due then discovery.Link.timers Mem s s.now else ok s) = ok s1 ∧
        s1 = { s with nd := { s.nd with cache := s1.nd.cache, ns_unheld := s1.nd.ns_unheld, solicit_at := s1.nd.solicit_at }, due := s1.due } ∧
        (s1.nd.solicit_at = s.nd.solicit_at ∨ s1.nd.solicit_at = core.num.U64.MAX) ∧
        StateInv c s1 q := by
      by_cases hdue : s.due ≤ s.now
      · obtain ⟨s1, _, _, timers_quiescent_full_post⟩ :=
          timers_quiescent_full inv hdue
        have htim := timers_quiescent_full_post.run
        have hrs1 := timers_quiescent_full_post.preserved
        have hquiet1 := timers_quiescent_full_post.quiet
        obtain ⟨hs1_eq, inv1_q⟩ := hquiet1 (timersQuiescentFull_of_timersQuiescent hq) (fun h => absurd h hasrc_nz)
        exact ⟨s1, by rw [ite_eq_left hdue]; exact htim, hs1_eq, hrs1.solicit_at, inv1_q⟩
      · exact ⟨s, by rw [ite_eq_right hdue],
          by cases s with | mk _ _ _ _ _ _ _ nd0 _ _ _ _ _ _ _ _ _ _ => cases nd0; rfl, Or.inl rfl, inv⟩
    obtain ⟨s1, hs1_exec, hs1_eq, hsol1, inv1⟩ := hphase1
    have hs1_now : s1.now = s.now := by rw [hs1_eq]
    obtain ⟨s', es, q', resolve6_now_post⟩ :=
      LinkLayerNdCore.resolve6_now_spec inv1 addr
    have hrn := resolve6_now_post.run
    have hruns := resolve6_now_post.runs
    have hall_none := resolve6_now_post.cache_incomplete
    have hf2 := resolve6_now_post.fields_kept
    have inv' := resolve6_now_post.inv
    have hs'_eq_s1 := hf2.2.2.2.2.2.2.2.2.2.2.1
    have hes_kind := hf2.2.2.2.2.2.2.2.2.2.2.2 hass
    have hs'_eq : s' = { s with
        nd := { s.nd with cache := s'.nd.cache, ns_unheld := s'.nd.ns_unheld, solicit_at := s'.nd.solicit_at }
        due := s'.due } := by
      rw [hs'_eq_s1, hs1_eq]
    have hsol' : s'.nd.solicit_at = s.nd.solicit_at ∨ s'.nd.solicit_at = core.num.U64.MAX := by
      have : s'.nd.solicit_at = s1.nd.solicit_at := by rw [hs'_eq_s1]
      rw [this]; exact hsol1
    have hall_inc' : (q'.nd.cache (ip6Of addr)).all (·.reach == .incomplete) = true := by
      cases hc : q.nd.cache (ip6Of addr) with
      | none => exact hall_none hc
      | some en =>
        have hinc : en.reach = .incomplete := by simpa [hc] using hall_inc
        have hstep_pres : ∀ (qa qb : _root_.Link.Calls.State) (xs : List _root_.Link.Calls.Ev),
            Machines.Rfc.Runs (fun x => x = qa) (_root_.Link.Calls.Step c) xs qb →
            (∀ e ∈ xs, (∃ a, e = .collect s1.now.val a) ∨ e = .resolve s1.now.val (ip6Of addr)) →
            (qa.nd.cache (ip6Of addr)).all (·.reach == .incomplete) = true →
            (qb.nd.cache (ip6Of addr)).all (·.reach == .incomplete) = true := by
          intro qa qb xs hr hks hpre
          induction hr with
          | nil h => subst h; exact hpre
          | snoc _ hst ih =>
            have hmid := ih (fun e he => hks e (List.mem_append_left _ he))
            rcases hks _ (List.mem_append_right _ (List.mem_singleton_self _)) with ⟨a, rfl⟩ | rfl
            · replace hst := LinkStep.collect_iff.mp hst; obtain ⟨_, _, hst⟩ := hst; obtain rfl := hst.next
              by_cases ha : ip6Of addr = a
              · simp [_root_.Link.Calls.NdState.setEntry, ha]
              · simpa [_root_.Link.Calls.NdState.setEntry, ha] using hmid
            · replace hst := LinkStep.resolve_iff.mp hst; obtain ⟨_, hst⟩ := hst; have hca := hst.uncached; obtain rfl := hst.next
              simp [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
                _root_.Link.Nd.Host.nudStep, hca]
        exact hstep_pres q q' es hruns hes_kind hall_inc
    refine ⟨s', es, q', ?_, hs'_eq, hsol', hruns, by simpa [hs1_now] using hes_kind, hall_inc', inv'⟩
    unfold discovery.Link.resolve6
    rw [hmcast, Std.bind_ok]
    simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]
    rw [hs1_exec, Std.bind_ok, ← hs1_now]
    exact hrn

/-- Complete instantiation of all fields of `LinkLayerNdRecv.NdRecvDeps`. -/
theorem ndRecvDeps (c : _root_.Link.Calls.Config) : LinkLayerNdRecv.NdRecvDeps c where
  owned_spec := LinkLayerNdCore.owned_spec
  own_place_spec := LinkLayerNdCore.own_place_spec
  listens_spec := LinkLayerNdCore.listens_spec
  entry_spec := LinkLayerNdCore.entry_spec
  resolved_spec := fun n addr => by
    obtain ⟨r, hr, hrv⟩ := LinkLayerNdCore.resolved_spec n addr
    refine ⟨r, hr, ?_⟩
    rw [hrv]
    cases n.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of addr)) with
    | none => rfl
    | some nb =>
      simp only [Option.bind_some]
      cases nb.failed with
      | true => rfl
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; cases nb.entry.reach <;> rfl
  set_dest_pure := LinkLayerNdCore.set_dest_pure
  owe_up_spec := LinkLayerNdCore.owe_up_spec
  owe_up_any_spec := LinkLayerNdCore.owe_up_any_spec
  drop_oldest_unresolved_spec := LinkLayerNdRecv.drop_oldest_unresolved_dep
  next_due_spec := LinkLayerNdCore.next_due_spec
  found_duplicate_spec := LinkLayerNdCore.found_duplicate_spec
  refresh_deadlines_spec := LinkLayerNdCore.refresh_deadlines_spec
  router_lifetime_spec := LinkLayerNdCore.router_lifetime_spec
  group_link_spec := LinkLayerNdWire.group_link_spec
  owe_nd_na_writable := owe_nd_na_writable_bridge
  apply6_spec := apply6_ndRecv
  resolve6_spec := resolve6_ndRecv
  timers_spec := fun inv hdue_le => by
    obtain ⟨s', es, q', timers_quiescent_full_post⟩ :=
      timers_quiescent_full inv hdue_le
    have htim := timers_quiescent_full_post.run
    have hruns := timers_quiescent_full_post.runs
    have hsil := timers_quiescent_full_post.silent
    have hnow' := timers_quiescent_full_post.now_eq
    have hrs := timers_quiescent_full_post.preserved
    have inv' := timers_quiescent_full_post.inv
    have hq' := timers_quiescent_full_post.quiescent
    exact ⟨s', es, q', htim, hnow', hrs.solicitations, hrs.enabled_at, hrs.rs_delay, hrs.last_rs, hrs.solicit_at,
      hruns, hsil, fun hnm hnod => runs_silent_preserves_not_overdue hruns hsil hnm hnod (owedNsMatched_of_stateInv inv), inv', hq'⟩
  expire_anycast_owed_spec := fun {s q} inv => by
    obtain ⟨s', es, q', expire_anycast_owed_post⟩ :=
      LinkLayerNdCore.expire_anycast_owed_spec inv
    have hexp := expire_anycast_owed_post.run
    have hruns := expire_anycast_owed_post.runs
    have hsil := expire_anycast_owed_post.silent
    have hs'_eq := expire_anycast_owed_post.frame
    have hs'_len := expire_anycast_owed_post.owed_len_le
    have hnoexp := expire_anycast_owed_post.anycast_fresh
    have hcl := expire_anycast_owed_post.deadline_clean
    have inv' := expire_anycast_owed_post.inv
    have hq_fields : q'.nd.own = q.nd.own ∧ q'.nd.cache = q.nd.cache ∧ q'.nd.routers = q.nd.routers ∧
        q'.nd.dest = q.nd.dest ∧ q'.nd.vars = q.nd.vars ∧ q'.nd.ipv6Disabled = q.nd.ipv6Disabled := by
      have hs'_nd : s'.nd = s.nd := by rw [hs'_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_, by rw [inv'.ipv6_enabled, inv.ipv6_enabled]⟩
      · rw [inv'.own_eq, inv.own_eq, hs'_nd]
      · funext a; rw [inv'.cache_eq, inv.cache_eq, hs'_nd]
      · funext a; rw [inv'.routers_eq, inv.routers_eq, hs'_nd]
      · funext a; rw [inv'.dests_eq, inv.dests_eq, hs'_nd]
      · rw [inv'.vars_eq, inv.vars_eq, hs'_nd]
    have hnoexp' : NoExpiredAnycast s' := by
      intro out hout t0 ht0
      have hs'_now : s'.now = s.now := by rw [hs'_eq]
      rw [hs'_now]; exact hnoexp out hout t0 ht0
    exact ⟨s', es, q', hexp, hs'_eq, hs'_len, hruns, hsil,
      hq_fields.1, hq_fields.2.1, hq_fields.2.2.1, hq_fields.2.2.2.1, hq_fields.2.2.2.2.1, hq_fields.2.2.2.2.2,
      fun hnm hnod => let ⟨h1, h2, _⟩ := hcl hnm hnod; ⟨h1, h2⟩, inv', hnoexp'⟩

end LinkLayerNdBridge
