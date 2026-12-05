import LinkLayer.Inv.State.FrameTactic
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Core.DadTimer
import LinkLayer.Lemmas.Nd.Core.DropOwed
import LinkLayer.Lemmas.Nd.Core.ExpireAnycastOwed
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.NeighbourTimer
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.StationSend

/-! # Neighbor Discovery core proofs for `Link<Arrays>`

This file: `prune_owed_loop0_spec`, `prune_owed_loop0_cache_fresh`, `prune_owed_loop1_spec`, `prune_owed_with_up_spec`, `prune_owed_spec`, `prune_owed_up_eq_before_due`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerNdCore

attribute [local instance] LinkLayerNdCore.instDecidableEqOwnState_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqReach_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqSolicit_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqIsRouter_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqRouters_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqQueued_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqEnabled_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqTargetLink_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqConfirmed_linkLayer

/-- What `prune_owed_loop0_spec` gives about `s'`, `es`, `q'`. -/
structure PruneOwedLoop0SpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (k : Usize) (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.prune_owed_loop0 Mem s s.now 8#usize k = ok
      (s'.medium, s'.address, s'.addresses, s'.addresses_len, s'.ipv4_broadcasts,
       s'.neighbours, s'.keep_ms, s'.nd, s'.owed, s'.owed_start,
       s'.owed_len, s'.owed_up, s'.owed_up_start, s'.owed_up_len,
       s'.now, s'.due, s'.unheld_since, s'.arp_due)
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  silent : (∀ e ∈ es, SilentAt c s.now.val e)
  now_eq : s'.now = s.now
  owed_eq : s'.owed = s.owed
  owed_start_eq : s'.owed_start = s.owed_start
  owed_len_eq : s'.owed_len = s.owed_len
  fields_kept : (s'.addresses_len = s.addresses_len ∧ s'.neighbours = s.neighbours ∧
      s'.unheld_since = s.unheld_since ∧ s'.keep_ms = s.keep_ms ∧ s'.arp_due = s.arp_due ∧
      s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len ∧
      RsFieldsUnchangedOrCleared s s' ∧
      s'.due.val ≤ s.due.val ∧
      (s'.due = core.num.U64.MAX →
        s' = s ∧
        (s'.owed_up_len = 0#usize → ∀ out ∈ owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop k.val),
          out.destination ≠ nd.ALL_NODES →
          ∃ n ∈ s.nd.cache.val, n.address ≠ 0#u128 ∧ n.address = out.destination)))
  inv : StateInv c s' q'

theorem prune_owed_loop0_spec {c : _root_.Link.Calls.Config} :
    ∀ (m : Nat) {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
      (k : Usize), k.val ≤ s.owed_len.val → s.owed_len.val - k.val = m →
      ∃ s' es q', PruneOwedLoop0SpecPost c s q k s' es q' := by
  intro m s q inv k hk hm
  obtain ⟨s', es, q', prune_owed_loop0_with_up_post⟩ :=
    prune_owed_loop0_with_up_spec m inv k hk hm
  have run := prune_owed_loop0_with_up_post.run
  have steps := prune_owed_loop0_with_up_post.runs
  have silent := prune_owed_loop0_with_up_post.silent
  have clock := prune_owed_loop0_with_up_post.now_eq
  have owed := prune_owed_loop0_with_up_post.owed_eq
  have start := prune_owed_loop0_with_up_post.owed_start_eq
  have len := prune_owed_loop0_with_up_post.owed_len_eq
  have fields := prune_owed_loop0_with_up_post.fields_kept
  have valid := prune_owed_loop0_with_up_post.inv
  exact ⟨s', es, q', { run := run,
                       runs := steps,
                       silent := silent,
                       now_eq := clock,
                       owed_eq := owed,
                       owed_start_eq := start,
                       owed_len_eq := len,
                       fields_kept := fields,
                       inv := valid }⟩

/-- `prune_owed_loop0` only modifies `nd.cache`, `nd.ns_unheld`, and `due`, and every non-empty
cache row after the loop either already existed in `s.nd.cache` or has `since = s.now`. -/
theorem prune_owed_loop0_cache_fresh {c : _root_.Link.Calls.Config} :
    ∀ (m : Nat) {s s' : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
      (k : Usize), k.val ≤ s.owed_len.val → s.owed_len.val - k.val = m →
      discovery.Link.prune_owed_loop0 Mem s s.now 8#usize k = ok
        (s'.medium, s'.address, s'.addresses, s'.addresses_len, s'.ipv4_broadcasts,
         s'.neighbours, s'.keep_ms, s'.nd, s'.owed, s'.owed_start,
         s'.owed_len, s'.owed_up, s'.owed_up_start, s'.owed_up_len,
         s'.now, s'.due, s'.unheld_since, s'.arp_due) →
      s' = { s with nd := { s.nd with cache := s'.nd.cache, ns_unheld := s'.nd.ns_unheld }, due := s'.due } ∧
      ∀ nb ∈ s'.nd.cache.val, nb.address ≠ 0#u128 → nb ∈ s.nd.cache.val ∨ nb.since = s.now := by
  intro m; induction m with
  | zero =>
    intro s s' q inv k hk hm hrun
    have hge : ¬ (k < s.owed_len) := fun h => by have : k.val < s.owed_len.val := h; omega
    rw [discovery.Link.prune_owed_loop0, ite_eq_right hge, ok.injEq] at hrun
    have hs'_eq : s' = s := by
      rcases s with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
      rcases s' with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
      simp only [Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hrun
      rfl
    subst hs'_eq
    exact ⟨rfl, fun _ h _ => Or.inl h⟩
  | succ m ih =>
    intro s s' q inv k hk hm hrun
    have hk_lt : k.val < s.owed_len.val := by omega
    have hlt : k < s.owed_len := hk_lt
    have hk8 : k.val < 8 := by have := inv.owed_len_le; omega
    obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s.owed_start k 8#usize inv.owed_start_lt hk8 (by decide)
    have hidx_val : idx.val = (s.owed_start.val + k.val) % 8 := by simpa using hidxv
    have hidx8 : idx.val < 8 := by rw [hidx_val]; omega
    have howed8 : s.owed.val.length = 8 := owed_len_8 s
    obtain ⟨item, hitem, -⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, howed8]; exact hidx8))
    obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := k) (y := 1#usize) (usize_add1_bound (by omega)))
    have hk1_val : k1.val = k.val + 1 := by simpa using hk1v
    rw [discovery.Link.prune_owed_loop0, ite_eq_left hlt] at hrun
    simp only [hidx, Std.bind_ok, mem_owed_ref, array_as_ref_eq, hitem] at hrun
    have hstep : ∃ s1 q1,
        (match item with
         | Owed.Arp _ => ok s
         | Owed.Nd out => do
             let o ← nd.Nd.entry Mem s.nd out.destination
             if (out.destination != nd.ALL_NODES && core.option.Option.is_none o) = true then
               discovery.Link.resolve6_now Mem s s.now out.destination
             else ok s) = ok s1 ∧
        s1 = { s with nd := { s.nd with cache := s1.nd.cache, ns_unheld := s1.nd.ns_unheld }, due := s1.due } ∧
        (∀ nb ∈ s1.nd.cache.val, nb.address ≠ 0#u128 → nb ∈ s.nd.cache.val ∨ nb.since = s.now) ∧
        StateInv c s1 q1 := by
      cases item with
      | Arp _ => exact ⟨s, q, rfl, rfl, fun _ h _ => Or.inl h, inv⟩
      | Nd out =>
        obtain ⟨oen, hoen, -⟩ := entry_spec s.nd out.destination
        by_cases hc : ((out.destination != nd.ALL_NODES) && core.option.Option.is_none oen) = true
        · obtain ⟨s1, _, q1, resolve6_now_post⟩ := resolve6_now_spec inv out.destination
          have hr6 := resolve6_now_post.run
          have inv1 := resolve6_now_post.inv
          obtain ⟨hs1_eq, hfr1⟩ := resolve6_now_cache_fresh inv out.destination hr6
          exact ⟨s1, q1, by simp only [hoen, Std.bind_ok, hc, ↓reduceIte]; exact hr6, hs1_eq, hfr1, inv1⟩
        · have hcf : ((out.destination != nd.ALL_NODES) && core.option.Option.is_none oen) = false := by
            cases h : ((out.destination != nd.ALL_NODES) && core.option.Option.is_none oen) <;> simp_all
          exact ⟨s, q, by simp only [hoen, Std.bind_ok, hcf, Bool.false_eq_true, ↓reduceIte], rfl, fun _ h _ => Or.inl h, inv⟩
    obtain ⟨s1, q1, hs1_exec, hs1_eq, hfr1, inv1⟩ := hstep
    have hs1_now : s1.now = s.now := by rw [hs1_eq]
    have hs1_olen : s1.owed_len = s.owed_len := by rw [hs1_eq]
    have hrun' : discovery.Link.prune_owed_loop0 Mem s1 s1.now 8#usize k1 = ok
        (s'.medium, s'.address, s'.addresses, s'.addresses_len, s'.ipv4_broadcasts,
         s'.neighbours, s'.keep_ms, s'.nd, s'.owed, s'.owed_start,
         s'.owed_len, s'.owed_up, s'.owed_up_start, s'.owed_up_len,
         s'.now, s'.due, s'.unheld_since, s'.arp_due) := by
      have htmp : (do
          let self1 ←
            match item with
            | Owed.Arp _ => ok s
            | Owed.Nd out => do
                let o ← nd.Nd.entry Mem s.nd out.destination
                if (out.destination != nd.ALL_NODES && core.option.Option.is_none o) = true then
                  discovery.Link.resolve6_now Mem s s.now out.destination
                else ok s
          let k1_ ← k + 1#usize
          discovery.Link.prune_owed_loop0 Mem self1 s.now 8#usize k1_) =
          discovery.Link.prune_owed_loop0 Mem s1 s1.now 8#usize k1 := by
        rw [hs1_exec, Std.bind_ok, hk1, Std.bind_ok, hs1_now]
      exact htmp.symm.trans hrun
    obtain ⟨hs'_s1, hfr2⟩ := ih inv1 k1 (by rw [hs1_olen]; omega) (by rw [hs1_olen]; omega) hrun'
    refine ⟨by rw [hs'_s1, hs1_eq], fun nb hnb hnbz => ?_⟩
    rcases hfr2 nb hnb hnbz with h1 | h2
    · exact hfr1 nb h1 hnbz
    · exact Or.inr (h2.trans hs1_now)

/-- Pass 2 loop invariant for `discovery.Link.prune_owed_loop1`:
updates each non-`ALL_NODES` ND item in `s.owed` to `Known` (with the cached MAC) or `Resolve`
(dropping the oldest unresolved NA on overflow), never mutating `s.nd`, `q.nd.cache`, or any
non-`owed` field of `s`. Establishes post-prune invariant (b) and preserves (a) and (c). -/
theorem prune_owed_loop1_spec {c : _root_.Link.Calls.Config} :
    ∀ (m : Nat) {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
      (j : Usize), j.val ≤ s.owed_len.val → 2 * s.owed_len.val - j.val ≤ m →
      (∀ out ∈ owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8),
        ∀ t0 : U64, out.anycast_at = .At t0 → s.now.val < t0.val + 1001) →
      (s.due = core.num.U64.MAX → s.owed_up_len = 0#usize →
        ∀ out ∈ owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8),
          out.destination ≠ nd.ALL_NODES →
          ∃ n ∈ s.nd.cache.val, n.address ≠ 0#u128 ∧ n.address = out.destination) →
      (∀ out, Owed.Nd out ∈ (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take j.val →
        out.target_link = .Known →
        _root_.Link.Nd.isMulticast (ip6Of out.destination) = false →
        ∃ en, q.nd.cache (ip6Of out.destination) = some en ∧ en.reach ≠ .incomplete ∧
          en.linkAddr = some (macOf out.to)) →
      ∃ s' es q',
        discovery.Link.prune_owed_loop1 Mem s.nd s.owed s.owed_start s.owed_len 8#usize j = ok s'.owed ∧
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
        (∀ e ∈ es, SilentAt c s.now.val e) ∧
        s' = { s with owed := s'.owed } ∧
        q'.nd.cache = q.nd.cache ∧
        (∀ out ∈ owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8),
          ∀ t0 : U64, out.anycast_at = .At t0 → s'.now.val < t0.val + 1001) ∧
        (∀ out, Owed.Nd out ∈ ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 →
          out.target_link = .Known →
          _root_.Link.Nd.isMulticast (ip6Of out.destination) = false →
          ∃ en, q'.nd.cache (ip6Of out.destination) = some en ∧ en.reach ≠ .incomplete ∧
            en.linkAddr = some (macOf out.to)) ∧
        (s'.due = core.num.U64.MAX → s'.owed_up_len = 0#usize →
          ∀ out ∈ owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8),
            out.destination ≠ nd.ALL_NODES →
            ∃ n ∈ s'.nd.cache.val, n.address ≠ 0#u128 ∧ n.address = out.destination) ∧
        StateInv c s' q' := by
  intro m; induction m with
  | zero =>
    intro s q inv j hj hm hnoexp hmax_cache hknown_pre
    have hj_eq : j.val = s.owed_len.val := by omega
    have hge : ¬ (j < s.owed_len) := fun h => by have : j.val < s.owed_len.val := h; omega
    have htake : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take j.val =
        ringElems s.owed.val s.owed_start.val s.owed_len.val 8 := by
      rw [List.take_of_length_le (by simp [ringElems, hj_eq])]
    refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, rfl, hnoexp, htake ▸ hknown_pre, hmax_cache, inv⟩
    rw [discovery.Link.prune_owed_loop1, ite_eq_right hge]
  | succ m ih =>
    intro s q inv j hj hm hnoexp hmax_cache hknown_pre
    by_cases hlt : j < s.owed_len
    · have hj_lt : j.val < s.owed_len.val := hlt
      have hj8 : j.val < 8 := by have := inv.owed_len_le; omega
      obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s.owed_start j 8#usize inv.owed_start_lt hj8 (by decide)
      have hidx_val : idx.val = (s.owed_start.val + j.val) % 8 := by simpa using hidxv
      have hidx8 : idx.val < 8 := by rw [hidx_val]; omega
      have howed8 : s.owed.val.length = 8 := owed_len_8 s
      obtain ⟨item, hitem, hitemv⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, howed8]; exact hidx8))
      have hitem_eq : item = s.owed.val.getD ((s.owed_start.val + j.val) % 8) NOTHING_OWED := by
        simp only [Array.val_to_slice] at hitemv
        rw [hitemv, ← hidx_val, LinkStationSend.getD_eq _ _ _ (by rw [howed8]; exact hidx8)]
      have hring_split : ringElems s.owed.val s.owed_start.val s.owed_len.val 8 =
          (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take j.val ++
            item :: (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (j.val + 1) := by
        have hlen_r : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).length = s.owed_len.val := by simp [ringElems]
        have hget : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[j.val]'(by omega) = item := by
          simp only [ringElems, List.getElem_map, List.getElem_range]; exact hitem_eq.symm
        conv_lhs => rw [← List.take_append_drop j.val (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)]
        rw [List.drop_eq_getElem_cons (by omega), hget]
      have htake_succ : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take (j.val + 1) =
          (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take j.val ++ [item] := by
        have hlen_r : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).length = s.owed_len.val := by simp [ringElems]
        have hget : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[j.val]'(by omega) = item := by
          simp only [ringElems, List.getElem_map, List.getElem_range]; exact hitem_eq.symm
        rw [List.take_succ_eq_append_getElem (by omega), hget]
      cases hitem_c : item with
      | Arp a =>
        obtain ⟨j1, hj1, hj1v⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := j) (y := 1#usize) (usize_add1_bound (by omega)))
        have hj1_val : j1.val = j.val + 1 := by simpa using hj1v
        have hkp1 : ∀ out, Owed.Nd out ∈ (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take j1.val →
            out.target_link = .Known → _root_.Link.Nd.isMulticast (ip6Of out.destination) = false →
            ∃ en, q.nd.cache (ip6Of out.destination) = some en ∧ en.reach ≠ .incomplete ∧ en.linkAddr = some (macOf out.to) := by
          rw [hj1_val, htake_succ, hitem_c]; intro out hout
          rcases List.mem_append.mp hout with h1 | h2
          · exact hknown_pre out h1
          · simp at h2
        obtain ⟨s', es, q', hloop, hruns, hsil, hs'_eq, hqc, hnoexp', hknown', hmax', hinv'⟩ :=
          ih inv j1 (by omega) (by omega) hnoexp hmax_cache hkp1
        refine ⟨s', es, q', ?_, hruns, hsil, hs'_eq, hqc, hnoexp', hknown', hmax', hinv'⟩
        rw [discovery.Link.prune_owed_loop1, ite_eq_left hlt]
        simp only [hidx, Std.bind_ok, mem_owed_ref, array_as_ref_eq, hitem, hitem_c, hj1]
        exact hloop
      | Nd out =>
        have hout_mem_all : out ∈ owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) := by
          rw [hring_split, hitem_c, owedNds_append]
          exact List.mem_append_right _ List.mem_cons_self
        by_cases hall : out.destination = nd.ALL_NODES
        · obtain ⟨j1, hj1, hj1v⟩ := LinkStationSend.ok_of_spec
            (Usize.add_spec (x := j) (y := 1#usize) (usize_add1_bound (by omega)))
          have hj1_val : j1.val = j.val + 1 := by simpa using hj1v
          have hkp1 : ∀ out', Owed.Nd out' ∈ (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take j1.val →
              out'.target_link = .Known → _root_.Link.Nd.isMulticast (ip6Of out'.destination) = false →
              ∃ en, q.nd.cache (ip6Of out'.destination) = some en ∧ en.reach ≠ .incomplete ∧ en.linkAddr = some (macOf out'.to) := by
            rw [hj1_val, htake_succ, hitem_c]; intro out' hout' hkn hnm
            rcases List.mem_append.mp hout' with h1 | h2
            · exact hknown_pre out' h1 hkn hnm
            · simp only [List.mem_singleton, Owed.Nd.injEq] at h2; subst h2
              rw [hall, ip6Of_allNodes] at hnm
              have : _root_.Link.Nd.isMulticast _root_.Link.Nd.allNodes = true := by decide
              rw [this] at hnm; cases hnm
          obtain ⟨s', es, q', hloop, hruns, hsil, hs'_eq, hqc, hnoexp', hknown', hmax', hinv'⟩ :=
            ih inv j1 (by omega) (by omega) hnoexp hmax_cache hkp1
          refine ⟨s', es, q', ?_, hruns, hsil, hs'_eq, hqc, hnoexp', hknown', hmax', hinv'⟩
          rw [discovery.Link.prune_owed_loop1, ite_eq_left hlt]
          simp only [hidx, Std.bind_ok, mem_owed_ref, array_as_ref_eq, hitem, hitem_c, hall, bne_self_eq_false,
            Bool.false_eq_true, ↓reduceIte, hj1]
          exact hloop
        · obtain ⟨ores, hores_exec, hores_some, hores_none⟩ := resolved_iff_cache inv out.destination
          obtain ⟨a_to, tl, hmatch, hknown_fact, hres_fact⟩ : ∃ (a_to : Std.Array U8 6#usize) (tl : ndwire.TargetLink),
              (match ores with
                | none => ok (out.to, ndwire.TargetLink.Resolve)
                | some link => ok (link, ndwire.TargetLink.Known)) = ok (a_to, tl) ∧
              (tl = .Known → ∃ en, q.nd.cache (ip6Of out.destination) = some en ∧ en.reach ≠ .incomplete ∧
                en.linkAddr = some (macOf a_to)) ∧
              (tl = .Resolve → (q.nd.cache (ip6Of out.destination)).all (·.reach == .incomplete) = true) := by
            cases hores_c : ores with
            | some link =>
              obtain ⟨en_c, h1, h2, h3⟩ := hores_some link hores_c
              refine ⟨link, .Known, rfl, fun _ => ⟨en_c, h1, h2, h3⟩, ?_⟩
              intro h; cases h
            | none =>
              refine ⟨out.to, .Resolve, rfl, ?_, ?_⟩
              · intro h; cases h
              intro _
              cases hc : q.nd.cache (ip6Of out.destination) with
              | none => rfl
              | some en_q =>
                have hinc := hores_none hores_c en_q hc
                simp [hinc]
          let out' : ndwire.NdOut := { out with «to» := a_to, target_link := tl }
          obtain ⟨sl2, hsl2, hsl2v⟩ := LinkStationSend.ok_of_spec
            (Slice.update_spec s.owed.to_slice idx (Owed.Nd out') (by simp [Slice.length, Array.val_to_slice, howed8]; exact hidx8))
          let ow_arr : Std.Array Owed 8#usize := arrayMutBack s.owed sl2
          have how_val : ow_arr.val = s.owed.val.set idx.val (Owed.Nd out') := by
            have hb : sl2.val = s.owed.val.set idx.val (Owed.Nd out') := by rw [hsl2v, slice_set_val, Array.val_to_slice]
            exact (arrayMutBack_val s.owed sl2 (by rw [hb, List.length_set, howed8]; rfl)).trans hb
          let s1 : ArrayLink := { s with owed := ow_arr }
          have hring1 : ringElems ow_arr.val s.owed_start.val s.owed_len.val 8 =
              (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take j.val ++
                Owed.Nd out' :: (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (j.val + 1) := by
            rw [how_val, hidx_val,
              ringElems_set_at s.owed.val s.owed_start.val s.owed_len.val 8 j.val (Owed.Nd out') howed8 inv.owed_start_lt inv.owed_len_le hj_lt]
            have hlen_r : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).length = s.owed_len.val := by simp [ringElems]
            apply List.ext_getElem
            · simp [hlen_r]; omega
            · intro i hi1 hi2
              by_cases hij : i = j.val
              · subst hij; rw [List.getElem_set_self, List.getElem_append_right (by simp [List.length_take, hlen_r])]
                simp [List.length_take, hlen_r, Nat.min_eq_left (Nat.le_of_lt hj_lt)]
              · rw [List.getElem_set_ne (Ne.symm hij)]
                by_cases hilt : i < j.val
                · rw [List.getElem_append_left (by simp [List.length_take, hlen_r]; omega), List.getElem_take]
                · rw [List.getElem_append_right (by simp [List.length_take, hlen_r]; omega)]
                  have hlt_t : ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take j.val).length = j.val := by
                    rw [List.length_take, hlen_r]; omega
                  have hsub : i - ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take j.val).length = (i - j.val - 1) + 1 := by omega
                  simp only [hsub, List.getElem_cons_succ, List.getElem_drop]
                  congr 1; omega
          have harps1 : owedArps (ringElems ow_arr.val s.owed_start.val s.owed_len.val 8) =
              owedArps (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) := by
            rw [hring1, owedArps_append]; conv_rhs => rw [hring_split, hitem_c]
            rw [owedArps_append]; rfl
          obtain ⟨dr, lv, hperm, hdrop_inv, hlive_rel⟩ := inv.owed_nd_rel
          have hnds0 : owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) =
              owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take j.val) ++
                out :: owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (j.val + 1)) := by
            conv_lhs => rw [hring_split, hitem_c]
            rw [owedNds_append]; rfl
          have hnds1 : owedNds (ringElems ow_arr.val s.owed_start.val s.owed_len.val 8) =
              owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take j.val) ++
                out' :: owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (j.val + 1)) := by
            rw [hring1, owedNds_append]; rfl
          rw [hnds0] at hlive_rel
          obtain ⟨l1, sol, l2, list_forall2_split_mid_post⟩ := list_forall2_split_mid hlive_rel
          have hlv_eq := list_forall2_split_mid_post.split
          have hpre_r := list_forall2_split_mid_post.pre_rel
          have hrel_sol := list_forall2_split_mid_post.mid_rel
          have hpost_r := list_forall2_split_mid_post.post_rel
          subst hlv_eq
          have hrel_k : NdNaRel c q s.address out' sol := by
            have hsrc_eq := ndNaRel_non_allNodes_src hrel_sol hall
            obtain ⟨r1, r2, r3, r4, _, r6, r7, r8, r9, r10, r11, r12, r13, r14⟩ := hrel_sol
            refine ⟨r1, r2, r3, r4, ?_, r6, r7, r8, r9, r10, r11, r12, r13, r14⟩
            have hnm : _root_.Link.Nd.isMulticast (_root_.Link.Nd.Host.naReply false (macOf s.address) sol.ip.src sol.ip.dst sol.target
                (q.nd.own.any fun o => o.address == sol.target && o.anycast) false true).destination = false := by
              rw [← r3, hsrc_eq.2]; exact r11
            cases htl : tl with
            | Known =>
              obtain ⟨en_c, hcache_en, hrc_ne, hlink_match⟩ := hknown_fact htl
              dsimp only [out']; rw [htl]
              rw [hnm]; simp only [Bool.false_eq_true, ↓reduceIte]
              intro en hen _
              rw [← r3, hcache_en, Option.some.injEq] at hen; subst hen; exact hlink_match
            | Resolve =>
              dsimp only [out']; rw [htl]
              exact ⟨hnm, by rw [← r3]; exact hres_fact htl⟩
          have hlive1 : List.Forall₂ (NdNaRel c q s.address) (owedNds (ringElems ow_arr.val s.owed_start.val s.owed_len.val 8)) (l1 ++ sol :: l2) := by
            rw [hnds1]
            exact list_forall2_append hpre_r (List.Forall₂.cons hrel_k hpost_r)
          have hinv1 : StateInv c s1 q :=
            (LinkStateFrame.inv_frame inv [.owed] []
              (by frame_same)
              (by frame_same)
              (by
                state_frame_rest
                case owedArpRel =>
                  change List.Forall₂ _ (owedArps (ringElems ow_arr.val _ _ _)) _; rw [harps1]; exact inv.owed_arp_rel
                case owedNdRel =>
                  exact ⟨dr, l1 ++ sol :: l2, hperm, hdrop_inv, hlive1⟩))
          have hnoexp1 : ∀ out'' ∈ owedNds (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8),
              ∀ t0 : U64, out''.anycast_at = .At t0 → s1.now.val < t0.val + 1001 := by
            change ∀ out'' ∈ owedNds (ringElems ow_arr.val s.owed_start.val s.owed_len.val 8), _
            rw [hnds1]; intro out'' hout''
            rcases List.mem_append.mp hout'' with h1 | h2
            · exact hnoexp out'' (by rw [hnds0]; exact List.mem_append_left _ h1)
            · rcases List.mem_cons.mp h2 with rfl | h3
              · exact hnoexp out hout_mem_all
              · exact hnoexp out'' (by rw [hnds0]; exact List.mem_append_right _ (List.mem_cons_of_mem _ h3))
          have hmax_cache1 : s1.due = core.num.U64.MAX → s1.owed_up_len = 0#usize →
              ∀ out'' ∈ owedNds (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8),
                out''.destination ≠ nd.ALL_NODES →
                ∃ n ∈ s1.nd.cache.val, n.address ≠ 0#u128 ∧ n.address = out''.destination := by
            intro hmax quiet out'' hout''
            change out'' ∈ owedNds (ringElems ow_arr.val s.owed_start.val s.owed_len.val 8) at hout''
            rw [hnds1] at hout''
            rcases List.mem_append.mp hout'' with h1 | h2
            · exact hmax_cache hmax (by simpa [s1] using quiet) out'' (by rw [hnds0]; exact List.mem_append_left _ h1)
            · rcases List.mem_cons.mp h2 with rfl | h3
              · exact hmax_cache hmax (by simpa [s1] using quiet) out hout_mem_all
              · exact hmax_cache hmax (by simpa [s1] using quiet) out'' (by rw [hnds0]; exact List.mem_append_right _ (List.mem_cons_of_mem _ h3))
          obtain ⟨j1, hj1, hj1v⟩ := LinkStationSend.ok_of_spec
            (Usize.add_spec (x := j) (y := 1#usize) (usize_add1_bound (by omega)))
          have hj1_val : j1.val = j.val + 1 := by simpa using hj1v
          have hkp1 : ∀ out'', Owed.Nd out'' ∈ (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8).take j1.val →
              out''.target_link = .Known → _root_.Link.Nd.isMulticast (ip6Of out''.destination) = false →
              ∃ en, q.nd.cache (ip6Of out''.destination) = some en ∧ en.reach ≠ .incomplete ∧ en.linkAddr = some (macOf out''.to) := by
            change ∀ out'', Owed.Nd out'' ∈ (ringElems ow_arr.val s.owed_start.val s.owed_len.val 8).take j1.val → _
            have ht1 : (ringElems ow_arr.val s.owed_start.val s.owed_len.val 8).take j1.val =
                (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take j.val ++ [Owed.Nd out'] := by
              rw [hring1, hj1_val, List.take_append]
              have hlt_t : ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take j.val).length = j.val := by
                simp [ringElems]; omega
              rw [List.take_of_length_le (by omega), hlt_t, show j.val + 1 - j.val = 1 by omega]; rfl
            rw [ht1]; intro out'' hout'' hkn hnm
            rcases List.mem_append.mp hout'' with h1 | h2
            · exact hknown_pre out'' h1 hkn hnm
            · simp only [List.mem_singleton, Owed.Nd.injEq] at h2; subst h2
              exact hknown_fact hkn
          obtain ⟨s', es, q', hloop, hruns, hsil, hs'_eq, hqc, hnoexp', hknown', hmax', hinv'⟩ :=
            ih hinv1 j1 (by change j1.val ≤ s.owed_len.val; omega) (by change 2 * s.owed_len.val - j1.val ≤ m; omega)
              hnoexp1 hmax_cache1 hkp1
          refine ⟨s', es, q', ?_, hruns, hsil, by rw [hs'_eq], hqc, hnoexp', hknown', hmax', hinv'⟩
          rw [discovery.Link.prune_owed_loop1, ite_eq_left hlt]
          simp only [hidx, Std.bind_ok, mem_owed_ref, array_as_ref_eq, hitem, hitem_c, bne_iff_ne, ne_eq, hall,
            not_false_eq_true, ↓reduceIte, hores_exec]
          cases ores with
          | none =>
            simp only [ok.injEq, Prod.mk.injEq] at hmatch
            obtain ⟨rfl, rfl⟩ := hmatch
            simp only [Std.bind_ok, uncurry_apply_pair, mem_owed_mut, array_as_mut_eq]
            rw [hsl2, Std.bind_ok, hj1, Std.bind_ok]; exact hloop
          | some link =>
            simp only [ok.injEq, Prod.mk.injEq] at hmatch
            obtain ⟨rfl, rfl⟩ := hmatch
            simp only [Std.bind_ok, uncurry_apply_pair, mem_owed_mut, array_as_mut_eq]
            rw [hsl2, Std.bind_ok, hj1, Std.bind_ok]; exact hloop
    · have hge : ¬ (j < s.owed_len) := hlt
      have hj_eq : j.val = s.owed_len.val := by have : ¬ (j.val < s.owed_len.val) := hlt; omega
      have htake : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take j.val =
          ringElems s.owed.val s.owed_start.val s.owed_len.val 8 := by
        rw [List.take_of_length_le (by simp [ringElems, hj_eq])]
      refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, rfl, hnoexp, htake ▸ hknown_pre, hmax_cache, inv⟩
      rw [discovery.Link.prune_owed_loop1, ite_eq_right hge]

/-- What `prune_owed_with_up_spec` gives about `s'`, `es`, `q'`. -/
structure PruneOwedWithUpSpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.prune_owed Mem s s.now = ok s'
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  silent : (∀ e ∈ es, SilentAt c s.now.val e)
  now_eq : s'.now = s.now
  anycast_fresh : (∀ out ∈ owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8),
      ∀ t0 : U64, out.anycast_at = .At t0 → s'.now.val < t0.val + 1001)
  known : (∀ out, Owed.Nd out ∈ ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 →
      out.target_link = .Known →
      _root_.Link.Nd.isMulticast (ip6Of out.destination) = false →
      ∃ en, q'.nd.cache (ip6Of out.destination) = some en ∧ en.reach ≠ .incomplete ∧
        en.linkAddr = some (macOf out.to))
  max_resolved : (s'.due = core.num.U64.MAX → s'.owed_up_len = 0#usize →
      ∀ out, Owed.Nd out ∈ ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 →
        out.target_link = .Resolve →
        ∃ n ∈ s'.nd.cache.val, n.address ≠ 0#u128 ∧ n.address = out.destination)
  fields_kept : (s'.addresses_len = s.addresses_len ∧ s'.neighbours = s.neighbours ∧
      s'.unheld_since = s.unheld_since ∧ s'.keep_ms = s.keep_ms ∧ s'.arp_due = s.arp_due ∧
      s.owed_up_len.val ≤ s'.owed_up_len.val ∧
      s'.nd.own_len = s.nd.own_len ∧
      (s.now.val < s.due.val → s'.nd.own = s.nd.own) ∧
      RsFieldsUnchangedOrCleared s s')
  inv : StateInv c s' q'
  owed_up_len_eq : (s.now.val < s.due.val → s'.owed_up_len = s.owed_up_len)

/-- Full spec for `discovery.Link.prune_owed`:
1. Runs due timers if `s.now ≥ s.due`.
2. Expires anycast NAs via `expire_anycast_owed`.
3. Pass 1 (`prune_owed_loop0`): calls `resolve6_now` on non-`ALL_NODES` cache misses.
4. Pass 2 (`prune_owed_loop1`): updates `Known`/`Resolve` against the final cache and drops
   overflowing unresolved NAs.
Preserves `StateInv`, all ARP/RS-unrelated fields (and `s.nd.own` when `s.now < s.due`), and
establishes all three post-prune invariants (no expired anycast NA, every non-multicast `Known`
NA matches the resolved cache entry, and when `s'.due = U64.MAX` every `Resolve` NA has an entry
in `s'.nd.cache`). -/
theorem prune_owed_with_up_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) :
    ∃ s' es q', PruneOwedWithUpSpecPost c s q s' es q' := by
  have htm : ∃ s1 es1 q1,
      (if s.now ≥ s.due then discovery.Link.timers Mem s s.now else ok s) = ok s1 ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es1 q1 ∧
      (∀ e ∈ es1, SilentAt c s.now.val e) ∧
      s1.now = s.now ∧
      (s1.addresses_len = s.addresses_len ∧ s1.neighbours = s.neighbours ∧
       s1.unheld_since = s.unheld_since ∧ s1.keep_ms = s.keep_ms ∧
       s1.arp_due = s.arp_due ∧ s1.nd.own_len = s.nd.own_len ∧
       (s.now.val < s.due.val → s1.nd.own = s.nd.own) ∧
       (s.now.val < s.due.val → s1 = s) ∧
       RsFieldsUnchangedOrCleared s s1) ∧
      StateInv c s1 q1 := by
    by_cases hdue : s.due ≤ s.now
    · obtain ⟨s1, es1, q1, timers_post⟩ := timers_spec inv hdue
      have ht := timers_post.run
      have hr := timers_post.runs
      have hs := timers_post.silent
      have hnow1 := timers_post.now_eq
      obtain ⟨ha1, hnb1, huh1, hkm1, had1, hownl1, _, hrs1⟩ := timers_post.fields_kept
      have hinv1 := timers_post.inv
      exact ⟨s1, es1, q1, by rw [ite_eq_left hdue]; exact ht, hr, hs, hnow1,
        ⟨ha1, hnb1, huh1, hkm1, had1, hownl1,
         fun hlt => by have : s.due.val ≤ s.now.val := hdue; omega,
         fun hlt => by have : s.due.val ≤ s.now.val := hdue; omega, hrs1⟩,
        hinv1⟩
    · exact ⟨s, [], q, by rw [ite_eq_right hdue], .nil rfl, by simp, rfl,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, rsFieldsUnchangedOrCleared_refl s⟩, inv⟩
  obtain ⟨s1, es1, q1, hs1_exec, hruns1, hsil1, hs1_now,
    ⟨ha1, hnb1, huh1, hkm1, had1, hownl1, hown1, hident1, hrs1⟩, hinv1⟩ := htm
  obtain ⟨s2, es2, q2, expire_anycast_owed_post⟩ :=
    expire_anycast_owed_spec hinv1
  have hexp_exec := expire_anycast_owed_post.run
  have hruns2 := expire_anycast_owed_post.runs
  have hsil2 := expire_anycast_owed_post.silent
  have hs2_eq := expire_anycast_owed_post.frame
  have hnoexp2 := expire_anycast_owed_post.anycast_fresh
  have hinv2 := expire_anycast_owed_post.inv
  have hs2_now : s2.now = s1.now := by rw [hs2_eq]
  have hlen8 : s2.owed.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Slice.length, Array.val_to_slice, owed_len_8]
  obtain ⟨s3, es3, q3, prune_owed_loop0_with_up_post⟩ :=
    prune_owed_loop0_with_up_spec s2.owed_len.val hinv2 0#usize (Nat.zero_le _) (by simp)
  have hloop0 := prune_owed_loop0_with_up_post.run
  have hruns3 := prune_owed_loop0_with_up_post.runs
  have hsil3 := prune_owed_loop0_with_up_post.silent
  have hs3_now := prune_owed_loop0_with_up_post.now_eq
  have hs3_ow := prune_owed_loop0_with_up_post.owed_eq
  have hs3_ost := prune_owed_loop0_with_up_post.owed_start_eq
  have hs3_olen := prune_owed_loop0_with_up_post.owed_len_eq
  obtain ⟨ha3, hnb3, huh3, hkm3, had3, hown3, hownl3, hrs3, _, hmax3⟩ := prune_owed_loop0_with_up_post.fields_kept
  have hinv3 := prune_owed_loop0_with_up_post.inv
  have hup3 := prune_owed_loop0_with_up_post.owed_up_len_eq
  have hnoexp3 : ∀ out ∈ owedNds (ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8),
      ∀ t0 : U64, out.anycast_at = .At t0 → s3.now.val < t0.val + 1001 := by
    rw [hs3_ow, hs3_ost, hs3_olen, hs3_now, hs2_now]; exact hnoexp2
  have hmax_cache3 : s3.due = core.num.U64.MAX → s3.owed_up_len = 0#usize →
      ∀ out ∈ owedNds (ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8),
        out.destination ≠ nd.ALL_NODES →
        ∃ n ∈ s3.nd.cache.val, n.address ≠ 0#u128 ∧ n.address = out.destination := by
    intro hmax quiet out hout hne_all
    obtain ⟨hs3_s2, hhit⟩ := hmax3 hmax
    rw [hs3_s2] at hout ⊢
    exact hhit quiet out (by simpa using hout) hne_all
  obtain ⟨s', es4, q', hloop1, hruns4, hsil4, hs'_eq, _, hnoexp', hknown', hmax_cache', hinv'⟩ :=
    prune_owed_loop1_spec (2 * s3.owed_len.val) hinv3 0#usize (Nat.zero_le _) (by simp)
      hnoexp3 hmax_cache3 (by intro out hout; simp at hout)
  have hruns_all := runs_append hruns1 (runs_append hruns2 (runs_append hruns3 hruns4))
  have hs'_now_s3 : s'.now = s3.now := by rw [hs'_eq]
  have hs'_now : s'.now = s.now := hs'_now_s3.trans (hs3_now.trans (hs2_now.trans hs1_now))
  have hsil_all : ∀ e ∈ es1 ++ (es2 ++ (es3 ++ es4)), SilentAt c s.now.val e := by
    intro e he
    rcases List.mem_append.mp he with h1 | h234
    · exact hsil1 e h1
    · rcases List.mem_append.mp h234 with h2 | h34
      · exact hs1_now ▸ hsil2 e h2
      · rcases List.mem_append.mp h34 with h3 | h4
        · exact (hs2_now.trans hs1_now) ▸ hsil3 e h3
        · exact (hs3_now.trans (hs2_now.trans hs1_now)) ▸ hsil4 e h4
  have hresolve_cache : s'.due = core.num.U64.MAX → s'.owed_up_len = 0#usize →
      ∀ out, Owed.Nd out ∈ ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 →
        out.target_link = .Resolve →
        ∃ n ∈ s'.nd.cache.val, n.address ≠ 0#u128 ∧ n.address = out.destination := by
    intro hmax quiet out hout hres
    have hout_nd : out ∈ owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8) :=
      List.mem_filterMap.mpr ⟨Owed.Nd out, hout, rfl⟩
    obtain ⟨_, lv, _, _, hlive_rel⟩ := hinv'.owed_nd_rel
    obtain ⟨sol, _, hrel⟩ := list_forall2_mem_left hlive_rel hout_nd
    have hnm : _root_.Link.Nd.isMulticast (ip6Of out.destination) = false := by
      have h5 := hrel.target_link_ok
      rw [hres] at h5
      rw [hrel.destination_eq]; exact h5.1
    have hne_all : out.destination ≠ nd.ALL_NODES := by
      intro hall; rw [hall, ip6Of_allNodes] at hnm
      have : _root_.Link.Nd.isMulticast _root_.Link.Nd.allNodes = true := by decide
      rw [this] at hnm; cases hnm
    exact hmax_cache' hmax quiet out hout_nd hne_all
  have hs'_fields : s'.addresses_len = s.addresses_len ∧ s'.neighbours = s.neighbours ∧
      s'.unheld_since = s.unheld_since ∧ s'.keep_ms = s.keep_ms ∧ s'.arp_due = s.arp_due ∧
      s.owed_up_len.val ≤ s'.owed_up_len.val ∧
      s'.nd.own_len = s.nd.own_len ∧
      (s.now.val < s.due.val → s'.nd.own = s.nd.own) ∧
      RsFieldsUnchangedOrCleared s s' := by
    have ⟨ha2, hnb2, huh2, hkm2, had2, hownl2, hown2, hrs2⟩ :
        s2.addresses_len = s1.addresses_len ∧ s2.neighbours = s1.neighbours ∧
        s2.unheld_since = s1.unheld_since ∧ s2.keep_ms = s1.keep_ms ∧
        s2.arp_due = s1.arp_due ∧ s2.nd.own_len = s1.nd.own_len ∧ s2.nd.own = s1.nd.own ∧
        RsFieldsUnchangedOrCleared s1 s2 := by
      rw [hs2_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rsFieldsUnchangedOrCleared_refl s1⟩
    have ⟨ha4, hnb4, huh4, hkm4, had4, hownl4, hown4, hrs4⟩ :
        s'.addresses_len = s3.addresses_len ∧ s'.neighbours = s3.neighbours ∧
        s'.unheld_since = s3.unheld_since ∧ s'.keep_ms = s3.keep_ms ∧
        s'.arp_due = s3.arp_due ∧ s'.nd.own_len = s3.nd.own_len ∧ s'.nd.own = s3.nd.own ∧
        RsFieldsUnchangedOrCleared s3 s' := by
      rw [hs'_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rsFieldsUnchangedOrCleared_refl s3⟩
    exact ⟨ha4.trans (ha3.trans (ha2.trans ha1)),
      hnb4.trans (hnb3.trans (hnb2.trans hnb1)),
      huh4.trans (huh3.trans (huh2.trans huh1)),
      hkm4.trans (hkm3.trans (hkm2.trans hkm1)),
      had4.trans (had3.trans (had2.trans had1)),
      owed_up_len_le_of_silent_runs inv hinv' hruns_all hsil_all,
      hownl4.trans (hownl3.trans (hownl2.trans hownl1)),
      fun hlt => hown4.trans (hown3.trans (hown2.trans (hown1 hlt))),
      rsFieldsUnchangedOrCleared_trans hrs1
        (rsFieldsUnchangedOrCleared_trans hrs2 (rsFieldsUnchangedOrCleared_trans hrs3 hrs4))⟩
  refine ⟨s', es1 ++ (es2 ++ (es3 ++ es4)), q', { run := ?_,
                                                  runs := hruns_all,
                                                  silent := hsil_all,
                                                  now_eq := hs'_now,
                                                  anycast_fresh := hnoexp',
                                                  known := hknown',
                                                  max_resolved := hresolve_cache,
                                                  fields_kept := hs'_fields,
                                                  inv := hinv',
                                                  owed_up_len_eq := ?_ }⟩
  ·
    unfold discovery.Link.prune_owed
    rw [hs1_exec, Std.bind_ok, ← hs1_now, hexp_exec, Std.bind_ok, ← hs2_now]
    simp only [mem_owed_ref, array_as_ref_eq, Std.bind_ok, hlen8, hloop0, uncurry_apply_pair, hloop1]
    rw [hs'_eq]
  · intro early
    have up4 : s'.owed_up_len = s3.owed_up_len := by rw [hs'_eq]
    have up2 : s2.owed_up_len = s1.owed_up_len := by rw [hs2_eq]
    rw [up4, hup3, up2, hident1 early]

/-- What `prune_owed_spec` gives about `s'`, `es`, `q'`. -/
structure PruneOwedSpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.prune_owed Mem s s.now = ok s'
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  silent : (∀ e ∈ es, SilentAt c s.now.val e)
  now_eq : s'.now = s.now
  anycast_fresh : (∀ out ∈ owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8),
      ∀ t0 : U64, out.anycast_at = .At t0 → s'.now.val < t0.val + 1001)
  known : (∀ out, Owed.Nd out ∈ ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 →
      out.target_link = .Known →
      _root_.Link.Nd.isMulticast (ip6Of out.destination) = false →
      ∃ en, q'.nd.cache (ip6Of out.destination) = some en ∧ en.reach ≠ .incomplete ∧
        en.linkAddr = some (macOf out.to))
  max_resolved : (s'.due = core.num.U64.MAX → s'.owed_up_len = 0#usize →
      ∀ out, Owed.Nd out ∈ ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 →
        out.target_link = .Resolve →
        ∃ n ∈ s'.nd.cache.val, n.address ≠ 0#u128 ∧ n.address = out.destination)
  fields_kept : (s'.addresses_len = s.addresses_len ∧ s'.neighbours = s.neighbours ∧
      s'.unheld_since = s.unheld_since ∧ s'.keep_ms = s.keep_ms ∧ s'.arp_due = s.arp_due ∧
      s.owed_up_len.val ≤ s'.owed_up_len.val ∧
      s'.nd.own_len = s.nd.own_len ∧
      (s.now.val < s.due.val → s'.nd.own = s.nd.own) ∧
      RsFieldsUnchangedOrCleared s s')
  inv : StateInv c s' q'

theorem prune_owed_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) :
    ∃ s' es q', PruneOwedSpecPost c s q s' es q' := by
  obtain ⟨s', es, q', prune_owed_with_up_post⟩ :=
    prune_owed_with_up_spec inv
  have run := prune_owed_with_up_post.run
  have steps := prune_owed_with_up_post.runs
  have silent := prune_owed_with_up_post.silent
  have clock := prune_owed_with_up_post.now_eq
  have expiry := prune_owed_with_up_post.anycast_fresh
  have known := prune_owed_with_up_post.known
  have resolved := prune_owed_with_up_post.max_resolved
  have fields := prune_owed_with_up_post.fields_kept
  have valid := prune_owed_with_up_post.inv
  exact ⟨s', es, q', { run := run,
                       runs := steps,
                       silent := silent,
                       now_eq := clock,
                       anycast_fresh := expiry,
                       known := known,
                       max_resolved := resolved,
                       fields_kept := fields,
                       inv := valid }⟩

/-- Before its effective deadline, pruning does not enqueue upward notices. -/
theorem prune_owed_up_eq_before_due {c : _root_.Link.Calls.Config}
    {s next : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (early : s.now.val < s.due.val)
    (run : discovery.Link.prune_owed Mem s s.now = ok next) :
    next.owed_up_len = s.owed_up_len := by
  obtain ⟨actual, es, q', prune_owed_with_up_post⟩ := prune_owed_with_up_spec inv
  have source := prune_owed_with_up_post.run
  have frame := prune_owed_with_up_post.owed_up_len_eq
  rw [run, ok.injEq] at source
  subst actual
  exact frame early

#print axioms prune_owed_up_eq_before_due

/-- Before the effective ND and ARP deadlines, actual Link preparation retains
its upward notice count even when it prunes queued frames. -/
theorem prepare_before_due_frame_spec {c : _root_.Link.Calls.Config}
    {s next : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (now : U64) (early : max (min now.val (U64.max - 1)) s.now.val < s.due.val)
    (arpEarly : max (min now.val (U64.max - 1)) s.now.val < s.arp_due.val)
    (result : Option (fictionet_core.layer.Header fictionet_interface_frames.Device))
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      Mem s now = ok (result, next)) : next.owed_up_len = s.owed_up_len ∧
      (result = none → discovery.Link.ready_owed_offset Mem next = ok next.owed_len) := by
  let clock : U64 := if callNow now > s.now then callNow now else s.now
  let advanced : ArrayLink := { s with now := clock }
  have clockVal : clock.val = max (min now.val (U64.max - 1)) s.now.val := by
    dsimp only [clock]; rw [advance_now_val]; omega
  have advances : s.now.val ≤ clock.val := by rw [clockVal]; exact Nat.le_max_right _ _
  have advancedInv : StateInv c advanced (q.at clock.val) := inv.tick clock advances
  have notDue : ¬ advanced.now >= advanced.due := by
    change ¬ clock.val ≥ s.due.val
    rw [clockVal]
    omega
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare at run
  rw [advance_spec, Std.bind_ok] at run
  change (do
    let timed ← if advanced.now >= advanced.due then discovery.Link.timers Mem advanced advanced.now else ok advanced
    let pruned ← if timed.owed_len > 0#usize then discovery.Link.prune_owed Mem timed advanced.now else ok timed
    let ready ← discovery.Link.ready_owed_offset Mem pruned
    if ready = pruned.owed_len then
      if advanced.now >= pruned.due then do
        let len ← discovery.Link.nd_ready_len Mem pruned advanced.now
        if len > 0#usize then ok (some { len, requested := (), least := 0#usize }, pruned)
        else do
          let due ← discovery.Link.next_due Mem pruned
          if advanced.now < pruned.arp_due then ok (none, { pruned with due := due })
          else Link.request_header Mem { pruned with due := due }
      else if advanced.now < pruned.arp_due then ok (none, pruned) else Link.request_header Mem pruned
    else do
      let ring ← Mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref pruned.owed
      let idx ← ring_at pruned.owed_start ready (Slice.len ring)
      let item ← Slice.index_usize ring idx
      let len ← Link.owed_len_of Mem item
      ok (some { len, requested := (), least := 0#usize }, pruned)) = ok (result, next) at run
  rw [ite_eq_right notDue, Std.bind_ok] at run
  obtain ⟨pruned, prune, run⟩ := LinkLayerState.bind_success run
  have retained : pruned.owed_up_len = s.owed_up_len := by
    change pruned.owed_up_len = advanced.owed_up_len
    split at prune
    · exact prune_owed_up_eq_before_due advancedInv (by
        change clock.val < s.due.val
        rwa [clockVal]) prune
    · obtain rfl := Result.ok_injective prune
      rfl
  obtain ⟨ready, ready_eq, run⟩ := LinkLayerState.bind_success run
  split at run
  · rename_i allUnready
    have quietReady : discovery.Link.ready_owed_offset Mem pruned = ok pruned.owed_len := by
      rwa [allUnready] at ready_eq
    have prunedArp : pruned.arp_due = s.arp_due := by
      split at prune
      · obtain ⟨s', _, _, prune_owed_post⟩ := prune_owed_spec advancedInv
        have hpr := prune_owed_post.run
        obtain ⟨-, -, -, -, had, -⟩ := prune_owed_post.fields_kept
        rw [hpr] at prune
        obtain rfl := Result.ok_injective prune
        exact had
      · obtain rfl := Result.ok_injective prune
        rfl
    have arpQuiet : ∀ (base : ArrayLink), base = { pruned with due := base.due } →
        advanced.now < base.arp_due := by
      intro base same
      rw [same]
      change clock.val < pruned.arp_due.val
      rw [prunedArp, clockVal]; exact arpEarly
    split at run
    · obtain ⟨len, len_eq, run⟩ := LinkLayerState.bind_success run
      split at run
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        exact ⟨retained, fun h => by cases h⟩
      · obtain ⟨due, due_eq, run⟩ := LinkLayerState.bind_success run
        split at run
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
          exact ⟨retained, fun _ => quietReady⟩
        · rename_i late
          exact absurd (arpQuiet { pruned with due := due } rfl) late
    · split at run
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        exact ⟨retained, fun _ => quietReady⟩
      · rename_i late
        exact absurd (arpQuiet pruned rfl) late
  · repeat' obtain ⟨_, _, run⟩ := LinkLayerState.bind_success run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨retained, fun h => by cases h⟩

theorem prepare_owed_up_eq_before_due {c : _root_.Link.Calls.Config}
    {s next : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (now : U64) (early : max (min now.val (U64.max - 1)) s.now.val < s.due.val)
    (arpEarly : max (min now.val (U64.max - 1)) s.now.val < s.arp_due.val)
    (result : Option (fictionet_core.layer.Header fictionet_interface_frames.Device))
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      Mem s now = ok (result, next)) : next.owed_up_len = s.owed_up_len :=
  (prepare_before_due_frame_spec inv now early arpEarly result run).1

/-- The ordered ARP scan appends notices, preserving the head and any existing work. -/
theorem arp_scan_keeps_upper_queue {now : U64} {index : Nat} {s final : ArrayLink}
    {failed : List U32} (scan : ArpFailureScan now index s final failed) :
    s.owed_up_len.val ≤ final.owed_up_len.val ∧ final.owed_up_start = s.owed_up_start ∧
      (final.owed_up_len.val = 0 → final = s) := by
  induction scan with
  | done _ => exact ⟨le_refl _, rfl, fun _ => rfl⟩
  | skip _ _ _ ih => exact ih
  | expire update _ ih =>
    refine ⟨?_, ?_, ?_⟩
    · have grew := update.length
      have kept := ih.1
      omega
    · rw [ih.2.1, update.fields]
    · intro empty
      have grew := update.length
      have kept := ih.1
      omega

private theorem pull_nothing_after_timers {s swept result : ArrayLink} {now : U64}
    (heldClock : min now.val (U64.max - 1) ≤ s.now.val)
    (timers : (if s.now ≥ s.due then discovery.Link.timers Mem s s.now else ok s) = ok swept)
    (start : swept.owed_up_start.val < 32) (capacity : swept.owed_up_len.val ≤ 32)
    (pull : Link.pull_owed Mem s now = ok (.Nothing, result)) :
    swept.owed_up_len.val = 0 := by
  unfold Link.pull_owed at pull
  rw [advance_spec, Std.bind_ok] at pull
  have clock : ¬ (callNow now > s.now) := not_callNow_gt heldClock
  rw [ite_eq_right clock, timers, Std.bind_ok] at pull
  obtain ⟨scanned, read, queue, offset⟩ :
      ∃ scanned,
        (if s.now ≥ swept.arp_due then Link.fail_due_arp Mem swept s.now else ok swept) = ok scanned ∧
        swept.owed_up_len.val ≤ scanned.owed_up_len.val ∧
        scanned.owed_up_start = swept.owed_up_start := by
    by_cases due : s.now ≥ swept.arp_due
    · obtain ⟨scanned, _, read, trace⟩ := fail_due_arp_read swept s.now start capacity
      rw [ite_eq_left due]
      have kept := arp_scan_keeps_upper_queue trace
      exact ⟨scanned, read, kept.1, kept.2.1⟩
    · exact ⟨swept, by rw [ite_eq_right due], le_refl _, rfl⟩
  rw [read, Std.bind_ok] at pull
  by_cases empty : scanned.owed_up_len = 0#usize
  · rw [empty] at queue
    exact Nat.eq_zero_of_le_zero queue
  · exfalso
    rw [ite_eq_right empty] at pull
    have inside : scanned.owed_up_start.val < 32 := by rw [offset]; exact start
    obtain ⟨item, itemRead, -⟩ := LinkStationSend.ok_of_spec
      (Array.index_usize_spec scanned.owed_up scanned.owed_up_start
        (by simpa [Array.length, scanned.owed_up.property] using inside))
    obtain ⟨next, nextRead, -⟩ := after_spec scanned.owed_up_start 32#usize
      inside (by scalar_tac)
    have positive : 0 < scanned.owed_up_len.val := Nat.pos_of_ne_zero (fun zero =>
      empty (UScalar.eq_of_val_eq zero))
    obtain ⟨remaining, remainingRead, -⟩ := LinkStationSend.ok_of_spec
      (Usize.sub_spec (x := scanned.owed_up_len) (y := 1#usize) (by scalar_tac))
    rw [itemRead, Std.bind_ok, up_capacity_spec, Std.bind_ok, nextRead, Std.bind_ok, remainingRead, Std.bind_ok] at pull
    cases item with
    | Address _ | Parameters _ => simp at pull
    | Unreachable _ | Unreachable4 _ =>
      have packet :
          core.array.Array.index
            (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8))
            EMPTY_PACKET () = ok EMPTY_PACKET.to_slice := rfl
      simp only [lift, Std.bind_ok, packet, ok.injEq, Prod.mk.injEq] at pull
      cases pull.1

/-- The timer pass a pull runs first reads `s` into a state whose upper queue is in range and no shorter. -/
private theorem pull_timers_read {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) :
    ∃ swept,
      (if s.now ≥ s.due then discovery.Link.timers Mem s s.now else ok s) = ok swept ∧
      swept.owed_up_start.val < 32 ∧ swept.owed_up_len.val ≤ 32 ∧
      s.owed_up_len.val ≤ swept.owed_up_len.val := by
  by_cases due : s.due ≤ s.now
  · obtain ⟨swept, es, q', timers_post⟩ := timers_spec inv due
    have read := timers_post.run
    have runs := timers_post.runs
    have silent := timers_post.silent
    have clock := timers_post.now_eq
    have routers := timers_post.routers_live
    have frame := timers_post.fields_kept
    have valid := timers_post.inv
    rw [ite_eq_left due]
    exact ⟨swept, read, StateInv.owed_up_start_lt valid, StateInv.owed_up_len_le valid, frame.2.2.2.2.2.2.1⟩
  · exact ⟨s, by rw [ite_eq_right due], inv.owed_up_start_lt, inv.owed_up_len_le, le_refl _⟩

/-- If `pull Mem s now = ok (.Nothing, s')` at `now ≤ s.now`, then `s.owed_up_len = 0#usize`. -/
theorem owed_up_zero_of_pull_nothing {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} {now : U64} {s' : ArrayLink}
    (inv : StateInv c s q) (hle : min now.val (U64.max - 1) ≤ s.now.val)
    (hpull : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem s now = ok (.Nothing, s')) :
    s.owed_up_len = 0#usize := by
  unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull at hpull
  by_cases fast : (s.owed_up_len = 0#usize) && (now < s.due)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at fast; exact fast.1
  · rw [ite_eq_right_of_eq_false _ _ (eq_false fast)] at hpull
    obtain ⟨swept, read, start, capacity, queue⟩ := pull_timers_read inv
    have empty := pull_nothing_after_timers hle read start capacity hpull
    exact UScalar.eq_of_val_eq (Nat.eq_zero_of_le_zero (empty ▸ queue))

/-- If `s.owed_up_len > 0` and `now ≤ s.now`, then `pull Mem s now` returns `ok (.Up x, s')`. -/
theorem pull_up_of_owed_up_pos {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} {now : U64}
    (inv : StateInv c s q) (hle : min now.val (U64.max - 1) ≤ s.now.val) (hpos : 0 < s.owed_up_len.val) :
    ∃ x s', Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem s now = ok (.Up x, s') := by
  unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
  have hne : s.owed_up_len ≠ 0#usize := fun h => by rw [h] at hpos; simp at hpos
  have fast : ((s.owed_up_len = 0#usize) && (now < s.due)) = false := by simp [hne]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [fast]; decide))]
  unfold Link.pull_owed
  rw [advance_spec, Std.bind_ok]
  have clock : ¬ (callNow now > s.now) := not_callNow_gt hle
  rw [ite_eq_right clock]
  obtain ⟨swept, read, start, capacity, queue⟩ := pull_timers_read inv
  rw [read, Std.bind_ok]
  obtain ⟨scanned, read2, queue2, offset⟩ :
      ∃ scanned,
        (if s.now ≥ swept.arp_due then Link.fail_due_arp Mem swept s.now else ok swept) = ok scanned ∧
        swept.owed_up_len.val ≤ scanned.owed_up_len.val ∧
        scanned.owed_up_start = swept.owed_up_start := by
    by_cases due : s.now ≥ swept.arp_due
    · obtain ⟨scanned, _, read, trace⟩ := fail_due_arp_read swept s.now start capacity
      rw [ite_eq_left due]
      have kept := arp_scan_keeps_upper_queue trace
      exact ⟨scanned, read, kept.1, kept.2.1⟩
    · exact ⟨swept, by rw [ite_eq_right due], le_refl _, rfl⟩
  rw [read2, Std.bind_ok]
  have hne3 : scanned.owed_up_len ≠ 0#usize := fun h => by
    have : scanned.owed_up_len.val = 0 := by rw [h]; rfl
    omega
  rw [ite_eq_right hne3]
  have inside : scanned.owed_up_start.val < 32 := by rw [offset]; exact start
  obtain ⟨item, itemRead, -⟩ := LinkStationSend.ok_of_spec
    (Array.index_usize_spec scanned.owed_up scanned.owed_up_start
      (by simpa [Array.length, scanned.owed_up.property] using inside))
  obtain ⟨next, nextRead, -⟩ := after_spec scanned.owed_up_start 32#usize
    inside (by scalar_tac)
  have positive : 0 < scanned.owed_up_len.val := by omega
  obtain ⟨remaining, remainingRead, -⟩ := LinkStationSend.ok_of_spec
    (Usize.sub_spec (x := scanned.owed_up_len) (y := 1#usize) (by scalar_tac))
  rw [itemRead, Std.bind_ok, up_capacity_spec, Std.bind_ok, nextRead, Std.bind_ok, remainingRead, Std.bind_ok]
  have packet :
      core.array.Array.index
        (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8))
        EMPTY_PACKET () = ok EMPTY_PACKET.to_slice := rfl
  cases item with
  | Address r => exact ⟨_, _, rfl⟩
  | Parameters p => exact ⟨_, _, rfl⟩
  | Unreachable hop => simp only [lift, Std.bind_ok, packet]; exact ⟨_, _, rfl⟩
  | Unreachable4 hop => simp only [lift, Std.bind_ok, packet]; exact ⟨_, _, rfl⟩

#print axioms owed_up_zero_of_pull_nothing
#print axioms pull_up_of_owed_up_pos

end LinkLayerNdCore
