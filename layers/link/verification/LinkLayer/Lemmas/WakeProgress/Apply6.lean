import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Core.Apply6Repair
import LinkLayer.Lemmas.Nd.Core.DadTimer
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Nd.HostRfc
import LinkLayer.Lemmas.Progress.OnTime
import LinkLayer.Lemmas.Progress.Weight
import LinkLayer.Lemmas.StationSend
import LinkLayer.Lemmas.WakeProgress.Rank

/-! # Progress rank, quiet non-overdue, and wake-step progress for `Link<Arrays>`

This file: `finish_apply6_rank`, `dad_timer_rank_post`, `timers_loop0_rank_post`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore LinkLayerProgress
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerWakeProgress

/-- What `finish_apply6_rank` gives about `s'`, `place'`, `asrc`. -/
structure FinishApply6RankPost (s : ArrayLink) (at' : Usize) (place : nd.Neighbour6) (s' : ArrayLink) (place' : nd.Neighbour6) (asrc : U128) : Prop where
  assigned_run : nd.Nd.assigned_source Mem s.nd = ok asrc
  run : discovery.Link.finish_apply6 Mem s s.now at' place = ok s'
  address_eq : place'.address = place.address
  entry_eq : place'.entry = place.entry
  spaced_eq : place'.ns_spaced_from = place.ns_spaced_from
  failed_eq : place'.failed = place.failed
  same_case : (place.want_ns = .Nothing ∨ asrc ≠ 0#u128 → place' = place)
  uns_case : (place.want_ns ≠ .Nothing → asrc = 0#u128 →
      place'.want_ns = .Nothing ∧
      place'.sent = core.num.U8.saturating_add place.sent 1#u8 ∧
      place'.since = s.now ∧
      ((place.entry.reach = .Incomplete ∨ place.entry.reach = .Probe) →
        place'.deadline.val = activeAt (min U64.max (s.now.val + s.nd.retrans_ms.val))))
  frame : s' = { s with
      nd := { s.nd with cache := s'.nd.cache }
      owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len
      due := s'.due }
  cache_set : s'.nd.cache.val = s.nd.cache.val.set at'.val place'
  owed_len_le : s'.owed_len.val ≤ s.owed_len.val
  known_le : knownNdCount s' ≤ knownNdCount s
  incomplete_kept : (place.entry.reach = .Incomplete →
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len)
  unresolved_le : (place.entry.reach ≠ .Incomplete →
      unresolvedNoCacheCount s' ≤
        unresolvedNoCacheCount { s with nd := { s.nd with cache := s'.nd.cache } })
  due_le : s'.due.val ≤ s.due.val
  due_ns : (place'.want_ns ≠ .Nothing →
      s'.due.val ≤ activeAt (whenReady place'.ns_spaced_from s.nd.retrans_ms.val))
  wake_gt : (s.now.val < s.due.val → s.now.val < place'.deadline.val →
      (place'.want_ns ≠ .Nothing →
        s.now.val < activeAt (whenReady place'.ns_spaced_from s.nd.retrans_ms.val)) →
      s.now.val < s'.due.val)

/-- Pure data and rank characterization of `discovery.Link.finish_apply6`. -/
theorem finish_apply6_rank (s : ArrayLink) (at' : Usize) (place : nd.Neighbour6)
    (hown : s.nd.own_len.val ≤ 4)
    (hown_nz : ∀ i < s.nd.own_len.val, ∀ o, s.nd.own.val[i]? = some o → o.address ≠ 0#u128)
    (hst : s.owed_start.val < 8) (hlen : s.owed_len.val ≤ 8)
    (hat : at'.val < 8)
    (hall : place.entry.reach ≠ .Incomplete → place.address ≠ nd.ALL_NODES →
      ∀ out, Owed.Nd out ∈ ringElems s.owed.val s.owed_start.val s.owed_len.val 8 →
        out.destination = place.address → out.target_link = .Known) :
    ∃ (s' : ArrayLink) (place' : nd.Neighbour6) (asrc : U128), FinishApply6RankPost s at' place s' place' asrc := by
  obtain ⟨asrc, hasrc, -, -⟩ := assigned_source_spec s.nd hown hown_nz
  -- Step 1: evaluate the `(want_ns ≠ Nothing && asrc = 0)` branch
  have hstep1 : ∃ place' : nd.Neighbour6,
      (do
        let (s0, b) ←
          match place.want_ns with
          | nd.Solicit.Nothing => ok (nd.Solicit.Nothing, true)
          | nd.Solicit.Multicast => ok (nd.Solicit.Multicast, false)
          | nd.Solicit.Unicast => ok (nd.Solicit.Unicast, false)
        let i ← nd.Nd.assigned_source Mem s.nd
        let (n, e, i1, i2, i3, s1) ←
          if (¬ b) && (i = 0#u128) then do
            let i4 ← lift (core.num.U8.saturating_add place.sent 1#u8)
            let (r, b1) ←
              match place.entry.reach with
              | nd.Reach.Incomplete => ok (nd.Reach.Incomplete, true)
              | nd.Reach.Reachable => ok (nd.Reach.Reachable, false)
              | nd.Reach.Stale => ok (nd.Reach.Stale, false)
              | nd.Reach.Delay => ok (nd.Reach.Delay, false)
              | nd.Reach.Probe => ok (nd.Reach.Probe, true)
            let (n1, i5) ←
              if b1 then do
                let i6 ← lift (core.num.U64.saturating_add s.now s.nd.retrans_ms)
                let i7 ← discovery.active_at i6
                ok (s.nd, i7)
              else ok (s.nd, place.deadline)
            ok (n1, { place.entry with reach := r }, s.now, i5, i4, nd.Solicit.Nothing)
          else ok (s.nd, place.entry, place.since, place.deadline, place.sent, s0)
        ok (n, { place with entry := e, since := i1, deadline := i2, sent := i3, want_ns := s1 })) =
      ok (s.nd, place') ∧
      place'.address = place.address ∧ place'.entry = place.entry ∧
      place'.ns_spaced_from = place.ns_spaced_from ∧ place'.failed = place.failed ∧
      (place.want_ns = .Nothing ∨ asrc ≠ 0#u128 → place' = place) ∧
      (place.want_ns ≠ .Nothing → asrc = 0#u128 →
        place'.want_ns = .Nothing ∧
        place'.sent = core.num.U8.saturating_add place.sent 1#u8 ∧
        place'.since = s.now ∧
        ((place.entry.reach = .Incomplete ∨ place.entry.reach = .Probe) →
          place'.deadline.val = activeAt (min U64.max (s.now.val + s.nd.retrans_ms.val)))) := by
    cases hwn : place.want_ns with
    | Nothing =>
      refine ⟨place, ?_, rfl, rfl, rfl, rfl, fun _ => rfl, fun h => absurd rfl h⟩
      simp only [Std.bind_ok, uncurry_apply_pair, hasrc, not_true_eq_false, decide_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]
      cases place; simp at hwn; subst hwn; rfl
    | Multicast | Unicast =>
      by_cases has0 : asrc = 0#u128
      · have hact : ∃ dl1 : U64,
            (do
              let (r, b1) ←
                match place.entry.reach with
                | nd.Reach.Incomplete => ok (nd.Reach.Incomplete, true)
                | nd.Reach.Reachable => ok (nd.Reach.Reachable, false)
                | nd.Reach.Stale => ok (nd.Reach.Stale, false)
                | nd.Reach.Delay => ok (nd.Reach.Delay, false)
                | nd.Reach.Probe => ok (nd.Reach.Probe, true)
              let (n1, i5) ←
                if b1 then do
                  let i6 ← lift (core.num.U64.saturating_add s.now s.nd.retrans_ms)
                  let i7 ← discovery.active_at i6
                  ok (s.nd, i7)
                else ok (s.nd, place.deadline)
              ok (n1, { place.entry with reach := r }, i5)) = ok (s.nd, place.entry, dl1) ∧
            ((place.entry.reach = .Incomplete ∨ place.entry.reach = .Probe) →
              dl1.val = activeAt (min U64.max (s.now.val + s.nd.retrans_ms.val))) := by
          cases hrc : place.entry.reach with
          | Incomplete | Probe =>
            obtain ⟨dl1, hdl1, hdl1v, -⟩ := active_at_val (core.num.U64.saturating_add s.now s.nd.retrans_ms)
            refine ⟨dl1, ?_, fun _ => by rw [hdl1v, u64_saturating_add_val]; rfl⟩
            simp only [Std.bind_ok, uncurry_apply_pair, lift, ↓reduceIte, hdl1]
            cases hpe : place.entry; rw [hpe] at hrc; dsimp only at hrc; subst hrc; rfl
          | Reachable | Stale | Delay =>
            refine ⟨place.deadline, ?_, fun h => by rcases h with h | h <;> cases h⟩
            simp only [Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
            cases hpe : place.entry; rw [hpe] at hrc; dsimp only at hrc; subst hrc; rfl
        obtain ⟨dl1, hdl1_ok, hdl1_val⟩ := hact
        let place' : nd.Neighbour6 :=
          { place with since := s.now, deadline := dl1, sent := core.num.U8.saturating_add place.sent 1#u8, want_ns := .Nothing }
        refine ⟨place', ?_, rfl, rfl, rfl, rfl, fun h => by rcases h with h | h <;> [cases h; exact absurd has0 h],
          fun _ _ => ⟨rfl, rfl, rfl, hdl1_val⟩⟩
        simp only [Std.bind_ok, uncurry_apply_pair, hasrc, has0, Bool.false_eq_true, not_false_eq_true, decide_true,
          Bool.and_self, ↓reduceIte, lift]
        cases hrc : place.entry.reach with
        | Incomplete | Probe =>
          simp only [hrc, Std.bind_ok, uncurry_apply_pair, ↓reduceIte, lift] at hdl1_ok ⊢
          cases hpe : place.entry
          rw [hpe] at hrc; dsimp only at hrc; subst hrc
          simp only [hpe] at hdl1_ok
          obtain ⟨dl2, hdl2, -, -⟩ := active_at_val (core.num.U64.saturating_add s.now s.nd.retrans_ms)
          simp only [hdl2, Std.bind_ok, uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hdl1_ok ⊢
          rcases hdl1_ok with ⟨-, -, hdl_eq⟩
          rw [hdl_eq]; dsimp only [place']; rw [hpe]; exact ⟨trivial, rfl⟩
        | Reachable | Stale | Delay =>
          simp only [hrc, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, lift] at hdl1_ok ⊢
          cases hpe : place.entry
          rw [hpe] at hrc; dsimp only at hrc; subst hrc
          simp only [hpe] at hdl1_ok
          simp only [ok.injEq, Prod.mk.injEq] at hdl1_ok ⊢
          rcases hdl1_ok with ⟨-, -, hdl_eq⟩
          rw [hdl_eq]; dsimp only [place']; rw [hpe]; exact ⟨trivial, rfl⟩
      · refine ⟨place, ?_, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ h => absurd h has0⟩
        simp only [Std.bind_ok, uncurry_apply_pair, hasrc, has0, Bool.false_eq_true, not_false_eq_true, decide_true,
          decide_false, Bool.and_false, ↓reduceIte]
        cases place; simp at hwn; subst hwn; rfl
  obtain ⟨place', hstep1_ok, hp_addr, hp_ent, hp_last, hp_failed, hp_same, hp_uns⟩ := hstep1
  obtain ⟨sl3, hsl3, hsl3v⟩ := LinkStationSend.ok_of_spec
    (Slice.update_spec s.nd.cache.to_slice at' place' (by simp [Slice.length, Array.val_to_slice, cache_len_8]; omega))
  let c_arr : Std.Array nd.Neighbour6 8#usize := arrayMutBack s.nd.cache sl3
  have hc_val : c_arr.val = s.nd.cache.val.set at'.val place' := by
    have hb : sl3.val = s.nd.cache.val.set at'.val place' := by rw [hsl3v, slice_set_val, Array.val_to_slice]
    exact (arrayMutBack_val s.nd.cache sl3 (by rw [hb, List.length_set, cache_len_8]; rfl)).trans hb
  let s_c : ArrayLink := { s with nd := { s.nd with cache := c_arr } }
  let s1 : ArrayLink := { s_c with due := if place'.deadline < s_c.due then place'.deadline else s_c.due }
  have hsch1 : Link.schedule Mem s_c place'.deadline = ok s1 := schedule_spec s_c place'.deadline
  have hs1_due_eq : s1.due.val = min place'.deadline.val s.due.val := by
    dsimp only [s1, s_c]; split_ifs with hc <;> [exact (Nat.min_eq_left (by scalar_tac)).symm; exact (Nat.min_eq_right (by scalar_tac)).symm]
  have hs1_due_le : s1.due.val ≤ s.due.val := by omega
  have hstep2 : ∃ s2 : ArrayLink,
      (do
        let b1 ← match place'.want_ns with | .Nothing => ok true | .Multicast => ok false | .Unicast => ok false
        if b1 then ok s1
        else do
          let i4 ← discovery.Link.ns_ready_at Mem s1 place'.ns_spaced_from
          let i5 ← discovery.active_at i4
          Link.schedule Mem s1 i5) = ok s2 ∧
      s2 = { s1 with due := s2.due } ∧
      s2.due.val ≤ s1.due.val ∧
      (place'.want_ns ≠ .Nothing →
        s2.due.val ≤ activeAt (whenReady place'.ns_spaced_from s.nd.retrans_ms.val)) ∧
      (s.now.val < s1.due.val →
        (place'.want_ns ≠ .Nothing →
          s.now.val < activeAt (whenReady place'.ns_spaced_from s.nd.retrans_ms.val)) →
        s.now.val < s2.due.val) := by
    cases hwn' : place'.want_ns with
    | Nothing =>
      exact ⟨s1, by simp [Std.bind_ok], rfl, le_refl _, fun h => absurd rfl h, fun h1 _ => h1⟩
    | Multicast | Unicast =>
      obtain ⟨rdy, hrdy, hrdyv⟩ := LinkLayerNdCore.ns_ready_at_spec s1 place'.ns_spaced_from
      obtain ⟨act, hact, hactv, -⟩ := active_at_val rdy
      let s2 : ArrayLink := { s1 with due := if act < s1.due then act else s1.due }
      have hsch2 : Link.schedule Mem s1 act = ok s2 := schedule_spec s1 act
      have hs2_val : s2.due.val = min act.val s1.due.val := by
        dsimp only [s2]; split_ifs with hc <;> [exact (Nat.min_eq_left (by scalar_tac)).symm; exact (Nat.min_eq_right (by scalar_tac)).symm]
      have hact_eq : act.val = activeAt (whenReady place'.ns_spaced_from s.nd.retrans_ms.val) := by
        rw [hactv, hrdyv]; rfl
      refine ⟨s2, ?_, rfl, by omega, fun _ => by omega, fun h1 h2 => ?_⟩
      · simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hrdy, hact, hsch2]
      · have h2' := h2 (by simp)
        omega
  obtain ⟨s2, hstep2_ok, hs2_eq, hs2_due_le, hs2_ns_due, hs2_gt⟩ := hstep2
  have hs2_base : s2 = { s with nd := { s.nd with cache := c_arr }, due := s2.due } := by
    rw [hs2_eq]
  obtain ⟨s', resolve_owed_na_rank_post⟩ :=
    resolve_owed_na_rank s2 place'.address place'.entry
      (by rw [hs2_base]; exact hst) (by rw [hs2_base]; exact hlen)
      (by
        intro h1 h2 out hout hdst
        rw [hs2_base] at hout
        exact hall (hp_ent ▸ h1) (hp_addr ▸ h2) out hout (hdst.trans hp_addr))
  have hres_ok := resolve_owed_na_rank_post.run
  have hs'_eq := resolve_owed_na_rank_post.frame
  have hQueue := resolve_owed_na_rank_post.owed_len_le
  have hkn' := resolve_owed_na_rank_post.known_le
  have hunr' := resolve_owed_na_rank_post.unresolved_le
  have hinc_eq := resolve_owed_na_rank_post.incomplete_eq
  have hs'_final : s' = { s with
      nd := { s.nd with cache := s'.nd.cache }
      owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len
      due := s'.due } := by
    rw [hs'_eq, hs2_base]
  have hs'_cache : s'.nd.cache = c_arr := by rw [hs'_eq, hs2_base]
  have hs'_due : s'.due = s2.due := by rw [hs'_eq]
  have hs2_len : s2.owed_len = s.owed_len := by rw [hs2_base]
  have hs2_kn : knownNdCount s2 = knownNdCount s := by rw [hs2_base]; rfl
  have hs2_unr : unresolvedNoCacheCount s2 = unresolvedNoCacheCount { s with nd := { s.nd with cache := s'.nd.cache } } := by
    rw [hs2_base, hs'_cache]; rfl
  refine ⟨s', place', asrc,
      { assigned_run := hasrc,
        run := ?_,
        address_eq := hp_addr,
        entry_eq := hp_ent,
        spaced_eq := hp_last,
        failed_eq := hp_failed,
        same_case := hp_same,
        uns_case := hp_uns,
        frame := hs'_final,
        cache_set := by rw [hs'_cache, hc_val],
        owed_len_le := by simpa only [hs2_len] using hQueue,
        known_le := by omega,
        incomplete_kept := fun hinc => by have h := hinc_eq (by rw [hp_ent, hinc]); rw [h, hs2_base]; exact ⟨rfl, rfl, rfl⟩,
        unresolved_le := fun _ => by omega,
        due_le := by rw [hs'_due]; omega,
        due_ns := fun hwn' => by rw [hs'_due]; exact hs2_ns_due hwn',
        wake_gt := fun h1 h2 h3 => by rw [hs'_due]; exact hs2_gt (by omega) h3 }⟩
  -- Chain `hstep1_ok`, `hsl3`, `hsch1`, `hstep2_ok`, `hres_ok`
  have hrewrite : (do
      let (s0, b) ←
        match place.want_ns with
        | nd.Solicit.Nothing => ok (nd.Solicit.Nothing, true)
        | nd.Solicit.Multicast => ok (nd.Solicit.Multicast, false)
        | nd.Solicit.Unicast => ok (nd.Solicit.Unicast, false)
      let i ← nd.Nd.assigned_source Mem s.nd
      let (n, e, i1, i2, i3, s1_) ←
        if (¬ b) && (i = 0#u128) then do
          let i4 ← lift (core.num.U8.saturating_add place.sent 1#u8)
          let (r, b1) ←
            match place.entry.reach with
            | nd.Reach.Incomplete => ok (nd.Reach.Incomplete, true)
            | nd.Reach.Reachable => ok (nd.Reach.Reachable, false)
            | nd.Reach.Stale => ok (nd.Reach.Stale, false)
            | nd.Reach.Delay => ok (nd.Reach.Delay, false)
            | nd.Reach.Probe => ok (nd.Reach.Probe, true)
          let (n1, i5) ←
            if b1 then do
              let i6 ← lift (core.num.U64.saturating_add s.now s.nd.retrans_ms)
              let i7 ← discovery.active_at i6
              ok (s.nd, i7)
            else ok (s.nd, place.deadline)
          ok (n1, { place.entry with reach := r }, s.now, i5, i4, nd.Solicit.Nothing)
        else ok (s.nd, place.entry, place.since, place.deadline, place.sent, s0)
      let (s2_, as_mut_back) ← Mem.coreconvertAsMutSelf_Neighbours6SliceNeighbour6Inst.as_mut n.cache
      let s3_ ← Slice.update s2_ at' { place with entry := e, since := i1, deadline := i2, sent := i3, want_ns := s1_ }
      let t := as_mut_back s3_
      let self1 ← Link.schedule Mem { s with nd := { n with cache := t } } i2
      let b1 ← match s1_ with | .Nothing => ok true | .Multicast => ok false | .Unicast => ok false
      let self2 ←
        if b1 then ok self1
        else do
          let i4 ← discovery.Link.ns_ready_at Mem self1 place.ns_spaced_from
          let i5 ← discovery.active_at i4
          Link.schedule Mem self1 i5
      discovery.Link.resolve_owed_na Mem self2 s.now place.address e) = ok s' := by
    have hsplit := congrArg (fun r => Std.bind r (fun p : ArrayNd × nd.Neighbour6 => do
      let (s2_, as_mut_back) ← Mem.coreconvertAsMutSelf_Neighbours6SliceNeighbour6Inst.as_mut p.1.cache
      let s3_ ← Slice.update s2_ at' p.2
      let t := as_mut_back s3_
      let self1 ← Link.schedule Mem { s with nd := { p.1 with cache := t } } p.2.deadline
      let b1 ← match p.2.want_ns with | .Nothing => ok true | .Multicast => ok false | .Unicast => ok false
      let self2 ←
        if b1 then ok self1
        else do
          let i4 ← discovery.Link.ns_ready_at Mem self1 p.2.ns_spaced_from
          let i5 ← discovery.active_at i4
          Link.schedule Mem self1 i5
      discovery.Link.resolve_owed_na Mem self2 s.now p.2.address p.2.entry)) hstep1_ok
    have hcont : (do
      let (s2_, as_mut_back) ← Mem.coreconvertAsMutSelf_Neighbours6SliceNeighbour6Inst.as_mut s.nd.cache
      let s3_ ← Slice.update s2_ at' place'
      let t := as_mut_back s3_
      let self1 ← Link.schedule Mem { s with nd := { s.nd with cache := t } } place'.deadline
      let b1 ← match place'.want_ns with | .Nothing => ok true | .Multicast => ok false | .Unicast => ok false
      let self2 ←
        if b1 then ok self1
        else do
          let i4 ← discovery.Link.ns_ready_at Mem self1 place'.ns_spaced_from
          let i5 ← discovery.active_at i4
          Link.schedule Mem self1 i5
      discovery.Link.resolve_owed_na Mem self2 s.now place'.address place'.entry) = ok s' := by
      simp only [mem_cache_mut, array_as_mut_eq, Std.bind_ok, uncurry_apply_pair, hsl3]
      change (do
        let self1 ← Link.schedule Mem s_c place'.deadline
        let b1 ← match place'.want_ns with | .Nothing => ok true | .Multicast => ok false | .Unicast => ok false
        let self2 ←
          if b1 then ok self1
          else do
            let i4 ← discovery.Link.ns_ready_at Mem self1 place'.ns_spaced_from
            let i5 ← discovery.active_at i4
            Link.schedule Mem self1 i5
        discovery.Link.resolve_owed_na Mem self2 s.now place'.address place'.entry) = ok s'
      rw [hsch1, Std.bind_ok]
      have hs2_now : s2.now = s.now := by rw [hs2_base]
      cases hwn' : place'.want_ns <;> simp only [hwn', Std.bind_ok, ↓reduceIte, Bool.false_eq_true] at hstep2_ok ⊢
      · rw [ok.injEq] at hstep2_ok; subst hstep2_ok; exact hs2_now ▸ hres_ok
      · rw [hstep2_ok, Std.bind_ok]; exact hs2_now ▸ hres_ok
      · rw [hstep2_ok, Std.bind_ok]; exact hs2_now ▸ hres_ok
    -- Reduce LHS of `hsplit` to match the goal
    cases hwn : place.want_ns <;>
      simp only [hwn, Std.bind_ok, uncurry_apply_pair, hasrc] at hsplit ⊢
    all_goals
      by_cases has0 : asrc = 0#u128
      · simp only [has0, not_true_eq_false, Bool.false_eq_true, not_false_eq_true, decide_true,
          decide_false, Bool.and_self, Bool.and_false, Bool.false_and, ↓reduceIte, Std.bind_ok,
          uncurry_apply_pair, lift] at hsplit ⊢
        first
        | exact hsplit.trans hcont
        | (cases hrc : place.entry.reach <;>
            simp only [hrc, Std.bind_ok, uncurry_apply_pair, ↓reduceIte, Bool.false_eq_true, lift] at hsplit ⊢ <;>
            first
            | exact hsplit.trans hcont
            | (obtain ⟨dl2, hdl2, -, -⟩ := active_at_val (core.num.U64.saturating_add s.now s.nd.retrans_ms);
               simp only [hdl2, Std.bind_ok, uncurry_apply_pair] at hsplit ⊢;
               exact hsplit.trans hcont))
      · simp only [has0, not_true_eq_false, Bool.false_eq_true, not_false_eq_true, decide_true,
          decide_false, Bool.and_self, Bool.and_false, Bool.false_and, ↓reduceIte, Std.bind_ok,
          uncurry_apply_pair, lift] at hsplit ⊢
        exact hsplit.trans hcont
  unfold discovery.Link.finish_apply6
  exact hrewrite

/-- What `dad_timer_rank_post` gives about `s'`, `es`, `q'`. -/
structure DadTimerRankPostPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (at' : Usize) (o : nd.Own) (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.dad_timer Mem s s.now at' = ok s'
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  silent : (∀ e ∈ es, SilentAt c s.now.val e)
  frame : s' = { s with
      nd := { s.nd with own := s'.nd.own, generation := s'.nd.generation }
      owed_up := s'.owed_up, owed_up_len := s'.owed_up_len }
  owed_up_len_le : s.owed_up_len.val ≤ s'.owed_up_len.val
  rank_le : coreWakeRank s' ≤ coreWakeRank s
  own_other : (∀ j < s.nd.own_len.val, j ≠ at'.val → s'.nd.own.val[j]? = s.nd.own.val[j]?)
  own_post : (∀ o', s'.nd.own.val[at'.val]? = some o' →
      o'.state = .Tentative →
      o'.dad.sent.val = 0 ∨ s.now.val < o'.last.val + s.nd.retrans_ms.val)
  rank_step : (o.dad.sent.val = 1 → o.last.val + s.nd.retrans_ms.val ≤ s.now.val →
      coreWakeRank s' + 10 = coreWakeRank s)
  rank_eq : (coreWakeRank s' = coreWakeRank s → s'.nd.own = s.nd.own)
  inv : StateInv c s' q'
  capacity : (ResolutionCapacity s → ResolutionCapacity s')

/-- `coreWakeRank` decreases strictly when `dad_timer` transitions a tentative address to `.Assigned`. -/
theorem dad_timer_rank_post {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (at' : Usize) (hat : at'.val < s.nd.own_len.val)
    (o : nd.Own) (ho : s.nd.own.val[at'.val]? = some o) (hst : o.state = .Tentative) :
    ∃ s' es q', DadTimerRankPostPost c s q at' o s' es q' := by
  obtain ⟨s', es, q', dad_timer_post⟩ :=
    dad_timer_spec inv at' hat o ho hst
  have hdad := dad_timer_post.run
  have hruns := dad_timer_post.runs
  have hsil := dad_timer_post.silent
  have hs'_eq := dad_timer_post.frame
  have hother := dad_timer_post.own_other
  have hpost := dad_timer_post.own_post
  have inv' := dad_timer_post.inv
  have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
  have hown4' : s'.nd.own.val.length = 4 := s'.nd.own.property
  have hlen_le := inv.own_len_le
  have htake_len : (s.nd.own.val.take s.nd.own_len.val).length = s.nd.own_len.val := by
    rw [List.length_take, hown4]; omega
  have htake_len' : (s'.nd.own.val.take s.nd.own_len.val).length = s.nd.own_len.val := by
    rw [List.length_take, hown4']; omega
  have ho_take : (s.nd.own.val.take s.nd.own_len.val)[at'.val]'(by omega) = o := by
    have h := List.getElem?_eq_getElem (by omega : at'.val < (s.nd.own.val.take s.nd.own_len.val).length)
    rw [List.getElem?_take_of_lt hat, ho] at h
    exact Option.some.inj h.symm
  obtain ⟨o', ho'⟩ : ∃ o', s'.nd.own.val[at'.val]? = some o' :=
    ⟨s'.nd.own.val[at'.val]'(by omega), List.getElem?_eq_getElem (by omega)⟩
  have htake_set : s'.nd.own.val.take s.nd.own_len.val =
      (s.nd.own.val.take s.nd.own_len.val).set at'.val o' := by
    apply List.ext_getElem
    · simp [htake_len, htake_len']
    · intro j hj1 hj2
      have hj_lt : j < s.nd.own_len.val := by omega
      by_cases hja : j = at'.val
      · subst hja
        rw [List.getElem_set_self]
        have h := List.getElem?_eq_getElem hj1
        rw [List.getElem?_take_of_lt hat, ho'] at h
        exact Option.some.inj h.symm
      · rw [List.getElem_set_ne (Ne.symm hja)]
        have h1 := List.getElem?_eq_getElem hj1
        have h2 := List.getElem?_eq_getElem (by omega : j < (s.nd.own.val.take s.nd.own_len.val).length)
        rw [List.getElem?_take_of_lt hj_lt, hother j hj_lt hja] at h1
        rw [List.getElem?_take_of_lt hj_lt] at h2
        exact Option.some.inj (h1.symm.trans h2)
  have hdad_cases :
      ((o.dad.sent.val = 1 ∧ o.last.val + s.nd.retrans_ms.val ≤ s.now.val) ∧
        o'.state = .Assigned ∧ s.owed_up_len.val ≤ s'.owed_up_len.val ∧
        (s'.owed_up_len.val ≤ 16 ∨ s'.owed_up_len = s.owed_up_len)) ∨
      (¬ (o.dad.sent.val = 1 ∧ o.last.val + s.nd.retrans_ms.val ≤ s.now.val) ∧
        s' = s) := by
    have hdad_e := hdad
    unfold discovery.Link.dad_timer at hdad_e
    obtain ⟨o0, ho0, ho0v⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.nd.own.to_slice at' (by simp [Slice.length, Array.val_to_slice, hown4]; omega))
    have ho0_eq : o0 = o := by
      have h := List.getElem?_eq_getElem (by omega : at'.val < s.nd.own.val.length)
      rw [ho] at h; simp only [Array.val_to_slice] at ho0v; rw [ho0v]; exact Option.some.inj h.symm
    rw [ho0_eq] at ho0
    have htr : core.convert.num.FromU32U8.from s.nd.dad_transmits = 1#u32 := by
      rw [inv.dad_one]; decide
    obtain ⟨v, hv_exec, hv_rfc⟩ := LinkStationSend.ok_of_spec
      (LinkNdHostRfc.dad_done_rfc 1#u32 s.nd.retrans_ms o.last s.now o.dad)
    have hv_unique_iff : v = .Unique ↔ o.dad.sent.val = 1 ∧ o.last.val + s.nd.retrans_ms.val ≤ s.now.val := by
      have h1 : (1#u32).val = 1 := rfl
      have hrec0 : o.dad.received.val = 0 := by
        have := (inv.own_dad_inv at'.val hat o ho hst).received_zero
        rw [this]; rfl
      have hsent_le : o.dad.sent.val ≤ 1 := (inv.own_dad_inv at'.val hat o ho hst).sent_le
      unfold _root_.Link.Nd.Host.dadDone at hv_rfc
      rw [h1, hrec0] at hv_rfc
      constructor
      · intro hv; rw [hv] at hv_rfc
        by_cases hc : 1 ≤ o.dad.sent.val ∧ o.last.val + s.nd.retrans_ms.val ≤ s.now.val
        · exact ⟨by omega, hc.2⟩
        · have hnot0 : ¬ (0 < 0) := Nat.lt_irrefl 0
          have hc' : ¬ (o.dad.sent.val = 1 ∧ o.last.val + s.nd.retrans_ms.val ≤ s.now.val) :=
            fun h => hc ⟨by omega, h.2⟩
          simp only [hnot0, hc, hc', ↓reduceIte] at hv_rfc
          cases hv_rfc
      · rintro ⟨hs1, hle⟩
        have hc : 1 ≤ o.dad.sent.val ∧ o.last.val + s.nd.retrans_ms.val ≤ s.now.val := ⟨by omega, hle⟩
        have hnot0 : ¬ (0 < 0) := Nat.lt_irrefl 0
        cases hv : v <;> rw [hv] at hv_rfc <;> simp only [hnot0, hc, hs1, ↓reduceIte] at hv_rfc
        · cases hv_rfc
        · cases hv_rfc
    simp only [mem_own_ref, array_as_ref_eq, Std.bind_ok, ho0, lift, htr, hv_exec] at hdad_e
    cases hv : v with
    | Pending | Duplicate =>
      have hnot_u : ¬ (o.dad.sent.val = 1 ∧ o.last.val + s.nd.retrans_ms.val ≤ s.now.val) := by
        intro hc; have := hv_unique_iff.mpr hc; rw [hv] at this; cases this
      simp only [hv, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hdad_e
      exact Or.inr ⟨hnot_u, hdad_e.symm⟩
    | Unique =>
      have hu := hv_unique_iff.mp hv
      simp only [hv, Std.bind_ok, ↓reduceIte,
        mem_own_mut, array_as_mut_eq, uncurry_apply_pair] at hdad_e
      obtain ⟨⟨o1, hb1⟩, hm1, -, hb1v⟩ := LinkStationSend.ok_of_spec
        (Slice.index_mut_usize_spec s.nd.own.to_slice at' (by simp [Slice.length, Array.val_to_slice, hown4]; omega))
      rw [hm1, Std.bind_ok] at hdad_e
      let t_mid : Std.Array nd.Own 4#usize := arrayMutBack s.nd.own (hb1 { o1 with state := .Assigned })
      obtain ⟨⟨o2, hb2⟩, hm2, ho2v, hb2v⟩ := LinkStationSend.ok_of_spec
        (Slice.index_mut_usize_spec t_mid.to_slice at' (by simp [Slice.length, Array.val_to_slice, t_mid.property]; omega))
      change (do
        let p ← Slice.index_mut_usize t_mid.to_slice at'
        let (_, self1) ← Link.owe_up Mem { s with nd := { s.nd with
            own := arrayMutBack t_mid (p.2 { p.1 with deadline := core.num.U64.MAX }),
            generation := core.num.U64.wrapping_add s.nd.generation 1#u64 } } (OwedUp.Address (.Assigned o.address))
        ok self1) = ok s' at hdad_e
      rw [hm2, Std.bind_ok] at hdad_e; dsimp only at hdad_e
      let s_pre_up : ArrayLink := { s with nd := { s.nd with
          own := arrayMutBack t_mid (hb2 { o2 with deadline := core.num.U64.MAX }),
          generation := core.num.U64.wrapping_add s.nd.generation 1#u64 } }
      obtain ⟨_, s1, owe_up_any_post⟩ :=
        owe_up_any_spec s_pre_up (OwedUp.Address (.Assigned o.address)) inv.owed_up_start_lt inv.owed_up_len_le
      have howe := owe_up_any_post.run
      have hulen_mono := owe_up_any_post.owed_up_len_le
      have hs1_eq := owe_up_any_post.frame
      have report := owe_up_any_post.ring
      rw [howe, Std.bind_ok] at hdad_e; simp only [uncurry_apply_pair, ok.injEq] at hdad_e
      have hs'_s1 : s' = s1 := hdad_e.symm
      have ht4 : t_mid.val.length = 4 := t_mid.property
      have hs1_own : s1.nd.own.val = t_mid.val.set at'.val { o2 with deadline := core.num.U64.MAX } := by
        rw [hs1_eq]
        have hb : (hb2 { o2 with deadline := core.num.U64.MAX }).val = t_mid.val.set at'.val { o2 with deadline := core.num.U64.MAX } := by
          rw [show hb2 _ = t_mid.to_slice.set at' _ from congrFun hb2v _, slice_set_val, Array.val_to_slice]
        exact (arrayMutBack_val t_mid _ (by rw [hb, List.length_set, t_mid.property])).trans hb
      have hmid_val : t_mid.val = s.nd.own.val.set at'.val { o1 with state := .Assigned } := by
        have hb : (hb1 { o1 with state := .Assigned }).val = s.nd.own.val.set at'.val { o1 with state := .Assigned } := by
          rw [show hb1 _ = s.nd.own.to_slice.set at' _ from congrFun hb1v _, slice_set_val, Array.val_to_slice]
        exact (arrayMutBack_val s.nd.own _ (by rw [hb, List.length_set, hown4]; rfl)).trans hb
      have ho2_st : o2.state = .Assigned := by
        simp only [Array.val_to_slice] at ho2v
        have hget : t_mid.val[at'.val]? = some { o1 with state := .Assigned } := by
          rw [hmid_val, List.getElem?_set_self (by omega)]
        have h2 := List.getElem?_eq_getElem (by omega : at'.val < t_mid.val.length)
        rw [hget, ← ho2v, Option.some.injEq] at h2
        rw [← h2]
      have ho'_st : o'.state = .Assigned := by
        rw [hs'_s1, hs1_own, List.getElem?_set_self (by omega), Option.some.injEq] at ho'
        rw [← ho']; exact ho2_st
      have upperWidth := congrArg List.length report
      rw [show s_pre_up.owed_up_len = s.owed_up_len from rfl] at upperWidth
      have ordinary : s1.owed_up_len.val ≤ 16 ∨ s1.owed_up_len = s.owed_up_len := by
        by_cases room : s.owed_up_len.val < 16
        · left
          simp [ringElems, _root_.Link.Calls.pushOwedUp, Nat.not_le.mpr room] at upperWidth
          omega
        · right
          apply UScalar.eq_of_val_eq
          simpa [ringElems, _root_.Link.Calls.pushOwedUp, Nat.le_of_not_gt room] using upperWidth
      exact Or.inl ⟨hu, ho'_st, by rw [hs'_s1]; exact hulen_mono, by rwa [hs'_s1]⟩
  have hup_le : s.owed_up_len.val ≤ s'.owed_up_len.val := by
    rcases hdad_cases with ⟨-, -, hulen, _⟩ | ⟨-, rfl⟩ <;> omega
  have hcore_eq :
      coreWakeRank s' + (if isTentative o then 10 else 0) =
      coreWakeRank s + (if isTentative o' then 10 else 0) := by
    have hcnt := countP_set isTentative (s.nd.own.val.take s.nd.own_len.val) at'.val o' (by omega)
    rw [ho_take] at hcnt
    have hcore_s' : coreWakeRank s' =
        (if s.nd.solicit_at == core.num.U64.MAX then 0 else 10) +
        10 * (s.nd.routers.val.countP fun r => r.address != 0#u128) +
        10 * ((s'.nd.own.val.take s.nd.own_len.val).countP isTentative) +
        (s.nd.cache.val.map cacheSlotWeight).sum +
        40 * unresolvedNoCacheCount s +
        100 * knownNdCount s := by
      unfold coreWakeRank unresolvedNoCacheCount knownNdCount
      conv_lhs => rw [hs'_eq]
    rw [hcore_s', htake_set]
    unfold coreWakeRank
    cases ho_st : o.state <;> cases ho'_st : o'.state <;> simp [isTentative, ho_st, ho'_st] at hcnt ⊢ <;> omega
  have hcore_le : coreWakeRank s' ≤ coreWakeRank s := by
    cases ho'_st : o'.state <;> simp [isTentative, hst, ho'_st] at hcore_eq <;> omega
  refine ⟨s', es, q', hdad, hruns, hsil, hs'_eq, hup_le, hcore_le, hother, hpost, ?_, ?_, inv', ?_⟩
  · intro hs1 hle
    rcases hdad_cases with ⟨-, ho'_ass, -, -⟩ | ⟨hnot, -⟩
    · simp [isTentative, hst, ho'_ass] at hcore_eq
      omega
    · exact absurd ⟨hs1, hle⟩ hnot
  · intro hceq
    rcases hdad_cases with ⟨-, ho'_ass, -, -⟩ | ⟨-, hs'_s⟩
    · simp [isTentative, hst, ho'_ass] at hcore_eq; omega
    · rw [hs'_s]

  · intro cap
    rcases hdad_cases with ⟨_, _, _, ordinary | same⟩ | ⟨_, rfl⟩
    · exact resolution_capacity_of_ordinary_length s' ordinary
    · exact cap.frame (by rw [hs'_eq]) (by rw [hs'_eq]) (by rw [same])
    · exact cap

/-- What `timers_loop0_rank_post` gives about `s'`, `es`, `q'`. -/
structure TimersLoop0RankPostPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (at' : Usize) (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.timers_loop0 Mem s s.now at' = ok
      (s'.medium, s'.address, s'.addresses, s'.addresses_len, s'.ipv4_broadcasts,
       s'.neighbours, s'.keep_ms, s'.nd.own, s'.nd.own_len,
       s'.nd.cache, s'.nd.routers, s'.nd.base_reachable_ms,
       s'.nd.reachable_ms, s'.nd.retrans_ms, s'.nd.cur_hop_limit,
       s'.nd.link_mtu, s'.nd.dad_transmits, s'.nd.loopback,
       s'.nd.solicitations, s'.nd.solicit_at, s'.nd.random,
       s'.nd.generation, s'.nd.dests, s'.nd.enabled, s'.nd.enabled_at,
       s'.nd.rs_delay, s'.nd.last_rs, s'.nd.ns_unheld, s'.nd.dest_next,
       s'.owed, s'.owed_start, s'.owed_len, s'.owed_up,
       s'.owed_up_start, s'.owed_up_len, s'.now, s'.due,
       s'.unheld_since, s'.arp_due)
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  silent : (∀ e ∈ es, SilentAt c s.now.val e)
  frame : s' = { s with
      nd := { s.nd with own := s'.nd.own, generation := s'.nd.generation }
      owed_up := s'.owed_up, owed_up_len := s'.owed_up_len }
  owed_up_len_le : s.owed_up_len.val ≤ s'.owed_up_len.val
  rank_le : coreWakeRank s' ≤ coreWakeRank s
  own_before : (∀ j < at'.val, s'.nd.own.val[j]? = s.nd.own.val[j]?)
  own_post : (∀ j, at'.val ≤ j → j < s.nd.own_len.val → ∀ o', s'.nd.own.val[j]? = some o' →
      o'.state = .Tentative →
      o'.dad.sent.val = 0 ∨ s.now.val < o'.last.val + s.nd.retrans_ms.val)
  rank_step : ((∃ j, at'.val ≤ j ∧ j < s.nd.own_len.val ∧ ∃ o, s.nd.own.val[j]? = some o ∧
        o.state = .Tentative ∧ o.dad.sent.val = 1 ∧ o.last.val + s.nd.retrans_ms.val ≤ s.now.val) →
      coreWakeRank s' < coreWakeRank s)
  rank_eq : (coreWakeRank s' = coreWakeRank s → s'.nd.own = s.nd.own)
  inv : StateInv c s' q'
  capacity : (ResolutionCapacity s → ResolutionCapacity s')

/-- Loop rank & quiescence postcondition for `discovery.Link.timers_loop0`. -/
theorem timers_loop0_rank_post {c : _root_.Link.Calls.Config} :
    ∀ (k : Nat) {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q) (at' : Usize),
      at'.val ≤ s.nd.own_len.val → s.nd.own_len.val - at'.val = k →
      ∃ s' es q', TimersLoop0RankPostPost c s q at' s' es q' := by
  intro k
  induction k with
  | zero =>
    intro s q inv at' hle hdiff
    have hge : ¬ (at' < s.nd.own_len) := fun h => by have : at'.val < s.nd.own_len.val := h; omega
    refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, le_refl _, le_refl _, fun _ _ => rfl,
      fun j h1 h2 => by omega, fun ⟨j, h1, h2, _⟩ => by omega, fun _ => rfl, inv, id⟩
    rw [discovery.Link.timers_loop0, ite_eq_right_of_eq_false _ _ (eq_false hge)]
  | succ k ih =>
    intro s q inv at' hle hdiff
    have hlt_nat : at'.val < s.nd.own_len.val := by omega
    have hlt : at' < s.nd.own_len := hlt_nat
    have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
    have hat4 : at'.val < 4 := by have := inv.own_len_le; omega
    obtain ⟨o, ho, hov⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.nd.own.to_slice at' (by simp [Slice.length, Array.val_to_slice, hown4]; exact hat4))
    have ho_get : s.nd.own.val[at'.val]? = some o := by
      rw [List.getElem?_eq_getElem (by rw [hown4]; exact hat4)]; simp only [Array.val_to_slice] at hov; rw [hov]
    have hstep1 : ∃ s1 es1 q1,
        (do
          let b ← match o.state with | .Tentative => ok true | .Assigned => ok false | .Duplicate => ok false
          if b && (o.deadline <= s.now) then discovery.Link.dad_timer Mem s s.now at' else ok s) = ok s1 ∧
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es1 q1 ∧
        (∀ e ∈ es1, SilentAt c s.now.val e) ∧
        s1 = { s with
          nd := { s.nd with own := s1.nd.own, generation := s1.nd.generation }
          owed_up := s1.owed_up, owed_up_len := s1.owed_up_len } ∧
        s.owed_up_len.val ≤ s1.owed_up_len.val ∧
        coreWakeRank s1 ≤ coreWakeRank s ∧
        (∀ j < s.nd.own_len.val, j ≠ at'.val → s1.nd.own.val[j]? = s.nd.own.val[j]?) ∧
        (∀ o', s1.nd.own.val[at'.val]? = some o' → o'.state = .Tentative →
          o'.dad.sent.val = 0 ∨ s.now.val < o'.last.val + s.nd.retrans_ms.val) ∧
        (o.state = .Tentative → o.dad.sent.val = 1 → o.last.val + s.nd.retrans_ms.val ≤ s.now.val →
          coreWakeRank s1 < coreWakeRank s) ∧
        (coreWakeRank s1 = coreWakeRank s → s1.nd.own = s.nd.own) ∧
        StateInv c s1 q1 ∧ (ResolutionCapacity s → ResolutionCapacity s1) := by
      cases hst : o.state with
      | Tentative =>
        by_cases hdl : o.deadline ≤ s.now
        · obtain ⟨s1, es1, q1, dad_timer_rank_post_post⟩ :=
            dad_timer_rank_post inv at' hlt_nat o ho_get hst
          have hdad := dad_timer_rank_post_post.run
          have hr1 := dad_timer_rank_post_post.runs
          have hs1 := dad_timer_rank_post_post.silent
          have h1eq := dad_timer_rank_post_post.frame
          have hup1 := dad_timer_rank_post_post.owed_up_len_le
          have hcore1 := dad_timer_rank_post_post.rank_le
          have hoth1 := dad_timer_rank_post_post.own_other
          have hpost1 := dad_timer_rank_post_post.own_post
          have hstr1 := dad_timer_rank_post_post.rank_step
          have hceq1 := dad_timer_rank_post_post.rank_eq
          have hinv1 := dad_timer_rank_post_post.inv
          have cap1 := dad_timer_rank_post_post.capacity
          refine ⟨s1, es1, q1, ?_, hr1, hs1, h1eq, hup1, hcore1, hoth1,
            fun o' ho' ht' => hpost1 o' ho' ht',
            fun _ hs1v hle_t => by have := hstr1 hs1v hle_t; omega, hceq1, hinv1, cap1⟩
          have hd_dl : decide (o.deadline ≤ s.now) = true := decide_eq_true hdl
          simp only [Std.bind_ok, Bool.true_and, hd_dl, ↓reduceIte, hdad]
        · have hnow_lt_dl : s.now.val < o.deadline.val := by scalar_tac
          have h_dad := inv.own_dad_inv at'.val hlt_nat o ho_get hst
          have hsent_le := h_dad.sent_le
          have hsent1 := h_dad.sent_once
          refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, le_refl _, le_refl _, fun _ _ _ => rfl, ?_, ?_, fun _ => rfl, inv, id⟩
          · have hd_dl : decide (o.deadline ≤ s.now) = false := decide_eq_false hdl
            simp only [Std.bind_ok, Bool.true_and, hd_dl, Bool.false_eq_true, ↓reduceIte]
          · intro o' ho' _
            rw [ho_get, Option.some.injEq] at ho'; subst ho'
            by_cases hs0 : o.dad.sent.val = 0
            · exact Or.inl hs0
            · right
              have hdl1 := (hsent1 (by omega)).2.2
              have hact : activeAt (o.last.val + s.nd.retrans_ms.val) ≤ o.last.val + s.nd.retrans_ms.val :=
                Nat.min_le_left _ _
              omega
          · intro _ hs1v hle_t
            exfalso
            have hdl1 := (hsent1 hs1v).2.2
            have hact : activeAt (o.last.val + s.nd.retrans_ms.val) ≤ o.last.val + s.nd.retrans_ms.val :=
              Nat.min_le_left _ _
            omega
      | Assigned | Duplicate =>
        refine ⟨s, [], q, by simp [Std.bind_ok], .nil rfl, by simp, rfl, le_refl _, le_refl _,
          fun _ _ _ => rfl, ?_, (fun h => by cases h), fun _ => rfl, inv, id⟩
        intro o' ho' ht'; rw [ho_get, Option.some.injEq] at ho'; subst ho'; rw [hst] at ht'; cases ht'
    obtain ⟨s1, es1, q1, hs1_exec, hruns1, hsil1, hs1_eq, hup1, hcore1, hoth1, hpost1, hstr1, hceq1, hinv1, cap1⟩ := hstep1
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (usize_add1_bound (by omega)))
    have hs1_len : s1.nd.own_len = s.nd.own_len := by rw [hs1_eq]
    have hs1_now : s1.now = s.now := by rw [hs1_eq]
    have hs1_ret : s1.nd.retrans_ms = s.nd.retrans_ms := by rw [hs1_eq]
    have hat1_val : at1.val = at'.val + 1 := by simpa using hat1v
    obtain ⟨s', es2, q', hloop2, hruns2, hsil2, hs'_eq, hup2, hcore2, hpre2, hpost2, hstr2, hceq2, hinv', cap2⟩ :=
      ih hinv1 at1 (by rw [hs1_len]; omega) (by rw [hs1_len]; omega)
    refine ⟨s', es1 ++ es2, q', ?_, LinkLayerState.runs_append hruns1 hruns2,
      fun e he => (List.mem_append.mp he).elim (hsil1 e) (fun h => hs1_now ▸ hsil2 e h),
      by rw [hs'_eq, hs1_eq], by omega, by omega, ?_, ?_, ?_,
      fun hceq => (hceq2 (by omega)).trans (hceq1 (by omega)), hinv', fun cap => cap2 (cap1 cap)⟩
    · rw [discovery.Link.timers_loop0, ite_eq_left hlt]
      simp only [mem_own_ref, array_as_ref_eq, Std.bind_ok, ho]
      cases hst : o.state <;> simp only [hst, Std.bind_ok, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hs1_exec ⊢
      · by_cases hdl : o.deadline ≤ s.now
        · have hd_dl : decide (o.deadline ≤ s.now) = true := decide_eq_true hdl
          simp only [hd_dl, ↓reduceIte] at hs1_exec ⊢
          rw [hs1_exec, Std.bind_ok, hat1, Std.bind_ok, ← hs1_now]; exact hloop2
        · have hd_dl : decide (o.deadline ≤ s.now) = false := decide_eq_false hdl
          simp only [hd_dl, Bool.false_eq_true, ↓reduceIte] at hs1_exec ⊢
          rw [ok.injEq] at hs1_exec; subst hs1_exec
          rw [Std.bind_ok, hat1, Std.bind_ok]; exact hloop2
      · rw [ok.injEq] at hs1_exec; subst hs1_exec; rw [hat1, Std.bind_ok]; exact hloop2
      · rw [ok.injEq] at hs1_exec; subst hs1_exec; rw [hat1, Std.bind_ok]; exact hloop2
    · intro j hj
      rw [hpre2 j (by omega), hoth1 j (by omega) (by omega)]
    · intro j hj1 hj2 o' ho' ht'
      by_cases hja : j = at'.val
      · subst hja
        rw [hpre2 at'.val (by omega)] at ho'
        exact hpost1 o' ho' ht'
      · rw [← hs1_now, ← hs1_ret]
        exact hpost2 j (by omega) (by rw [hs1_len]; exact hj2) o' ho' ht'
    · rintro ⟨j, hj1, hj2, oj, hoj, hstj, hs1j, hlej⟩
      by_cases hja : j = at'.val
      · subst hja
        rw [ho_get, Option.some.injEq] at hoj; subst hoj
        have := hstr1 hstj hs1j hlej
        omega
      · have hoj1 : s1.nd.own.val[j]? = some oj := by rw [hoth1 j hj2 hja]; exact hoj
        have := hstr2 ⟨j, by omega, by rw [hs1_len]; exact hj2, oj, hoj1, hstj, hs1j, by rw [hs1_now, hs1_ret]; exact hlej⟩
        omega

theorem u8_sat_add_1 (x : U8) (hx : x.val < 255) :
    (core.num.U8.saturating_add x 1#u8).val = x.val + 1 := by
  have h := UScalar.saturating_add_val_eq x 1#u8
  change (core.num.U8.saturating_add x 1#u8).val = min (UScalar.max .U8) (x.val + (1#u8).val) at h
  have hmax : (UScalar.max .U8 : Nat) = 255 := by simp [UScalar.max, U8.max, U8.numBits]
  have h1 : (1#u8).val = 1 := rfl
  omega

/-- Clearing a due failed slot removes its cooldown weight and preserves
the count of unresolved replies. -/
theorem failed_row_timer_rank {s s' : ArrayLink} (place : Usize) (n : nd.Neighbour6)
    (inside : place.val < 8) (row : s.nd.cache.val[place.val]? = some n)
    (nonzero : n.address ≠ 0#u128) (failed : n.failed = true)
    (found : nd.Nd.place Mem s.nd n.address = ok place)
    (run : discovery.Link.neighbour_timer Mem s s.now n = ok s') :
    coreWakeRank s' < coreWakeRank s := by
  obtain ⟨cache, queued, start, len, _, own, ownLen, routers, solicitAt, _, _⟩ :=
    LinkLayerNdCore.neighbour_timer_failed_readback place n inside row found failed run
  have replyQueue : ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 =
      ringElems s.owed.val s.owed_start.val s.owed_len.val 8 := by rw [queued, start, len]
  have unresolved := unresolvedNoCacheCount_expire row failed cache replyQueue
  have known : knownNdCount s' = knownNdCount s := by unfold knownNdCount; rw [replyQueue]
  have index : place.val < s.nd.cache.val.length := by rw [cache_len_8]; exact inside
  have hsum := list_sum_map_set cacheSlotWeight s.nd.cache.val place.val nd.NO_NEIGHBOUR6 index
  have old : s.nd.cache.val[place.val]'index = n := by
    have hget := List.getElem?_eq_getElem index
    rw [row] at hget
    exact (Option.some.inj hget).symm
  rw [old] at hsum
  have smaller := cacheSlotWeight_expire n nonzero failed
  unfold coreWakeRank
  rw [solicitAt, routers, own, ownLen, unresolved, known, cache]
  omega

def FutureFailedAt (s : ArrayLink) (slot time : Nat) : Prop :=
  ∀ row, s.nd.cache.val[slot]? = some row → row.address ≠ 0#u128 →
    row.failed = true → time < U64.max / 2 → time < row.deadline.val

def CooldownFuture (s : ArrayLink) : Prop :=
  ∀ row ∈ s.nd.cache.val, row.address ≠ 0#u128 → row.failed = true →
    s.now.val < U64.max / 2 → s.now.val < row.deadline.val

theorem cooldownFuture_of_due_future {c : _root_.Link.Calls.Config}
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (future : s.now.val < s.due.val) : CooldownFuture s := by
  intro row member nonzero _ _
  exact Nat.lt_of_lt_of_le future (inv.due_bound.2.2.1 row member nonzero).1

theorem futureFailedAt_unfailed {s : ArrayLink} {slot time : Nat} {row : nd.Neighbour6}
    (read : s.nd.cache.val[slot]? = some row) (live : row.failed = false) :
    FutureFailedAt s slot time := by
  intro next found _ failed _
  rw [read, Option.some.injEq] at found
  subst next
  simp [live] at failed

theorem futureFailedAt_empty {s : ArrayLink} {slot time : Nat}
    (read : s.nd.cache.val[slot]? = some nd.NO_NEIGHBOUR6) :
    FutureFailedAt s slot time := by
  intro next found nonzero _ _
  rw [read, Option.some.injEq] at found
  subst next
  simp [nd.NO_NEIGHBOUR6] at nonzero

end LinkLayerWakeProgress
