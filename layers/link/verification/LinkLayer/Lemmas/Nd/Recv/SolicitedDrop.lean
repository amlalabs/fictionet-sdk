import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Core.Apply6
import LinkLayer.Lemmas.Nd.Core.Apply6Repair
import LinkLayer.Lemmas.Nd.Core.DropOldest
import LinkLayer.Lemmas.Nd.Core.DropOwed
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.Router
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Nd.HostRfc
import LinkLayer.Lemmas.Nd.Recv.Deps
import LinkLayer.Lemmas.Nd.Recv.Lift
import LinkLayer.Lemmas.Nd.Recv.SilentAt
import LinkLayer.Lemmas.StationSend
import LinkLayer.Record.Clause.Calls
import LinkLayer.Effect.Nd.NoActions

/-! # Link layer Neighbor Discovery receive path

This file: `drop_step_lift`, `replace_pending_reply_drops`, `replace_pending_reply_no_cache_slot`, `solicited_full_refused`, `assignedReply`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link LinkLayerState
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerNdRecv

/-! ## Section 5: `solicited_spec` -/

/-- Dropping the pending advertisement `sold` (RFC 4861 section 7.2.2: the new
arrival replaces the oldest entry) while the freshly owed `sol`, appended last,
stays queued and unresolved. -/
theorem drop_step_lift {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State} {t : Nat}
    (sol sold : _root_.Link.Calls.Solicited) (pre post : List _root_.Link.Calls.Solicited) (m : Bool)
    (hclk : q.arp.clock = t) (hen : q.nd.ipv6Disabled = false)
    (hq : q.nd.owedNa = pre ++ sold :: post) (hm : _root_.Link.Calls.missedAt c q.nd t m)
    (hunsp : _root_.Link.Nd.isUnspecified sold.ip.src = false)
    (hinc : (q.nd.cache sold.ip.src).all (·.reach == .incomplete) = true)
    (hunsp' : _root_.Link.Nd.isUnspecified sol.ip.src = false)
    (hinc' : (q.nd.cache sol.ip.src).all (·.reach == .incomplete) = true)
    (hrec : sol.received = t) :
    _root_.Link.Calls.Step c { q with nd := { q.nd with owedNa := q.nd.owedNa ++ [sol] } }
      (.dropUnresolvedNa t sold)
      { q with nd := { q.nd with owedNa := (pre ++ post) ++ [sol], missedDeadline := m } } := by
  refine LinkStep.dropUnresolvedNa_iff.mpr ⟨pre, post ++ [sol], m, { clock_le := Nat.le_of_eq hclk, ipv6_on := hen, owed_split := by simp [hq], missed := ?_, src_specified := hunsp, src_unresolved := hinc, other_unresolved := ⟨sol, by simp, hunsp', hinc'⟩, next := ?_ }⟩
  · simpa [_root_.Link.Calls.missedAt, overdue_append_fresh_sol c _ t sol hrec] using hm
  · have hat : ({ q with nd := { q.nd with owedNa := q.nd.owedNa ++ [sol] } } : _root_.Link.Calls.State).at t =
        { q with nd := { q.nd with owedNa := q.nd.owedNa ++ [sol] } } := state_at_eq hclk
    rw [hat]; simp

/-- What `solicited_drop_part` gives about `s2`, `q2`, `es`. -/
structure SolicitedDropPartPost (c : _root_.Link.Calls.Config) (s1 : ArrayLink) (q1 : _root_.Link.Calls.State) (destination : U128) (sol : _root_.Link.Calls.Solicited) (s2 : ArrayLink) (q2 : _root_.Link.Calls.State) (es : List _root_.Link.Calls.Ev) : Prop where
  run : discovery.Link.drop_oldest_unresolved Mem s1 destination = ok s2
  frame : s2 = { s1 with owed := s2.owed, owed_start := s2.owed_start, owed_len := s2.owed_len }
  owed_len_le : s2.owed_len.val ≤ s1.owed_len.val
  own_eq : q2.nd.own = q1.nd.own
  cache_eq : q2.nd.cache = q1.nd.cache
  runs : Machines.Rfc.Runs (fun x => x = { q1 with nd := { q1.nd with owedNa := q1.nd.owedNa ++ [sol] } })
      (_root_.Link.Calls.Step c) es { q2 with nd := { q2.nd with owedNa := q2.nd.owedNa ++ [sol] } }
  kinds : (∀ e ∈ es, ∃ s0, e = .dropUnresolvedNa s1.now.val s0)
  inv : StateInv c s2 q2

/-- `drop_oldest_unresolved` for the destination of a freshly owed advertisement
`sol`: either nothing is dropped, or the model drops the matching pending
advertisement while `sol` stays owed. -/
theorem solicited_drop_part {c : _root_.Link.Calls.Config} (deps : NdRecvDeps c)
    {s1 : ArrayLink} {q1 : _root_.Link.Calls.State} (inv1 : StateInv c s1 q1)
    (destination : U128) (sol : _root_.Link.Calls.Solicited)
    (hrec : sol.received = s1.now.val)
    (hunsp : _root_.Link.Nd.isUnspecified sol.ip.src = false)
    (hinc : (q1.nd.cache sol.ip.src).all (·.reach == .incomplete) = true) :
    ∃ s2 q2 es, SolicitedDropPartPost c s1 q1 destination sol s2 q2 es := by
  obtain ⟨s2, hdrop, hs2_eq, hcase⟩ := deps.drop_oldest_unresolved_spec inv1 destination
  rcases hcase with hsame | ⟨hlen, sold, pre, post, m, hq, hm, hunsp_o, hinc_o, inv2⟩
  · subst hsame
    exact ⟨s2, q1, [], { run := hdrop,
                         frame := hs2_eq,
                         owed_len_le := Nat.le_refl _,
                         own_eq := rfl,
                         cache_eq := rfl,
                         runs := .nil rfl,
                         kinds := (fun _ h => by cases h),
                         inv := inv1 }⟩
  · refine ⟨s2, { q1 with nd := { q1.nd with owedNa := pre ++ post, missedDeadline := m } }, [.dropUnresolvedNa s1.now.val sold], { run := hdrop,
                                                                                                                                    frame := hs2_eq,
                                                                                                                                    owed_len_le := by omega,
                                                                                                                                    own_eq := rfl,
                                                                                                                                    cache_eq := rfl,
                                                                                                                                    runs := ?_,
                                                                                                                                    kinds := ?_,
                                                                                                                                    inv := inv2 }⟩
    · exact runs_single (drop_step_lift sol sold pre post m inv1.clock_eq inv1.ipv6_enabled hq hm
        hunsp_o hinc_o hunsp hinc hrec)
    · intro e he; simp only [List.mem_singleton] at he; exact ⟨sold, he⟩

def withReplyQueue (s queue : ArrayLink) : ArrayLink :=
  { s with owed := queue.owed, owed_start := queue.owed_start, owed_len := queue.owed_len }

private theorem pop_owed_replyQueue {before after base : ArrayLink} {offset : Usize} {item : Owed}
    (run : Link.pop_owed Mem before offset = ok (item, after)) :
    Link.pop_owed Mem (withReplyQueue base before) offset =
      ok (item, withReplyQueue base after) := by
  unfold Link.pop_owed at run ⊢
  simp only [mem_owed_ref, array_as_ref_eq, Std.bind_ok, withReplyQueue] at run ⊢
  obtain ⟨index, hindex, run⟩ := bind_success run
  rw [hindex, Std.bind_ok]
  obtain ⟨read, hread, run⟩ := bind_success run
  rw [hread, Std.bind_ok]
  obtain ⟨⟨owed, start⟩, hshift, run⟩ := bind_success run
  simp only [hshift, Std.bind_ok, uncurry_apply_pair]
  obtain ⟨len, hlen, run⟩ := bind_success run
  rw [hlen, Std.bind_ok, ok.injEq, Prod.mk.injEq]
  obtain ⟨hitem, hafter⟩ := Prod.mk.inj (Result.ok_injective run)
  subst after
  exact ⟨hitem, rfl⟩

/-- The oldest unresolved reply depends only on the outgoing ring. -/
private theorem drop_oldest_unresolved_replyQueue {before after base : ArrayLink} (destination : U128)
    (hfull : before.owed_len.val ≤ 8)
    (run : discovery.Link.drop_oldest_unresolved Mem before destination = ok after) :
    discovery.Link.drop_oldest_unresolved Mem (withReplyQueue base before) destination =
      ok (withReplyQueue base after) := by
  let loop (s : ArrayLink) (offset : Usize) :=
    discovery.Link.drop_oldest_unresolved_loop Mem s.medium s.address s.addresses s.addresses_len
      s.ipv4_broadcasts s.neighbours s.keep_ms s.nd s.owed s.owed_start s.owed_len s.owed_up
      s.owed_up_start s.owed_up_len s.now s.due s.unheld_since s.arp_due destination 8#usize offset
  have carry (remaining : Nat) :
      ∀ offset : Usize, before.owed_len.val - offset.val = remaining →
        offset.val ≤ before.owed_len.val →
        loop before offset = ok after →
        loop (withReplyQueue base before) offset = ok (withReplyQueue base after) := by
    induction remaining with
    | zero =>
      intro offset hz bound hrun
      have finished : ¬ offset < before.owed_len := by scalar_tac
      simp only [loop] at hrun ⊢
      rw [discovery.Link.drop_oldest_unresolved_loop.eq_1, ite_eq_right finished] at hrun
      have : before = after := Result.ok_injective hrun
      subst after
      rw [discovery.Link.drop_oldest_unresolved_loop.eq_1]
      simp only [withReplyQueue, finished, ↓reduceIte]
    | succ remaining ih =>
      intro offset hremaining bound hrun
      have scanning : offset < before.owed_len := by scalar_tac
      simp only [loop] at hrun ⊢
      rw [discovery.Link.drop_oldest_unresolved_loop.eq_1, ite_eq_left scanning] at hrun
      rw [discovery.Link.drop_oldest_unresolved_loop.eq_1]
      simp only [withReplyQueue, scanning, ↓reduceIte, mem_owed_ref, array_as_ref_eq, Std.bind_ok] at hrun ⊢
      obtain ⟨index, hindex, hrun⟩ := bind_success hrun
      simp only [hindex, Std.bind_ok, mem_owed_ref, array_as_ref_eq]
      obtain ⟨item, hitem, hrun⟩ := bind_success hrun
      rw [hitem, Std.bind_ok]
      obtain ⟨found, hfound, hrun⟩ := bind_success hrun
      rw [hfound, Std.bind_ok]
      cases found with
      | true =>
        simp only [↓reduceIte] at hrun ⊢
        obtain ⟨⟨item', next⟩, hpop, hrun⟩ := bind_success hrun
        have hnext : next = after := Result.ok_injective (by simpa only [uncurry_apply_pair] using hrun)
        subst next
        have hpop' := pop_owed_replyQueue (base := base) hpop
        simp only [withReplyQueue] at hpop'
        simp only [hpop', Std.bind_ok, uncurry_apply_pair]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hrun ⊢
        obtain ⟨next, hnext, nextVal⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := offset) (y := 1#usize) (by scalar_tac))
        rw [hnext, Std.bind_ok] at hrun ⊢
        change next.val = offset.val + 1 at nextVal
        change offset.val < before.owed_len.val at scanning
        exact ih next (by omega) (by omega) hrun
  have hsize : before.owed.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Slice.length, Array.val_to_slice, LinkLayerArp.owed_len_8]
  simp only [discovery.Link.drop_oldest_unresolved, mem_owed_ref, array_as_ref_eq, Std.bind_ok, hsize] at run
  have done := carry before.owed_len.val 0#usize (by simp) (by simp) run
  exact (by simpa only [loop, discovery.Link.drop_oldest_unresolved, withReplyQueue,
    mem_owed_ref, array_as_ref_eq, Std.bind_ok, hsize] using done)

/-- Clearing an observed source can delete a hidden failed row, but it
commutes with replacement of the station's reply queue. -/
private theorem apply6_clear_replyQueue {s s' : ArrayLink} (queue : ArrayLink) (source : U128)
    (run : discovery.Link.apply6 Mem s s.now source none nd.NO_ACTIONS discovery.Confirmed.No = ok s') :
    discovery.Link.apply6 Mem (withReplyQueue s queue) s.now source none nd.NO_ACTIONS
      discovery.Confirmed.No = ok (withReplyQueue s' queue) := by
  obtain ⟨index, hindex, hle, _, _⟩ := LinkLayerNdCore.place_spec s.nd source
  simp only [discovery.Link.apply6, LinkEffect.no_actions_eq, withReplyQueue, Std.bind_ok, Bool.false_eq_true,
    ↓reduceIte, hindex, LinkLayerNdCore.cache_len_eq] at run ⊢
  by_cases fits : index < 8#usize
  · simp only [fits, ↓reduceIte, mem_cache_ref, array_as_ref_eq] at run ⊢
    have hlt : index.val < (s.nd.cache.to_slice).length := by
      change index.val < 8 at fits
      simpa [Slice.length, Array.val_to_slice, s.nd.cache.property] using fits
    obtain ⟨row, hrow, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s.nd.cache.to_slice index hlt)
    simp only [hrow, Std.bind_ok, LinkLayerNdCore.note_ns_evicted_spec, mem_cache_mut, array_as_mut_eq,
      uncurry_apply_pair] at run ⊢
    obtain ⟨updated, hupdate, _⟩ := LinkStationSend.ok_of_spec
      (Slice.update_spec s.nd.cache.to_slice index nd.NO_NEIGHBOUR6 hlt)
    simp only [hupdate, Std.bind_ok, ok.injEq] at run ⊢
    subst s'
    rfl
  · simp only [fits, ↓reduceIte, ok.injEq] at run ⊢
    subst s'
    rfl

/-- Completing an incomplete row leaves queued replies unresolved and
commutes with replacing their queue. The assigned address keeps any pending
solicitation on the row. -/
private theorem finish_incomplete_replyQueue {s s' : ArrayLink} (queue : ArrayLink)
    (index : Usize) (row : nd.Neighbour6) (localAddress : U128)
    (inside : index.val < 8) (incomplete : row.entry.reach = .Incomplete)
    (assigned : nd.Nd.assigned_source Mem s.nd = ok localAddress) (nonzero : localAddress ≠ 0#u128)
    (run : discovery.Link.finish_apply6 Mem s s.now index row = ok s') :
    discovery.Link.finish_apply6 Mem (withReplyQueue s queue) s.now index row =
      ok (withReplyQueue s' queue) := by
  have hlt : index.val < s.nd.cache.to_slice.length := by
    simpa [Slice.length, Array.val_to_slice, s.nd.cache.property] using inside
  obtain ⟨updated, hupdate, _⟩ := LinkStationSend.ok_of_spec
    (Slice.update_spec s.nd.cache.to_slice index row hlt)
  obtain ⟨ready, hready, _⟩ := when_ready_at_spec row.ns_spaced_from s.nd.retrans_ms
  obtain ⟨deadline, hdeadline, _, _⟩ := active_at_val ready
  have hfalse : decide False = false := rfl
  have hnot_true : decide (¬ True) = false := rfl
  have hnot_false : decide (¬ False) = true := rfl
  cases want : row.want_ns <;>
    simp only [discovery.Link.finish_apply6, discovery.Link.resolve_owed_na, withReplyQueue,
      want, Std.bind_ok, uncurry_apply_pair, assigned, nonzero, Bool.false_eq_true, Bool.true_and,
      Bool.false_and, Bool.true_or, ↓reduceIte, mem_cache_mut, array_as_mut_eq,
      hupdate, LinkLayerNdCore.schedule_spec, discovery.Link.ns_ready_at, hready, hdeadline,
      incomplete, hfalse, hnot_true, hnot_false, ok.injEq] at run ⊢
  all_goals
    simp only [← want, hupdate, Std.bind_ok, ok.injEq] at run ⊢
    subst s'
    rfl

/-- Finishing an observed incomplete source entry commutes with the
preflight's selective reply removal. -/
private theorem apply6_incomplete_replyQueue {s s' : ArrayLink} (queue : ArrayLink)
    (source localAddress : U128) (index : Usize) (row : nd.Neighbour6)
    (place : nd.Nd.place Mem s.nd source = ok index)
    (inside : index.val < 8) (atSlot : s.nd.cache.val[index.val]? = some row)
    (same : row.address = source) (live : row.failed = false)
    (incomplete : row.entry.reach = .Incomplete)
    (assigned : nd.Nd.assigned_source Mem s.nd = ok localAddress) (nonzero : localAddress ≠ 0#u128)
    (run : discovery.Link.apply6 Mem s s.now source (some row.entry) nd.NO_ACTIONS
      discovery.Confirmed.No = ok s') :
    discovery.Link.apply6 Mem (withReplyQueue s queue) s.now source (some row.entry) nd.NO_ACTIONS
      discovery.Confirmed.No = ok (withReplyQueue s' queue) := by
  subst source
  have hslot : index ≠ 8#usize := fun h => by rw [h] at inside; exact (Nat.lt_irrefl 8) inside
  have hrow : s.nd.cache.to_slice.index_usize index = ok row := by
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, Array.val_to_slice, atSlot]
  have hfinish := finish_incomplete_replyQueue (s' := s') queue index row localAddress inside incomplete assigned nonzero
  have hfalse : decide False = false := rfl
  have htrue : decide True = true := rfl
  have hnot_true : decide (¬ True) = false := rfl
  have hnot_false : decide (¬ False) = true := rfl
  have cleaned : ({ row with failed := false } : nd.Neighbour6) = row := by cases row; simp_all
  simp only [discovery.Link.apply6, LinkEffect.no_actions_eq, place, LinkLayerNdCore.cache_len_eq, hslot,
    Std.bind_ok, uncurry_apply_pair, ↓reduceIte, Bool.false_eq_true, mem_cache_ref, array_as_ref_eq,
    hrow, LinkLayerNdCore.same_reach_spec, decide_true, live, incomplete, Bool.false_or,
    Bool.or_false, Bool.false_and, Bool.and_false, Bool.not_true, Bool.not_false,
    hfalse, htrue, hnot_true, hnot_false, cleaned] at run
  change discovery.Link.finish_apply6 Mem s s.now index row = ok s' at run
  simpa only [discovery.Link.apply6, LinkEffect.no_actions_eq, place, LinkLayerNdCore.cache_len_eq, hslot,
    Std.bind_ok, uncurry_apply_pair, ↓reduceIte, Bool.false_eq_true, mem_cache_ref, array_as_ref_eq,
    hrow, LinkLayerNdCore.same_reach_spec, decide_true, live, incomplete, Bool.false_or,
    Bool.or_false, Bool.false_and, Bool.and_false, Bool.not_true, Bool.not_false,
    hfalse, htrue, hnot_true, hnot_false, cleaned, withReplyQueue] using hfinish run

/-- A learned incomplete source entry is the original native cache entry. -/
private theorem ns_learn_incomplete {source : U128}
    {slla : Option (Std.Array U8 6#usize)} {before : Option nd.Entry} {entry : nd.Entry}
    (run : nd.ns_learn source slla before = ok (some entry))
    (incomplete : entry.reach = .Incomplete) : before = some entry := by
  unfold nd.ns_learn at run
  split at run
  · exact Result.ok_injective run
  · cases slla with
    | none => exact Result.ok_injective run
    | some link =>
      cases before with
      | none =>
        have unchanged := Option.some.inj (Result.ok_injective run)
        rw [← unchanged] at incomplete
        cases incomplete
      | some old =>
        change (do
          let holds ← nd.holds old link
          if holds then ok (some old) else ok (some { old with reach := .Stale, link })) =
          ok (some entry) at run
        obtain ⟨holds, hholds, _⟩ := LinkStationSend.ok_of_spec (LinkNdHostRfc.holds_spec old link)
        rw [hholds, Std.bind_ok] at run
        cases holds with
        | true => exact Result.ok_injective run
        | false =>
          have unchanged := Option.some.inj (Result.ok_injective run)
          rw [← unchanged] at incomplete
          cases incomplete

/-- Clearing the selected source or retaining its live incomplete entry
does not make that source reachable in the native cache. -/
private theorem unresolved_source_after_apply {c : _root_.Link.Calls.Config}
    {s applied : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (source : U128) (learned : Option nd.Entry)
    (nonzero : source ≠ 0#u128) (nonmulticast : source.val / 2 ^ 120 ≠ 0xff)
    (nonloopback : source ≠ 1#u128)
    (incomplete : ∀ en, learned = some en → en.reach = .Incomplete)
    (retained : ∀ en, learned = some en → ∃ row ∈ s.nd.cache.val,
      row.address = source ∧ row.failed = false ∧ row.entry = en)
    (run : discovery.Link.apply6 Mem s s.now source learned nd.NO_ACTIONS discovery.Confirmed.No = ok applied) :
    nd.Nd.resolved Mem applied.nd source = ok none ∧
    withReplyQueue applied s = applied := by
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  obtain ⟨out, _, _, happlied, _, post, _, _, _⟩ :=
    LinkLayerNdCore.apply6_spec inv source learned nd.NO_ACTIONS .No m hm nonzero nonmulticast
      (fun _ _ _ => nonloopback)
      (by simp [LinkEffect.no_actions_eq])
      (by
        intro en he _ different
        obtain ⟨row, member, same, live, entry⟩ := retained en he
        exact (different row member same).elim
          (fun failed => Bool.noConfusion (live.symm.trans failed))
          (fun differentReach => (differentReach (congrArg nd.Entry.reach entry)).elim))
      (by simp [LinkEffect.no_actions_eq])
      (by
        intro en he _ inactive
        obtain ⟨row, member, same, live, entry⟩ := retained en he
        rcases inactive row member same with failed | reachable | stale
        · cases live.symm.trans failed
        · rw [entry, incomplete en he] at reachable
          cases reachable
        · rw [entry, incomplete en he] at stale
          cases stale)
      (by simp [LinkEffect.no_actions_eq])
      (by
        intro en he absent
        obtain ⟨row, member, same, _, _⟩ := retained en he
        exact (absent row member same).elim)
      true (by simp)
  have same := Result.ok_injective (happlied.symm.trans run)
  subst out
  have queue := post.owed_unchanged (by simp [LinkEffect.no_actions_eq]) incomplete
  refine ⟨?_, ?_⟩
  · obtain ⟨resolved, hresolved, value⟩ := LinkLayerNdCore.resolved_spec applied.nd source
    suffices resolved = none from this ▸ hresolved
    rw [value]
    cases lookup : applied.nd.cache.val.find?
        (fun row => row.address != 0#u128 && decide (ip6Of row.address = ip6Of source)) with
    | none => rfl
    | some row =>
      have selected := List.find?_some lookup
      simp only [Bool.and_eq_true, decide_eq_true_eq] at selected
      have same := ip6Of_inj selected.2
      obtain ⟨en, he, entry, _, _⟩ := post.target_cache_entry row (List.mem_of_find?_eq_some lookup) same
      simp [entry, incomplete en he]
  · unfold withReplyQueue
    rw [← queue.1, ← queue.2.1, ← queue.2.2]

/-- A successful full-ring admission runs the ordinary oldest-reply removal
before learning the solicitation's source. -/
theorem replace_pending_reply_drops {s admitted : ArrayLink} {source : U128}
    {learned : Option nd.Entry}
    (run : discovery.Link.replace_pending_reply Mem s source learned = ok (true, admitted))
    (hstart : s.owed_start.val < 8) (hfull : s.owed_len.val = 8) :
    discovery.Link.drop_oldest_unresolved Mem s source = ok admitted := by
  obtain ⟨removed, drop_oldest_unresolved_pure_post⟩ :=
    LinkLayerNdCore.drop_oldest_unresolved_pure s source hstart (by omega)
  have hdrop := drop_oldest_unresolved_pure_post.run
  obtain ⟨accepted, result, hrun, _, hyes⟩ :=
    LinkLayerNdCore.replace_pending_reply_spec s source learned hstart hfull
  rw [run, ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨hb, hs⟩ := hrun
  subst accepted
  subst result
  obtain ⟨hnz, hplace, _⟩ := hyes rfl
  have hlen := LinkLayerNdCore.cache_len_eq s.nd
  have hnoLt : ¬ (8#usize < 8#usize) := by
    change ¬ (8 : Nat) < 8
    exact Nat.lt_irrefl 8
  have hsize : removed.owed.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Slice.length, Array.val_to_slice, LinkLayerArp.owed_len_8]
  have hresult : removed = admitted := by
    cases learned with
    | none =>
      simp only [discovery.Link.replace_pending_reply, hnz, ↓reduceIte, hdrop, Std.bind_ok,
        mem_owed_ref, array_as_ref_eq, hsize, ok.injEq, Prod.mk.injEq] at run
      exact run.2
    | some entry =>
      by_cases hi : entry.reach = .Incomplete
      · simp only [discovery.Link.replace_pending_reply, hnz, ↓reduceIte, hlen, hi, Std.bind_ok,
          hdrop, mem_owed_ref, array_as_ref_eq, hsize, ok.injEq, Prod.mk.injEq] at run
        exact run.2
      · obtain ⟨hp, hv⟩ := hplace entry rfl hi
        cases he : entry.reach <;> first | exact (hi he).elim |
          (simp only [discovery.Link.replace_pending_reply, hnz, ↓reduceIte, hlen, he, hp, hv,
            hnoLt, Bool.false_eq_true, Std.bind_ok, hdrop, mem_owed_ref,
            array_as_ref_eq, hsize, ok.injEq, Prod.mk.injEq] at run
           exact run.2)
  rwa [hresult] at hdrop

/-- A full ring can admit a solicitation with a non-incomplete learned
entry only when the entry has no native slot. In that case its attempted
cache write leaves the station from the preflight unchanged. -/
theorem replace_pending_reply_no_cache_slot {s admitted : ArrayLink} {source : U128}
    (entry : nd.Entry) (hreach : entry.reach ≠ .Incomplete)
    (run : discovery.Link.replace_pending_reply Mem s source (some entry) = ok (true, admitted))
    (hstart : s.owed_start.val < 8) (hfull : s.owed_len.val = 8) :
    discovery.Link.apply6 Mem admitted s.now source (some entry) nd.NO_ACTIONS
      discovery.Confirmed.No = ok admitted := by
  obtain ⟨accepted, result, hrun, _, hyes⟩ :=
    LinkLayerNdCore.replace_pending_reply_spec s source (some entry) hstart hfull
  rw [run, ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨hb, hs⟩ := hrun
  subst accepted
  subst result
  obtain ⟨_, hslot, hframe, _⟩ := hyes rfl
  obtain ⟨hplace, hvictim⟩ := hslot entry rfl hreach
  have hnd : admitted.nd = s.nd := by rw [hframe]
  simp [discovery.Link.apply6, LinkEffect.no_actions_eq, hnd, hplace, LinkLayerNdCore.cache_len_eq, hvictim]

/-- The full-ring preflight and the observed source update commute on
the admitted path. The same pending reply is removed, and the accepted source
still needs resolution when its new reply is queued. -/
theorem replace_pending_reply_apply {c : _root_.Link.Calls.Config}
    {s admitted applied : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (source : U128) (slla : Option (Std.Array U8 6#usize)) (before learned : Option nd.Entry)
    (nonmulticast : source.val / 2 ^ 120 ≠ 0xff) (nonloopback : source ≠ 1#u128)
    (assigned : ∃ address, nd.Nd.assigned_source Mem s.nd = ok address ∧ address ≠ 0#u128)
    (full : s.owed_len.val = 8)
    (cached : nd.Nd.entry Mem s.nd source = ok before)
    (learn : nd.ns_learn source slla before = ok learned)
    (accepted : discovery.Link.replace_pending_reply Mem s source learned = ok (true, admitted))
    (apply : discovery.Link.apply6 Mem s s.now source learned nd.NO_ACTIONS discovery.Confirmed.No = ok applied) :
    source ≠ 0#u128 ∧ nd.Nd.resolved Mem applied.nd source = ok none ∧
    ∃ removed, discovery.Link.drop_oldest_unresolved Mem applied source = ok removed ∧
      removed.owed_len.val < 8 ∧ removed = withReplyQueue applied removed ∧
      discovery.Link.apply6 Mem admitted s.now source learned nd.NO_ACTIONS discovery.Confirmed.No = ok removed := by
  obtain ⟨admission, result, native, _, hyes⟩ :=
    LinkLayerNdCore.replace_pending_reply_spec s source learned inv.owed_start_lt full
  have ⟨agree, selected⟩ := Prod.mk.inj (Result.ok_injective (native.symm.trans accepted))
  subst admission
  subst result
  obtain ⟨nonzero, slots, frame, _, length, _⟩ := hyes rfl
  have dropped := replace_pending_reply_drops accepted inv.owed_start_lt full
  have applied_unchanged (resolved : nd.Nd.resolved Mem applied.nd source = ok none)
      (queue : withReplyQueue applied s = applied)
      (commutes : discovery.Link.apply6 Mem (withReplyQueue s admitted) s.now source
        learned nd.NO_ACTIONS discovery.Confirmed.No = ok (withReplyQueue applied admitted)) :
      source ≠ 0#u128 ∧ nd.Nd.resolved Mem applied.nd source = ok none ∧
      ∃ removed, discovery.Link.drop_oldest_unresolved Mem applied source = ok removed ∧
        removed.owed_len.val < 8 ∧ removed = withReplyQueue applied removed ∧
        discovery.Link.apply6 Mem admitted s.now source learned nd.NO_ACTIONS discovery.Confirmed.No = ok removed := by
    refine ⟨nonzero, resolved, withReplyQueue applied admitted, ?_, ?_, rfl, ?_⟩
    · have readback := drop_oldest_unresolved_replyQueue (base := applied) source inv.owed_len_le dropped
      simpa only [queue] using readback
    · change admitted.owed_len.val < 8
      omega
    · have same : admitted = withReplyQueue s admitted := frame
      simpa only [← same] using commutes
  cases learned with
  | none =>
    obtain ⟨resolved, queue⟩ := unresolved_source_after_apply inv source none nonzero nonmulticast nonloopback
      (by simp) (by simp) apply
    exact applied_unchanged resolved queue (apply6_clear_replyQueue admitted source apply)
  | some entry =>
    by_cases incomplete : entry.reach = .Incomplete
    · have retained := ns_learn_incomplete learn incomplete
      subst before
      obtain ⟨index, place_post⟩ := LinkLayerNdCore.place_spec s.nd source
      have place := place_post.run
      have bound := place_post.idx_le
      have zero := place_post.zero_full
      have atSlot := place_post.found
      have first := place_post.no_dup
      have find := LinkLayerNdCore.cache_find_iff_place s.nd source index bound zero atSlot first
      obtain ⟨entry', nativeEntry, selectedEntry⟩ := LinkLayerNdCore.entry_spec s.nd source
      have same := Result.ok_injective (nativeEntry.symm.trans cached)
      rw [same, find] at selectedEntry
      by_cases inside : index.val < 8
      · obtain ⟨_, row, atIndex, address⟩ := atSlot inside
        simp only [inside, ↓reduceIte, atIndex, Option.bind_some] at selectedEntry
        cases failed : row.failed
        · simp only [failed, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at selectedEntry
          subst entry
          obtain ⟨localAddress, localRun, localNonzero⟩ := assigned
          have retainedRow : ∀ en, some row.entry = some en → ∃ x ∈ s.nd.cache.val,
              x.address = source ∧ x.failed = false ∧ x.entry = en := by
            intro en equal
            exact ⟨row, List.mem_of_getElem? atIndex, address, failed, Option.some.inj equal⟩
          obtain ⟨resolved, queue⟩ := unresolved_source_after_apply inv source (some row.entry)
            nonzero nonmulticast nonloopback
            (fun en h => Option.some.inj h ▸ incomplete) retainedRow apply
          exact applied_unchanged resolved queue
            (apply6_incomplete_replyQueue admitted source localAddress index row place inside atIndex
              address failed incomplete localRun localNonzero apply)
        · simp [failed] at selectedEntry
      · simp [inside] at selectedEntry
    · obtain ⟨place, victim⟩ := slots entry rfl incomplete
      have identity : discovery.Link.apply6 Mem s s.now source (some entry) nd.NO_ACTIONS
          discovery.Confirmed.No = ok s := by
        simp [discovery.Link.apply6, LinkEffect.no_actions_eq, place, victim, LinkLayerNdCore.cache_len_eq]
      have identical := Result.ok_injective (identity.symm.trans apply)
      subst applied
      have noEntry : nd.Nd.entry Mem s.nd source = ok none := by
        have cacheSize : s.nd.cache.to_slice.len = 8#usize := by
          apply UScalar.eq_of_val_eq
          simp [Slice.len, Slice.length, Array.val_to_slice, s.nd.cache.property]
        simp [nd.Nd.entry, place, mem_cache_ref, array_as_ref_eq, cacheSize]
      have resolved : nd.Nd.resolved Mem s.nd source = ok none := by simp [nd.Nd.resolved, noEntry]
      refine ⟨nonzero, resolved, admitted, dropped, by omega, frame, ?_⟩
      exact replace_pending_reply_no_cache_slot entry incomplete accepted inv.owed_start_lt full

/-- Refusing admission for a full ring leaves an assigned solicitation's
native station at the pruned state `s_p`. The source update has been computed
but has not run. -/
theorem solicited_full_refused {s s_p : ArrayLink} (env : ndwire.Envelope) (target : U128)
    (slla : Option (Std.Array U8 6#usize)) (index : Usize) (own : nd.Own)
    (before learned : Option nd.Entry)
    (place : nd.Nd.own_place Mem s.nd target = ok index)
    (inside : index ≠ s.nd.own_len)
    (entry : s.nd.own.val[index.val]? = some own)
    (assigned : own.state = .Assigned)
    (full : s.owed_len.val = 8)
    (pruned : discovery.Link.prune_owed Mem s s.now = ok s_p)
    (full_p : s_p.owed_len.val = 8)
    (cached : nd.Nd.entry Mem s_p.nd env.source = ok before)
    (learn : nd.ns_learn env.source slla before = ok learned)
    (guard : discovery.Link.replace_pending_reply Mem s_p env.source learned = ok (false, s_p))
    (reclaim : discovery.Link.reclaim_unready_owed Mem s_p s.now = ok (false, s_p)) :
    discovery.Link.solicited Mem s s.now env target slla = ok s_p := by
  have hindex : Slice.index_usize s.nd.own.to_slice index = ok own := by
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, Array.val_to_slice, entry]
  have hsize : ∀ x : ArrayLink, x.owed.to_slice.len = 8#usize := fun x => by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Slice.length, Array.val_to_slice, LinkLayerArp.owed_len_8]
  have hfull : s.owed_len = 8#usize := UScalar.eq_of_val_eq full
  have hfull_p : s_p.owed_len = 8#usize := UScalar.eq_of_val_eq full_p
  simp only [discovery.Link.solicited, discovery.Link.admit_solicited, place, Std.bind_ok,
    inside, ↓reduceIte, mem_own_ref, array_as_ref_eq, hindex, assigned, bind_ok_pair,
    uncurry_apply_pair, Bool.false_eq_true, mem_owed_ref, hsize, hfull, pruned, cached,
    learn, hfull_p, guard, reclaim]

theorem na_reply_nonzero_destination {address : Std.Array U8 6#usize}
    {source destination target : U128} {anycast : Bool} {reply : nd.Reply}
    (nonzero : source ≠ 0#u128)
    (run : nd.na_reply false address source destination target anycast false true = ok reply) :
    reply.destination = source := by
  obtain ⟨r, hr, pure⟩ := na_reply_ok false address source destination target anycast false true
  have same := Result.ok_injective (hr.symm.trans run)
  subst r
  have hdst := congrArg _root_.Link.Nd.Host.Reply.destination pure
  have sourceGiven : ip6Of source ≠ _root_.Link.Nd.unspecified :=
    fun h => nonzero (ip6Of_inj (h.trans ip6Of_zero.symm))
  apply ip6Of_inj
  simpa [_root_.Link.Nd.Host.naReply, _root_.Link.Nd.isUnspecified, beq_iff_eq, sourceGiven] using hdst

def assignedReply (s : ArrayLink) (now : U64) (env : ndwire.Envelope) (target : U128)
    (anycast dropPending : Bool) : Result ArrayLink := do
  let reply ← nd.na_reply false s.address env.source env.destination target anycast false true
  let (ready, physical, targetLink) ←
    if reply.destination = nd.ALL_NODES then do
      let physical ← nd.group_link nd.ALL_NODES
      ok (s, physical, ndwire.TargetLink.Known)
    else do
      let resolved ← nd.Nd.resolved Mem s.nd reply.destination
      match resolved with
      | none => do
        let pending ← if dropPending then discovery.Link.drop_oldest_unresolved Mem s reply.destination else ok s
        let ready ← discovery.Link.resolve6 Mem pending now reply.destination
        ok (ready, Array.repeat 6#usize 0#u8, ndwire.TargetLink.Resolve)
      | some physical => ok (s, physical, ndwire.TargetLink.Known)
  let option ← if core.option.Option.is_some reply.tlla then ok ndwire.LinkOption.Target
    else ok ndwire.LinkOption.Nothing
  if anycast then do
    let (_, queued) ← discovery.Link.owe_nd Mem ready
      { header := .NeighborAdvertisement reply.router reply.solicited reply.overrides target
        source := target, destination := reply.destination, «to» := physical, option := option,
        anycast_at := .At now, target_link := targetLink }
    ok queued
  else do
    let (_, queued) ← discovery.Link.owe_nd Mem ready
      { header := .NeighborAdvertisement reply.router reply.solicited reply.overrides target
        source := target, destination := reply.destination, «to» := physical, option := option,
        anycast_at := .Never, target_link := targetLink }
    ok queued

end LinkLayerNdRecv
