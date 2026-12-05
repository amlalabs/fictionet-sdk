import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Core.Apply6
import LinkLayer.Lemmas.Nd.Core.Apply6Repair
import LinkLayer.Lemmas.Nd.Core.DropOwed
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.Query
import LinkLayer.Lemmas.Nd.Core.Router
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Nd.Core.WithDest
import LinkLayer.Lemmas.Nd.HostRfc
import LinkLayer.Lemmas.StationSend
import LinkLayer.Record.Clause.Calls

/-! # Neighbor Discovery core proofs for `Link<Arrays>`

This file: `pendingFor`, `pendingFor_nd`, `drop_oldest_unresolved_loop_spec`, `drop_oldest_unresolved_pure`, `replace_pending_reply_spec`, `drop_oldest_unresolved_step`, and more. -/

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

def pendingFor (dst : U128) : Owed → Bool
  | .Arp _ => false
  | .Nd out => decide (out.destination = dst) && isResolve out.target_link

theorem pendingFor_nd {dst : U128} {out : ndwire.NdOut} :
    pendingFor dst (.Nd out) = true ↔ out.destination = dst ∧ out.target_link = .Resolve := by
  cases h : out.target_link <;> simp [pendingFor, isResolve, h]

theorem drop_oldest_unresolved_loop_spec (s : ArrayLink) (dst : U128)
    (hs : s.owed_start.val < 8) (hlen : s.owed_len.val ≤ 8) :
    ∀ (m : Nat) (k : Usize), s.owed_len.val - k.val = m → k.val ≤ s.owed_len.val →
      (∀ i < k.val, ∀ x, (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[i]? = some x →
        pendingFor dst x = false) →
      ∃ s',
        discovery.Link.drop_oldest_unresolved_loop Mem
          s.medium s.address s.addresses s.addresses_len s.ipv4_broadcasts s.neighbours s.keep_ms s.nd
          s.owed s.owed_start s.owed_len s.owed_up s.owed_up_start s.owed_up_len
          s.now s.due s.unheld_since s.arp_due dst 8#usize k = ok s' ∧
        s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } ∧
        s'.owed_start.val < 8 ∧ s'.owed_len.val ≤ s.owed_len.val ∧
        (((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).all (fun x => !pendingFor dst x) ∧ s' = s) ∨
         (∃ off out, off < s.owed_len.val ∧ out.target_link = .Resolve ∧ out.destination = dst ∧
           (∀ i < off, ∀ x, (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[i]? = some x →
             pendingFor dst x = false) ∧
           ringElems s.owed.val s.owed_start.val s.owed_len.val 8 =
             (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take off ++
               Owed.Nd out :: (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (off + 1) ∧
           ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 =
             (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take off ++
               (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (off + 1) ∧
           s'.owed_len.val = s.owed_len.val - 1)) := by
  intro m
  induction m with
  | zero =>
    intro k hm hk hpre
    rw [discovery.Link.drop_oldest_unresolved_loop.eq_1]
    have hnot : ¬ (k < s.owed_len) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    refine ⟨s, rfl, rfl, hs, le_refl _, Or.inl ⟨?_, rfl⟩⟩
    rw [List.all_eq_true]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hrl : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).length = s.owed_len.val := by simp [ringElems]
    have hjlt : j < k.val := by omega
    simp [hpre j hjlt _ (List.getElem?_eq_getElem hj)]
  | succ m ih =>
    intro k hm hk hpre
    rw [discovery.Link.drop_oldest_unresolved_loop.eq_1]
    have hlt : k < s.owed_len := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have h8v : (8#usize).val = 8 := rfl
    obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s.owed_start k 8#usize hs (by omega) (by decide)
    rw [h8v] at hidxv
    rw [hidx, Std.bind_ok, mem_owed_ref, Std.bind_ok]
    have hidx8 : idx.val < 8 := by rw [hidxv]; omega
    obtain ⟨item, hitem, hitemv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, owed_len_8]; omega))
    rw [hitem, Std.bind_ok]
    have hrl : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).length = s.owed_len.val := by simp [ringElems]
    have hitem_eq : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[k.val]'(by omega) = item := by
      simp only [ringElems, List.getElem_map, List.getElem_range]
      have hlt_o : idx.val < s.owed.val.length := by rw [owed_len_8]; omega
      rw [← hidxv, LinkStationSend.getD_eq _ _ _ hlt_o]
      simpa [Array.val_to_slice] using hitemv.symm
    have hmatch : (match item with
        | Owed.Arp _ => ok false
        | Owed.Nd out => do
          let b ← match out.target_link with | .Known => ok false | .Resolve => ok true
          ok ((out.destination = dst) && b)) = ok (pendingFor dst item) := by
      cases item with
      | Arp _ => rfl
      | Nd out => cases h : out.target_link <;> simp [pendingFor, isResolve, h]
    cases hr_b : pendingFor dst item with
    | true =>
      cases item with
      | Arp _ => simp [pendingFor] at hr_b
      | Nd out =>
        obtain ⟨hdst, htl⟩ := pendingFor_nd.mp hr_b
        obtain ⟨item', s1, pop_owed_post⟩ :=
          pop_owed_spec s k hs hlen (by scalar_tac)
        have hpop := pop_owed_post.run
        have hs1_st := pop_owed_post.owed_start_lt
        have hs1_len := pop_owed_post.owed_len_dec
        have hs1_eq := pop_owed_post.frame
        have hsplit := pop_owed_post.split
        have hs1_ring := pop_owed_post.ring
        have hitem'_eq : item' = .Nd out := by
          have hget := congrArg (fun l => l[k.val]?) hsplit
          rw [List.getElem?_eq_getElem (by omega), hitem_eq] at hget
          have htl_len : ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val).length = k.val := by
            rw [List.length_take, hrl]; omega
          rw [List.getElem?_append_right (by omega), htl_len, Nat.sub_self, List.getElem?_cons_zero] at hget
          exact (Option.some.inj hget).symm
        subst hitem'_eq
        refine ⟨s1, ?_, hs1_eq, hs1_st, by omega,
          Or.inr ⟨k.val, out, by omega, htl, hdst, hpre, hsplit, hs1_ring, hs1_len⟩⟩
        refine Eq.trans (congrArg (· >>= _) hmatch) ?_
        simp [hr_b, hpop]
    | false =>
      have h1v : (1#usize).val = 1 := rfl
      obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      have hk1e : k1.val = k.val + 1 := by rw [hk1v, h1v]
      obtain ⟨s', hs', hs'_rest⟩ := ih k1 (by omega) (by omega) (by
        intro i hi x hx
        by_cases hik : i < k.val
        · exact hpre i hik x hx
        · have heq : i = k.val := by omega
          subst heq
          rw [List.getElem?_eq_getElem (by omega), hitem_eq] at hx
          cases hx
          exact hr_b)
      refine ⟨s', ?_, hs'_rest⟩
      refine Eq.trans (congrArg (· >>= _) hmatch) ?_
      simp [hr_b, hk1, hs']

/-- What `drop_oldest_unresolved_pure` gives about `s'`. -/
structure DropOldestUnresolvedPurePost (s : ArrayLink) (dst : U128) (s' : ArrayLink) : Prop where
  run : discovery.Link.drop_oldest_unresolved Mem s dst = ok s'
  frame : s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len }
  owed_start_lt : s'.owed_start.val < 8
  owed_len_le : s'.owed_len.val ≤ s.owed_len.val
  dropped : (((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).all (fun x => !pendingFor dst x) ∧ s' = s) ∨
      (∃ off out, off < s.owed_len.val ∧ out.target_link = .Resolve ∧ out.destination = dst ∧
        (∀ i < off, ∀ x, (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[i]? = some x →
          pendingFor dst x = false) ∧
        ringElems s.owed.val s.owed_start.val s.owed_len.val 8 =
          (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take off ++
            Owed.Nd out :: (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (off + 1) ∧
        ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 =
          (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take off ++
            (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (off + 1) ∧
        s'.owed_len.val = s.owed_len.val - 1))

/-- `drop_oldest_unresolved s dst` removes the first queued advertisement to
`dst` still waiting for resolution, or changes nothing when none is queued. -/
theorem drop_oldest_unresolved_pure (s : ArrayLink) (dst : U128)
    (hs : s.owed_start.val < 8) (hlen : s.owed_len.val ≤ 8) :
    ∃ s', DropOldestUnresolvedPurePost s dst s' := by
  have hlen8 : s.owed.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, Array.val_to_slice, owed_len_8]
  obtain ⟨s', hloop, hframe, hrest⟩ :=
    drop_oldest_unresolved_loop_spec s dst hs hlen s.owed_len.val 0#usize (by simp) (Nat.zero_le _)
      (fun i hi => by simp at hi)
  obtain ⟨hst, hle, hdrop⟩ := hrest
  refine ⟨s', { run := ?_, frame := hframe, owed_start_lt := hst, owed_len_le := hle, dropped := hdrop }⟩
  unfold discovery.Link.drop_oldest_unresolved
  simp only [mem_owed_ref, array_as_ref_eq, Std.bind_ok]
  rw [hlen8]
  exact hloop

/-- The full-ring admission checks the cache before removing the first pending
reply to the same source. A refusal leaves the whole station unchanged. -/
theorem replace_pending_reply_spec (s : ArrayLink) (source : U128) (learned : Option nd.Entry)
    (hstart : s.owed_start.val < 8) (hfull : s.owed_len.val = 8) :
    let queue := ringElems s.owed.val s.owed_start.val s.owed_len.val 8
    ∃ admitted s', discovery.Link.replace_pending_reply Mem s source learned = ok (admitted, s') ∧
      (admitted = false → s' = s) ∧
      (admitted = true → source ≠ 0#u128 ∧
        (∀ entry, learned = some entry → entry.reach ≠ .Incomplete →
          nd.Nd.place Mem s.nd source = ok 8#usize ∧ nd.Nd.victim Mem s.nd = ok 8#usize) ∧
        s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } ∧
        s'.owed_start.val < 8 ∧ s'.owed_len.val + 1 = s.owed_len.val ∧
        ∃ off out, off < s.owed_len.val ∧ out.target_link = .Resolve ∧ out.destination = source ∧
          (∀ i < off, ∀ x, queue[i]? = some x →
            (match x with
             | .Arp _ => false
             | .Nd item => decide (item.destination = source) &&
                 (match item.target_link with | .Resolve => true | .Known => false)) = false) ∧
          queue = queue.take off ++ .Nd out :: queue.drop (off + 1) ∧
          ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 = queue.eraseIdx off) := by
  intro queue
  by_cases hsource : source = 0#u128
  · exact ⟨false, s, by simp [discovery.Link.replace_pending_reply, hsource], fun _ => rfl, by simp⟩
  obtain ⟨sq, drop_oldest_unresolved_pure_post⟩ :=
    drop_oldest_unresolved_pure s source hstart (by omega)
  have hdrop := drop_oldest_unresolved_pure_post.run
  have hframe := drop_oldest_unresolved_pure_post.frame
  have hstart' := drop_oldest_unresolved_pure_post.owed_start_lt
  have hresult := drop_oldest_unresolved_pure_post.dropped
  have hsize : sq.owed.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Slice.length, Array.val_to_slice, owed_len_8]
  let admitted : Bool := decide (sq.owed_len < 8#usize)
  have hno (h : admitted = false) : sq = s := by
    rcases hresult with ⟨_, hsame⟩ | ⟨off, out, hoff, _, _, _, _, _, hlen⟩
    · exact hsame
    · have hroom : sq.owed_len < 8#usize := by
        change sq.owed_len.val < 8
        omega
      exact False.elim (by simp [admitted, hroom] at h)
  have hyes (h : admitted = true) : sq.owed_len.val + 1 = s.owed_len.val ∧
      ∃ off out, off < s.owed_len.val ∧ out.target_link = .Resolve ∧ out.destination = source ∧
        (∀ i < off, ∀ x, queue[i]? = some x →
          (match x with
           | .Arp _ => false
           | .Nd item => decide (item.destination = source) &&
               (match item.target_link with | .Resolve => true | .Known => false)) = false) ∧
        queue = queue.take off ++ .Nd out :: queue.drop (off + 1) ∧
        ringElems sq.owed.val sq.owed_start.val sq.owed_len.val 8 = queue.eraseIdx off := by
    rcases hresult with ⟨_, heq⟩ | ⟨off, out, hoff, hlink, hdst, hfirst, hbefore, hafter, hlen⟩
    · have hnoRoom : ¬ sq.owed_len < 8#usize := by
        change ¬ sq.owed_len.val < 8
        rw [heq, hfull]
        exact Nat.lt_irrefl 8
      simp [admitted, hnoRoom] at h
    · exact ⟨by omega, off, out, hoff, hlink, hdst, hfirst, hbefore,
        by rw [List.eraseIdx_eq_take_drop_succ]; exact hafter⟩
  cases learned with
  | none =>
    refine ⟨admitted, sq, ?_, hno, fun h => ⟨hsource, by simp, hframe, hstart', hyes h⟩⟩
    simp only [discovery.Link.replace_pending_reply, hsource, ↓reduceIte, hdrop, mem_owed_ref,
      array_as_ref_eq, Std.bind_ok, hsize, admitted]
  | some entry =>
    by_cases hinc : entry.reach = .Incomplete
    · refine ⟨admitted, sq, ?_, hno, fun h => ⟨hsource, ?_, hframe, hstart', hyes h⟩⟩
      · simp only [discovery.Link.replace_pending_reply, hsource, ↓reduceIte, cache_len_eq,
          Std.bind_ok, hinc, hdrop, mem_owed_ref, array_as_ref_eq, hsize, admitted]
      · intro other he hother
        cases he
        exact (hother hinc).elim
    · obtain ⟨place, hplace, hplace_le, _⟩ := place_spec s.nd source
      by_cases hplace_lt : place < 8#usize
      · refine ⟨false, s, ?_, fun _ => rfl, by simp⟩
        cases hr : entry.reach <;> first | exact (hinc hr).elim |
          simp only [discovery.Link.replace_pending_reply, hsource, ↓reduceIte, cache_len_eq, Std.bind_ok,
            hr, Bool.false_eq_true, hplace, hplace_lt]
      obtain ⟨victim, hvictim, hvictim_le, _⟩ := victim_spec s.nd
      by_cases hvictim_lt : victim < 8#usize
      · refine ⟨false, s, ?_, fun _ => rfl, by simp⟩
        cases hr : entry.reach <;> first | exact (hinc hr).elim |
          simp only [discovery.Link.replace_pending_reply, hsource, ↓reduceIte, cache_len_eq, Std.bind_ok,
            hr, Bool.false_eq_true, hplace, hplace_lt, hvictim, hvictim_lt]
      refine ⟨admitted, sq, ?_, hno, fun h => ⟨hsource, ?_, hframe, hstart', hyes h⟩⟩
      · cases hr : entry.reach <;> first | exact (hinc hr).elim |
          simp only [discovery.Link.replace_pending_reply, hsource, ↓reduceIte, cache_len_eq, Std.bind_ok,
            hr, Bool.false_eq_true, hplace, hplace_lt, hvictim, hvictim_lt, hdrop,
            mem_owed_ref, array_as_ref_eq, hsize, admitted]
      · change ¬ place.val < 8 at hplace_lt
        change ¬ victim.val < 8 at hvictim_lt
        have place_eq : place = 8#usize := UScalar.eq_of_val_eq (by change place.val = 8; omega)
        have victim_eq : victim = 8#usize := UScalar.eq_of_val_eq (by change victim.val = 8; omega)
        exact fun _ _ _ => ⟨place_eq ▸ hplace, victim_eq ▸ hvictim⟩

/-- What `drop_oldest_unresolved_step` gives about `s'`, `sol`, `q'`. -/
structure DropOldestUnresolvedStepPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (dst : U128) (s' : ArrayLink) (sol : _root_.Link.Calls.Solicited) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.drop_oldest_unresolved Mem s dst = ok s'
  frame : s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len }
  owed_start_lt : s'.owed_start.val < 8
  owed_len_dec : s'.owed_len.val = s.owed_len.val - 1
  arps_eq : owedArps (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8) =
      owedArps (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)
  unresolved : unresolvedCount (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8) + 1 =
      unresolvedCount (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)
  step : _root_.Link.Calls.Step c q (.dropUnresolvedNa s.now.val sol) q'
  silent : SilentAt c s.now.val (.dropUnresolvedNa s.now.val sol)
  missed : (∃ m, _root_.Link.Calls.missedAt c q.nd s.now.val m ∧
      q' = { q with nd := { q.nd with owedNa := q'.nd.owedNa, missedDeadline := m } })
  dropped : (∃ dropped live',
      q'.nd.owedNa.Perm (dropped ++ live') ∧
      (∀ x ∈ dropped, q'.nd.missedDeadline = true ∨
        ((q'.nd.own.any fun o => o.address == x.target && o.anycast) = true ∧
          (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
            (q'.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
          x.received + 1000 < s.now.val)) ∧
      List.Forall₂ (NdNaRel c q' s.address)
        (owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8)) live')

/-- Core step lemma for `drop_oldest_unresolved`: works even when `unresolvedCount = 8` (as happens
transiently inside `prune_owed` before calling `drop_oldest_unresolved`). -/
theorem drop_oldest_unresolved_step {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State}
    (hclk : q.arp.clock = s.now.val) (hipv6 : q.nd.ipv6Disabled = false)
    (dst : U128) (hs : s.owed_start.val < 8) (hlen : s.owed_len.val ≤ 8)
    (hpend : ∃ x ∈ ringElems s.owed.val s.owed_start.val s.owed_len.val 8, pendingFor dst x = true)
    (hge2 : 2 ≤ unresolvedCount (ringElems s.owed.val s.owed_start.val s.owed_len.val 8))
    (hnd : ∃ dropped live,
      q.nd.owedNa.Perm (dropped ++ live) ∧
      (∀ x ∈ dropped, q.nd.missedDeadline = true ∨
        ((q.nd.own.any fun o => o.address == x.target && o.anycast) = true ∧
          (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
            (q.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
          x.received + 1000 < s.now.val)) ∧
      List.Forall₂ (NdNaRel c q s.address)
        (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) live) :
    ∃ s' sol q', DropOldestUnresolvedStepPost c s q dst s' sol q' := by
  obtain ⟨s', drop_oldest_unresolved_pure_post⟩ := drop_oldest_unresolved_pure s dst hs hlen
  have hdrop := drop_oldest_unresolved_pure_post.run
  have hs'_eq := drop_oldest_unresolved_pure_post.frame
  have hs'_st := drop_oldest_unresolved_pure_post.owed_start_lt
  have hres := drop_oldest_unresolved_pure_post.dropped
  obtain ⟨off, out, hoff, htl, -, -, hsplit, hring, hs'_len⟩ : ∃ off out, off < s.owed_len.val ∧
      out.target_link = .Resolve ∧ out.destination = dst ∧
      (∀ i < off, ∀ x, (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[i]? = some x →
        pendingFor dst x = false) ∧
      ringElems s.owed.val s.owed_start.val s.owed_len.val 8 =
        (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take off ++
          Owed.Nd out :: (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (off + 1) ∧
      ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 =
        (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take off ++
          (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (off + 1) ∧
      s'.owed_len.val = s.owed_len.val - 1 := by
    rcases hres with ⟨hall, -⟩ | h
    · obtain ⟨x, hx, hpx⟩ := hpend
      have := List.all_eq_true.mp hall x hx
      simp [hpx] at this
    · exact h
  have hcnt : unresolvedCount (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8) + 1 =
      unresolvedCount (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) := by
    have hc : unresolvedCount (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) =
        unresolvedCount ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take off) +
        (1 + unresolvedCount ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (off + 1))) := by
      conv_lhs => rw [hsplit]
      rw [unresolvedCount_append]
      unfold unresolvedCount
      rw [List.countP_cons]
      simp [htl]; omega
    rw [hring, unresolvedCount_append]; omega
  have harps : owedArps (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8) =
      owedArps (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) := by
    rw [hring]; conv_rhs => rw [hsplit]
    rw [owedArps_append, owedArps_append]; simp [owedArps, List.filterMap_cons]
  have hnds_s : owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) =
      owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take off) ++
        out :: owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (off + 1)) := by
    conv_lhs => rw [hsplit]
    rw [owedNds_append]; simp [owedNds, List.filterMap_cons]
  have hnds_s' : owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8) =
      owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take off) ++
        owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (off + 1)) := by
    rw [hring, owedNds_append]
  obtain ⟨dropped, live, hperm, hdrop_inv, hlive⟩ := hnd
  rw [hnds_s] at hlive
  obtain ⟨l1, sol, l2, list_forall2_split_mid_post⟩ := list_forall2_split_mid hlive
  obtain rfl := list_forall2_split_mid_post.split
  have hl1 := list_forall2_split_mid_post.pre_rel
  have hrel_sol := list_forall2_split_mid_post.mid_rel
  have hl2 := list_forall2_split_mid_post.post_rel
  have hlive' := list_forall2_append hl1 hl2
  have hsol_mem : sol ∈ q.nd.owedNa :=
    hperm.mem_iff.mpr (List.mem_append_right dropped (List.mem_append_right l1 (List.mem_cons_self ..)))
  obtain ⟨pre, post, hsplit_q⟩ := List.append_of_mem hsol_mem
  have hperm_rem : (pre ++ post).Perm (dropped ++ (l1 ++ l2)) := by
    have h1 : (sol :: (pre ++ post)).Perm q.nd.owedNa := by
      rw [hsplit_q]; exact List.perm_middle.symm
    have h2 : (sol :: (dropped ++ (l1 ++ l2))).Perm (dropped ++ (l1 ++ sol :: l2)) := by
      have ha : dropped ++ (l1 ++ sol :: l2) = (dropped ++ l1) ++ sol :: l2 := by simp [List.append_assoc]
      have hb : dropped ++ (l1 ++ l2) = (dropped ++ l1) ++ l2 := by simp [List.append_assoc]
      rw [ha, hb]; exact List.perm_middle.symm
    exact (List.perm_cons sol).mp ((h1.trans hperm).trans h2.symm)
  obtain ⟨hsrc_nu, hsrc_cache, _⟩ := ndNaRel_resolve_src hrel_sol htl
  obtain ⟨out2, hout2_mem, hout2_tl⟩ := (unresolvedCount_pos_iff_exists _).mp (by omega : 0 < unresolvedCount (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8))
  rw [hnds_s'] at hout2_mem
  obtain ⟨sol2, hsol2_mem, hrel_sol2⟩ := list_forall2_mem_left hlive' hout2_mem
  obtain ⟨hsrc2_nu, hsrc2_cache, _⟩ := ndNaRel_resolve_src hrel_sol2 hout2_tl
  have hsol2_in : sol2 ∈ pre ++ post := hperm_rem.mem_iff.mpr (List.mem_append_right dropped hsol2_mem)
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  let q' : _root_.Link.Calls.State :=
    { q.at s.now.val with nd := { q.nd with owedNa := pre ++ post, missedDeadline := m } }
  have hq'_eq : q' = { q with nd := { q.nd with owedNa := pre ++ post, missedDeadline := m } } := by
    cases q with
    | mk arp addrs4 dups nd =>
      cases arp with
      | mk table asked owed clock =>
        simp only [_root_.Link.Calls.State.at, q']
        dsimp only at hclk; subst hclk; rfl
  have hstep : _root_.Link.Calls.Step c q (.dropUnresolvedNa s.now.val sol) q' :=
    LinkStep.dropUnresolvedNa_iff.mpr ⟨pre, post, m, { clock_le := by omega, ipv6_on := hipv6, owed_split := hsplit_q, missed := hm, src_specified := hsrc_nu, src_unresolved := hsrc_cache, other_unresolved := ⟨sol2, hsol2_in, hsrc2_nu, hsrc2_cache⟩, next := rfl }⟩
  have hsilent : SilentAt c s.now.val (.dropUnresolvedNa s.now.val sol) :=
    ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩
  refine ⟨s', sol, q', hdrop, hs'_eq, hs'_st, hs'_len, harps, hcnt, hstep, hsilent, ⟨m, hm, hq'_eq⟩,
    dropped, l1 ++ l2, hperm_rem, fun x hx => ?_, ?_⟩
  · rcases hdrop_inv x hx with hmd | hrest
    · exact Or.inl (hm.mpr (Or.inl hmd))
    · exact Or.inr (by simpa [hq'_eq] using hrest)
  · rw [hnds_s']
    exact hlive'.imp fun {o1 o2} h => by simpa [hq'_eq, NdNaRel, _root_.Link.Calls.NdState.assigned] using h

/-- What `drop_oldest_unresolved_spec` gives about `s'`, `sol`, `q'`. -/
structure DropOldestUnresolvedSpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (dst : U128) (s' : ArrayLink) (sol : _root_.Link.Calls.Solicited) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.drop_oldest_unresolved Mem s dst = ok s'
  frame : s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len }
  owed_len_dec : s'.owed_len.val = s.owed_len.val - 1
  unresolved : unresolvedCount (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8) + 1 =
      unresolvedCount (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)
  step : _root_.Link.Calls.Step c q (.dropUnresolvedNa s.now.val sol) q'
  silent : SilentAt c s.now.val (.dropUnresolvedNa s.now.val sol)
  inv : StateInv c s' q'

/-- Full `StateInv` spec for `drop_oldest_unresolved`. -/
theorem drop_oldest_unresolved_spec {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (dst : U128)
    (hpend : ∃ x ∈ ringElems s.owed.val s.owed_start.val s.owed_len.val 8, pendingFor dst x = true)
    (hge2 : 2 ≤ unresolvedCount (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) :
    ∃ s' sol q', DropOldestUnresolvedSpecPost c s q dst s' sol q' := by
  obtain ⟨s', sol, q', drop_oldest_unresolved_step_post⟩ :=
    drop_oldest_unresolved_step inv.clock_eq inv.ipv6_enabled dst inv.owed_start_lt inv.owed_len_le hpend hge2 inv.owed_nd_rel
  have hdrop := drop_oldest_unresolved_step_post.run
  have hs'_eq := drop_oldest_unresolved_step_post.frame
  have hs'_st := drop_oldest_unresolved_step_post.owed_start_lt
  have hs'_len := drop_oldest_unresolved_step_post.owed_len_dec
  have harps := drop_oldest_unresolved_step_post.arps_eq
  have hcnt := drop_oldest_unresolved_step_post.unresolved
  have hstep := drop_oldest_unresolved_step_post.step
  have hsilent := drop_oldest_unresolved_step_post.silent
  obtain ⟨m, hm, hq'_eq⟩ := drop_oldest_unresolved_step_post.missed
  have hnd' := drop_oldest_unresolved_step_post.dropped
  refine ⟨s', sol, q', { run := hdrop,
                         frame := hs'_eq,
                         owed_len_dec := hs'_len,
                         unresolved := hcnt,
                         step := hstep,
                         silent := hsilent,
                         inv := ?_ }⟩
  have hinv_m := inv.with_missedDeadline m (fun h => hm.mpr (Or.inl h))
  have hsf : LinkOwedFrame s s' := by
    rw [hs'_eq]
    exact { medium := rfl, address := rfl, addresses := rfl, addresses_len := rfl, neighbours := rfl, keep_ms := rfl, nd := rfl, owed_up := rfl, owed_up_start := rfl, owed_up_len := rfl, now := rfl, due := rfl, unheld_since := rfl, arp_due := rfl }
  rw [hq'_eq] at hnd' ⊢
  exact
    { hinv_m with
      medium := hsf.medium.trans inv.medium
      station_hw := by rw [hsf.address]; exact inv.station_hw
      station_mac := by rw [hsf.address]; exact inv.station_mac
      station_timeout := by rw [hsf.keep_ms]; exact inv.station_timeout
      station_broadcasts := by rw [hs'_eq]; exact inv.station_broadcasts
      nb_arp_unresolved_wanted := by rw [hs'_eq]; exact inv.nb_arp_unresolved_wanted
      nb_arp_attempts := by rw [hs'_eq]; exact inv.nb_arp_attempts
      nb_arp_waiting := by rw [hs'_eq]; exact inv.nb_arp_waiting
      nb_arp_cooldown := by rw [hs'_eq]; exact inv.nb_arp_cooldown
      keep_ms_eq := by rw [hsf.keep_ms]; exact inv.keep_ms_eq
      transmits_eq := by rw [hsf.nd]; exact inv.transmits_eq
      dad_one := by rw [hsf.nd]; exact inv.dad_one
      loopback_s := by rw [hsf.nd]; exact inv.loopback_s
      clock_eq := by rw [hsf.now]; exact inv.clock_eq
      addrs4_len := by rw [hsf.addresses_len]; exact inv.addrs4_len
      addrs4_nodup := by rw [hsf.addresses, hsf.addresses_len]; exact inv.addrs4_nodup
      addrs4_eq := by rw [hsf.addresses, hsf.addresses_len]; exact inv.addrs4_eq
      nb_nodup := by rw [hsf.neighbours]; exact inv.nb_nodup
      nb_resolved_in_table := by rw [hsf.neighbours, hsf.keep_ms, hsf.now]; exact inv.nb_resolved_in_table
      table_in_nb := by rw [hsf.neighbours, hsf.keep_ms, hsf.now, hsf.unheld_since]; exact inv.table_in_nb
      table_pro := by rw [hsf.now]; exact inv.table_pro
      asked_bound := by rw [hsf.neighbours, hsf.now]; exact inv.asked_bound
      nb_asked_le := by rw [hsf.neighbours, hsf.now]; exact inv.nb_asked_le
      unheld_le := by rw [hsf.now, hsf.unheld_since]; exact inv.unheld_le
      arp_due_bound := by rw [hsf.addresses_len, hsf.neighbours, hsf.keep_ms, hsf.unheld_since, hsf.arp_due]; exact inv.arp_due_bound
      nb_want_unicast := by rw [hsf.neighbours]; exact inv.nb_want_unicast
      owed_start_lt := hs'_st
      owed_len_le := by have := inv.owed_len_le; omega
      owed_arp_rel := by rw [hsf.address, harps]; exact inv.owed_arp_rel
      owed_nd_rel := by simpa [hsf.address, hsf.now] using hnd'
      owed_up_start_lt := by rw [hsf.owed_up_start]; exact inv.owed_up_start_lt
      owed_up_len_le := by rw [hsf.owed_up_len]; exact inv.owed_up_len_le
      owed_up_eq := by rw [hsf.owed_up, hsf.owed_up_start, hsf.owed_up_len]; exact inv.owed_up_eq
      own_len_le := by rw [hsf.nd]; exact inv.own_len_le
      own_nonzero := by rw [hsf.nd]; exact inv.own_nonzero
      own_nodup := by rw [hsf.nd]; exact inv.own_nodup
      own_eq := by rw [hsf.nd]; exact inv.own_eq
      dups_mem := by rw [hsf.nd]; exact inv.dups_mem
      own_dad_inv := by rw [hsf.nd, hsf.now]; exact inv.own_dad_inv
      own_refused_inv := by (try rw [hsf.nd]); (try rw [hsf.now]); exact inv.own_refused_inv
      active_count_lt := by rw [hsf.nd]; exact inv.active_count_lt
      cache_nodup := by rw [hsf.nd]; exact inv.cache_nodup
      cache_nonmcast := by rw [hsf.nd]; exact inv.cache_nonmcast
      cache_eq := by rw [hsf.nd]; exact inv.cache_eq
      cache_fields := by rw [hsf.nd, hsf.now]; exact inv.cache_fields
      cache_failed := by rw [hsf.nd]; exact inv.cache_failed
      nd_cooldown := by rw [hsf.nd, hsf.now]; exact inv.nd_cooldown
      owedNs_perm := by rw [hsf.nd]; exact inv.owedNs_perm
      nsTimes_bound := by rw [hsf.nd]; exact inv.nsTimes_bound
      ns_unheld_le := by rw [hsf.nd, hsf.now]; exact inv.ns_unheld_le
      cache_spaced_le_since := by rw [hsf.nd]; exact inv.cache_spaced_le_since
      retransChangedAt_le := by rw [hsf.now]; exact inv.retransChangedAt_le
      routers_nodup := by rw [hsf.nd]; exact inv.routers_nodup
      routers_eq := by rw [hsf.nd]; exact inv.routers_eq
      routers_fields := by rw [hsf.nd, hsf.now]; exact inv.routers_fields
      dests_nodup := by rw [hsf.nd]; exact inv.dests_nodup
      dests_nonmcast := by rw [hsf.nd]; exact inv.dests_nonmcast
      dest_next_lt := by rw [hsf.nd]; exact inv.dest_next_lt
      dests_eq := by rw [hsf.nd]; exact inv.dests_eq
      vars_eq := by rw [hsf.nd]; exact inv.vars_eq
      mtu_bounds := by rw [hsf.nd]; exact inv.mtu_bounds
      retrans_bounds := by rw [hsf.nd]; exact inv.retrans_bounds
      reachable_bounds := by rw [hsf.nd]; exact inv.reachable_bounds
      enabled_eq := by rw [hsf.nd]; exact inv.enabled_eq
      enabled_inv := by rw [hsf.nd, hsf.now]; exact inv.enabled_inv
      rs_len := by rw [hsf.nd, hsf.now]; exact inv.rs_len
      rs_last := by rw [hsf.nd, hsf.now]; exact inv.rs_last
      rs_solicit_at := by rw [hsf.nd]; exact inv.rs_solicit_at
      due_bound := by
        obtain ⟨h1, h2, h3, h4⟩ := inv.due_bound
        exact ⟨by rw [hsf.nd, hsf.due]; exact h1,
               by rw [hsf.nd, hsf.due]; exact h2,
               by rw [hsf.nd, hsf.due]; exact h3,
               by rw [hsf.nd, hsf.due]; exact h4⟩ }

/-- What `confirm6_spec_with_capacity` gives about `s'`, `es`, `q'`. -/
structure Confirm6SpecWithCapacityPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (confirm : fictionet_interface_packets.Confirm) (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.confirm6 Mem s s.now confirm = ok s'
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c)
      (.confirm s.now.val (readConfirm confirm) :: es) q'
  silent : (∀ e ∈ es, SilentAt c s.now.val e)
  solicit : RsFieldsUnchangedOrCleared s s'
  inv : StateInv c s' q'
  capacity : (ResolutionCapacity s → ResolutionCapacity s')

/-- Upper-layer reachability confirmation (`discovery.Link.confirm6`) refines `Step.confirm`
followed by silent internal steps, preserving `StateInv` and all 5 RS fields. -/
theorem confirm6_spec_with_capacity {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (confirm : fictionet_interface_packets.Confirm) :
    ∃ s' es q', Confirm6SpecWithCapacityPost c s q confirm s' es q' := by
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  obtain ⟨before, hbefore, hbef_eq⟩ := entry_eq_cache inv confirm.neighbor
  obtain ⟨before_f, hbefore_f, hbef_find⟩ := entry_spec s.nd confirm.neighbor
  rw [hbefore, ok.injEq] at hbefore_f; subst hbefore_f
  obtain ⟨after1, hnud, hafter1⟩ := nud_step_upperConfirm_spec before
  have hrfc := LinkStationSend.ok_of_spec (LinkNdHostRfc.nud_step_rfc before nd.Event.UpperConfirm)
  obtain ⟨r_rfc, hr_eq, hr_prop⟩ := hrfc
  rw [hnud, ok.injEq] at hr_eq; subst hr_eq
  have hread_en : (after1.map readEntry, readActions nd.NO_ACTIONS) =
      _root_.Link.Nd.Host.nudStep (q.nd.cache (ip6Of confirm.neighbor)) .upperConfirm := by
    have h1 : ∀ o : Option nd.Entry, o.map readEntry =
        o.map (fun en =>
          { reach := match en.reach with
              | nd.Reach.Incomplete => _root_.Link.Nd.Host.Reach.incomplete
              | nd.Reach.Reachable => _root_.Link.Nd.Host.Reach.reachable
              | nd.Reach.Stale => _root_.Link.Nd.Host.Reach.stale
              | nd.Reach.Delay => _root_.Link.Nd.Host.Reach.delay
              | nd.Reach.Probe => _root_.Link.Nd.Host.Reach.probe
            linkAddr := match en.reach with
              | nd.Reach.Incomplete => none
              | _ => some (Vector.ofFn fun i => _root_.Link.ofWire (en.link.val.getD i.val 0#u8))
            isRouter := match en.router with | nd.IsRouter.No => false | nd.IsRouter.Yes => true }) := by
      intro o; cases o with | none => rfl | some e => cases e.reach <;> cases e.router <;> rfl
    rw [← hbef_eq, h1 after1, h1 before]; exact hr_prop
  have ha_list : (ip6Of confirm.neighbor).toList = (readConfirm confirm).neighbor :=
    ip6Of_toList confirm.neighbor
  have hstep_cf : _root_.Link.Calls.Step c q (.confirm s.now.val (readConfirm confirm))
      (apply6QBase s q confirm.neighbor after1 nd.NO_ACTIONS discovery.Confirmed.Yes m true) := by
    refine ⟨by rw [inv.clock_eq], m, hm, Or.inl ⟨ip6Of confirm.neighbor, ha_list, ?_⟩⟩
    dsimp only [_root_.Link.Nd.Host.Confirm.event, apply6QBase, readConfirmed, _root_.Link.Calls.NdState.setObservedEntry]
    rw [state_at_self q s.now.val inv.clock_eq, ← hread_en]
    have hcap_none : (if nd.NO_ACTIONS.queued = .Unreachable then some 32 else none) = none := by
      simp [nd.NO_ACTIONS]
    rw [hcap_none]
    simp [nd.NO_ACTIONS, readActions, _root_.Link.Calls.NdState.act,
      _root_.Link.Calls.NdState.setEntry]
  cases hbef : before with
  | none =>
    subst hbef
    have ha1_none : after1 = none := by simpa using hafter1
    subst ha1_none
    cases hfind_none : s.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of confirm.neighbor)) with
    | some nb =>
      -- Confirmation clears the retained cooldown even though the entry is hidden.
      have hnb_mem : nb ∈ s.nd.cache.val := List.mem_of_find?_eq_some hfind_none
      have hnb_pred := List.find?_some hfind_none
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hnb_pred
      have hnb_addr : nb.address = confirm.neighbor := ip6Of_inj hnb_pred.2
      have haddr_nz : confirm.neighbor ≠ 0#u128 := hnb_addr ▸ hnb_pred.1
      have haddr_nm : confirm.neighbor.val / 2 ^ 120 ≠ 0xff :=
        hnb_addr ▸ inv.cache_nonmcast nb hnb_mem (hnb_addr ▸ haddr_nz)
      obtain ⟨s', es, q', happly, hs'_eq, post, hruns, hsil, hinv'⟩ :=
        apply6_spec inv confirm.neighbor none nd.NO_ACTIONS discovery.Confirmed.Yes m hm
          haddr_nz haddr_nm (fun _ h => by cases h)
          ⟨by simp [nd.NO_ACTIONS], by simp [nd.NO_ACTIONS]⟩
          (fun _ h => by cases h) (by simp [nd.NO_ACTIONS]) (fun _ h => by cases h) (by simp [nd.NO_ACTIONS])
          (fun _ h => by cases h) true (by simp)
      have hconfirm_exec : discovery.Link.confirm6 Mem s s.now confirm = ok s' := by
        unfold discovery.Link.confirm6
        rw [hbefore, Std.bind_ok, hnud, Std.bind_ok]; simp only [uncurry_apply_pair]; exact happly
      exact ⟨s', es, q', { run := hconfirm_exec,
                           runs := runs_append (runs_single_step hstep_cf) hruns,
                           silent := fun e he => (hsil e he).1,
                           solicit := ⟨by rw [hs'_eq], by rw [hs'_eq], by rw [hs'_eq], by rw [hs'_eq], Or.inl (by rw [hs'_eq])⟩,
                           inv := hinv',
                           capacity := confirm_apply_preserves_resolution_capacity hinv' (by rw [hs'_eq]) post
                               (fun _ found => by cases found) }⟩
    | none =>
      obtain ⟨pl, place_post⟩ := place_spec s.nd confirm.neighbor
      have hpl := place_post.run
      have hpl_le := place_post.idx_le
      have hpl_hz := place_post.zero_full
      have hpl_lt := place_post.found
      have hpl_ne := place_post.no_dup
      have hpl8 : nd.Nd.place Mem s.nd confirm.neighbor = ok 8#usize := by
        have hcf := cache_find_iff_place s.nd confirm.neighbor pl hpl_le hpl_hz hpl_lt hpl_ne
        rw [hfind_none] at hcf
        by_cases hlt : pl.val < 8
        · rw [ite_eq_left hlt] at hcf
          obtain ⟨_, nb, hnb_get, _⟩ := hpl_lt hlt
          rw [hnb_get] at hcf; cases hcf
        · have h8 : pl = 8#usize := UScalar.eq_of_val_eq (by have : (8#usize).val = 8 := rfl; omega)
          rwa [h8] at hpl
      have happly_id : discovery.Link.apply6 Mem s s.now confirm.neighbor none nd.NO_ACTIONS discovery.Confirmed.Yes = ok s := by
        unfold discovery.Link.apply6
        simp only [nd.NO_ACTIONS, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hpl8, cache_len_eq]
        rw [ite_eq_right_of_eq_false _ _ (by decide)]
      have hconfirm_exec : discovery.Link.confirm6 Mem s s.now confirm = ok s := by
        unfold discovery.Link.confirm6
        rw [hbefore, Std.bind_ok, hnud, Std.bind_ok]; simp only [uncurry_apply_pair]; exact happly_id
      have hq_none : q.nd.cache (ip6Of confirm.neighbor) = none := by simpa using hbef_eq.symm
      have hq_not_ns : ∀ p ∈ q.nd.owedNs, p.1 ≠ ip6Of confirm.neighbor := by
        intro p hp heq
        have hmem := inv.owedNs_perm.mem_iff.mp hp
        obtain ⟨nb, hnb, hfp⟩ := List.mem_filterMap.mp hmem
        by_cases hnz : (nb.address == 0#u128) = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hnz)] at hfp; cases hfp
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hnz)] at hfp
          have hnb_nz : nb.address ≠ 0#u128 := by simpa using hnz
          cases hwn : nb.want_ns <;> simp only [readSolicit, hwn, Option.map_none, Option.map_some] at hfp
          · cases hfp
          · cases hfp; dsimp only at heq; have hfn := List.find?_eq_none.mp hfind_none nb hnb; simp [hnb_nz, heq] at hfn
          · cases hfp; dsimp only at heq; have hfn := List.find?_eq_none.mp hfind_none nb hnb; simp [hnb_nz, heq] at hfn
      have hno : readActions nd.NO_ACTIONS = [] := by simp [readActions, nd.NO_ACTIONS]
      let hop := ip6Of confirm.neighbor
      have hqb_eq : apply6QBase s q confirm.neighbor none nd.NO_ACTIONS discovery.Confirmed.Yes m true =
          { q with nd := { q.nd with missedDeadline := m, failedUntil := fun a =>
              if a = hop then none else q.nd.failedUntil a } } := by
        dsimp only [apply6QBase]; rw [hno]
        dsimp only [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
        simp only [Option.map_none, Option.any_none, Bool.and_false, List.contains_nil, List.filter_nil, List.map_nil, List.append_nil, Bool.false_eq_true, ↓reduceIte]
        have hch : ¬ (q.nd.cache (ip6Of confirm.neighbor)).map (·.reach) ≠ none := by simp [hq_none]
        have hch_f : decide ((q.nd.cache (ip6Of confirm.neighbor)).map (·.reach) ≠ none) = false := decide_eq_false hch
        have hcf : (fun x => if x = ip6Of confirm.neighbor then none else q.nd.cache x) = q.nd.cache := by
          funext x; split_ifs with hx
          · subst hx; exact hq_none.symm
          · rfl
        have hns : q.nd.owedNs.filter (fun p => if p.1 = ip6Of confirm.neighbor then false else true) = q.nd.owedNs := by
          rw [List.filter_eq_self]; intro p hp; simp [hq_not_ns p hp]
        simp only [hch_f, Bool.or_false, Bool.false_eq_true, nd.NO_ACTIONS, ne_eq, not_true_eq_false, and_false, ↓reduceIte, hcf, hns, _root_.Link.Calls.pushOwedUp_nil, hop]
      have hinv_m : StateInv c s (apply6QBase s q confirm.neighbor none nd.NO_ACTIONS discovery.Confirmed.Yes m true) := by
        rw [hqb_eq]
        refine { inv.with_missedDeadline m (fun h => hm.mpr (Or.inl h)) with nd_cooldown := ?_ }
        refine NdCooldownInv.clearWithoutFailure (key := confirm.neighbor) inv.nd_cooldown ?_ ?_
        · intro row member valid same _
          have h := List.find?_eq_none.mp hfind_none row member
          have hvalid : (row.address != 0#u128) = true := bne_iff_ne.mpr valid
          have haddress : decide (ip6Of row.address = ip6Of confirm.neighbor) = true :=
            decide_eq_true (congrArg ip6Of same)
          simp only [hvalid, haddress, Bool.and_true, Bool.true_eq_false] at h
          exact (h True.intro).elim
        · intro addr
          by_cases same : addr = confirm.neighbor
          · subst addr; simp [hop]
          · have hip : ip6Of addr ≠ ip6Of confirm.neighbor := fun h => same (ip6Of_inj h)
            simp [hop, same, hip]
      exact ⟨s, [], _, { run := hconfirm_exec,
                         runs := runs_single_step hstep_cf,
                         silent := by simp,
                         solicit := rsFieldsUnchangedOrCleared_refl s,
                         inv := hinv_m,
                         capacity := id }⟩
  | some en =>
    subst hbef
    cases hfd : s.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of confirm.neighbor)) with
    | none => rw [hfd] at hbef_find; simp at hbef_find
    | some nb =>
      rw [hfd] at hbef_find
      have hnb_live : nb.failed = false := by
        cases h : nb.failed
        · rfl
        · simp [h] at hbef_find
      have hnb_en : nb.entry = en := by simpa [hnb_live] using hbef_find.symm
      have hnb_mem : nb ∈ s.nd.cache.val := List.mem_of_find?_eq_some hfd
      have hnb_pred := List.find?_some hfd
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hnb_pred
      have hnb_addr : nb.address = confirm.neighbor := ip6Of_inj hnb_pred.2
      have haddr_nz : confirm.neighbor ≠ 0#u128 := hnb_addr ▸ hnb_pred.1
      have haddr_nm : confirm.neighbor.val / 2 ^ 120 ≠ 0xff :=
        hnb_addr ▸ inv.cache_nonmcast nb hnb_mem (hnb_addr ▸ haddr_nz)
      have hnb_cf := inv.cache_fields nb hnb_mem (hnb_addr ▸ haddr_nz)
      have haddr_active : ∀ en', after1 = some en' →
          (en'.reach = .Incomplete ∨ en'.reach = .Delay ∨ en'.reach = .Probe) → confirm.neighbor ≠ 1#u128 := by
        intro en' ha' hrc
        rw [hafter1] at ha'; simp only [Option.map_some, Option.some.injEq] at ha'; subst ha'
        cases hrc0 : en.reach <;> simp [hrc0] at hrc
        rw [← hnb_addr]; exact hnb_cf.2.2.2.2.2.2.2.1 (Or.inl (hnb_en ▸ hrc0))
      have hinc_sol : ∀ en', after1 = some en' → (en'.reach = .Incomplete ∨ en'.reach = .Probe) →
          (∀ nb' ∈ s.nd.cache.val, nb'.address = confirm.neighbor →
            nb'.failed = true ∨ nb'.entry.reach ≠ en'.reach) →
          nd.NO_ACTIONS.solicit ≠ .Nothing := by
        intro en' ha' hrc hall
        rw [hafter1] at ha'; simp only [Option.map_some, Option.some.injEq] at ha'; subst ha'
        cases hrc0 : en.reach <;> simp [hrc0] at hrc
        exact absurd (by rw [hnb_en]; simp only [hrc0])
          ((hall nb hnb_mem hnb_addr).resolve_left (by simp [hnb_live]))
      have hactive_bound : ∀ en', after1 = some en' →
          (en'.reach = .Incomplete ∨ en'.reach = .Delay ∨ en'.reach = .Probe) →
          (∀ nb' ∈ s.nd.cache.val, nb'.address = confirm.neighbor →
            nb'.failed = true ∨ nb'.entry.reach = .Reachable ∨ nb'.entry.reach = .Stale) →
          activeCount s.nd.cache.val + 1 < 8 := by
        intro en' ha' hrc hall
        rw [hafter1] at ha'; simp only [Option.map_some, Option.some.injEq] at ha'; subst ha'
        cases hrc0 : en.reach <;> simp [hrc0] at hrc
        have hcontra := (hall nb hnb_mem hnb_addr).resolve_left (by simp [hnb_live])
        rw [hnb_en, hrc0] at hcontra; rcases hcontra with h | h <;> cases h
      obtain ⟨s', es, q', happly, hs'_eq, post, hruns, hsil, hinv'⟩ :=
        apply6_spec inv confirm.neighbor after1 nd.NO_ACTIONS discovery.Confirmed.Yes m hm
          haddr_nz haddr_nm haddr_active
          ⟨by simp [nd.NO_ACTIONS], by simp [nd.NO_ACTIONS]⟩
          hinc_sol (by simp [nd.NO_ACTIONS]) hactive_bound (by simp [nd.NO_ACTIONS])
          (fun _ _ hall => absurd hnb_addr (hall nb hnb_mem)) true (by simp)
      have hconfirm_exec : discovery.Link.confirm6 Mem s s.now confirm = ok s' := by
        unfold discovery.Link.confirm6
        rw [hbefore, Std.bind_ok, hnud, Std.bind_ok]; simp only [uncurry_apply_pair]; exact happly
      exact ⟨s', es, q', { run := hconfirm_exec,
                           runs := runs_append (runs_single_step hstep_cf) hruns,
                           silent := fun e he => (hsil e he).1,
                           solicit := ⟨by rw [hs'_eq], by rw [hs'_eq], by rw [hs'_eq], by rw [hs'_eq], Or.inl (by rw [hs'_eq])⟩,
                           inv := hinv',
                           capacity := confirm_apply_preserves_resolution_capacity hinv' (by rw [hs'_eq]) post (by
                               intro entry found incomplete
                               rw [hafter1] at found
                               simp only [Option.map_some, Option.some.injEq] at found
                               subst found
                               have earlier : en.reach = .Incomplete := by
                                 cases reach : en.reach <;> simp [reach] at incomplete ⊢
                               exact ⟨nb, hnb_mem, (pending_nd_fields nb).mpr
                                 ⟨hnb_pred.1, hnb_live, by rw [hnb_en, earlier]⟩, hnb_addr⟩) }⟩

/-- What `confirm6_spec` gives about `s'`, `es`, `q'`. -/
structure Confirm6SpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (confirm : fictionet_interface_packets.Confirm) (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.confirm6 Mem s s.now confirm = ok s'
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c)
      (.confirm s.now.val (readConfirm confirm) :: es) q'
  silent : (∀ e ∈ es, SilentAt c s.now.val e)
  solicit : RsFieldsUnchangedOrCleared s s'
  inv : StateInv c s' q'

theorem confirm6_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (confirm : fictionet_interface_packets.Confirm) :
    ∃ s' es q', Confirm6SpecPost c s q confirm s' es q' := by
  obtain ⟨s', es, q', confirm6_spec_with_capacity_post⟩ := confirm6_spec_with_capacity inv confirm
  have run := confirm6_spec_with_capacity_post.run
  have steps := confirm6_spec_with_capacity_post.runs
  have silent := confirm6_spec_with_capacity_post.silent
  have solicit := confirm6_spec_with_capacity_post.solicit
  have valid := confirm6_spec_with_capacity_post.inv
  exact ⟨s', es, q', { run := run,
                       runs := steps,
                       silent := silent,
                       solicit := solicit,
                       inv := valid }⟩

/-- What `neighbour_timer_aged_spec` gives about `s'`, `es`, `q'`, `nb'`. -/
structure NeighbourTimerAgedSpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (place : Usize) (n : nd.Neighbour6) (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) (nb' : fictionet_layer_link.nd.Neighbour6) : Prop where
  run : discovery.Link.neighbour_timer Mem s s.now n = ok s'
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  silent : (∀ e ∈ es, SilentAt c s.now.val e)
  shapes : (∀ e ∈ es, (∃ t a, e = .nud t a .reachableTimeout) ∨ (∃ t a, e = .collect t a) ∨
      (∃ t a act, e = .nsUnsendable t a act))
  frame : s' = { s with
      nd := { s.nd with
        cache := s'.nd.cache, routers := s'.nd.routers, dests := s'.nd.dests,
        generation := s'.nd.generation, ns_unheld := s'.nd.ns_unheld }
      owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len
      owed_up := s'.owed_up, owed_up_len := s'.owed_up_len
      due := s'.due }
  due_le : s'.due.val ≤ s.due.val
  cache_set : s'.nd.cache.val = s.nd.cache.val.set place.val nb'
  address_eq : nb'.address = n.address
  entry_stale : nb'.entry = { n.entry with reach := .Stale }
  inv : StateInv c s' q'

/-- RFC 4861 7.3.3: the timer of a `Reachable` entry whose ReachableTime has run out moves it to
`Stale`. `neighbour_timer` does it in place: the slot `place` of the new cache holds the `Stale`
entry, the log is the `.nud … .reachableTimeout` event and what `apply6` adds to it. -/
theorem neighbour_timer_aged_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (place : Usize) (hpl : place.val < 8) (n : nd.Neighbour6)
    (hn : s.nd.cache.val[place.val]? = some n) (hnz : n.address ≠ 0#u128)
    (hrc : n.entry.reach = .Reachable) (hel : n.since.val + s.nd.reachable_ms.val ≤ s.now.val) :
    ∃ s' es q' nb', NeighbourTimerAgedSpecPost c s q place n s' es q' nb' := by
  have hn_mem : n ∈ s.nd.cache.val := List.mem_of_getElem? hn
  have hlive : n.failed = false := live_of_not_incomplete inv hn_mem hnz (by rw [hrc]; decide)
  have hn_cf := inv.cache_fields n hn_mem hnz
  have hn_nm := inv.cache_nonmcast n hn_mem hnz
  have hq_cache_n := neighbour_cache_read inv place hpl n hn hnz hlive
  have hel_t : elapsed s.now n.since s.nd.reachable_ms = ok true := by
    rw [elapsed_spec, decide_eq_true hel]
  let after1 : Option nd.Entry := some { n.entry with reach := .Stale }
  have hnud : nd.nud_step (some n.entry) nd.Event.ReachableTimeout = ok (after1, nd.NO_ACTIONS) := by
    dsimp only [after1]
    cases hne : n.entry with
    | mk rc lk rt =>
      rw [hne] at hrc; dsimp only at hrc; subst hrc
      unfold nd.nud_step nd.in_state; simp [nd.NO_ACTIONS, Std.bind_ok]
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  have hstep_nud : _root_.Link.Calls.Step c q (.nud s.now.val (ip6Of n.address) .reachableTimeout)
      (apply6QBase s q n.address after1 nd.NO_ACTIONS discovery.Confirmed.No m) := by
    refine LinkStep.nud_iff.mpr ⟨m, { clock_le := by rw [inv.clock_eq], kind := Or.inl rfl, timer := ?_, missed := hm, next := ?_ }⟩
    · dsimp only [_root_.Link.Nd.Host.TimerAfter]; rw [inv.vars_eq, ← hn_cf.1 hlive]; exact hel
    · dsimp only [apply6QBase, readConfirmed, _root_.Link.Calls.NdState.applyNud]
      rw [state_at_self q s.now.val inv.clock_eq, hq_cache_n]
      have hnud_r : _root_.Link.Nd.Host.nudStep (some (readEntry n.entry)) .reachableTimeout =
          (after1.map readEntry, readActions nd.NO_ACTIONS) := by
        dsimp only [after1]
        cases hne : n.entry with
        | mk rc lk rt =>
          rw [hne] at hrc; dsimp only at hrc; subst hrc
          simp [readEntry, readReach, readActions, nd.NO_ACTIONS, _root_.Link.Nd.Host.nudStep]
      rw [hnud_r]; simp only [Bool.false_and, nd.NO_ACTIONS, ne_eq, not_true_eq_false, and_false, ↓reduceIte,
        _root_.Link.Calls.NdState.act, readActions, _root_.Link.Calls.pushOwedUp,
        List.contains_nil, List.append_nil]
      simp [inv.maxOwedUp_eq]
  obtain ⟨s', es, q', happly, hs'_eq, hpost, hruns, hsil, hinv'⟩ :=
    apply6_spec inv n.address after1 nd.NO_ACTIONS discovery.Confirmed.No m hm
      hnz hn_nm
      (fun en' ha' h => by simp [after1] at ha'; subst ha'; rcases h with h | h | h <;> cases h)
      ⟨by simp [nd.NO_ACTIONS], by simp [nd.NO_ACTIONS]⟩
      (fun en' ha' h _ => by simp [after1] at ha'; subst ha'; rcases h with h | h <;> cases h)
      (by simp [nd.NO_ACTIONS])
      (fun en' ha' h _ => by simp [after1] at ha'; subst ha'; rcases h with h | h | h <;> cases h)
      (by simp [nd.NO_ACTIONS])
      (fun _ _ hall => absurd rfl (hall n hn_mem)) false
      (fun _ => cacheRow_failure_due inv hn hnz (by simp [hlive]))
  have hnt_exec : discovery.Link.neighbour_timer Mem s s.now n = ok s' := by
    unfold discovery.Link.neighbour_timer
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hlive])), hrc, hel_t, Std.bind_ok]; simp only [↓reduceIte, hnud, Std.bind_ok, uncurry_apply_pair]
    exact happly
  obtain ⟨k, hk8, nb', hcache, haddr, hentry, hother⟩ := hpost.target_cache_set _ rfl
  have hkp : k = place.val := by
    by_contra hne
    exact hother place.val hpl (Ne.symm hne) n hn rfl
  subst hkp
  exact ⟨s', .nud s.now.val (ip6Of n.address) .reachableTimeout :: es, q', nb', { run := hnt_exec,
                                                                                  runs := runs_append (runs_single_step hstep_nud) hruns,
                                                                                  silent := fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩) (fun h => (hsil e h).1),
                                                                                  shapes := fun e he => (List.mem_cons.mp he).elim (fun h => Or.inl ⟨_, _, h⟩)
                                                                                      (fun h => ((hsil e h).2).elim (fun ⟨a, ha⟩ => Or.inr (Or.inl ⟨_, a, ha⟩))
                                                                                        (fun ⟨⟨act, ha⟩, _⟩ => Or.inr (Or.inr ⟨_, _, act, ha⟩))),
                                                                                  frame := hs'_eq,
                                                                                  due_le := hpost.due_le,
                                                                                  cache_set := hcache,
                                                                                  address_eq := haddr,
                                                                                  entry_stale := hentry,
                                                                                  inv := hinv' }⟩

end LinkLayerNdCore
