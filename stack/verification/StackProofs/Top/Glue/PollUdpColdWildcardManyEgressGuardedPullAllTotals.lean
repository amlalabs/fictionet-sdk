import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressGuardedPullAllTrace
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullRunFacts

/-! # What a run of pulls did with the histories, the wildcards and their lookups -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "At'" => ColdWildcardPullAt UM U P Rows Addr
local notation "Read'" => ColdWildcardPullRead UM U P Rows Addr

/-- The run from `a` to `b` by `reads`. -/
structure ColdWildcardPullAllTotals (a b : At') (reads : List Read') : Prop where
  ordinary : ∃ added, b.table.l = a.table.l ++ added
  pulls : b.table.h =
    a.table.h ++ reads.flatMap fun r => r.source.ordinaryItems r.answer
  wildcards : b.table.wcLog =
    a.table.wcLog ++ reads.flatMap (·.logItems)
  log : b.log = a.log ++ reads.flatMap (·.lookupItems)
  answers : ∀ r ∈ reads, r.source.Answers r.answer
  /-- Each wildcard left its queue in one read or is still tracked. Equal sends
  count as often as they were queued. -/
  kept : (a.table.tracked.map (·.occ)).Perm
    (reads.flatMap (·.leaves) ++ b.table.tracked.map (·.occ))
  order : (b.table.tracked.map (·.occ)).Sublist (a.table.tracked.map (·.occ))
  /-- The refusal owed at the start and each wildcard whose lookup had failed are
  reported in order, once each. A refusal not reported yet is still owed. -/
  owed : (reads.filterMap fun r => match r.source with | .unsent occ why => some (occ, why) | _ => none) ++
      b.table.refusal.toList =
    a.table.refusal.toList ++ reads.flatMap fun r => r.refilled.toList.map fun w => (w.1, .AddressUnreachable6)
  /-- A row keeps its lookup, token included, unless the lookup had failed or the
  wildcard that waited no longer fits. -/
  lookups : ∀ i, b.lookups i = a.lookups i ∨ (b.lookups i = .none ∧
    ∃ t ∈ a.table.tracked, t.occ.slot = i ∧ t.pos = 0 ∧ ∃ r ∈ reads,
      r.source = .queued t.occ ∨ ∃ hop, a.lookups i = .failed hop ∧ r.refilled = some (t.occ, hop))
  /-- The wildcard first on a row that still has a lookup is the one that was. -/
  heads : ColdWildcardHeadsKept a.table.tracked b.table.tracked b.lookups

/-- The history, log and answer of a report handed up from the slot. -/
private theorem owed_taken_adds {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u : Udp UM U P Rows Addr}
    {l l₁ : List RetainedUdpEvent} {h h₁ : List UdpPullHistoryItem} {q q₁ : RunWithConfig}
    {wcLog wcLog₁ : List ColdWildcardEvent} {why : Nr}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (taken : ColdWildcardOwedTaken c₀ facts₀ n u l h q wcLog why
      (.Up (.IpResult (some u.send_error_at) (.Refused why))) refusal l₁ h₁ q₁ wcLog₁) :
    (∃ added, l₁ = l ++ added) ∧
      h₁ = h ++ (ColdWildcardPullSource.ofOwed refusal).ordinaryItems
        (.Up (.IpResult (some u.send_error_at) (.Refused why))) ∧
      wcLog₁ = wcLog ++ (ColdWildcardPullSource.ofOwed refusal).logItems ∧
      (ColdWildcardPullSource.ofOwed refusal).Answers (.Up (.IpResult (some u.send_error_at) (.Refused why))) ∧
      (ColdWildcardPullSource.ofOwed refusal).leaves = none ∧
      (match ColdWildcardPullSource.ofOwed refusal with
        | .unsent occ why => some (occ, why) | _ => none) = refusal := by
  cases taken with
  | wildcard occ slot => exact ⟨⟨[], by simp⟩, by simp [ColdWildcardPullSource.ofOwed, ColdWildcardPullSource.ordinaryItems],
      rfl, by rw [slot]; rfl, rfl, rfl⟩
  | ordinary => exact ⟨⟨_, rfl⟩, rfl, by simp [ColdWildcardPullSource.ofOwed, ColdWildcardPullSource.logItems],
      ⟨_, rfl⟩, rfl, rfl⟩

private theorem behindHead_occs (i : Usize) (tracked : List ColdWildcardTracked) :
    (tracked.map (·.behindHead i)).map (·.occ) = tracked.map (·.occ) := by
  rw [List.map_map]; exact List.map_congr_left fun t _ => ColdWildcardTracked.behindHead_slot i t

/-- A wildcard behind the one that left row `i` is not first on it. -/
theorem ColdWildcardHeadsKept.behind {tracked : List ColdWildcardTracked} {lookups : ColdWildcardLookups}
    {i : Usize} (idle : ∀ t ∈ tracked, t.occ.slot = i → 0 < t.pos) :
    ColdWildcardHeadsKept tracked (tracked.map (·.behindHead i)) lookups := by
  intro j _ t ht _ pos
  refine ⟨_, List.mem_map_of_mem ht, ColdWildcardTracked.behindHead_slot i t, ?_⟩
  unfold ColdWildcardTracked.behindHead
  rw [ite_eq_right fun h => by have := idle t ht h; omega]
  exact pos

/-- One read. -/
theorem ColdWildcardPullReadMove.totals {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg}
    {facts₀ : Udp.Host.Facts} {n : Usize} {a b : At'} {read : Read'}
    (move : ColdWildcardPullReadMove mem c₀ facts₀ n a read b) : ColdWildcardPullAllTotals a b [read] := by
  cases move with
  | @free p b lookups source free noRefusal move after =>
    have one := move.totals noRefusal
    have left := one.wildcards
    have owed := one.owed
    simp only [List.filterMap_cons, List.filterMap_nil, noRefusal, Option.toList_none, ite_self] at owed
    exact { ordinary := one.events, pulls := by simpa using one.history
            wildcards := by simpa [ColdWildcardPullRead.logItems] using one.log
            log := by simp [ColdWildcardPullRead.lookupItems], answers := by simpa using one.answers
            kept := by cases source <;> simpa [ColdWildcardPullRead.leaves, ColdWildcardPullSource.leaves] using left
            order := one.order
            owed := by
              cases source with
              | unsent => cases owed
              | _ => simp [after, noRefusal]
            lookups := fun i => by
              cases move with
              | quiet | ordinaryRefused => exact .inl rfl
              | wildcardRefused u' t before after answer split head =>
                by_cases eq : i = t.occ.slot
                · exact .inr ⟨by rw [eq]; exact ColdWildcardLookups.set_same .., t,
                    by rw [split]; exact List.mem_append_right _ List.mem_cons_self, eq.symm, head, _,
                    List.mem_singleton.mpr rfl, .inl rfl⟩
                · exact .inl (ColdWildcardLookups.set_other _ eq)
            heads := move.keeps.heads }
  | reported u' why l₁ h₁ q₁ wcLog₁ owed taken =>
    obtain ⟨ordinary, pulls, log, answers, stays, first⟩ := owed_taken_adds taken
    exact { ordinary, pulls := by simpa using pulls
            wildcards := by simpa [ColdWildcardPullRead.logItems] using log
            log := by simp [ColdWildcardPullRead.lookupItems], answers := by simpa using answers
            kept := by simp [ColdWildcardPullRead.leaves, stays], order := .refl _
            owed := by simp only [List.filterMap_cons, List.filterMap_nil, first]; cases a.table.refusal <;> simp
            lookups := fun _ => .inl rfl, heads := fun _ _ t ht _ pos => ⟨t, ht, rfl, pos⟩ }
  | reportedWildcard u' why l₁ h₁ q₁ wcLog₁ before after occ phase hop owed taken split was =>
    obtain ⟨ordinary, pulls, log, answers, stays, first⟩ := owed_taken_adds taken
    have heads := ColdWildcardHeadsKept.left (before := before) (after := after) (occ := occ) (phase := phase)
      a.lookups id fun _ => ⟨rfl, rfl⟩
    rw [← split] at heads
    exact { ordinary, pulls := by simpa using pulls
            wildcards := by simp [ColdWildcardPullRead.logItems, log]
            log := by simp [ColdWildcardPullRead.lookupItems], answers := by simpa using answers
            kept := by
              simp only [behindHead_occs]
              simp only [split, ColdWildcardPullRead.leaves, stays, Option.toList_some, Option.toList_none,
                List.map_cons, List.map_nil, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                List.map_append, List.singleton_append]
              exact List.perm_middle
            order := by
              simp only [behindHead_occs]
              simp only [split, List.map_append, List.map_cons]
              exact List.Sublist.append_left (List.sublist_cons_self _ _) _
            owed := by simp only [List.filterMap_cons, List.filterMap_nil, first]; cases a.table.refusal <;> simp
            lookups := fun i => by
              by_cases eq : i = occ.slot
              · exact .inr ⟨by rw [eq]; exact ColdWildcardLookups.set_same .., ⟨occ, 0, phase⟩,
                  by rw [split]; exact List.mem_append_right _ List.mem_cons_self, eq.symm, rfl, _,
                  List.mem_singleton.mpr rfl, .inr ⟨hop, by rw [eq]; exact was, rfl⟩⟩
              · exact .inl (ColdWildcardLookups.set_other _ eq)
            heads }
  | reportedOrdinary u' why l₁ h₁ q₁ wcLog₁ i packet token earlier later owed taken inside first_ untracked =>
    obtain ⟨⟨el, ordinary⟩, pulls, log, answers, stays, first⟩ := owed_taken_adds taken
    exact { ordinary := ⟨el ++ [coldWildcardRefillEvent], by simp [ordinary]⟩, pulls := by simpa using pulls
            wildcards := by simpa [ColdWildcardPullRead.logItems] using log
            log := by simp [ColdWildcardPullRead.lookupItems], answers := by simpa using answers
            kept := by simp only [behindHead_occs]; simp [ColdWildcardPullRead.leaves, stays]
            order := by simp only [behindHead_occs]; exact .refl _
            owed := by simp only [List.filterMap_cons, List.filterMap_nil, first]; cases a.table.refusal <;> simp
            lookups := fun _ => .inl rfl
            heads := .behind fun t ht slot => Nat.pos_of_ne_zero fun pos => by
              rw [coldWildcardAt_iff.mpr ⟨t, ht, slot, pos⟩] at untracked; cases untracked }

/-- Two wildcards first on the same row are one. -/
theorem coldWildcard_first_unique {tracked : List ColdWildcardTracked}
    (ordered : tracked.Pairwise fun a b => a.occ.slot = b.occ.slot → a.pos < b.pos)
    {t t' : ColdWildcardTracked} (ht : t ∈ tracked) (ht' : t' ∈ tracked) (slot : t.occ.slot = t'.occ.slot)
    (pos : t.pos = 0) (pos' : t'.pos = 0) : t = t' := by
  induction ordered with
  | nil => cases ht
  | cons first _ ih =>
    rcases List.mem_cons.mp ht with rfl | h <;> rcases List.mem_cons.mp ht' with rfl | h'
    · rfl
    · have := first _ h' slot; omega
    · have := first _ h slot.symm; omega
    · exact ih h h'

theorem ColdWildcardPullAllTrace.totals {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg}
    {facts₀ : Udp.Host.Facts} {n : Usize} {now : U64} {a b : At'} {reads : List Read'}
    (start : a.Table mem c₀ facts₀ n)
    (trace : ColdWildcardPullAllTrace mem c₀ facts₀ n now a reads b) :
    ColdWildcardPullAllTotals a b reads := by
  induction trace with
  | done a =>
    exact { ordinary := ⟨[], by simp⟩, pulls := by simp, wildcards := by simp, log := by simp, answers := by simp
            kept := by simp, order := .refl _, owed := by simp, lookups := fun _ => .inl rfl
            heads := fun _ _ t ht _ pos => ⟨t, ht, rfl, pos⟩ }
  | @step a mid b read rest run reached move state tail ih =>
    have one := move.totals
    have later := ih state
    obtain ⟨el, ordinary⟩ := one.ordinary
    obtain ⟨el', ordinary'⟩ := later.ordinary
    -- A row with a lookup at the end had it all along.
    have still : ∀ i, b.lookups i ≠ .none → mid.lookups i ≠ .none := fun i some_ none_ =>
      (later.lookups i).elim (fun h => some_ (h.trans none_)) fun h => some_ h.1
    exact
      { ordinary := ⟨el ++ el', by rw [ordinary', ordinary, List.append_assoc]⟩
        pulls := by rw [later.pulls, one.pulls]; simp
        wildcards := by rw [later.wildcards, one.wildcards]; simp
        log := by rw [later.log, one.log]; simp
        answers := fun r hr => (List.mem_cons.mp hr).elim
          (fun h => one.answers r (by rw [h]; exact List.mem_singleton_self _)) (later.answers r)
        kept := by
          refine one.kept.trans ?_
          rw [← List.singleton_append (l := rest), List.flatMap_append, List.append_assoc]
          exact later.kept.append_left _
        order := later.order.trans one.order
        owed := by
          rw [← List.singleton_append (l := rest), List.filterMap_append, List.flatMap_append, List.append_assoc,
            later.owed, ← List.append_assoc, one.owed, List.append_assoc]
        lookups := fun i => by
          rcases one.lookups i with stays | ⟨gone, t, ht, slot, pos, r, hr, why⟩
          · rcases later.lookups i with stays' | ⟨gone', t', ht', slot', pos', r, hr, why⟩
            · exact .inl (stays'.trans stays)
            · by_cases idle : a.lookups i = .none
              · exact .inl (gone'.trans idle.symm)
              · obtain ⟨t, ht, slot, pos, _⟩ := start.state.body.lookupHead i idle
                obtain ⟨t'', ht'', occ, pos''⟩ := one.heads i (by rw [stays]; exact idle) t ht slot pos
                obtain rfl := coldWildcard_first_unique state.state.body.ordered ht'' ht'
                  (by rw [occ, slot, slot']) pos'' pos'
                rw [occ, stays] at why
                exact .inr ⟨gone', t, ht, slot, pos, r, List.mem_cons_of_mem _ hr, why⟩
          · have none_ : b.lookups i = .none := by
              by_contra some_; exact still i some_ gone
            exact .inr ⟨none_, t, ht, slot, pos, r, by rw [List.mem_singleton.mp hr]; exact List.mem_cons_self, why⟩
        heads := fun i some_ t ht slot pos => by
          obtain ⟨t', ht', occ, pos'⟩ := one.heads i (still i some_) t ht slot pos
          obtain ⟨t'', ht'', occ', pos''⟩ := later.heads i some_ t' ht' (by rw [occ]; exact slot) pos'
          exact ⟨t'', ht'', occ'.trans occ, pos''⟩ }

#print axioms ColdWildcardPullReadMove.totals
#print axioms ColdWildcardPullAllTrace.totals

end StackGlue.Poll
