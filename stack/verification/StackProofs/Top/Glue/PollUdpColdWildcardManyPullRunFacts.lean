import StackProofs.Top.Glue.PollUdpColdWildcardManyPullRunTrace

/-! # What a run of `Udp.pull` adds up to

Read off the trace: the ordinary history and the wildcard log gain exactly the
answers of their own sends, in order, and every tracked wildcard either is still
queued or gave one refusal. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}

/-- What the answers `obs` of a run from `a` to `b` add up to. -/
structure ColdWildcardManyPullTotals (a b : ColdWildcardManyAt UM U P Rows Addr)
    (obs : List (layer.Pulled Ab × ColdWildcardPullSource)) : Prop where
  /-- The run goes on from `a.l`. -/
  events : ∃ el, b.l = a.l ++ el
  history : b.h = a.h ++ obs.flatMap fun o => o.2.ordinaryItems o.1
  log : b.wcLog = a.wcLog ++ obs.flatMap fun o => o.2.logItems
  answers : ∀ o ∈ obs, o.2.Answers o.1
  /-- Equal sends count as often as they were queued. -/
  wildcards : (a.tracked.map (·.occ)).Perm
    (obs.filterMap (fun o => o.2.leaves) ++ b.tracked.map (·.occ))
  /-- The wildcards still queued keep their order. -/
  order : (b.tracked.map (·.occ)).Sublist (a.tracked.map (·.occ))
  /-- The refusal owed at the start is reported by the first pull, once. -/
  owed : obs.filterMap (fun o => match o.2 with | .unsent occ why => some (occ, why) | _ => none) =
    if obs = [] then [] else a.refusal.toList

/-- A wildcard refusal is owed only before the first pull. -/
theorem ColdWildcardManyPullMove.refusal_none {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg}
    {facts₀ : Udp.Host.Facts} {n : Usize} {now : U64} {a b : ColdWildcardManyAt UM U P Rows Addr}
    {p : layer.Pulled Ab} {source : ColdWildcardPullSource}
    (move : ColdWildcardManyPullMove mem c₀ facts₀ n now a p b source) : b.refusal = none := by
  cases move <;> first | rfl | assumption

/-- The history, log and answer of a report handed up from the slot. -/
private theorem ColdWildcardOwedTaken.adds {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {u : Udp UM U P Rows Addr} {l l₁ : List RetainedUdpEvent} {h h₁ : List UdpPullHistoryItem}
    {q q₁ : RunWithConfig} {wcLog wcLog₁ : List ColdWildcardEvent} {why : Nr} {p : layer.Pulled Ab}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (answer : p = .Up (.IpResult (some u.send_error_at) (.Refused why)))
    (taken : ColdWildcardOwedTaken c₀ facts₀ n u l h q wcLog why p refusal l₁ h₁ q₁ wcLog₁) :
    (∃ el, l₁ = l ++ el) ∧ h₁ = h ++ (ColdWildcardPullSource.ofOwed refusal).ordinaryItems p ∧
      wcLog₁ = wcLog ++ (ColdWildcardPullSource.ofOwed refusal).logItems ∧
      (ColdWildcardPullSource.ofOwed refusal).Answers p := by
  cases taken with
  | wildcard occ slot => exact ⟨⟨[], by simp⟩, by simp [ColdWildcardPullSource.ofOwed, ColdWildcardPullSource.ordinaryItems],
      rfl, by rw [answer, slot]; rfl⟩
  | ordinary => exact ⟨⟨_, rfl⟩, rfl, by simp [ColdWildcardPullSource.ofOwed, ColdWildcardPullSource.logItems], ⟨_, answer⟩⟩

private theorem ofOwed_parts
    (refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)) :
    (ColdWildcardPullSource.ofOwed refusal).leaves = none ∧
    (match ColdWildcardPullSource.ofOwed refusal with
      | .unsent occ why => some (occ, why) | _ => none) = refusal := by
  cases refusal <;> exact ⟨rfl, rfl⟩

@[simp] theorem ColdWildcardTracked.settled_occ (t : ColdWildcardTracked) : t.settled.occ = t.occ := rfl

@[simp] theorem ColdWildcardTracked.afterHead_occ (c : Cfg) (i : Usize) (t : ColdWildcardTracked) :
    (t.afterHead c i).occ = t.occ := by
  unfold ColdWildcardTracked.afterHead; split <;> rfl

private theorem movedUp_occ (i : Usize) (tracked : List ColdWildcardTracked) :
    (tracked.map fun t => if t.occ.slot = i then { t with pos := t.pos - 1 } else t).map (·.occ) =
      tracked.map (·.occ) := by
  rw [List.map_map]; exact List.map_congr_left fun t _ => by simp only [Function.comp]; split <;> rfl

/-- One pull. -/
theorem ColdWildcardManyPullMove.totals {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg}
    {facts₀ : Udp.Host.Facts} {n : Usize} {now : U64} {a b : ColdWildcardManyAt UM U P Rows Addr}
    {p : layer.Pulled Ab} {source : ColdWildcardPullSource}
    (move : ColdWildcardManyPullMove mem c₀ facts₀ n now a p b source) :
    ColdWildcardManyPullTotals a b [(p, source)] := by
  cases move with
  | quiet u' free noRefusal answer =>
    exact { events := ⟨[], by simp⟩, history := by simp [ColdWildcardPullSource.ordinaryItems]
            log := by simp [ColdWildcardPullSource.logItems], answers := by simpa [ColdWildcardPullSource.Answers] using answer
            wildcards := by simp [ColdWildcardPullSource.leaves, Function.comp_def]
            order := by simp [Function.comp_def], owed := by simp [noRefusal] }
  | ordinaryRefused u' s1 i earlier later packet why q' free noRefusal answer =>
    exact { events := ⟨_, rfl⟩, history := by simp [ColdWildcardPullSource.ordinaryItems]
            log := by simp [ColdWildcardPullSource.logItems]
            answers := by
              simp only [List.mem_singleton, forall_eq, ColdWildcardPullSource.Answers]
              obtain ⟨_, _, ⟨h, _⟩ | ⟨h, _⟩⟩ := answer <;> exact ⟨_, h⟩
            wildcards := by simp [ColdWildcardPullSource.leaves, Function.comp_def]
            order := by simp [Function.comp_def], owed := by simp [noRefusal] }
  | wildcardRefused u' s1 t before after free noRefusal answer select split =>
    exact { events := ⟨[], by simp⟩, history := by simp [ColdWildcardPullSource.ordinaryItems]
            log := by simp [ColdWildcardPullSource.logItems], answers := by simpa [ColdWildcardPullSource.Answers] using answer
            wildcards := by
              simp only [split, ColdWildcardPullSource.leaves, List.map_append, List.map_cons, List.map_map,
                Function.comp_def, ColdWildcardTracked.afterHead_occ, ColdWildcardTracked.settled_occ,
                List.filterMap_cons, List.filterMap_nil, List.singleton_append]
              exact List.perm_middle
            order := by
              simp only [split, List.map_append, List.map_cons, List.map_map, Function.comp_def,
                ColdWildcardTracked.afterHead_occ, ColdWildcardTracked.settled_occ]
              exact List.Sublist.append_left (List.sublist_cons_self _ _) _
            owed := by simp [noRefusal] }
  | reported u' why l₁ h₁ q₁ wcLog₁ owed answer taken =>
    obtain ⟨events, history, log, answers⟩ := taken.adds answer
    obtain ⟨stays, first⟩ := ofOwed_parts a.refusal
    exact { events, history := by simpa using history, log := by simpa using log
            answers := by simpa using answers, wildcards := by simp [stays], order := .refl _
            owed := by simp only [List.filterMap_cons, List.filterMap_nil, first]; cases a.refusal <;> rfl }
  | reportedRefilled u' why l₁ h₁ q₁ wcLog₁ d packet token earlier later owed answer taken =>
    obtain ⟨⟨el, events⟩, history, log, answers⟩ := taken.adds answer
    obtain ⟨stays, first⟩ := ofOwed_parts a.refusal
    exact { events := ⟨el ++ [coldWildcardRefillEvent], by simp [events]⟩
            history := by simpa using history, log := by simpa using log
            answers := by simpa using answers
            wildcards := by simp only [movedUp_occ]; simp [stays]
            order := by simp only [movedUp_occ]; exact .refl _
            owed := by simp only [List.filterMap_cons, List.filterMap_nil, first]; cases a.refusal <;> rfl }

theorem ColdWildcardManyPullTrace.totals {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg}
    {facts₀ : Udp.Host.Facts} {n : Usize} {now : U64} {a b : ColdWildcardManyAt UM U P Rows Addr}
    {obs : List (layer.Pulled Ab × ColdWildcardPullSource)}
    (trace : ColdWildcardManyPullTrace mem c₀ facts₀ n now a b obs) :
    ColdWildcardManyPullTotals a b obs := by
  induction trace with
  | done a => exact { events := ⟨[], by simp⟩, history := by simp, log := by simp, answers := by simp,
                      wildcards := by simp, order := .refl _, owed := rfl }
  | @step a mid b p source rest run move state tail ih =>
    have one := move.totals
    obtain ⟨el, events⟩ := one.events
    obtain ⟨el', events'⟩ := ih.events
    have history := one.history
    have log := one.log
    have wildcards := one.wildcards
    have owed := one.owed
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at history log
    have later := ih.owed
    rw [move.refusal_none] at later
    exact { events := ⟨el ++ el', by rw [events', events, List.append_assoc]⟩
            history := by rw [ih.history, history, List.flatMap_cons, List.append_assoc]
            log := by rw [ih.log, log, List.flatMap_cons, List.append_assoc]
            answers := fun o ho => (List.mem_cons.mp ho).elim
              (fun h => one.answers o (by rw [h]; exact List.mem_singleton_self _)) (ih.answers o)
            wildcards := by
              refine wildcards.trans ?_
              rw [← List.singleton_append (l := rest), List.filterMap_append, List.append_assoc]
              exact ih.wildcards.append_left _
            order := ih.order.trans one.order
            owed := by
              rw [← List.singleton_append (l := rest), List.filterMap_append, owed, later]
              simp }

#print axioms ColdWildcardManyPullMove.totals
#print axioms ColdWildcardManyPullTrace.totals

end StackGlue.Poll
