import FictionetLayerIp
import IpLayer.Top.Multicast.Due

/-! # The reports of groups the host still has to send, and the places they need

A family has places for the reports of sixteen groups, joined or left, and a group has one report at most: the
thirty-two places are enough. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip FictionetSpec.Ip IpLayerTop

set_option autoImplicit false

namespace IpLayerReports

theorem dueOf_length {r : reports.GroupReports} (fits : r.len.val ≤ 32) : (dueOf r).length = r.len.val := by
  simp [dueOf, firstCalls, fits]

/-- Of one family, the groups joined and the groups left whose report is due, of a host that is in the groups `groups`. -/
structure FamilyHeld {α : Type} (joining leaving groups : List α) : Prop where
  once : joining.Nodup
  joined : joining ⊆ groups
  room : groups.length + leaving.length ≤ 16

private theorem filter_shorter {α : Type} [DecidableEq α] {l : List α} {group : α} (held : group ∈ l) :
    (l.filter (· ≠ group)).length < l.length :=
  List.length_filter_lt_length_iff_exists.mpr ⟨group, held, by simp⟩

/-- The report of a join goes last, and the one still due about the group goes away. -/
theorem FamilyHeld.join {α : Type} [DecidableEq α] {reportable : Prop} {group : α} {joining leaving old new : List α}
    (held : FamilyHeld joining leaving old) (join : GroupJoin reportable group 8 leaving old true new) :
    FamilyHeld (joining.filter (· ≠ group) ++ [group]) (leaving.filter (· ≠ group)) new := by
  have once : (joining.filter (· ≠ group) ++ [group]).Nodup :=
    (held.once.filter _).append (List.nodup_singleton _) (by simp [List.Disjoint])
  have fewer := List.length_filter_le (· ≠ group) leaving
  have room := held.room
  have joined := held.joined
  cases join with
  | already yes inside => exact ⟨once, by grind, by omega⟩
  | added yes absent space place =>
    refine ⟨once, by grind, ?_⟩
    rw [List.length_append, List.length_singleton]
    rcases place with left | place
    · have := filter_shorter left; omega
    · omega

/-- The report of a leave goes last, and the one still due about the group goes away. -/
theorem FamilyHeld.leave {α : Type} [DecidableEq α] {reportable : Prop} {group : α} {joining leaving old new : List α}
    (held : FamilyHeld joining leaving old) (leave : GroupLeave reportable group old true new) :
    FamilyHeld (joining.filter (· ≠ group)) (leaving.filter (· ≠ group) ++ [group]) new := by
  have fewer := List.length_filter_le (· ≠ group) leaving
  have room := held.room
  have joined := held.joined
  cases leave with
  | removed yes before after last first split lastEq =>
    subst split
    have moved : ((before ++ group :: after).set before.length last).dropLast.Perm (before ++ after) := by
      rcases List.eq_nil_or_concat after with rfl | ⟨init, x, rfl⟩
      · simp
      · rw [List.concat_eq_append] at lastEq ⊢
        rw [← List.cons_append, ← List.append_assoc, List.getLast?_concat] at lastEq
        obtain rfl := Option.some.inj lastEq
        rw [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self, List.set_cons_zero, ← List.cons_append,
          ← List.append_assoc, List.dropLast_concat]
        exact .append_left _ (List.perm_append_singleton _ _).symm
    refine ⟨held.once.filter _, fun other inside => moved.mem_iff.mpr ?_, ?_⟩
    · have := joined (List.mem_of_mem_filter inside); grind
    · rw [moved.length_eq]; simp at room fewer ⊢; omega

/-- The groups joined whose report is still due. -/
def joining4 (due : List MulticastCall) : List U32 := due.filterMap fun | .join4 group => some group | _ => none
def joining6 (due : List MulticastCall) : List U128 := due.filterMap fun | .join6 group => some group | _ => none

/-- The reports `due` of a host that is in the groups `groups4` and `groups6`. -/
structure ReportsHeld (due : List MulticastCall) (groups4 : List U32) (groups6 : List U128) : Prop where
  reportable : ∀ call ∈ due, call.Reportable
  four : FamilyHeld (joining4 due) (leaving4 due) groups4
  six : FamilyHeld (joining6 due) (leaving6 due) groups6

/-- A host in no group, with none due. -/
theorem ReportsHeld.none : ReportsHeld [] [] [] := by
  refine ⟨nofun, ?_, ?_⟩ <;> exact ⟨.nil, List.Subset.refl _, Nat.zero_le _⟩

/-- There is a place for every report. -/
theorem ReportsHeld.fits {due : List MulticastCall} {groups4 : List U32} {groups6 : List U128}
    (held : ReportsHeld due groups4 groups6) : due.length ≤ 32 := by
  have parts : due.length = (joining4 due).length + (leaving4 due).length + (joining6 due).length + (leaving6 due).length := by
    clear held
    induction due with
    | nil => rfl
    | cons call due ih => cases call <;> simp [joining4, joining6, leaving4, leaving6] at ih ⊢ <;> omega
  have := (held.four.once.subperm held.four.joined).length_le
  have := (held.six.once.subperm held.six.joined).length_le
  have := held.four.room
  have := held.six.room
  omega

private theorem parts (due : List MulticastCall) (call : MulticastCall) :
    let rest := due.filter fun old => decide (old.names ≠ call.names)
    joining4 rest = (joining4 due).filter (fun group => decide ((MulticastCall.join4 group).names ≠ call.names)) ∧
    leaving4 rest = (leaving4 due).filter (fun group => decide ((MulticastCall.join4 group).names ≠ call.names)) ∧
    joining6 rest = (joining6 due).filter (fun group => decide ((MulticastCall.join6 group).names ≠ call.names)) ∧
    leaving6 rest = (leaving6 due).filter (fun group => decide ((MulticastCall.join6 group).names ≠ call.names)) := by
  induction due with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons old due ih =>
    simp only [joining4, joining6, leaving4, leaving6] at ih ⊢
    cases old <;> simp only [List.filter_cons, List.filterMap_cons] <;> grind [MulticastCall.names]

/-- A call that answers true leaves its report last. -/
theorem ReportsHeld.called {mtu : Usize} {due : List MulticastCall} {old4 new4 : List U32} {old6 new6 : List U128}
    {call : MulticastCall} (held : ReportsHeld due old4 old6) (tables : call.Tables mtu due old4 old6 true new4 new6) :
    ReportsHeld (call.reportedLast due) new4 new6 := by
  obtain ⟨reportable, four, six⟩ := held
  obtain ⟨join4, leave4, join6, leave6⟩ := parts due call
  simp only [joining4, joining6, leaving4, leaving6] at join4 leave4 join6 leave6
  have yes : call.Reportable := by
    cases call <;> obtain ⟨table, -⟩ := tables <;> cases table <;> first | assumption | exact And.right ‹_›
  refine ⟨fun other inside => ?_, ?_, ?_⟩
  · rcases List.mem_append.mp inside with old | new
    · exact reportable _ (List.mem_of_mem_filter old)
    · exact List.mem_singleton.mp new ▸ yes
  all_goals cases call <;> obtain ⟨table, rfl⟩ := tables <;>
    simp only [MulticastCall.reportedLast, joining4, joining6, leaving4, leaving6, List.filterMap_append, join4, leave4, join6,
      leave6] <;>
    simp only [MulticastCall.names, ne_eq, Prod.mk.injEq, true_and, false_and, not_false_eq_true, decide_true, List.filter_true,
      List.filterMap_cons, List.filterMap_nil, List.append_nil, ← UScalar.eq_equiv, Bool.false_eq_true, Bool.true_eq_false] <;>
    first | exact four | exact six | exact four.join table | exact six.join table | exact four.leave table | exact six.leave table

private theorem FamilyHeld.of_sublist {α : Type} {joining leaving joining' leaving' groups : List α}
    (held : FamilyHeld joining leaving groups) (joins : joining'.Sublist joining) (leaves : leaving'.Sublist leaving) :
    FamilyHeld joining' leaving' groups :=
  ⟨held.once.sublist joins, List.Subset.trans joins.subset held.joined,
    (Nat.add_le_add_left leaves.length_le _).trans held.room⟩

/-- The first report has gone. -/
theorem ReportsHeld.tail {due : List MulticastCall} {groups4 : List U32} {groups6 : List U128}
    (held : ReportsHeld due groups4 groups6) : ReportsHeld due.tail groups4 groups6 :=
  have less := List.tail_sublist due
  ⟨fun call inside => held.reportable call (List.mem_of_mem_tail inside), held.four.of_sublist (less.filterMap _) (less.filterMap _), held.six.of_sublist (less.filterMap _) (less.filterMap _)⟩

/-- A join of a group the host is in, or with a place left beside the groups joined and the other groups left, goes by the table. -/
theorem _root_.IpLayerTop.GroupJoin.placed {α : Type} [DecidableEq α] {reportable : Prop} {group : α} {leaving old new : List α}
    {joined : Bool} (join : GroupJoin reportable group 8 [] old joined new) (few : old.length ≤ 8)
    (place : group ∈ old ∨ old.length + (leaving.filter (· ≠ group)).length < 16) :
    GroupJoin reportable group 8 leaving old joined new := by
  cases join with
  | notReportable no => exact .notReportable no
  | already yes inside => exact .already yes inside
  | tableFull yes absent full => exact .tableFull yes absent (.inl (by simp at full; omega))
  | added yes absent space _ =>
    refine .added yes absent space (or_iff_not_imp_left.mpr fun other => ?_)
    have all : leaving.filter (· ≠ group) = leaving :=
      List.filter_eq_self.mpr fun g inside => decide_eq_true fun (same : g = group) => other (same ▸ inside)
    rwa [all, or_iff_right absent] at place

/-- With no such place the join is refused. -/
theorem _root_.IpLayerTop.GroupJoin.unplaced {α : Type} [DecidableEq α] (reportable : Prop) {group : α} {leaving old : List α}
    (room : old.length + leaving.length ≤ 16) (absent : group ∉ old)
    (none : 16 ≤ old.length + (leaving.filter (· ≠ group)).length) :
    GroupJoin reportable group 8 leaving old false old := by
  by_cases yes : reportable
  · refine .tableFull yes absent (.inr ⟨fun left => ?_, ?_⟩)
    · have := filter_shorter left; omega
    · have := List.length_filter_le (· ≠ group) leaving; omega
  · exact .notReportable yes

end IpLayerReports
