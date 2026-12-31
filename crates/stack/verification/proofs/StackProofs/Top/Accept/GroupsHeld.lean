import StackProofs.Acceptance.Program
import StackProofs.Top.Glue.PollNetTraceStartReached
import StackProofs.Top.Glue.PollPublicPollJoinGroups

/-! # The groups the program knows are the ones IP is in

`GroupsHeld` relates the groups of the ledger of the whole-stack statement to IP's two tables. It
holds when the stack is made (both are empty) and after each of the four group calls, whatever it answers.

IP keeps no group twice, so a leave takes the group out of the table as it takes it out of the ledger.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open IpLayerTop

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- The groups the program knows are the ones IP's tables hold, each once. -/
structure GroupsHeld {im : IpMemory} (ip : StackDriven.IpState im) (groups : List (Bool × Nat)) : Prop where
  room4 : ip.host.groups4_len.val ≤ 8
  room6 : ip.host.groups6_len.val ≤ 8
  once4 : (liveGroups4 ip).Nodup
  once6 : (liveGroups6 ip).Nodup
  same4 : ∀ n, (false, n) ∈ groups ↔ ∃ group ∈ liveGroups4 ip, group.val = n
  same6 : ∀ n, (true, n) ∈ groups ↔ ∃ group ∈ liveGroups6 ip, group.val = n

/-! ## The tables of a join and of a leave -/

section Tables

variable {α : Type} {reportable : Prop} {group : α} {room : Nat} {leaving old new : List α} {answer : Bool}

theorem _root_.IpLayerTop.GroupJoin.once (join : GroupJoin reportable group room leaving old answer new) (once : old.Nodup) :
    new.Nodup := by
  cases join with
  | added _ absent _ _ =>
    exact List.nodup_append.mpr ⟨once, List.nodup_singleton _, by rintro a held b new rfl; simp_all⟩
  | _ => exact once

theorem _root_.IpLayerTop.GroupJoin.mem (join : GroupJoin reportable group room leaving old answer new) (other : α) :
    other ∈ new ↔ other ∈ old ∨ (answer = true ∧ other = group) := by
  cases join with
  | added _ _ _ _ => simp
  | already _ held => simp only [true_and]; exact ⟨.inl, by rintro (h | rfl) <;> assumption⟩
  | _ => simp

/-- What a leave that takes the group out makes of the table. -/
private theorem left_eq {before after : List α} {last : α} (split : old = before ++ group :: after)
    (lastEq : old.getLast? = some last) :
    (after = [] ∧ (old.set before.length last).dropLast = before) ∨
      ∃ rest, after = rest ++ [last] ∧ (old.set before.length last).dropLast = before ++ last :: rest := by
  subst split
  rcases List.eq_nil_or_concat after with rfl | ⟨rest, final, rfl⟩
  · left; simp
  · right
    have : final = last := by
      rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc, List.getLast?_concat] at lastEq
      exact Option.some.inj lastEq
    subst this
    refine ⟨rest, by simp, ?_⟩
    simp only [List.concat_eq_append, List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self, List.set_cons_zero]
    rw [← List.cons_append, ← List.append_assoc, List.dropLast_concat]

theorem _root_.IpLayerTop.GroupLeave.once (leave : GroupLeave reportable group old answer new) (once : old.Nodup) :
    new.Nodup := by
  cases leave with
  | removed _ before after last _ split lastEq =>
    rcases left_eq split lastEq with ⟨-, same⟩ | ⟨rest, rfl, same⟩ <;> rw [same] <;> subst split
    · exact (List.nodup_append.mp once).1
    · grind [List.nodup_append, List.nodup_cons]
  | _ => exact once

theorem _root_.IpLayerTop.GroupLeave.mem (leave : GroupLeave reportable group old answer new) (once : old.Nodup)
    (other : α) : other ∈ new ↔ other ∈ old ∧ ¬ (answer = true ∧ other = group) := by
  cases leave with
  | removed _ before after last _ split lastEq =>
    rcases left_eq split lastEq with ⟨rfl, same⟩ | ⟨rest, rfl, same⟩ <;> rw [same] <;> subst split <;>
      grind [List.nodup_append, List.nodup_cons]
  | _ => simp

end Tables

/-! ## The start -/

variable {p : PublicProfile}

/-- **When the stack is made.** IP is in no group and the program knows none. -/
theorem GroupsHeld.start {initial : p.State} {start : PublicNetStart p initial} {m : PublicModel p}
    (made : p.InitialModel start m) (reached : PublicReached p initial m) :
    GroupsHeld initial.ifaceState.stack.ip [] := by
  obtain ⟨_, _, _, _, _, st, held⟩ := reached.lower.lower.ip
  have ready := held.reports.tables
  have whole := held.inv
  have fresh := ipNativeRoutedRuns_nil_inv (made.ipLog ▸ held.runsInit)
  have none4 : liveGroups4 initial.ifaceState.stack.ip = [] := whole.groups4Take.trans fresh.1.2.2.1
  have none6 : liveGroups6 initial.ifaceState.stack.ip = [] := whole.groups6Take.trans fresh.1.2.2.2.1
  exact ⟨ready.room4, ready.room6, by simp [none4], by simp [none6], by simp [none4], by simp [none6]⟩

/-! ## The four group calls -/

/-- **After a group call**, whatever it answers. -/
theorem GroupsHeld.group {before : p.State} {m : PublicModel p} (reached : PublicReached p before m)
    {groups : List (Bool × Nat)} (held : GroupsHeld before.ifaceState.stack.ip groups) {call : MulticastCall}
    {answer : Bool} {out : stackOn! p.link p.ip} (ran : call.run before.ifaceState.stack = ok (answer, out)) :
    GroupsHeld out.ip (groupsAfter groups (.group call answer)) := by
  obtain ⟨_, _, _, _, _, _, at_⟩ := reached.lower.lower.ip
  have answers := (group_call_ran (s := before.ifaceState.stack) at_.reports ran).1
  have tables : call.Tables _ _ (liveGroups4 before.ifaceState.stack.ip) (liveGroups6 before.ifaceState.stack.ip) answer
    (liveGroups4 out.ip) (liveGroups6 out.ip) := answers.groups
  have room4 := answers.tables.room4
  have room6 := answers.tables.room6
  have one4 (a b : U32) : a.val = b.val ↔ a = b := ⟨UScalar.eq_of_val_eq, congrArg _⟩
  have one6 (a b : U128) : a.val = b.val ↔ a = b := ⟨UScalar.eq_of_val_eq, congrArg _⟩
  have same4 := held.same4
  have same6 := held.same6
  cases call with
  | join4 group =>
    obtain ⟨join, other⟩ := tables
    refine ⟨room4, room6, join.once held.once4, other ▸ held.once6, fun n => ?_, fun n => ?_⟩
    · have mem := join.mem
      cases answer <;> simp only [groupsAfter] <;> grind
    · rw [other]; cases answer <;> simp only [groupsAfter] <;> grind
  | leave4 group =>
    obtain ⟨leave, other⟩ := tables
    refine ⟨room4, room6, leave.once held.once4, other ▸ held.once6, fun n => ?_, fun n => ?_⟩
    · have mem := leave.mem held.once4
      cases answer <;> simp only [groupsAfter] <;> grind
    · rw [other]; cases answer <;> simp only [groupsAfter] <;> grind
  | join6 group =>
    obtain ⟨join, other⟩ := tables
    refine ⟨room4, room6, other ▸ held.once4, join.once held.once6, fun n => ?_, fun n => ?_⟩
    · rw [other]; cases answer <;> simp only [groupsAfter] <;> grind
    · have mem := join.mem
      cases answer <;> simp only [groupsAfter] <;> grind
  | leave6 group =>
    obtain ⟨leave, other⟩ := tables
    refine ⟨room4, room6, other ▸ held.once4, leave.once held.once6, fun n => ?_, fun n => ?_⟩
    · rw [other]; cases answer <;> simp only [groupsAfter] <;> grind
    · have mem := leave.mem held.once6
      cases answer <;> simp only [groupsAfter] <;> grind

#print axioms GroupsHeld.start
#print axioms GroupsHeld.group

end StackAccept
