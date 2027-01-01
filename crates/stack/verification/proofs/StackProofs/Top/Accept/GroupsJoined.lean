import StackProofs.Acceptance.WholeStack
import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Accept.ProgramSetKept
import StackProofs.Top.Accept.GroupsHeld
import StackProofs.Top.Accept.IpRecord
import StackProofs.Top.Control.ReportsDue
import StackProofs.Top.Glue.PollNetTraceStepLowerShown

/-! # A join or a leave is on record once, and is refused only for the reasons the text names

`SettingsAsked.joined`: a group call puts its own event on IP's record, and answers no exactly when
`GroupRefused` says so of the groups the program knows: it is no group a host joins and leaves, the table
of the family is full, an IPv6 group on a link under 1280 octets, a leave of a group it is not in, or a join while every
place for a report of the family is spoken for.

`joined` says it for one public call from a reached state and every step it shows (`StepOf`), of what a
step of the model added to the records when that step shows what the call's law says
(`PublicCall.LowerShown seen`), where IP's MTU is the one of the settings.

Beside `GroupsHeld`, the ledger names no group twice (`groups_once`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open IpLayerTop

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

variable {p : PublicProfile}

/-- The clause `joined` of `SettingsAsked`, word for word. -/
def Joined (s : Settings) (r : Records) (g : Program) (step : Step) (more : Records) : Prop :=
  ∀ change answer, step.call = .group change answer →
    (groupsIn more.ipLog = [(change, answer)] ∨ (answer = false ∧ groupsIn more.ipLog = [])) ∧
      (answer = false ↔ GroupRefused s r g.groups change)

/-- It is the one of the text. -/
theorem _root_.StackAccept.SettingsAsked.joinedAsked {s : Settings} {g : Program} {r more : Records} {step : Step}
    (asked : SettingsAsked s g r step more) : Joined s r g step more := asked.joined

/-! ## The groups a host reports -/

theorem igmp_joins (group : U32) :
    FictionetSpec.Ip.igmpReportableGroup group.bv ↔ JoinsAndLeaves false group.val := by
  unfold FictionetSpec.Ip.igmpReportableGroup FictionetSpec.Ip.MulticastWire.v4IsMulticast JoinsAndLeaves
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine and_congr Iff.rfl (not_congr ⟨fun same => ?_, fun same => ?_⟩)
  · exact congrArg BitVec.toNat same
  · exact BitVec.eq_of_toNat_eq same

theorem mld_joins (group : U128) :
    FictionetSpec.Ip.mldReportableGroup group.bv ↔ JoinsAndLeaves true group.val := by
  have all : FictionetSpec.Ip.mldAllNodes.toNat = 0xff02 * 2 ^ 112 + 1 := rfl
  unfold FictionetSpec.Ip.mldReportableGroup FictionetSpec.Ip.MulticastWire.v6IsMulticast
    FictionetSpec.Ip.MulticastWire.v6MulticastScope JoinsAndLeaves
  simp only [↓reduceIte, decide_eq_true_eq]
  constructor
  · rintro ⟨multicast, other, scope⟩
    exact ⟨multicast, scope, fun same => other (BitVec.eq_of_toNat_eq (same.trans all.symm))⟩
  · rintro ⟨multicast, scope, other⟩
    exact ⟨multicast, fun same => other ((congrArg BitVec.toNat same).trans all), scope⟩

/-- The ledger has as many groups of a family as IP's table of it. -/
private theorem count4 {im : IpMemory} {ip : StackDriven.IpState im} {groups : List (Bool × Nat)}
    (held : GroupsHeld ip groups) (once : groups.Nodup) :
    (groups.filter fun x => !x.1).length = (liveGroups4 ip).length := by
  have perm : (groups.filter fun x => !x.1).Perm ((liveGroups4 ip).map fun group => (false, group.val)) := by
    refine (List.perm_ext_iff_of_nodup (once.filter _) ?_).mpr fun x => ?_
    · exact held.once4.map fun a b same => UScalar.eq_of_val_eq (Prod.mk.inj same).2
    · obtain ⟨v6, n⟩ := x
      cases v6
      · simp only [List.mem_filter, Bool.not_false, and_true, List.mem_map, Prod.mk.injEq, true_and]
        exact held.same4 n
      · simp
  rw [perm.length_eq, List.length_map]

private theorem count6 {im : IpMemory} {ip : StackDriven.IpState im} {groups : List (Bool × Nat)}
    (held : GroupsHeld ip groups) (once : groups.Nodup) :
    (groups.filter fun x => x.1).length = (liveGroups6 ip).length := by
  have perm : (groups.filter fun x => x.1).Perm ((liveGroups6 ip).map fun group => (true, group.val)) := by
    refine (List.perm_ext_iff_of_nodup (once.filter _) ?_).mpr fun x => ?_
    · exact held.once6.map fun a b same => UScalar.eq_of_val_eq (Prod.mk.inj same).2
    · obtain ⟨v6, n⟩ := x
      cases v6
      · simp
      · simp only [List.mem_filter, and_true, List.mem_map, Prod.mk.injEq, true_and]
        exact held.same6 n
  rw [perm.length_eq, List.length_map]

/-! ## When a join or a leave answers no -/

/-- What the record says of the reports due is what holds of those the host still has to send. -/
private theorem ip_now_due {s : Settings} {before : p.State} {m : PublicModel p} {n : Nat} {r : Records}
    (reached : PublicReached p before m) (records : RecordsOf n m r) (holds : HoldsSettings s m)
    (P : List MulticastCall → Prop) :
    IpNow s r (fun st => P st.due) ↔ P (IpLayerReports.dueOf before.ifaceState.stack.ip.host.reports) := by
  obtain ⟨_, _, _, _, _, st, at_⟩ := reached.ipRel.1
  unfold IpNow
  rw [records.ipLog, at_.reports.reports]
  have run := holds.control (at_.control.reasons reached.covered).control
  exact ⟨fun ⟨_, other, all⟩ => (other.due.trans run.due.symm) ▸ all, fun all => ⟨st, run, all⟩⟩

/-- **A group call answers no exactly when the text says it may.** -/
theorem group_refused {s : Settings} {before : p.State} {m : PublicModel p} {n : Nat} {r : Records}
    (reached : PublicReached p before m) (records : RecordsOf n m r) (holds : HoldsSettings s m)
    (mtu : before.ifaceState.stack.ip.host.config.mtu.val = s.mtu.val) {groups : List (Bool × Nat)}
    (held : GroupsHeld before.ifaceState.stack.ip groups) (once : groups.Nodup)
    {call : MulticastCall} {answer : Bool} {out : stackOn! p.link p.ip}
    (ran : call.run before.ifaceState.stack = ok (answer, out)) : answer = false ↔ GroupRefused s r groups call := by
  obtain ⟨_, _, _, _, _, _, at_⟩ := reached.lower.lower.ip
  have refused := (group_call_ran (s := before.ifaceState.stack) at_.reports ran).1.refused
  have in4 (group : U32) : (false, group.val) ∈ groups ↔ group ∈ liveGroups4 before.ifaceState.stack.ip :=
    (held.same4 _).trans ⟨fun ⟨other, here, same⟩ => UScalar.eq_of_val_eq same ▸ here, fun here => ⟨_, here, rfl⟩⟩
  have in6 (group : U128) : (true, group.val) ∈ groups ↔ group ∈ liveGroups6 before.ifaceState.stack.ip :=
    (held.same6 _).trans ⟨fun ⟨other, here, same⟩ => UScalar.eq_of_val_eq same ▸ here, fun here => ⟨_, here, rfl⟩⟩
  cases call <;> dsimp only at refused
  case join4 group =>
    rw [refused, igmp_joins, GroupRefused, in4, count4 held once,
      ip_now_due reached records holds fun due => group ∉ leaving4 due ∧ 16 ≤ _ + (leaving4 due).length]
    rfl
  case leave4 group => rw [refused, GroupRefused, in4]; rfl
  case join6 group =>
    rw [refused, mld_joins, mtu, GroupRefused, in6, count6 held once,
      ip_now_due reached records holds fun due => group ∉ leaving6 due ∧ 16 ≤ _ + (leaving6 due).length]
    rfl
  case leave6 group => rw [refused, GroupRefused, in6]; rfl

/-! ## Kept along the trace -/

/-- **After every call** the ledger names no group twice. -/
theorem groups_once {groups : List (Bool × Nat)} (once : groups.Nodup) (call : ProgramCall) :
    (groupsAfter groups call).Nodup := by
  have filtered (x : Bool × Nat) : (groups.filter (· ≠ x)).Nodup := once.filter _
  have added (x : Bool × Nat) : (x :: groups.filter (· ≠ x)).Nodup :=
    List.nodup_cons.mpr ⟨fun here => by simpa using (List.mem_filter.mp here).2, filtered x⟩
  unfold groupsAfter
  split <;> first | exact once | exact added _ | exact filtered _

/-- The MTU IP runs with is the one of the model's settings. -/
theorem native_ip_mtu {state : p.State} {m : PublicModel p} (reached : PublicReached p state m) :
    state.ifaceState.stack.ip.host.config.mtu = m.base.ipCfg.mtu := by
  obtain ⟨c, _, _, _, _, st, at_⟩ := reached.lower.lower.ip
  exact (congrArg (·.mtu) at_.inv.cfgEq).trans (congrArg (·.mtu) at_.cfgBase)

/-! ## The clause -/

/-- **The clause for one public call**, of what a step that shows the call's law added to the records. -/
theorem joined {s : Settings} {before after : p.State} {m : PublicModel p} {n : Nat} {r : Records}
    (reached : PublicReached p before m) (records : RecordsOf n m r) (holds : HoldsSettings s m)
    (mtu : before.ifaceState.stack.ip.host.config.mtu.val = s.mtu.val) {g : Program}
    (held : GroupsHeld before.ifaceState.stack.ip g.groups) (once : g.groups.Nodup)
    {call : PublicCall p before after} {seen : List (PublicObservation p)} (low : call.LowerShown seen)
    {step : Step} (shown : StepOf call step) (items : List UdpItem) : Joined s r g step (recordsSeen seen items) := by
  intro change answer said
  rw [shown.said] at said
  cases call <;> simp only [shownBy, ProgramCall.group.injEq, reduceCtorEq] at said <;>
    simp only [PublicCall.LowerShown, GroupShown] at low <;> obtain ⟨rfl, rfl⟩ := said <;> rename_i ran <;>
    obtain ⟨-, _, ⟨called, answered⟩, one⟩ := low <;>
    refine ⟨.inl ((congrArg groupsIn one).trans (congrArg₂ (fun call answer => [(call, answer)]) called answered)), ?_⟩
  · obtain ⟨_, took, rfl⟩ := StackEffect.interface_join_group4_iff.mp ran
    exact group_refused reached records holds mtu held once (call := .join4 _) took
  · obtain ⟨_, took, rfl⟩ := StackEffect.interface_join_group6_iff.mp ran
    exact group_refused reached records holds mtu held once (call := .join6 _) took
  · obtain ⟨_, took, rfl⟩ := StackEffect.interface_leave_group4_iff.mp ran
    exact group_refused reached records holds mtu held once (call := .leave4 _) took
  · obtain ⟨_, took, rfl⟩ := StackEffect.interface_leave_group6_iff.mp ran
    exact group_refused reached records holds mtu held once (call := .leave6 _) took

#print axioms joined

end StackAcceptJoin
