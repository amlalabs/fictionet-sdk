import StackProofs.Acceptance.OnMemory
import StackProofs.Acceptance.WholeStack
import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Accept.ProgramSetKept
import StackProofs.Top.Accept.GroupsHeld
import StackProofs.Top.Glue.PollNetTraceStepLowerShown

/-! # A join or a leave is on record once, and is refused only for the reasons the text names

`SettingsAsked.joined`: a group call puts its own event on IP's record, and answers no exactly when
`GroupRefused` says so of the groups the program knows: it is no group a host joins and leaves, the table
of the family is full, an IPv6 group on a link under 1280 octets, or a leave of a group it is not in.

`joined` says it for one public call from a reached state and every step it shows (`StepOf`), of what a
step of the model added to the records when that step shows what the call's law says
(`PublicCall.LowerShown seen`), where IP's MTU is the one of the settings.

Kept from call to call beside `GroupsHeld` (`GroupsSound.start`, `GroupsSound.step`): the ledger names no group twice, and IP's tables hold only
groups a host reports (`GroupsSound`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

variable {p : PublicProfile}

/-- The clause `joined` of `SettingsAsked`, word for word. -/
def Joined (s : Settings) (g : Program) (step : Step) (more : Records) : Prop :=
  ∀ change answer, step.call = .group change answer →
    (groupsIn more.ipLog = [(change, answer)] ∨ (answer = false ∧ groupsIn more.ipLog = [])) ∧
      (answer = false ↔ GroupRefused s g.groups change)

/-- It is the one of the text. -/
theorem _root_.StackAccept.SettingsAsked.joinedAsked {s : Settings} {g : Program} {r more : Records} {step : Step}
    (asked : SettingsAsked s g r step more) : Joined s g step more := asked.joined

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

/-- The ledger names no group twice, and IP's tables hold only groups a host reports. -/
structure GroupsSound {R MB : Usize} (ip : StackDriven.IpState R MB) (groups : List (Bool × Nat)) : Prop where
  once : groups.Nodup
  reportable4 : ∀ group ∈ liveGroups4 ip, FictionetSpec.Ip.igmpReportableGroup group.bv
  reportable6 : ∀ group ∈ liveGroups6 ip, FictionetSpec.Ip.mldReportableGroup group.bv

/-- The ledger has as many groups of a family as IP's table of it. -/
private theorem count4 {R MB : Usize} {ip : StackDriven.IpState R MB} {groups : List (Bool × Nat)}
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

private theorem count6 {R MB : Usize} {ip : StackDriven.IpState R MB} {groups : List (Bool × Nat)}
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

/-- A join answers no exactly when the group is not one to report, or it is absent and the table full. -/
private theorem join_refused {α : Type} {reportable : Prop} {group : α} {old new : List α} {answer : Bool}
    (join : GroupJoin reportable group 8 old answer new) :
    answer = false ↔ ¬ reportable ∨ (group ∉ old ∧ 8 ≤ old.length) := by
  cases join with
  | notReportable no => exact ⟨fun _ => .inl no, fun _ => rfl⟩
  | tableFull _ absent full => exact ⟨fun _ => .inr ⟨absent, Nat.le_of_eq full.symm⟩, fun _ => rfl⟩
  | already yes held =>
    exact ⟨fun no => Bool.noConfusion no, fun why => why.elim (fun no => absurd yes no) fun full => absurd held full.1⟩
  | added yes _ space =>
    exact ⟨fun no => Bool.noConfusion no,
      fun why => why.elim (fun no => absurd yes no) fun full => absurd full.2 (Nat.not_le.mpr space)⟩

/-- A join that answers yes is of a group to report. -/
private theorem join_yes {α : Type} {reportable : Prop} {group : α} {room : Nat} {old new : List α} {answer : Bool}
    (join : GroupJoin reportable group room old answer new) (yes : answer = true) : reportable := by
  cases join with
  | notReportable _ => cases yes
  | tableFull _ _ _ => cases yes
  | already taken _ => exact taken
  | added taken _ _ => exact taken

/-- A leave of a group from a table of groups to report answers no exactly when the group is absent. -/
private theorem leave_refused {α : Type} {reportable : Prop} {group : α} {old new : List α} {answer : Bool}
    (leave : GroupLeave reportable group old answer new) (all : group ∈ old → reportable) :
    answer = false ↔ group ∉ old := by
  cases leave with
  | notReportable no => exact ⟨fun _ held => no (all held), fun _ => rfl⟩
  | absent _ absent => exact ⟨fun _ => absent, fun _ => rfl⟩
  | removed _ _ _ _ _ split _ =>
    exact ⟨fun no => Bool.noConfusion no, fun absent => absurd (by rw [split]; simp) absent⟩

/-- **A group call answers no exactly when the text says it may.** -/
theorem group_refused {s : Settings} {before : p.State} {m : PublicModel p} (reached : PublicReached p before m)
    (mtu : before.ifaceState.stack.ip.host.config.mtu.val = s.mtu.val) {groups : List (Bool × Nat)}
    (held : GroupsHeld before.ifaceState.stack.ip groups) (sound : GroupsSound before.ifaceState.stack.ip groups)
    {call : MulticastCall} {answer : Bool} {out : stackOn! p.link p.R p.MB}
    (ran : call.run before.ifaceState.stack = ok (answer, out)) : answer = false ↔ GroupRefused s groups call := by
  obtain ⟨tables, -, -⟩ := group_call_tables reached ran
  have in4 (group : U32) : (false, group.val) ∈ groups ↔ group ∈ liveGroups4 before.ifaceState.stack.ip :=
    (held.same4 _).trans ⟨fun ⟨other, here, same⟩ => UScalar.eq_of_val_eq same ▸ here, fun here => ⟨_, here, rfl⟩⟩
  have in6 (group : U128) : (true, group.val) ∈ groups ↔ group ∈ liveGroups6 before.ifaceState.stack.ip :=
    (held.same6 _).trans ⟨fun ⟨other, here, same⟩ => UScalar.eq_of_val_eq same ▸ here, fun here => ⟨_, here, rfl⟩⟩
  cases call with
  | join4 group =>
    obtain ⟨join, -⟩ := tables
    have refused := join_refused join
    rw [igmp_joins, ← in4, ← count4 held sound.once] at refused
    exact refused
  | leave4 group =>
    obtain ⟨leave, -⟩ := tables
    have refused := leave_refused leave (sound.reportable4 group)
    rw [← in4] at refused
    exact refused
  | join6 group =>
    obtain ⟨join, -⟩ := tables
    have refused := join_refused join
    rw [mtu, mld_joins, ← in6, ← count6 held sound.once] at refused
    refine refused.trans ?_
    constructor
    · rintro (no | full)
      · by_cases joins : JoinsAndLeaves true group.val
        · exact .inr (.inl (Nat.lt_of_not_le fun wide => no ⟨wide, joins⟩))
        · exact .inl joins
      · exact .inr (.inr full)
    · rintro (no | narrow | full)
      · exact .inl fun both => no both.2
      · exact .inl fun both => absurd both.1 (Nat.not_le.mpr narrow)
      · exact .inr full
  | leave6 group =>
    obtain ⟨leave, -⟩ := tables
    have refused := leave_refused leave (sound.reportable6 group)
    rw [← in6] at refused
    exact refused

/-! ## Kept along the trace -/

/-- `GroupsSound` after a group call. -/
private theorem GroupsSound.group {before : p.State} {m : PublicModel p} (reached : PublicReached p before m)
    {groups : List (Bool × Nat)} (held : GroupsHeld before.ifaceState.stack.ip groups)
    (sound : GroupsSound before.ifaceState.stack.ip groups) {call : MulticastCall}
    {answer : Bool} {out : stackOn! p.link p.R p.MB} (ran : call.run before.ifaceState.stack = ok (answer, out)) :
    GroupsSound out.ip (groupsAfter groups (.group call answer)) := by
  obtain ⟨tables, -, -⟩ := group_call_tables reached ran
  have filtered (x : Bool × Nat) : (groups.filter (· ≠ x)).Nodup := sound.once.filter _
  have added (x : Bool × Nat) : (x :: groups.filter (· ≠ x)).Nodup :=
    List.nodup_cons.mpr ⟨fun here => by simpa using (List.mem_filter.mp here).2, filtered x⟩
  have once : (groupsAfter groups (.group call answer)).Nodup := by
    cases call <;> cases answer <;> first | exact sound.once | exact added _ | exact filtered _
  cases call with
  | join4 group =>
    obtain ⟨join, other⟩ := tables
    exact ⟨once, fun other4 here => ((join.mem other4).mp here).elim (sound.reportable4 _)
      fun ⟨yes, same⟩ => same ▸ join_yes join yes, other ▸ sound.reportable6⟩
  | leave4 group =>
    obtain ⟨leave, other⟩ := tables
    exact ⟨once, fun other4 here => sound.reportable4 _ ((leave.mem held.once4 other4).mp here).1,
      other ▸ sound.reportable6⟩
  | join6 group =>
    obtain ⟨join, other⟩ := tables
    exact ⟨once, other ▸ sound.reportable4, fun other6 here => ((join.mem other6).mp here).elim
      (sound.reportable6 _) fun ⟨yes, same⟩ => same ▸ (join_yes join yes).2⟩
  | leave6 group =>
    obtain ⟨leave, other⟩ := tables
    exact ⟨once, other ▸ sound.reportable4,
      fun other6 here => sound.reportable6 _ ((leave.mem held.once6 other6).mp here).1⟩

/-- **After every public call** the ledger names no group twice and the tables hold groups to report. -/
theorem GroupsSound.step {before after : p.State} {m : PublicModel p} {call : PublicCall p before after}
    (reached : PublicReached p before m) {groups : List (Bool × Nat)}
    (held : GroupsHeld before.ifaceState.stack.ip groups) (sound : GroupsSound before.ifaceState.stack.ip groups) :
    GroupsSound after.ifaceState.stack.ip (groupsAfter groups (shownBy call)) := by
  by_cases other : ∀ change answer, shownBy call ≠ .group change answer
  · obtain ⟨live4, live6, -, -⟩ := PublicCall.keeps_groups call reached other
    have stays : groupsAfter groups (shownBy call) = groups := by
      unfold groupsAfter
      split <;> first | rfl | exact absurd ‹_› (other _ _)
    rw [stays]
    obtain ⟨once, reportable4, reportable6⟩ := sound
    exact ⟨once, live4 ▸ reportable4, live6 ▸ reportable6⟩
  · cases call <;> simp only [shownBy, ne_eq, ProgramCall.group.injEq, reduceCtorEq, not_false_eq_true,
      implies_true, not_true_eq_false] at other
    case joinGroup4 group answer next ran =>
      obtain ⟨_, took, rfl⟩ := StackEffect.interface_join_group4_iff.mp ran
      exact sound.group reached held (call := .join4 group) took
    case joinGroup6 group answer next ran =>
      obtain ⟨_, took, rfl⟩ := StackEffect.interface_join_group6_iff.mp ran
      exact sound.group reached held (call := .join6 group) took
    case leaveGroup4 group answer next ran =>
      obtain ⟨_, took, rfl⟩ := StackEffect.interface_leave_group4_iff.mp ran
      exact sound.group reached held (call := .leave4 group) took
    case leaveGroup6 group answer next ran =>
      obtain ⟨_, took, rfl⟩ := StackEffect.interface_leave_group6_iff.mp ran
      exact sound.group reached held (call := .leave6 group) took

/-- When the stack is made the ledger knows no group and IP is in none. -/
theorem GroupsSound.start {initial : p.State} {start : PublicNetStart p initial} {m : PublicModel p}
    (made : p.InitialModel start m) (reached : PublicReached p initial m) :
    GroupsSound initial.ifaceState.stack.ip [] := by
  have held := GroupsHeld.start made reached
  refine ⟨List.nodup_nil, fun group here => ?_, fun group here => ?_⟩
  · exact absurd ((held.same4 group.val).mpr ⟨group, here, rfl⟩) List.not_mem_nil
  · exact absurd ((held.same6 group.val).mpr ⟨group, here, rfl⟩) List.not_mem_nil

/-- The MTU IP runs with is the one of the model's settings. -/
theorem native_ip_mtu {state : p.State} {m : PublicModel p} (reached : PublicReached p state m) :
    state.ifaceState.stack.ip.host.config.mtu = m.base.ipCfg.mtu := by
  obtain ⟨c, _, _, _, _, st, at_⟩ := reached.lower.lower.ip
  exact (congrArg (·.mtu) at_.inv.cfgEq).trans (congrArg (·.mtu) at_.cfgBase)

/-! ## The clause -/

/-- **The clause for one public call**, of what a step that shows the call's law added to the records. -/
theorem joined {s : Settings} {before after : p.State} {m : PublicModel p} (reached : PublicReached p before m)
    (mtu : before.ifaceState.stack.ip.host.config.mtu.val = s.mtu.val) {g : Program}
    (held : GroupsHeld before.ifaceState.stack.ip g.groups) (sound : GroupsSound before.ifaceState.stack.ip g.groups)
    {call : PublicCall p before after} {seen : List (PublicObservation p)} (low : call.LowerShown seen)
    {step : Step} (shown : StepOf call step) (items : List UdpItem) : Joined s g step (recordsSeen seen items) := by
  intro change answer said
  rw [shown.said] at said
  cases call <;> simp only [shownBy, ProgramCall.group.injEq, reduceCtorEq] at said <;>
    simp only [PublicCall.LowerShown] at low <;> obtain ⟨rfl, rfl⟩ := said <;> rename_i ran <;>
    refine ⟨.inl (by show groupsIn (PublicObservation.ipSteps seen) = _; rw [low.2]; rfl), ?_⟩
  · obtain ⟨_, took, rfl⟩ := StackEffect.interface_join_group4_iff.mp ran
    exact group_refused reached mtu held sound (call := .join4 _) took
  · obtain ⟨_, took, rfl⟩ := StackEffect.interface_join_group6_iff.mp ran
    exact group_refused reached mtu held sound (call := .join6 _) took
  · obtain ⟨_, took, rfl⟩ := StackEffect.interface_leave_group4_iff.mp ran
    exact group_refused reached mtu held sound (call := .leave4 _) took
  · obtain ⟨_, took, rfl⟩ := StackEffect.interface_leave_group6_iff.mp ran
    exact group_refused reached mtu held sound (call := .leave6 _) took

#print axioms joined
#print axioms GroupsSound.step
#print axioms GroupsSound.start

end StackAcceptJoin
