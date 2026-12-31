import IpLayer.Inv.Reports
import IpLayer.Lemmas.Multicast.Reports
import IpLayer.Top.Multicast.Group4Calls
import IpLayer.Top.Multicast.Group6Calls

/-! # When a call that joins or leaves a multicast group answers false

`group_call_answers`: a join answers false when the group is one no host reports, when IP is in
eight other groups of the family, when these and the groups IP left whose report has not gone yet are sixteen, or,
for an IPv6 group, on a link under 1280 octets; a leave answers false when IP is not in the group. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip FictionetSpec.Ip IpLayerHost IpLayerMulticast IpLayerReports

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

local notation "HostState" => Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "Mem" => memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6

/-- The call on the tables of IP's host. -/
def MulticastCall.onTables (mem : Mem) (host : HostState) : MulticastCall → Result (Bool × HostState)
  | .join4 group => Host.join_group4 mem host group
  | .leave4 group => Host.leave_group4 mem host group
  | .join6 group => Host.join_group6 mem host group
  | .leave6 group => Host.leave_group6 mem host group

/-- The report of the call. -/
def MulticastCall.report : MulticastCall → reports.GroupReport
  | .join4 group => .Join4 group
  | .leave4 group => .Leave4 group
  | .join6 group => .Join6 group
  | .leave6 group => .Leave6 group

/-- The call on IP's host, as the stack makes it: when it answers true, its report is due. -/
def MulticastCall.onHost (mem : Mem) (host : HostState) (call : MulticastCall) : Result (Bool × HostState) := do
  let (answer, after) ← call.onTables mem host
  if answer then
    let reports ← reports.GroupReports.add after.reports call.report
    ok (true, { after with reports })
  else ok (false, after)

/-- The IPv4 groups `host` is in. -/
def groups4Of (host : HostState) : List U32 := host.groups4.val.take host.groups4_len.val

/-- The IPv6 groups `host` is in. -/
def groups6Of (host : HostState) : List U128 := host.groups6.val.take host.groups6_len.val

/-- The two group tables of a host that only joins and leaves changed: at most eight groups of each
family, each one a host reports (RFC 2236 6, RFC 3810 6); and the reports that are due. -/
structure GroupTables (host : HostState) : Prop where
  room4 : host.groups4_len.val ≤ 8
  room6 : host.groups6_len.val ≤ 8
  reported4 : ∀ group ∈ groups4Of host, igmpReportableGroup group.bv
  reported6 : ∀ group ∈ groups6Of host, mldReportableGroup group.bv
  places : host.reports.len.val ≤ 32
  due : ReportsHeld (dueOf host.reports) (groups4Of host) (groups6Of host)

/-- A host in no group, with no report due, has such tables. -/
theorem GroupTables.of_none {host : HostState} (none4 : host.groups4_len.val = 0)
    (none6 : host.groups6_len.val = 0) (none : host.reports.len.val = 0) : GroupTables host where
  room4 := by omega
  room6 := by omega
  reported4 := by simp [groups4Of, none4]
  reported6 := by simp [groups6Of, none6]
  places := by omega
  due := by simp only [dueOf, firstCalls, groups4Of, groups6Of, none4, none6, none, List.take_zero]; exact .none

/-- There is no place for one more group: IP is in eight, or these and the groups `leaving` are sixteen. A group left
keeps its place until its report has gone. -/
def NoPlace {α : Type} (group : α) (leaving groups : List α) : Prop :=
  8 ≤ groups.length ∨ (group ∉ leaving ∧ 16 ≤ groups.length + leaving.length)

/-- What a group call answers and leaves. -/
structure GroupCallAnswers (host : HostState) (call : MulticastCall) (answer : Bool) (after : HostState) :
    Prop where
  /-- When it answers false. -/
  refused : answer = false ↔ match call with
    | .join4 group => ¬ igmpReportableGroup group.bv ∨
        (group ∉ groups4Of host ∧ NoPlace group (leaving4 (dueOf host.reports)) (groups4Of host))
    | .join6 group => ¬ mldReportableGroup group.bv ∨ host.config.mtu.val < 1280 ∨
        (group ∉ groups6Of host ∧ NoPlace group (leaving6 (dueOf host.reports)) (groups6Of host))
    | .leave4 group => group ∉ groups4Of host
    | .leave6 group => group ∉ groups6Of host
  /-- The groups after it. -/
  groups : call.Tables host.config.mtu (dueOf host.reports) (groups4Of host) (groups6Of host) answer (groups4Of after) (groups6Of after)
  /-- A call that answers false changes nothing. -/
  kept : answer = false → after = host
  /-- A call that answers true leaves its report due, after the others. -/
  reported : answer = true → dueOf after.reports = call.reportedLast (dueOf host.reports)
  /-- Nothing but the group tables and the reports due changes. -/
  others : after = { host with
    groups4 := after.groups4, groups4_len := after.groups4_len
    groups6 := after.groups6, groups6_len := after.groups6_len, reports := after.reports }
  tables : GroupTables after

private theorem join_refused {α : Type} {reportable : Prop} {group : α} {leaving old new : List α} {answer : Bool}
    (join : GroupJoin reportable group 8 leaving old answer new) :
    answer = false ↔ ¬ reportable ∨ (group ∉ old ∧ NoPlace group leaving old) := by
  unfold NoPlace
  cases join with
  | notReportable no => simp [no]
  | tableFull yes absent full => exact iff_of_true rfl (.inr ⟨absent, full.imp (·.ge) fun ⟨new, taken⟩ => ⟨new, by omega⟩⟩)
  | already yes held => simp [yes, held]
  | added yes absent space place => simp only [yes, absent, Bool.true_eq_false]; grind

private theorem leave_refused {α : Type} {reportable : α → Prop} {group : α} {old new : List α} {answer : Bool}
    (leave : GroupLeave (reportable group) group old answer new) (reported : ∀ g ∈ old, reportable g) :
    answer = false ↔ group ∉ old := by
  cases leave with
  | notReportable no => simpa using fun held => no (reported group held)
  | absent yes absent => simp [absent]
  | removed yes before after last first split lastEq => simp [split]

private theorem join_reported {α : Type} {reportable : α → Prop} {able : Prop} {group : α} {leaving old new : List α}
    {answer : Bool} (join : GroupJoin able group 8 leaving old answer new) (may : able → reportable group)
    (reported : ∀ g ∈ old, reportable g) : ∀ g ∈ new, reportable g := by
  cases join with
  | added yes absent space =>
    intro g inside
    rcases List.mem_append.mp inside with held | same
    · exact reported g held
    · exact List.mem_singleton.mp same ▸ may yes
  | _ => exact reported

private theorem leave_reported {α : Type} {reportable : α → Prop} {able : Prop} {group : α} {old new : List α}
    {answer : Bool} (leave : GroupLeave able group old answer new) (reported : ∀ g ∈ old, reportable g) :
    ∀ g ∈ new, reportable g := by
  cases leave with
  | removed yes before after last first split lastEq =>
    intro g inside
    rcases List.mem_or_eq_of_mem_set (List.mem_of_mem_dropLast inside) with held | same
    · exact reported g held
    · exact reported g (same ▸ List.mem_of_getLast? lastEq)
  | _ => exact reported

/-- The call on the tables, with what it leaves to report. -/
private theorem on_host {mem : Mem} {host next : HostState} (tables : GroupTables host) {call : MulticastCall} {answer : Bool}
    (run : call.onTables mem host = ok (answer, next)) (same : next.reports = host.reports)
    (groups : call.Tables host.config.mtu (dueOf host.reports) (groups4Of host) (groups6Of host) answer (groups4Of next)
      (groups6Of next))
    (kept : answer = false → next = host) :
    ∃ after, call.onHost mem host = ok (answer, { next with reports := after }) ∧ (answer = false → after = host.reports) ∧
      (answer = true → dueOf after = call.reportedLast (dueOf host.reports)) ∧ after.len.val ≤ 32 ∧ ReportsHeld (dueOf after) (groups4Of next) (groups6Of next) := by
  unfold MulticastCall.onHost
  rw [run, bind_ok]
  cases answer with
  | false => cases kept rfl; exact ⟨host.reports, rfl, fun _ => rfl, nofun, tables.places, tables.due⟩
  | true =>
    have held := tables.due.called groups
    have about : callOf call.report = call := by cases call <;> rfl
    obtain ⟨after, ran, places, due⟩ := add_spec tables.places call.report (about.symm ▸ held.fits)
    rw [about] at due
    exact ⟨after, by simp [same, ran], nofun, fun _ => due, places, due.symm ▸ held⟩

/-- Every group call of a host whose tables only such calls changed answers, false exactly for the
reasons `GroupCallAnswers.refused` names, and leaves such tables. -/
theorem group_call_answers (mem : Mem) {host : HostState} (tables : GroupTables host) (call : MulticastCall) :
    ∃ answer after, call.onHost mem host = ok (answer, after) ∧ GroupCallAnswers host call answer after := by
  cases call with
  | join4 group =>
    obtain ⟨answer, groups, len, table, join⟩ := host_join4 mem host tables.room4 tables.places tables.due.four.room group
    obtain ⟨reports_, run, none, last, places, due⟩ := on_host tables (call := .join4 group) table.run_eq rfl ⟨join, rfl⟩
      fun no => by obtain ⟨rfl, rfl⟩ := table.kept no; rfl
    refine ⟨answer, _, run, join_refused join, ⟨join, rfl⟩, fun no => ?_, last, rfl, table.len_le, tables.room6,
      join_reported (reportable := fun g : U32 => igmpReportableGroup g.bv) join id tables.reported4,
      tables.reported6, places, due⟩
    obtain ⟨rfl, rfl⟩ := table.kept no; rw [none no]
  | leave4 group =>
    obtain ⟨answer, groups, len, table, leave⟩ := host_leave4 mem host tables.room4 group
    obtain ⟨reports_, run, none, last, places, due⟩ := on_host tables (call := .leave4 group) table.run_eq rfl ⟨leave, rfl⟩
      fun no => by obtain ⟨rfl, rfl⟩ := table.kept no; rfl
    refine ⟨answer, _, run, leave_refused (reportable := fun g : U32 => igmpReportableGroup g.bv) leave tables.reported4,
      ⟨leave, rfl⟩, fun no => ?_, last, rfl, table.len_le, tables.room6,
      leave_reported (reportable := fun g : U32 => igmpReportableGroup g.bv) leave tables.reported4,
      tables.reported6, places, due⟩
    obtain ⟨rfl, rfl⟩ := table.kept no; rw [none no]
  | join6 group =>
    obtain ⟨answer, groups, len, table, join⟩ := host_join6 mem host tables.room6 tables.places tables.due.six.room group
    obtain ⟨reports_, run, none, last, places, due⟩ := on_host tables (call := .join6 group) table.run_eq rfl ⟨join, rfl⟩
      fun no => by obtain ⟨rfl, rfl⟩ := table.kept no; rfl
    refine ⟨answer, _, run, (join_refused join).trans ?_, ⟨join, rfl⟩, fun no => ?_, last, rfl, tables.room4, table.len_le,
      tables.reported4, join_reported (reportable := fun g : U128 => mldReportableGroup g.bv) join And.right tables.reported6,
      places, due⟩
    · dsimp only [groups6Of]
      rw [not_and_or, not_le, or_comm (a := host.config.mtu.val < 1280), or_assoc]
    · obtain ⟨rfl, rfl⟩ := table.kept no; rw [none no]
  | leave6 group =>
    obtain ⟨answer, groups, len, table, leave⟩ := host_leave6 mem host tables.room6 group
    obtain ⟨reports_, run, none, last, places, due⟩ := on_host tables (call := .leave6 group) table.run_eq rfl ⟨leave, rfl⟩
      fun no => by obtain ⟨rfl, rfl⟩ := table.kept no; rfl
    refine ⟨answer, _, run, leave_refused (reportable := fun g : U128 => mldReportableGroup g.bv) leave tables.reported6,
      ⟨leave, rfl⟩, fun no => ?_, last, rfl, tables.room4, table.len_le, tables.reported4,
      leave_reported (reportable := fun g : U128 => mldReportableGroup g.bv) leave tables.reported6, places, due⟩
    obtain ⟨rfl, rfl⟩ := table.kept no; rw [none no]

end IpLayerTop
