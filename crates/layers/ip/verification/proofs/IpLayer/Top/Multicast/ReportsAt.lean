import IpLayer.Effect.Settled.Host
import IpLayer.Effect.Host.Front
import IpLayer.Effect.Ip.Emit
import IpLayer.Top.Multicast.CallAnswers

/-! # The reports a host still has to send, from call to call

`ReportsAt host due` says that `due` are the group calls whose report `host` still has to send, in order, and that every one of them
can go. A call that leaves the groups and the reports leaves it; a group call puts its report last; `emit` and `unsent` take the
first away. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip FictionetSpec.Ip IpLayerHost IpLayerMulticast IpLayerReports

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

local notation "HostState" => Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "Mem" => memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6

/-- The call is about an IPv6 group. -/
def MulticastCall.IsV6 (call : MulticastCall) : Prop := call.names.1 = true

/-- The calls `due` are those whose report `host` still has to send. A host with IPv6 groups, joined or left, is on a link that
carries IPv6. -/
structure ReportsAt (host : HostState) (due : List MulticastCall) : Prop where
  reports : dueOf host.reports = due
  tables : GroupTables host
  carried : groups6Of host ≠ [] ∨ (∃ call ∈ due, call.IsV6) → 1280 ≤ host.config.mtu.val

/-- What `ReportsAt` reads of a host. -/
def groupsRead (host : HostState) :=
  (host.config.mtu, host.groups4, host.groups4_len, host.groups6, host.groups6_len, host.reports)

theorem _root_.IpEffect.SameSettled.groupsRead {host after : HostState} (same : IpEffect.SameSettled host after) :
    groupsRead after = IpLayerTop.groupsRead host := by
  simp only [IpEffect.SameSettled, IpEffect.settled, Prod.mk.injEq] at same
  simp only [IpLayerTop.groupsRead, same]

theorem reports_of_groupsRead {host after : HostState} (same : groupsRead after = groupsRead host) :
    after.reports = host.reports := congrArg (·.2.2.2.2.2) same

/-- A step that leaves the groups and the reports. -/
theorem ReportsAt.kept {host after : HostState} {due : List MulticastCall} (at_ : ReportsAt host due)
    (same : groupsRead after = groupsRead host) : ReportsAt after due := by
  simp only [groupsRead, Prod.mk.injEq] at same
  obtain ⟨mtu, groups4, len4, groups6, len6, reports⟩ := same
  obtain ⟨due_, ⟨room4, room6, reported4, reported6, places, held⟩, carried⟩ := at_
  constructor
  · rw [reports, due_]
  · constructor <;> simpa only [groups4Of, groups6Of, groups4, len4, groups6, len6, reports]
  · simpa only [groups6Of, groups6, len6, mtu]

/-- A host in no group, with no report due. -/
theorem ReportsAt.none {host : HostState} (none4 : host.groups4_len.val = 0) (none6 : host.groups6_len.val = 0)
    (none_ : host.reports.len.val = 0) : ReportsAt host [] where
  reports := by simp [dueOf, firstCalls, none_]
  tables := .of_none none4 none6 none_
  carried := by simp [groups6Of, none6]

theorem ReportsAt.none_due {host : HostState} {due : List MulticastCall} (at_ : ReportsAt host due)
    (none_ : host.reports.len = 0#usize) : due = [] := by
  rw [← at_.reports]; simp [dueOf, firstCalls, none_]

/-- With a packet that goes, or is given up, the first report is due no longer. -/
theorem ReportsAt.gone {host after : HostState} {due : List MulticastCall} (at_ : ReportsAt host due)
    (gone : IpEffect.FrontGone host after) (same : IpEffect.SameSettled { host with reports := after.reports } after) :
    ReportsAt after due.tail := by
  obtain ⟨-, drop, -⟩ | ⟨none_, reports⟩ := gone
  · obtain ⟨_, ran, places, first⟩ := drop_first_spec at_.tables.places
    cases Library.ok_inj (drop.symm.trans ran)
    rw [at_.reports] at first
    refine .kept (host := { host with reports := after.reports }) ⟨first, ?_, fun some_ => at_.carried ?_⟩ same.groupsRead
    · exact { at_.tables with places, due := by rw [first, ← at_.reports]; exact at_.tables.due.tail }
    · exact some_.imp id fun ⟨call, inside, six⟩ => ⟨call, List.mem_of_mem_tail inside, six⟩
  · obtain rfl := at_.none_due none_
    rw [reports] at same
    exact at_.kept same.groupsRead

/-- **A group call**, whatever it answers: its report is due after the others when it answers true. -/
theorem ReportsAt.called {host after : HostState} {due : List MulticastCall} {call : MulticastCall} {answer : Bool}
    (at_ : ReportsAt host due) (answers : GroupCallAnswers host call answer after) :
    ReportsAt after (if answer then call.reportedLast due else due) := by
  cases answer with
  | false => cases answers.kept rfl; exact at_
  | true =>
    have reports := answers.reported rfl
    rw [at_.reports] at reports
    refine ⟨reports, answers.tables, fun some_ => ?_⟩
    have mtu : after.config = host.config := by rw [answers.others]
    rw [mtu]
    by_contra narrow
    have none_ := mt at_.carried narrow
    simp only [not_or, not_not, not_exists, not_and] at none_
    obtain ⟨old6, others⟩ := none_
    have groups := answers.groups
    have six : ¬ call.IsV6 := by
      cases call with
      | join4 | leave4 => simp [MulticastCall.IsV6, MulticastCall.names]
      | join6 =>
        obtain ⟨join, -⟩ := groups
        generalize groups6Of after = new at join
        cases join with
        | already yes _ | added yes _ _ _ => exact absurd yes.1 narrow
      | leave6 =>
        obtain ⟨leave, -⟩ := groups
        rw [old6] at leave
        generalize groups6Of after = new at leave
        cases leave with
        | removed _ before after _ _ split _ => simp at split
    rcases some_ with some_ | ⟨other, inside, isSix⟩
    · refine some_ ?_
      cases call with
      | join4 | leave4 => rw [groups.2, old6]
      | join6 | leave6 => exact absurd rfl six
    · rcases List.mem_append.mp inside with old | new
      · exact others other (List.mem_of_mem_filter old) isSix
      · exact six (List.mem_singleton.mp new ▸ isSix)

theorem ReportsAt.reportable {host : HostState} {due : List MulticastCall} (at_ : ReportsAt host due) {call : MulticastCall}
    (inside : call ∈ due) : call.Reportable := at_.tables.due.reportable call (at_.reports ▸ inside)

/-- Every report due can be made, and the link carries it. -/
theorem ReportsAt.fits {host : HostState} {due : List MulticastCall} (at_ : ReportsAt host due)
    (floor : 68 ≤ host.config.mtu.val) (addrs4 : List Cidr4) (addrs6 : List Cidr6) {call : MulticastCall}
    (inside : call ∈ due) : (call.frameFrom addrs4 addrs6).bytes.length ≤ host.config.mtu.val := by
  cases call with
  | join4 | leave4 =>
    simp only [MulticastCall.frameFrom, MulticastCall.octetsFrom, igmpPacket_length]; omega
  | join6 | leave6 =>
    have := at_.carried (.inr ⟨_, inside, rfl⟩)
    simp only [MulticastCall.frameFrom, MulticastCall.octetsFrom, mldPacket_length]; omega

end IpLayerTop
