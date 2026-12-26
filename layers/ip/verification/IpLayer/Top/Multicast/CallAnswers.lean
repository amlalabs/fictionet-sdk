import IpLayer.Inv.IpInv
import IpLayer.Top.Multicast.Group4Calls
import IpLayer.Top.Multicast.Group6Calls

/-! # When a call that joins or leaves a multicast group answers false

`group_call_answers`: a join answers false when the group is one no host reports, when IP is in
eight other groups of the family, or, for an IPv6 group, on a link under 1280 octets; a leave
answers false when IP is not in the group. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip FictionetSpec.Ip IpLayerHost IpLayerMulticast

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

local notation "HostState" => Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "Mem" => memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6

/-- The call on IP's host. -/
def MulticastCall.onHost (mem : Mem) (host : HostState) : MulticastCall → Result (Bool × HostState)
  | .join4 group => Host.join_group4 mem host group
  | .leave4 group => Host.leave_group4 mem host group
  | .join6 group => Host.join_group6 mem host group
  | .leave6 group => Host.leave_group6 mem host group

/-- The IPv4 groups `host` is in. -/
def groups4Of (host : HostState) : List U32 := host.groups4.val.take host.groups4_len.val

/-- The IPv6 groups `host` is in. -/
def groups6Of (host : HostState) : List U128 := host.groups6.val.take host.groups6_len.val

/-- The two group tables of a host that only joins and leaves changed: at most eight groups of each
family, each one a host reports (RFC 2236 6, RFC 3810 6). -/
structure GroupTables (host : HostState) : Prop where
  room4 : host.groups4_len.val ≤ 8
  room6 : host.groups6_len.val ≤ 8
  reported4 : ∀ group ∈ groups4Of host, igmpReportableGroup group.bv
  reported6 : ∀ group ∈ groups6Of host, mldReportableGroup group.bv

/-- A host in no group has such tables. -/
theorem GroupTables.of_none {host : HostState} (none4 : host.groups4_len.val = 0)
    (none6 : host.groups6_len.val = 0) : GroupTables host where
  room4 := by omega
  room6 := by omega
  reported4 := by simp [groups4Of, none4]
  reported6 := by simp [groups6Of, none6]

/-- A host that IP's invariant holds of has such tables. -/
theorem GroupTables.of_inv {mem : Mem} {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32}
    {g6 : List U128} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Host.Whole.State}
    (inv : IpLayerSend.IpInv0 mem c e4 e6 g4 g6 s q) : GroupTables s.host where
  room4 := inv.groups4Len
  room6 := inv.groups6Len
  reported4 group inside := by
    obtain ⟨multicast, other⟩ := inv.cfgOk.groups4_ok group (inv.groups4Take ▸ inside)
    exact ⟨multicast, fun same => other (UScalar.eq_of_val_eq (congrArg BitVec.toNat same))⟩
  reported6 group inside := by
    obtain ⟨multicast, wide, other, -⟩ := inv.cfgOk.groups6_ok group (inv.groups6Take ▸ inside)
    refine ⟨decide_eq_true multicast, fun same => other (UScalar.eq_of_val_eq ?_), wide⟩
    rw [IpEffect.mld_ALL_NODES_eq]
    exact congrArg BitVec.toNat same

/-- What a group call answers and leaves. -/
structure GroupCallAnswers (host : HostState) (call : MulticastCall) (answer : Bool) (after : HostState) :
    Prop where
  /-- When it answers false. -/
  refused : answer = false ↔ match call with
    | .join4 group => ¬ igmpReportableGroup group.bv ∨ (group ∉ groups4Of host ∧ 8 ≤ (groups4Of host).length)
    | .join6 group => ¬ mldReportableGroup group.bv ∨ host.config.mtu.val < 1280 ∨
        (group ∉ groups6Of host ∧ 8 ≤ (groups6Of host).length)
    | .leave4 group => group ∉ groups4Of host
    | .leave6 group => group ∉ groups6Of host
  /-- The groups after it. -/
  groups : call.Tables host.config.mtu (groups4Of host) (groups6Of host) answer (groups4Of after) (groups6Of after)
  /-- A call that answers false changes nothing. -/
  kept : answer = false → after = host
  /-- Nothing but the group tables changes. -/
  others : after = { host with
    groups4 := after.groups4, groups4_len := after.groups4_len
    groups6 := after.groups6, groups6_len := after.groups6_len }
  tables : GroupTables after

private theorem join_refused {α : Type} {reportable : Prop} {group : α} {old new : List α} {answer : Bool}
    (join : GroupJoin reportable group 8 old answer new) :
    answer = false ↔ ¬ reportable ∨ (group ∉ old ∧ 8 ≤ old.length) := by
  cases join with
  | notReportable no => simp [no]
  | tableFull yes absent full => simp [absent, full]
  | already yes held => simp [yes, held]
  | added yes absent space => simp [yes, absent, space]

private theorem leave_refused {α : Type} {reportable : α → Prop} {group : α} {old new : List α} {answer : Bool}
    (leave : GroupLeave (reportable group) group old answer new) (reported : ∀ g ∈ old, reportable g) :
    answer = false ↔ group ∉ old := by
  cases leave with
  | notReportable no => simpa using fun held => no (reported group held)
  | absent yes absent => simp [absent]
  | removed yes before after last first split lastEq => simp [split]

private theorem join_reported {α : Type} {reportable : α → Prop} {able : Prop} {group : α} {old new : List α}
    {answer : Bool} (join : GroupJoin able group 8 old answer new) (may : able → reportable group)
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

/-- Every group call of a host whose tables only such calls changed answers, false exactly for the
reasons `GroupCallAnswers.refused` names, and leaves such tables. -/
theorem group_call_answers (mem : Mem) {host : HostState} (tables : GroupTables host) (call : MulticastCall) :
    ∃ answer after, call.onHost mem host = ok (answer, after) ∧ GroupCallAnswers host call answer after := by
  cases call with
  | join4 group =>
    obtain ⟨answer, groups, len, table, join⟩ := host_join4 mem host tables.room4 group
    refine ⟨answer, _, table.run_eq, join_refused join, ⟨join, rfl⟩, fun no => ?_, rfl, ?_⟩
    · obtain ⟨rfl, rfl⟩ := table.kept no; rfl
    · exact ⟨table.len_le, tables.room6,
        join_reported (reportable := fun g : U32 => igmpReportableGroup g.bv) join id tables.reported4,
        tables.reported6⟩
  | leave4 group =>
    obtain ⟨answer, groups, len, table, leave⟩ := host_leave4 mem host tables.room4 group
    refine ⟨answer, _, table.run_eq,
      leave_refused (reportable := fun g : U32 => igmpReportableGroup g.bv) leave tables.reported4,
      ⟨leave, rfl⟩, fun no => ?_, rfl, ?_⟩
    · obtain ⟨rfl, rfl⟩ := table.kept no; rfl
    · exact ⟨table.len_le, tables.room6,
        leave_reported (reportable := fun g : U32 => igmpReportableGroup g.bv) leave tables.reported4,
        tables.reported6⟩
  | join6 group =>
    obtain ⟨answer, groups, len, table, join⟩ := host_join6 mem host tables.room6 group
    refine ⟨answer, _, table.run_eq, (join_refused join).trans ?_, ⟨join, rfl⟩, fun no => ?_, rfl, ?_⟩
    · show _ ↔ ¬ mldReportableGroup group.bv ∨ host.config.mtu.val < 1280 ∨
        (group ∉ groups6Of host ∧ 8 ≤ (groups6Of host).length)
      unfold groups6Of
      rw [not_and_or, not_le, or_comm (a := host.config.mtu.val < 1280), or_assoc]
    · obtain ⟨rfl, rfl⟩ := table.kept no; rfl
    · exact ⟨tables.room4, table.len_le, tables.reported4,
        join_reported (reportable := fun g : U128 => mldReportableGroup g.bv) join And.right tables.reported6⟩
  | leave6 group =>
    obtain ⟨answer, groups, len, table, leave⟩ := host_leave6 mem host tables.room6 group
    refine ⟨answer, _, table.run_eq,
      leave_refused (reportable := fun g : U128 => mldReportableGroup g.bv) leave tables.reported6,
      ⟨leave, rfl⟩, fun no => ?_, rfl, ?_⟩
    · obtain ⟨rfl, rfl⟩ := table.kept no; rfl
    · exact ⟨tables.room4, table.len_le, tables.reported4,
        leave_reported (reportable := fun g : U128 => mldReportableGroup g.bv) leave tables.reported6⟩


end IpLayerTop
