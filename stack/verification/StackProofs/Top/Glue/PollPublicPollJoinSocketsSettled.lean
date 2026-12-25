import StackProofs.Top.Glue.PollNetTraceTcpFrame
import StackProofs.Top.Glue.PollClosingSweepRows
import StackProofs.Top.Glue.PollNetTraceStepQuietPollCore
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressGuardedPullAllTcp

/-! # The closing sweep as host calls on the TCP layer -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

open Machines.Storage (RowsAgree)

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable {mem : fictionet_layer_tcp.memory.Memory TM B G C O} {laws : TcpLayerTopInv.TcpStorageLaws mem} {mtu : U32}
  {opens : Usize → Prop} {timed : Bool}

/-- The host calls that pulls of reports are. -/
def pullCalls (reports : List (layer.Pulled TcpNotice)) : List (TcpSettleCall × TcpSettleAnswer) :=
  reports.map fun report => (.inr (.inr ()), .inr (.inr report))

/-- The host calls that settlements of rows are. -/
def settleCalls (settled : List Usize) : List (TcpSettleCall × TcpSettleAnswer) :=
  settled.map fun at_ => (.inr (.inl at_), .inr (.inl true))

/-- A settlement and a pull of a report are calls the program does not make. -/
private theorem no_user_of_inr {calls : List (TcpSettleCall × TcpSettleAnswer)}
    (inner : ∀ call ∈ calls, ∃ q a, call = (.inr q, .inr a)) : ∀ e ∈ tcpHostEvents calls, ¬ TcpUserEvent e := by
  intro e here
  obtain ⟨_, mine, here⟩ := List.mem_flatMap.mp here
  obtain ⟨_, _, rfl⟩ := inner _ mine
  rcases List.mem_pair.mp here with rfl | rfl <;> exact id

theorem pullCalls_no_user (reports : List (layer.Pulled TcpNotice)) :
    ∀ e ∈ tcpHostEvents (pullCalls reports), ¬ TcpUserEvent e :=
  no_user_of_inr fun _ here => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp here; exact ⟨_, _, rfl⟩

theorem settleCalls_no_user (settled : List Usize) : ∀ e ∈ tcpHostEvents (settleCalls settled), ¬ TcpUserEvent e :=
  no_user_of_inr fun _ here => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp here; exact ⟨_, _, rfl⟩

/-- Each pull of a report is a host call, at the time of the pulls. -/
theorem TcpPullSteps.hostRan {now : U64} {a b : fictionet_layer_tcp.Tcp TM B G C O} {reports}
    (steps : TcpPullSteps mem now a reports b) : TcpHostRan mem laws mtu opens timed now a (pullCalls reports) b := by
  induction steps with
  | nil s => exact .nil s
  | cons read _ ih =>
    refine .call trivial trivial ?_ ih
    dsimp only [tcpTakesOf] at read
    simp [read]

/-- A settlement takes no time: it is a host call at any. -/
theorem TcpSettleSteps.hostRan (now : U64) {a b : fictionet_layer_tcp.Tcp TM B G C O} {settled : List Usize}
    (steps : TcpSettleSteps mem a settled b) :
    TcpHostRan mem laws mtu opens timed now a (settleCalls settled) b := by
  induction steps with
  | nil s => exact .nil s
  | cons read _ ih => exact .call trivial trivial (by simp [read]) ih

/-- Pulls that gave a report gave something before the pull that gave nothing. -/
theorem pullCalls_tell {S : Type} {reads : List (TcpNotice × S)}
    (tells : ∃ call ∈ pullCalls (reads.map (fun r => .Up r.1) ++ [.Nothing]), TellsReport (.up (.answer call.2))) :
    reads ≠ [] := by
  rintro rfl
  obtain ⟨_, here, report⟩ := tells
  obtain rfl := List.mem_singleton.mp here
  exact report

end StackGlue.Poll
