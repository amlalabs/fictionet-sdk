import StackProofs.Top.Glue.PollNetTraceStepQuietPollCore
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

variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Mem" => tcp.fictionet_layer_tcpmemoryMemoryInst

/-- The sweep at the end of a poll: host calls alone, at the clock of the TCP table, and nothing outside the
TCP table. It answers true when a mark was set or a call gave a report. -/
theorem finish_egress_poll_ran (laws : TcpLayerTopInv.TcpStorageLaws Mem) (mtu : U32) {ss out : Socks} {swept : Bool}
    (run : sockets.upper.SocketSet.finish_egress_poll tcp udp ss = ok (swept, out)) :
    out = { ss with tcp := out.tcp, arrived_changed := false } ∧
      ∃ calls, TcpHostRan Mem laws mtu opens timed ss.tcp.now ss.tcp.host calls out.tcp.host ∧
        (∀ e ∈ tcpHostEvents calls, ¬ TcpUserEvent e) ∧
        (SocketsMarked ss ∨ (∃ call ∈ calls, TellsReport (.up (.answer call.2))) → swept = true) := by
  unfold sockets.upper.SocketSet.finish_egress_poll at run
  cases touched : ss.tcp.touched with
  | false =>
    rw [touched, ite_eq_right Bool.false_ne_true] at run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
    exact ⟨rfl, [], .nil _, List.forall_mem_nil _, by simp [SocketsMarked, touched]⟩
  | true =>
    rw [touched, ite_eq_left rfl] at run
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    cases pending : ss.tcp.pending with
    | false =>
      rw [pending, ite_eq_right Bool.false_ne_true] at run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
      exact ⟨rfl, [], .nil _, List.forall_mem_nil _, by simp +contextual [SocketsMarked, or_imp]⟩
    | true =>
      rw [pending, ite_eq_left rfl] at run
      obtain ⟨⟨told, ts⟩, settle, run⟩ := Library.bind_ok_inv run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
      refine ⟨rfl, ?_⟩
      obtain ⟨left, _, sweep, _, last⟩ := StackEffect.tcpSockets_settle_pending_iff.mp settle
      obtain ⟨_, _, pull, _, walk⟩ := StackEffect.tcpSockets_sweep_leaving_iff.mp sweep
      obtain ⟨reads, _, some_, _, pulls⟩ := tcp_pull_report_reads tcp pull
      obtain ⟨_, _, settles, agree, _⟩ := tcp_swept_rows laws.rows (Machines.Storage.RowsAgree.refl _ _) walk
      have host : ts.host = left.host := by
        rcases last with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
      refine ⟨_, host ▸ (pulls.hostRan.trans (settles.hostRan ss.tcp.now)).trans (.rows agree (.nil _)), ?_, ?_⟩
      · rw [List.append_nil, tcpHostEvents, List.flatMap_append]
        exact List.forall_mem_append.mpr ⟨pullCalls_no_user _, settleCalls_no_user _⟩
      rintro ((mark | ⟨_, mark⟩) | ⟨call, here, report⟩)
      · simp [mark]
      · simp [mark]
      · rcases List.mem_append.mp ((List.append_nil _) ▸ here) with here | here
        · have := pullCalls_tell ⟨call, here, report⟩
          simp [some_, this]
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp here
          cases report

#print axioms finish_egress_poll_ran

end StackGlue.Poll
