import StackProofs.Top.Glue.PollTcpTableRanPull
import StackProofs.Top.Glue.PollTcpTableHostKept
import FictionetStack.Groups.sockets_InvalidHandle
import FictionetStack.Groups.sockets_tcp_TcpSockets_leave
import FictionetStack.Groups.sockets_tcp_TcpSockets_name_at
import FictionetStack.Groups.sockets_tcp_TcpSockets_free_if_settled
import FictionetStack.Groups.sockets_tcp_TcpSockets_release

/-! # `close`, `abort`, `remove_tcp` and `release_tcp` as host calls -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {udp : sockets.UdpMemory UM UE U P Rows Addr}
  {laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst} {mtu : U32}

local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

private theorem tcp_free_if_settled_ran (law : RowsLawful TcpRows) {ts ts' : TcpSocks} {at_ : Usize}
    (run : sockets.tcp.TcpSockets.free_if_settled tcp ts at_ = ok ts') : TcpTableRan tcp laws mtu ts ts' := by
  unfold sockets.tcp.TcpSockets.free_if_settled at run
  obtain ⟨⟨_, ts1⟩, pulled, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨⟨_, host⟩, settle, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  have ran : TcpTableRan tcp laws mtu ts { ts1 with host } :=
    (tcp_pull_reports_ran law pulled).trans (.of_settle settle)
  split at run
  · obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    obtain ⟨⟨found, _⟩, _, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    cases found <;> (cases Library.ok_inj run; exact ran.then_host rfl)
  · cases Library.ok_inj run; exact ran

private theorem tcp_remove_ran (law : RowsLawful TcpRows) {ts ts' : TcpSocks} {at_ : Usize}
    (run : sockets.tcp.TcpSockets.remove tcp ts at_ = ok ts') : TcpTableRan tcp laws mtu ts ts' := by
  unfold sockets.tcp.TcpSockets.remove at run
  obtain ⟨⟨aborted, host⟩, abort, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨⟨host1, _⟩, answer, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  have same : host1 = host := by cases aborted <;> exact (Library.ok_pair_inj answer).1.symm
  subst host1
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨ts1, left, run⟩ := Library.bind_ok_inv run
  have ran : TcpTableRan tcp laws mtu ts { ts with host } := .of_abort_at law abort
  exact (ran.then_host (by simpa using tcp_leave_host left)).trans (tcp_free_if_settled_ran law run)

/-- `close` makes the host's CLOSE, or none for a handle the table does not know. -/
theorem public_tcp_close_ran (law : RowsLawful TcpRows) {ts ts' : TcpSocks} {h : sockets.TcpHandle}
    {result : core.result.Result Unit sockets.InvalidHandle}
    (run : sockets.tcp_calls.TcpSockets.close tcp ts h = ok (result, ts')) : TcpTableRan tcp laws mtu ts ts' := by
  unfold sockets.tcp_calls.TcpSockets.close at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨found, _, run⟩ := Library.bind_ok_inv run
  cases found with
  | Break _ =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact .refl _
  | Continue _ =>
    obtain ⟨ts1, dropped, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨closed, host⟩, close, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    have ran : TcpTableRan tcp laws mtu ts { ts1 with host } :=
      (TcpTableRan.of_host (tcp_drop_room_host dropped)).trans (.of_close_at law close)
    cases closed with
    | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact ran
    | some answer =>
      obtain ⟨⟨host1, _⟩, said, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      have same : host1 = host := by
        cases answer with
        | Ok _ => exact (Library.ok_pair_inj said).1.symm
        | Err _ =>
          obtain ⟨_, _, said⟩ := Library.bind_ok_inv said
          exact (Library.ok_pair_inj said).1.symm
      subst host1
      split at run
      · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact ran
      · obtain ⟨_, mark, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
        exact ran.then_host (by simpa using tcp_mark_input_host mark)

/-- `abort` makes the host's ABORT, or none for a handle the table does not know. -/
theorem public_tcp_abort_ran (law : RowsLawful TcpRows) {ts ts' : TcpSocks} {h : sockets.TcpHandle}
    {result : core.result.Result Unit sockets.InvalidHandle}
    (run : sockets.tcp_calls.TcpSockets.abort tcp ts h = ok (result, ts')) : TcpTableRan tcp laws mtu ts ts' := by
  unfold sockets.tcp_calls.TcpSockets.abort at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨found, _, run⟩ := Library.bind_ok_inv run
  cases found with
  | Break _ =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact .refl _
  | Continue _ =>
    obtain ⟨ts1, dropped, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨aborted, host⟩, abort, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    obtain ⟨⟨host1, _⟩, answer, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    have same : host1 = host := by cases aborted <;> exact (Library.ok_pair_inj answer).1.symm
    subst host1
    have ran : TcpTableRan tcp laws mtu ts { ts1 with host } :=
      (TcpTableRan.of_host (tcp_drop_room_host dropped)).trans (.of_abort_at law abort)
    split at run
    · obtain ⟨_, mark, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      exact ran.then_host (by simpa using tcp_mark_input_host mark)
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact ran

/-- `remove_tcp` makes ABORT, then takes the reports and settles the row. -/
theorem public_tcp_remove_ran (law : RowsLawful TcpRows) {ss ss' : Socks} {h : sockets.TcpHandle}
    {result : core.result.Result Unit sockets.InvalidHandle}
    (run : sockets.SocketSet.remove_tcp tcp udp ss h = ok (result, ss')) : TcpTableRan tcp laws mtu ss.tcp ss'.tcp := by
  unfold sockets.SocketSet.remove_tcp at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨found, _, run⟩ := Library.bind_ok_inv run
  cases found with
  | Break _ =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact .refl _
  | Continue _ =>
    obtain ⟨_, removed, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    exact tcp_remove_ran law removed

/-- `release_tcp` makes the host's RELEASE. One the host refuses goes on as `remove_tcp`. -/
theorem public_tcp_release_ran (law : RowsLawful TcpRows) {ss ss' : Socks} {h : sockets.TcpHandle}
    {result : core.result.Result Unit sockets.InvalidHandle}
    (run : sockets.SocketSet.release_tcp tcp udp ss h = ok (result, ss')) : TcpTableRan tcp laws mtu ss.tcp ss'.tcp := by
  unfold sockets.SocketSet.release_tcp at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨found, _, run⟩ := Library.bind_ok_inv run
  cases found with
  | Break _ =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact .refl _
  | Continue _ =>
    obtain ⟨_, released, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    unfold sockets.tcp.TcpSockets.release at released
    obtain ⟨named, _, released⟩ := Library.bind_ok_inv released
    obtain ⟨⟨ts1, _⟩, step, released⟩ := Library.bind_ok_inv released
    simp only [Std.uncurry_apply_pair] at released
    have ran : TcpTableRan tcp laws mtu ss.tcp ts1 := by
      cases named with
      | none => obtain ⟨rfl, _⟩ := Library.ok_pair_inj step; exact .refl _
      | some nm =>
        obtain ⟨⟨_, _⟩, call, step⟩ := Library.bind_ok_inv step
        simp only [Std.uncurry_apply_pair] at step
        obtain ⟨_, _, step⟩ := Library.bind_ok_inv step
        obtain ⟨rfl, _⟩ := Library.ok_pair_inj step
        exact .of_host_call (call := .Release nm) ⟨nofun, nofun⟩ nofun call
    split at released
    · exact ran.then_host (by simpa using tcp_leave_host released)
    · exact ran.trans (tcp_remove_ran law released)

#print axioms public_tcp_close_ran
#print axioms public_tcp_abort_ran
/-- `remove_tcp` changes the TCP table alone. -/
theorem tcp_remove_only {ss ss' : Socks} {h : sockets.TcpHandle} {result : core.result.Result Unit sockets.InvalidHandle}
    (run : sockets.SocketSet.remove_tcp tcp udp ss h = ok (result, ss')) : ss' = { ss with tcp := ss'.tcp } := by
  unfold sockets.SocketSet.remove_tcp at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨found, _, run⟩ := Library.bind_ok_inv run
  cases found with
  | Break _ =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; rfl
  | Continue _ =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; rfl

/-- `release_tcp` changes the TCP table alone. -/
theorem tcp_release_only {ss ss' : Socks} {h : sockets.TcpHandle} {result : core.result.Result Unit sockets.InvalidHandle}
    (run : sockets.SocketSet.release_tcp tcp udp ss h = ok (result, ss')) : ss' = { ss with tcp := ss'.tcp } := by
  unfold sockets.SocketSet.release_tcp at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨found, _, run⟩ := Library.bind_ok_inv run
  cases found with
  | Break _ =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; rfl
  | Continue _ =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; rfl

#print axioms public_tcp_remove_ran
#print axioms public_tcp_release_ran

end StackGlue.Poll
