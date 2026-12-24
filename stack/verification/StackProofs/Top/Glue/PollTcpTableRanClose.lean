import StackProofs.Top.Glue.PollTcpTableRanPull
import StackProofs.Top.Glue.PollTcpTableHostKept
import TcpLayer.Top.Calls.HostAnswers
import FictionetStack.Groups.sockets_InvalidHandle
import FictionetStack.Groups.sockets_tcp_TcpSockets_leave
import FictionetStack.Groups.sockets_tcp_TcpSockets_name_at
import FictionetStack.Groups.sockets_tcp_TcpSockets_free_if_settled
import FictionetStack.Groups.sockets_tcp_TcpSockets_release
import StackProofs.Effect.Sockets.Close
import FictionetStack.Groups.sockets_SocketSet_remove_tcp
import FictionetStack.Groups.sockets_tcp_TcpSockets_remove
import FictionetStack.Groups.sockets_SocketSet_release_tcp
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_abort
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_close

/-! # `close`, `abort`, `remove_tcp` and `release_tcp` as host calls -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {udp : sockets.UdpMemory UM UE U P Rows Addr}
  {laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst} {mtu : U32} {opens : Usize → Prop}
    {timed : Bool}

local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

local notation "HostCalls" => List (TcpLayerTopJoin.TcpSettleCall × TcpLayerTopJoin.TcpSettleAnswer)

variable (tcp) in
/-- The host calls of `free_if_settled`: those of `pull_reports` at the clock of the table, then the one
settle at the place, with the answer the host gave. -/
def tcpFreeIfSettledCalls (ts : TcpSocks) (at_ : Usize) : Result HostCalls := do
  let pulls ← tcpPullCalls tcp ts.now ts
  let pulled ← sockets.tcp.TcpSockets.pull_reports tcp ts ts.now
  let settled ← Tcp.settle tcp.fictionet_layer_tcpmemoryMemoryInst pulled.2.host at_
  ok (pulls ++ [(.inr (.inl at_), .inr (.inl settled.1))])

/-- `free_if_settled` makes the host calls `tcpFreeIfSettledCalls` names. -/
theorem tcp_free_if_settled_calls {ts ts' : TcpSocks} {at_ : Usize}
    (run : sockets.tcp.TcpSockets.free_if_settled tcp ts at_ = ok ts') :
    ∃ calls, tcpFreeIfSettledCalls tcp ts at_ = ok calls ∧ TcpTableRanCalls tcp laws mtu (fun _ => True) timed ts calls ts' := by
  unfold sockets.tcp.TcpSockets.free_if_settled at run
  obtain ⟨⟨_, ts1⟩, pulled, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨⟨settled, host⟩, settle, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨pulls, named, pullRan⟩ := tcp_pull_reports_calls (laws := laws) (mtu := mtu) pulled
  have ran : TcpTableRanCalls tcp laws mtu (fun _ => True) timed ts (pulls ++ [(.inr (.inl at_), .inr (.inl settled))])
    { ts1 with host } :=
    pullRan.trans (.of_settle trivial settle)
  have calls : tcpFreeIfSettledCalls tcp ts at_ = ok (pulls ++ [(.inr (.inl at_), .inr (.inl settled))]) := by
    simp only [tcpFreeIfSettledCalls, named, pulled, settle, Std.bind_ok]
  split at run
  · obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    obtain ⟨⟨found, _⟩, _, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    cases found <;> (cases Library.ok_inj run; exact ⟨_, calls, ran.then_host rfl⟩)
  · cases Library.ok_inj run; exact ⟨_, calls, ran⟩

variable (tcp) in
/-- The host calls of `remove`: the ABORT at the place, at the clock of the table, then those of
`free_if_settled` on the table `leave` left. -/
def tcpRemoveCalls (ts : TcpSocks) (at_ : Usize) : Result HostCalls := do
  let call ← tcpAbortAtCall tcp ts.host ts.now at_
  let aborted ← stream.Tcp.abort_at tcp.fictionet_layer_tcpmemoryMemoryInst ts.host ts.now at_
  let left ← sockets.tcp.TcpSockets.leave tcp
    { ts with host := aborted.2, called := aborted.1.getD false || ts.called } at_
  let rest ← tcpFreeIfSettledCalls tcp left at_
  ok (call :: rest)

/-- `remove` makes the host calls `tcpRemoveCalls` names. -/
theorem tcp_remove_calls (law : RowsLawful TcpRows) {ts ts' : TcpSocks} {at_ : Usize}
    (run : sockets.tcp.TcpSockets.remove tcp ts at_ = ok ts') :
    ∃ calls, tcpRemoveCalls tcp ts at_ = ok calls ∧ TcpTableRanCalls tcp laws mtu (fun _ => True) timed ts calls ts' := by
  unfold sockets.tcp.TcpSockets.remove at run
  obtain ⟨⟨aborted, host⟩, abort, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨⟨host1, flag⟩, answer, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨b1, called, run⟩ := Library.bind_ok_inv run
  have shape : host1 = host ∧ b1 = (aborted.getD false || ts.called) := by
    cases aborted with
    | none =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj answer)
      simp only [Bool.false_eq_true, ↓reduceIte] at called
      cases Library.ok_inj called
      exact ⟨rfl, by simp⟩
    | some did =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj answer)
      cases did with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at called
        cases Library.ok_inj called
        exact ⟨rfl, by simp⟩
      | true =>
        simp only [↓reduceIte] at called
        cases Library.ok_inj called
        exact ⟨rfl, by simp⟩
  obtain ⟨rfl, rfl⟩ := shape
  obtain ⟨ts1, left, run⟩ := Library.bind_ok_inv run
  obtain ⟨call, named, aborted_⟩ := TcpTableRanCalls.of_abort_at (laws := laws) (mtu := mtu) (one := ts)
    (two := { ts with host := host1 }) law abort
  obtain ⟨rest, restNamed, freed⟩ := tcp_free_if_settled_calls (laws := laws) (mtu := mtu) run
  exact ⟨call :: rest, by simp only [tcpRemoveCalls, named, abort, left, restNamed, Std.bind_ok],
    (aborted_.then_host (by simpa using tcp_leave_host left)
      ((StackEffect.ClockKept.leave_leaves rfl).of_run left)).trans freed⟩

private theorem tcp_remove_ran (law : RowsLawful TcpRows) {ts ts' : TcpSocks} {at_ : Usize}
    (run : sockets.tcp.TcpSockets.remove tcp ts at_ = ok ts') : TcpTableRan tcp laws mtu (fun _ => True) timed ts ts' := by
  obtain ⟨_, _, named⟩ := tcp_remove_calls (laws := laws) (mtu := mtu) law run
  exact named.ran

variable (tcp) in
/-- The host calls of `close`: none for a handle the table does not hold, else the one CLOSE at the
handle's place, on the host as `drop_room` left it, at the table's clock. -/
def tcpCloseCalls (ts : TcpSocks) (h : sockets.TcpHandle) :
    Result (List (TcpLayerTopJoin.TcpSettleCall × TcpLayerTopJoin.TcpSettleAnswer)) := do
  let found ← sockets.tcp.TcpSockets.row_of tcp ts h
  match found with
  | .Err _ => ok []
  | .Ok at_ =>
    let dropped ← sockets.tcp_calls.TcpSockets.drop_room tcp ts at_
    let call ← tcpCloseAtCall tcp dropped.host dropped.now at_
    ok [call]

/-- `close` makes the host calls `tcpCloseCalls` names. -/
theorem public_tcp_close_calls (law : RowsLawful TcpRows) {ts ts' : TcpSocks} {h : sockets.TcpHandle}
    {result : core.result.Result Unit sockets.tcp.CloseError}
    (run : sockets.tcp_calls.TcpSockets.close tcp ts h = ok (result, ts')) :
    ∃ calls, tcpCloseCalls tcp ts h = ok calls ∧ TcpTableRanCalls tcp laws mtu opens timed ts calls ts' := by
  cases StackEffect.close_to_run run with
  | stale row => exact ⟨[], by simp only [tcpCloseCalls, row, Std.bind_ok], .refl _⟩
  | @gone at_ dropped res host row drop close _ =>
    obtain ⟨call, named, closed⟩ := TcpTableRanCalls.of_close_at (laws := laws) (mtu := mtu) (one := dropped)
      (two := { dropped with host }) law close
    exact ⟨[call], by simp only [tcpCloseCalls, row, drop, named, Std.bind_ok],
      (TcpTableRanCalls.of_host (tcp_drop_room_host drop)
        ((StackEffect.ClockKept.drop_room_leaves rfl).of_run drop)).trans closed⟩
  | @taken at_ dropped res host row drop close _ =>
    obtain ⟨call, named, closed⟩ := TcpTableRanCalls.of_close_at (laws := laws) (mtu := mtu) (one := dropped)
      (two := { dropped with host }) law close
    exact ⟨[call], by simp only [tcpCloseCalls, row, drop, named, Std.bind_ok],
      ((TcpTableRanCalls.of_host (tcp_drop_room_host drop)
        ((StackEffect.ClockKept.drop_room_leaves rfl).of_run drop)).trans closed).then_host rfl⟩

/-- `close` makes the host's CLOSE, or none for a handle the table does not know. -/
theorem public_tcp_close_ran (law : RowsLawful TcpRows) {ts ts' : TcpSocks} {h : sockets.TcpHandle}
    {result : core.result.Result Unit sockets.tcp.CloseError}
    (run : sockets.tcp_calls.TcpSockets.close tcp ts h = ok (result, ts')) :
      TcpTableRan tcp laws mtu opens timed ts ts' := by
  obtain ⟨_, _, named⟩ := public_tcp_close_calls (laws := laws) (mtu := mtu) law run
  exact named.ran

variable (tcp) in
/-- The host calls of `abort`: none for a handle the table does not hold, else the one ABORT at the
handle's place, on the host as `drop_room` left it, at the table's clock. -/
def tcpAbortCalls (ts : TcpSocks) (h : sockets.TcpHandle) :
    Result (List (TcpLayerTopJoin.TcpSettleCall × TcpLayerTopJoin.TcpSettleAnswer)) := do
  let found ← sockets.tcp.TcpSockets.row_of tcp ts h
  let named ← core.result.Result.Insts.CoreOpsTry.branch found
  match named with
  | .Break _ => ok []
  | .Continue at_ =>
    let dropped ← sockets.tcp_calls.TcpSockets.drop_room tcp ts at_
    let call ← tcpAbortAtCall tcp dropped.host dropped.now at_
    ok [call]

/-- `abort` makes the host calls `tcpAbortCalls` names. -/
theorem public_tcp_abort_calls (law : RowsLawful TcpRows) {ts ts' : TcpSocks} {h : sockets.TcpHandle}
    {result : core.result.Result Unit sockets.InvalidHandle}
    (run : sockets.tcp_calls.TcpSockets.abort tcp ts h = ok (result, ts')) :
    ∃ calls, tcpAbortCalls tcp ts h = ok calls ∧ TcpTableRanCalls tcp laws mtu opens timed ts calls ts' := by
  unfold sockets.tcp_calls.TcpSockets.abort at run
  obtain ⟨_, row, run⟩ := Library.bind_ok_inv run
  obtain ⟨found, branch, run⟩ := Library.bind_ok_inv run
  cases found with
  | Break _ =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    exact ⟨[], by simp only [tcpAbortCalls, row, branch, Std.bind_ok], .refl _⟩
  | Continue at_ =>
    obtain ⟨ts1, dropped, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨aborted, host⟩, abort, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    obtain ⟨⟨host1, _⟩, answer, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    have same : host1 = host := by cases aborted <;> exact (Library.ok_pair_inj answer).1.symm
    subst host1
    obtain ⟨call, named, aborted_⟩ := TcpTableRanCalls.of_abort_at (laws := laws) (mtu := mtu) (one := ts1)
      (two := { ts1 with host }) law abort
    have ran : TcpTableRanCalls tcp laws mtu opens timed ts [call] { ts1 with host } :=
      (TcpTableRanCalls.of_host (tcp_drop_room_host dropped)
        ((StackEffect.ClockKept.drop_room_leaves rfl).of_run dropped)).trans aborted_
    have calls : tcpAbortCalls tcp ts h = ok [call] := by
      simp only [tcpAbortCalls, row, branch, dropped, named, Std.bind_ok]
    split at run
    · obtain ⟨_, mark, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      exact ⟨_, calls, ran.then_host (by simpa using tcp_mark_input_host mark)
        ((StackEffect.ClockKept.mark_input_leaves rfl).of_run mark)⟩
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact ⟨_, calls, ran⟩

/-- `abort` makes the host's ABORT, or none for a handle the table does not know. -/
theorem public_tcp_abort_ran (law : RowsLawful TcpRows) {ts ts' : TcpSocks} {h : sockets.TcpHandle}
    {result : core.result.Result Unit sockets.InvalidHandle}
    (run : sockets.tcp_calls.TcpSockets.abort tcp ts h = ok (result, ts')) :
      TcpTableRan tcp laws mtu opens timed ts ts' := by
  obtain ⟨_, _, named⟩ := public_tcp_abort_calls (laws := laws) (mtu := mtu) law run
  exact named.ran

variable (tcp) in
/-- The host calls of `release`: for a row with no name those of `remove`; else the RELEASE of the name,
at the clock of the table, and, when the host did not take it, those of `remove` after it. -/
def tcpReleaseCalls (ts : TcpSocks) (at_ : Usize) : Result HostCalls := do
  let named ← sockets.tcp.TcpSockets.name_at tcp ts at_
  match named with
  | none => tcpRemoveCalls tcp ts at_
  | some nm =>
    let said ← Tcp.host_call tcp.fictionet_layer_tcpmemoryMemoryInst ts.host ts.now (.Release nm)
    match said.1 with
    | .Taken => ok [(.inl (.Release nm, tcpNoOctets), .inl (said.1, []))]
    | _ => do
      let rest ← tcpRemoveCalls tcp { ts with host := said.2 } at_
      ok ((.inl (.Release nm, tcpNoOctets), .inl (said.1, [])) :: rest)

/-- `release` makes the host calls `tcpReleaseCalls` names. -/
theorem tcp_release_calls (law : RowsLawful TcpRows) {ts ts' : TcpSocks} {at_ : Usize}
    (run : sockets.tcp.TcpSockets.release tcp ts at_ = ok ts') :
    ∃ calls, tcpReleaseCalls tcp ts at_ = ok calls ∧ TcpTableRanCalls tcp laws mtu (fun _ => True) timed ts calls ts' := by
  unfold sockets.tcp.TcpSockets.release at run
  obtain ⟨named, name_, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨ts1, released⟩, step, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  cases named with
  | none =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj step)
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨calls, removed, ran⟩ := tcp_remove_calls (laws := laws) (mtu := mtu) law run
    exact ⟨calls, by simp only [tcpReleaseCalls, name_, Std.bind_ok, removed], ran⟩
  | some nm =>
    obtain ⟨⟨said, host⟩, call, step⟩ := Library.bind_ok_inv step
    simp only [Std.uncurry_apply_pair] at step
    obtain ⟨took, flag, step⟩ := Library.bind_ok_inv step
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj step)
    have asked : TcpTableRanCalls tcp laws mtu (fun _ => True) timed ts [(.inl (.Release nm, tcpNoOctets), .inl (said, []))]
        { ts with host } := .of_host_call (call := .Release nm) ⟨nofun, nofun⟩ nofun (fun _ _ => trivial) call
    cases said with
    | Taken =>
      cases Library.ok_inj flag
      simp only [↓reduceIte] at run
      exact ⟨_, by simp only [tcpReleaseCalls, name_, Std.bind_ok, call],
        asked.then_host (by simpa using tcp_leave_host run)
          ((StackEffect.ClockKept.leave_leaves rfl).of_run run)⟩
    | Named _ | Received _ | Status _ | Refused _ =>
      cases Library.ok_inj flag
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨rest, removed, ran⟩ := tcp_remove_calls (laws := laws) (mtu := mtu) law run
      refine ⟨_ :: rest, ?_, asked.trans ran⟩
      simp only [tcpReleaseCalls, name_, Std.bind_ok, call, removed]

variable (tcp) in
/-- The host calls of `remove_tcp`: none for a handle the table does not hold, else those of `remove`. -/
def tcpRemoveTcpCalls (ts : TcpSocks) (h : sockets.TcpHandle) : Result HostCalls := do
  let found ← sockets.tcp.TcpSockets.row_of tcp ts h
  let named ← core.result.Result.Insts.CoreOpsTry.branch found
  match named with
  | .Break _ => ok []
  | .Continue at_ => tcpRemoveCalls tcp ts at_

variable (tcp) in
/-- The host calls of `release_tcp`: none for a handle the table does not hold, else those of `release`. -/
def tcpReleaseTcpCalls (ts : TcpSocks) (h : sockets.TcpHandle) : Result HostCalls := do
  let found ← sockets.tcp.TcpSockets.row_of tcp ts h
  let named ← core.result.Result.Insts.CoreOpsTry.branch found
  match named with
  | .Break _ => ok []
  | .Continue at_ => tcpReleaseCalls tcp ts at_

/-- `remove_tcp` makes the host calls `tcpRemoveTcpCalls` names. -/
theorem public_tcp_remove_calls (law : RowsLawful TcpRows) {ss ss' : Socks} {h : sockets.TcpHandle}
    {result : core.result.Result Unit sockets.InvalidHandle}
    (run : sockets.SocketSet.remove_tcp tcp udp ss h = ok (result, ss')) :
    ∃ calls, tcpRemoveTcpCalls tcp ss.tcp h = ok calls ∧ TcpTableRanCalls tcp laws mtu (fun _ => True) timed ss.tcp calls
      ss'.tcp := by
  unfold sockets.SocketSet.remove_tcp at run
  obtain ⟨_, row, run⟩ := Library.bind_ok_inv run
  obtain ⟨found, branch, run⟩ := Library.bind_ok_inv run
  cases found with
  | Break _ =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    exact ⟨[], by simp only [tcpRemoveTcpCalls, row, branch, Std.bind_ok], .refl _⟩
  | Continue _ =>
    obtain ⟨_, removed, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    obtain ⟨calls, named, ran⟩ := tcp_remove_calls (laws := laws) (mtu := mtu) law removed
    exact ⟨calls, by simp only [tcpRemoveTcpCalls, row, branch, Std.bind_ok, named], ran⟩

/-- `release_tcp` makes the host calls `tcpReleaseTcpCalls` names. -/
theorem public_tcp_release_calls (law : RowsLawful TcpRows) {ss ss' : Socks} {h : sockets.TcpHandle}
    {result : core.result.Result Unit sockets.InvalidHandle}
    (run : sockets.SocketSet.release_tcp tcp udp ss h = ok (result, ss')) :
    ∃ calls, tcpReleaseTcpCalls tcp ss.tcp h = ok calls ∧ TcpTableRanCalls tcp laws mtu (fun _ => True) timed ss.tcp calls
      ss'.tcp := by
  unfold sockets.SocketSet.release_tcp at run
  obtain ⟨_, row, run⟩ := Library.bind_ok_inv run
  obtain ⟨found, branch, run⟩ := Library.bind_ok_inv run
  cases found with
  | Break _ =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    exact ⟨[], by simp only [tcpReleaseTcpCalls, row, branch, Std.bind_ok], .refl _⟩
  | Continue _ =>
    obtain ⟨_, released, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    obtain ⟨calls, named, ran⟩ := tcp_release_calls (laws := laws) (mtu := mtu) law released
    exact ⟨calls, by simp only [tcpReleaseTcpCalls, row, branch, Std.bind_ok, named], ran⟩

/-- `remove_tcp` makes ABORT, then takes the reports and settles the row. -/
theorem public_tcp_remove_ran (law : RowsLawful TcpRows) {ss ss' : Socks} {h : sockets.TcpHandle}
    {result : core.result.Result Unit sockets.InvalidHandle}
    (run : sockets.SocketSet.remove_tcp tcp udp ss h = ok (result, ss')) :
      TcpTableRan tcp laws mtu (fun _ => True) timed ss.tcp ss'.tcp := by
  obtain ⟨_, _, named⟩ := public_tcp_remove_calls (laws := laws) (mtu := mtu) law run
  exact named.ran

/-- `release_tcp` makes the host's RELEASE. One the host refuses goes on as `remove_tcp`. -/
theorem public_tcp_release_ran (law : RowsLawful TcpRows) {ss ss' : Socks} {h : sockets.TcpHandle}
    {result : core.result.Result Unit sockets.InvalidHandle}
    (run : sockets.SocketSet.release_tcp tcp udp ss h = ok (result, ss')) :
      TcpTableRan tcp laws mtu (fun _ => True) timed ss.tcp ss'.tcp := by
  obtain ⟨_, _, named⟩ := public_tcp_release_calls (laws := laws) (mtu := mtu) law run
  exact named.ran

#print axioms public_tcp_remove_calls
#print axioms public_tcp_release_calls

#print axioms public_tcp_close_calls
#print axioms public_tcp_close_ran
#print axioms public_tcp_abort_calls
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

/-! ## What `abort`, `remove_tcp` and `release_tcp` leave in the entries table -/

private theorem list_set_opt_none_close {α : Type} (l : List α) (i : Nat) : l.set_opt i none = l := by
  induction l generalizing i with
  | nil => simp
  | cons _ _ ih => cases i <;> simp_all

private theorem list_set_opt_some_close {α : Type} (l : List α) (i : Nat) (x : α) :
    l.set_opt i (some x) = l.set i x := by
  induction l generalizing i with
  | nil => simp
  | cons _ _ ih => cases i <;> simp_all

private theorem slice_map_at_spec
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {entries : TE} {es : Slice sockets.TcpEntry} {back : Slice sockets.TcpEntry → TE}
    {at_ : Usize} {f : sockets.TcpEntry → sockets.TcpEntry}
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref entries = ok es)
    (viewed : tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut entries = ok (es, back)) :
    let es1 := es.set_opt at_ (es[at_]?.map f)
    tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref (back es1) = ok es1 ∧
    es1.length = es.length ∧
    (∀ e, es[at_]? = some e → es1[at_]? = some (f e)) ∧
    (∀ j, j ≠ at_ → es1[j]? = es[j]?) := by
  obtain ⟨es0, back0, hRef0, hMut0, hBack0⟩ := entriesLaw entries
  obtain rfl := Library.ok_inj (read.symm.trans hRef0)
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (viewed.symm.trans hMut0)
  let es1 := es.set_opt at_ (es[at_]?.map f)
  have hLen1 : es1.length = es.length := by simp [es1, Slice.length, List.length_set_opt]
  refine ⟨hBack0 es1 hLen1, hLen1, ?_, ?_⟩
  · intro e hAt
    have hBound : at_.val < es.val.length := (List.getElem?_eq_some_iff.mp hAt).1
    dsimp only [es1]
    rw [hAt, Option.map_some]
    change (es.set_opt at_ (some (f e))).val[at_.val]? = some (f e)
    rw [Slice.set_opt_val_eq, list_set_opt_some_close, List.getElem?_set_self hBound]
  · intro j hNe
    have hNeVal : at_.val ≠ j.val := fun eq => hNe (UScalar.eq_of_val_eq eq.symm)
    dsimp only [es1]
    cases hAt : es[at_]? with
    | none =>
      rw [Option.map_none]
      change (es.set_opt at_ none).val[j.val]? = es.val[j.val]?
      rw [Slice.set_opt_val_eq, list_set_opt_none_close]
    | some e =>
      rw [Option.map_some]
      change (es.set_opt at_ (some (f e))).val[j.val]? = es.val[j.val]?
      rw [Slice.set_opt_val_eq, list_set_opt_some_close, List.getElem?_set_ne hNeVal]

/-- `drop_room` zeroes `room` on row `at_` and leaves every other row and the table metadata as they were. -/
theorem tcp_drop_room_entries
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ts ts' : TcpSocks} {at_ : Usize} {es : Slice sockets.TcpEntry}
    (run : sockets.tcp_calls.TcpSockets.drop_room tcp ts at_ = ok ts')
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es) :
    ts'.set = ts.set ∧ ts'.count = ts.count ∧ ts'.now = ts.now ∧ ts'.epoch = ts.epoch ∧
    ∃ es', tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts'.entries = ok es' ∧
      es'.length = es.length ∧
      (∀ e, es[at_]? = some e → es'[at_]? = some { e with room := 0#usize }) ∧
      (∀ j, j ≠ at_ → es'[j]? = es[j]?) := by
  unfold sockets.tcp_calls.TcpSockets.drop_room at run
  obtain ⟨⟨view, back⟩, viewed, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨⟨entry, put⟩, got, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨es0, back0, hRef0, hMut0, _⟩ := entriesLaw ts.entries
  obtain rfl := Library.ok_inj (read.symm.trans hRef0)
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (viewed.symm.trans hMut0)
  have hGetMut : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry) view at_ =
      ok (view[at_]?, fun y => view.set_opt at_ y) := by
    unfold core.slice.Slice.get_mut core.slice.index.SliceIndexUsizeSlice; rfl
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (got.symm.trans hGetMut))
  have rflTs : ts' = { ts with entries := back (view.set_opt at_ (view[at_]?.map fun e => { e with room := 0#usize })) } := by
    cases hAt : view[at_]? <;> simp only [hAt] at run <;> exact (Library.ok_inj run).symm
  subst rflTs
  obtain ⟨hRef', hLen', hAt', hOther'⟩ := slice_map_at_spec entriesLaw read viewed
    (at_ := at_) (f := fun e => { e with room := 0#usize })
  exact ⟨rfl, rfl, rfl, rfl, _, hRef', hLen', hAt', hOther'⟩

/-- What `abort` leaves in the table when it answers `Ok ()`: at the handle's row `room := 0`, every
other row and the table metadata are as they were, and `tcpAbortCalls` is a single `Abort` call. -/
theorem public_tcp_abort_ok_entries
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ts ts' : TcpSocks} {h : sockets.TcpHandle} {calls : HostCalls} {es : Slice sockets.TcpEntry}
    (run : sockets.tcp_calls.TcpSockets.abort tcp ts h = ok (.Ok (), ts'))
    (named : tcpAbortCalls tcp ts h = ok calls)
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es) :
    ts'.set = ts.set ∧ ts'.count = ts.count ∧ ts'.now = ts.now ∧ ts'.epoch = ts.epoch ∧
    ∃ slot es' number ans,
      sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok slot) ∧
      tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts'.entries = ok es' ∧
      es'.length = es.length ∧
      (∀ e, es[slot]? = some e → es'[slot]? = some { e with room := 0#usize }) ∧
      (∀ j, j ≠ slot → es'[j]? = es[j]?) ∧
      calls = [(.inl (.Abort ⟨slot, number⟩, tcpNoOctets), .inl (ans, []))] ∧
      (ans = .Taken ∨ ∃ e, ans = .Refused e) := by
  unfold sockets.tcp_calls.TcpSockets.abort at run
  unfold tcpAbortCalls at named
  obtain ⟨found, row, run⟩ := Library.bind_ok_inv run
  obtain ⟨bran, branch, run⟩ := Library.bind_ok_inv run
  rw [row, Std.bind_ok, branch, Std.bind_ok] at named
  cases bran with
  | Break _ =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    cases (Library.ok_pair_inj run).1
  | Continue slot =>
    have foundOk : found = .Ok slot := by
      cases found with
      | Ok x => simp [core.result.Result.Insts.CoreOpsTry.branch] at branch; rw [branch]
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch] at branch
    subst foundOk
    obtain ⟨ts1, dropped, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨aborted, host⟩, _, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    obtain ⟨⟨host1, _⟩, answer, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    have same : host1 = host := by cases aborted <;> exact (Library.ok_pair_inj answer).1.symm
    subst host1
    have frame : ts'.entries = ts1.entries ∧ ts'.set = ts1.set ∧ ts'.count = ts1.count ∧ ts'.now = ts1.now ∧
        ts'.epoch = ts1.epoch := by
      split at run
      · obtain ⟨ts2, mark, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
        cases Library.ok_inj ((StackEffect.tcpSockets_mark_input_eq _).symm.trans mark)
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    rw [dropped, Std.bind_ok] at named
    unfold tcpAbortAtCall at named
    obtain ⟨call, hcall, named⟩ := Library.bind_ok_inv named
    obtain rfl := Library.ok_inj named
    obtain ⟨place, _, hcall⟩ := Library.bind_ok_inv hcall
    obtain ⟨said, hSaid, hcall⟩ := Library.bind_ok_inv hcall
    obtain rfl := Library.ok_inj hcall
    obtain ⟨hS, hC, hN, hEp, es', hRef', hLen', hAt', hOther'⟩ := tcp_drop_room_entries entriesLaw dropped read
    exact ⟨frame.2.1.trans hS, frame.2.2.1.trans hC, frame.2.2.2.1.trans hN, frame.2.2.2.2.trans hEp,
      slot, es', (tcpPlaceName slot place.1).generation, said.1, row, by rw [frame.1]; exact hRef', hLen', hAt', hOther',
      by rw [← tcpPlaceName_at],
      (TcpTop.host_call_abort_answer hSaid).1⟩

/-- `leave` marks row `at_` as `Leaving` with tag 0, `opened := none` and `room := 0`, and leaves
every other row and `set`, `now`, `epoch` unchanged. -/
theorem tcp_leave_entries
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ts ts' : TcpSocks} {at_ : Usize} {es : Slice sockets.TcpEntry}
    (run : sockets.tcp.TcpSockets.leave tcp ts at_ = ok ts')
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es) :
    ts'.set = ts.set ∧ ts'.now = ts.now ∧ ts'.epoch = ts.epoch ∧
    ∃ es', tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts'.entries = ok es' ∧
      es'.length = es.length ∧
      (∀ e, es[at_]? = some e →
        es'[at_]? = some { e with state := .Leaving, tag := 0#u64, opened := none, room := 0#usize }) ∧
      (∀ j, j ≠ at_ → es'[j]? = es[j]?) := by
  unfold sockets.tcp.TcpSockets.leave at run
  obtain ⟨⟨view, back⟩, viewed, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨⟨entry, put⟩, got, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨es0, back0, hRef0, hMut0, _⟩ := entriesLaw ts.entries
  obtain rfl := Library.ok_inj (read.symm.trans hRef0)
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (viewed.symm.trans hMut0)
  have hGetMut : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry) view at_ =
      ok (view[at_]?, fun y => view.set_opt at_ y) := by
    unfold core.slice.Slice.get_mut core.slice.index.SliceIndexUsizeSlice; rfl
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (got.symm.trans hGetMut))
  obtain ⟨t, wrote, run⟩ := Library.bind_ok_inv run
  have hT : t = back (view.set_opt at_ (view[at_]?.map fun e =>
      { e with state := .Leaving, tag := 0#u64, opened := none, room := 0#usize })) := by
    cases hAt : view[at_]? <;> simp only [hAt] at wrote <;> exact (Library.ok_inj wrote).symm
  subst hT
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj ((StackEffect.tcpSockets_mark_input_eq _).symm.trans run)
  obtain ⟨hRef', hLen', hAt', hOther'⟩ := slice_map_at_spec entriesLaw read viewed
    (at_ := at_) (f := fun e => { e with state := .Leaving, tag := 0#u64, opened := none, room := 0#usize })
  exact ⟨rfl, rfl, rfl, _, hRef', hLen', hAt', hOther'⟩

/-- `free_if_settled` updates every row by the reports pulled in `tcpFreeIfSettledCalls`, and when
`settle` answers `true`, sets `state := .Free` on row `at_`. -/
theorem tcp_free_if_settled_entries
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ts ts' : TcpSocks} {at_ : Usize} {calls : HostCalls} {es : Slice sockets.TcpEntry}
    (run : sockets.tcp.TcpSockets.free_if_settled tcp ts at_ = ok ts')
    (named : tcpFreeIfSettledCalls tcp ts at_ = ok calls)
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es) :
    ts'.set = ts.set ∧ ts'.count = ts.count ∧ ts'.now = ts.now ∧ ts'.epoch = ts.epoch ∧
    ∃ es' pulls settled,
      calls = pulls ++ [(.inr (.inl at_), .inr (.inl settled))] ∧
      (∀ c ∈ pulls, ∃ p, c = (.inr (.inr ()), .inr (.inr p))) ∧
      tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts'.entries = ok es' ∧
      es'.length = es.length ∧
      (∀ e, es[at_]? = some e →
        es'[at_]? = some (let e1 := tcpEntryAfterCalls at_ e calls
          if settled then { e1 with state := .Free } else e1)) ∧
      (∀ (j : Usize) (e₀ : sockets.TcpEntry), j ≠ at_ → es[j]? = some e₀ →
        es'[j]? = some (tcpEntryAfterCalls j e₀ calls)) := by
  unfold sockets.tcp.TcpSockets.free_if_settled at run
  unfold tcpFreeIfSettledCalls at named
  obtain ⟨⟨_, ts1⟩, pulled, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨⟨settled, host⟩, settle, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨pulls, pullNamed, named⟩ := Library.bind_ok_inv named
  rw [pulled, Std.bind_ok, settle, Std.bind_ok] at named
  obtain rfl := Library.ok_inj named
  obtain ⟨hS1, hC1, hN1, hEp1, hPulls, es1, hRef1, hLen1, hAt1⟩ :=
    tcp_pull_reports_entries entriesLaw pulled pullNamed read
  have sameCalls : ∀ j e, tcpEntryAfterCalls j e (pulls ++ [(.inr (.inl at_), .inr (.inl settled))]) =
      tcpEntryAfterCalls j e pulls := by
    intro j e; rw [tcpEntryAfterCalls_append]; rfl
  cases settled with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    cases Library.ok_inj run
    exact ⟨hS1, hC1, hN1, hEp1, es1, pulls, false, rfl, hPulls, hRef1, hLen1,
      fun e hAt => by simp only [Bool.false_eq_true, ↓reduceIte, sameCalls]; exact hAt1 at_ e hAt,
      fun j e₀ _ hAt => by rw [sameCalls]; exact hAt1 j e₀ hAt⟩
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨⟨view, back⟩, viewed, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    obtain ⟨⟨entry, put⟩, got, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    obtain ⟨es0, back0, hRef0, hMut0, _⟩ := entriesLaw ts1.entries
    obtain rfl := Library.ok_inj (hRef1.symm.trans hRef0)
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (viewed.symm.trans hMut0)
    have hGetMut : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry) view at_ =
        ok (view[at_]?, fun y => view.set_opt at_ y) := by
      unfold core.slice.Slice.get_mut core.slice.index.SliceIndexUsizeSlice; rfl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (got.symm.trans hGetMut))
    have rflTs : ts' = { ts1 with host, entries := back (view.set_opt at_ (view[at_]?.map fun e => { e with state := .Free })) } := by
      cases hAt : view[at_]? <;> simp only [hAt] at run <;> exact (Library.ok_inj run).symm
    subst rflTs
    obtain ⟨hRef2, hLen2, hAt2, hOther2⟩ := slice_map_at_spec entriesLaw hRef1 viewed
      (at_ := at_) (f := fun e => { e with state := .Free })
    refine ⟨hS1, hC1, hN1, hEp1, _, pulls, true, rfl, hPulls, hRef2, hLen2.trans hLen1, ?_, ?_⟩
    · intro e hAt
      simp only [↓reduceIte, sameCalls]
      exact hAt2 _ (hAt1 at_ e hAt)
    · intro j e₀ hNe hAt
      rw [sameCalls]
      exact (hOther2 j hNe).trans (hAt1 j e₀ hAt)

/-- `remove` clears row `at_` to `Leaving` or `Free` with tag 0, `opened := none`, `room := 0` and
generation kept, updates every other row by the reports pulled in `tcpRemoveCalls`, and its calls
are one `Abort` followed by pulls and one `settle`. -/
theorem tcp_remove_entries
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ts ts' : TcpSocks} {at_ : Usize} {calls : HostCalls} {es : Slice sockets.TcpEntry}
    (run : sockets.tcp.TcpSockets.remove tcp ts at_ = ok ts')
    (named : tcpRemoveCalls tcp ts at_ = ok calls)
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es) :
    ts'.set = ts.set ∧ ts'.now = ts.now ∧ ts'.epoch = ts.epoch ∧
    ∃ es' number ans pulls settled,
      calls = (.inl (.Abort ⟨at_, number⟩, tcpNoOctets), .inl (ans, [])) :: (pulls ++ [(.inr (.inl at_), .inr (.inl settled))]) ∧
      (ans = .Taken ∨ ∃ e, ans = .Refused e) ∧
      (∀ c ∈ pulls, ∃ p, c = (.inr (.inr ()), .inr (.inr p))) ∧
      tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts'.entries = ok es' ∧
      es'.length = es.length ∧
      (∀ e, es[at_]? = some e →
        ∃ e', es'[at_]? = some e' ∧ e'.tag = 0#u64 ∧ e'.opened = none ∧ e'.room = 0#usize ∧
          e'.generation = e.generation ∧ e'.state = (if settled then .Free else .Leaving)) ∧
      (∀ (j : Usize) (e₀ : sockets.TcpEntry), j ≠ at_ → es[j]? = some e₀ →
        es'[j]? = some (tcpEntryAfterCalls j e₀ calls)) := by
  unfold sockets.tcp.TcpSockets.remove at run
  unfold tcpRemoveCalls at named
  obtain ⟨⟨aborted, host⟩, abort, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨⟨host1, flag⟩, answer, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨b1, called, run⟩ := Library.bind_ok_inv run
  have shape : host1 = host ∧ b1 = (aborted.getD false || ts.called) := by
    cases aborted with
    | none =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj answer)
      simp only [Bool.false_eq_true, ↓reduceIte] at called
      cases Library.ok_inj called; exact ⟨rfl, by simp⟩
    | some did =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj answer)
      cases did with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at called
        cases Library.ok_inj called; exact ⟨rfl, by simp⟩
      | true =>
        simp only [↓reduceIte] at called
        cases Library.ok_inj called; exact ⟨rfl, by simp⟩
  obtain ⟨rfl, rfl⟩ := shape
  obtain ⟨ts1, left, run⟩ := Library.bind_ok_inv run
  obtain ⟨call, hcall, named⟩ := Library.bind_ok_inv named
  rw [abort, Std.bind_ok, left, Std.bind_ok] at named
  obtain ⟨rest, restNamed, named⟩ := Library.bind_ok_inv named
  obtain rfl := Library.ok_inj named
  unfold tcpAbortAtCall at hcall
  obtain ⟨place, _, hcall⟩ := Library.bind_ok_inv hcall
  obtain ⟨said, hSaid, hcall⟩ := Library.bind_ok_inv hcall
  obtain rfl := Library.ok_inj hcall
  obtain ⟨hS1, hN1, hEp1, es1, hRef1, hLen1, hAt1, hOther1⟩ := tcp_leave_entries entriesLaw left read
  obtain ⟨hS2, _, hN2, hEp2, es2, pulls, settled, rfl, hPulls, hRef2, hLen2, hAt2, hOther2⟩ :=
    tcp_free_if_settled_entries entriesLaw run restNamed hRef1
  refine ⟨hS2.trans hS1, hN2.trans hN1, hEp2.trans hEp1, es2, (tcpPlaceName at_ place.1).generation, said.1, pulls, settled,
    by rw [← tcpPlaceName_at], (TcpTop.host_call_abort_answer hSaid).1, hPulls, hRef2, hLen2.trans hLen1, ?_, ?_⟩
  · intro e hAt
    have hMid := hAt1 e hAt
    have hEnd := hAt2 _ hMid
    have hK := tcpEntryAfterCalls_keeps at_ { e with state := .Leaving, tag := 0#u64, opened := none, room := 0#usize }
      (pulls ++ [(.inr (.inl at_), .inr (.inl settled))])
    refine ⟨_, hEnd, ?_⟩
    cases settled <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact ⟨hK.2.1, hK.2.2.2.1, hK.2.2.2.2.2.2.1, hK.2.2.1, by simp [hK.1]⟩
  · intro j e₀ hNe hAt
    have hMid : es1[j]? = some e₀ := (hOther1 j hNe).trans hAt
    exact hOther2 j e₀ hNe hMid

/-- What `remove_tcp` leaves in the table when it answers `Ok ()`. -/
theorem public_tcp_remove_ok_entries
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ss ss' : Socks} {h : sockets.TcpHandle} {calls : HostCalls} {es : Slice sockets.TcpEntry}
    (run : sockets.SocketSet.remove_tcp tcp udp ss h = ok (.Ok (), ss'))
    (named : tcpRemoveTcpCalls tcp ss.tcp h = ok calls)
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ss.tcp.entries = ok es) :
    ss' = { ss with tcp := ss'.tcp } ∧
    ss'.tcp.set = ss.tcp.set ∧ ss'.tcp.now = ss.tcp.now ∧ ss'.tcp.epoch = ss.tcp.epoch ∧
    ∃ slot es' number ans pulls settled,
      sockets.tcp.TcpSockets.row_of tcp ss.tcp h = ok (.Ok slot) ∧
      calls = (.inl (.Abort ⟨slot, number⟩, tcpNoOctets), .inl (ans, [])) :: (pulls ++ [(.inr (.inl slot), .inr (.inl settled))]) ∧
      (ans = .Taken ∨ ∃ e, ans = .Refused e) ∧
      (∀ c ∈ pulls, ∃ p, c = (.inr (.inr ()), .inr (.inr p))) ∧
      tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ss'.tcp.entries = ok es' ∧
      es'.length = es.length ∧
      (∀ e, es[slot]? = some e →
        ∃ e', es'[slot]? = some e' ∧ e'.tag = 0#u64 ∧ e'.opened = none ∧ e'.room = 0#usize ∧
          e'.generation = e.generation ∧ e'.state = (if settled then .Free else .Leaving)) ∧
      (∀ (j : Usize) (e₀ : sockets.TcpEntry), j ≠ slot → es[j]? = some e₀ →
        es'[j]? = some (tcpEntryAfterCalls j e₀ calls)) := by
  have only := tcp_remove_only run
  unfold sockets.SocketSet.remove_tcp at run
  unfold tcpRemoveTcpCalls at named
  obtain ⟨found, row, run⟩ := Library.bind_ok_inv run
  obtain ⟨bran, branch, run⟩ := Library.bind_ok_inv run
  rw [row, Std.bind_ok, branch, Std.bind_ok] at named
  cases bran with
  | Break _ =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    cases (Library.ok_pair_inj run).1
  | Continue slot =>
    have foundOk : found = .Ok slot := by
      cases found with
      | Ok x => simp [core.result.Result.Insts.CoreOpsTry.branch] at branch; rw [branch]
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch] at branch
    subst foundOk
    obtain ⟨ts1, removed, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    obtain ⟨hS, hN, hEp, es', number, ans, pulls, settled, hCalls, hAns, hPulls, hRef', hLen', hAt', hOther'⟩ :=
      tcp_remove_entries entriesLaw removed named read
    exact ⟨only, hS, hN, hEp, slot, es', number, ans, pulls, settled, row, hCalls, hAns, hPulls, hRef', hLen', hAt', hOther'⟩

/-- What `release_tcp` leaves in the table when it answers `Ok ()`. -/
theorem public_tcp_release_ok_entries
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ss ss' : Socks} {h : sockets.TcpHandle} {calls : HostCalls} {es : Slice sockets.TcpEntry}
    (run : sockets.SocketSet.release_tcp tcp udp ss h = ok (.Ok (), ss'))
    (named : tcpReleaseTcpCalls tcp ss.tcp h = ok calls)
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ss.tcp.entries = ok es) :
    ss' = { ss with tcp := ss'.tcp } ∧
    ss'.tcp.set = ss.tcp.set ∧ ss'.tcp.now = ss.tcp.now ∧ ss'.tcp.epoch = ss.tcp.epoch ∧
    ∃ slot es',
      sockets.tcp.TcpSockets.row_of tcp ss.tcp h = ok (.Ok slot) ∧
      tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ss'.tcp.entries = ok es' ∧
      es'.length = es.length ∧
      (∀ e, es[slot]? = some e →
        ∃ e', es'[slot]? = some e' ∧ e'.tag = 0#u64 ∧ e'.opened = none ∧ e'.room = 0#usize ∧
          e'.generation = e.generation ∧ (e'.state = .Leaving ∨ e'.state = .Free)) ∧
      (∀ (j : Usize) (e₀ : sockets.TcpEntry), j ≠ slot → es[j]? = some e₀ →
        es'[j]? = some (tcpEntryAfterCalls j e₀ calls)) ∧
      ((∃ nm, sockets.tcp.TcpSockets.name_at tcp ss.tcp slot = ok (some nm) ∧
          calls = [(.inl (.Release nm, tcpNoOctets), .inl (.Taken, []))]) ∨
       (∃ prefix_ number ans pulls settled,
          (prefix_ = [] ∧ sockets.tcp.TcpSockets.name_at tcp ss.tcp slot = ok none ∨
           ∃ nm, sockets.tcp.TcpSockets.name_at tcp ss.tcp slot = ok (some nm) ∧
             prefix_ = [(.inl (.Release nm, tcpNoOctets), .inl (.Refused .ConnectionDoesNotExist, []))]) ∧
          calls = prefix_ ++ (.inl (.Abort ⟨slot, number⟩, tcpNoOctets), .inl (ans, [])) :: (pulls ++ [(.inr (.inl slot), .inr (.inl settled))]) ∧
          (ans = .Taken ∨ ∃ e, ans = .Refused e) ∧
          (∀ c ∈ pulls, ∃ p, c = (.inr (.inr ()), .inr (.inr p))) ∧
          (settled = true → ∀ e, es[slot]? = some e → ∃ e', es'[slot]? = some e' ∧ e'.state = .Free))) := by
  have only := tcp_release_only run
  unfold sockets.SocketSet.release_tcp at run
  unfold tcpReleaseTcpCalls at named
  obtain ⟨found, row, run⟩ := Library.bind_ok_inv run
  obtain ⟨bran, branch, run⟩ := Library.bind_ok_inv run
  rw [row, Std.bind_ok, branch, Std.bind_ok] at named
  cases bran with
  | Break _ =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    cases (Library.ok_pair_inj run).1
  | Continue slot =>
    have foundOk : found = .Ok slot := by
      cases found with
      | Ok x => simp [core.result.Result.Insts.CoreOpsTry.branch] at branch; rw [branch]
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch] at branch
    subst foundOk
    obtain ⟨ts1, relRun, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    unfold sockets.tcp.TcpSockets.release at relRun
    unfold tcpReleaseCalls at named
    obtain ⟨nameOpt, name_, relRun⟩ := Library.bind_ok_inv relRun
    obtain ⟨⟨tsMid, released⟩, step, relRun⟩ := Library.bind_ok_inv relRun
    simp only [Std.uncurry_apply_pair] at relRun
    rw [name_, Std.bind_ok] at named
    cases nameOpt with
    | none =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj step)
      simp only [Bool.false_eq_true, ↓reduceIte] at relRun
      obtain ⟨hS, hN, hEp, es', number, ans, pulls, settled, hCalls, hAns, hPulls, hRef', hLen', hAt', hOther'⟩ :=
        tcp_remove_entries entriesLaw relRun named read
      have hFreed : settled = true → ∀ e, es[slot]? = some e → ∃ e', es'[slot]? = some e' ∧ e'.state = .Free :=
        fun yes e hAt => (hAt' e hAt).imp fun _ kept => ⟨kept.1, by simpa [yes] using kept.2.2.2.2.2⟩
      refine ⟨only, hS, hN, hEp, slot, es', row, hRef', hLen', ?_, hOther',
        .inr ⟨[], number, ans, pulls, settled, .inl ⟨rfl, name_⟩, hCalls, hAns, hPulls, hFreed⟩⟩
      intro e hAt
      obtain ⟨e', hE', hTag, hOp, hRm, hGen, hSt⟩ := hAt' e hAt
      exact ⟨e', hE', hTag, hOp, hRm, hGen, by cases settled <;> simp_all⟩
    | some nm =>
      obtain ⟨⟨said, host⟩, hcall, step⟩ := Library.bind_ok_inv step
      simp only [Std.uncurry_apply_pair] at step
      obtain ⟨took, flag, step⟩ := Library.bind_ok_inv step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj step)
      rw [hcall, Std.bind_ok] at named
      have hRelShape := (TcpTop.host_call_release_answer hcall).1
      cases said with
      | Taken =>
        cases Library.ok_inj flag
        simp only [↓reduceIte] at relRun
        obtain rfl := Library.ok_inj named
        obtain ⟨hS, hN, hEp, es', hRef', hLen', hAt', hOther'⟩ := tcp_leave_entries entriesLaw relRun read
        refine ⟨only, hS, hN, hEp, slot, es', row, hRef', hLen', ?_, ?_, .inl ⟨nm, name_, rfl⟩⟩
        · intro e hAt
          exact ⟨_, hAt' e hAt, rfl, rfl, rfl, rfl, .inl rfl⟩
        · intro j e₀ hNe hAt
          exact (hOther' j hNe).trans hAt
      | Refused e =>
        cases Library.ok_inj flag
        simp only [Bool.false_eq_true, ↓reduceIte] at relRun
        obtain ⟨rest, restNamed, named⟩ := Library.bind_ok_inv named
        obtain rfl := Library.ok_inj named
        have hDne : e = .ConnectionDoesNotExist := by
          rcases hRelShape with h | h
          · cases h
          · cases h; rfl
        subst hDne
        obtain ⟨hS, hN, hEp, es', number, ans, pulls, settled, hCalls, hAns, hPulls, hRef', hLen', hAt', hOther'⟩ :=
          tcp_remove_entries entriesLaw relRun restNamed read
        have hFreed : settled = true → ∀ e, es[slot]? = some e → ∃ e', es'[slot]? = some e' ∧ e'.state = .Free :=
          fun yes e hAt => (hAt' e hAt).imp fun _ kept => ⟨kept.1, by simpa [yes] using kept.2.2.2.2.2⟩
        refine ⟨only, hS, hN, hEp, slot, es', row, hRef', hLen', ?_, ?_,
          .inr ⟨[(.inl (.Release nm, tcpNoOctets), .inl (.Refused .ConnectionDoesNotExist, []))],
            number, ans, pulls, settled, .inr ⟨nm, name_, rfl⟩,
            by simpa using congrArg (_ :: ·) hCalls, hAns, hPulls, hFreed⟩⟩
        · intro e hAt
          obtain ⟨e', hE', hTag, hOp, hRm, hGen, hSt⟩ := hAt' e hAt
          exact ⟨e', hE', hTag, hOp, hRm, hGen, by cases settled <;> simp_all⟩
        · intro j e₀ hNe hAt
          exact hOther' j e₀ hNe hAt
      | Named _ | Received _ | Status _ =>
        rcases hRelShape with h | h <;> cases h

#print axioms public_tcp_abort_ok_entries
#print axioms public_tcp_remove_ok_entries
#print axioms public_tcp_release_ok_entries

end StackGlue.Poll
