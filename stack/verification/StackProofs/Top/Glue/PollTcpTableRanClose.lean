import StackProofs.Top.Glue.PollTcpTableRanPull
import StackProofs.Top.Glue.PollTcpTableHostKept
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
    ∃ calls, tcpFreeIfSettledCalls tcp ts at_ = ok calls ∧ TcpTableRanCalls tcp laws mtu opens timed ts calls ts' := by
  unfold sockets.tcp.TcpSockets.free_if_settled at run
  obtain ⟨⟨_, ts1⟩, pulled, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨⟨settled, host⟩, settle, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨pulls, named, pullRan⟩ := tcp_pull_reports_calls (laws := laws) (mtu := mtu) pulled
  have ran : TcpTableRanCalls tcp laws mtu opens timed ts (pulls ++ [(.inr (.inl at_), .inr (.inl settled))])
    { ts1 with host } :=
    pullRan.trans (.of_settle settle)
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
    ∃ calls, tcpRemoveCalls tcp ts at_ = ok calls ∧ TcpTableRanCalls tcp laws mtu opens timed ts calls ts' := by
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
    (run : sockets.tcp.TcpSockets.remove tcp ts at_ = ok ts') : TcpTableRan tcp laws mtu opens timed ts ts' := by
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
    ∃ calls, tcpReleaseCalls tcp ts at_ = ok calls ∧ TcpTableRanCalls tcp laws mtu opens timed ts calls ts' := by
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
    have asked : TcpTableRanCalls tcp laws mtu opens timed ts [(.inl (.Release nm, tcpNoOctets), .inl (said, []))]
        { ts with host } := .of_host_call (call := .Release nm) ⟨nofun, nofun⟩ nofun nofun call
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
    ∃ calls, tcpRemoveTcpCalls tcp ss.tcp h = ok calls ∧ TcpTableRanCalls tcp laws mtu opens timed ss.tcp calls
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
    ∃ calls, tcpReleaseTcpCalls tcp ss.tcp h = ok calls ∧ TcpTableRanCalls tcp laws mtu opens timed ss.tcp calls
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
      TcpTableRan tcp laws mtu opens timed ss.tcp ss'.tcp := by
  obtain ⟨_, _, named⟩ := public_tcp_remove_calls (laws := laws) (mtu := mtu) law run
  exact named.ran

/-- `release_tcp` makes the host's RELEASE. One the host refuses goes on as `remove_tcp`. -/
theorem public_tcp_release_ran (law : RowsLawful TcpRows) {ss ss' : Socks} {h : sockets.TcpHandle}
    {result : core.result.Result Unit sockets.InvalidHandle}
    (run : sockets.SocketSet.release_tcp tcp udp ss h = ok (result, ss')) :
      TcpTableRan tcp laws mtu opens timed ss.tcp ss'.tcp := by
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

end StackGlue.Poll
