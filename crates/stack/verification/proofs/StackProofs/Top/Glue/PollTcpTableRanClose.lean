import StackProofs.Top.Glue.PollTcpTableRanGiveBack
import StackProofs.Top.Glue.PollTcpTableRanPull
import StackProofs.Top.Glue.PollTcpTableHostKept
import StackProofs.Effect.Sockets.Close
import StackProofs.Effect.Sockets.TcpAbort
import StackProofs.Effect.Sockets.TcpGiveUp

/-! # `close`, `abort`, `remove_tcp` and `release_tcp` as host calls -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines.Storage
open StackEffect.StorageSliceVec (TcpMemoryLaws)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {udp : sockets.UdpMemory UM UE U P Rows Addr}
  {laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst} {mtu : U32} {opens : Usize → Prop}

local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

local notation "HostCalls" => List (TcpLayerTopJoin.TcpSettleCall × TcpLayerTopJoin.TcpSettleAnswer)

variable (tcp) in
/-- The host calls of `free_if_settled`: those of `pull_reports` at the clock of the table, then those by which the row
gives memory back, and the settlement at the place with the answer the host gave. -/
def tcpFreeIfSettledCalls (ts : TcpSocks) (at_ : Usize) : Result HostCalls := do
  let pulls ← tcpPullCalls tcp ts.now ts
  let pulled ← sockets.tcp.TcpSockets.pull_reports tcp ts ts.now
  let back ← tcpGiveBackCalls tcp pulled.2.host at_
  let settled ← sockets.tcp.TcpSockets.settle tcp pulled.2 at_
  ok (pulls ++ (back ++ [(.inr (.inl (at_, none)), .inr (.inl settled.1))]))

/-- `free_if_settled` makes the host calls `tcpFreeIfSettledCalls` names. -/
theorem tcp_free_if_settled_calls (memory : TcpMemoryLaws tcp) {ts ts' : TcpSocks} {at_ : Usize}
    (run : sockets.tcp.TcpSockets.free_if_settled tcp ts at_ = ok ts') :
    ∃ calls, tcpFreeIfSettledCalls tcp ts at_ = ok calls ∧
      TcpTableRanCalls tcp laws mtu (fun _ => True) ts calls ts' := by
  obtain ⟨_, mid, did, host, pulled, settle, freed⟩ := StackEffect.tcpSockets_free_if_settled_iff.mp run
  obtain ⟨pulls, named, ran⟩ := tcp_pull_reports_calls (laws := laws) (mtu := mtu) (opens := fun _ => True) pulled
  obtain ⟨_, back, settled⟩ := TcpTableRanCalls.of_settle (laws := laws) (mtu := mtu) (opens := fun _ => True)
    memory (one := mid) (two := { mid with host }) trivial settle
  have settle := StackEffect.tcpSockets_settle_iff.mpr ⟨_, settle, rfl⟩
  rcases freed with ⟨-, rfl⟩ | ⟨-, _, _, -, rfl⟩ <;>
    exact ⟨_, by simp only [tcpFreeIfSettledCalls, named, pulled, back, settle, Std.bind_ok],
      (ran.trans settled).then_host rfl⟩

private theorem tcp_leave_kept {ts ts' : TcpSocks} {at_ : Usize}
    (run : sockets.tcp.TcpSockets.leave tcp ts at_ = ok ts') : ts'.host = ts.host ∧ ts'.now = ts.now := by
  obtain ⟨_, _, _, rfl⟩ := StackEffect.tcpSockets_leave_iff.mp run
  exact ⟨rfl, rfl⟩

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
theorem tcp_remove_calls (law : RowsLawful TcpRows) (memory : TcpMemoryLaws tcp)
    {ts ts' : TcpSocks} {at_ : Usize}
    (run : sockets.tcp.TcpSockets.remove tcp ts at_ = ok ts') :
    ∃ calls, tcpRemoveCalls tcp ts at_ = ok calls ∧
      TcpTableRanCalls tcp laws mtu (fun _ => True) ts calls ts' := by
  obtain ⟨_, host, left, abort, leave, freed⟩ := StackEffect.tcpSockets_remove_iff.mp run
  obtain ⟨call, named, aborted⟩ := TcpTableRanCalls.of_abort_at (laws := laws) (mtu := mtu) (one := ts)
    (two := { ts with host }) law abort
  obtain ⟨rest, restNamed, ran⟩ := tcp_free_if_settled_calls (laws := laws) (mtu := mtu) memory freed
  have kept := tcp_leave_kept leave
  exact ⟨call :: rest, by simp only [tcpRemoveCalls, named, abort, leave, restNamed, Std.bind_ok],
    (aborted.then_host kept.1 kept.2).trans ran⟩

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
    ∃ calls, tcpCloseCalls tcp ts h = ok calls ∧ TcpTableRanCalls tcp laws mtu opens ts calls ts' := by
  cases StackEffect.close_to_run run with
  | stale row => exact ⟨[], by simp only [tcpCloseCalls, row, Std.bind_ok], .refl _⟩
  | @gone at_ dropped res host row drop close _ =>
    obtain ⟨call, named, closed⟩ := TcpTableRanCalls.of_close_at (laws := laws) (mtu := mtu) (one := dropped)
      (two := { dropped with host }) law close
    exact ⟨[call], by simp only [tcpCloseCalls, row, drop, named, Std.bind_ok],
      (TcpTableRanCalls.of_host (tcp_drop_room_host drop)
        (((StackEffect.Kept.drop_room_leaves (StackEffect.Kept.TableKept.refl _)).of_run drop).clock)).trans closed⟩
  | @taken at_ dropped res host row drop close _ =>
    obtain ⟨call, named, closed⟩ := TcpTableRanCalls.of_close_at (laws := laws) (mtu := mtu) (one := dropped)
      (two := { dropped with host }) law close
    exact ⟨[call], by simp only [tcpCloseCalls, row, drop, named, Std.bind_ok],
      ((TcpTableRanCalls.of_host (tcp_drop_room_host drop)
        (((StackEffect.Kept.drop_room_leaves (StackEffect.Kept.TableKept.refl _)).of_run drop).clock)).trans closed).then_host rfl⟩

/-- `close` makes the host's CLOSE, or none for a handle the table does not know. -/
theorem public_tcp_close_ran (law : RowsLawful TcpRows) {ts ts' : TcpSocks} {h : sockets.TcpHandle}
    {result : core.result.Result Unit sockets.tcp.CloseError}
    (run : sockets.tcp_calls.TcpSockets.close tcp ts h = ok (result, ts')) :
      TcpTableRan tcp laws mtu opens ts ts' := by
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
    ∃ calls, tcpAbortCalls tcp ts h = ok calls ∧ TcpTableRanCalls tcp laws mtu opens ts calls ts' := by
  rcases StackEffect.tcpSockets_abort_iff.mp run with ⟨row, -, rfl⟩ | ⟨_, dropped, _, host, row, drop, abort, -, rfl⟩
  · exact ⟨[], by simp only [tcpAbortCalls, row, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok], .refl _⟩
  · obtain ⟨call, named, ran⟩ := TcpTableRanCalls.of_abort_at (laws := laws) (mtu := mtu) (one := dropped)
      (two := { dropped with host }) law abort
    exact ⟨[call], by simp only [tcpAbortCalls, row, core.result.Result.Insts.CoreOpsTry.branch, drop, named,
      Std.bind_ok], ((TcpTableRanCalls.of_host (tcp_drop_room_host drop)
        (((StackEffect.Kept.drop_room_leaves (StackEffect.Kept.TableKept.refl _)).of_run drop).clock)).trans ran).then_host
          (by split <;> rfl) (by split <;> rfl)⟩

/-- `abort` makes the host's ABORT, or none for a handle the table does not know. -/
theorem public_tcp_abort_ran (law : RowsLawful TcpRows) {ts ts' : TcpSocks} {h : sockets.TcpHandle}
    {result : core.result.Result Unit sockets.InvalidHandle}
    (run : sockets.tcp_calls.TcpSockets.abort tcp ts h = ok (result, ts')) :
      TcpTableRan tcp laws mtu opens ts ts' := by
  obtain ⟨_, _, named⟩ := public_tcp_abort_calls (laws := laws) (mtu := mtu) law run
  exact named.ran

variable (tcp) in
/-- The host calls of `release`: for a row with no name those of `remove`; else the RELEASE of the name,
at the clock of the table, and after it those by which the row gives memory back, or, when the host did not take it, those
of `remove`. -/
def tcpReleaseCalls (ts : TcpSocks) (at_ : Usize) : Result HostCalls := do
  let named ← sockets.tcp.TcpSockets.name_at tcp ts at_
  match named with
  | none => tcpRemoveCalls tcp ts at_
  | some nm =>
    let said ← Tcp.host_call tcp.fictionet_layer_tcpmemoryMemoryInst ts.host ts.now (.Release nm)
    match said.1 with
    | .Taken => do
      let back ← tcpGiveBackCalls tcp said.2 at_
      ok ((.inl (.Release nm, tcpNoOctets), .inl (said.1, [])) :: back)
    | _ => do
      let rest ← tcpRemoveCalls tcp { ts with host := said.2 } at_
      ok ((.inl (.Release nm, tcpNoOctets), .inl (said.1, [])) :: rest)

/-- `release` makes the host calls `tcpReleaseCalls` names. -/
theorem tcp_release_calls (law : RowsLawful TcpRows) (memory : TcpMemoryLaws tcp)
    {ts ts' : TcpSocks} {at_ : Usize}
    (run : sockets.tcp.TcpSockets.release tcp ts at_ = ok ts') :
    ∃ calls, tcpReleaseCalls tcp ts at_ = ok calls ∧
      TcpTableRanCalls tcp laws mtu (fun _ => True) ts calls ts' := by
  rcases StackEffect.tcpSockets_release_iff.mp run with ⟨name_, removed⟩ | ⟨nm, answer, host, name_, call, done⟩
  · obtain ⟨calls, named, ran⟩ := tcp_remove_calls (laws := laws) (mtu := mtu) law memory removed
    exact ⟨calls, by simp only [tcpReleaseCalls, name_, Std.bind_ok, named], ran⟩
  · have asked : TcpTableRanCalls tcp laws mtu (fun _ => True) ts
        [(.inl (.Release nm, tcpNoOctets), .inl (answer, []))] { ts with host } :=
      .of_host_call (call := .Release nm) ⟨nofun, nofun⟩ nofun (fun _ _ => trivial) call
    rcases done with ⟨rfl, left, _, leave, gave, rfl⟩ | ⟨other, removed⟩
    · obtain ⟨same, clock⟩ : left.host = host ∧ left.now = ts.now := tcp_leave_kept leave
      obtain ⟨_, back, ran⟩ := gave.calls (laws := laws) (mtu := mtu) (opens := fun _ => True) memory trivial
      rw [same] at back
      exact ⟨_, by simp only [tcpReleaseCalls, name_, Std.bind_ok, call, back, List.singleton_append], (asked.then_host same clock).trans ran⟩
    · obtain ⟨rest, named, ran⟩ := tcp_remove_calls (laws := laws) (mtu := mtu) law memory removed
      refine ⟨_, ?_, asked.trans ran⟩
      cases answer <;> first
        | exact absurd rfl other
        | simp only [tcpReleaseCalls, name_, Std.bind_ok, call, named, List.singleton_append]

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
theorem public_tcp_remove_calls (law : RowsLawful TcpRows) (memory : TcpMemoryLaws tcp)
    {ss ss' : Socks} {h : sockets.TcpHandle}
    {result : core.result.Result Unit sockets.InvalidHandle}
    (run : sockets.SocketSet.remove_tcp tcp udp ss h = ok (result, ss')) :
    ∃ calls, tcpRemoveTcpCalls tcp ss.tcp h = ok calls ∧
      TcpTableRanCalls tcp laws mtu (fun _ => True) ss.tcp calls ss'.tcp := by
  rcases StackEffect.socketSet_remove_tcp_iff.mp run with ⟨row, -, rfl⟩ | ⟨_, _, row, removed, -, rfl⟩
  · exact ⟨[], by simp only [tcpRemoveTcpCalls, row, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok], .refl _⟩
  · obtain ⟨calls, named, ran⟩ := tcp_remove_calls (laws := laws) (mtu := mtu) law memory removed
    exact ⟨calls, by simp only [tcpRemoveTcpCalls, row, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, named],
      ran⟩

/-- `release_tcp` makes the host calls `tcpReleaseTcpCalls` names. -/
theorem public_tcp_release_calls (law : RowsLawful TcpRows) (memory : TcpMemoryLaws tcp)
    {ss ss' : Socks} {h : sockets.TcpHandle}
    {result : core.result.Result Unit sockets.InvalidHandle}
    (run : sockets.SocketSet.release_tcp tcp udp ss h = ok (result, ss')) :
    ∃ calls, tcpReleaseTcpCalls tcp ss.tcp h = ok calls ∧
      TcpTableRanCalls tcp laws mtu (fun _ => True) ss.tcp calls ss'.tcp := by
  rcases StackEffect.socketSet_release_tcp_iff.mp run with ⟨row, -, rfl⟩ | ⟨_, _, row, released, -, rfl⟩
  · exact ⟨[], by simp only [tcpReleaseTcpCalls, row, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok], .refl _⟩
  · obtain ⟨calls, named, ran⟩ := tcp_release_calls (laws := laws) (mtu := mtu) law memory released
    exact ⟨calls, by simp only [tcpReleaseTcpCalls, row, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, named],
      ran⟩

/-- `remove_tcp` makes ABORT, then takes the reports and settles the row. -/
theorem public_tcp_remove_ran (law : RowsLawful TcpRows) (memory : TcpMemoryLaws tcp)
    {ss ss' : Socks} {h : sockets.TcpHandle}
    {result : core.result.Result Unit sockets.InvalidHandle}
    (run : sockets.SocketSet.remove_tcp tcp udp ss h = ok (result, ss')) :
      TcpTableRan tcp laws mtu (fun _ => True) ss.tcp ss'.tcp := by
  obtain ⟨_, _, named⟩ := public_tcp_remove_calls (laws := laws) (mtu := mtu) law memory run
  exact named.ran

/-- `release_tcp` makes the host's RELEASE. One the host refuses goes on as `remove_tcp`. -/
theorem public_tcp_release_ran (law : RowsLawful TcpRows) (memory : TcpMemoryLaws tcp)
    {ss ss' : Socks} {h : sockets.TcpHandle}
    {result : core.result.Result Unit sockets.InvalidHandle}
    (run : sockets.SocketSet.release_tcp tcp udp ss h = ok (result, ss')) :
      TcpTableRan tcp laws mtu (fun _ => True) ss.tcp ss'.tcp := by
  obtain ⟨_, _, named⟩ := public_tcp_release_calls (laws := laws) (mtu := mtu) law memory run
  exact named.ran

/-- `remove_tcp` changes the TCP table alone. -/
theorem tcp_remove_only {ss ss' : Socks} {h : sockets.TcpHandle}
    {result : core.result.Result Unit sockets.InvalidHandle}
    (run : sockets.SocketSet.remove_tcp tcp udp ss h = ok (result, ss')) : ss' = { ss with tcp := ss'.tcp } := by
  rcases StackEffect.socketSet_remove_tcp_iff.mp run with ⟨-, -, rfl⟩ | ⟨_, _, -, -, -, rfl⟩ <;> rfl

/-- `release_tcp` changes the TCP table alone. -/
theorem tcp_release_only {ss ss' : Socks} {h : sockets.TcpHandle}
    {result : core.result.Result Unit sockets.InvalidHandle}
    (run : sockets.SocketSet.release_tcp tcp udp ss h = ok (result, ss')) : ss' = { ss with tcp := ss'.tcp } := by
  rcases StackEffect.socketSet_release_tcp_iff.mp run with ⟨-, -, rfl⟩ | ⟨_, _, -, -, -, rfl⟩ <;> rfl

end StackGlue.Poll
