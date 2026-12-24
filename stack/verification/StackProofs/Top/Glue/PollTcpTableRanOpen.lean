import StackProofs.Top.Glue.PollTcpTableRanPull
import StackProofs.Top.Glue.PollTcpTableRanSettings
import TcpLayer.Top.Calls.HostAnswers
import FictionetStack.Groups.sockets_tag_of
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_abort_before_open
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_open_refused
import FictionetStack.Groups.sockets_TcpEntry_EMPTY
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_listen_after_time_wait
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_open_passive
import FictionetStack.Groups.sockets_SocketSet_add_tcp
import FictionetStack.Groups.sockets_tcp_TcpSockets_add_loop
import FictionetStack.Groups.sockets_tcp_TcpSockets_finish_open
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_listen

/-! # `add_tcp` and `listen` as host calls, and the pieces of every open -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines.Storage
open TcpLayerTopJoin (openedRow)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {udp : sockets.UdpMemory UM UE U P Rows Addr}
  {laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst} {mtu : U32} {opens : Usize → Prop}
    {timed : Bool}

local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "OpenAnswer" => core.result.Result fictionet_interface_streams.tcp.TcpName
  fictionet_interface_streams.tcp.TcpError

/-- `add_tcp` makes no host call. -/
theorem public_tcp_add_calls {ss ss' : Socks} {result : core.result.Result sockets.TcpHandle sockets.Full}
    (run : sockets.SocketSet.add_tcp tcp udp ss = ok (result, ss')) : TcpTableRanCalls tcp laws mtu opens timed ss.tcp
      [] ss'.tcp := by
  unfold sockets.SocketSet.add_tcp sockets.tcp.TcpSockets.add at run
  obtain ⟨⟨_, _⟩, added, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  obtain ⟨_, _, added⟩ := Library.bind_ok_inv added
  obtain ⟨⟨_, _, _⟩, _, added⟩ := Library.bind_ok_inv added
  simp only [Std.uncurry_apply_pair] at added
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj added
  exact .of_host rfl

/-- `add_tcp` changes the TCP table alone. -/
theorem tcp_add_only {ss ss' : Socks} {result : core.result.Result sockets.TcpHandle sockets.Full}
    (run : sockets.SocketSet.add_tcp tcp udp ss = ok (result, ss')) : ss' = { ss with tcp := ss'.tcp } := by
  unfold sockets.SocketSet.add_tcp at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
  rfl

local notation "HostCalls" => List (TcpLayerTopJoin.TcpSettleCall × TcpLayerTopJoin.TcpSettleAnswer)

variable (tcp) in
/-- The host calls of `finish_open`: those of `give_changed` from the settings of a fresh connection to
the ones the entry holds, on the table with the entry written and the input marked. -/
def tcpFinishOpenCalls (ts : TcpSocks) (at_ : Usize) (nm : fictionet_interface_streams.tcp.TcpName)
    (listen : sockets.ListenEndpoint) : Result HostCalls := do
  let settings ← sockets.tcp.TcpSockets.settings_at tcp ts at_
  let view ← tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut ts.entries
  let got ← core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry) view.1 at_
  let marked ← sockets.tcp.TcpSockets.mark_input tcp
    { ts with
      entries := view.2 (got.2 (got.1.map fun e =>
        { e with opened := some nm.generation, listen := listen, icmp := none, abandoned := 0#u64, room := 0#usize })),
      called := true }
  tcpGiveChangedCalls tcp marked nm sockets.tcp.Settings.OPENED settings

/-- `finish_open` makes the host calls `tcpFinishOpenCalls` names. -/
theorem tcp_finish_open_calls {ts ts' : TcpSocks} {at_ : Usize} {nm : fictionet_interface_streams.tcp.TcpName}
    {listen : sockets.ListenEndpoint}
    (run : sockets.tcp.TcpSockets.finish_open tcp ts at_ nm listen = ok ts') :
    ∃ calls, tcpFinishOpenCalls tcp ts at_ nm listen = ok calls ∧
      TcpTableRanCalls tcp laws mtu opens timed ts calls ts' := by
  unfold sockets.tcp.TcpSockets.finish_open at run
  obtain ⟨settings, held, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨view, back⟩, viewed, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨⟨entry, put⟩, got, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨⟨t, name1⟩, wrote, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  have shape : t = back (put (entry.map fun e =>
      { e with opened := some nm.generation, listen := listen, icmp := none, abandoned := 0#u64, room := 0#usize })) ∧
      name1 = nm := by
    cases entry <;> exact ⟨(Prod.mk.inj (Library.ok_inj wrote)).1.symm, (Prod.mk.inj (Library.ok_inj wrote)).2.symm⟩
  obtain ⟨rfl, rfl⟩ := shape
  obtain ⟨ts1, mark, run⟩ := Library.bind_ok_inv run
  obtain ⟨calls, named, ran⟩ := tcp_give_changed_calls (laws := laws) (mtu := mtu) run
  exact ⟨calls, by simp only [tcpFinishOpenCalls, held, viewed, got, mark, named, Std.bind_ok],
    (TcpTableRanCalls.of_host (two := ts1) (by simpa using tcp_mark_input_host mark)
      ((StackEffect.ClockKept.mark_input_leaves rfl).of_run mark)).trans ran⟩

variable (tcp) in
/-- The host call of `abort_before_open`: the ABORT at the place, at the clock of the table. -/
def tcpAbortBeforeOpenCalls (ts : TcpSocks) (at_ : Usize) : Result HostCalls := do
  let call ← tcpAbortAtCall tcp ts.host ts.now at_
  ok [call]

/-- `abort_before_open` makes the host call `tcpAbortBeforeOpenCalls` names. -/
theorem tcp_abort_before_open_calls (law : RowsLawful TcpRows) {ts ts' : TcpSocks} {at_ : Usize}
    (run : sockets.tcp_calls.TcpSockets.abort_before_open tcp ts at_ = ok ts') :
    ∃ calls, tcpAbortBeforeOpenCalls tcp ts at_ = ok calls ∧ TcpTableRanCalls tcp laws mtu opens timed ts calls ts' :=
      by
  unfold sockets.tcp_calls.TcpSockets.abort_before_open at run
  obtain ⟨⟨aborted, host⟩, abort, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨⟨host1, _⟩, answer, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  have same : host1 = host := by cases aborted <;> exact (Library.ok_pair_inj answer).1.symm
  subst host1
  obtain ⟨call, named, ran⟩ := TcpTableRanCalls.of_abort_at (laws := laws) (mtu := mtu) (one := ts)
    (two := { ts with host }) law abort
  have calls : tcpAbortBeforeOpenCalls tcp ts at_ = ok [call] := by
    simp only [tcpAbortBeforeOpenCalls, named, Std.bind_ok]
  split at run
  · exact ⟨_, calls, ran.then_host (tcp_mark_input_host run)
      ((StackEffect.ClockKept.mark_input_leaves rfl).of_run run)⟩
  · cases Library.ok_inj run; exact ⟨_, calls, ran⟩

theorem tcp_abort_before_open_ran (law : RowsLawful TcpRows) {ts ts' : TcpSocks} {at_ : Usize}
    (run : sockets.tcp_calls.TcpSockets.abort_before_open tcp ts at_ = ok ts') :
      TcpTableRan tcp laws mtu opens timed ts ts' :=
  let ⟨_, _, named⟩ := tcp_abort_before_open_calls (laws := laws) (mtu := mtu) law run
  named.ran

variable (tcp) in
/-- The host calls of `open_refused`: none unless the host refused for want of room; then those of
`pull_reports`, and, when a report was taken, the open once more on the host the pulls left. -/
def tcpOpenRefusedCalls (ts : TcpSocks) (call : fictionet_interface_streams.tcp.TcpHostCall) :
    fictionet_interface_streams.tcp.TcpError → Result HostCalls
  | .InsufficientResources => do
    let pulls ← tcpPullCalls tcp ts.now ts
    let pulled ← sockets.tcp.TcpSockets.pull_reports tcp ts ts.now
    if pulled.1 then do
      let said ← Tcp.host_call TcpMem pulled.2.host pulled.2.now call
      ok (pulls ++ [(.inl (call, tcpNoOctets), .inl (said.1, []))])
    else ok pulls
  | _ => ok []

/-- `open_refused` makes the host calls `tcpOpenRefusedCalls` names. `again` is the second try. -/
theorem tcp_open_refused_calls (law : RowsLawful TcpRows) {ts ts' : TcpSocks}
    {call : fictionet_interface_streams.tcp.TcpHostCall} {error : fictionet_interface_streams.tcp.TcpError}
    {result : OpenAnswer}
    (again : ∀ {one : TcpSocks} {host answer}, TcpTableRan tcp laws mtu opens timed ts one →
      one.host.device_mtu = ts.host.device_mtu → Tcp.host_call TcpMem one.host one.now call = ok (answer, host) →
      TcpTableRanCalls tcp laws mtu opens timed one [(.inl (call, tcpNoOctets), .inl (answer, []))] { one with host })
    (run : sockets.tcp_calls.TcpSockets.open_refused tcp ts call error = ok (result, ts')) :
    ∃ calls, tcpOpenRefusedCalls tcp ts call error = ok calls ∧
      TcpTableRanCalls tcp laws mtu opens timed ts calls ts' := by
  unfold sockets.tcp_calls.TcpSockets.open_refused at run
  obtain ⟨b, flag, run⟩ := Library.bind_ok_inv run
  cases error with
  | InsufficientResources =>
    cases Library.ok_inj flag
    simp only [↓reduceIte] at run
    obtain ⟨⟨got, ts1⟩, pulled, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    obtain ⟨pulls, named, ran⟩ := tcp_pull_reports_calls (laws := laws) (mtu := mtu) pulled
    split at run
    next yes =>
      obtain ⟨⟨answer, host⟩, called, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      have last : ts' = { ts1 with host } := by cases answer <;> exact (Library.ok_pair_inj run).2.symm
      subst last
      refine ⟨pulls ++ [(.inl (call, tcpNoOctets), .inl (answer, []))], ?_,
        ran.trans (again ran.ran (tcp_pull_reports_keeps_mtu law pulled) called)⟩
      simp only [tcpOpenRefusedCalls, named, pulled, Std.bind_ok, eq_true yes, ↓reduceIte, called]
    next no =>
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      exact ⟨pulls, by simp only [tcpOpenRefusedCalls, named, pulled, Std.bind_ok, eq_false no, ↓reduceIte], ran⟩
  | _ =>
    cases Library.ok_inj flag
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    exact ⟨[], by simp only [tcpOpenRefusedCalls], .refl _⟩

/-- What an open does once the host refused it: one more try after the reports. `again`
is that try. -/
theorem tcp_open_refused_ran (law : RowsLawful TcpRows) {ts ts' : TcpSocks}
    {call : fictionet_interface_streams.tcp.TcpHostCall} {error : fictionet_interface_streams.tcp.TcpError}
    {result : OpenAnswer}
    (again : ∀ {one : TcpSocks} {host answer}, TcpTableRan tcp laws mtu opens timed ts one →
      one.host.device_mtu = ts.host.device_mtu → Tcp.host_call TcpMem one.host one.now call = ok (answer, host) →
      TcpTableRanCalls tcp laws mtu opens timed one [(.inl (call, tcpNoOctets), .inl (answer, []))] { one with host })
    (run : sockets.tcp_calls.TcpSockets.open_refused tcp ts call error = ok (result, ts')) :
    TcpTableRan tcp laws mtu opens timed ts ts' :=
  let ⟨_, _, named⟩ := tcp_open_refused_calls (laws := laws) (mtu := mtu) law again run
  named.ran

variable (tcp) in
/-- The host calls of `open_passive`: the passive OPEN at the clock of the table, and, when the host
refused it, those of `open_refused` after it. -/
def tcpOpenPassiveCalls (ts : TcpSocks) (at_ : Usize) (port : U16) (bound : fictionet_interface_streams.tcp.TcpBound) :
    Result HostCalls := do
  let said ← Tcp.host_call TcpMem ts.host ts.now (.OpenPassive at_ port bound)
  match said.1 with
  | .Refused e => do
    let rest ← tcpOpenRefusedCalls tcp { ts with host := said.2 } (.OpenPassive at_ port bound) e
    ok ((.inl (.OpenPassive at_ port bound, tcpNoOctets), .inl (said.1, [])) :: rest)
  | _ => ok [(.inl (.OpenPassive at_ port bound, tcpNoOctets), .inl (said.1, []))]

/-- `open_passive` makes the host calls `tcpOpenPassiveCalls` names. -/
theorem tcp_open_passive_calls (law : RowsLawful TcpRows) {ts ts' : TcpSocks} {at_ : Usize} {port : U16}
    {bound : fictionet_interface_streams.tcp.TcpBound} {result : OpenAnswer} (asked : opens at_)
    (run : sockets.tcp_calls.TcpSockets.open_passive tcp ts at_ port bound = ok (result, ts')) :
    ∃ calls, tcpOpenPassiveCalls tcp ts at_ port bound = ok calls ∧
      TcpTableRanCalls tcp laws mtu opens timed ts calls ts' := by
  unfold sockets.tcp_calls.TcpSockets.open_passive at run
  obtain ⟨⟨said, host⟩, called, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  have within : ∀ row, TcpLayerTopJoin.openedRow (.OpenPassive at_ port bound) = some row → opens row :=
    fun _ same => by cases same; exact asked
  have opened : TcpTableRanCalls tcp laws mtu opens timed ts
      [(.inl (.OpenPassive at_ port bound, tcpNoOctets), .inl (said, []))] { ts with host } :=
    .of_host_call (call := .OpenPassive at_ port bound) ⟨nofun, nofun⟩ nofun within called
  cases said with
  | Refused e =>
    obtain ⟨rest, named, ran⟩ := tcp_open_refused_calls (laws := laws) (mtu := mtu) law
      (call := .OpenPassive at_ port bound)
      (fun _ _ called => .of_host_call (call := .OpenPassive at_ port bound) ⟨nofun, nofun⟩ nofun within called) run
    refine ⟨_ :: rest, ?_, opened.trans ran⟩
    simp only [tcpOpenPassiveCalls, called, Std.bind_ok, named]
  | Named _ | Taken | Received _ | Status _ =>
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    exact ⟨_, by simp only [tcpOpenPassiveCalls, called, Std.bind_ok], opened⟩

theorem tcp_open_passive_ran (law : RowsLawful TcpRows) {ts ts' : TcpSocks} {at_ : Usize} {port : U16}
    {bound : fictionet_interface_streams.tcp.TcpBound} {result : OpenAnswer} (asked : opens at_)
    (run : sockets.tcp_calls.TcpSockets.open_passive tcp ts at_ port bound = ok (result, ts')) :
    TcpTableRan tcp laws mtu opens timed ts ts' :=
  let ⟨_, _, named⟩ := tcp_open_passive_calls (laws := laws) (mtu := mtu) law asked run
  named.ran

variable (tcp) in
/-- The host calls of `listen_after_time_wait`: none unless the row is in TIME-WAIT; then the ABORT at
the place and those of `open_passive` on the table the abort left. -/
def tcpListenAfterTimeWaitCalls (ts : TcpSocks) (at_ : Usize) (port : U16)
    (bound : fictionet_interface_streams.tcp.TcpBound) : Result HostCalls := do
  let state ← stream.Tcp.row_state TcpMem ts.host at_
  match state with
  | some .TimeWait => do
    let first ← tcpAbortBeforeOpenCalls tcp ts at_
    let aborted ← sockets.tcp_calls.TcpSockets.abort_before_open tcp ts at_
    let rest ← tcpOpenPassiveCalls tcp aborted at_ port bound
    ok (first ++ rest)
  | _ => ok []

/-- `listen_after_time_wait` makes the host calls `tcpListenAfterTimeWaitCalls` names. -/
theorem tcp_listen_after_time_wait_calls (law : RowsLawful TcpRows) {ts ts' : TcpSocks} {at_ : Usize} {port : U16}
    {bound : fictionet_interface_streams.tcp.TcpBound}
    {result : core.result.Result fictionet_interface_streams.tcp.TcpName sockets.tcp.ListenError} (asked : opens at_)
    (run : sockets.tcp_calls.TcpSockets.listen_after_time_wait tcp ts at_ port bound = ok (result, ts')) :
    ∃ calls, tcpListenAfterTimeWaitCalls tcp ts at_ port bound = ok calls ∧
      TcpTableRanCalls tcp laws mtu opens timed ts calls ts' := by
  unfold sockets.tcp_calls.TcpSockets.listen_after_time_wait at run
  obtain ⟨state, state_, run⟩ := Library.bind_ok_inv run
  obtain ⟨b, flag, run⟩ := Library.bind_ok_inv run
  have idle : b = false → ∀ calls, tcpListenAfterTimeWaitCalls tcp ts at_ port bound = ok calls → calls = [] →
      ∃ calls, tcpListenAfterTimeWaitCalls tcp ts at_ port bound = ok calls ∧
        TcpTableRanCalls tcp laws mtu opens timed ts calls ts' := by
    intro no calls named none_
    subst no none_
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    exact ⟨[], named, .refl _⟩
  cases state with
  | none =>
    exact idle (Library.ok_inj flag).symm [] (by simp only [tcpListenAfterTimeWaitCalls, state_, Std.bind_ok]) rfl
  | some st =>
    cases st with
    | TimeWait =>
      cases Library.ok_inj flag
      simp only [↓reduceIte] at run
      obtain ⟨ts1, aborted, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨again, ts2⟩, open2, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      obtain ⟨first, firstNamed, ran⟩ := tcp_abort_before_open_calls (laws := laws) (mtu := mtu) law aborted
      obtain ⟨rest, restNamed, ran2⟩ := tcp_open_passive_calls (laws := laws) (mtu := mtu) law asked open2
      have last : ts' = ts2 := by cases again <;> exact (Library.ok_pair_inj run).2.symm
      subst last
      exact ⟨first ++ rest, by simp only [tcpListenAfterTimeWaitCalls, state_, Std.bind_ok, firstNamed, aborted,
        restNamed], ran.trans ran2⟩
    | _ =>
      exact idle (Library.ok_inj flag).symm [] (by simp only [tcpListenAfterTimeWaitCalls, state_, Std.bind_ok]) rfl

variable (tcp) in
/-- The host calls of `listen`, read off its own path: none for a handle the table does not hold or a
port of zero; else those of `open_passive`, then, when the host refused, those of
`listen_after_time_wait`, and, when a connection was named, those of `finish_open`. -/
def tcpListenCalls (ts : TcpSocks) (h : sockets.TcpHandle) (endpoint : sockets.ListenEndpoint) :
    Result HostCalls := do
  let found ← sockets.tcp.TcpSockets.row_of tcp ts h
  match found with
  | .Err _ => ok []
  | .Ok at_ =>
    if endpoint.port = 0#u16 then ok []
    else
      let bound ← sockets.tcp.bound_of endpoint.address
      let first ← tcpOpenPassiveCalls tcp ts at_ endpoint.port bound
      let opened ← sockets.tcp_calls.TcpSockets.open_passive tcp ts at_ endpoint.port bound
      match opened.1 with
      | .Ok nm => do
        let rest ← tcpFinishOpenCalls tcp opened.2 at_ nm endpoint
        ok (first ++ rest)
      | .Err _ => do
        let second ← tcpListenAfterTimeWaitCalls tcp opened.2 at_ endpoint.port bound
        let waited ← sockets.tcp_calls.TcpSockets.listen_after_time_wait tcp opened.2 at_ endpoint.port bound
        let named ← core.result.Result.Insts.CoreOpsTry.branch waited.1
        match named with
        | .Continue nm => do
          let rest ← tcpFinishOpenCalls tcp waited.2 at_ nm endpoint
          ok (first ++ second ++ rest)
        | .Break _ => ok (first ++ second)

/-- `listen` makes the host calls `tcpListenCalls` names. -/
theorem public_tcp_listen_calls (law : RowsLawful TcpRows) {ts ts' : TcpSocks} {h : sockets.TcpHandle}
    {endpoint : sockets.ListenEndpoint} {result : core.result.Result Unit sockets.tcp.ListenError}
    (asked : ∀ at_, sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok at_) → opens at_)
    (run : sockets.tcp_calls.TcpSockets.listen tcp ts h endpoint = ok (result, ts')) :
    ∃ calls, tcpListenCalls tcp ts h endpoint = ok calls ∧ TcpTableRanCalls tcp laws mtu opens timed ts calls ts' := by
  unfold sockets.tcp_calls.TcpSockets.listen at run
  obtain ⟨found, row, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ =>
    dsimp only at run; obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    exact ⟨[], by simp only [tcpListenCalls, row, Std.bind_ok], .refl _⟩
  | Ok at_ =>
    dsimp only at run
    split at run
    next zero =>
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      exact ⟨[], by simp only [tcpListenCalls, row, Std.bind_ok, eq_true zero, ↓reduceIte], .refl _⟩
    next port =>
      obtain ⟨bound, bound_, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨opened, ts1⟩, open_, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      obtain ⟨first, firstNamed, ran⟩ := tcp_open_passive_calls (laws := laws) (mtu := mtu) law (asked at_ row) open_
      cases opened with
      | Ok nm =>
        obtain ⟨_, finished, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
        obtain ⟨rest, restNamed, ran2⟩ := tcp_finish_open_calls (laws := laws) (mtu := mtu) finished
        exact ⟨first ++ rest, by simp only [tcpListenCalls, row, Std.bind_ok, eq_false port, ↓reduceIte, bound_,
          firstNamed, open_, restNamed], ran.trans ran2⟩
      | Err _ =>
        obtain ⟨⟨r2, ts2⟩, waited, run⟩ := Library.bind_ok_inv run
        simp only [Std.uncurry_apply_pair] at run
        obtain ⟨second, secondNamed, ran2⟩ :=
          tcp_listen_after_time_wait_calls (laws := laws) (mtu := mtu) law (asked at_ row) waited
        obtain ⟨named, branch, run⟩ := Library.bind_ok_inv run
        cases named with
        | Continue nm =>
          obtain ⟨_, finished, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
          obtain ⟨rest, restNamed, ran3⟩ := tcp_finish_open_calls (laws := laws) (mtu := mtu) finished
          exact ⟨first ++ second ++ rest, by simp only [tcpListenCalls, row, Std.bind_ok, eq_false port, ↓reduceIte,
            bound_, firstNamed, open_, secondNamed, waited, branch, restNamed], (ran.trans ran2).trans ran3⟩
        | Break _ =>
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
          exact ⟨first ++ second, by simp only [tcpListenCalls, row, Std.bind_ok, eq_false port, ↓reduceIte,
            bound_, firstNamed, open_, secondNamed, waited, branch], ran.trans ran2⟩

/-- `listen` makes a passive OPEN of the handle's row, an ABORT and a second one after a TIME-WAIT, and
then one call for each setting. -/
theorem public_tcp_listen_ran (law : RowsLawful TcpRows) {ts ts' : TcpSocks} {h : sockets.TcpHandle}
    {endpoint : sockets.ListenEndpoint} {result : core.result.Result Unit sockets.tcp.ListenError}
    (asked : ∀ at_, sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok at_) → opens at_)
    (run : sockets.tcp_calls.TcpSockets.listen tcp ts h endpoint = ok (result, ts')) :
    TcpTableRan tcp laws mtu opens timed ts ts' :=
  let ⟨_, _, named⟩ := public_tcp_listen_calls (laws := laws) (mtu := mtu) (opens := opens) (timed := timed)
    law asked run
  named.ran

/-! ## What `finish_open` and `listen` leave in the entries table -/

private theorem list_set_opt_none'' {α : Type} (l : List α) (i : Nat) : l.set_opt i none = l := by
  induction l generalizing i with
  | nil => simp
  | cons _ _ ih => cases i <;> simp_all

private theorem list_set_opt_some'' {α : Type} (l : List α) (i : Nat) (x : α) :
    l.set_opt i (some x) = l.set i x := by
  induction l generalizing i with
  | nil => simp
  | cons _ _ ih => cases i <;> simp_all

/-- `finish_open` writes `opened`, `listen`, `icmp`, `abandoned` and `room` on row `at_`, leaves
every other row and the table's metadata as they were, and makes only `Set` calls on `nm`. -/
theorem tcp_finish_open_entries
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ts ts' : TcpSocks} {at_ : Usize} {nm : fictionet_interface_streams.tcp.TcpName}
    {listen : sockets.ListenEndpoint} {calls : HostCalls} {es : Slice sockets.TcpEntry}
    (run : sockets.tcp.TcpSockets.finish_open tcp ts at_ nm listen = ok ts')
    (named : tcpFinishOpenCalls tcp ts at_ nm listen = ok calls)
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es) :
    ts'.set = ts.set ∧ ts'.count = ts.count ∧ ts'.now = ts.now ∧ ts'.epoch = ts.epoch ∧
    (∀ c ∈ calls, ∃ s ans, c = (.inl (.Set nm s, tcpNoOctets), .inl (ans, []))) ∧
    (∀ e, es[at_]? = some e → ∃ tsPre, tcpGiveChangedCalls tcp tsPre nm sockets.tcp.Settings.OPENED e.settings = ok calls) ∧
    ∃ es', tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts'.entries = ok es' ∧
      es'.length = es.length ∧
      (∀ e, es[at_]? = some e →
        es'[at_]? = some { e with opened := some nm.generation, listen := listen, icmp := none,
          abandoned := 0#u64, room := 0#usize }) ∧
      (∀ j, j ≠ at_ → es'[j]? = es[j]?) := by
  unfold sockets.tcp.TcpSockets.finish_open at run
  unfold tcpFinishOpenCalls at named
  obtain ⟨settings, held, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨view, back⟩, viewed, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨⟨entry, put⟩, got, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨⟨t, name1⟩, wrote, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  have shape : t = back (put (entry.map fun e =>
      { e with opened := some nm.generation, listen := listen, icmp := none, abandoned := 0#u64, room := 0#usize })) ∧
      name1 = nm := by
    cases entry <;> exact ⟨(Prod.mk.inj (Library.ok_inj wrote)).1.symm, (Prod.mk.inj (Library.ok_inj wrote)).2.symm⟩
  obtain ⟨rfl, rfl⟩ := shape
  obtain ⟨ts1, mark, run⟩ := Library.bind_ok_inv run
  rw [held, Std.bind_ok, viewed, Std.bind_ok, got, Std.bind_ok, mark, Std.bind_ok] at named
  obtain ⟨hE, hS, hC, hN, hEp, hSets⟩ := tcp_give_changed_entries run named
  cases Library.ok_inj ((StackEffect.tcpSockets_mark_input_eq _).symm.trans mark)
  obtain ⟨es0, back0, hRef0, hMut0, hBack0⟩ := entriesLaw ts.entries
  obtain rfl := Library.ok_inj (read.symm.trans hRef0)
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (viewed.symm.trans hMut0)
  have hGetMut : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry) view at_ =
      ok (view[at_]?, fun y => view.set_opt at_ y) := by
    unfold core.slice.Slice.get_mut core.slice.index.SliceIndexUsizeSlice; rfl
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (got.symm.trans hGetMut))
  have hSettingsAt : ∀ e, view[at_]? = some e → settings = e.settings := by
    intro e hAt
    unfold sockets.tcp.TcpSockets.settings_at at held
    rw [read, Std.bind_ok] at held
    have hGet : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice sockets.TcpEntry) view at_ =
        ok (some e) := by
      unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice
      simpa using congrArg Result.ok hAt
    rw [hGet, Std.bind_ok] at held
    exact (Library.ok_inj held).symm
  let es1 := view.set_opt at_ (view[at_]?.map fun e =>
    { e with opened := some nm.generation, listen := listen, icmp := none, abandoned := 0#u64, room := 0#usize })
  have hLen1 : es1.length = view.length := by simp [es1, Slice.length, List.length_set_opt]
  have hRef1 : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts'.entries = ok es1 := by
    rw [hE]; exact hBack0 es1 hLen1
  refine ⟨hS, hC, hN, hEp, hSets, fun e hAt => ⟨_, by rw [← hSettingsAt e hAt]; exact named⟩, es1, hRef1, hLen1, ?_, ?_⟩
  · intro e hAt
    have hBound : at_.val < view.val.length := (List.getElem?_eq_some_iff.mp hAt).1
    dsimp only [es1]
    rw [hAt, Option.map_some]
    change (view.set_opt at_ (some _)).val[at_.val]? = some _
    rw [Slice.set_opt_val_eq, list_set_opt_some'', List.getElem?_set_self hBound]
  · intro j hNe
    have hNeVal : at_.val ≠ j.val := fun eq => hNe (UScalar.eq_of_val_eq eq.symm)
    dsimp only [es1]
    cases hAt : view[at_]? with
    | none =>
      rw [Option.map_none]
      change (view.set_opt at_ none).val[j.val]? = view.val[j.val]?
      rw [Slice.set_opt_val_eq, list_set_opt_none'']
    | some e =>
      rw [Option.map_some]
      change (view.set_opt at_ (some _)).val[j.val]? = view.val[j.val]?
      rw [Slice.set_opt_val_eq, list_set_opt_some'', List.getElem?_set_ne hNeVal]

/-- `abort_before_open` leaves the entries and table metadata unchanged, and makes one `Abort` call
whose answer is either `Taken` or `Refused`. -/
theorem tcp_abort_before_open_entries {ts ts' : TcpSocks} {at_ : Usize} {calls : HostCalls}
    (run : sockets.tcp_calls.TcpSockets.abort_before_open tcp ts at_ = ok ts')
    (named : tcpAbortBeforeOpenCalls tcp ts at_ = ok calls) :
    ts'.entries = ts.entries ∧ ts'.set = ts.set ∧ ts'.count = ts.count ∧ ts'.now = ts.now ∧ ts'.epoch = ts.epoch ∧
      ∃ number ans, calls = [(.inl (.Abort ⟨at_, number⟩, tcpNoOctets), .inl (ans, []))] ∧
        (ans = .Taken ∨ ∃ e, ans = .Refused e) := by
  unfold sockets.tcp_calls.TcpSockets.abort_before_open at run
  obtain ⟨⟨aborted, host⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨⟨host1, _⟩, answer, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  have same : host1 = host := by cases aborted <;> exact (Library.ok_pair_inj answer).1.symm
  subst host1
  have frame : ts'.entries = ts.entries ∧ ts'.set = ts.set ∧ ts'.count = ts.count ∧ ts'.now = ts.now ∧
      ts'.epoch = ts.epoch := by
    split at run
    · cases Library.ok_inj ((StackEffect.tcpSockets_mark_input_eq _).symm.trans run)
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · cases Library.ok_inj run; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  unfold tcpAbortBeforeOpenCalls tcpAbortAtCall at named
  obtain ⟨call, hcall, named⟩ := Library.bind_ok_inv named
  obtain rfl := Library.ok_inj named
  obtain ⟨place, _, hcall⟩ := Library.bind_ok_inv hcall
  obtain ⟨said, hSaid, hcall⟩ := Library.bind_ok_inv hcall
  obtain rfl := Library.ok_inj hcall
  exact ⟨frame.1, frame.2.1, frame.2.2.1, frame.2.2.2.1, frame.2.2.2.2, (tcpPlaceName at_ place.1).generation, said.1,
    by rw [← tcpPlaceName_at],
    (TcpTop.host_call_abort_answer hSaid).1⟩

/-- `open_refused` keeps the table metadata, updates each entry by the reports pulled in
`tcpOpenRefusedCalls`, and on `Ok nm` ends with the `Named nm` answer to `call`. -/
theorem tcp_open_refused_entries
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ts ts' : TcpSocks} {call : fictionet_interface_streams.tcp.TcpHostCall}
    {error : fictionet_interface_streams.tcp.TcpError} {result : OpenAnswer}
    {calls : HostCalls} {es : Slice sockets.TcpEntry}
    (run : sockets.tcp_calls.TcpSockets.open_refused tcp ts call error = ok (result, ts'))
    (named : tcpOpenRefusedCalls tcp ts call error = ok calls)
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es) :
    ts'.set = ts.set ∧ ts'.count = ts.count ∧ ts'.now = ts.now ∧ ts'.epoch = ts.epoch ∧
    (∃ es', tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts'.entries = ok es' ∧
      es'.length = es.length ∧
      ∀ (j : Usize) (e : sockets.TcpEntry), es[j]? = some e →
        es'[j]? = some (tcpEntryAfterCalls j e calls)) ∧
    match result with
    | .Ok nm =>
      ∃ pulls s0 s1,
        Tcp.host_call TcpMem s0 ts.now call = ok (.Named nm, s1) ∧
        calls = pulls ++ [(.inl (call, tcpNoOctets), .inl (.Named nm, []))] ∧
        ∀ c ∈ pulls, ∃ p, c = (.inr (.inr ()), .inr (.inr p))
    | .Err _ =>
      ∀ c ∈ calls, (∃ p, c = (.inr (.inr ()), .inr (.inr p))) ∨
        (∃ ans s0 s1, Tcp.host_call TcpMem s0 ts.now call = ok (ans, s1) ∧
          (∀ who, ans ≠ .Named who) ∧ c = (.inl (call, tcpNoOctets), .inl (ans, []))) := by
  unfold sockets.tcp_calls.TcpSockets.open_refused at run
  obtain ⟨b, flag, run⟩ := Library.bind_ok_inv run
  cases error with
  | InsufficientResources =>
    cases Library.ok_inj flag
    simp only [↓reduceIte] at run
    obtain ⟨⟨got, ts1⟩, pulled, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    unfold tcpOpenRefusedCalls at named
    obtain ⟨pulls, pullNamed, named⟩ := Library.bind_ok_inv named
    rw [pulled, Std.bind_ok] at named
    obtain ⟨hS, hC, hN, hEp, hPulls, es1, hRef1, hLen1, hAt1⟩ :=
      tcp_pull_reports_entries entriesLaw pulled pullNamed read
    cases got with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run named
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      obtain rfl := Library.ok_inj named
      exact ⟨hS, hC, hN, hEp, ⟨es1, hRef1, hLen1, hAt1⟩, fun c hc => .inl (hPulls c hc)⟩
    | true =>
      simp only [↓reduceIte] at run named
      obtain ⟨⟨answer, host⟩, called, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      rw [called, Std.bind_ok] at named
      obtain rfl := Library.ok_inj named
      have hCalled : Tcp.host_call TcpMem ts1.host ts.now call = ok (answer, host) := by rw [← hN]; exact called
      have noRep : ∀ j e, tcpEntryAfterCalls j e (pulls ++ [(.inl (call, tcpNoOctets), .inl (answer, []))]) =
          tcpEntryAfterCalls j e pulls := by
        intro j e
        rw [tcpEntryAfterCalls_append]
        rfl
      cases answer with
      | Named nm =>
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        refine ⟨hS, hC, hN, hEp, ⟨es1, hRef1, hLen1, fun j e hAt => by rw [noRep]; exact hAt1 j e hAt⟩,
          pulls, ts1.host, host, hCalled, rfl, hPulls⟩
      | Refused _ | Taken | Received _ | Status _ =>
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        refine ⟨hS, hC, hN, hEp, ⟨es1, hRef1, hLen1, fun j e hAt => by rw [noRep]; exact hAt1 j e hAt⟩, ?_⟩
        intro c hc
        rcases List.mem_append.mp hc with h | h
        · exact .inl (hPulls c h)
        · cases List.mem_singleton.mp h
          exact .inr ⟨_, ts1.host, host, hCalled, fun _ hEq => by cases hEq, rfl⟩
  | _ =>
    cases Library.ok_inj flag
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    unfold tcpOpenRefusedCalls at named
    obtain rfl := Library.ok_inj named
    exact ⟨rfl, rfl, rfl, rfl, ⟨es, read, rfl, fun _ _ h => h⟩, fun _ h => nomatch h⟩

/-- `open_passive` keeps the table metadata, updates each entry by the reports pulled in
`tcpOpenPassiveCalls`, and on `Ok nm` ends with the `Named nm` answer to `OpenPassive` on row `at_`. -/
theorem tcp_open_passive_entries
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (laws : TcpLayerTopInv.TcpStorageLaws TcpMem)
    {ts ts' : TcpSocks} {at_ : Usize} {port : U16} {bound : fictionet_interface_streams.tcp.TcpBound}
    {result : OpenAnswer} {calls : HostCalls} {es : Slice sockets.TcpEntry}
    (run : sockets.tcp_calls.TcpSockets.open_passive tcp ts at_ port bound = ok (result, ts'))
    (named : tcpOpenPassiveCalls tcp ts at_ port bound = ok calls)
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es) :
    ts'.set = ts.set ∧ ts'.count = ts.count ∧ ts'.now = ts.now ∧ ts'.epoch = ts.epoch ∧
    (∃ es', tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts'.entries = ok es' ∧
      es'.length = es.length ∧
      ∀ (j : Usize) (e : sockets.TcpEntry), es[j]? = some e →
        es'[j]? = some (tcpEntryAfterCalls j e calls)) ∧
    match result with
    | .Ok nm =>
      nm.row = at_ ∧
      ∃ pre, calls = pre ++ [(.inl (.OpenPassive at_ port bound, tcpNoOctets), .inl (.Named nm, []))] ∧
        ∀ c ∈ pre, (∃ p, c = (.inr (.inr ()), .inr (.inr p))) ∨
          (∃ e, c = (.inl (.OpenPassive at_ port bound, tcpNoOctets), .inl (.Refused e, [])))
    | .Err _ =>
      ∀ c ∈ calls, (∃ p, c = (.inr (.inr ()), .inr (.inr p))) ∨
        (∃ e, c = (.inl (.OpenPassive at_ port bound, tcpNoOctets), .inl (.Refused e, []))) := by
  unfold sockets.tcp_calls.TcpSockets.open_passive at run
  unfold tcpOpenPassiveCalls at named
  obtain ⟨⟨said, host⟩, called, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  rw [called, Std.bind_ok] at named
  have hShape := TcpTop.host_call_open_passive_answer laws called
  cases said with
  | Named nm =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    obtain rfl := Library.ok_inj named
    have hRow : nm.row = at_ := by
      rcases hShape with ⟨g, hEq, _, _⟩ | ⟨_, hEq, _⟩
      · cases hEq; rfl
      · cases hEq
    exact ⟨rfl, rfl, rfl, rfl, ⟨es, read, rfl, fun _ _ h => h⟩, hRow, [], rfl, fun _ h => nomatch h⟩
  | Refused e =>
    obtain ⟨rest, restNamed, named⟩ := Library.bind_ok_inv named
    obtain rfl := Library.ok_inj named
    obtain ⟨hS, hC, hN, hEp, ⟨es', hRef', hLen', hAt'⟩, hCalls⟩ :=
      tcp_open_refused_entries entriesLaw run restNamed read
    refine ⟨hS, hC, hN, hEp, ⟨es', hRef', hLen', hAt'⟩, ?_⟩
    cases result with
    | Ok nm =>
      obtain ⟨pulls, s0, s1, hCall2, rfl, hPulls⟩ := hCalls
      have hRow : nm.row = at_ := by
        rcases TcpTop.host_call_open_passive_answer laws hCall2 with ⟨g, hEq, _, _⟩ | ⟨_, hEq, _⟩
        · cases hEq; rfl
        · cases hEq
      refine ⟨hRow, (.inl (.OpenPassive at_ port bound, tcpNoOctets), .inl (.Refused e, [])) :: pulls, rfl, ?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | mem
      · exact .inr ⟨e, rfl⟩
      · exact .inl (hPulls c mem)
    | Err _ =>
      intro c hc
      rcases List.mem_cons.mp hc with rfl | mem
      · exact .inr ⟨e, rfl⟩
      · rcases hCalls c mem with hP | ⟨ans, s0, s1, hCall2, hNe, rfl⟩
        · exact .inl hP
        · rcases TcpTop.host_call_open_passive_answer laws hCall2 with ⟨g, hEq, _, _⟩ | ⟨e2, hEq, _⟩
          · exact (hNe _ hEq).elim
          · subst hEq; exact .inr ⟨e2, rfl⟩
  | Taken | Received _ | Status _ =>
    rcases hShape with ⟨_, hEq, _, _⟩ | ⟨_, hEq, _⟩ <;> cases hEq

/-- `listen_after_time_wait` keeps the table metadata, updates each entry by the reports pulled in
`tcpListenAfterTimeWaitCalls`, and on `Ok nm` ends with the `Named nm` answer to `OpenPassive` on
row `at_`. -/
theorem tcp_listen_after_time_wait_entries
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (laws : TcpLayerTopInv.TcpStorageLaws TcpMem)
    {ts ts' : TcpSocks} {at_ : Usize} {port : U16} {bound : fictionet_interface_streams.tcp.TcpBound}
    {result : core.result.Result fictionet_interface_streams.tcp.TcpName sockets.tcp.ListenError}
    {calls : HostCalls} {es : Slice sockets.TcpEntry}
    (run : sockets.tcp_calls.TcpSockets.listen_after_time_wait tcp ts at_ port bound = ok (result, ts'))
    (named : tcpListenAfterTimeWaitCalls tcp ts at_ port bound = ok calls)
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es) :
    ts'.set = ts.set ∧ ts'.count = ts.count ∧ ts'.now = ts.now ∧ ts'.epoch = ts.epoch ∧
    (∃ es', tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts'.entries = ok es' ∧
      es'.length = es.length ∧
      ∀ (j : Usize) (e : sockets.TcpEntry), es[j]? = some e →
        es'[j]? = some (tcpEntryAfterCalls j e calls)) ∧
    match result with
    | .Ok nm =>
      nm.row = at_ ∧
      ∃ pre, calls = pre ++ [(.inl (.OpenPassive at_ port bound, tcpNoOctets), .inl (.Named nm, []))] ∧
        ∀ c ∈ pre, (∃ p, c = (.inr (.inr ()), .inr (.inr p))) ∨
          (∃ e, c = (.inl (.OpenPassive at_ port bound, tcpNoOctets), .inl (.Refused e, []))) ∨
          (∃ number ans, (ans = .Taken ∨ ∃ e, ans = .Refused e) ∧
            c = (.inl (.Abort ⟨at_, number⟩, tcpNoOctets), .inl (ans, [])))
    | .Err _ =>
      ∀ c ∈ calls, (∃ p, c = (.inr (.inr ()), .inr (.inr p))) ∨
        (∃ e, c = (.inl (.OpenPassive at_ port bound, tcpNoOctets), .inl (.Refused e, []))) ∨
        (∃ number ans, (ans = .Taken ∨ ∃ e, ans = .Refused e) ∧
          c = (.inl (.Abort ⟨at_, number⟩, tcpNoOctets), .inl (ans, []))) := by
  unfold sockets.tcp_calls.TcpSockets.listen_after_time_wait at run
  unfold tcpListenAfterTimeWaitCalls at named
  obtain ⟨state, state_, run⟩ := Library.bind_ok_inv run
  obtain ⟨b, flag, run⟩ := Library.bind_ok_inv run
  rw [state_, Std.bind_ok] at named
  have idle : b = false → calls = [] →
      ts'.set = ts.set ∧ ts'.count = ts.count ∧ ts'.now = ts.now ∧ ts'.epoch = ts.epoch ∧
      (∃ es', tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts'.entries = ok es' ∧
        es'.length = es.length ∧
        ∀ (j : Usize) (e : sockets.TcpEntry), es[j]? = some e →
          es'[j]? = some (tcpEntryAfterCalls j e calls)) ∧
      match result with
      | .Ok nm =>
        nm.row = at_ ∧
        ∃ pre, calls = pre ++ [(.inl (.OpenPassive at_ port bound, tcpNoOctets), .inl (.Named nm, []))] ∧
          ∀ c ∈ pre, (∃ p, c = (.inr (.inr ()), .inr (.inr p))) ∨
            (∃ e, c = (.inl (.OpenPassive at_ port bound, tcpNoOctets), .inl (.Refused e, []))) ∨
            (∃ number ans, (ans = .Taken ∨ ∃ e, ans = .Refused e) ∧
              c = (.inl (.Abort ⟨at_, number⟩, tcpNoOctets), .inl (ans, [])))
      | .Err _ =>
        ∀ c ∈ calls, (∃ p, c = (.inr (.inr ()), .inr (.inr p))) ∨
          (∃ e, c = (.inl (.OpenPassive at_ port bound, tcpNoOctets), .inl (.Refused e, []))) ∨
          (∃ number ans, (ans = .Taken ∨ ∃ e, ans = .Refused e) ∧
            c = (.inl (.Abort ⟨at_, number⟩, tcpNoOctets), .inl (ans, []))) := by
    intro no empty
    subst no empty
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨rfl, rfl, rfl, rfl, ⟨es, read, rfl, fun _ _ h => h⟩, fun _ h => nomatch h⟩
  cases state with
  | none => exact idle (Library.ok_inj flag).symm (Library.ok_inj named).symm
  | some st =>
    cases st with
    | TimeWait =>
      cases Library.ok_inj flag
      simp only [↓reduceIte] at run
      obtain ⟨ts1, aborted, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨again, ts2⟩, open2, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      obtain ⟨first, firstNamed, named⟩ := Library.bind_ok_inv named
      rw [aborted, Std.bind_ok] at named
      obtain ⟨rest, restNamed, named⟩ := Library.bind_ok_inv named
      obtain rfl := Library.ok_inj named
      obtain ⟨hE1, hS1, hC1, hN1, hEp1, number, ans, rfl, hAns⟩ := tcp_abort_before_open_entries aborted firstNamed
      obtain ⟨hS2, hC2, hN2, hEp2, ⟨es2, hRef2, hLen2, hAt2⟩, hCalls2⟩ :=
        tcp_open_passive_entries entriesLaw laws open2 restNamed (by rw [hE1]; exact read)
      have sameEntries : ∀ j e, tcpEntryAfterCalls j e
          (([(.inl (.Abort ⟨at_, number⟩, tcpNoOctets), .inl (ans, []))]) ++ rest) = tcpEntryAfterCalls j e rest := by
        intro j e; rfl
      cases again with
      | Ok nm =>
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        obtain ⟨hRow2, pre2, rfl, hPre2⟩ := hCalls2
        refine ⟨hS2.trans hS1, hC2.trans hC1, hN2.trans hN1, hEp2.trans hEp1,
          ⟨es2, hRef2, hLen2, fun j e hAt => by rw [sameEntries]; exact hAt2 j e hAt⟩,
          hRow2, (.inl (.Abort ⟨at_, number⟩, tcpNoOctets), .inl (ans, [])) :: pre2, rfl, ?_⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl | mem
        · exact .inr (.inr ⟨number, ans, hAns, rfl⟩)
        · exact (hPre2 c mem).imp id .inl
      | Err _ =>
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        refine ⟨hS2.trans hS1, hC2.trans hC1, hN2.trans hN1, hEp2.trans hEp1,
          ⟨es2, hRef2, hLen2, fun j e hAt => by rw [sameEntries]; exact hAt2 j e hAt⟩, ?_⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl | mem
        · exact .inr (.inr ⟨number, ans, hAns, rfl⟩)
        · exact (hCalls2 c mem).imp id .inl
    | _ => exact idle (Library.ok_inj flag).symm (Library.ok_inj named).symm

/-- What `listen` leaves in the table when it answers `Ok ()`: at the handle's row, the entry has
`opened := some nm.generation`, `listen := endpoint`, `icmp := none`, `abandoned := 0`, `room := 0`,
and every other row has any reports pulled in `tcpListenCalls` applied to it (leaving it as it was
when no report was pulled for it). The connection `nm` is on the handle's row and is the one
`OpenPassive` named in `calls`, followed only by `Set` calls on `nm` from `give_changed`. -/
theorem public_tcp_listen_ok_entries
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (laws : TcpLayerTopInv.TcpStorageLaws TcpMem)
    {ts ts' : TcpSocks} {h : sockets.TcpHandle} {endpoint : sockets.ListenEndpoint}
    {calls : HostCalls} {es : Slice sockets.TcpEntry}
    (run : sockets.tcp_calls.TcpSockets.listen tcp ts h endpoint = ok (.Ok (), ts'))
    (named : tcpListenCalls tcp ts h endpoint = ok calls)
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es) :
    ts'.set = ts.set ∧ ts'.count = ts.count ∧ ts'.now = ts.now ∧ ts'.epoch = ts.epoch ∧
    ∃ slot nm bound es' pre post,
      sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok slot) ∧
      nm.row = slot ∧
      endpoint.port ≠ 0#u16 ∧
      sockets.tcp.bound_of endpoint.address = ok bound ∧
      tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts'.entries = ok es' ∧
      es'.length = es.length ∧
      (∀ e, es[slot]? = some e →
        es'[slot]? = some { e with opened := some nm.generation, listen := endpoint, icmp := none,
          abandoned := 0#u64, room := 0#usize }) ∧
      (∀ (j : Usize) (e₀ : sockets.TcpEntry), j ≠ slot → es[j]? = some e₀ →
        es'[j]? = some (tcpEntryAfterCalls j e₀ calls)) ∧
      calls = pre ++ [(.inl (.OpenPassive slot endpoint.port bound, tcpNoOctets), .inl (.Named nm, []))] ++ post ∧
      (∀ c ∈ pre, (∃ p, c = (.inr (.inr ()), .inr (.inr p))) ∨
        (∃ e, c = (.inl (.OpenPassive slot endpoint.port bound, tcpNoOctets), .inl (.Refused e, []))) ∨
        (∃ number ans, (ans = .Taken ∨ ∃ e, ans = .Refused e) ∧
          c = (.inl (.Abort ⟨slot, number⟩, tcpNoOctets), .inl (ans, [])))) ∧
      (∀ c ∈ post, ∃ s ans, c = (.inl (.Set nm s, tcpNoOctets), .inl (ans, []))) ∧
      (∀ e, es[slot]? = some e → ∃ tsPre, tcpGiveChangedCalls tcp tsPre nm sockets.tcp.Settings.OPENED e.settings = ok post) := by
  have finStep : ∀ {tsPre : TcpSocks} {slot : Usize} {nm : fictionet_interface_streams.tcp.TcpName}
      {bound : fictionet_interface_streams.tcp.TcpBound} {esPre : Slice sockets.TcpEntry}
      {preAll pre post : HostCalls},
      tsPre.set = ts.set → tsPre.count = ts.count → tsPre.now = ts.now → tsPre.epoch = ts.epoch →
      tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref tsPre.entries = ok esPre →
      esPre.length = es.length →
      (∀ (j : Usize) (e : sockets.TcpEntry), es[j]? = some e →
        esPre[j]? = some (tcpEntryAfterCalls j e preAll)) →
      preAll = pre ++ [(.inl (.OpenPassive slot endpoint.port bound, tcpNoOctets), .inl (.Named nm, []))] →
      sockets.tcp.TcpSockets.finish_open tcp tsPre slot nm endpoint = ok ts' →
      tcpFinishOpenCalls tcp tsPre slot nm endpoint = ok post →
      calls = preAll ++ post →
      sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok slot) →
      nm.row = slot →
      endpoint.port ≠ 0#u16 →
      sockets.tcp.bound_of endpoint.address = ok bound →
      (∀ c ∈ pre, (∃ p, c = (.inr (.inr ()), .inr (.inr p))) ∨
        (∃ e, c = (.inl (.OpenPassive slot endpoint.port bound, tcpNoOctets), .inl (.Refused e, []))) ∨
        (∃ number ans, (ans = .Taken ∨ ∃ e, ans = .Refused e) ∧
          c = (.inl (.Abort ⟨slot, number⟩, tcpNoOctets), .inl (ans, [])))) →
      ts'.set = ts.set ∧ ts'.count = ts.count ∧ ts'.now = ts.now ∧ ts'.epoch = ts.epoch ∧
      ∃ slot' nm' bound' es' pre' post',
        sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok slot') ∧
        nm'.row = slot' ∧
        endpoint.port ≠ 0#u16 ∧
        sockets.tcp.bound_of endpoint.address = ok bound' ∧
        tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts'.entries = ok es' ∧
        es'.length = es.length ∧
        (∀ e, es[slot']? = some e →
          es'[slot']? = some { e with opened := some nm'.generation, listen := endpoint, icmp := none,
            abandoned := 0#u64, room := 0#usize }) ∧
        (∀ (j : Usize) (e₀ : sockets.TcpEntry), j ≠ slot' → es[j]? = some e₀ →
          es'[j]? = some (tcpEntryAfterCalls j e₀ calls)) ∧
        calls = pre' ++ [(.inl (.OpenPassive slot' endpoint.port bound', tcpNoOctets), .inl (.Named nm', []))] ++ post' ∧
        (∀ c ∈ pre', (∃ p, c = (.inr (.inr ()), .inr (.inr p))) ∨
          (∃ e, c = (.inl (.OpenPassive slot' endpoint.port bound', tcpNoOctets), .inl (.Refused e, []))) ∨
          (∃ number ans, (ans = .Taken ∨ ∃ e, ans = .Refused e) ∧
            c = (.inl (.Abort ⟨slot', number⟩, tcpNoOctets), .inl (ans, [])))) ∧
        (∀ c ∈ post', ∃ s ans, c = (.inl (.Set nm' s, tcpNoOctets), .inl (ans, []))) ∧
        (∀ e, es[slot']? = some e → ∃ tsPre, tcpGiveChangedCalls tcp tsPre nm' sockets.tcp.Settings.OPENED e.settings = ok post') := by
    intro tsPre slot nm bound esPre preAll pre post hS hC hN hEp hRefPre hLenPre hAtPre hPreEq hFin hFinCalls
      hCallsEq hRow hNmRow hPort hBound hPre
    obtain ⟨hSf, hCf, hNf, hEpf, hPost, hGive, es', hRef', hLen', hSlot', hOther'⟩ :=
      tcp_finish_open_entries entriesLaw hFin hFinCalls hRefPre
    have hPostNoRep : ∀ c ∈ post, ∀ told, c ≠ (.inr (.inr ()), .inr (.inr (.Up (.Report told)))) := by
      intro c hc told hEq
      obtain ⟨_, _, hSet⟩ := hPost c hc
      rw [hEq] at hSet; cases hSet
    refine ⟨hSf.trans hS, hCf.trans hC, hNf.trans hN, hEpf.trans hEp,
      slot, nm, bound, es', pre, post, hRow, hNmRow, hPort, hBound, hRef', hLen'.trans hLenPre, ?_, ?_, ?_, hPre, hPost, ?_⟩
    · intro e hAt
      have hMid := hAtPre slot e hAt
      have hOut := hSlot' _ hMid
      have hK := tcpEntryAfterCalls_keeps slot e preAll
      have hEq : ({ tcpEntryAfterCalls slot e preAll with
            opened := some nm.generation, listen := endpoint, icmp := none, abandoned := 0#u64, room := 0#usize } :
            sockets.TcpEntry) =
          { e with opened := some nm.generation, listen := endpoint, icmp := none, abandoned := 0#u64, room := 0#usize } := by
        cases e; cases hPreE : tcpEntryAfterCalls slot _ preAll
        simp only [hPreE] at hK
        obtain ⟨rfl, rfl, rfl, _, _, rfl, _, rfl⟩ := hK
        rfl
      rwa [hEq] at hOut
    · intro j e₀ hNe hAt
      rw [hCallsEq, tcpEntryAfterCalls_append, tcpEntryAfterCalls_of_no_reports j _ hPostNoRep]
      exact (hOther' j hNe).trans (hAtPre j e₀ hAt)
    · rw [hCallsEq, hPreEq]
    · intro e hAt
      have hMid := hAtPre slot e hAt
      have hK := tcpEntryAfterCalls_keeps slot e preAll
      obtain ⟨tsG, hG⟩ := hGive _ hMid
      exact ⟨tsG, by rw [← hK.2.2.2.2.2.1]; exact hG⟩
  unfold sockets.tcp_calls.TcpSockets.listen at run
  unfold tcpListenCalls at named
  obtain ⟨found, row, run⟩ := Library.bind_ok_inv run
  rw [row, Std.bind_ok] at named
  cases found with
  | Err _ => dsimp only at run; cases (Library.ok_pair_inj run).1
  | Ok slot =>
    dsimp only at run named
    split at run
    next zero => cases (Library.ok_pair_inj run).1
    next port =>
      rw [ite_eq_right port] at named
      obtain ⟨bound, bound_, run⟩ := Library.bind_ok_inv run
      rw [bound_, Std.bind_ok] at named
      obtain ⟨⟨opened, ts1⟩, open_, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      obtain ⟨first, firstNamed, named⟩ := Library.bind_ok_inv named
      rw [open_, Std.bind_ok] at named
      obtain ⟨hS1, hC1, hN1, hEp1, ⟨es1, hRef1, hLen1, hAt1⟩, hCalls1⟩ :=
        tcp_open_passive_entries entriesLaw laws open_ firstNamed read
      cases opened with
      | Ok nm =>
        obtain ⟨ts2, finished, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
        obtain ⟨post, postNamed, named⟩ := Library.bind_ok_inv named
        obtain rfl := Library.ok_inj named
        obtain ⟨hNmRow, pre1, rfl, hPre1⟩ := hCalls1
        exact finStep hS1 hC1 hN1 hEp1 hRef1 hLen1 hAt1 rfl finished postNamed rfl row hNmRow port bound_
          (fun c hc => (hPre1 c hc).imp id .inl)
      | Err _ =>
        obtain ⟨⟨r2, ts2⟩, waited, run⟩ := Library.bind_ok_inv run
        simp only [Std.uncurry_apply_pair] at run
        obtain ⟨second, secondNamed, named⟩ := Library.bind_ok_inv named
        rw [waited, Std.bind_ok] at named
        obtain ⟨hS2, hC2, hN2, hEp2, ⟨es2, hRef2, hLen2, hAt2⟩, hCalls2⟩ :=
          tcp_listen_after_time_wait_entries entriesLaw laws waited secondNamed hRef1
        obtain ⟨bran, branch, run⟩ := Library.bind_ok_inv run
        rw [branch, Std.bind_ok] at named
        cases bran with
        | Break _ =>
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          cases (Library.ok_pair_inj run).1
        | Continue nm =>
          have r2Ok : r2 = .Ok nm := by
            cases r2 with
            | Ok x => simp [core.result.Result.Insts.CoreOpsTry.branch] at branch; rw [branch]
            | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch] at branch
          subst r2Ok
          obtain ⟨ts3, finished, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
          obtain ⟨post, postNamed, named⟩ := Library.bind_ok_inv named
          obtain rfl := Library.ok_inj named
          obtain ⟨hNmRow, pre2, rfl, hPre2⟩ := hCalls2
          refine finStep (preAll := first ++ (pre2 ++ [(.inl (.OpenPassive slot endpoint.port bound, tcpNoOctets), .inl (.Named nm, []))]))
            (pre := first ++ pre2) (hS2.trans hS1) (hC2.trans hC1) (hN2.trans hN1) (hEp2.trans hEp1)
            hRef2 (hLen2.trans hLen1)
            (fun j e hAt => by rw [tcpEntryAfterCalls_append]; exact hAt2 j _ (hAt1 j e hAt))
            (by rw [List.append_assoc]) finished postNamed (by rw [List.append_assoc]) row hNmRow port bound_ ?_
          intro c hc
          rcases List.mem_append.mp hc with h | h
          · exact (hCalls1 c h).imp id .inl
          · exact hPre2 c h

#print axioms public_tcp_listen_calls
#print axioms tcp_finish_open_entries
#print axioms public_tcp_listen_ok_entries

#print axioms public_tcp_add_calls

end StackGlue.Poll
