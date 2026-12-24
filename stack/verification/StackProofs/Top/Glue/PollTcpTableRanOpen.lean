import StackProofs.Top.Glue.PollTcpTableRanPull
import StackProofs.Top.Glue.PollTcpTableRanSettings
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

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {udp : sockets.UdpMemory UM UE U P Rows Addr}
  {laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst} {mtu : U32}

local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "OpenAnswer" => core.result.Result fictionet_interface_streams.tcp.TcpName
  fictionet_interface_streams.tcp.TcpError

theorem tcp_finish_open_ran {ts ts' : TcpSocks} {at_ : Usize} {nm : fictionet_interface_streams.tcp.TcpName}
    {listen : sockets.ListenEndpoint}
    (run : sockets.tcp.TcpSockets.finish_open tcp ts at_ nm listen = ok ts') : TcpTableRan tcp laws mtu ts ts' := by
  unfold sockets.tcp.TcpSockets.finish_open at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨ts1, mark, run⟩ := Library.bind_ok_inv run
  exact (TcpTableRan.of_host (two := ts1) (by simpa using tcp_mark_input_host mark)).trans (tcp_give_changed_ran run)

theorem tcp_abort_before_open_ran (law : RowsLawful TcpRows) {ts ts' : TcpSocks} {at_ : Usize}
    (run : sockets.tcp_calls.TcpSockets.abort_before_open tcp ts at_ = ok ts') : TcpTableRan tcp laws mtu ts ts' := by
  unfold sockets.tcp_calls.TcpSockets.abort_before_open at run
  obtain ⟨⟨aborted, host⟩, abort, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨⟨host1, _⟩, answer, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  have same : host1 = host := by cases aborted <;> exact (Library.ok_pair_inj answer).1.symm
  subst host1
  have ran : TcpTableRan tcp laws mtu ts { ts with host } := .of_abort_at law abort
  split at run
  · exact ran.then_host (tcp_mark_input_host run)
  · cases Library.ok_inj run; exact ran

/-- What an open does once the host refused it: one more try after the reports. `again`
is that try. -/
theorem tcp_open_refused_ran (law : RowsLawful TcpRows) {ts ts' : TcpSocks}
    {call : fictionet_interface_streams.tcp.TcpHostCall} {error : fictionet_interface_streams.tcp.TcpError}
    {result : OpenAnswer}
    (again : ∀ {one : TcpSocks} {host answer}, TcpTableRan tcp laws mtu ts one →
      one.host.device_mtu = ts.host.device_mtu → Tcp.host_call TcpMem one.host one.now call = ok (answer, host) →
      TcpTableRan tcp laws mtu one { one with host })
    (run : sockets.tcp_calls.TcpSockets.open_refused tcp ts call error = ok (result, ts')) :
    TcpTableRan tcp laws mtu ts ts' := by
  unfold sockets.tcp_calls.TcpSockets.open_refused at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨⟨_, ts1⟩, pulled, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    have ran : TcpTableRan tcp laws mtu ts ts1 := tcp_pull_reports_ran law pulled
    split at run
    · obtain ⟨⟨answer, host⟩, called, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      have last : ts' = { ts1 with host } := by cases answer <;> exact (Library.ok_pair_inj run).2.symm
      subst last
      exact ran.trans (again ran (tcp_pull_reports_keeps_mtu law pulled) called)
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact ran
  · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact .refl _

theorem tcp_open_passive_ran (law : RowsLawful TcpRows) {ts ts' : TcpSocks} {at_ : Usize} {port : U16}
    {bound : fictionet_interface_streams.tcp.TcpBound} {result : OpenAnswer}
    (run : sockets.tcp_calls.TcpSockets.open_passive tcp ts at_ port bound = ok (result, ts')) :
    TcpTableRan tcp laws mtu ts ts' := by
  unfold sockets.tcp_calls.TcpSockets.open_passive at run
  obtain ⟨⟨answer, host⟩, called, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  have ran : TcpTableRan tcp laws mtu ts { ts with host } :=
    .of_host_call (call := .OpenPassive at_ port bound) ⟨nofun, nofun⟩ nofun called
  cases answer with
  | Refused _ =>
    exact ran.trans (tcp_open_refused_ran law (call := .OpenPassive at_ port bound)
      (fun _ _ called => .of_host_call (call := .OpenPassive at_ port bound) ⟨nofun, nofun⟩ nofun called) run)
  | Named _ | Taken | Received _ | Status _ => obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact ran

/-- `add_tcp` makes no host call. -/
theorem public_tcp_add_ran {ss ss' : Socks} {result : core.result.Result sockets.TcpHandle sockets.Full}
    (run : sockets.SocketSet.add_tcp tcp udp ss = ok (result, ss')) : TcpTableRan tcp laws mtu ss.tcp ss'.tcp := by
  unfold sockets.SocketSet.add_tcp sockets.tcp.TcpSockets.add at run
  obtain ⟨⟨_, _⟩, added, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  obtain ⟨_, _, added⟩ := Library.bind_ok_inv added
  obtain ⟨⟨_, _, _⟩, _, added⟩ := Library.bind_ok_inv added
  simp only [Std.uncurry_apply_pair] at added
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj added
  exact .of_host rfl

/-- `listen` makes a passive OPEN, an ABORT and a second one after a TIME-WAIT, and then
one call for each setting. -/
theorem public_tcp_listen_ran (law : RowsLawful TcpRows) {ts ts' : TcpSocks} {h : sockets.TcpHandle}
    {endpoint : sockets.ListenEndpoint} {result : core.result.Result Unit sockets.tcp.ListenError}
    (run : sockets.tcp_calls.TcpSockets.listen tcp ts h endpoint = ok (result, ts')) :
    TcpTableRan tcp laws mtu ts ts' := by
  unfold sockets.tcp_calls.TcpSockets.listen at run
  obtain ⟨found, _, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ => dsimp only at run; obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact .refl _
  | Ok _ =>
    dsimp only at run
    split at run
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact .refl _
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨opened, ts1⟩, open_, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      have ran : TcpTableRan tcp laws mtu ts ts1 := tcp_open_passive_ran law open_
      cases opened with
      | Ok _ =>
        obtain ⟨_, finished, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
        exact ran.trans (tcp_finish_open_ran finished)
      | Err _ =>
        obtain ⟨⟨_, ts2⟩, waited, run⟩ := Library.bind_ok_inv run
        simp only [Std.uncurry_apply_pair] at run
        have ran2 : TcpTableRan tcp laws mtu ts ts2 := by
          unfold sockets.tcp_calls.TcpSockets.listen_after_time_wait at waited
          obtain ⟨_, _, waited⟩ := Library.bind_ok_inv waited
          obtain ⟨_, _, waited⟩ := Library.bind_ok_inv waited
          split at waited
          · obtain ⟨_, aborted, waited⟩ := Library.bind_ok_inv waited
            obtain ⟨⟨again, _⟩, open2, waited⟩ := Library.bind_ok_inv waited
            simp only [Std.uncurry_apply_pair] at waited
            have ran1 := ran.trans ((tcp_abort_before_open_ran law aborted).trans (tcp_open_passive_ran law open2))
            cases again <;> (obtain ⟨_, rfl⟩ := Library.ok_pair_inj waited; exact ran1)
          · obtain ⟨_, rfl⟩ := Library.ok_pair_inj waited; exact ran
        obtain ⟨named, _, run⟩ := Library.bind_ok_inv run
        cases named with
        | Continue _ =>
          obtain ⟨_, finished, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
          exact ran2.trans (tcp_finish_open_ran finished)
        | Break _ =>
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
          exact ran2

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
    ∃ calls, tcpFinishOpenCalls tcp ts at_ nm listen = ok calls ∧ TcpTableRanCalls tcp laws mtu ts calls ts' := by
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
    (TcpTableRanCalls.of_host (two := ts1) (by simpa using tcp_mark_input_host mark)).trans ran⟩

variable (tcp) in
/-- The host call of `abort_before_open`: the ABORT at the place, at the clock of the table. -/
def tcpAbortBeforeOpenCalls (ts : TcpSocks) (at_ : Usize) : Result HostCalls := do
  let call ← tcpAbortAtCall tcp ts.host ts.now at_
  ok [call]

/-- `abort_before_open` makes the host call `tcpAbortBeforeOpenCalls` names. -/
theorem tcp_abort_before_open_calls (law : RowsLawful TcpRows) {ts ts' : TcpSocks} {at_ : Usize}
    (run : sockets.tcp_calls.TcpSockets.abort_before_open tcp ts at_ = ok ts') :
    ∃ calls, tcpAbortBeforeOpenCalls tcp ts at_ = ok calls ∧ TcpTableRanCalls tcp laws mtu ts calls ts' := by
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
  · exact ⟨_, calls, ran.then_host (tcp_mark_input_host run)⟩
  · cases Library.ok_inj run; exact ⟨_, calls, ran⟩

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
    (again : ∀ {one : TcpSocks} {host answer}, TcpTableRan tcp laws mtu ts one →
      one.host.device_mtu = ts.host.device_mtu → Tcp.host_call TcpMem one.host one.now call = ok (answer, host) →
      TcpTableRanCalls tcp laws mtu one [(.inl (call, tcpNoOctets), .inl (answer, []))] { one with host })
    (run : sockets.tcp_calls.TcpSockets.open_refused tcp ts call error = ok (result, ts')) :
    ∃ calls, tcpOpenRefusedCalls tcp ts call error = ok calls ∧ TcpTableRanCalls tcp laws mtu ts calls ts' := by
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
    {bound : fictionet_interface_streams.tcp.TcpBound} {result : OpenAnswer}
    (run : sockets.tcp_calls.TcpSockets.open_passive tcp ts at_ port bound = ok (result, ts')) :
    ∃ calls, tcpOpenPassiveCalls tcp ts at_ port bound = ok calls ∧ TcpTableRanCalls tcp laws mtu ts calls ts' := by
  unfold sockets.tcp_calls.TcpSockets.open_passive at run
  obtain ⟨⟨said, host⟩, called, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  have asked : TcpTableRanCalls tcp laws mtu ts
      [(.inl (.OpenPassive at_ port bound, tcpNoOctets), .inl (said, []))] { ts with host } :=
    .of_host_call (call := .OpenPassive at_ port bound) ⟨nofun, nofun⟩ nofun called
  cases said with
  | Refused e =>
    obtain ⟨rest, named, ran⟩ := tcp_open_refused_calls (laws := laws) (mtu := mtu) law
      (call := .OpenPassive at_ port bound)
      (fun _ _ called => .of_host_call (call := .OpenPassive at_ port bound) ⟨nofun, nofun⟩ nofun called) run
    refine ⟨_ :: rest, ?_, asked.trans ran⟩
    simp only [tcpOpenPassiveCalls, called, Std.bind_ok, named]
  | Named _ | Taken | Received _ | Status _ =>
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    exact ⟨_, by simp only [tcpOpenPassiveCalls, called, Std.bind_ok], asked⟩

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
    {result : core.result.Result fictionet_interface_streams.tcp.TcpName sockets.tcp.ListenError}
    (run : sockets.tcp_calls.TcpSockets.listen_after_time_wait tcp ts at_ port bound = ok (result, ts')) :
    ∃ calls, tcpListenAfterTimeWaitCalls tcp ts at_ port bound = ok calls ∧
      TcpTableRanCalls tcp laws mtu ts calls ts' := by
  unfold sockets.tcp_calls.TcpSockets.listen_after_time_wait at run
  obtain ⟨state, state_, run⟩ := Library.bind_ok_inv run
  obtain ⟨b, flag, run⟩ := Library.bind_ok_inv run
  have idle : b = false → ∀ calls, tcpListenAfterTimeWaitCalls tcp ts at_ port bound = ok calls → calls = [] →
      ∃ calls, tcpListenAfterTimeWaitCalls tcp ts at_ port bound = ok calls ∧
        TcpTableRanCalls tcp laws mtu ts calls ts' := by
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
      obtain ⟨rest, restNamed, ran2⟩ := tcp_open_passive_calls (laws := laws) (mtu := mtu) law open2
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
    (run : sockets.tcp_calls.TcpSockets.listen tcp ts h endpoint = ok (result, ts')) :
    ∃ calls, tcpListenCalls tcp ts h endpoint = ok calls ∧ TcpTableRanCalls tcp laws mtu ts calls ts' := by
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
      obtain ⟨first, firstNamed, ran⟩ := tcp_open_passive_calls (laws := laws) (mtu := mtu) law open_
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
          tcp_listen_after_time_wait_calls (laws := laws) (mtu := mtu) law waited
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

#print axioms public_tcp_listen_calls

#print axioms public_tcp_add_ran
#print axioms public_tcp_listen_ran

end StackGlue.Poll
