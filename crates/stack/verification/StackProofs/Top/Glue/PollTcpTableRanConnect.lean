import StackProofs.Effect.Iface.Addresses
import StackProofs.Effect.Sockets.TcpConnect
import StackProofs.Top.Glue.PollTcpTableRanOpen

/-! # `connect` as host calls

The interface's device MTU goes to the host first, and the open reads it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines.Storage
open StackEffect (activeOpen tcpEndsTaken tcpConnectFrom tcpConnectAborts tcpConnectPort EphemeralTries)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {stack : Stack R MB}

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst} {mtu : U32} {opens : Usize → Prop}

local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "OpenAnswer" => core.result.Result fictionet_interface_streams.tcp.TcpName
  fictionet_interface_streams.tcp.TcpError
local notation "HostCalls" => List (TcpLayerTopJoin.TcpSettleCall × TcpLayerTopJoin.TcpSettleAnswer)

/-- `open_active_once` makes the host calls `tcpAskOpenCalls` names. -/
theorem tcp_open_active_once_calls (law : RowsLawful TcpRows) {ts ts' : TcpSocks} {at_ : Usize}
    {ends : sockets.tcp_calls.Active} {result : OpenAnswer} (asked : opens at_)
    (run : sockets.tcp_calls.TcpSockets.open_active_once tcp ts at_ ends = ok (result, ts'))
    (set : ts.host.device_mtu = mtu)
    (v6 : ∀ a, ends.remote.address = .V6 a → TcpProtoSpec.HostCalls.tcpV6Device mtu) :
    ∃ calls, tcpAskOpenCalls tcp ts (activeOpen at_ ends) = ok calls ∧
      TcpTableRanCalls tcp laws mtu opens ts calls ts' :=
  tcp_ask_open_calls law (fun _ kept called => .of_open_active (kept.trans set) v6 asked called)
    (StackEffect.tcpSockets_open_active_once_ran run)

/-- `retry_ephemeral` makes a try for each ephemeral port. -/
theorem tcp_ephemeral_count : ∃ count, sockets.tcp.EPHEMERAL_COUNT = ok count ∧ count.val = 16384 := by
  unfold sockets.tcp.EPHEMERAL_COUNT fictionet_layer_tcp.user.EPHEMERAL_FIRST
  obtain ⟨count, subtracts, value, _⟩ := Library.ok_of_spec (U32.sub_spec (x := 65536#u32)
    (y := UScalar.cast .U32 49152#u16) (by simp))
  exact ⟨count, by simpa only [lift, Std.bind_ok] using subtracts, by simpa using value⟩

variable (tcp) in
/-- The host calls of the loop of `retry_ephemeral`, read off its own end test: while tries are left,
those of the OPEN from the next port, and again while the host says the ends are taken. -/
def tcpRetryEphemeralCalls (ts : TcpSocks) (at_ : Usize) (ends : sockets.tcp_calls.Active) (tries : U32) :
    Result HostCalls := do
  let count ← sockets.tcp.EPHEMERAL_COUNT
  if tries < count then do
    let port ← sockets.tcp.next_ephemeral ends.local.port
    let next ← tries + 1#u32
    let first ← tcpAskOpenCalls tcp ts
      (activeOpen at_ { ends with «local» := { ends.local with port := port } })
    let opened ← sockets.tcp_calls.TcpSockets.open_active_once tcp ts at_
      { ends with «local» := { ends.local with port := port } }
    if tcpEndsTaken opened.1 then do
      let rest ← tcpRetryEphemeralCalls opened.2 at_ { ends with «local» := { ends.local with port := port } } next
      ok (first ++ rest)
    else ok first
  else ok []
partial_fixpoint

/-- The tries of `retry_ephemeral` make the host calls `tcpRetryEphemeralCalls` names. -/
private theorem tcp_retry_ephemeral_calls (law : RowsLawful TcpRows) {at_ : Usize} (asked : opens at_)
    {ts ts' : TcpSocks} {ends : sockets.tcp_calls.Active} {tries : U32} {result : OpenAnswer}
    (ran : EphemeralTries tcp at_ ts ends tries result ts') (set : ts.host.device_mtu = mtu)
    (v6 : ∀ a, ends.remote.address = .V6 a → TcpProtoSpec.HostCalls.tcpV6Device mtu) :
    ∃ calls, tcpRetryEphemeralCalls tcp ts at_ ends tries = ok calls ∧
      TcpTableRanCalls tcp laws mtu opens ts calls ts' := by
  induction ran with
  | over counted done =>
    refine ⟨[], ?_, .refl _⟩
    unfold tcpRetryEphemeralCalls
    simp only [counted, Std.bind_ok, eq_false done, ↓reduceIte]
  | last counted less drawn add opened free =>
    obtain ⟨first, named, ran⟩ := tcp_open_active_once_calls (laws := laws) law asked opened set v6
    refine ⟨first, ?_, ran⟩
    unfold tcpRetryEphemeralCalls
    simp only [counted, Std.bind_ok, eq_true less, ↓reduceIte, drawn, add, named, opened, free, Bool.false_eq_true]
  | more counted less drawn add opened _ ih =>
    obtain ⟨first, named, ran⟩ := tcp_open_active_once_calls (laws := laws) law asked opened set v6
    obtain ⟨rest, restNamed, ran2⟩ := ih (ran.ran.mtu_set set) v6
    refine ⟨first ++ rest, ?_, ran.trans ran2⟩
    unfold tcpRetryEphemeralCalls
    simp only [counted, Std.bind_ok, eq_true less, ↓reduceIte, drawn, add, named, opened, tcpEndsTaken, restNamed]

variable (tcp) in
/-- The host calls of `open_active`: those of one OPEN, and, when the port was drawn and the
host says the ends are taken, those of `retry_ephemeral` on the table that left. -/
def tcpOpenActiveCalls (ts : TcpSocks) (at_ : Usize) (ends : sockets.tcp_calls.Active) (drawn : Bool) :
    Result HostCalls := do
  let first ← tcpAskOpenCalls tcp ts (activeOpen at_ ends)
  let opened ← sockets.tcp_calls.TcpSockets.open_active_once tcp ts at_ ends
  if drawn && tcpEndsTaken opened.1 then do
    let rest ← tcpRetryEphemeralCalls tcp opened.2 at_ ends 0#u32
    ok (first ++ rest)
  else ok first

/-- `open_active` makes the host calls `tcpOpenActiveCalls` names. -/
private theorem tcp_open_active_calls (law : RowsLawful TcpRows) {ts ts' : TcpSocks} {at_ : Usize}
    {ends : sockets.tcp_calls.Active} {drawn : Bool} {result : OpenAnswer} (asked : opens at_)
    (set : ts.host.device_mtu = mtu)
    (v6 : ∀ a, ends.remote.address = .V6 a → TcpProtoSpec.HostCalls.tcpV6Device mtu)
    (run : sockets.tcp_calls.TcpSockets.open_active tcp ts at_ ends drawn = ok (result, ts')) :
    ∃ calls, tcpOpenActiveCalls tcp ts at_ ends drawn = ok calls ∧
      TcpTableRanCalls tcp laws mtu opens ts calls ts' := by
  obtain ⟨_, _, once, rest⟩ := StackEffect.tcpSockets_open_active_ran run
  obtain ⟨first, named, ran⟩ := tcp_open_active_once_calls (laws := laws) law asked once set v6
  rcases rest with ⟨no, rfl, rfl⟩ | ⟨rfl, rfl, tries⟩
  · exact ⟨first, by simp only [tcpOpenActiveCalls, named, once, Std.bind_ok, no, Bool.false_eq_true, ↓reduceIte], ran⟩
  · obtain ⟨rest, restNamed, ran2⟩ := tcp_retry_ephemeral_calls (laws := laws) law asked tries (ran.ran.mtu_set set) v6
    exact ⟨first ++ rest, by simp only [tcpOpenActiveCalls, named, once, Std.bind_ok, tcpEndsTaken, Bool.and_self,
      ↓reduceIte, restNamed], ran.trans ran2⟩

/-- The ends of an open to an IPv6 peer are chosen only on a device that carries IPv6. -/
theorem tcp_active_ends_v6 {cx : iface.context.Context} {remote : sockets.Endpoint}
    {endpoint : sockets.ListenEndpoint} {chosen : fictionet_core.addresses.Address × Bool}
    (run : sockets.tcp_calls.active_ends cx stack remote endpoint = ok (.Ok chosen))
    (a : Std.Array U8 16#usize) (v6 : remote.address = .V6 a) : 1280 ≤ cx.device_ip_mtu.val := by
  unfold sockets.tcp_calls.active_ends iface.context.Context.impl.device_ip_mtu at run
  rw [v6] at run
  simp only [Std.bind_ok] at run
  split at run
  · cases Library.ok_inj run
  · rename_i enough
    have least : fictionet_layer_link.nd.MIN_LINK_MTU.val = 1280 := by
      unfold fictionet_layer_link.nd.MIN_LINK_MTU; rfl
    have : ¬ cx.device_ip_mtu.val < fictionet_layer_link.nd.MIN_LINK_MTU.val := enough
    omega

variable (tcp) in
/-- The host calls of `connect`, read off its own path: none for a handle the table does not hold, a
state it does not open from, or ends it cannot choose; else the ABORT of `abort_before_open` in LISTEN
and TIME-WAIT, those of `open_active` on the host with the interface's device MTU, and, when a
connection was named, those of `finish_open`. Setting the device MTU is no host call. -/
def tcpConnectCalls (ts : TcpSocks) (h : sockets.TcpHandle) (cx : iface.context.Context) (stack : Stack R MB)
    (remote : sockets.Endpoint) (endpoint : sockets.ListenEndpoint) : Result HostCalls := do
  let found ← sockets.tcp.TcpSockets.row_of tcp ts h
  match found with
  | .Err _ => ok []
  | .Ok at_ => do
    let state ← sockets.tcp.TcpSockets.state_at tcp ts at_
    if tcpConnectFrom state then do
      let ends ← sockets.tcp_calls.active_ends cx stack remote endpoint
      let chosen ← core.result.Result.Insts.CoreOpsTry.branch ends
      match chosen with
      | .Break _ => ok []
      | .Continue val => do
        let port ← tcpConnectPort cx endpoint val.2
        let first ← if tcpConnectAborts state then tcpAbortBeforeOpenCalls tcp ts at_ else ok []
        let aborted ← if tcpConnectAborts state then sockets.tcp_calls.TcpSockets.abort_before_open tcp ts at_
          else ok ts
        let width ← iface.context.Context.impl.device_ip_mtu port.1
        let host ← Tcp.set_device_mtu tcp.fictionet_layer_tcpmemoryMemoryInst aborted.host width
        let second ← tcpOpenActiveCalls tcp { aborted with host := host } at_
          { «local» := { address := val.1, port := port.2 }, remote := remote } val.2
        let opened ← sockets.tcp_calls.TcpSockets.open_active tcp { aborted with host := host } at_
          { «local» := { address := val.1, port := port.2 }, remote := remote } val.2
        match opened.1 with
        | .Ok nm => do
          let listen ← sockets.ListenEndpoint.Insts.CoreDefaultDefault.default
          let rest ← tcpFinishOpenCalls tcp opened.2 at_ nm listen
          ok (first ++ second ++ rest)
        | .Err _ => ok (first ++ second)
    else ok []

/-- `connect` leaves the interface's context, or draws one port from it. -/
theorem tcp_connect_context {ts ts' : TcpSocks} {cx cx' : iface.context.Context}
    {h : sockets.TcpHandle} {remote : sockets.Endpoint} {endpoint : sockets.ListenEndpoint}
    {result : core.result.Result Unit sockets.tcp.ConnectError}
    (run : sockets.tcp_calls.TcpSockets.connect tcp ts h cx stack remote endpoint = ok (result, ts', cx')) :
    cx' = cx ∨ ∃ port, iface.context.Context.draw_port cx = ok (port, cx') := by
  cases StackEffect.tcpSockets_connect_ran run with
  | stale | busy | ends => exact .inl rfl
  | asked _ _ _ _ port_ =>
    rcases StackEffect.tcpConnectPort_ran port_ with ⟨-, -, rfl⟩ | ⟨-, drew⟩
    · exact .inl rfl
    · exact .inr ⟨_, drew⟩

/-- A drawn port changes nothing else of the context. -/
theorem tcp_connect_context_frame {ts ts' : TcpSocks} {cx cx' : iface.context.Context}
    {h : sockets.TcpHandle} {remote : sockets.Endpoint} {endpoint : sockets.ListenEndpoint}
    {result : core.result.Result Unit sockets.tcp.ConnectError}
    (run : sockets.tcp_calls.TcpSockets.connect tcp ts h cx stack remote endpoint = ok (result, ts', cx')) :
    cx' = { cx with ports := cx'.ports } := by
  rcases tcp_connect_context run with rfl | ⟨_, drew⟩
  · rfl
  · exact StackEffect.draw_port_moves_ports drew

theorem tcp_connect_keeps_device_mtu {ts ts' : TcpSocks} {cx cx' : iface.context.Context}
    {h : sockets.TcpHandle} {remote : sockets.Endpoint} {endpoint : sockets.ListenEndpoint}
    {result : core.result.Result Unit sockets.tcp.ConnectError}
    (run : sockets.tcp_calls.TcpSockets.connect tcp ts h cx stack remote endpoint = ok (result, ts', cx')) :
    cx'.device_ip_mtu = cx.device_ip_mtu := by
  rw [tcp_connect_context_frame run]

/-- `connect` makes the host calls `tcpConnectCalls` names. -/
theorem public_tcp_connect_calls (law : RowsLawful TcpRows) {ts ts' : TcpSocks} {cx cx' : iface.context.Context}
    {h : sockets.TcpHandle} {remote : sockets.Endpoint} {endpoint : sockets.ListenEndpoint}
    {result : core.result.Result Unit sockets.tcp.ConnectError} (device : cx.device_ip_mtu = mtu)
    (asked : ∀ at_, sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok at_) → opens at_)
    (run : sockets.tcp_calls.TcpSockets.connect tcp ts h cx stack remote endpoint = ok (result, ts', cx')) :
    ∃ calls, tcpConnectCalls tcp ts h cx stack remote endpoint = ok calls ∧
      TcpTableRanCalls tcp laws mtu opens ts calls ts' := by
  have kept := tcp_connect_keeps_device_mtu run
  cases StackEffect.tcpSockets_connect_ran run with
  | stale row => exact ⟨[], by simp only [tcpConnectCalls, row, Std.bind_ok], .refl _⟩
  | busy row read past =>
    exact ⟨[], by simp only [tcpConnectCalls, row, Std.bind_ok, read, past, Bool.false_eq_true, ↓reduceIte], .refl _⟩
  | ends row read from_ none_ =>
    exact ⟨[], by simp only [tcpConnectCalls, row, Std.bind_ok, read, from_, ↓reduceIte, none_,
      core.result.Result.Insts.CoreOpsTry.branch], .refl _⟩
  | @asked at_ state source drawn _ port mid host opened last _ _ row read from_ chosen port_ aborted wide open_
      ended =>
    obtain ⟨first, firstNamed, ran1⟩ : ∃ first,
        (if tcpConnectAborts state then tcpAbortBeforeOpenCalls tcp ts at_ else ok []) = ok first ∧
          TcpTableRanCalls tcp laws mtu opens ts first mid := by
      cases aborts : tcpConnectAborts state <;> rw [aborts] at aborted
      · cases Library.ok_inj aborted
        exact ⟨[], rfl, .refl _⟩
      · exact tcp_abort_before_open_calls law aborted
    have set : host.device_mtu = mtu := by
      cases Library.ok_inj wide
      exact kept.trans device
    have widened : TcpTableRanCalls tcp laws mtu opens mid [] { mid with host } := by
      cases Library.ok_inj wide
      exact ⟨.nil _, .inr set, rfl⟩
    have v6 (a) (there : remote.address = .V6 a) : TcpProtoSpec.HostCalls.tcpV6Device mtu :=
      .inr (device ▸ tcp_active_ends_v6 chosen a there)
    obtain ⟨second, secondNamed, ran2⟩ := tcp_open_active_calls (laws := laws) law (asked at_ row) set v6 open_
    have ran := (ran1.trans widened).trans ran2
    rw [List.append_nil] at ran
    cases opened with
    | Ok nm =>
      obtain ⟨rest, restNamed, ran3⟩ := tcp_finish_open_calls (laws := laws) (mtu := mtu) ended.2
      exact ⟨first ++ second ++ rest, by simp only [tcpConnectCalls, row, Std.bind_ok, read, from_, ↓reduceIte, chosen,
        core.result.Result.Insts.CoreOpsTry.branch, port_, firstNamed, aborted,
        iface.context.Context.impl.device_ip_mtu, wide, secondNamed, open_,
        sockets.ListenEndpoint.Insts.CoreDefaultDefault.default, restNamed], ran.trans ran3⟩
    | Err _ =>
      obtain ⟨-, rfl⟩ := ended
      exact ⟨first ++ second, by simp only [tcpConnectCalls, row, Std.bind_ok, read, from_, ↓reduceIte, chosen,
        core.result.Result.Insts.CoreOpsTry.branch, port_, firstNamed, aborted,
        iface.context.Context.impl.device_ip_mtu, wide, secondNamed, open_], ran⟩

end StackGlue.Poll
