import StackProofs.Top.Glue.PollTcpTableRanOpen
import StackProofs.Top.Glue.PollTcpTableRanClose
import StackProofs.Top.Glue.PollPublicNetAcceptCases

/-! # `accept` as host calls

`accept` changes the TCP table alone. Its reads (`status`, and `peek` on a CLOSED row) change
nothing; a second `listen` on the row, or a fresh row (`add_tcp`, `set_options`, `listen`, and
`remove_tcp` after a refusal), are the host calls of those calls, in that order
(`tcpAcceptCalls`, `tcpListenFreshCalls`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {udp : sockets.UdpMemory UM UE U P Rows Addr} {mtu : U32} {timed : Bool}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "HostCalls" => List (TcpLayerTopJoin.TcpSettleCall × TcpLayerTopJoin.TcpSettleAnswer)

/-- Two calls that each change the TCP table alone change it alone. -/
theorem socks_tcp_only_trans {a b c : Socks} (ab : b = { a with tcp := b.tcp })
    (bc : c = { b with tcp := c.tcp }) : c = { a with tcp := c.tcp } := by
  rw [bc]; rw [ab]

variable (tcp udp) in
/-- The host calls of `listen_fresh`, read off its own path: none when no row is free (`add_tcp` makes
none); else those of `set_options` on the new row, then, when the settings were taken, those of
`listen`, and, after a refusal of either, those of `remove_tcp`. -/
def tcpListenFreshCalls (ss : Socks) (endpoint : sockets.ListenEndpoint) (options : sockets.tcp.TcpOptions) :
    Result HostCalls := do
  let added ← sockets.SocketSet.add_tcp tcp udp ss
  match added.1 with
  | .Err _ => ok []
  | .Ok h => do
    let first ← tcpSetOptionsCalls tcp added.2.tcp h options
    let set ← sockets.tcp.TcpSockets.set_options tcp added.2.tcp h options
    match set.1 with
    | .Ok _ => do
      let second ← tcpListenCalls tcp set.2 h endpoint
      let listened ← sockets.tcp_calls.TcpSockets.listen tcp set.2 h endpoint
      match listened.1 with
      | .Ok _ => ok (first ++ second)
      | .Err _ => do
        let third ← tcpRemoveTcpCalls tcp listened.2 h
        ok (first ++ second ++ third)
    | .Err _ => do
      let third ← tcpRemoveTcpCalls tcp set.2 h
      ok (first ++ third)

/-- A run of `listen_fresh` makes the host calls `tcpListenFreshCalls` names, and changes the TCP table
alone. -/
theorem ListenFreshRun.calls {laws : _} (law : RowsLawful TcpRows) {ss ss' : Socks}
    {endpoint : sockets.ListenEndpoint} {options : sockets.tcp.TcpOptions}
    {result : core.result.Result (Option sockets.TcpHandle) sockets.listener.AcceptError}
    (arm : ListenFreshRun tcp udp ss endpoint options result ss') :
    ∃ calls, tcpListenFreshCalls tcp udp ss endpoint options = ok calls ∧
      TcpTableRanCalls tcp laws mtu (fun _ => True) timed ss.tcp calls ss'.tcp ∧ ss' = { ss with tcp := ss'.tcp } := by
  cases arm with
  | full add =>
    exact ⟨[], by simp only [tcpListenFreshCalls, add, Std.bind_ok], public_tcp_add_calls add, tcp_add_only add⟩
  | listening add set listen =>
    obtain ⟨first, firstNamed, ran1⟩ := public_tcp_set_options_calls (laws := laws) (mtu := mtu) set
    obtain ⟨second, secondNamed, ran2⟩ := public_tcp_listen_calls (laws := laws) (mtu := mtu) law
      (fun _ _ => trivial) listen
    exact ⟨first ++ second, by simp only [tcpListenFreshCalls, add, Std.bind_ok, firstNamed, set, secondNamed,
      listen], ((public_tcp_add_calls add).trans ran1).trans ran2, socks_tcp_only_trans (tcp_add_only add) rfl⟩
  | @listenRefused h _ _ _ ts1 _ _ _ add set listen _ remove =>
    obtain ⟨first, firstNamed, ran1⟩ := public_tcp_set_options_calls (laws := laws) (mtu := mtu) set
    obtain ⟨second, secondNamed, ran2⟩ := public_tcp_listen_calls (laws := laws) (mtu := mtu) law
      (fun _ _ => trivial) listen
    obtain ⟨third, thirdNamed, ran3⟩ := public_tcp_remove_calls (laws := laws) (mtu := mtu) law remove
    have thirdNamed' : tcpRemoveTcpCalls tcp ts1 h = ok third := thirdNamed
    exact ⟨first ++ second ++ third, by simp only [tcpListenFreshCalls, add, Std.bind_ok, firstNamed, set,
      secondNamed, listen, thirdNamed'], (((public_tcp_add_calls add).trans ran1).trans ran2).trans ran3,
      socks_tcp_only_trans (socks_tcp_only_trans (tcp_add_only add) rfl) (tcp_remove_only remove)⟩
  | @optionsRefused h _ _ ts _ _ _ add set _ remove =>
    obtain ⟨first, firstNamed, ran1⟩ := public_tcp_set_options_calls (laws := laws) (mtu := mtu) set
    obtain ⟨third, thirdNamed, ran3⟩ := public_tcp_remove_calls (laws := laws) (mtu := mtu) law remove
    have thirdNamed' : tcpRemoveTcpCalls tcp ts h = ok third := thirdNamed
    exact ⟨first ++ third, by simp only [tcpListenFreshCalls, add, Std.bind_ok, firstNamed, set, thirdNamed'],
      ((public_tcp_add_calls add).trans ran1).trans ran3,
      socks_tcp_only_trans (socks_tcp_only_trans (tcp_add_only add) rfl) (tcp_remove_only remove)⟩

/-- The three ways `accept` goes on from the state of the listener's row. -/
inductive TcpAcceptWay where
  | waits
  | closed
  | handsOver

/-- LISTEN and SYN-RECEIVED wait; CLOSED asks whether there is something to hand over; every other
state hands the row over. -/
def tcpAcceptWay : sockets.tcp.State → TcpAcceptWay
  | .Listen | .SynReceived => .waits
  | .Closed => .closed
  | _ => .handsOver

variable (tcp udp) in
/-- The host calls of `accept`, read off its own path: with no row, those of `listen_fresh`; with a
row the table does not hold, or one in LISTEN or SYN-RECEIVED, none; with a CLOSED row that has nothing
to hand over, those of `listen` on it; else those of `listen_fresh`. -/
def tcpAcceptCalls (ss : Socks) (listener : sockets.listener.Listening) : Result HostCalls :=
  match listener.row with
  | none => tcpListenFreshCalls tcp udp ss listener.«local» listener.options
  | some h => do
    let status ← sockets.tcp.TcpSockets.status tcp ss.tcp h
    match status with
    | .Err _ => ok []
    | .Ok st =>
      match tcpAcceptWay st.state with
      | .waits => ok []
      | .closed => do
        let nothing ← sockets.listener.SocketSet.nothing_to_hand_over tcp udp ss h
        if nothing then tcpListenCalls tcp ss.tcp h listener.«local»
        else tcpListenFreshCalls tcp udp ss listener.«local» listener.options
      | .handsOver => tcpListenFreshCalls tcp udp ss listener.«local» listener.options

/-- A row handed over: the calls are those of `listen_fresh`. -/
theorem tcpAcceptCalls_handover {ss : Socks} {listener : sockets.listener.Listening} {h : sockets.TcpHandle}
    {st : sockets.tcp.TcpStatus} (row : listener.row = some h)
    (status : sockets.tcp.TcpSockets.status tcp ss.tcp h = ok (.Ok st))
    (state : st.state ≠ .Listen ∧ st.state ≠ .SynReceived)
    (closed : st.state = .Closed → sockets.listener.SocketSet.nothing_to_hand_over tcp udp ss h = ok false) :
    tcpAcceptCalls tcp udp ss listener = tcpListenFreshCalls tcp udp ss listener.«local» listener.options := by
  cases hs : st.state <;> simp only [hs] at state closed
  all_goals first
    | exact absurd rfl state.1
    | exact absurd rfl state.2
    | simp only [tcpAcceptCalls, row, status, Std.bind_ok, hs, tcpAcceptWay, closed, Bool.false_eq_true, ↓reduceIte]

theorem tcpAcceptCalls_relisten {ss : Socks} {listener : sockets.listener.Listening} {h : sockets.TcpHandle}
    {st : sockets.tcp.TcpStatus} (row : listener.row = some h)
    (status : sockets.tcp.TcpSockets.status tcp ss.tcp h = ok (.Ok st)) (closed : st.state = .Closed)
    (nothing : sockets.listener.SocketSet.nothing_to_hand_over tcp udp ss h = ok true) :
    tcpAcceptCalls tcp udp ss listener = tcpListenCalls tcp ss.tcp h listener.«local» := by
  simp only [tcpAcceptCalls, row, status, closed, tcpAcceptWay, nothing, Std.bind_ok, ↓reduceIte]

/-- `accept` makes the host calls `tcpAcceptCalls` names, and changes the TCP table alone. -/
theorem public_tcp_accept_calls {laws : _} (law : RowsLawful TcpRows) {ss ss' : Socks}
    {listener kept : sockets.listener.Listening}
    {answer : core.result.Result (Option sockets.TcpHandle) sockets.listener.AcceptError}
    (run : sockets.listener.SocketSet.accept tcp udp ss listener = ok (answer, ss', kept)) :
    ∃ calls, tcpAcceptCalls tcp udp ss listener = ok calls ∧
      TcpTableRanCalls tcp laws mtu (fun _ => True) timed ss.tcp calls ss'.tcp ∧ ss' = { ss with tcp := ss'.tcp } := by
  cases accept_run run with
  | unarmed row arm =>
    obtain ⟨calls, named, done⟩ := arm.calls (laws := laws) (mtu := mtu) law
    exact ⟨calls, by simp only [tcpAcceptCalls, row, named], done⟩
  | unarmedRefused row arm =>
    obtain ⟨calls, named, done⟩ := arm.calls (laws := laws) (mtu := mtu) law
    exact ⟨calls, by simp only [tcpAcceptCalls, row, named], done⟩
  | stale row status => exact ⟨[], by simp only [tcpAcceptCalls, row, status, Std.bind_ok], .refl _, rfl⟩
  | pending row status state =>
    rcases state with state | state <;>
      exact ⟨[], by simp only [tcpAcceptCalls, row, status, Std.bind_ok, state, tcpAcceptWay], .refl _, rfl⟩
  | relisten row status closed nothing listen =>
    obtain ⟨calls, named, ran⟩ := public_tcp_listen_calls (laws := laws) (mtu := mtu) law (fun _ _ => trivial) listen
    exact ⟨calls, by simp only [tcpAcceptCalls, row, status, Std.bind_ok, closed, tcpAcceptWay, nothing, ↓reduceIte,
      named], ran, rfl⟩
  | relistenRefused row status closed nothing listen _ =>
    obtain ⟨calls, named, ran⟩ := public_tcp_listen_calls (laws := laws) (mtu := mtu) law (fun _ _ => trivial) listen
    exact ⟨calls, by simp only [tcpAcceptCalls, row, status, Std.bind_ok, closed, tcpAcceptWay, nothing, ↓reduceIte,
      named], ran, rfl⟩
  | handover row status state closed arm =>
    obtain ⟨calls, named, done⟩ := arm.calls (laws := laws) (mtu := mtu) law
    exact ⟨calls, (tcpAcceptCalls_handover row status state closed).trans named, done⟩

#print axioms ListenFreshRun.calls
#print axioms public_tcp_accept_calls

end StackGlue.Poll
