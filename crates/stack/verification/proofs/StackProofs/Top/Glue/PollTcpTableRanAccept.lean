import StackProofs.Top.Glue.PollTcpTableRanOpen
import StackProofs.Top.Glue.PollTcpTableRanClose
import StackProofs.Top.Glue.PollPublicNetAcceptCases

/-! # `accept` as host calls

`accept` changes the TCP table alone. Its reads (`status`, and `peek` on a CLOSED row) change
nothing; a second `listen` on the row, or a fresh row (`add_tcp`, `set_options`, `listen`), are the host calls of those calls, in that order
(`tcpAcceptCalls`, `tcpListenFreshCalls`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {udp : sockets.UdpMemory UM UE U P Rows Addr} {mtu : U32}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "HostCalls" => List (TcpLayerTopJoin.TcpSettleCall × TcpLayerTopJoin.TcpSettleAnswer)

/-- Two calls that each change the TCP table alone change it alone. -/
theorem socks_tcp_only_trans {a b c : Socks} (ab : b = { a with tcp := b.tcp })
    (bc : c = { b with tcp := c.tcp }) : c = { a with tcp := c.tcp } := by
  rw [bc]; rw [ab]

variable (tcp udp) in
/-- The host calls of `listen_fresh`, read off its own path: none when no name is left or no row is free
(`add_tcp` makes none); else those of `set_options` and of `listen` on the new row. -/
def tcpListenFreshCalls (ss : Socks) (endpoint : sockets.ListenEndpoint) (options : sockets.tcp.TcpOptions) :
    Result HostCalls := do
  let left ← stream.Tcp.names_left tcp.fictionet_layer_tcpmemoryMemoryInst ss.tcp.host
  if left then do
    let added ← sockets.SocketSet.add_tcp tcp udp ss
    match added.1 with
    | .Err _ => ok []
    | .Ok h => do
      let first ← tcpSetOptionsCalls tcp added.2.tcp h options
      let set ← sockets.tcp.TcpSockets.set_options tcp added.2.tcp h options
      let second ← tcpListenCalls tcp set.2 h endpoint
      ok (first ++ second)
  else ok []

/-- With no fresh row there is no host call. -/
theorem ListenFreshRun.no_calls {ss ss' : Socks} {endpoint : sockets.ListenEndpoint}
    {options : sockets.tcp.TcpOptions} (arm : ListenFreshRun tcp udp ss endpoint options none ss') :
    tcpListenFreshCalls tcp udp ss endpoint options = ok [] := by
  cases arm with
  | noName none_ => simp only [tcpListenFreshCalls, none_, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
  | full left add => simp only [tcpListenFreshCalls, left, add, Std.bind_ok, ↓reduceIte]

/-- A run of `listen_fresh` makes the host calls `tcpListenFreshCalls` names, and changes the TCP table
alone. -/
theorem ListenFreshRun.calls {laws : _} (law : RowsLawful TcpRows) {ss ss' : Socks}
    {endpoint : sockets.ListenEndpoint} {options : sockets.tcp.TcpOptions}
    {result : Option sockets.TcpHandle}
    (arm : ListenFreshRun tcp udp ss endpoint options result ss') :
    ∃ calls, tcpListenFreshCalls tcp udp ss endpoint options = ok calls ∧
      TcpTableRanCalls tcp laws mtu (fun _ => True) ss.tcp calls ss'.tcp ∧ ss' = { ss with tcp := ss'.tcp } := by
  cases arm with
  | noName none_ => exact ⟨[], (ListenFreshRun.noName none_).no_calls, .refl _, rfl⟩
  | full left add =>
    exact ⟨[], (ListenFreshRun.full left add).no_calls, public_tcp_add_calls add, tcp_add_only add⟩
  | listening left add set listen =>
    obtain ⟨first, firstNamed, ran1⟩ := public_tcp_set_options_calls (laws := laws) (mtu := mtu) set
    obtain ⟨second, secondNamed, ran2⟩ := public_tcp_listen_calls (laws := laws) (mtu := mtu) law
      (fun _ _ => trivial) listen
    exact ⟨first ++ second, by simp only [tcpListenFreshCalls, left, add, Std.bind_ok, firstNamed, set, secondNamed,
      ↓reduceIte], ((public_tcp_add_calls add).trans ran1).trans ran2, socks_tcp_only_trans (tcp_add_only add) rfl⟩

/-- The three ways `accept` goes on from the state of the listener's row. -/
inductive TcpAcceptWay where
  | waits
  | closed
  | handsOver

/-- LISTEN and SYN-RECEIVED wait; CLOSED asks whether there is something to hand over; every other
state hands the row over once its SYN is acknowledged. -/
def tcpAcceptWay : sockets.tcp.State → TcpAcceptWay
  | .Listen | .SynReceived => .waits
  | .Closed => .closed
  | _ => .handsOver

variable (tcp udp) in
/-- The host calls of `accept`, read off its own path: with port zero or a hop limit of zero, none;
with no row, those of `listen_fresh`; with a row the table does not hold, or one whose handshake is not over,
none; with a CLOSED row that has nothing to hand over, those of `listen` on it; else those of `listen_fresh`. -/
def tcpAcceptCalls (ss : Socks) (listener : sockets.listener.Listening) : Result HostCalls :=
  if listener.«local».port = 0#u16 ∨ listener.options.hop_limit = some 0#u8 then ok [] else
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
      | .handsOver => do
        let acknowledged ← sockets.tcp.TcpSockets.syn_acknowledged tcp ss.tcp h
        if acknowledged then tcpListenFreshCalls tcp udp ss listener.«local» listener.options else ok []

/-- A row handed over: the calls are those of `listen_fresh`. -/
theorem tcpAcceptCalls_handover {ss : Socks} {listener : sockets.listener.Listening} {h : sockets.TcpHandle}
    {st : sockets.tcp.TcpStatus} (row : listener.row = some h)
    (status : sockets.tcp.TcpSockets.status tcp ss.tcp h = ok (.Ok st))
    (state : st.state ≠ .Listen ∧ st.state ≠ .SynReceived)
    (closed : st.state = .Closed → sockets.listener.SocketSet.nothing_to_hand_over tcp udp ss h = ok false)
    (acked : st.state ≠ .Closed → sockets.tcp.TcpSockets.syn_acknowledged tcp ss.tcp h = ok true)
    (usable : ListenerUsable listener) :
    tcpAcceptCalls tcp udp ss listener = tcpListenFreshCalls tcp udp ss listener.«local» listener.options := by
  by_cases gone : st.state = .Closed
  · simp only [tcpAcceptCalls, usable.1, usable.2, or_self, row, status, Std.bind_ok, gone, tcpAcceptWay, closed gone,
      Bool.false_eq_true, ↓reduceIte]
  · have asked := acked gone
    cases hs : st.state <;> first
      | exact absurd hs gone
      | exact absurd hs state.1
      | exact absurd hs state.2
      | simp only [tcpAcceptCalls, usable.1, usable.2, or_self, row, status, Std.bind_ok, hs, tcpAcceptWay, asked,
          ↓reduceIte]

/-- A row whose handshake is not over: no call. -/
theorem tcpAcceptCalls_pending {ss : Socks} {listener : sockets.listener.Listening} {h : sockets.TcpHandle}
    {st : sockets.tcp.TcpStatus} (row : listener.row = some h)
    (status : sockets.tcp.TcpSockets.status tcp ss.tcp h = ok (.Ok st)) (waits : AcceptWaits tcp ss.tcp h st) :
    tcpAcceptCalls tcp udp ss listener = ok [] := by
  rcases waits with state | state | ⟨open_, young⟩
  case inr.inr =>
    cases state : st.state <;> first
      | exact absurd state open_
      | simp only [tcpAcceptCalls, row, status, Std.bind_ok, state, tcpAcceptWay, young, Bool.false_eq_true,
          ↓reduceIte, ite_self]
  all_goals simp only [tcpAcceptCalls, row, status, Std.bind_ok, state, tcpAcceptWay, ite_self]

theorem tcpAcceptCalls_relisten {ss : Socks} {listener : sockets.listener.Listening} {h : sockets.TcpHandle}
    {st : sockets.tcp.TcpStatus} (row : listener.row = some h)
    (status : sockets.tcp.TcpSockets.status tcp ss.tcp h = ok (.Ok st)) (closed : st.state = .Closed)
    (nothing : sockets.listener.SocketSet.nothing_to_hand_over tcp udp ss h = ok true)
    (usable : ListenerUsable listener) :
    tcpAcceptCalls tcp udp ss listener = tcpListenCalls tcp ss.tcp h listener.«local» := by
  simp only [tcpAcceptCalls, usable.1, usable.2, or_self, row, status, closed, tcpAcceptWay, nothing, Std.bind_ok,
    ↓reduceIte]

/-- `accept` makes the host calls `tcpAcceptCalls` names, and changes the TCP table alone. -/
theorem public_tcp_accept_calls {laws : _} (law : RowsLawful TcpRows) {ss ss' : Socks}
    {listener kept : sockets.listener.Listening}
    {answer : core.result.Result (Option sockets.TcpHandle) sockets.listener.AcceptError}
    (run : sockets.listener.SocketSet.accept tcp udp ss listener = ok (answer, ss', kept)) :
    ∃ calls, tcpAcceptCalls tcp udp ss listener = ok calls ∧
      TcpTableRanCalls tcp laws mtu (fun _ => True) ss.tcp calls ss'.tcp ∧ ss' = { ss with tcp := ss'.tcp } := by
  cases accept_run run with
  | port zero => exact ⟨[], ite_eq_left (.inl zero), .refl _, rfl⟩
  | hopLimit _ zero => exact ⟨[], ite_eq_left (.inr zero), .refl _, rfl⟩
  | unarmed row arm usable =>
    obtain ⟨calls, named, done⟩ := arm.calls (laws := laws) (mtu := mtu) law
    exact ⟨calls, by simp only [tcpAcceptCalls, usable.1, usable.2, or_self, ↓reduceIte, row, named], done⟩
  | stale row status => exact ⟨[], by simp only [tcpAcceptCalls, row, status, Std.bind_ok, ite_self], .refl _, rfl⟩
  | pending row status state => exact ⟨[], tcpAcceptCalls_pending row status state, .refl _, rfl⟩
  | relisten row status closed nothing listen usable | relistenRefused row status closed nothing listen _ usable =>
    obtain ⟨calls, named, ran⟩ := public_tcp_listen_calls (laws := laws) (mtu := mtu) law (fun _ _ => trivial) listen
    exact ⟨calls, (tcpAcceptCalls_relisten row status closed nothing usable).trans named, ran, rfl⟩
  | handover row status state closed acked arm usable =>
    obtain ⟨calls, named, done⟩ := arm.calls (laws := laws) (mtu := mtu) law
    exact ⟨calls, (tcpAcceptCalls_handover row status state closed acked usable).trans named, done⟩

#print axioms ListenFreshRun.calls
#print axioms public_tcp_accept_calls

end StackGlue.Poll
