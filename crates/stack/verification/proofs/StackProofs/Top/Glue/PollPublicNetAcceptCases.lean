import Library
import FictionetStack.Groups.sockets_tcp_RecvError
import FictionetStack.Groups.sockets_listener_SocketSet_accept
import FictionetStack.Groups.sockets_listener_SocketSet_nothing_to_hand_over
import FictionetStack.Groups.sockets_tcp_TcpSockets_syn_acknowledged
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_peek
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_recv_name

/-! # The arms of the generated `accept`

`SocketSet::accept` (crates/stack/src/sockets/listener.rs) and its fresh row `listen_fresh`, read
arm by arm from the generated code: each lemma below is one native arm, with the native
check that picks it. Nothing here restates their bodies; every arm is proved from them. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Listening" => sockets.listener.Listening
local notation "AcceptAnswer" => core.result.Result (Option sockets.TcpHandle) sockets.listener.AcceptError

/-- What `listen_fresh` did: the host has no name left; no row is free; or a fresh row, on which it asks for the options
and for LISTEN. What the two answered is not looked at. -/
inductive ListenFreshRun (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (ss : Socks) (endpoint : sockets.ListenEndpoint) (options : sockets.tcp.TcpOptions) :
    Option sockets.TcpHandle → Socks → Prop where
  | noName (none_ : fictionet_layer_tcp.stream.Tcp.names_left tcp.fictionet_layer_tcpmemoryMemoryInst ss.tcp.host =
      ok false) : ListenFreshRun tcp udp ss endpoint options none ss
  | full {ss' : Socks}
      (left : fictionet_layer_tcp.stream.Tcp.names_left tcp.fictionet_layer_tcpmemoryMemoryInst ss.tcp.host = ok true)
      (add : sockets.SocketSet.add_tcp tcp udp ss = ok (.Err (), ss')) :
      ListenFreshRun tcp udp ss endpoint options none ss'
  | listening {h : sockets.TcpHandle} {ss1 : Socks} {ts ts1 : sockets.tcp.TcpSockets TM TE B G C O}
      {taken : core.result.Result Unit sockets.tcp.OptionsError}
      {listened : core.result.Result Unit sockets.tcp.ListenError}
      (left : fictionet_layer_tcp.stream.Tcp.names_left tcp.fictionet_layer_tcpmemoryMemoryInst ss.tcp.host = ok true)
      (add : sockets.SocketSet.add_tcp tcp udp ss = ok (.Ok h, ss1))
      (set : sockets.tcp.TcpSockets.set_options tcp ss1.tcp h options = ok (taken, ts))
      (listen : sockets.tcp_calls.TcpSockets.listen tcp ts h endpoint = ok (listened, ts1)) :
      ListenFreshRun tcp udp ss endpoint options (some h) { ss1 with tcp := ts1 }

/-- Every run of `listen_fresh` is one of its arms. -/
theorem listen_fresh_run {ss ss' : Socks} {endpoint : sockets.ListenEndpoint} {options : sockets.tcp.TcpOptions}
    {fresh : Option sockets.TcpHandle}
    (run : sockets.listener.SocketSet.listen_fresh tcp udp ss endpoint options = ok (fresh, ss')) :
    ListenFreshRun tcp udp ss endpoint options fresh ss' := by
  unfold sockets.listener.SocketSet.listen_fresh at run
  obtain ⟨said, left, run⟩ := Library.bind_ok_inv run
  cases said with
  | false =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact .noName left
  | true =>
    obtain ⟨⟨added, ss1⟩, add, run⟩ := Library.bind_ok_inv run
    cases added with
    | Err u =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      cases u; exact .full left add
    | Ok h =>
      obtain ⟨⟨_, ts⟩, set, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨_, ts1⟩, listen, run⟩ := Library.bind_ok_inv run
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      exact .listening left add set listen

/-- Each arm of `listen_fresh` is a run of it. -/
theorem ListenFreshRun.run {ss ss' : Socks} {endpoint : sockets.ListenEndpoint} {options : sockets.tcp.TcpOptions}
    {fresh : Option sockets.TcpHandle} (arm : ListenFreshRun tcp udp ss endpoint options fresh ss') :
    sockets.listener.SocketSet.listen_fresh tcp udp ss endpoint options = ok (fresh, ss') := by
  unfold sockets.listener.SocketSet.listen_fresh
  cases arm with
  | noName none_ => simp only [none_, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
  | full left add => simp only [left, add, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte]
  | listening left add set listen =>
    simp only [left, add, set, listen, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte]

/-- What `accept` asks of a listener before anything else: a port, and no hop limit of zero. -/
def ListenerUsable (listener : Listening) : Prop :=
  listener.«local».port ≠ 0#u16 ∧ listener.options.hop_limit ≠ some 0#u8

variable (tcp) in
/-- The handshake of the listener's row is not over: the row is in LISTEN or SYN-RECEIVED, or in a later state with
its own SYN not acknowledged, as after a CLOSE in SYN-RECEIVED (RFC 9293 3.10.4). -/
def AcceptWaits (table : sockets.tcp.TcpSockets TM TE B G C O) (h : sockets.TcpHandle)
    (st : sockets.tcp.TcpStatus) : Prop :=
  st.state = .Listen ∨ st.state = .SynReceived ∨
    (st.state ≠ .Closed ∧ sockets.tcp.TcpSockets.syn_acknowledged tcp table h = ok false)

/-- What `accept` did, arm by arm. The arm is picked by the listener's port and hop limit, its row, the
row's state (`status`), past SYN-RECEIVED whether its SYN is acknowledged (`syn_acknowledged`), on a CLOSED row
`nothing_to_hand_over` (`peek h 1` refused with `InvalidState`,
`Refused` or `TimedOut`), and on a fresh row `listen_fresh`'s own arms. -/
inductive AcceptRun (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (ss : Socks) (listener : Listening) : AcceptAnswer → Socks → Listening → Prop where
  /-- Port zero, whatever the row. -/
  | port (zero : listener.«local».port = 0#u16) : AcceptRun tcp udp ss listener (.Err .Unaddressable) ss listener
  /-- A hop limit of zero, whatever the row. -/
  | hopLimit (port : listener.«local».port ≠ 0#u16) (zero : listener.options.hop_limit = some 0#u8) :
      AcceptRun tcp udp ss listener (.Err .InvalidOption) ss listener
  /-- No row: a fresh one, or none. -/
  | unarmed {fresh : Option sockets.TcpHandle} {ss' : Socks} (row : listener.row = none)
      (run : ListenFreshRun tcp udp ss listener.«local» listener.options fresh ss')
      (usable : ListenerUsable listener) :
      AcceptRun tcp udp ss listener (.Ok none) ss' { listener with row := fresh }
  /-- A stale row. -/
  | stale {h : sockets.TcpHandle} (row : listener.row = some h)
      (status : sockets.tcp.TcpSockets.status tcp ss.tcp h = ok (.Err ()))
      (usable : ListenerUsable listener) :
      AcceptRun tcp udp ss listener (.Err .InvalidHandle) ss listener
  /-- A row whose handshake is not over. -/
  | pending {h : sockets.TcpHandle} {st : sockets.tcp.TcpStatus} (row : listener.row = some h)
      (status : sockets.tcp.TcpSockets.status tcp ss.tcp h = ok (.Ok st))
      (state : AcceptWaits tcp ss.tcp h st) (usable : ListenerUsable listener) :
      AcceptRun tcp udp ss listener (.Ok none) ss listener
  /-- A CLOSED row with nothing to hand over listens again. -/
  | relisten {h : sockets.TcpHandle} {st : sockets.tcp.TcpStatus} {ts : sockets.tcp.TcpSockets TM TE B G C O}
      (row : listener.row = some h)
      (status : sockets.tcp.TcpSockets.status tcp ss.tcp h = ok (.Ok st)) (closed : st.state = .Closed)
      (nothing : sockets.listener.SocketSet.nothing_to_hand_over tcp udp ss h = ok true)
      (listen : sockets.tcp_calls.TcpSockets.listen tcp ss.tcp h listener.«local» = ok (.Ok (), ts))
      (usable : ListenerUsable listener) :
      AcceptRun tcp udp ss listener (.Ok none) { ss with tcp := ts } listener
  /-- The same, `listen` refused. -/
  | relistenRefused {h : sockets.TcpHandle} {st : sockets.tcp.TcpStatus} {ts : sockets.tcp.TcpSockets TM TE B G C O}
      {e : sockets.tcp.ListenError} {refusal : sockets.listener.AcceptError}
      (row : listener.row = some h)
      (status : sockets.tcp.TcpSockets.status tcp ss.tcp h = ok (.Ok st)) (closed : st.state = .Closed)
      (nothing : sockets.listener.SocketSet.nothing_to_hand_over tcp udp ss h = ok true)
      (listen : sockets.tcp_calls.TcpSockets.listen tcp ss.tcp h listener.«local» = ok (.Err e, ts))
      (mapped : sockets.listener.listen_refusal e = ok refusal) (usable : ListenerUsable listener) :
      AcceptRun tcp udp ss listener (.Err refusal) { ss with tcp := ts } listener
  /-- A later state with the row's SYN acknowledged, or a CLOSED row with an octet or another end: the row is
  handed over and the listener goes on on a fresh row, or on none. -/
  | handover {h : sockets.TcpHandle} {st : sockets.tcp.TcpStatus} {fresh : Option sockets.TcpHandle} {ss' : Socks}
      (row : listener.row = some h)
      (status : sockets.tcp.TcpSockets.status tcp ss.tcp h = ok (.Ok st))
      (state : st.state ≠ .Listen ∧ st.state ≠ .SynReceived)
      (closed : st.state = .Closed → sockets.listener.SocketSet.nothing_to_hand_over tcp udp ss h = ok false)
      (acked : st.state ≠ .Closed → sockets.tcp.TcpSockets.syn_acknowledged tcp ss.tcp h = ok true)
      (run : ListenFreshRun tcp udp ss listener.«local» listener.options fresh ss')
      (usable : ListenerUsable listener) :
      AcceptRun tcp udp ss listener (.Ok (some h)) ss' { listener with row := fresh }

private theorem handover_run {ss ss' : Socks} {listener kept : Listening} {answer : AcceptAnswer}
    {h : sockets.TcpHandle} {st : sockets.tcp.TcpStatus} (row : listener.row = some h)
    (status : sockets.tcp.TcpSockets.status tcp ss.tcp h = ok (.Ok st))
    (state : st.state ≠ .Listen ∧ st.state ≠ .SynReceived)
    (closed : st.state = .Closed → sockets.listener.SocketSet.nothing_to_hand_over tcp udp ss h = ok false)
    (acked : st.state ≠ .Closed → sockets.tcp.TcpSockets.syn_acknowledged tcp ss.tcp h = ok true)
    (usable : ListenerUsable listener)
    (run : (do
      let (fresh, self1) ← sockets.listener.SocketSet.listen_fresh tcp udp ss listener.«local» listener.options
      ok (core.result.Result.Ok (some h), self1, { listener with row := fresh })) = ok (answer, ss', kept)) :
    AcceptRun tcp udp ss listener answer ss' kept := by
  obtain ⟨⟨_, _⟩, fresh, run⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl, rfl⟩ := Library.ok_triple_inj run
  exact .handover row status state closed acked (listen_fresh_run fresh) usable

/-- How `accept` and `set_options` look at the hop limit. -/
theorem hop_limit_look (hop : Option U8) :
    (match hop with
      | none => ok (none, false)
      | some i => do
        let zero ← match i with
          | 0#uscalar => ok true
          | _ => ok false
        ok (hop, zero)) = ok (hop, decide (hop = some 0#u8)) := by
  cases hop with
  | none => rfl
  | some i =>
    dsimp only
    split
    · rw [Std.bind_ok]
      exact congrArg (fun zero => ok (some 0#u8, zero)) (decide_eq_true (p := some 0#u8 = some 0#u8) rfl).symm
    · next other =>
      rw [Std.bind_ok]
      exact congrArg (fun zero => ok (some i, zero))
        (decide_eq_false (p := some i = some 0#u8) (mt Option.some.inj other)).symm

/-- Every run of `accept` is one of its arms. -/
theorem accept_run {ss ss' : Socks} {listener kept : Listening} {answer : AcceptAnswer}
    (run : sockets.listener.SocketSet.accept tcp udp ss listener = ok (answer, ss', kept)) :
    AcceptRun tcp udp ss listener answer ss' kept := by
  obtain ⟨row, endpoint, options⟩ := listener
  unfold sockets.listener.SocketSet.accept at run
  dsimp only at run
  split at run
  · next zero =>
    obtain ⟨rfl, rfl, rfl⟩ := Library.ok_triple_inj run
    exact .port zero
  next port =>
  obtain ⟨_, look, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj ((hop_limit_look options.hop_limit).symm.trans look)
  simp only [Std.uncurry_apply_pair] at run
  split at run
  · next zero =>
    obtain ⟨rfl, rfl, rfl⟩ := Library.ok_triple_inj run
    exact .hopLimit port (of_decide_eq_true zero)
  next hop =>
  have usable : ListenerUsable ⟨row, endpoint, options⟩ := ⟨port, fun zero => hop (decide_eq_true zero)⟩
  cases row with
  | none =>
    obtain ⟨⟨_, _⟩, fresh, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl, rfl⟩ := Library.ok_triple_inj run
    exact .unarmed rfl (listen_fresh_run fresh) usable
  | some h =>
    obtain ⟨status, statusRun, run⟩ := Library.bind_ok_inv run
    cases status with
    | Err u =>
      cases u
      obtain ⟨rfl, rfl, rfl⟩ := Library.ok_triple_inj run
      exact .stale rfl statusRun usable
    | Ok st =>
      cases hs : st.state <;> simp only [hs] at run
      case Closed =>
        obtain ⟨b, nothing, run⟩ := Library.bind_ok_inv run
        cases b with
        | true =>
          simp only [↓reduceIte] at run
          obtain ⟨⟨listened, ts⟩, listenRun, run⟩ := Library.bind_ok_inv run
          cases listened with
          | Ok u =>
            obtain ⟨rfl, rfl, rfl⟩ := Library.ok_triple_inj run
            exact .relisten rfl statusRun hs nothing listenRun usable
          | Err e =>
            obtain ⟨refusal, mapped, run⟩ := Library.bind_ok_inv run
            obtain ⟨rfl, rfl, rfl⟩ := Library.ok_triple_inj run
            exact .relistenRefused rfl statusRun hs nothing listenRun mapped usable
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at run
          exact handover_run rfl statusRun (by rw [hs]; exact ⟨nofun, nofun⟩) (fun _ => nothing)
            (fun open_ => (open_ hs).elim) usable run
      case Listen =>
        obtain ⟨rfl, rfl, rfl⟩ := Library.ok_triple_inj run
        exact .pending rfl statusRun (.inl hs) usable
      case SynReceived =>
        obtain ⟨rfl, rfl, rfl⟩ := Library.ok_triple_inj run
        exact .pending rfl statusRun (.inr (.inl hs)) usable
      all_goals
        obtain ⟨said, asked, run⟩ := Library.bind_ok_inv run
        cases said with
        | true =>
          simp only [↓reduceIte] at run
          exact handover_run rfl statusRun (by rw [hs]; exact ⟨nofun, nofun⟩)
            (fun closed => by rw [hs] at closed; cases closed) (fun _ => asked) usable run
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at run
          obtain ⟨rfl, rfl, rfl⟩ := Library.ok_triple_inj run
          exact .pending rfl statusRun (.inr (.inr ⟨by rw [hs]; nofun, asked⟩)) usable

/-- What `accept` goes on with when the port is not zero. -/
private theorem past_port {listener : Listening} (port : listener.«local».port ≠ 0#u16) {α : Type}
    {refused last : Result α} {rest : Option U8 × Bool → Result α}
    (goes : rest (listener.options.hop_limit, decide (listener.options.hop_limit = some 0#u8)) = last) :
    (if listener.«local».port = 0#u16 then refused else do
      let looked ← match listener.options.hop_limit with
        | none => ok (none, false)
        | some i => do
          let zero ← match i with
            | 0#uscalar => ok true
            | _ => ok false
          ok (listener.options.hop_limit, zero)
      rest looked) = last := by
  rw [ite_eq_right port, hop_limit_look, Std.bind_ok, goes]

/-- Each arm of `accept` is a run of it. -/
theorem AcceptRun.run {ss ss' : Socks} {listener kept : Listening} {answer : AcceptAnswer}
    (arm : AcceptRun tcp udp ss listener answer ss' kept) :
    sockets.listener.SocketSet.accept tcp udp ss listener = ok (answer, ss', kept) := by
  unfold sockets.listener.SocketSet.accept
  cases arm with
  | port zero => exact ite_eq_left zero
  | hopLimit port zero => exact past_port port (ite_eq_left (decide_eq_true zero))
  | unarmed row run usable =>
    refine past_port usable.1 ?_
    simp only [decide_eq_false usable.2, Bool.false_eq_true, row, run.run, Std.bind_ok, Std.uncurry_apply_pair,
      ↓reduceIte]
  | stale row status usable =>
    refine past_port usable.1 ?_
    simp only [decide_eq_false usable.2, Bool.false_eq_true, row, status, Std.bind_ok, Std.uncurry_apply_pair,
      ↓reduceIte]
    rw [← row]
  | @pending h st row status state usable =>
    refine past_port usable.1 ?_
    rcases state with state | state | ⟨open_, young⟩
    case inr.inr =>
      cases state : st.state <;> first
        | exact absurd state open_
        | simp only [decide_eq_false usable.2, Bool.false_eq_true, row, status, state, young, Std.bind_ok,
            Std.uncurry_apply_pair, ↓reduceIte]
          rw [← row]
    all_goals
      simp only [decide_eq_false usable.2, Bool.false_eq_true, row, status, state, Std.bind_ok,
        Std.uncurry_apply_pair, ↓reduceIte]
      rw [← row]
  | relisten row status closed nothing listen usable =>
    refine past_port usable.1 ?_
    simp only [decide_eq_false usable.2, Bool.false_eq_true, row, status, closed, nothing, listen, Std.bind_ok,
      Std.uncurry_apply_pair, ↓reduceIte]
    rw [← row]
  | relistenRefused row status closed nothing listen mapped usable =>
    refine past_port usable.1 ?_
    simp only [decide_eq_false usable.2, Bool.false_eq_true, row, status, closed, nothing, listen, mapped,
      Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte]
    rw [← row]
  | @handover h st _ _ row status state closed acked run usable =>
    refine past_port usable.1 ?_
    have fresh := run.run
    by_cases gone : st.state = .Closed
    · simp only [decide_eq_false usable.2, Bool.false_eq_true, row, status, gone, closed gone, fresh, Std.bind_ok,
        Std.uncurry_apply_pair, ↓reduceIte]
    · have asked := acked gone
      cases hs : st.state <;> first
        | exact absurd hs gone
        | exact absurd hs state.1
        | exact absurd hs state.2
        | simp only [decide_eq_false usable.2, Bool.false_eq_true, row, status, hs, asked, fresh, Std.bind_ok,
            Std.uncurry_apply_pair, ↓reduceIte]

/-- `accept` keeps where the listener listens and its settings. -/
theorem accept_keeps_config {ss ss' : Socks} {listener kept : Listening} {answer : AcceptAnswer}
    (run : sockets.listener.SocketSet.accept tcp udp ss listener = ok (answer, ss', kept)) :
    kept.«local» = listener.«local» ∧ kept.options = listener.options := by
  cases accept_run run <;> exact ⟨rfl, rfl⟩

#print axioms listen_fresh_run
#print axioms ListenFreshRun.run
#print axioms accept_run
#print axioms AcceptRun.run
#print axioms accept_keeps_config

end StackGlue.Poll
