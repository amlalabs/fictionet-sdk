import Library
import FictionetStack.Groups.sockets_tcp_RecvError
import FictionetStack.Groups.sockets_listener_SocketSet_accept
import FictionetStack.Groups.sockets_listener_SocketSet_nothing_to_hand_over
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_peek
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_recv_name

/-! # The arms of the generated `accept`

`SocketSet::accept` (stack/src/sockets/listener.rs) and its fresh row `listen_fresh`, read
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

/-- What `listen_fresh` did: no free row; a row listening; a refused setting or `listen`, the row
removed again. -/
inductive ListenFreshRun (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (ss : Socks) (endpoint : sockets.ListenEndpoint) (options : sockets.tcp.TcpOptions) :
    AcceptAnswer → Socks → Prop where
  | full {ss' : Socks} (add : sockets.SocketSet.add_tcp tcp udp ss = ok (.Err (), ss')) :
      ListenFreshRun tcp udp ss endpoint options (.Ok none) ss'
  | listening {h : sockets.TcpHandle} {ss1 : Socks} {ts ts1 : sockets.tcp.TcpSockets TM TE B G C O}
      (add : sockets.SocketSet.add_tcp tcp udp ss = ok (.Ok h, ss1))
      (set : sockets.tcp.TcpSockets.set_options tcp ss1.tcp h options = ok (.Ok (), ts))
      (listen : sockets.tcp_calls.TcpSockets.listen tcp ts h endpoint = ok (.Ok (), ts1)) :
      ListenFreshRun tcp udp ss endpoint options (.Ok (some h)) { ss1 with tcp := ts1 }
  | listenRefused {h : sockets.TcpHandle} {ss1 ss' : Socks} {ts ts1 : sockets.tcp.TcpSockets TM TE B G C O}
      {e : sockets.tcp.ListenError} {refusal : sockets.listener.AcceptError} {removed : core.result.Result Unit sockets.InvalidHandle}
      (add : sockets.SocketSet.add_tcp tcp udp ss = ok (.Ok h, ss1))
      (set : sockets.tcp.TcpSockets.set_options tcp ss1.tcp h options = ok (.Ok (), ts))
      (listen : sockets.tcp_calls.TcpSockets.listen tcp ts h endpoint = ok (.Err e, ts1))
      (mapped : sockets.listener.listen_refusal e = ok refusal)
      (remove : sockets.SocketSet.remove_tcp tcp udp { ss1 with tcp := ts1 } h = ok (removed, ss')) :
      ListenFreshRun tcp udp ss endpoint options (.Err refusal) ss'
  | optionsRefused {h : sockets.TcpHandle} {ss1 ss' : Socks} {ts : sockets.tcp.TcpSockets TM TE B G C O}
      {e : sockets.tcp.OptionsError} {refusal : sockets.listener.AcceptError} {removed : core.result.Result Unit sockets.InvalidHandle}
      (add : sockets.SocketSet.add_tcp tcp udp ss = ok (.Ok h, ss1))
      (set : sockets.tcp.TcpSockets.set_options tcp ss1.tcp h options = ok (.Err e, ts))
      (mapped : sockets.listener.options_refusal e = ok refusal)
      (remove : sockets.SocketSet.remove_tcp tcp udp { ss1 with tcp := ts } h = ok (removed, ss')) :
      ListenFreshRun tcp udp ss endpoint options (.Err refusal) ss'

/-- Every run of `listen_fresh` is one of its arms. -/
theorem listen_fresh_run {ss ss' : Socks} {endpoint : sockets.ListenEndpoint} {options : sockets.tcp.TcpOptions}
    {result : AcceptAnswer}
    (run : sockets.listener.SocketSet.listen_fresh tcp udp ss endpoint options = ok (result, ss')) :
    ListenFreshRun tcp udp ss endpoint options result ss' := by
  unfold sockets.listener.SocketSet.listen_fresh at run
  obtain ⟨⟨added, ss1⟩, add, run⟩ := Library.bind_ok_inv run
  cases added with
  | Err u =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    cases u; exact .full add
  | Ok h =>
    obtain ⟨⟨set, ts⟩, setRun, run⟩ := Library.bind_ok_inv run
    cases set with
    | Ok u =>
      cases u
      obtain ⟨⟨listened, ts1⟩, listenRun, run⟩ := Library.bind_ok_inv run
      cases listened with
      | Ok u =>
        cases u
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        exact .listening add setRun listenRun
      | Err e =>
        obtain ⟨refusal, mapped, run⟩ := Library.bind_ok_inv run
        obtain ⟨⟨_, ss2⟩, removeRun, run⟩ := Library.bind_ok_inv run
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        exact .listenRefused add setRun listenRun mapped removeRun
    | Err e =>
      obtain ⟨refusal, mapped, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨_, ss2⟩, removeRun, run⟩ := Library.bind_ok_inv run
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      exact .optionsRefused add setRun mapped removeRun

/-- Each arm of `listen_fresh` is a run of it. -/
theorem ListenFreshRun.run {ss ss' : Socks} {endpoint : sockets.ListenEndpoint} {options : sockets.tcp.TcpOptions}
    {result : AcceptAnswer} (arm : ListenFreshRun tcp udp ss endpoint options result ss') :
    sockets.listener.SocketSet.listen_fresh tcp udp ss endpoint options = ok (result, ss') := by
  unfold sockets.listener.SocketSet.listen_fresh
  cases arm with
  | full add => simp only [add, Std.bind_ok, Std.uncurry_apply_pair]
  | listening add set listen => simp only [add, set, listen, Std.bind_ok, Std.uncurry_apply_pair]
  | listenRefused add set listen mapped remove => simp only [add, set, listen, mapped, remove, Std.bind_ok, Std.uncurry_apply_pair]
  | optionsRefused add set mapped remove => simp only [add, set, mapped, remove, Std.bind_ok, Std.uncurry_apply_pair]

/-- The row a handover leaves the listener on: the fresh one, or none. -/
def freshRow : AcceptAnswer → Option sockets.TcpHandle
  | .Ok fresh => fresh
  | .Err _ => none

/-- What `accept` did, arm by arm. The arm is picked by the listener's row, the row's state
(`status`), on a CLOSED row `nothing_to_hand_over` (`peek h 1` refused with `InvalidState`,
`Refused` or `TimedOut`), and on a fresh row `listen_fresh`'s own arms. -/
inductive AcceptRun (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (ss : Socks) (listener : Listening) : AcceptAnswer → Socks → Listening → Prop where
  /-- No row: a fresh one, or none while no row is free. -/
  | unarmed {fresh : Option sockets.TcpHandle} {ss' : Socks} (row : listener.row = none)
      (run : ListenFreshRun tcp udp ss listener.«local» listener.options (.Ok fresh) ss') :
      AcceptRun tcp udp ss listener (.Ok none) ss' { listener with row := fresh }
  /-- No row, and the fresh one refused. -/
  | unarmedRefused {e : sockets.listener.AcceptError} {ss' : Socks} (row : listener.row = none)
      (run : ListenFreshRun tcp udp ss listener.«local» listener.options (.Err e) ss') :
      AcceptRun tcp udp ss listener (.Err e) ss' listener
  /-- A stale row. -/
  | stale {h : sockets.TcpHandle} (row : listener.row = some h)
      (status : sockets.tcp.TcpSockets.status tcp ss.tcp h = ok (.Err ())) :
      AcceptRun tcp udp ss listener (.Err .InvalidHandle) ss listener
  /-- A row in LISTEN or SYN-RECEIVED. -/
  | pending {h : sockets.TcpHandle} {st : sockets.tcp.TcpStatus} (row : listener.row = some h)
      (status : sockets.tcp.TcpSockets.status tcp ss.tcp h = ok (.Ok st))
      (state : st.state = .Listen ∨ st.state = .SynReceived) :
      AcceptRun tcp udp ss listener (.Ok none) ss listener
  /-- A CLOSED row with nothing to hand over listens again. -/
  | relisten {h : sockets.TcpHandle} {st : sockets.tcp.TcpStatus} {ts : sockets.tcp.TcpSockets TM TE B G C O}
      (row : listener.row = some h)
      (status : sockets.tcp.TcpSockets.status tcp ss.tcp h = ok (.Ok st)) (closed : st.state = .Closed)
      (nothing : sockets.listener.SocketSet.nothing_to_hand_over tcp udp ss h = ok true)
      (listen : sockets.tcp_calls.TcpSockets.listen tcp ss.tcp h listener.«local» = ok (.Ok (), ts)) :
      AcceptRun tcp udp ss listener (.Ok none) { ss with tcp := ts } listener
  /-- The same, `listen` refused. -/
  | relistenRefused {h : sockets.TcpHandle} {st : sockets.tcp.TcpStatus} {ts : sockets.tcp.TcpSockets TM TE B G C O}
      {e : sockets.tcp.ListenError} {refusal : sockets.listener.AcceptError}
      (row : listener.row = some h)
      (status : sockets.tcp.TcpSockets.status tcp ss.tcp h = ok (.Ok st)) (closed : st.state = .Closed)
      (nothing : sockets.listener.SocketSet.nothing_to_hand_over tcp udp ss h = ok true)
      (listen : sockets.tcp_calls.TcpSockets.listen tcp ss.tcp h listener.«local» = ok (.Err e, ts))
      (mapped : sockets.listener.listen_refusal e = ok refusal) :
      AcceptRun tcp udp ss listener (.Err refusal) { ss with tcp := ts } listener
  /-- Any other state, or a CLOSED row with an octet or another end: the row is handed over and
  the listener goes on on a fresh row, or on none. -/
  | handover {h : sockets.TcpHandle} {st : sockets.tcp.TcpStatus} {fresh : AcceptAnswer} {ss' : Socks}
      (row : listener.row = some h)
      (status : sockets.tcp.TcpSockets.status tcp ss.tcp h = ok (.Ok st))
      (state : st.state ≠ .Listen ∧ st.state ≠ .SynReceived)
      (closed : st.state = .Closed → sockets.listener.SocketSet.nothing_to_hand_over tcp udp ss h = ok false)
      (run : ListenFreshRun tcp udp ss listener.«local» listener.options fresh ss') :
      AcceptRun tcp udp ss listener (.Ok (some h)) ss' { listener with row := freshRow fresh }

private theorem handover_run {ss ss' : Socks} {listener kept : Listening} {answer : AcceptAnswer}
    {h : sockets.TcpHandle} {st : sockets.tcp.TcpStatus} (row : listener.row = some h)
    (status : sockets.tcp.TcpSockets.status tcp ss.tcp h = ok (.Ok st))
    (state : st.state ≠ .Listen ∧ st.state ≠ .SynReceived)
    (closed : st.state = .Closed → sockets.listener.SocketSet.nothing_to_hand_over tcp udp ss h = ok false)
    (run : (do
      let (r1, self1) ← sockets.listener.SocketSet.listen_fresh tcp udp ss listener.«local» listener.options
      match r1 with
      | core.result.Result.Ok fresh =>
        ok (core.result.Result.Ok (some h), self1, { listener with row := fresh })
      | core.result.Result.Err _ =>
        ok (core.result.Result.Ok (some h), self1, { listener with row := none })) =
      ok (answer, ss', kept)) :
    AcceptRun tcp udp ss listener answer ss' kept := by
  obtain ⟨⟨r1, ss1⟩, fresh, run⟩ := Library.bind_ok_inv run
  have arm := AcceptRun.handover (fresh := r1) row status state closed (listen_fresh_run fresh)
  cases r1 <;>
  · obtain ⟨rfl, rfl, rfl⟩ := Library.ok_triple_inj run
    exact arm

/-- Every run of `accept` is one of its arms. -/
theorem accept_run {ss ss' : Socks} {listener kept : Listening} {answer : AcceptAnswer}
    (run : sockets.listener.SocketSet.accept tcp udp ss listener = ok (answer, ss', kept)) :
    AcceptRun tcp udp ss listener answer ss' kept := by
  unfold sockets.listener.SocketSet.accept at run
  cases row : listener.row with
  | none =>
    simp only [row] at run
    obtain ⟨⟨r0, ss1⟩, fresh, run⟩ := Library.bind_ok_inv run
    have arm := listen_fresh_run fresh
    cases r0 with
    | Ok o =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, Std.uncurry_apply_pair] at run
      obtain ⟨rfl, rfl, rfl⟩ := Library.ok_triple_inj run
      exact .unarmed row arm
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, Std.bind_tc_ok, Std.uncurry_apply_pair] at run
      obtain ⟨rfl, rfl, rfl⟩ := Library.ok_triple_inj run
      exact .unarmedRefused row arm
  | some h =>
    simp only [row] at run
    obtain ⟨status, statusRun, run⟩ := Library.bind_ok_inv run
    cases status with
    | Err u =>
      cases u
      obtain ⟨rfl, rfl, rfl⟩ := Library.ok_triple_inj run
      exact .stale row statusRun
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
            exact .relisten row statusRun hs nothing listenRun
          | Err e =>
            obtain ⟨refusal, mapped, run⟩ := Library.bind_ok_inv run
            obtain ⟨rfl, rfl, rfl⟩ := Library.ok_triple_inj run
            exact .relistenRefused row statusRun hs nothing listenRun mapped
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at run
          exact handover_run row statusRun (by rw [hs]; exact ⟨nofun, nofun⟩) (fun _ => nothing) run
      case Listen =>
        obtain ⟨rfl, rfl, rfl⟩ := Library.ok_triple_inj run
        exact .pending row statusRun (.inl hs)
      case SynReceived =>
        obtain ⟨rfl, rfl, rfl⟩ := Library.ok_triple_inj run
        exact .pending row statusRun (.inr hs)
      all_goals exact handover_run row statusRun (by rw [hs]; exact ⟨nofun, nofun⟩) (fun closed => by rw [hs] at closed; cases closed) run

/-- Each arm of `accept` is a run of it. -/
theorem AcceptRun.run {ss ss' : Socks} {listener kept : Listening} {answer : AcceptAnswer}
    (arm : AcceptRun tcp udp ss listener answer ss' kept) :
    sockets.listener.SocketSet.accept tcp udp ss listener = ok (answer, ss', kept) := by
  unfold sockets.listener.SocketSet.accept
  cases arm with
  | unarmed row run =>
    simp only [row, run.run, Std.bind_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch]
  | unarmedRefused row run =>
    simp only [row, run.run, Std.bind_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, Std.bind_tc_ok]
  | stale row status => simp only [row, status, Std.bind_ok]
  | pending row status state =>
    rcases state with state | state <;> simp only [row, status, state, Std.bind_ok]
  | relisten row status closed nothing listen =>
    simp only [row, status, closed, nothing, listen, Std.bind_ok, ↓reduceIte]
    rfl
  | relistenRefused row status closed nothing listen mapped =>
    simp only [row, status, closed, nothing, listen, Std.bind_ok, ↓reduceIte]
    simp only [Std.uncurry_apply_pair, mapped, Std.bind_ok]
  | @handover h st fresh _ row status state closed run =>
    have once := run.run
    cases hs : st.state <;> simp only [hs] at state closed
    all_goals first
      | exact absurd rfl state.1
      | exact absurd rfl state.2
      | (simp only [row, status, hs, closed, Bool.false_eq_true, ↓reduceIte, once, Std.bind_ok]
         cases fresh <;> rfl)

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
