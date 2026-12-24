import StackProofs.Top.Glue.PollTcpTableRanConnect

/-! # Where a refused `listen` and a refused `connect` stopped

`ListenErr` and `ConnectErr` have one case for each place the call gives up. Every case but the last of each
made no host call and left the table, and the interface's context, as they were. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}

local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

inductive ListenErr (tcp : sockets.TcpMemory TM TE B G C O) (ts : TcpSocks) (h : sockets.TcpHandle)
    (endpoint : sockets.ListenEndpoint) : sockets.tcp.ListenError → TcpSocks → Prop
  /-- The handle names no socket. -/
  | stale (row : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Err ())) : ListenErr tcp ts h endpoint .InvalidHandle ts
  | port {at_ : Usize} (row : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok at_)) (zero : endpoint.port = 0#u16) :
      ListenErr tcp ts h endpoint .Unaddressable ts
  /-- The host refused the OPEN, and either the row is not in TIME-WAIT or the OPEN after its ABORT was refused. -/
  | refused {at_ : Usize} {bound : fictionet_interface_streams.tcp.TcpBound}
      {why : fictionet_interface_streams.tcp.TcpError} {one last : TcpSocks}
      (row : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok at_)) (port : endpoint.port ≠ 0#u16)
      (bound_ : sockets.tcp.bound_of endpoint.address = ok bound)
      (first : sockets.tcp_calls.TcpSockets.open_passive tcp ts at_ endpoint.port bound = ok (.Err why, one))
      (second : sockets.tcp_calls.TcpSockets.listen_after_time_wait tcp one at_ endpoint.port bound =
        ok (.Err .InvalidState, last)) : ListenErr tcp ts h endpoint .InvalidState last

/-- `listen_after_time_wait` refuses with `InvalidState` alone. -/
theorem listen_after_time_wait_err {ts ts' : TcpSocks} {at_ : Usize} {port : U16}
    {bound : fictionet_interface_streams.tcp.TcpBound} {e : sockets.tcp.ListenError}
    (run : sockets.tcp_calls.TcpSockets.listen_after_time_wait tcp ts at_ port bound = ok (.Err e, ts')) :
    e = .InvalidState := by
  unfold sockets.tcp_calls.TcpSockets.listen_after_time_wait at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨again, _⟩, -, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    cases again <;> cases (Library.ok_pair_inj run).1
    rfl
  · cases (Library.ok_pair_inj run).1
    rfl

theorem listen_err_cases {ts ts' : TcpSocks} {h : sockets.TcpHandle} {endpoint : sockets.ListenEndpoint}
    {e : sockets.tcp.ListenError} (run : sockets.tcp_calls.TcpSockets.listen tcp ts h endpoint = ok (.Err e, ts')) :
    ListenErr tcp ts h endpoint e ts' := by
  unfold sockets.tcp_calls.TcpSockets.listen at run
  obtain ⟨found, row, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ =>
    dsimp only at run
    obtain ⟨said, rfl⟩ := Library.ok_pair_inj run
    cases said
    exact .stale row
  | Ok at_ =>
    dsimp only at run
    split at run
    next zero =>
      obtain ⟨said, rfl⟩ := Library.ok_pair_inj run
      cases said
      exact .port row zero
    next port =>
      obtain ⟨bound, bound_, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨opened, one⟩, first, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      cases opened with
      | Ok _ =>
        obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
        cases (Library.ok_pair_inj run).1
      | Err why =>
        obtain ⟨⟨waited, last⟩, second, run⟩ := Library.bind_ok_inv run
        simp only [Std.uncurry_apply_pair] at run
        cases waited with
        | Ok _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at run
          obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
          cases (Library.ok_pair_inj run).1
        | Err e' =>
          obtain rfl := listen_after_time_wait_err second
          simp only [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
            Std.bind_ok] at run
          obtain ⟨said, rfl⟩ := Library.ok_pair_inj run
          cases said
          exact .refused row port bound_ first second

inductive ConnectErr (tcp : sockets.TcpMemory TM TE B G C O) (ts : TcpSocks) (h : sockets.TcpHandle)
    (cx : iface.context.Context) (remote : sockets.Endpoint) (endpoint : sockets.ListenEndpoint) :
    sockets.tcp.ConnectError → TcpSocks → iface.context.Context → Prop
  /-- The handle names no socket. -/
  | stale (row : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Err ())) :
      ConnectErr tcp ts h cx remote endpoint .InvalidHandle ts cx
  /-- The socket is in a state `connect` does not open from. -/
  | busy {at_ : Usize} {state : sockets.tcp.State} (row : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok at_))
      (read : sockets.tcp.TcpSockets.state_at tcp ts at_ = ok state) (past : tcpConnectFrom state = false) :
      ConnectErr tcp ts h cx remote endpoint .InvalidState ts cx
  /-- There are no ends to open. -/
  | ends {at_ : Usize} {state : sockets.tcp.State} {e : sockets.tcp.ConnectError}
      (row : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok at_))
      (read : sockets.tcp.TcpSockets.state_at tcp ts at_ = ok state) (from_ : tcpConnectFrom state = true)
      (none_ : sockets.tcp_calls.active_ends cx remote endpoint = ok (.Err e)) :
      ConnectErr tcp ts h cx remote endpoint e ts cx
  /-- The host refused the OPEN between the ends chosen. -/
  | refused {at_ : Usize} {state : sockets.tcp.State} {chosen : addresses.Address × Bool} {port : U16}
      {one last : TcpSocks} {context : iface.context.Context} {why : fictionet_interface_streams.tcp.TcpError}
      {e : sockets.tcp.ConnectError}
      (row : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok at_))
      (read : sockets.tcp.TcpSockets.state_at tcp ts at_ = ok state) (from_ : tcpConnectFrom state = true)
      (ends_ : sockets.tcp_calls.active_ends cx remote endpoint = ok (.Ok chosen))
      (port_ : tcpConnectPort cx endpoint chosen.2 = ok (context, port))
      (opened : sockets.tcp_calls.TcpSockets.open_active tcp one at_
        { «local» := { address := chosen.1, port := port }, remote := remote } chosen.2 = ok (.Err why, last))
      (said : e = .InvalidState ↔ why = .ConnectionAlreadyExists ∨ why = .InsufficientResources) :
      ConnectErr tcp ts h cx remote endpoint e last context

theorem connect_err_cases {ts ts' : TcpSocks} {h : sockets.TcpHandle} {cx cx' : iface.context.Context}
    {remote : sockets.Endpoint} {endpoint : sockets.ListenEndpoint} {e : sockets.tcp.ConnectError}
    (run : sockets.tcp_calls.TcpSockets.connect tcp ts h cx remote endpoint = ok (.Err e, ts', cx')) :
    ConnectErr tcp ts h cx remote endpoint e ts' cx' := by
  unfold sockets.tcp_calls.TcpSockets.connect at run
  obtain ⟨found, row, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ =>
    dsimp only at run
    obtain ⟨said, rfl, rfl⟩ := Library.ok_triple_inj run
    cases said
    exact .stale row
  | Ok at_ =>
    dsimp only at run
    obtain ⟨state, read, run⟩ := Library.bind_ok_inv run
    obtain ⟨b, flag, run⟩ := Library.bind_ok_inv run
    have opens : b = tcpConnectFrom state := by cases state <;> exact (Library.ok_inj flag).symm
    subst opens
    split at run
    next yes =>
      obtain ⟨ends, picked, run⟩ := Library.bind_ok_inv run
      cases ends with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
          Std.bind_ok] at run
        obtain ⟨said, rfl, rfl⟩ := Library.ok_triple_inj run
        cases said
        exact .ends row read yes picked
      | Ok chosen =>
        obtain ⟨source, drawn⟩ := chosen
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at run
        obtain ⟨⟨context, port⟩, draw, run⟩ := Library.bind_ok_inv run
        simp only [Std.uncurry_apply_pair] at run
        have port_ : tcpConnectPort cx endpoint drawn = ok (context, port) := by
          unfold tcpConnectPort
          split at draw
          next yes =>
            obtain ⟨⟨_, _⟩, drew, draw⟩ := Library.bind_ok_inv draw
            simp only [Std.uncurry_apply_pair] at draw
            rw [ite_eq_left yes, drew, Std.bind_ok]
            exact draw
          next no =>
            rw [ite_eq_right no]
            exact draw
        obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
        obtain ⟨⟨opened, last⟩, open_, run⟩ := Library.bind_ok_inv run
        simp only [Std.uncurry_apply_pair] at run
        cases opened with
        | Ok _ =>
          obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
          cases (Library.ok_triple_inj run).1
        | Err why =>
          cases why <;>
          · obtain ⟨said, rfl, rfl⟩ := Library.ok_triple_inj run
            cases said
            exact .refused (chosen := (source, drawn)) row read yes picked port_ open_ (by simp)
    next no =>
      obtain ⟨said, rfl, rfl⟩ := Library.ok_triple_inj run
      cases said
      exact .busy row read (Bool.eq_false_of_not_eq_true no)

end StackGlue.Poll
