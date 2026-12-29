import StackProofs.Acceptance.OnMemory
import StackProofs.Effect.Iface.Addresses
import CoreProofs.Lemmas.Loop.Admissible
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_connect
import StackProofs.Effect.Sockets.TcpOpen

/-! The steps of `connect` of `TcpSockets`, and `connect` itself, the one place proofs read them. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpError TcpHostCall TcpName)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect

variable {im : IpMemory}

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {s b : sockets.tcp.TcpSockets TM TE B G C O} {i : Usize} {ends : sockets.tcp_calls.Active}

local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "OpenAnswer" => core.result.Result TcpName TcpError

/-- The active OPEN of the row `i` between `ends`. -/
abbrev activeOpen (i : Usize) (ends : sockets.tcp_calls.Active) : TcpHostCall :=
  .OpenActive i ends.local.address ends.local.port ends.remote.address ends.remote.port

theorem tcpSockets_open_active_once_ran {answer}
    (run : sockets.tcp_calls.TcpSockets.open_active_once tcp s i ends = ok (answer, b)) :
    OpenAsked tcp s (activeOpen i ends) answer b := by
  unfold sockets.tcp_calls.TcpSockets.open_active_once at run
  obtain ⟨⟨said, host⟩, called, run⟩ := Library.bind_ok_inv run
  refine ⟨said, host, called, ?_⟩
  cases said with
  | Refused e => exact .inl ⟨e, rfl, run⟩
  | _ => cases Library.ok_inj run; exact .inr ⟨nofun, rfl, rfl⟩

/-- Whether an open was refused because the four ends are taken: the one answer `retry_ephemeral` goes on after. -/
def tcpEndsTaken : OpenAnswer → Bool
  | .Err .ConnectionAlreadyExists => true
  | _ => false

/-- The tries of `retry_ephemeral`, each from the next ephemeral port, until one is not told the ends are taken or
all were made. -/
inductive EphemeralTries (tcp : sockets.TcpMemory TM TE B G C O) (i : Usize) :
    TcpSocks → sockets.tcp_calls.Active → U32 → OpenAnswer → TcpSocks → Prop
  | over {s ends tries count} (counted : sockets.tcp.EPHEMERAL_COUNT = ok count) (done : ¬ tries < count) :
      EphemeralTries tcp i s ends tries (.Err .ConnectionAlreadyExists) s
  | last {s b ends tries count port next answer} (counted : sockets.tcp.EPHEMERAL_COUNT = ok count)
      (less : tries < count) (drawn : sockets.tcp.next_ephemeral ends.local.port = ok port)
      (add : tries + 1#u32 = ok next)
      (opened : sockets.tcp_calls.TcpSockets.open_active_once tcp s i
        { ends with «local» := { ends.local with port } } = ok (answer, b)) (free : tcpEndsTaken answer = false) :
      EphemeralTries tcp i s ends tries answer b
  | more {s mid b ends tries count port next answer} (counted : sockets.tcp.EPHEMERAL_COUNT = ok count)
      (less : tries < count) (drawn : sockets.tcp.next_ephemeral ends.local.port = ok port)
      (add : tries + 1#u32 = ok next)
      (opened : sockets.tcp_calls.TcpSockets.open_active_once tcp s i
        { ends with «local» := { ends.local with port } } = ok (.Err .ConnectionAlreadyExists, mid))
      (rest : EphemeralTries tcp i mid { ends with «local» := { ends.local with port } } next answer b) :
      EphemeralTries tcp i s ends tries answer b

private theorem retry_ephemeral_loop_tries : ∀ (s : TcpSocks) ends tries res,
    sockets.tcp_calls.TcpSockets.retry_ephemeral_loop tcp s i ends tries = ok res →
      EphemeralTries tcp i s ends tries res.1 res.2 := by
  apply sockets.tcp_calls.TcpSockets.retry_ephemeral_loop.fixpoint_induct tcp i
    (motive := fun loop => ∀ s ends tries res, loop s ends tries = ok res →
      EphemeralTries tcp i s ends tries res.1 res.2)
  · exact Loop.answers_admissible3 _
  · intro loop ih s ends tries res run
    obtain ⟨count, counted, run⟩ := Library.bind_ok_inv run
    split at run
    next less =>
      obtain ⟨port, drawn, run⟩ := Library.bind_ok_inv run
      obtain ⟨next, add, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨opened, mid⟩, once, run⟩ := Library.bind_ok_inv run
      rcases opened with nm | error
      · simp only [uncurry_apply_pair, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at run
        cases Library.ok_inj run
        exact .last counted less drawn add once rfl
      · cases error <;> simp only [uncurry_apply_pair, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at run
        case ConnectionAlreadyExists => exact .more counted less drawn add once (ih _ _ _ _ run)
        all_goals
          cases Library.ok_inj run
          exact .last counted less drawn add once rfl
    next done =>
      cases Library.ok_inj run
      exact .over counted done

/-- `open_active` opens once, and tries the next ports only where the port was drawn and the ends are taken. -/
theorem tcpSockets_open_active_ran {drawn : Bool} {answer}
    (run : sockets.tcp_calls.TcpSockets.open_active tcp s i ends drawn = ok (answer, b)) :
    ∃ opened mid, sockets.tcp_calls.TcpSockets.open_active_once tcp s i ends = ok (opened, mid) ∧
      (((drawn && tcpEndsTaken opened) = false ∧ answer = opened ∧ b = mid) ∨
        drawn = true ∧ opened = .Err .ConnectionAlreadyExists ∧ EphemeralTries tcp i mid ends 0#u32 answer b) := by
  unfold sockets.tcp_calls.TcpSockets.open_active at run
  obtain ⟨⟨opened, mid⟩, once, run⟩ := Library.bind_ok_inv run
  refine ⟨opened, mid, once, ?_⟩
  rcases opened with nm | error
  · cases Library.ok_inj run
    exact .inl ⟨Bool.and_false _, rfl, rfl⟩
  · cases error <;> simp only [uncurry_apply_pair] at run
    case ConnectionAlreadyExists =>
      cases drawn with
      | false => cases Library.ok_inj run; exact .inl ⟨rfl, rfl, rfl⟩
      | true => exact .inr ⟨rfl, rfl, retry_ephemeral_loop_tries _ _ _ _ run⟩
    all_goals
      cases Library.ok_inj run
      exact .inl ⟨Bool.and_false _, rfl, rfl⟩

/-- The states `connect` opens from: CLOSED, LISTEN and TIME-WAIT. -/
def tcpConnectFrom : sockets.tcp.State → Bool
  | .Closed | .Listen | .TimeWait => true
  | _ => false

/-- The states `connect` aborts before it opens: LISTEN and TIME-WAIT. -/
def tcpConnectAborts : sockets.tcp.State → Bool
  | .Listen | .TimeWait => true
  | _ => false

/-- The context and the local port `connect` opens with: a drawn port and the context after the draw,
or the port asked and the context as it was. -/
def tcpConnectPort (cx : iface.context.Context) (endpoint : sockets.ListenEndpoint) (drawn : Bool) :
    Result (iface.context.Context × U16) :=
  if drawn then do
    let drew ← iface.context.Context.draw_port cx
    ok (drew.2, drew.1)
  else ok (cx, endpoint.port)

theorem tcpConnectPort_ran {cx cx' : iface.context.Context} {endpoint : sockets.ListenEndpoint} {drawn : Bool}
    {port : U16} (run : tcpConnectPort cx endpoint drawn = ok (cx', port)) :
    (drawn = false ∧ port = endpoint.port ∧ cx' = cx) ∨
      drawn = true ∧ iface.context.Context.draw_port cx = ok (port, cx') := by
  cases drawn with
  | false => cases Library.ok_inj run; exact .inl ⟨rfl, rfl, rfl⟩
  | true =>
    obtain ⟨_, drew, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact .inr ⟨rfl, drew⟩

/-- What `connect` answers when the layer refused the open. -/
def tcpConnectError : TcpError → sockets.tcp.ConnectError
  | .ConnectionAlreadyExists | .InsufficientResources => .InvalidState
  | _ => .Unaddressable

/-- `connect`, with one case for each place it ends. -/
inductive ConnectRan (tcp : sockets.TcpMemory TM TE B G C O) (s : TcpSocks) (h : sockets.TcpHandle)
    (i : ifaceOn! lm im) (remote : addresses.Endpoint) (endpoint : sockets.ListenEndpoint) :
    core.result.Result Unit sockets.tcp.ConnectError → TcpSocks → ifaceOn! lm im → Prop
  /-- The handle names no socket. -/
  | stale (row : sockets.tcp.TcpSockets.row_of tcp s h = ok (.Err ())) :
      ConnectRan tcp s h i remote endpoint (.Err .InvalidHandle) s i
  /-- The socket is in a state `connect` does not open from. -/
  | busy {slot state} (row : sockets.tcp.TcpSockets.row_of tcp s h = ok (.Ok slot))
      (read : sockets.tcp.TcpSockets.state_at tcp s slot = ok state) (past : tcpConnectFrom state = false) :
      ConnectRan tcp s h i remote endpoint (.Err .InvalidState) s i
  /-- There are no ends to open. -/
  | ends {slot state e} (row : sockets.tcp.TcpSockets.row_of tcp s h = ok (.Ok slot))
      (read : sockets.tcp.TcpSockets.state_at tcp s slot = ok state) (from_ : tcpConnectFrom state = true)
      (none_ : sockets.tcp_calls.active_ends lm.mem im.mem i.cx i.stack remote endpoint = ok (.Err e)) :
      ConnectRan tcp s h i remote endpoint (.Err e) s i
  /-- The open between the ends chosen, on the host with the interface's device MTU, was answered `opened`. -/
  | asked {slot state source drawn context port mid host opened last answer b}
      (row : sockets.tcp.TcpSockets.row_of tcp s h = ok (.Ok slot))
      (read : sockets.tcp.TcpSockets.state_at tcp s slot = ok state) (from_ : tcpConnectFrom state = true)
      (chosen : sockets.tcp_calls.active_ends lm.mem im.mem i.cx i.stack remote endpoint = ok (.Ok (source, drawn)))
      (port_ : tcpConnectPort i.cx endpoint drawn = ok (context, port))
      (aborted : (if tcpConnectAborts state then sockets.tcp_calls.TcpSockets.abort_before_open tcp s slot else ok s) =
        ok mid)
      (wide : fictionet_layer_tcp.Tcp.set_device_mtu tcp.fictionet_layer_tcpmemoryMemoryInst mid.host
        context.device_ip_mtu = ok host)
      (open_ : sockets.tcp_calls.TcpSockets.open_active tcp { mid with host } slot
        { «local» := { address := source, port }, remote } drawn = ok (opened, last))
      (ended : match opened with
        | .Ok nm => answer = .Ok () ∧
            sockets.tcp.TcpSockets.finish_open tcp last slot nm { address := none, port := 0#u16 } = ok b
        | .Err why => answer = .Err (tcpConnectError why) ∧ b = last) :
      ConnectRan tcp s h i remote endpoint answer b { i with cx := context }

theorem tcpSockets_connect_ran {h : sockets.TcpHandle} {i i' : ifaceOn! lm im} {remote : addresses.Endpoint}
    {endpoint : sockets.ListenEndpoint} {answer}
    (run : sockets.tcp_calls.TcpSockets.connect tcp lm.mem im.mem s h i remote endpoint = ok (answer, b, i')) :
    ConnectRan tcp s h i remote endpoint answer b i' := by
  unfold sockets.tcp_calls.TcpSockets.connect at run
  obtain ⟨found, row, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ => cases Library.ok_inj run; exact .stale row
  | Ok slot =>
    obtain ⟨state, read, run⟩ := Library.bind_ok_inv run
    obtain ⟨from_, flag, run⟩ := Library.bind_ok_inv run
    obtain rfl : from_ = tcpConnectFrom state := by cases state <;> exact (Library.ok_inj flag).symm
    split at run
    next yes =>
      obtain ⟨ends, chosen, run⟩ := Library.bind_ok_inv run
      cases ends with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, Library.result_residual_same] at run
        cases Library.ok_inj run
        exact .ends row read yes chosen
      | Ok ends =>
        obtain ⟨source, drawn⟩ := ends
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair] at run
        obtain ⟨⟨context, port⟩, draw, run⟩ := Library.bind_ok_inv run
        obtain ⟨aborts, flag, run⟩ := Library.bind_ok_inv run
        obtain rfl : aborts = tcpConnectAborts state := by cases state <;> exact (Library.ok_inj flag).symm
        obtain ⟨mid, aborted, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, width, run⟩ := Library.bind_ok_inv run
        cases Library.ok_inj width
        obtain ⟨host, wide, run⟩ := Library.bind_ok_inv run
        obtain ⟨⟨opened, last⟩, open_, run⟩ := Library.bind_ok_inv run
        have port_ : tcpConnectPort i.cx endpoint drawn = ok (context, port) := by
          cases drawn <;> exact draw
        cases opened with
        | Ok nm =>
          obtain ⟨_, listen, run⟩ := Library.bind_ok_inv run
          cases Library.ok_inj listen
          obtain ⟨_, finished, run⟩ := Library.bind_ok_inv run
          cases Library.ok_inj run
          exact .asked row read yes chosen port_ aborted wide open_ ⟨rfl, finished⟩
        | Err why =>
          cases why <;>
            (cases Library.ok_inj run; exact .asked row read yes chosen port_ aborted wide open_ ⟨rfl, rfl⟩)
    next no => cases Library.ok_inj run; exact .busy row read (Bool.eq_false_of_not_eq_true no)

/-- `connect` leaves the interface's context, or draws one port from it. -/
theorem tcpSockets_connect_context {h : sockets.TcpHandle} {i i' : ifaceOn! lm im} {remote : addresses.Endpoint}
    {endpoint : sockets.ListenEndpoint} {answer}
    (run : sockets.tcp_calls.TcpSockets.connect tcp lm.mem im.mem s h i remote endpoint = ok (answer, b, i')) :
    i'.cx = i.cx ∨ ∃ port, iface.context.Context.draw_port i.cx = ok (port, i'.cx) := by
  cases tcpSockets_connect_ran run with
  | stale | busy | ends => exact .inl rfl
  | asked _ _ _ _ port_ => exact (tcpConnectPort_ran port_).imp (·.2.2) fun drew => ⟨_, drew.2⟩

/-- A drawn port is all that `connect` changes in the interface. -/
theorem tcpSockets_connect_frame {h : sockets.TcpHandle} {i i' : ifaceOn! lm im} {remote : addresses.Endpoint}
    {endpoint : sockets.ListenEndpoint} {answer}
    (run : sockets.tcp_calls.TcpSockets.connect tcp lm.mem im.mem s h i remote endpoint = ok (answer, b, i')) :
    i' = { i with cx := { i.cx with ports := i'.cx.ports } } := by
  have ports : i'.cx = { i.cx with ports := i'.cx.ports } := by
    rcases tcpSockets_connect_context run with same | ⟨_, drew⟩
    · rw [same]
    · exact draw_port_moves_ports drew
  rw [← ports]
  cases tcpSockets_connect_ran run <;> rfl

end StackEffect
