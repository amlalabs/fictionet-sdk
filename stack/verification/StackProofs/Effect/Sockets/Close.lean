import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_drop_room
import Library
import StackProofs.Effect.Sockets.TcpMarkInput
import FictionetInterfaceStreams.Groups.tcp_TcpError
import FictionetLayerTcp.Groups.stream_Tcp_close_at
import FictionetStack.Groups.sockets_InvalidHandle
import FictionetStack.Groups.sockets_TcpHandle
import FictionetStack.Groups.sockets_tcp_CloseError
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_close

/-! # `TcpSockets::close`, the one place proofs read it

`close` gives the TCP layer CLOSE for the socket's row and takes back the
room a `send_room` gave. The layer's answer decides the call's: with no
connection left the call is refused (RFC 9293 section 3.10.4, CLOSED: "error:
connection does not exist"), and nothing is marked for the next poll.

`close_effect` states a run as `CloseRun`. It is the only proof that unfolds
`TcpSockets.close`. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}

local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

/-- The TCP layer's answer to CLOSE says that no connection is left. -/
def NoConnection : Option (core.result.Result Unit fictionet_interface_streams.tcp.TcpError) → Prop
  | none | some (.Err .ConnectionDoesNotExist) => True
  | _ => False

/-- What a run of `close` did. -/
inductive CloseRun (tcp : sockets.TcpMemory TM TE B G C O) (ts : TcpSocks) (h : sockets.TcpHandle) :
    core.result.Result Unit sockets.tcp.CloseError → TcpSocks → Prop
  /-- The handle names no live socket: nothing changes. -/
  | stale (row : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Err ())) :
      CloseRun tcp ts h (.Err .InvalidHandle) ts
  /-- No connection is left: refused. -/
  | gone {at_ : Usize} {dropped : TcpSocks} {res host}
      (row : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok at_))
      (drop : sockets.tcp_calls.TcpSockets.drop_room tcp ts at_ = ok dropped)
      (close : fictionet_layer_tcp.stream.Tcp.close_at tcp.fictionet_layer_tcpmemoryMemoryInst
        dropped.host dropped.now at_ = ok (res, host))
      (left : NoConnection res) :
      CloseRun tcp ts h (.Err .InvalidState) { dropped with host }
  /-- The connection closes, or was closing: the next poll has work. -/
  | taken {at_ : Usize} {dropped : TcpSocks} {res host}
      (row : sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok at_))
      (drop : sockets.tcp_calls.TcpSockets.drop_room tcp ts at_ = ok dropped)
      (close : fictionet_layer_tcp.stream.Tcp.close_at tcp.fictionet_layer_tcpmemoryMemoryInst
        dropped.host dropped.now at_ = ok (res, host))
      (left : ¬ NoConnection res) :
      CloseRun tcp ts h (.Ok ())
        { dropped with host, due_at := 0#u64, input := true, touched := true, called := true }

theorem close_to_run {ts after : TcpSocks} {h : sockets.TcpHandle} {answer}
    (run : sockets.tcp_calls.TcpSockets.close tcp ts h = ok (answer, after)) :
    CloseRun tcp ts h answer after := by
  unfold sockets.tcp_calls.TcpSockets.close at run
  simp only [tcpSockets_mark_input_eq] at run
  obtain ⟨found, row, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact .stale row
  | Ok at_ =>
    obtain ⟨dropped, drop, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨res, host⟩, close, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    rcases res with _ | ⟨_ | error⟩
    · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      exact .gone row drop close trivial
    · rw [Std.bind_ok] at run
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      exact .taken (dropped := dropped) row drop close id
    · cases error
      case ConnectionDoesNotExist =>
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        exact .gone row drop close trivial
      all_goals
        rw [Std.bind_ok] at run
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        exact .taken (dropped := dropped) row drop close id

theorem close_of_run {ts after : TcpSocks} {h : sockets.TcpHandle} {answer}
    (run : CloseRun tcp ts h answer after) :
    sockets.tcp_calls.TcpSockets.close tcp ts h = ok (answer, after) := by
  unfold sockets.tcp_calls.TcpSockets.close
  simp only [tcpSockets_mark_input_eq]
  cases run with
  | stale row => rw [row, Std.bind_ok]
  | @gone _ _ res _ row drop close left =>
    simp only [row, drop, close, Std.bind_ok, uncurry_apply_pair]
    rcases res with _ | ⟨_ | error⟩
    · rfl
    · exact left.elim
    · cases error <;> first | rfl | exact left.elim
  | @taken _ _ res _ row drop close left =>
    simp only [row, drop, close, Std.bind_ok, uncurry_apply_pair]
    rcases res with _ | ⟨_ | error⟩
    · exact (left trivial).elim
    · rfl
    · cases error <;> first | rfl | exact (left trivial).elim

theorem close_effect {ts after : TcpSocks} {h : sockets.TcpHandle} {answer} :
    sockets.tcp_calls.TcpSockets.close tcp ts h = ok (answer, after) ↔ CloseRun tcp ts h answer after :=
  ⟨close_to_run, close_of_run⟩

end StackEffect
