import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_listen
import Library
import StackProofs.Effect.Sockets.TcpMarkInput

/-! The steps of an open of `TcpSockets`, and a `listen` that is taken, the one place the host calls of an open
read them. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpBound TcpError TcpHostAnswer TcpHostCall TcpName)

set_option autoImplicit false

namespace StackEffect

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {s b : sockets.tcp.TcpSockets TM TE B G C O} {i : Usize}

local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst

/-- The entry of a socket that opened a connection. -/
def entryOpened (generation : U64) (listen : sockets.ListenEndpoint) (e : sockets.TcpEntry) : sockets.TcpEntry :=
  { e with opened := some generation, listen, icmp := none, abandoned := 0#u64, room := 0#usize, shown := 0#usize }

theorem tcpSockets_finish_open_ran {nm : TcpName} {listen : sockets.ListenEndpoint}
    (run : sockets.tcp.TcpSockets.finish_open tcp s i nm listen = ok b) :
    ∃ settings es back, sockets.tcp.TcpSockets.settings_at tcp s i = ok settings ∧
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut s.entries = ok (es, back) ∧
      sockets.tcp.TcpSockets.give_changed tcp
        { s with
          entries := back (es.set_opt i (es[i]?.map (entryOpened nm.generation listen))), called := true,
          due_at := 0#u64, input := true, touched := true } nm sockets.tcp.Settings.OPENED settings = ok b := by
  unfold sockets.tcp.TcpSockets.finish_open at run
  obtain ⟨settings, held, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨es, back⟩, lent, run⟩ := Library.bind_ok_inv run
  refine ⟨settings, es, back, held, lent, ?_⟩
  simp only [uncurry_apply_pair, core.slice.Slice.get_mut, Std.bind_ok, tcpSockets_mark_input_eq] at run
  cases here : es[i]? <;> (rw [here] at run; simp only [Std.bind_ok, uncurry_apply_pair] at run; exact run)

theorem tcpSockets_abort_before_open_ran (run : sockets.tcp_calls.TcpSockets.abort_before_open tcp s i = ok b) :
    ∃ aborted host, fictionet_layer_tcp.stream.Tcp.abort_at TcpMem s.host s.now i = ok (aborted, host) ∧
      b = if aborted.getD false then { s with host, due_at := 0#u64, input := true, touched := true }
        else { s with host } := by
  unfold sockets.tcp_calls.TcpSockets.abort_before_open at run
  obtain ⟨⟨aborted, host⟩, abort, run⟩ := Library.bind_ok_inv run
  refine ⟨aborted, host, abort, ?_⟩
  rcases aborted with _ | _ | _ <;>
    simp only [uncurry_apply_pair, Std.bind_ok, tcpSockets_mark_input_eq, Bool.false_eq_true, ↓reduceIte] at run <;>
    exact (Library.ok_inj run).symm

/-- What an open answers for what the layer said. -/
def openAnswer : TcpHostAnswer → core.result.Result TcpName TcpError
  | .Named nm => .Ok nm
  | .Refused e => .Err e
  | _ => .Err .InsufficientResources

/-- An open the layer has no room for takes the reports, and is asked again where there was one. -/
theorem tcpSockets_open_refused_ran {call : TcpHostCall} {error : TcpError} {answer}
    (run : sockets.tcp_calls.TcpSockets.open_refused tcp s call error = ok (answer, b)) :
    (error ≠ .InsufficientResources ∧ answer = .Err error ∧ b = s) ∨
      error = .InsufficientResources ∧ ∃ more mid, sockets.tcp.TcpSockets.pull_reports tcp s s.now = ok (more, mid) ∧
        ((more = false ∧ answer = .Err error ∧ b = mid) ∨
          more = true ∧ ∃ said host, fictionet_layer_tcp.Tcp.host_call TcpMem mid.host mid.now call = ok (said, host) ∧
            answer = openAnswer said ∧ b = { mid with host }) := by
  unfold sockets.tcp_calls.TcpSockets.open_refused at run
  cases error with
  | InsufficientResources =>
    simp only [Std.bind_ok, ↓reduceIte] at run
    obtain ⟨⟨more, mid⟩, pulled, run⟩ := Library.bind_ok_inv run
    refine .inr ⟨rfl, more, mid, pulled, ?_⟩
    cases more with
    | false => cases Library.ok_inj run; exact .inl ⟨rfl, rfl, rfl⟩
    | true =>
      obtain ⟨⟨said, host⟩, called, run⟩ := Library.bind_ok_inv run
      refine .inr ⟨rfl, said, host, called, ?_⟩
      cases said <;> (cases Library.ok_inj run; exact ⟨rfl, rfl⟩)
  | _ =>
    simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at run
    cases Library.ok_inj run
    exact .inl ⟨nofun, rfl, rfl⟩

variable (tcp) in
/-- An open that asks the layer `call`: its answer is taken as it is, or, when the layer refused it, `open_refused`
goes on. -/
def OpenAsked (s : sockets.tcp.TcpSockets TM TE B G C O) (call : TcpHostCall)
    (answer : core.result.Result TcpName TcpError) (b : sockets.tcp.TcpSockets TM TE B G C O) : Prop :=
  ∃ said host, fictionet_layer_tcp.Tcp.host_call TcpMem s.host s.now call = ok (said, host) ∧
    ((∃ e, said = .Refused e ∧
        sockets.tcp_calls.TcpSockets.open_refused tcp { s with host } call e = ok (answer, b)) ∨
      (∀ e, said ≠ .Refused e) ∧ answer = openAnswer said ∧ b = { s with host })

theorem tcpSockets_open_passive_ran {port : U16} {bound : TcpBound} {answer}
    (run : sockets.tcp_calls.TcpSockets.open_passive tcp s i port bound = ok (answer, b)) :
    OpenAsked tcp s (.OpenPassive i port bound) answer b := by
  unfold sockets.tcp_calls.TcpSockets.open_passive at run
  obtain ⟨⟨said, host⟩, called, run⟩ := Library.bind_ok_inv run
  refine ⟨said, host, called, ?_⟩
  cases said with
  | Refused e => exact .inl ⟨e, rfl, run⟩
  | _ => cases Library.ok_inj run; exact .inr ⟨nofun, rfl, rfl⟩

/-- Only a row in TIME-WAIT is aborted and opened again. -/
theorem tcpSockets_listen_after_time_wait_ran {port : U16} {bound : TcpBound} {answer}
    (run : sockets.tcp_calls.TcpSockets.listen_after_time_wait tcp s i port bound = ok (answer, b)) :
    ∃ state, fictionet_layer_tcp.stream.Tcp.row_state TcpMem s.host i = ok state ∧
      ((state ≠ some .TimeWait ∧ answer = .Err .InvalidState ∧ b = s) ∨
        state = some .TimeWait ∧ ∃ mid opened, sockets.tcp_calls.TcpSockets.abort_before_open tcp s i = ok mid ∧
          sockets.tcp_calls.TcpSockets.open_passive tcp mid i port bound = ok (opened, b) ∧
          answer = match opened with | .Ok nm => .Ok nm | .Err _ => .Err .InvalidState) := by
  unfold sockets.tcp_calls.TcpSockets.listen_after_time_wait at run
  obtain ⟨state, state_, run⟩ := Library.bind_ok_inv run
  refine ⟨state, state_, ?_⟩
  by_cases waits : state = some .TimeWait
  · subst waits
    simp only [Std.bind_ok, ↓reduceIte] at run
    obtain ⟨mid, aborted, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨opened, _⟩, open_, run⟩ := Library.bind_ok_inv run
    cases opened <;> (cases Library.ok_inj run; exact .inr ⟨rfl, mid, _, aborted, open_, rfl⟩)
  · obtain ⟨waits_, flag, run⟩ := Library.bind_ok_inv run
    have no : waits_ = false := by
      rcases state with _ | state
      · exact (Library.ok_inj flag).symm
      · cases state <;> first | exact absurd rfl waits | exact (Library.ok_inj flag).symm
    subst no
    cases Library.ok_inj run
    exact .inl ⟨waits, rfl, rfl⟩

/-- A `listen`, whatever it answers: it changes nothing, or opened the row, at once or after TIME-WAIT, and wrote its
entry where the layer took the open. -/
theorem tcpSockets_listen_ran {handle : sockets.TcpHandle} {endpoint : sockets.ListenEndpoint} {answer}
    (run : sockets.tcp_calls.TcpSockets.listen tcp s handle endpoint = ok (answer, b)) :
    ((∃ e, answer = .Err e) ∧ b = s) ∨
      ∃ slot bound opened one, sockets.tcp.TcpSockets.row_of tcp s handle = ok (.Ok slot) ∧ endpoint.port ≠ 0#u16 ∧
        sockets.tcp.bound_of endpoint.address = ok bound ∧
        sockets.tcp_calls.TcpSockets.open_passive tcp s slot endpoint.port bound = ok (opened, one) ∧
        ((∃ nm, opened = .Ok nm ∧ sockets.tcp.TcpSockets.finish_open tcp one slot nm endpoint = ok b) ∨
          ∃ e again two, opened = .Err e ∧
            sockets.tcp_calls.TcpSockets.listen_after_time_wait tcp one slot endpoint.port bound = ok (again, two) ∧
            (((∃ e, answer = .Err e) ∧ b = two) ∨
              ∃ nm, again = .Ok nm ∧ sockets.tcp.TcpSockets.finish_open tcp two slot nm endpoint = ok b)) := by
  unfold sockets.tcp_calls.TcpSockets.listen at run
  obtain ⟨found, row, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ => cases Library.ok_inj run; exact .inl ⟨⟨_, rfl⟩, rfl⟩
  | Ok slot =>
    dsimp only at run
    split at run
    · cases Library.ok_inj run; exact .inl ⟨⟨_, rfl⟩, rfl⟩
    next port =>
      obtain ⟨bound, bound_, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨opened, one⟩, open_, run⟩ := Library.bind_ok_inv run
      refine .inr ⟨slot, bound, opened, one, row, port, bound_, open_, ?_⟩
      cases opened with
      | Ok nm =>
        obtain ⟨_, finished, run⟩ := Library.bind_ok_inv run
        cases Library.ok_inj run
        exact .inl ⟨nm, rfl, finished⟩
      | Err e =>
        obtain ⟨⟨again, two⟩, waited, run⟩ := Library.bind_ok_inv run
        refine .inr ⟨e, again, two, rfl, waited, ?_⟩
        cases again with
        | Err _ =>
          simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at run
          obtain ⟨_, said, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, _, said⟩ := Library.bind_ok_inv said
          cases Library.ok_inj said
          cases Library.ok_inj run
          exact .inl ⟨⟨_, rfl⟩, rfl⟩
        | Ok nm =>
          simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at run
          obtain ⟨_, finished, run⟩ := Library.bind_ok_inv run
          cases Library.ok_inj run
          exact .inr ⟨nm, rfl, finished⟩

/-- A `listen` that is taken opened the row, at once or after TIME-WAIT, and wrote its entry. -/
theorem tcpSockets_listen_taken {handle : sockets.TcpHandle} {endpoint : sockets.ListenEndpoint}
    (run : sockets.tcp_calls.TcpSockets.listen tcp s handle endpoint = ok (.Ok (), b)) :
    ∃ slot bound opened one, sockets.tcp.TcpSockets.row_of tcp s handle = ok (.Ok slot) ∧ endpoint.port ≠ 0#u16 ∧
      sockets.tcp.bound_of endpoint.address = ok bound ∧
      sockets.tcp_calls.TcpSockets.open_passive tcp s slot endpoint.port bound = ok (opened, one) ∧
      ((∃ nm, opened = .Ok nm ∧ sockets.tcp.TcpSockets.finish_open tcp one slot nm endpoint = ok b) ∨
        ∃ e nm two, opened = .Err e ∧
          sockets.tcp_calls.TcpSockets.listen_after_time_wait tcp one slot endpoint.port bound = ok (.Ok nm, two) ∧
          sockets.tcp.TcpSockets.finish_open tcp two slot nm endpoint = ok b) := by
  rcases tcpSockets_listen_ran run with ⟨⟨_, no⟩, -⟩ | ⟨slot, bound, opened, one, row, port, bound_, open_, ends⟩
  · cases no
  · refine ⟨slot, bound, opened, one, row, port, bound_, open_, ends.imp_right ?_⟩
    rintro ⟨e, _, two, refused, waited, ⟨⟨_, no⟩, -⟩ | ⟨nm, rfl, finished⟩⟩
    · cases no
    · exact ⟨e, nm, two, refused, waited, finished⟩

end StackEffect
