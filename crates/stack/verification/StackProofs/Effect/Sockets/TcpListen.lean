import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_listen
import Library

/-! # `TcpSockets::listen`, where it is taken

A listen that answers `Ok` made one passive OPEN the host named, and gave the entry that name. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp

set_option autoImplicit false

namespace StackEffect

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

/-- The host named a passive OPEN of `slot` on `port`, asked on the table `asked`, and `after` is that table with
the host it left. -/
def TcpOpenedPassive (tcp : sockets.TcpMemory TM TE B G C O) (slot : Usize) (port : U16) («name» : TcpName)
    (after : TcpSocks) : Prop :=
  ∃ (asked : TcpSocks) (bound : TcpBound) (host : _), after = { asked with host } ∧
    fictionet_layer_tcp.Tcp.host_call tcp.fictionet_layer_tcpmemoryMemoryInst asked.host asked.now
      (.OpenPassive slot port bound) = ok (.Named «name», host)

private theorem open_refused_named {a b : TcpSocks} {slot : Usize} {port : U16} {bound error} {«name» : TcpName}
    (run : sockets.tcp_calls.TcpSockets.open_refused tcp a (.OpenPassive slot port bound) error = ok (.Ok «name», b)) :
    TcpOpenedPassive tcp slot port «name» b := by
  unfold sockets.tcp_calls.TcpSockets.open_refused at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨⟨more, mid⟩, _, run⟩ := Library.bind_ok_inv run
    cases more with
    | true =>
      obtain ⟨⟨said, host⟩, called, run⟩ := Library.bind_ok_inv run
      cases said <;> cases Library.ok_inj run
      exact ⟨mid, bound, host, rfl, called⟩
    | false => cases Library.ok_inj run
  · cases Library.ok_inj run

private theorem open_passive_named {a b : TcpSocks} {slot : Usize} {port : U16} {bound} {«name» : TcpName}
    (run : sockets.tcp_calls.TcpSockets.open_passive tcp a slot port bound = ok (.Ok «name», b)) :
    TcpOpenedPassive tcp slot port «name» b := by
  unfold sockets.tcp_calls.TcpSockets.open_passive at run
  obtain ⟨⟨said, host⟩, called, run⟩ := Library.bind_ok_inv run
  cases said with
  | Named _ => cases Library.ok_inj run; exact ⟨a, bound, host, rfl, called⟩
  | Refused _ => exact open_refused_named run
  | _ => cases Library.ok_inj run

theorem tcp_listen_taken {a b : TcpSocks} {handle : sockets.TcpHandle} {endpoint : sockets.ListenEndpoint}
    (run : sockets.tcp_calls.TcpSockets.listen tcp a handle endpoint = ok (.Ok (), b)) :
    endpoint.port ≠ 0#u16 ∧ ∃ slot «name» mid, sockets.tcp.TcpSockets.row_of tcp a handle = ok (.Ok slot) ∧
      TcpOpenedPassive tcp slot endpoint.port «name» mid ∧
      sockets.tcp.TcpSockets.finish_open tcp mid slot «name» endpoint = ok b := by
  unfold sockets.tcp_calls.TcpSockets.listen at run
  obtain ⟨found, lookup, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ => cases Library.ok_inj run
  | Ok slot =>
    dsimp only at run
    split at run
    · cases Library.ok_inj run
    · rename_i nonzero
      refine ⟨nonzero, slot, ?_⟩
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨said, mid⟩, opened, run⟩ := Library.bind_ok_inv run
      cases said with
      | Ok «name» =>
        obtain ⟨_, finish, run⟩ := Library.bind_ok_inv run
        cases Library.ok_inj run
        exact ⟨«name», mid, lookup, open_passive_named opened, finish⟩
      | Err _ =>
        obtain ⟨⟨said, last⟩, again, run⟩ := Library.bind_ok_inv run
        cases said with
        | Err _ =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at run
        | Ok «name» =>
          simp [core.result.Result.Insts.CoreOpsTry.branch] at run
          obtain ⟨_, finish, run⟩ := Library.bind_ok_inv run
          cases Library.ok_inj run
          refine ⟨«name», last, lookup, ?_, finish⟩
          unfold sockets.tcp_calls.TcpSockets.listen_after_time_wait at again
          obtain ⟨_, _, again⟩ := Library.bind_ok_inv again
          obtain ⟨_, _, again⟩ := Library.bind_ok_inv again
          split at again
          · obtain ⟨_, _, again⟩ := Library.bind_ok_inv again
            obtain ⟨⟨said, _⟩, opened, again⟩ := Library.bind_ok_inv again
            cases said <;> cases Library.ok_inj again
            exact open_passive_named opened
          · cases Library.ok_inj again

#print axioms tcp_listen_taken

end StackEffect
