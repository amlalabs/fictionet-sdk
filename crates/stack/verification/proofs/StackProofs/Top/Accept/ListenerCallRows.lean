import StackProofs.Top.Accept.ListenerAfter
import StackProofs.Top.Accept.TcpHandleRow
import StackProofs.Top.Glue.PollTcpRowSame
import StackProofs.Top.Glue.PollTcpSetsNamed

/-! # The row that a call on one socket of a listener is on

`socketOf` is the socket of the call. `listenerCall_same`: a row in use that is not its row stays as it was.
`listenerCall_sets`: a SET of the call is on its row, and the call is one that sets options (`setsOn`).
`listenerCall_step`: the call is a step of a listener, or was refused for its handle and changed nothing. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- The socket that a call is on. A new one is on none that the program has. -/
def socketOf : ProgramCall → Option sockets.TcpHandle
  | .tcpOptions h .. | .tcpListen h .. | .tcpRelease h _ | .tcpRemove h _ => some h
  | _ => none

/-- The socket that a call sets options of. -/
def setsOn : ProgramCall → Option sockets.TcpHandle
  | .tcpOptions h .. | .tcpListen h .. => some h
  | _ => none

theorem socketOf_of_setsOn {call : ProgramCall} {h : sockets.TcpHandle} (sets : setsOn call = some h) :
    socketOf call = some h := by
  cases call <;> first | exact sets | cases sets

variable {p : PublicProfile} {before after : p.State} {call : PublicCall p before after} {slot : Usize}

theorem listenerCall_step (one : ofListener (shownBy call) = true) : after.sockets = before.sockets ∨
    ListenerStep p.tcp p.udp (·.tag ≠ 0#u64) before.sockets after.sockets := by
  cases call <;> try cases one
  case addTcp ran => exact .inr (.add ran)
  case setTcpOptions names _ _ _ ran => exact .inr (.setOptions names (StackEffect.tcp_view_set_options p.tcp ▸ ran))
  case listen names _ _ _ ran => exact .inr (.listen names (StackEffect.tcp_view_listen p.tcp ▸ ran))
  case releaseTcp names answer _ ran =>
    rcases id (StackEffect.socketSet_release_tcp_iff.mp ran) with ⟨-, -, same⟩ | ⟨_, _, _, _, rfl, -⟩
    · exact .inl same
    · exact .inr (.release names ran)
  case removeTcp names answer _ ran =>
    rcases id (StackEffect.socketSet_remove_tcp_iff.mp ran) with ⟨-, -, same⟩ | ⟨_, _, _, _, rfl, -⟩
    · exact .inl same
    · exact .inr (.remove names ran)

theorem listenerCall_same (one : ofListener (shownBy call) = true) (sized : StackEffect.TcpTableSized p.tcp before.sockets.tcp)
    (used : TcpEntryInUse p.tcp before.sockets.tcp slot) (other : ∀ h at_, socketOf (shownBy call) = some h →
      sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp h = ok (.Ok at_) → slot ≠ at_) :
    TcpRowSame p.tcp slot before.sockets.tcp after.sockets.tcp := by
  have laws := p.storage.tcpLayer
  have steps {at_} (ne : slot ≠ at_) := tcpRowSame_steps laws p.storage.tcpMemory p.storage.tcpEntries ne
  cases call <;> try cases one
  case addTcp ran => exact socketSet_add_tcp_same laws p.storage.tcpMemory p.storage.tcpEntries sized used ran
  case setTcpOptions ran =>
    rw [StackEffect.tcp_view_set_options] at ran
    exact tcpSockets_set_options_keeps (.refl laws _) (fun at_ row => steps (other _ at_ rfl row)) ran
  case listen ran =>
    rw [StackEffect.tcp_view_listen] at ran
    exact tcpSockets_listen_keeps (.refl laws _) (fun at_ row => steps (other _ at_ rfl row)) laws ran
  case releaseTcp ran =>
    rcases StackEffect.socketSet_release_tcp_iff.mp ran with ⟨_, _, rfl⟩ | ⟨at_, _, row, released, _, rfl⟩
    · exact .refl laws _
    · exact (steps (other _ at_ rfl row)).release released
  case removeTcp ran =>
    rcases StackEffect.socketSet_remove_tcp_iff.mp ran with ⟨_, _, rfl⟩ | ⟨at_, _, row, removed, _, rfl⟩
    · exact .refl laws _
    · exact (steps (other _ at_ rfl row)).remove removed

theorem listenerCall_sets {calls : List (TcpSettleCall × TcpSettleAnswer)} (one : ofListener (shownBy call) = true)
    (has : call.TcpCallsOf calls) {c} (here : c ∈ calls) {nm setting data} (set : c.1 = .inl (.Set nm setting, data)) :
    ∃ h, h.tag ≠ 0#u64 ∧ setsOn (shownBy call) = some h ∧
      sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp h = ok (.Ok nm.row) := by
  have entries := p.storage.tcpEntries
  obtain ⟨_, _, read, -⟩ := entries before.sockets.tcp.entries
  cases call <;> try cases one
  case addTcp ran =>
    exact (tcpAddCalls_set_nothing entries p.storage.tcpLayer p.storage.tcpMemory ran _ has c here _ _ _ set).elim
  case setTcpOptions h names _ answer _ ran =>
    rw [StackEffect.tcp_view_set_options] at ran
    refine ⟨h, names, rfl, ?_⟩
    cases answer with
    | Err _ => cases Library.ok_inj ((tcpSetOptionsCalls_refused entries ran).symm.trans has); cases here
    | Ok _ =>
      obtain ⟨-, -, -, -, -, slot, _, _, row, -, -, -, -, -, -, -, -, -, -, -, -, sets⟩ :=
        public_tcp_set_options_ok_entries entries ran has read
      obtain ⟨_, e, held, _, there, _⟩ := tcpSockets_row_of_ok_iff.1 row
      cases Library.ok_inj (held.symm.trans read)
      have sets := sets e there
      cases opened : e.opened with
      | none => rw [opened] at sets; cases sets.1; cases here
      | some _ => rw [opened] at sets; obtain ⟨_, _, rfl⟩ := sets.2 c here; cases set; exact row
  case listen h names _ answer _ ran =>
    rw [StackEffect.tcp_view_listen] at ran
    refine ⟨h, names, rfl, ?_⟩
    cases answer with
    | Err _ => exact (tcpListenCalls_refused_set_nothing entries ran _ has c here _ _ _ set).elim
    | Ok _ =>
      obtain ⟨-, -, -, -, _, _, _, _, _, _, row, rfl, -, -, -, -, -, -, rfl, before, sets, -⟩ :=
        public_tcp_listen_ok_entries entries ran has read
      rcases List.mem_append.mp here with early | late
      · rcases List.mem_append.mp early with early | is
        · rcases before c early with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases set
        · cases List.mem_singleton.mp is; cases set
      · obtain ⟨_, _, rfl⟩ := sets c late; cases set; exact row
  case releaseTcp =>
    exact ((tcpReleaseTcpCalls_plain entries).sets_nothing _ has c here _ _ _ set).elim
  case removeTcp => exact ((tcpRemoveTcpCalls_plain entries).sets_nothing _ has c here _ _ _ set).elim

end StackAccept
