import StackProofs.Acceptance.Tells
import StackProofs.Effect.Sockets.TcpGiveUp
import StackProofs.Top.Glue.PollNetTraceTcpCalls
import StackProofs.Top.Glue.PollTcpFreshMemory

/-! # Which public calls bring a row memory

A call that makes a TCP socket brings the memory of its size, and one that gives a socket up memory without a place, which
gives back what the row had (`PublicCall.TcpCallsOf.came`). Both only where a row takes its memory at an open. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackAccept (shownBy tcpBuffersAsked)
open StackEffect.StorageSliceVec (memoryPlaces)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)
open TcpProtoSpec.HostCalls (RowPlaces)

set_option autoImplicit false

namespace StackGlue.Poll

/-- The new TCP socket of a call on one socket. -/
def _root_.StackAccept.ProgramCall.newTcp : StackAccept.ProgramCall → Option sockets.TcpHandle
  | .tcpAdd _ (.Ok h) => some h
  | _ => none

/-- The TCP socket that such a call gave up. -/
def _root_.StackAccept.ProgramCall.goneTcp : StackAccept.ProgramCall → Option sockets.TcpHandle
  | .tcpRemove h (.Ok _) | .tcpRelease h (.Ok _) => some h
  | _ => none

variable {p : PublicProfile} {before after : p.State} {call : PublicCall p before after}
  {calls : List (TcpSettleCall × TcpSettleAnswer)} {at_ : Usize} {memory : RowPlaces}

/-- The new socket of a call has memory of the size that the call asks for, and else the call brings none. -/
private theorem PublicCall.TcpCallsOf.fresh_memory (has : call.TcpCallsOf calls)
    (sized : StackEffect.TcpTableSized p.tcp before.sockets.tcp) (gone : (shownBy call).goneTcp = none) :
    FreshMemory p.tcp (tcpBuffersAsked (shownBy call)) calls (shownBy call).newTcp := by
  have entries := p.storage.tcpEntries
  cases call with
  | addTcp _ answer _ ran =>
    refine add_tcp_fresh_memory entries p.storage.tcpLayer p.storage.tcpMemory sized ran has fun h => ?_
    cases answer <;> simp [shownBy, StackAccept.ProgramCall.newTcp]
  | setTcpOptions _ _ _ _ _ ran => exact (tcp_set_options_bring_none entries (StackEffect.tcp_view_set_options p.tcp ▸ ran) has).unasked
  | listen _ _ _ _ _ ran => exact (tcp_listen_bring_none entries (StackEffect.tcp_view_listen p.tcp ▸ ran) has).unasked
  | connect _ _ _ _ _ _ _ ran => exact (tcp_connect_bring_none entries (StackEffect.tcp_view_connect p.tcp ▸ ran) has).unasked
  | tcpSendRoom => cases has; exact BringNone.unasked (List.forall_mem_nil _)
  | tcpConsume => exact (tcpConsumeCalls_plain.bring_none has).unasked
  | abortTcp => exact (tcpAbortCalls_plain.bring_none has).unasked
  | closeTcp => exact (tcpCloseCalls_plain.bring_none has).unasked
  | tcpRecvSlice => exact (tcpRecvSliceCalls_plain.bring_none has).unasked
  | tcpSendSlice => exact (tcpSendSliceCalls_plain.bring_none has).unasked
  | tcpSendWritten => exact (tcpSendWrittenCalls_plain.bring_none has).unasked
  | removeTcp _ _ answer _ ran =>
    cases answer with
    | Ok _ => cases gone
    | Err _ =>
      obtain ⟨row, -⟩ := (StackEffect.socketSet_remove_tcp_iff.mp ran).resolve_right fun ⟨_, _, _, _, is, _⟩ => nomatch is
      refine BringNone.unasked fun c member at_ memory is => ?_
      have := tcpRemoveTcpCalls_plain entries calls has c member
      rw [is] at this
      cases Library.ok_inj (row.symm.trans this.1.2)
  | releaseTcp _ _ answer _ ran =>
    cases answer with
    | Ok _ => cases gone
    | Err _ =>
      obtain ⟨row, -⟩ := (StackEffect.socketSet_release_tcp_iff.mp ran).resolve_right fun ⟨_, _, _, _, is, _⟩ => nomatch is
      refine BringNone.unasked fun c member at_ memory is => ?_
      have := tcpReleaseTcpCalls_plain entries calls has c member
      rw [is] at this
      cases Library.ok_inj (row.symm.trans this.1.2)
  | _ => exact has.elim

theorem PublicCall.TcpCallsOf.came (has : call.TcpCallsOf calls)
    (sized : StackEffect.TcpTableSized p.tcp before.sockets.tcp) (came : MemoryCame calls at_ memory) :
    p.tcp.AT_OPEN = ok true ∧
      ((∃ h, (shownBy call).goneTcp = some h ∧ at_ = UScalar.cast .Usize h.row ∧ ¬ memory.HasMemory) ∨
        ∃ h buffers places, (shownBy call).newTcp = some h ∧ at_ = UScalar.cast .Usize h.row ∧
          tcpBuffersAsked (shownBy call) = some buffers ∧ sockets.layout.TcpPlaces.at_open buffers = ok places ∧ memory = memoryPlaces places) := by
  cases gone : (shownBy call).goneTcp with
  | none => exact ((has.fresh_memory sized gone).forFresh at_ memory came).imp_right .inr
  | some h =>
    have back {run} (plain : PlainCalls (fun at_ => p.tcp.AT_OPEN = ok true ∧
        sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp h = ok (.Ok at_)) run) (named : run = ok calls) :
        p.tcp.AT_OPEN = ok true ∧ at_ = UScalar.cast .Usize h.row ∧ ¬ memory.HasMemory := by
      obtain ⟨⟨gives, row⟩, none_⟩ := plain.came named came
      obtain ⟨_, _, _, is, -⟩ := tcpSockets_row_of_ok_iff.1 row
      exact ⟨gives, is, none_⟩
    cases call <;> try cases gone
    case removeTcp answer _ _ =>
      cases answer <;> cases gone
      exact (back (tcpRemoveTcpCalls_plain p.storage.tcpEntries) has).imp_right fun is => .inl ⟨_, rfl, is⟩
    case releaseTcp answer _ _ =>
      cases answer <;> cases gone
      exact (back (tcpReleaseTcpCalls_plain p.storage.tcpEntries) has).imp_right fun is => .inl ⟨_, rfl, is⟩

/-- The new socket has memory that came with the call, where a row takes it at an open. -/
theorem PublicCall.TcpCallsOf.brings (has : call.TcpCallsOf calls)
    (sized : StackEffect.TcpTableSized p.tcp before.sockets.tcp) (gives : p.tcp.AT_OPEN = ok true) {h : sockets.TcpHandle}
    (fresh : (shownBy call).newTcp = some h) : ∃ memory, MemoryCame calls (UScalar.cast .Usize h.row) memory :=
  (has.fresh_memory sized (by cases call <;> first | rfl | cases fresh)).brings gives h fresh

end StackGlue.Poll
