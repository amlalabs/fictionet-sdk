import StackProofs.Top.Accept.QuietSettings
import StackProofs.Top.Accept.UdpNoTcp
import StackProofs.Top.Glue.PollNetTraceHandsUp
import StackProofs.Top.Glue.PollReturnsTcpTable

/-! # Behind new memory of a place on record

It came with a settlement that was done, in a call on the TCP table or while each layer handed up what it owed, and the
place is one of the table (`PublicCall.Saw.fitted`).

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll
open TcpLayerTopInv (SlotSome)

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
  {seen : List (PublicObservation p)}

theorem _root_.StackGlue.Poll.PublicCall.Saw.fitted (saw : call.Saw m next seen) (reached : PublicReached p before m)
    (follows : m.Follows seen next) (there : PublicReached p after next)
    (seated : TcpSeated p.tcp after.sockets.tcp) {e : TcpLayerTopJoin.TcpSettleEv}
    (member : e ∈ PublicObservation.tcpSteps seen) {slot : Nat} {memory : TcpProtoSpec.HostCalls.RowPlaces}
    (fitted : e.fitted slot = some memory) :
    ∃ at_ : Usize, at_.val = slot ∧
      (∃ row, SlotSome p.tcp.fictionet_layer_tcpmemoryMemoryInst after.sockets.tcp.host at_ row) ∧
      ((∃ calls, call.TcpCallsOf calls ∧ (.inr (.inl (at_, some memory)), .inr (.inl true)) ∈ calls) ∨
        call.handsUp = true ∧ BringsMemory (PublicObservation.tcps seen) at_ memory) := by
  have silent (none_ : PublicObservation.tcpSteps seen = []) : False := List.not_mem_nil (none_ ▸ member)
  cases up : call.handsUp with
  | true =>
    have rel := there.tcp.1
    rw [follows.base, follows.tcpLog, follows.tcpEvents] at rel
    obtain ⟨at_, is, asked⟩ := TcpTop.fitted_asked reached.tcp.1 rel member fitted
    obtain ⟨es, _, read, -⟩ := p.storage.tcpEntries before.sockets.tcp.entries
    obtain ⟨now, readNow, -, brings, length⟩ := (saw.handed_up up).1.tcpReports es read
    obtain ⟨-, -, _, here, -⟩ := brings at_ memory asked
    have inside := Nat.lt_of_lt_of_eq (List.getElem?_eq_some_iff.mp here).1 length.symm
    exact ⟨at_, is, seated.row now readNow at_ _ ((slice_getElem?_eq_val _ _).trans (List.getElem?_eq_getElem inside)),
      .inr ⟨rfl, asked⟩⟩
  | false =>
    have whole := saw
    cases saw with
    | tcp _ calls named steps _ _ onRecord _ grown ran =>
      rw [tcpRanSeen_tcpSteps] at member
      obtain ⟨at_, is, done⟩ := onRecord.fitted e member slot memory fitted
      obtain ⟨_, _, rel⟩ := reached.tcpLive.grown grown
      exact ⟨at_, is, ran.1.settled_row rel done, .inl ⟨calls, named, done⟩⟩
    | nothing | receiveLimit => exact (silent rfl).elim
    | poll _ polls => exact nomatch up.symm.trans (PublicCall.handsUp_of_poll polls)
    | taken => cases up
    | udp _ _ _ named | made _ _ _ _ named =>
      exact (silent (whole.udp_noTcp (by cases call <;> first | rfl | exact (named : False).elim)).1).elim
    | setting _ _ _ _ named => exact (silent named.quiet.tcpSteps).elim

end StackAccept
