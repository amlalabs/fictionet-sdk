import TcpLayer.Inv.TopInv.RowDefs.ClosedRow
import TcpLayer.Effect.User.Receive

/-! # What a RECEIVE answers in CLOSED

`closed_row_answer` reads `Conn::receive_refusal` of a CLOSED row as `rfc/tcp` asks of the
answer (`UserCallsStateOk`, `RefusedOk`): the unread octets first, then "connection
closing" after the peer's FIN, else the reset, refusal or timeout that ended the
connection, else that there is none. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopDataRecv

/-- What the log must say for a RECEIVE in CLOSED answered with `refusal`, or taken. -/
def ClosedAnswerOk (a : Agreed) (tr : List (Entry Msg)) : Option user.CallError → Prop
  | none => heldAfterEnd tr = true ∧ (receivedStream tr).length < rcvdData a (proj tr)
  | some .ConnectionClosing =>
    heldAfterEnd tr = true ∧ (peerFinSeq a (proj tr)).isSome = true ∧ allReceived a tr
  | some .ConnectionDoesNotExist => NothingLeft a tr
  | some e => ∃ e', endError e = some e' ∧ EndReportOk a tr e'

theorem closed_row_answer {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {lwB : PoolProofs.Lawful bR bM} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (closed : row.incarnation.state = .Closed) (current : row.orphaned = false)
    (ok : ClosedRowOk lwB row inc) :
    ClosedAnswerOk inc.agreed (entries inc.log) (TcpEffect.receiveRefusal row) := by
  have refusal : TcpEffect.receiveRefusal row =
      if 0 < row.recv_buffer.len.val then none
      else if row.incarnation.recv.fin then some .ConnectionClosing
      else some (row.incarnation.ended.getD .ConnectionDoesNotExist) := by
    unfold TcpEffect.receiveRefusal TcpEffect.receiveEnd
    rw [closed]
    rfl
  rw [refusal]
  cases hold : heldAfterEnd (entries inc.log) with
  | false =>
    obtain ⟨len, fin, ended⟩ := ok.dropped hold current
    simp [len, fin, ended, ClosedAnswerOk, NothingLeft, hold]
  | true =>
    have keeps := ok.held hold current
    have octets : rcvdData inc.agreed (proj (entries inc.log)) =
      (receivedStream (entries inc.log)).length + row.recv_buffer.len.val := keeps.octets
    have finIff : (peerFinSeq inc.agreed (proj (entries inc.log))).isSome = row.recv.fin := keeps.fin
    by_cases unread : 0 < row.recv_buffer.len.val
    · rw [ite_eq_left unread]
      exact ⟨hold, by omega⟩
    · rw [ite_eq_right unread]
      have all : allReceived inc.agreed (entries inc.log) := by unfold allReceived; omega
      cases fin : row.incarnation.recv.fin with
      | true => exact ⟨hold, finIff.trans fin, all⟩
      | false =>
        have noFin : (peerFinSeq inc.agreed (proj (entries inc.log))).isNone = true := by
          have := finIff.trans fin
          cases h : peerFinSeq inc.agreed (proj (entries inc.log)) <;> simp_all
        have why := keeps.why
        have told := keeps.told
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases ended : row.incarnation.ended with
        | none =>
          rw [ended] at why
          have none' := why fin
          intro _
          refine ⟨all, noFin, ?_⟩
          have e1 := none' .connectionReset rfl
          have e2 := none' .connectionRefused rfl
          have e3 := none' .connectionTimedOut rfl
          unfold Conn.proto at e1 e2 e3
          simp [e1, e2, e3]
        | some e =>
          rw [ended] at why told
          obtain ⟨e', named, is⟩ := why
          have report : EndReportOk inc.agreed (entries inc.log) e' := by
            refine ⟨hold, all, noFin, is, ?_⟩
            rw [List.all_eq_true]
            intro x listed
            split
            · rename_i t d e''
              cases isEnd : e''.isEnd with
              | false => rfl
              | true =>
                have same := told _ _ _ listed isEnd
                simp only [Option.bind_some, named] at same
                cases same
                simp
            · rfl
          cases e <;> cases named <;> exact ⟨_, rfl, report⟩

#print axioms closed_row_answer
end TcpLayerTopDataRecv
