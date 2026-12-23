import LayerTcpAcceptance.CallAnswers
import RfcFormTcpUniqAnswers

/-! # The same answer from two logs of one connection

`NamedAnswer` reads of a log what `Uniq.SaysSame` names, the octets of its SENDs and RECEIVEs, and whether
it has a CLOSE. Two logs that agree on these give a call the same answer. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open fictionet_interface_streams.tcp (TcpHostAnswer TcpHostCall)

set_option autoImplicit false

namespace TcpLayerAcceptance

variable {Message : Type} {a₁ a₂ : Agreed} {tr₁ tr₂ : List (Entry Message)} {answer : TcpHostAnswer}
  {count : Nat}

theorem ready_same (same : Uniq.SaysSame a₁ a₂ (proj tr₁) (proj tr₂))
    (given : receivedStream tr₁ = receivedStream tr₂) : ready a₁ tr₁ = ready a₂ tr₂ := by
  unfold ready
  rw [same.received, given]

/-- The answer to a call on a connection that is not CLOSED. -/
theorem namedAnswer_same {buffer sent : Nat} {over : Nat → Prop} {call : TcpHostCall}
    (same : Uniq.SaysSame a₁ a₂ (proj tr₁) (proj tr₂)) (sends : sendStream tr₁ = sendStream tr₂)
    (given : receivedStream tr₁ = receivedStream tr₂)
    (closes : tr₁.any Entry.closeCall = tr₂.any Entry.closeCall)
    {stands : Stands} (stand : stands ≠ .closed)
    (old : NamedAnswer buffer a₁ tr₁ over stands sent answer call) :
    NamedAnswer buffer a₂ tr₂ over stands sent answer call := by
  have octets := ready_same same given
  have writes : written tr₁ = written tr₂ := by unfold written; rw [sends]
  cases stands with
  | closed => exact absurd rfl stand
  | listens | connected =>
    cases call <;>
      simp only [NamedAnswer, SendAnswer, ReceiveAnswer, CloseAnswer, AbortAnswer, TakenUnlessClosed,
        StatusAnswer] at old ⊢ <;>
      first
        | exact old
        | simpa only [octets, writes, closes, same.acked, same.peerFin, same.timeWait, same.anchor] using old

/-- The errors that say how a connection ended are the three of `CallError.isEnd`. -/
theorem isEnd_of_endsWith {a : Agreed} {p : List Event} {e : CallError} (ends : endsWith a p e = true) :
    e.isEnd = true := by
  cases e <;> first
    | rfl
    | (exfalso
       unfold endsWith at ends
       obtain ⟨pe, -, found⟩ := List.any_eq_true.mp ends
       dsimp only at found
       split at found <;> simp at found)

/-- RECEIVE after the end, where the two logs have the same end. -/
theorem receive_same_ended (same : Uniq.SaysSame a₁ a₂ (proj tr₁) (proj tr₂))
    (given : receivedStream tr₁ = receivedStream tr₂)
    (held₁ : heldAfterEnd tr₁ = true) (held₂ : heldAfterEnd tr₂ = true)
    (told : ∀ t q e, Entry.refused t (.receive q) e ∈ tr₂ → e.isEnd = true →
      Entry.refused t (.receive q) e ∈ tr₁)
    (old : ReceiveAnswer a₁ tr₁ count answer .closed) : ReceiveAnswer a₂ tr₂ count answer .closed := by
  have all : allReceived a₁ tr₁ → allReceived a₂ tr₂ := by
    unfold allReceived; rw [given, same.received]; exact id
  unfold ReceiveAnswer at old ⊢
  rw [ready_same same given, same.peerFin] at old
  by_cases more : 0 < ready a₂ tr₂
  · rw [ite_eq_left more] at old ⊢
    exact old
  rw [ite_eq_right more] at old ⊢
  by_cases fin : (peerFinSeq a₂ (proj tr₂)).isSome = true
  · rw [ite_eq_left fin] at old ⊢
    exact old
  rw [ite_eq_right fin] at old ⊢
  rcases old with ⟨x, why, is, matched, -, every, noFin, ends, others⟩ | ⟨is, nothing⟩
  · refine .inl ⟨x, why, is, matched, held₂, all every, same.peerFin ▸ noFin,
      (same.ends why).symm.trans ends, ?_⟩
    rw [List.all_eq_true] at others ⊢
    intro x member
    cases x with
    | refused t c e =>
      cases c with
      | receive q =>
        cases isEnd : e.isEnd with
        | false => simp [isEnd]
        | true => exact others _ (told t q e member isEnd)
      | _ => rfl
    | _ => rfl
  · refine .inr ⟨is, fun _ => ?_⟩
    obtain ⟨every, noFin, ends⟩ := nothing held₁
    refine ⟨all every, same.peerFin ▸ noFin, ?_⟩
    rw [same.ends, same.ends, same.ends] at ends
    exact ends

/-- RECEIVE after the end, where the other log has no event of the protocol: nothing is left in the first,
so the answer is "connection does not exist", and the other log, which did not end, asks no more
(`NothingLeft` speaks only of a log that ended). -/
theorem receive_nothing_ended (every : allReceived a₁ tr₁)
    (noFin : (peerFinSeq a₁ (proj tr₁)).isNone = true)
    (ends : ∀ e, e.isEnd = true → endsWith a₁ (proj tr₁) e = false) (quiet : proj tr₂ = [])
    (old : ReceiveAnswer a₁ tr₁ count answer .closed) : ReceiveAnswer a₂ tr₂ count answer .closed := by
  have none₁ : ¬ 0 < ready a₁ tr₁ := by
    unfold allReceived at every
    unfold ready
    omega
  have fin₁ : ¬ (peerFinSeq a₁ (proj tr₁)).isSome = true := by
    rw [Option.isNone_iff_eq_none.mp noFin]; exact nofun
  have none₂ : ¬ 0 < ready a₂ tr₂ := by
    unfold ready
    rw [quiet, show rcvdData a₂ [] = 0 from rfl]
    omega
  have fin₂ : ¬ (peerFinSeq a₂ (proj tr₂)).isSome = true := by rw [quiet]; exact nofun
  unfold ReceiveAnswer at old ⊢
  rw [ite_eq_right none₁, ite_eq_right fin₁] at old
  rw [ite_eq_right none₂, ite_eq_right fin₂]
  rcases old with ⟨_, why, -, -, -, -, -, said, -⟩ | ⟨is, -⟩
  · rw [ends why (isEnd_of_endsWith said)] at said
    cases said
  · refine .inr ⟨is, fun held => ?_⟩
    unfold heldAfterEnd at held
    rw [quiet] at held
    cases held

end TcpLayerAcceptance
