import RfcFormTcpUniqAcks
import TcpProtoSpec.Endpoint.ReceiveAfterEnd

/-! # What a call is answered from is the same across `ProtoRel`

Two readings of a host log give a connection the same protocol log up to `ProtoRel`, but may differ
in what they take as agreed. The octets acknowledged each way, the FIN of the peer, TIME-WAIT and its
clock, and how the connection ended do not depend on that (`saysSame_of_protoRel`). -/

open Machines
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpProtoSpec
namespace HostCalls
namespace Uniq

/-! ## One event more -/

theorem sndState_snoc (a : Agreed) (p : List Event) (e : Event) :
    sndState a (p ++ [e]) = sndStep a (sndState a p) (p, e) := by
  unfold sndState
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem ackedStreamOffset_snoc (a : Agreed) (p : List Event) (e : Event) :
    ackedStreamOffset a (p ++ [e]) =
      if (sndState a p).iss.isSome && lt32 (sndState a p).una (sndState a (p ++ [e])).una then
        ackedStreamOffset a p + (((sndState a (p ++ [e])).una - (sndState a p).una).toNat -
          (if !(sndState a p).synAcked && (sndState a (p ++ [e])).synAcked then 1 else 0))
      else ackedStreamOffset a p := by
  rw [sndState_snoc]
  unfold ackedStreamOffset
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The octets one arrival adds, from the receive states around it. -/
def addedOctets (before after : Option ReceiveState) : Event → Nat
  | .received r =>
    match before, after with
    | some b, some c => (c.next - b.next).toNat - (if !b.finDone && c.finDone then 1 else 0)
    | none, some c => (c.next - (r.seg.header.seq + 1)).toNat - (if c.finDone then 1 else 0)
    | _, none => 0
  | _ => 0

theorem rcvdData_snoc (a : Agreed) (p : List Event) (e : Event) :
    rcvdData a (p ++ [e]) =
      rcvdData a p + addedOctets (receiveState a p) (receiveState a (p ++ [e])) e := by
  unfold rcvdData
  rw [withPrefix_snoc, List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  refine Nat.add_left_cancel_iff.mpr ?_
  cases e with
  | received r =>
    dsimp only [addedOctets]
    generalize receiveState a p = before
    generalize receiveState a (p ++ [.received r]) = after
    cases before <;> cases after <;> rfl
  | _ => rfl

/-- Our FIN, or the CLOSE that asks for it. -/
def startsClose : Event → Bool
  | .closeRequested _ => true
  | .sent t => t.seg.header.flags.fin && !t.seg.header.flags.rst
  | _ => false

theorem activeClose_snoc (a : Agreed) (p : List Event) (e : Event) :
    activeClose a (p ++ [e]) =
      if p.any startsClose then activeClose a p else startsClose e && (peerFinSeq a p).isNone := by
  have found : ∀ q : List Event, ((withPrefix q).find? fun pe => startsClose pe.2).isSome =
      q.any startsClose := by
    intro q
    induction q using List.reverseRecOn with
    | nil => rfl
    | append_singleton q e ih =>
      rw [withPrefix_snoc, List.find?_append, Option.isSome_or, ih, List.any_append]
      cases h : startsClose e <;> simp [h]
  have read : ∀ q : List Event, activeClose a q =
      match (withPrefix q).find? fun pe => startsClose pe.2 with
      | some pe => (peerFinSeq a pe.1).isNone
      | none => false := by
    intro q
    unfold activeClose
    congr 2
  rw [read, read, withPrefix_snoc, List.find?_append]
  have found := found p
  cases h : (withPrefix p).find? fun pe => startsClose pe.2 with
  | some pe => rw [h] at found; simp [← found]
  | none =>
    rw [h] at found
    cases c : startsClose e <;> simp [← found, c]

theorem twAnchor_snoc (a : Agreed) (p : List Event) (e : Event) :
    twAnchor a (p ++ [e]) =
      if timeWait a (p ++ [e]) then
        if !timeWait a p then e.time
        else match e with
          | .received r => if restartsTimeWait a p r then r.t else twAnchor a p
          | _ => twAnchor a p
      else twAnchor a p := by
  unfold twAnchor
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases e <;> dsimp only

/-- The event `e` after `p` ended the connection as `why` says (`endsWith`). -/
def endsHere (a : Agreed) (p : List Event) (why : CallError) : Event → Bool
  | .received r => r.d.action == .reset &&
      (why == .connectionReset || (why == .connectionRefused && !(sndState a p).synAcked))
  | .sent _ => awaitingRstClose p &&
      (why == .connectionReset || (why == .connectionRefused && !(sndState a p).synAcked))
  | .closed _ .timeout => why == .connectionTimedOut
  | .closed _ (.hardIcmp _) => why == .connectionRefused
  | .closed _ .abort => why == .connectionReset || why == .connectionTimedOut ||
      (why == .connectionRefused && !(sndState a p).synAcked)
  | _ => false

theorem endsWith_snoc (a : Agreed) (p : List Event) (e : Event) (why : CallError) :
    endsWith a (p ++ [e]) why = (endsWith a p why || endsHere a p why e) := by
  unfold endsWith
  rw [withPrefix_snoc, List.any_append]
  congr 1
  simp only [List.any_cons, List.any_nil, Bool.or_false]
  cases e with
  | closed t c => cases c <;> rfl
  | _ => rfl

/-! ## Two logs -/

/-- What calls are answered from, in two protocol logs. -/
structure SaysSame (a₁ a₂ : Agreed) (p₁ p₂ : List Event) : Prop where
  acked : ackedStreamOffset a₁ p₁ = ackedStreamOffset a₂ p₂
  received : rcvdData a₁ p₁ = rcvdData a₂ p₂
  peerFin : peerFinSeq a₁ p₁ = peerFinSeq a₂ p₂
  active : activeClose a₁ p₁ = activeClose a₂ p₂
  timeWait : timeWait a₁ p₁ = timeWait a₂ p₂
  anchor : twAnchor a₁ p₁ = twAnchor a₂ p₂
  ends : ∀ why, endsWith a₁ p₁ why = endsWith a₂ p₂ why

/-- The events at one place of the two logs are one event, or the two readings of the SYN that
reopened the connection. -/
theorem ProtoRel.event {p₁ p₂ : List Event} (h : ProtoRel p₁ p₂) {k : Nat} {e₁ e₂ : Event}
    (at₁ : p₁[k]? = some e₁) (at₂ : p₂[k]? = some e₂) :
    e₁ = e₂ ∨ ∃ y₁ y₂, e₁ = .received y₁ ∧ e₂ = .received y₂ ∧ y₁.seg = y₂.seg ∧ y₁.t = y₂.t ∧
      y₁.d.action = .process ∧ y₂.d.action = .process := by
  rcases h with rfl | ⟨y₁, y₂, tail, rfl, rfl, time, -, arrival, act₁, act₂, -⟩
  · exact .inl (Option.some.inj (at₁.symm.trans at₂))
  · cases k with
    | succ k => exact .inl (Option.some.inj (at₁.symm.trans at₂))
    | zero =>
      cases at₁; cases at₂
      exact .inr ⟨y₁, y₂, rfl, rfl, by unfold Rx.seg; rw [arrival], time, act₁, act₂⟩

theorem RecvStateRel.peerFin {a₁ a₂ : Agreed} {p₁ p₂ : List Event}
    (h : RecvStateRel a₁ a₂ p₁ p₂) : peerFinSeq a₁ p₁ = peerFinSeq a₂ p₂ := by
  unfold peerFinSeq
  rcases h with same | ⟨-, q₁, q₂, at₁, at₂, -, -, -, open₁, -, open₂⟩
  · rw [same]
  · rw [at₁, at₂]; simp [open₁, open₂]

/-- An arrival adds the same octets in both logs. -/
theorem RecvStateRel.added {a₁ a₂ : Agreed} {p₁ p₂ q₁ q₂ : List Event} {e₁ e₂ : Event}
    (before : RecvStateRel a₁ a₂ p₁ p₂) (after : RecvStateRel a₁ a₂ q₁ q₂)
    (same : e₁ = e₂ ∨ ∃ y₁ y₂, e₁ = .received y₁ ∧ e₂ = .received y₂ ∧ y₁.seg = y₂.seg) :
    addedOctets (receiveState a₁ p₁) (receiveState a₁ q₁) e₁ =
      addedOctets (receiveState a₂ p₂) (receiveState a₂ q₂) e₂ := by
  have events : (∀ b c, addedOctets b c e₁ = addedOctets b c e₂) := by
    rcases same with rfl | ⟨y₁, y₂, rfl, rfl, seg⟩
    · exact fun _ _ => rfl
    · intro b c; simp only [addedOctets, seg]
  rw [events]
  cases e₂ with
  | received r =>
    rcases before with b | ⟨-, b₁, b₂, b₁At, b₂At, bNext, -, -, bOpen₁, -, bOpen₂⟩ <;>
      rcases after with c | ⟨-, c₁, c₂, c₁At, c₂At, cNext, -, -, cOpen₁, -, cOpen₂⟩
    · rw [b, c]
    · rw [b, c₁At, c₂At]; cases receiveState a₂ p₂ <;> simp [addedOctets, cNext, cOpen₁, cOpen₂]
    · rw [c, b₁At, b₂At]; cases receiveState a₂ q₂ <;> simp [addedOctets, bNext, bOpen₁, bOpen₂]
    · rw [b₁At, b₂At, c₁At, c₂At]; simp [addedOctets, bNext, cNext, cOpen₁, cOpen₂]
  | _ => simp only [addedOctets]

theorem ourFinAcked_protoRel (a₁ a₂ : Agreed) {p₁ p₂ : List Event} (h : ProtoRel p₁ p₂) :
    ourFinAcked a₁ p₁ = ourFinAcked a₂ p₂ := by
  unfold ourFinAcked
  rw [ourFinSeq_protoRel h, (sndState_core_eq a₁ a₂ h).2.1]

theorem any_startsClose_protoRel {p₁ p₂ : List Event} (h : ProtoRel p₁ p₂) :
    p₁.any startsClose = p₂.any startsClose := by
  rcases h with rfl | ⟨y₁, y₂, tail, rfl, rfl, -⟩ <;> rfl

theorem saysSame_nil (a₁ a₂ : Agreed) : SaysSame a₁ a₂ [] [] where
  acked := by simp only [ackedStreamOffset, withPrefix, withPrefixAux, List.foldl_nil]
  received := by simp only [rcvdData, withPrefix, withPrefixAux, List.map_nil]
  peerFin := by simp only [peerFinSeq, receiveState, withPrefix, withPrefixAux, List.foldl_nil]
  active := by simp only [activeClose, withPrefix, withPrefixAux, List.find?_nil]
  timeWait := by
    simp only [TcpProtoSpec.timeWait, activeClose, withPrefix, withPrefixAux, List.find?_nil,
      Bool.false_and]
  anchor := by simp only [twAnchor, withPrefix, withPrefixAux, List.foldl_nil]
  ends why := by simp only [endsWith, withPrefix, withPrefixAux, List.any_nil]

/-- The two logs say the same after one event more. -/
theorem SaysSame.snoc {a₁ a₂ : Agreed} {p₁ p₂ : List Event} {e₁ e₂ : Event}
    (before : SaysSame a₁ a₂ p₁ p₂) (rel : ProtoRel p₁ p₂)
    (relAfter : ProtoRel (p₁ ++ [e₁]) (p₂ ++ [e₂]))
    (state : RecvStateRel a₁ a₂ p₁ p₂) (stateAfter : RecvStateRel a₁ a₂ (p₁ ++ [e₁]) (p₂ ++ [e₂]))
    (same : e₁ = e₂ ∨ ∃ y₁ y₂, e₁ = .received y₁ ∧ e₂ = .received y₂ ∧ y₁.seg = y₂.seg ∧
      y₁.t = y₂.t ∧ y₁.d.action = .process ∧ y₂.d.action = .process) :
    SaysSame a₁ a₂ (p₁ ++ [e₁]) (p₂ ++ [e₂]) := by
  obtain ⟨iss, una, -, synAcked⟩ := sndState_core_eq a₁ a₂ rel
  obtain ⟨-, unaAfter, -, synAckedAfter⟩ := sndState_core_eq a₁ a₂ relAfter
  have processes : (RxAction.process == .process) = true := by decide
  have noReset : (RxAction.process == .reset) = false := by decide
  have starts : startsClose e₁ = startsClose e₂ := by
    rcases same with rfl | ⟨y₁, y₂, rfl, rfl, -⟩
    · rfl
    · simp only [startsClose]
  have active : activeClose a₁ (p₁ ++ [e₁]) = activeClose a₂ (p₂ ++ [e₂]) := by
    rw [activeClose_snoc, activeClose_snoc, any_startsClose_protoRel rel, before.active, starts,
      before.peerFin]
  have wait : TcpProtoSpec.timeWait a₁ (p₁ ++ [e₁]) = TcpProtoSpec.timeWait a₂ (p₂ ++ [e₂]) := by
    unfold TcpProtoSpec.timeWait
    rw [active, ourFinAcked_protoRel a₁ a₂ relAfter, stateAfter.peerFin]
  refine ⟨?_, ?_, stateAfter.peerFin, active, wait, ?_, fun why => ?_⟩
  · rw [ackedStreamOffset_snoc, ackedStreamOffset_snoc, iss, una, synAcked, unaAfter, synAckedAfter,
      before.acked]
  · rw [rcvdData_snoc, rcvdData_snoc, before.received,
      state.added stateAfter (same.imp_right fun ⟨y₁, y₂, h₁, h₂, seg, _⟩ => ⟨y₁, y₂, h₁, h₂, seg⟩)]
  · rw [twAnchor_snoc, twAnchor_snoc, wait, before.timeWait, before.anchor]
    rcases same with rfl | ⟨y₁, y₂, rfl, rfl, seg, time, act₁, act₂⟩
    · cases e₁ with
      | received r =>
        have restarts : restartsTimeWait a₁ p₁ r = restartsTimeWait a₂ p₂ r := by
          unfold restartsTimeWait; rw [before.peerFin]
        simp only [restarts]
      | _ => rfl
    · have restarts : restartsTimeWait a₁ p₁ y₁ = restartsTimeWait a₂ p₂ y₂ := by
        simp only [restartsTimeWait, seg, act₁, act₂, processes, Bool.true_or]
      simp only [restarts, Event.time, time]
  · rw [endsWith_snoc, endsWith_snoc, before.ends]
    refine congrArg (endsWith a₂ p₂ why || ·) ?_
    rcases same with rfl | ⟨y₁, y₂, rfl, rfl, -, -, act₁, act₂⟩
    · cases e₁ with
      | closed t c => cases c <;> simp only [endsHere, synAcked]
      | sent t => simp only [endsHere, synAcked, lastRxTx_protoRel rel]
      | _ => simp only [endsHere, synAcked]
    · simp only [endsHere, act₁, act₂, noReset, Bool.false_and]

/-- Two valid logs that agree up to `ProtoRel` answer every call from the same facts. -/
theorem saysSame_of_protoRel {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net₁ net₂ : Network} {tolPpm : Nat} {a₁ a₂ : Agreed} {p₁ p₂ : List Event}
    (valid₁ : ValidTraceUntimed cfgOf secret net₁ tolPpm a₁ p₁)
    (valid₂ : ValidTraceUntimed cfgOf secret net₂ tolPpm a₂ p₂)
    (rel : ProtoRel p₁ p₂) (scales : SynsWsConsistent p₁) : SaysSame a₁ a₂ p₁ p₂ := by
  have states (k : Nat) (le : k ≤ p₁.length) : RecvStateRel a₁ a₂ (p₁.take k) (p₂.take k) := by
    simpa using receiveState_rel (ext_p := []) valid₁ (by simpa using valid₂) rel scales k le
  suffices every : ∀ k, k ≤ p₁.length → SaysSame a₁ a₂ (p₁.take k) (p₂.take k) by
    have whole := every p₁.length (Nat.le_refl _)
    rwa [List.take_length, List.take_of_length_le (by rw [rel.length])] at whole
  intro k
  induction k with
  | zero => intro _; rw [List.take_zero, List.take_zero]; exact saysSame_nil a₁ a₂
  | succ k ih =>
    intro inside
    have at₁ : p₁[k]? = some p₁[k] := List.getElem?_eq_getElem (by omega)
    have inside₂ : k < p₂.length := by rw [← rel.length]; omega
    have at₂ : p₂[k]? = some p₂[k] := List.getElem?_eq_getElem inside₂
    have relAfter := rel.take (k + 1)
    have stateAfter := states (k + 1) inside
    rw [withPrefix_take_snoc p₁ at₁, withPrefix_take_snoc p₂ at₂] at relAfter stateAfter ⊢
    exact (ih (by omega)).snoc (rel.take k) relAfter (states k (by omega)) stateAfter
      (rel.event at₁ at₂)

end Uniq
end HostCalls
end TcpProtoSpec
