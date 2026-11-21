import TcpEngineSpec.Agreement

/-!
Refinement of the fifth receive check. The engine uses the protocol's ACK
classification, so all wire ACK values are covered, including values near
half a sequence cycle. `receiveAccepted_action` relates that classification
to the actual engine transition; `ack_action_agreement` establishes the
protocol action rule whenever the log and TCB describe the same sender.
These are receive-check facts, not a `ValidTrace` refinement theorem.
-/

namespace TcpSpec

/-- The only actions possible after the fifth check when ACK is set. -/
theorem ackAction_cases (mitigation synReceived : Bool) (una nxt : UInt32)
    (maxWindow : Nat) (ack : UInt32) :
    TcpProtoSpec.ackAction mitigation synReceived una nxt maxWindow ack = .process ∨
      TcpProtoSpec.ackAction mitigation synReceived una nxt maxWindow ack = .replyAck ∨
      TcpProtoSpec.ackAction mitigation synReceived una nxt maxWindow ack = .replyRst := by
  unfold TcpProtoSpec.ackAction
  split_ifs <;> simp

/-- The protocol action selected by the engine's fifth check. -/
def acceptedAction (t : Tcb) (p : Segment) : TcpProtoSpec.RxAction :=
  match p.ack with
  | none => .dropSilent
  | some ack => TcpProtoSpec.ackAction t.ackMitigation (t.state == .synReceived)
      (wireSeq t.sndUna) (wireSeq t.sndNext) t.maxWindow ack

/-- Classifying a segment determines the engine transition, for every ACK
    value and every choice; no effect or state change is hidden by the
    classification. -/
theorem receiveAccepted_action (t : Tcb) (c : Choice) (p : Segment) :
    receiveAccepted t c p =
      match acceptedAction t p with
      | .dropSilent => (t, [], false)
      | .replyAck => (t, [acknowledgment t], false)
      | .replyRst => (t, resetReply p, false)
      | _ => completeAck t c p (liftSeq t.sndUna (p.ack.getD 0)) := by
  unfold receiveAccepted acceptedAction
  cases ack : p.ack with
  | none => rfl
  | some value =>
    rcases ackAction_cases t.ackMitigation (t.state == .synReceived)
      (wireSeq t.sndUna) (wireSeq t.sndNext) t.maxWindow value with h | h | h <;>
      simp [h]

/-- An ACK for unsent sequence space is answered and dropped in every
    synchronized state other than SYN-RECEIVED, even when its lift around
    SND.UNA would have looked like an old ACK. -/
theorem receiveAccepted_future (t : Tcb) (c : Choice) (p : Segment) (ack : UInt32)
    (present : p.ack = some ack) (state : t.state ≠ .synReceived)
    (future : TcpProtoSpec.lt32 (wireSeq t.sndNext) ack = true) :
    receiveAccepted t c p = (t, [acknowledgment t], false) := by
  simp only [receiveAccepted, present, TcpProtoSpec.ackAction,
    show (t.state == .synReceived) = false from by simp [state]]
  split_ifs <;> simp_all

/-- An ACK rejected by RFC 5961 §5.2 cannot change protocol state or pass
    any of its text to the receive path. -/
theorem receiveAccepted_mitigated (t : Tcb) (c : Choice) (p : Segment) (ack : UInt32)
    (present : p.ack = some ack) (mitigation : t.ackMitigation = true)
    (outside : ¬(TcpProtoSpec.le32 (wireSeq t.sndUna - UInt32.ofNat t.maxWindow) ack = true ∧
      TcpProtoSpec.le32 ack (wireSeq t.sndNext) = true)) :
    receiveAccepted t c p = (t, [acknowledgment t], false) := by
  simp [receiveAccepted, present, TcpProtoSpec.ackAction, mitigation, outside]

/-- The sender variables read by the fifth check have the same meaning in
    the protocol log and in the engine TCB. -/
structure AckChecksAgree (cfg : TcpProtoSpec.LocalConfig) (a : TcpProtoSpec.Agreed)
    (prior : List TcpProtoSpec.Event) (t : Tcb) : Prop where
  mitigation : cfg.rfc5961Ack = t.ackMitigation
  una : (TcpProtoSpec.sndState a prior).una = wireSeq t.sndUna
  next : (TcpProtoSpec.sndState a prior).nxt = wireSeq t.sndNext
  window : cfg.maxSndWndCap.getD (TcpProtoSpec.sndState a prior).maxWnd = t.maxWindow
  phase : (TcpProtoSpec.phase a prior == .synReceived) = (t.state == .synReceived)

/-- RFC 9293 §3.10.7.4, fifth check, including RFC 5961 §5.2: once RST
    and SYN have been handled, every action selected by `receiveAccepted`
    is the action required by the protocol rule. This includes ACK absent,
    ACK mitigation enabled or disabled, and SYN-RECEIVED. -/
theorem ack_action_agreement (cfg : TcpProtoSpec.LocalConfig) (a : TcpProtoSpec.Agreed)
    (prior : List TcpProtoSpec.Event) (x : TcpProtoSpec.Rx) (t : Tcb) (p : Segment)
    (agree : AckChecksAgree cfg a prior t) (segment : x.seg = p.toProto)
    (rst : p.rst = false) (syn : p.syn = false) :
    TcpProtoSpec.SyncedActionOk cfg a prior
      { x with d := { x.d with action := acceptedAction t p } } (acceptedAction t p) := by
  have noRst : x.seg.header.flags.rst = false := by rw [segment]; exact rst
  have noSyn : x.seg.header.flags.syn = false := by rw [segment]; exact syn
  simp only [TcpProtoSpec.SyncedActionOk, noRst, noSyn, Bool.false_eq_true,
    false_and, ↓reduceIte]
  rw [agree.mitigation, agree.una, agree.next, agree.window, agree.phase]
  rw [segment]
  have rst' : p.header.flags.rst = false := rst
  have syn' : p.header.flags.syn = false := syn
  cases flag : p.header.flags.ack <;>
    simp [acceptedAction, Segment.ack, flag, rst', syn', Segment.toProto, Header.toProto,
      Flags.toProto]

private def ackBoundaryState : Tcb :=
  { state := .established, iss := -1, sndUna := 0, sndNext := 100, sndWindow := 100,
    outstanding := [{ start := 0, data := List.replicate 100 0 }],
    timestampsEnabled := false, rcvNext := 500, rcvWindow := 100, maxRcvRight := 600 }

private def ackBoundarySegment : Segment :=
  message (seq := 500) (ack := some 2147483698) (data := [7])

example : TcpProtoSpec.lt32 (wireSeq ackBoundaryState.sndNext)
    ackBoundarySegment.header.ack = true := by decide

example : liftSeq ackBoundaryState.sndUna ackBoundarySegment.header.ack <
    ackBoundaryState.sndUna := by decide

/-- The former comparison would have sent this segment to `completeAck`,
    which accepts its byte despite the ACK naming unsent sequence space. -/
example : (completeAck ackBoundaryState {} ackBoundarySegment
    (liftSeq ackBoundaryState.sndUna ackBoundarySegment.header.ack)).1.ready = [7] := by decide

example : receiveAccepted ackBoundaryState {} ackBoundarySegment =
    (ackBoundaryState, [acknowledgment ackBoundaryState], false) :=
  receiveAccepted_future _ _ _ 2147483698 rfl (by decide) (by decide)

#print axioms receiveAccepted_action
#print axioms ack_action_agreement

end TcpSpec
