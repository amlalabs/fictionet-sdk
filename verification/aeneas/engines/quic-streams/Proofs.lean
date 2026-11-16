module
public import FictionetEngines
public import Spec
@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_engines.quic_streams

namespace QuicStreamProofs

def abstractSend : SendState → QuicStreamSpec.SendState
  | .Disabled => .disabled
  | .Ready => .ready
  | .Send => .send
  | .DataSent => .dataSent
  | .DataReceived => .dataReceived
  | .ResetSent => .resetSent
  | .ResetReceived => .resetReceived

def abstractMessage : SendSignal → QuicStreamSpec.SendMessage
  | .Data => .data
  | .Finish => .finish
  | .Acknowledge => .acknowledge
  | .Reset => .reset
  | .AcknowledgeReset => .acknowledgeReset

theorem sending_transitions_refine (s : SendState) (m : SendSignal) :
    ∃ t, transition s m = ok t ∧
      (QuicStreamSpec.SendStep (abstractSend s) (abstractMessage m) (abstractSend t) ∨
        (t = s ∧ ∀ next, ¬ QuicStreamSpec.SendStep (abstractSend s) (abstractMessage m) next)) := by
  cases s <;> cases m <;> refine ⟨_, rfl, ?_⟩ <;>
    simp only [abstractSend, abstractMessage]
  all_goals
    first
    | exact Or.inl (.data (by simp))
    | exact Or.inl (.finish (by simp))
    | exact Or.inl .acknowledge
    | exact Or.inl (.reset (by simp))
    | exact Or.inl .acknowledgeReset
    | exact Or.inl .retransmitReset
    | exact Or.inr ⟨rfl, by intro next h; cases h <;> simp_all⟩

theorem terminal_sending_halves_are_permanent (s : SendState) (m : SendSignal)
    (terminal : send_terminal s = ok true) : transition s m = ok s := by
  cases s <;> cases m <;> simp_all [send_terminal, transition]

theorem write_gate_matches_the_specification (s : SendState) :
    writable s = ok true ↔ abstractSend s ∈ [QuicStreamSpec.SendState.ready, .send] := by
  cases s <;> simp [writable, abstractSend]

def abstractReceive : ReceiveState → QuicStreamSpec.ReceiveState
  | .Disabled => .disabled
  | .Receive => .receive
  | .SizeKnown => .sizeKnown
  | .DataReceived => .dataReceived
  | .DataRead => .dataRead
  | .ResetReceived => .resetReceived
  | .ResetRead => .resetRead

private def abstractReceiveMessage : ReceiveSignal → QuicStreamSpec.ReceiveMessage
  | .Fin => .fin
  | .Complete => .complete
  | .Read => .read
  | .Reset => .reset
  | .ReadReset => .readReset

/-- The optional completion after reset is not selected by this receiver. -/
theorem receiving_transitions_refine (s : ReceiveState) (m : ReceiveSignal) :
    ∃ t, receive_transition s m = ok t ∧
      (QuicStreamSpec.ReceiveStep (abstractReceive s) (abstractReceiveMessage m)
          (abstractReceive t) ∨
        (t = s ∧ ((s = .ResetReceived ∧ m = .Complete) ∨
          ∀ next, ¬ QuicStreamSpec.ReceiveStep
            (abstractReceive s) (abstractReceiveMessage m) next))) := by
  cases s <;> cases m <;> refine ⟨_, rfl, ?_⟩ <;>
    simp only [abstractReceive, abstractReceiveMessage]
  all_goals
    first
    | exact Or.inl .fin
    | exact Or.inl .complete
    | exact Or.inl .read
    | exact Or.inl (.reset (by simp))
    | exact Or.inl .readReset
    | exact Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    | exact Or.inr ⟨rfl, Or.inr (by intro next h; cases h <;> simp_all)⟩

theorem terminal_receiving_halves_are_permanent (s : ReceiveState) (m : ReceiveSignal)
    (terminal : receive_terminal s = ok true) : receive_transition s m = ok s := by
  cases s <;> cases m <;> simp_all [receive_terminal, receive_transition]

/-- The named law required of Rust's opaque core arithmetic. -/
def SaturatingSubLaw : Prop :=
  ∀ x y : U64, (core.num.U64.saturating_sub x y).val = x.val - y.val

theorem grant_is_total (capacity held streamLimit streamUsed connectionLimit connectionUsed : U64) :
    ∃ more, allowance capacity held streamLimit streamUsed connectionLimit connectionUsed = ok more := by
  simp [allowance, lift]

theorem grant_exact (capacity held streamLimit streamUsed connectionLimit connectionUsed more : U64)
    (subtraction : SaturatingSubLaw)
    (run : allowance capacity held streamLimit streamUsed connectionLimit connectionUsed = ok more) :
    more.val = min (min (capacity.val - held.val) (streamLimit.val - streamUsed.val))
      (connectionLimit.val - connectionUsed.val) := by
  simp [allowance, lift] at run
  cases run
  unfold SaturatingSubLaw at subtraction
  simp only [core.cmp.impls.OrdU64.min_val, subtraction]

theorem grant_preserves_both_limits (capacity held streamLimit streamUsed connectionLimit connectionUsed more : U64)
    (subtraction : SaturatingSubLaw)
    (buffer : held.val ≤ capacity.val) (stream : streamUsed.val ≤ streamLimit.val)
    (connection : connectionUsed.val ≤ connectionLimit.val)
    (run : allowance capacity held streamLimit streamUsed connectionLimit connectionUsed = ok more) :
    held.val + more.val ≤ capacity.val ∧
    streamUsed.val + more.val ≤ streamLimit.val ∧
    connectionUsed.val + more.val ≤ connectionLimit.val := by
  have value := grant_exact capacity held streamLimit streamUsed connectionLimit connectionUsed more subtraction run
  omega

inductive RustStep {B : Type} (read : core.convert.AsRef B (Slice U8))
    (write : core.convert.AsMut B (Slice U8)) : Streams B → Streams B → Prop where
  | application {I : Type} {s t : Streams B} {now : fictionet_core.Time}
      {inputs rest : I} {wake : Option fictionet_core.Time}
      (source : fictionet_core.Source I (Command B))
      (run : Streams.Insts.Fictionet_coreSMCommand.step read write source s now inputs =
        ok (wake, t, rest)) : RustStep read write s t
  | connection {I : Type} {s t : Streams B} {now : fictionet_core.Time}
      {inputs rest : I} {wake : Option fictionet_core.Time}
      (source : fictionet_core.Source I (Input B))
      (run : Streams.Insts.Fictionet_coreSMInput.step read write source s now inputs =
        ok (wake, t, rest)) : RustStep read write s t
  | frame {s t : Streams B} {output : Option (Frame B)}
      (run : Streams.Insts.Fictionet_coreSourceFrame.next read write s = ok (output, t)) :
      RustStep read write s t
  | event {s t : Streams B} {output : Option (Event B)}
      (run : Streams.Insts.Fictionet_coreSourceEvent.next read write s = ok (output, t)) :
      RustStep read write s t

def Reachable {B : Type} (read : core.convert.AsRef B (Slice U8))
    (write : core.convert.AsMut B (Slice U8)) (s : Streams B) : Prop :=
  ∃ settings initial,
    Streams.impl.new read write settings = ok (core.result.Result.Ok initial) ∧
    Relation.ReflTransGen (RustStep read write) initial s

def FlowInvariant {B : Type} (s : Streams B) : Prop :=
  s.claimed.val ≤ s.settings.peer_max_data.val ∧
  (s.slots.val.map fun slot => slot.emitted.val).sum ≤ s.claimed.val ∧
  ∀ slot ∈ s.slots.val,
    slot.written.val + slot.credit.val ≤ slot.peer_limit.val ∧
    slot.acknowledged.val ≤ slot.emitted.val ∧ slot.emitted.val ≤ slot.written.val

/-- Representation relates the implementation's table to RFC state, rather
than computing a second implementation of its transition function. -/
def Represents {B : Type} (s : Streams B) (t : QuicStreamSpec.Machine) : Prop :=
  s.claimed.val = QuicStreamSpec.claimed t ∧ s.settings.peer_max_data.val = t.peerMaxData ∧
  s.receive_used.val = QuicStreamSpec.received t ∧ s.receive_limit.val = t.receiveMaxData ∧
  s.closed = t.closed ∧ s.settings.server = t.server ∧
  t.nextNames (if s.settings.server then 1 else 0) = s.next_bidi.val ∧
  t.nextNames (if s.settings.server then 3 else 2) = s.next_uni.val ∧
  t.nextNames (if s.settings.server then 0 else 1) = s.peer_bidi.val ∧
  t.nextNames (if s.settings.server then 2 else 3) = s.peer_uni.val ∧
  t.nameLimit (if s.settings.server then 1 else 0) = s.settings.peer_streams_bidi.val ∧
  t.nameLimit (if s.settings.server then 3 else 2) = s.settings.peer_streams_uni.val ∧
  t.nameLimit (if s.settings.server then 0 else 1) = s.settings.receive_streams_bidi.val ∧
  t.nameLimit (if s.settings.server then 2 else 3) = s.settings.receive_streams_uni.val ∧
  List.Forall₂ (fun slot stream =>
    slot.id.val = stream.id ∧ abstractSend slot.send = stream.send ∧
    abstractReceive slot.receive = stream.receive ∧ slot.written.val = stream.sendBytes.length ∧
    slot.emitted.val = stream.emitted ∧ slot.fin_acked = stream.finAcknowledged ∧
    slot.credit.val = stream.writeCredit ∧ slot.peer_limit.val = stream.peerLimit ∧
    slot.read.val = stream.read ∧ slot.read_credit.val = stream.readCredit ∧
    slot.high.val = stream.high ∧ slot.receive_limit.val = stream.receiveLimit ∧
    slot.final_size.map UScalar.val = stream.finalSize ∧ slot.stopped = stream.stopped ∧
    slot.send_error.val = stream.sendError ∧ slot.receive_error.val = stream.receiveError ∧
    (∀ i, stream.sent i ↔ i < slot.emitted.val) ∧
    (∀ i, i < slot.acknowledged.val → stream.acknowledged i) ∧
    (slot.send ∈ [SendState.Ready, .Send, .DataSent] →
      stream.sendFinal = (if slot.finishing then some slot.written.val else none) ∧
      (∀ i, slot.acknowledged.val ≤ i → i < slot.emitted.val →
        (stream.acknowledged i ↔ ∃ byte,
          slot.tx.val[i % slot.tx.length]? = some byte ∧ byte.acked = true)) ∧
      ∀ i, slot.acknowledged.val ≤ i → i < slot.written.val →
      ∃ byte, slot.tx.val[i % slot.tx.length]? = some byte ∧
        stream.sendBytes[i]? = some (UInt8.ofNat byte.value.val)) ∧
    (slot.receive ∈ [ReceiveState.Receive, .SizeKnown, .DataReceived] →
      ∀ i, slot.read.val ≤ i → i < slot.high.val →
      ∃ byte, slot.rx.val[i % slot.rx.length]? = some byte ∧
        stream.receiveBytes i = if byte.present then some (UInt8.ofNat byte.value.val) else none))
    s.slots.val t.streams

/-- Statements left for a complete engine proof. These definitions are not
assumptions and do not discharge any theorem. -/
def WholeEngineFlowControl : Prop :=
  ∀ (B : Type) (read : core.convert.AsRef B (Slice U8))
    (write : core.convert.AsMut B (Slice U8)) (s : Streams B),
    Reachable read write s → FlowInvariant s

def WholeEngineRefinement : Prop :=
  ∀ (B : Type) (read : core.convert.AsRef B (Slice U8))
    (write : core.convert.AsMut B (Slice U8)) (s t : Streams B) (before : QuicStreamSpec.Machine),
    Reachable read write s → Represents s before → RustStep read write s t →
    ∃ after, Represents t after ∧ Relation.ReflTransGen
      (fun before after => ∃ action effects, QuicStreamSpec.MachineStep before action effects after)
      before after

def WholeEngineTransmit : Prop :=
  ∀ (B : Type) (read : core.convert.AsRef B (Slice U8))
    (write : core.convert.AsMut B (Slice U8)) (s t : Streams B)
    (stream offset : U64) (bytes : B) (length : Usize) (fin : Bool),
    Reachable read write s →
    Streams.Insts.Fictionet_coreSourceFrame.next read write s =
      ok (some (Frame.Stream stream offset bytes length fin), t) →
    ∃ slot ∈ s.slots.val, slot.id = stream ∧
      offset.val + length.val ≤ slot.peer_limit.val ∧
      (t.slots.val.map fun child => child.emitted.val).sum ≤ t.settings.peer_max_data.val

#print axioms sending_transitions_refine
#print axioms receiving_transitions_refine
#print axioms terminal_receiving_halves_are_permanent

end QuicStreamProofs

