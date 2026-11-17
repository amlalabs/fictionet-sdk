import QuicStreamsWire
import QuicConnProtocol

namespace QuicStreamProtocol

open QuicStreamSpec

/-- The streams engine owns precisely these nine standard frame meanings. -/
def toProtocol : QuicStreamSpec.Frame → QuicSpec.Frame
  | .stream id offset bytes fin => .stream id offset bytes fin
  | .resetStream id error size => .resetStream id error size
  | .stopSending id error => .stopSending id error
  | .maxData maximum => .maxData maximum
  | .maxStreamData id maximum => .maxStreamData id maximum
  | .maxStreams dir maximum => .maxStreams dir maximum
  | .dataBlocked maximum => .dataBlocked maximum
  | .streamDataBlocked id maximum => .streamDataBlocked id maximum
  | .streamsBlocked dir maximum => .streamsBlocked dir maximum

def ofProtocol : QuicSpec.Frame → Option QuicStreamSpec.Frame
  | .stream id offset bytes fin => some (.stream id offset bytes fin)
  | .resetStream id error size => some (.resetStream id error size)
  | .stopSending id error => some (.stopSending id error)
  | .maxData maximum => some (.maxData maximum)
  | .maxStreamData id maximum => some (.maxStreamData id maximum)
  | .maxStreams dir maximum => some (.maxStreams dir maximum)
  | .dataBlocked maximum => some (.dataBlocked maximum)
  | .streamDataBlocked id maximum => some (.streamDataBlocked id maximum)
  | .streamsBlocked dir maximum => some (.streamsBlocked dir maximum)
  | _ => none

theorem ofProtocol_toProtocol (f : QuicStreamSpec.Frame) :
    ofProtocol (toProtocol f) = some f := by cases f <;> rfl

theorem toProtocol_ofProtocol {f : QuicSpec.Frame} {g : QuicStreamSpec.Frame}
    (mapped : ofProtocol f = some g) : toProtocol g = f := by
  cases f <;> simp only [ofProtocol, Option.some.injEq, reduceCtorEq] at mapped <;>
    subst mapped <;> rfl

theorem connection_mapping (f : QuicStreamSpec.Frame) :
    QuicConnSpec.protocolFrame (QuicStreamConn.toConnection f) = some (toProtocol f) := by
  cases f <;> rfl

theorem permitted (f : QuicStreamSpec.Frame) :
    (toProtocol f).PermittedIn .oneRtt ∧ (toProtocol f).PermittedIn .zeroRtt := by
  cases f <;> simp [toProtocol, QuicSpec.Frame.PermittedIn, QuicSpec.Frame.pkts]

/-- Every frame actually emitted by a reachable streams machine has the
same fields in the protocol grammar, a concrete shortest-type wire image,
and the protocol's permission to appear in an application-data packet. -/
theorem output_refines {m n : Machine} {a : Action} {out : List Effect}
    (reachable : Reachable m) (step : MachineStep m a out n) (f : QuicStreamSpec.Frame)
    (wire : Effect.wire f ∈ out) :
    ∃ bytes, QuicSpec.FrameEnc True (toProtocol f) bytes ∧
      (toProtocol f).PermittedIn .oneRtt ∧ (toProtocol f).PermittedIn .zeroRtt := by
  obtain ⟨frame, bytes, mapped, encoded⟩ := QuicConnSpec.frame_encodable
    (reachable_wire_wellFormed reachable step f wire)
  rw [connection_mapping] at mapped
  cases mapped
  exact ⟨bytes, encoded, permitted f⟩

/-- The connection's decoded protocol frame reaches the streams engine with
every field unchanged. The streams machine handles it even when its values
require an RFC error response. -/
theorem protocol_input_accepted (m : Machine) (c : Choice) (valid : c.Valid)
    {f : QuicSpec.Frame} {g : QuicStreamSpec.Frame} (mapped : ofProtocol f = some g) :
    toProtocol g = f ∧ ∃ out n, MachineStep m (.receive g) out n :=
  ⟨toProtocol_ofProtocol mapped, _, _, .receive valid⟩

#print axioms output_refines
#print axioms protocol_input_accepted

end QuicStreamProtocol
