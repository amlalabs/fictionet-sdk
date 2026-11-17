import Http2EngineSpec.Satisfiable

namespace Http2Spec.Interface.Satisfiable.Runs

/-- The same request as before, with its content still to come. -/
def bodyHeaders : Frame := .headers 1 false true none none requestBlock

noncomputable def bodyOpened : Model :=
  (model.step server1 (.receive bodyHeaders (some requestFields))).2

/-- Drain the preface, its notices, and the request indication before receiving
content. This keeps the content indication at the head of its queue. -/
noncomputable def bodyReady : Model :=
  model.run bodyOpened [.drainWire, .drainWire, .drainEvent, .drainEvent, .drainEvent, .drainFields]

/-- Three content octets and two padding octets. The pad length field is also
flow controlled, so this consumes six octets of stream and connection credit. -/
def bodyData : Frame := .data 1 false (some [0, 0]) [1, 2, 3]

noncomputable def bodyBuffered : Model :=
  (model.step bodyReady (.receive bodyData none)).2

noncomputable def bodyDelivered : Model :=
  (model.step bodyBuffered (.deliver 1 3)).2

noncomputable def bodyConnectionCredited : Model :=
  (model.step bodyDelivered (.windowUpdate 0 6)).2

noncomputable def bodyCredited : Model :=
  (model.step bodyConnectionCredited (.windowUpdate 1 6)).2

/-- DATA arrives through the model's real frame reader, retaining the content
and counting padding only toward flow control. Padding is consumed immediately;
content is still pending for the application. -/
theorem buffers_data_with_padding :
    model.read bodyReady (Http2.encode bodyData) = some (.receive bodyData none, 15) ∧
    bodyBuffered.view.content 1 = [1, 2, 3] ∧
    (Lookup bodyBuffered.view.engine 1).received = 3 ∧
    (Lookup bodyBuffered.view.engine 1).delivered = 0 ∧
    bodyBuffered.view.engine.recvWindow = 65529 ∧
    (Lookup bodyBuffered.view.engine 1).recvWindow = 65529 ∧
    bodyBuffered.view.engine.owed = 3 ∧
    (Lookup bodyBuffered.view.engine 1).owed = 3 := by
  decide +kernel

/-- The enabled drain actually delivers the three buffered octets. The notice
contains those octets in order, with no padding, and the consumed content joins
the padding credit already owed back to the peer. -/
theorem delivers_buffered_data :
    (model.step bodyBuffered (.deliver 1 3)).1 = true ∧
    model.event bodyDelivered = some ⟨.data 1 3, none, [1, 2, 3]⟩ ∧
    bodyDelivered.view.content 1 = [] ∧
    (Lookup bodyDelivered.view.engine 1).delivered = 3 ∧
    bodyDelivered.view.engine.owed = 6 ∧
    (Lookup bodyDelivered.view.engine 1).owed = 6 := by
  decide +kernel

/-- Both real WINDOW_UPDATE submissions are accepted. They give back the
consumed credit on the connection and stream and are emitted in that order. -/
theorem returns_consumed_credit :
    (model.step bodyDelivered (.windowUpdate 0 6)).1 = true ∧
    (model.step bodyConnectionCredited (.windowUpdate 1 6)).1 = true ∧
    bodyCredited.view.engine.owed = 0 ∧
    (Lookup bodyCredited.view.engine 1).owed = 0 ∧
    bodyCredited.view.engine.recvWindow = 65535 ∧
    (Lookup bodyCredited.view.engine 1).recvWindow = 65535 ∧
    model.poll bodyCredited = .octets (Http2.encode (.windowUpdate 0 6)) ∧
    model.poll (drainWire bodyCredited) = .octets (Http2.encode (.windowUpdate 1 6)) := by
  decide +kernel

noncomputable def bodyPeerEnded : Model :=
  (model.step bodyCredited (.receive (.data 1 true none []) none)).2

noncomputable def bodyEndDelivered : Model :=
  (model.step bodyPeerEnded (.endStream 1)).2

noncomputable def bodyResponseSent : Model :=
  (model.step bodyEndDelivered (.sendHeaders 1 true responseFields)).2

noncomputable def bodyClosedNotified : Model :=
  (model.step bodyResponseSent (.closed 1)).2

/-- Peer END_STREAM, delivery of its end indication, and our final response
close this actual stream. It no longer occupies an active-stream slot, and its
closed indication follows the content and end indications. -/
theorem closes_delivered_stream :
    (Lookup bodyPeerEnded.view.engine 1).state = .halfClosedRemote ∧
    (Lookup bodyResponseSent.view.engine 1).state = .closed ∧
    ActiveCount bodyResponseSent.view.engine false = 0 ∧
    model.event (drainEvent bodyEndDelivered) = some ⟨.endStream 1, none, []⟩ ∧
    model.event (drainEvent (drainEvent bodyClosedNotified)) = some ⟨.closed 1, none, []⟩ := by
  decide +kernel

#print axioms buffers_data_with_padding
#print axioms delivers_buffered_data
#print axioms returns_consumed_credit
#print axioms closes_delivered_stream

end Http2Spec.Interface.Satisfiable.Runs
