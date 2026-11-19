import Http3Trace.Decide
import Http3Trace.Streams

namespace Http3Trace
open Http3Spec

/-- Use the protocol's frame splitter and payload checker. Unknown
extensions remain unknown frames. Every complete frame is checked under
the RFC sender rules as well as the receiver's mandatory errors. -/
def decodeFrames (data : Bytes) : Option (List Frame) := do
  let (raw, pending) := splitFrames data
  if !pending.isEmpty then none else
    raw.mapM fun r => do
      let checked := checkPayload r
      if !checked.must.isEmpty then none else checked.frame

def streamPrefix (s : Stream) : Option (Nat × Bytes) := decodeVarint s.data

def isControl (s : Stream) : Bool :=
  s.id % 4 ≥ 2 && (streamPrefix s).any (fun (t, _) => t == StreamType.control)

def UniqueControl (ss : List Stream) : Prop :=
  ∀ fromServer : Bool, (ss.filter (fun s => s.fromServer == fromServer && isControl s)).length = 1

instance (ss : List Stream) : Decidable (UniqueControl ss) := by
  unfold UniqueControl
  infer_instance

def ControlFramesOk (fromServer : Bool) (fs : List Frame) : Prop :=
  (fs.head?.map (·.type)) = some FrameType.settings ∧
  ∀ f ∈ fs.drop 1, match f with
    | .unknown .. => True
    | .maxPushId _ => fromServer = false
    | _ => False

instance (b : Bool) (fs : List Frame) : Decidable (ControlFramesOk b fs) := by
  unfold ControlFramesOk
  have (f : Frame) : Decidable (match f with
      | .unknown .. => True
      | .maxPushId _ => b = false
      | _ => False) := by cases f <;> infer_instance
  infer_instance

/-- The message one direction of a request stream carries (RFC 9114 §4.1):
"A client sends an HTTP request on a request stream"; "A server sends zero or
more interim HTTP responses on the same stream as the request, followed by a
single final HTTP response". -/
inductive MessageSide where
  | request
  | response
deriving DecidableEq, Repr

def Stream.messageSide (s : Stream) : MessageSide :=
  if s.fromServer then .response else .request

def isHeadersFrame (f : Frame) : Bool := f.type == FrameType.headers

def isDataFrame (f : Frame) : Bool := f.type == FrameType.data

/-- What follows a message's header section (RFC 9114 §4.1): "optionally, the
content, if present, sent as a series of DATA frames, and optionally, the
trailer section, if present, sent as a single HEADERS frame". Nothing follows
the trailer section: "a HEADERS or DATA frame after the trailing HEADERS frame,
is considered invalid". -/
def ContentThenTrailers (fs : List Frame) : Prop :=
  let trailers := fs.dropWhile isDataFrame
  trailers.length ≤ 1 ∧ ∀ f ∈ trailers, isHeadersFrame f = true

instance (fs : List Frame) : Decidable (ContentThenTrailers fs) := by
  unfold ContentThenTrailers
  infer_instance

/-- The frame sequence of one direction of a request stream (RFC 9114 §4.1),
over the known frame types; "Frames of unknown types ... MAY be sent on a
request or push stream before, after, or interleaved with other frames", so
they are left out first.

* A request: its header section as a single HEADERS frame, then
  `ContentThenTrailers`. "A client MUST send only a single request on a given
  stream", and interim messages are responses only, so exactly one HEADERS
  frame leads.
* A response: one or more HEADERS frames, then `ContentThenTrailers`. "A
  response MAY consist of multiple messages when and only when one or more
  interim responses (1xx ...) precede a final response", and "Interim
  responses do not contain content or trailer sections", so each interim
  response is one HEADERS frame before the final one.

Limit: field sections are not QPACK-decoded here, so a HEADERS frame's
`:status` is not read. The checker cannot tell an interim response from a
final one, or a final response from trailers: a response of HEADERS frames
alone is accepted whichever they are, and the rule that every leading
HEADERS frame but the last is a 1xx response (RFC 9110 §15.2) is not checked.
The same sequence over decoded field sections is `HttpSemantics.MessageTail`
with `HttpSemantics.ResponseSequence`, and the engine's `msgFrame`; both need
the decoded fields, so this checker states the frame-type part on its own.
PUSH_PROMISE, which a server may interleave with a response only once the
client allowed pushes with MAX_PUSH_ID (§4.1, §4.6), is outside this checker
and rejected here, as before. -/
def MessageFramesOk (side : MessageSide) (fs : List Frame) : Prop :=
  let known := fs.filter fun f => match f with | .unknown .. => false | _ => true
  match side with
  | .request => known.head?.map isHeadersFrame = some true ∧ ContentThenTrailers (known.drop 1)
  | .response => known.takeWhile isHeadersFrame ≠ [] ∧
      ContentThenTrailers (known.dropWhile isHeadersFrame)

instance (side : MessageSide) (fs : List Frame) : Decidable (MessageFramesOk side fs) := by
  unfold MessageFramesOk
  cases side <;> infer_instance

def StreamScopeOk (ss : List Stream) (s : Stream) : Prop :=
  if s.id % 4 ≥ 2 then
    s.id % 2 = s.fromServer.toNat ∧
      (match streamPrefix s with
       | none => False
       | some (t, _) =>
         t ≠ StreamType.push ∧
         (t = StreamType.control ∨ t = StreamType.qpackEncoder ∨ t = StreamType.qpackDecoder →
           s.finalSize = none) ∧
         (t = StreamType.qpackEncoder ∨ t = StreamType.qpackDecoder →
           (ss.filter (fun peer => peer.fromServer == s.fromServer && peer.id % 4 ≥ 2 &&
             (streamPrefix peer).any (fun (u, _) => u == t))).length = 1))
  else
    s.id % 4 = 0 ∧ s.finalSize = some s.data.length ∧
    ∃ peer ∈ ss, peer.id = s.id ∧ peer.fromServer ≠ s.fromServer

instance (ss : List Stream) (s : Stream) : Decidable (StreamScopeOk ss s) := by
  unfold StreamScopeOk
  split
  · have : Decidable (match streamPrefix s with
      | none => False
      | some (t, _) =>
        t ≠ StreamType.push ∧
        (t = StreamType.control ∨ t = StreamType.qpackEncoder ∨ t = StreamType.qpackDecoder →
          s.finalSize = none) ∧
        (t = StreamType.qpackEncoder ∨ t = StreamType.qpackDecoder →
          (ss.filter (fun peer => peer.fromServer == s.fromServer && peer.id % 4 ≥ 2 &&
            (streamPrefix peer).any (fun (u, _) => u == t))).length = 1)) := by
      split <;> infer_instance
    infer_instance
  · infer_instance

def FramesOk (s : Stream) (data : Bytes) (control : Bool) : Prop :=
  match decodeFrames data with
  | none => False
  | some fs => (if control then ControlFramesOk s.fromServer fs else MessageFramesOk s.messageSide fs) ∧
      ∀ f ∈ fs, SendableFrame f

instance (s : Stream) (data : Bytes) (control : Bool) : Decidable (FramesOk s data control) := by
  unfold FramesOk
  split
  · infer_instance
  · split <;> infer_instance

def StreamFramesOk (s : Stream) : Prop :=
  if s.id % 4 < 2 then FramesOk s s.data false
  else if isControl s then FramesOk s (((streamPrefix s).map Prod.snd).getD []) true
  else True

instance (s : Stream) : Decidable (StreamFramesOk s) := by
  unfold StreamFramesOk
  split
  · infer_instance
  · split <;> infer_instance

def StreamsOk (ss : List Stream) : Prop :=
  UniqueControl ss ∧ (∃ s ∈ ss, s.id % 4 = 0) ∧
    ∀ s ∈ ss, StreamScopeOk ss s ∧ StreamFramesOk s

instance (ss : List Stream) : Decidable (StreamsOk ss) := by
  unfold StreamsOk
  infer_instance

def Conforms (ps : List QuicTrace.PacketView) : Prop :=
  match assemble ps with
  | none => False
  | some ss => StreamsOk ss

instance (ps : List QuicTrace.PacketView) : Decidable (Conforms ps) := by
  unfold Conforms
  split <;> infer_instance

theorem FramesOk.sound {s : Stream} {data : Bytes} {control : Bool}
    (h : FramesOk s data control) {fs : List Frame} (decoded : decodeFrames data = some fs) :
    ∀ f ∈ fs, SendableFrame f := by
  unfold FramesOk at h
  rw [decoded] at h
  exact h.2

theorem Conforms.control {ps : List QuicTrace.PacketView} {ss : List Stream}
    (h : Conforms ps) (assembled : assemble ps = some ss) : UniqueControl ss := by
  unfold Conforms at h
  rw [assembled] at h
  exact h.1

end Http3Trace
