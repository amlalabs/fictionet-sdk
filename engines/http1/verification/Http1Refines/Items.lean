import Http1Refines.Laws
import Http1EngineMeaning
import Http1ChunkLine
import FictionetEngineHttp1
import OctetsProofs
import Stack

/-!
# The translated engine as a two-way machine, and its items

`Http1Machine.layer`: the nine translated instances of `Http1` as core's
`Machines.Layer`. Its items are the engine's own: stream events and stream
commands that own buffers, application events and application commands.

`Http1Machine.machine`: `Http1Machine.spec` over those items
(`Machines.Spec.over`), by four total conversions. A conversion reads a buffer
through the world's view of it (`World.view`) and a command's head parts
through the world's view of them (`World.headOctets`, `World.headFields`); it
decides nothing about the protocol.

A head's method, target, reason and field lines are converted as the octets
their spans name. Which request or response those octets stand for is the
codec's to say (`Setup.reads`, `Setup.answers`).
-/

namespace Http1Machine

open Machines Aeneas Aeneas.Std Result
open fictionet_engine_http1
open Http1ChunkLine (specBytes)

set_option autoImplicit false

/-- What the engine is built over: the translated instances of its type
parameters, and what a buffer and a command's head parts show. -/
structure World (B H K C : Type) where
  asRef : core.convert.AsRef B (Slice U8)
  asMut : core.convert.AsMut B (Slice U8)
  clone : core.clone.Clone B
  head : fields.Head H
  knowledge : fictionet_proto_http1.http1.send.Knowledge K
  clock : Clock C
  /-- The octets a buffer shows. -/
  view : B → Slice U8
  /-- The octets a command's head parts index. -/
  headOctets : H → Slice U8
  /-- The field lines of a command's head parts, as spans of its octets. -/
  headFields : H → List fictionet_proto_http1.http1.decoder.Field

variable {B H K C : Type}

/-- The translated instances answer as the views say. The laws of writing
into a buffer (`AsMut`) and of a buffer's copy (`Clone`) are stated by the
units whose functions write and copy. -/
structure World.Lawful (W : World B H K C) : Prop where
  buffer : OctetsProofs.BufferView W.asRef W.view
  headOctets : ∀ h, W.head.octets h = ok (W.headOctets h)
  headCount : ∀ h, ∃ n : Usize, W.head.fields h = ok n ∧ n.val = (W.headFields h).length
  headField : ∀ h (i : Usize), W.head.field h i = ok ((W.headFields h)[i.val]?)

/-! ## Octets -/

/-- The octets `bytes` holds from `start` up to `stop`. -/
def cut (bytes : List U8) (start stop : Nat) : Octets :=
  specBytes ((bytes.take stop).drop start)

/-- The octets a span names. -/
def slice (bytes : List U8) (span : fictionet_codec.parse.Span) : Octets :=
  cut bytes span.start.val span.end.val

/-- The octets an owned range holds: its part of the buffer, or its inline
octets. -/
def octetsOf (view : B → Slice U8) : fictionet_core.byte_stream.octets.Octets B → Octets
  | .Range p => cut (view p.bytes).val p.start.val p.end.val
  | .Short s => specBytes (s.octets.val.take s.len.val)

/-- An owned range as the byte-stream service counts it: its octets and the
buffer it keeps alive. -/
def spanOf (W : World B H K C) (o : fictionet_core.byte_stream.octets.Octets B) : Span :=
  ⟨octetsOf W.view o, OctetsProofs.backing W.view o⟩

/-! ## The stream below -/

def endOf : fictionet_core.byte_stream.service.ReceiveEnd → HttpSpec.ByteStream.ReceiveEnd
  | .Normal => .normal
  | .Truncated => .truncated

def failureOf (f : fictionet_core.byte_stream.service.Failure) : ByteStream.Service.Failure :=
  ⟨UInt64.ofNat f.code.val⟩

/-- A stream event the engine takes. -/
def eventOf (W : World B H K C) : fictionet_core.byte_stream.service.Event B → StreamEvent
  | .Data o => .data (spanOf W o)
  | .Ended why => .ended (endOf why)
  | .ReadFailed f => .readFailed (failureOf f)
  | .WriteFailed f => .writeFailed (failureOf f)
  | .Failed f => .failed (failureOf f)
  | .WriteFinished => .writeFinished
  | .Closed => .closed

/-- A stream command the engine gives. -/
def streamCommandOf (W : World B H K C) :
    fictionet_core.byte_stream.service.Command B → StreamCommand
  | .Write o => .write (spanOf W o)
  | .FinishWrite => .finishWrite
  | .Close => .close
  | .Abort => .abort

/-! ## The application above -/

def refusalOf : fictionet_engine_http1.Refusal → Refusal
  | .Invalid => .invalid
  | .Closed => .closed

/-- An event the engine gives the application. -/
def upOf (W : World B H K C) : Event B → Up
  | .RequestHead n => .requestHead n.val
  | .ResponseHead n status effective => .responseHead n.val status.val effective.val
  | .Interim n status effective => .interim n.val status.val effective.val
  | .Content n o => .content n.val (spanOf W o)
  | .EndMessage n trailers => .endMessage n.val trailers.val
  | .Error n reason => .error n.val (Http1EngineProofs.error reason)
  | .BodyMayProceed n => .bodyMayProceed n.val
  | .StoppedBody n => .stoppedBody n.val
  | .HandedOff n tunnel => .handedOff n.val tunnel
  | .Recovery first «until» wasPipelined failedPipeline explicitlyClosed =>
    .recovery first.val «until».val wasPipelined failedPipeline explicitlyClosed
  | .RepeatWithoutExpect n => .repeatWithoutExpect n.val
  | .Closed => .closed
  | .Refused why => .refused (refusalOf why)

def versionOf (v : fictionet_proto_http1.http1.start.Version) : HttpSpec.Version :=
  ⟨v.major.val, v.minor.val⟩

def framingOf : fictionet_proto_http1.http1.head.BodyKind → Framing
  | .None => .none
  | .Tunnel => .tunnel
  | .Switched => .switched
  | .Chunked => .chunked
  | .UntilClose => .untilClose
  | .Length n => .length n.val

/-- A field line of a command's head parts: the octets its two spans name. -/
def fieldOf (octets : List U8) (f : fictionet_proto_http1.http1.decoder.Field) : HttpSpec.Field :=
  ⟨slice octets f.name, slice octets f.value⟩

/-- The field lines of a command's head parts. -/
def fieldsOf (W : World B H K C) (h : H) : List HttpSpec.Field :=
  (W.headFields h).map (fieldOf (W.headOctets h).val)

/-- A command the engine takes from the application. -/
def cmdOf (W : World B H K C) : Command B H → Cmd
  | .Request h context method target version room kind wait =>
    .request
      { method := slice (W.headOctets h).val method
        target := slice (W.headOctets h).val target
        version := versionOf version
        fields := fieldsOf W h
        kind := framingOf kind
        wait := wait
        targetUri := slice (W.headOctets h).val context.target_uri
        toProxy := context.to_proxy
        serverWide := context.server_wide
        rejectedHigher := context.server_rejected_higher_version
        room := (W.view room).val.length }
  | .Response h context version status reason room kind drain =>
    .response
      { version := versionOf version
        status := status.val
        reason := slice (W.headOctets h).val reason
        fields := fieldsOf W h
        kind := framingOf kind
        drain := drain
        getLength := context.get_length.map (·.val)
        acceptable := slice (W.headOctets h).val context.upgrade_acceptable
        needsDowngrade := context.client_needs_downgrade
        room := (W.view room).val.length }
  | .Content o => .content (spanOf W o)
  | .Finish => .finish
  | .FinishWith trailers room => .finishWith (fieldsOf W trailers) (W.view room).val.length
  | .Process n => .process n.val
  | .Processed n => .processed n.val
  | .Close => .close

/-! ## The layer and the machine -/

variable {HEAD LINES PENDING USER WIRE : Usize}

/-- The translated engine. -/
abbrev Engine (B H K C : Type) (HEAD LINES PENDING USER WIRE : Usize) :=
  Http1 B H K C HEAD LINES PENDING USER WIRE

/-- The translated engine as core's two-way machine. -/
def layer (W : World B H K C) (HEAD LINES PENDING USER WIRE : Usize) :
    Machines.Layer (Engine B H K C HEAD LINES PENDING USER WIRE)
      (fictionet_core.byte_stream.service.Event B) (Event B) (Command B H)
      (fictionet_core.byte_stream.service.Command B) where
  below := Http1.Insts.Fictionet_coreSMUpEvent HEAD LINES PENDING USER WIRE W.asRef W.asMut
    W.clone W.head W.knowledge W.clock
  above := Http1.Insts.Fictionet_coreSMDownCommand HEAD LINES PENDING USER WIRE W.asRef W.asMut
    W.clone W.head W.knowledge W.clock
  up := Http1.Insts.Fictionet_coreSourceUpEvent HEAD LINES PENDING USER WIRE W.asRef W.asMut
    W.clone W.head W.knowledge W.clock
  down := Http1.Insts.Fictionet_coreSourceDownCommand HEAD LINES PENDING USER WIRE W.asRef
    W.asMut W.clone W.head W.knowledge W.clock
  roomBelow := Http1.Insts.Fictionet_coreRoomUpEvent HEAD LINES PENDING USER WIRE W.asRef
    W.asMut W.clone W.head W.knowledge W.clock
  roomAbove := Http1.Insts.Fictionet_coreRoomDownCommand HEAD LINES PENDING USER WIRE W.asRef
    W.asMut W.clone W.head W.knowledge W.clock
  holdsUp := Http1.Insts.Fictionet_coreHoldsUpEvent HEAD LINES PENDING USER WIRE W.asRef
    W.asMut W.clone W.head W.knowledge W.clock
  holdsDown := Http1.Insts.Fictionet_coreHoldsDownCommand HEAD LINES PENDING USER WIRE W.asRef
    W.asMut W.clone W.head W.knowledge W.clock
  wake := Http1.Insts.Fictionet_coreWake HEAD LINES PENDING USER WIRE W.asRef W.asMut W.clone
    W.head W.knowledge W.clock

/-- The machine's states over the engine's items: the spec's, with the trace
of the items as the engine held them. -/
abbrev Over (B H ε : Type) :=
  Conn ε × Machines.Trace (fictionet_core.byte_stream.service.Event B) (Event B) (Command B H)
    (fictionet_core.byte_stream.service.Command B)

/-- The HTTP/1.1 machine set up with `P`, over the engine's items. -/
noncomputable def machine {ε : Type} (W : World B H K C) (P : Setup ε) :
    Machines.Spec (Over B H ε) (fictionet_core.byte_stream.service.Event B) (Event B)
      (Command B H) (fictionet_core.byte_stream.service.Command B) :=
  (spec P).over (eventOf W) (upOf W) (cmdOf W) (streamCommandOf W)

theorem machine_laws {ε : Type} (W : World B H K C) (P : Setup ε) : (machine W P).Laws :=
  Spec.over_laws (laws P) _ _ _ _

#print axioms machine_laws

end Http1Machine
