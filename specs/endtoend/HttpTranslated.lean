import Proofs
import Http1Satisfiable.RealRuns
import FictionetProtoHttp1.Groups.http1_decoder_Decoder_chunk_line
import FictionetEngineHttp1.Groups.rules_error_for
import FictionetProtoHttp1.Groups.http1_decoder_Decoder_content
import FictionetProtoHttp1.Groups.http1_decoder_Decoder_begin
import FictionetProtoHttp1.Groups.http1_decoder_bounds
import FictionetEngineHttp1.Groups.rules_RULE_WRITES
import FictionetEngineHttp1.Groups.rules_Http1_take_below
import FictionetEngineHttp1.Groups.rules_Http1_takes_command
import FictionetEngineHttp1.Groups.rules_Http1_unpark
import FictionetEngineHttp1.Groups.rules_Http1_give_down
import FictionetEngineHttp1.Groups.Http1_request
import FictionetEngineHttp1.Groups.Http1_fields
import FictionetEngineHttp1.Groups.Http1_field

namespace EndToEnd.Http.Control

open HttpSpec HttpSpec.Interface
open Http1Spec.Interface Http1Spec.Ref

def getBytes := bytes "GET / HTTP/1.1\r\nHost: a\r\n\r\n"
def okBytes := bytes "HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n"
def malformedBytes := badOctets
def okHead : Response := { ok2 with headers := [⟨bytes "Content-Length", bytes "0"⟩] }

theorem get_head : RequestHeadOk serverConfig getBytes .open getReq .none := by
  obtain ⟨seen, ending, readTo, report⟩ := ref_request serverConfig_ok rfl getBytes .open
  rcases readTo with ⟨rfl, rfl⟩ | ⟨stop, _⟩
  · unfold RequestReportOk at report
    rw [show (refDec.read serverConfig .request getBytes .open).events = _ from realC_read_back.1] at report
    exact report.2.2.1
  · rw [show (refDec.read serverConfig .request getBytes .open).stop = _ from realC_read_back.2] at stop
    contradiction

theorem ok_report :
    (refDec.read clientConfig (.response getReq.method getReq.headers) okBytes .open).events =
      [.responseHead okHead (.length 0)] ∧
    (refDec.read clientConfig (.response getReq.method getReq.headers) okBytes .open).stop =
      some (.next []) := ⟨by decide +kernel, by decide +kernel⟩

theorem ok_head : ResponseHeadOk clientConfig getReq.method getReq.headers okBytes okHead (.length 0) := by
  obtain ⟨seen, ending, readTo, report⟩ := ref_response clientConfig_ok rfl getReq.method
    getReq.headers okBytes .open
  rcases readTo with ⟨rfl, rfl⟩ | ⟨stop, _⟩
  · unfold ResponseReportOk at report
    rw [ok_report.1] at report
    exact report.2.2.1
  · rw [ok_report.2] at stop
    contradiction

open Aeneas Aeneas.Std Result fictionet_proto_http1 fictionet_engine_http1

/-- The translated decoder and engine agree on a malformed start line. The
    scanner emits `Start Bad` before this decoder transition. -/
theorem bad_start_closed {h l : Usize} (d : http1.decoder.Decoder h l)
    (rest : Slice U8) (out : http1.decoder.Step) :
    ∃ next, http1.decoder.Decoder.request_done d rest (.Start .Bad) out =
        ok (next, { out with event := some (.RejectedHead .BadRequestLine), stop := some .Close }) ∧
      next.state = .Stopped .Close ∧
      (rules.error_for .BadRequestLine >>= rules.error_status) = ok 400#u16 :=
  by
  refine ⟨{ d with state := .Stopped .Close, fields := d.scanner.count, request := http1.head.RequestHead.EMPTY }, ?_, rfl, ?_⟩
  · simp [http1.decoder.Decoder.request_done, http1.decoder.Decoder.stop]
  · simp [rules.error_for, rules.error_status]

def decoderConfig : http1.head.Config := ⟨⟨8#usize, 64#usize, 8#usize, 16#usize, 32#usize⟩, 128#u64⟩

def sliceOf (data : List UInt8) (fits : data.length ≤ Usize.max) : Slice U8 :=
  Slice.from (data.map fun b => UScalar.ofNatCore b.toNat b.toNat_lt_size) (by simpa using fits)

inductive HeadResult where
  | request (method : List UInt8)
  | response (status : Nat)
  | rejected (status : Nat)

/-- Observe the translated decoder through its constructor and public step.
    The error status is the translated engine policy for the decoder error. -/
def observeHead (server : Bool) (data : List UInt8) (fits : data.length ≤ Usize.max) : Result (Option (Nat × HeadResult)) := do
  let initial ← http1.decoder.Decoder.new 112#usize 24#usize decoderConfig server
  match initial with
  | none => ok none
  | some start => do
    let d ← if server then http1.decoder.Decoder.impl.request start
            else http1.decoder.Decoder.impl.response start .Other
    let (out, d) ← d.step (sliceOf data fits)
    match out.event with
    | some .RequestHead => ok (some (out.consumed.val, .request ((data.take d.request.method.end.val).drop d.request.method.start.val)))
    | some .ResponseHead => ok (some (out.consumed.val, .response d.response.status.val))
    | some (.RejectedHead e) => do
      let reason ← rules.error_for e
      let status ← rules.error_status reason
      ok (some (out.consumed.val, .rejected status.val))
    | _ => ok none

attribute [local cbv_opaque] Aeneas.Std.bind Result.ok Result.fail Result.match System.Platform.numBits
attribute [local cbv_eval] Result.match.ok
attribute [local cbv_eval] bind_ok bind_fail

private theorem max_word : Usize.max = 2 ^ System.Platform.numBits - 1 := by
  simp [Usize.max, Usize.numBits]

attribute [local cbv_eval] max_word U32.max_eq U8.max_eq U16.max_eq U64.max_eq

-- The token table `ascii.TCHAR` is irreducible in the translation, so cbv
-- reads a token octet through the codec's proof that the table holds
-- `tokenByte` at every octet (`CodecInputProofs.token_has_spec`).
private theorem is_tchar_token (b : U8) :
    fictionet_codec.ascii.is_tchar b = ok (CodecInputProofs.tokenByte b) :=
  CodecInputProofs.token_has_spec b

attribute [local cbv_eval] is_tchar_token CodecInputProofs.token_has_spec

-- Evaluate Aeneas machine words under each of Lean's two platform-width cases.
-- Every replacement uses the local case equality as its kernel proof.
open Lean Meta in
local cbv_simproc ↓ platformWidth (System.Platform.numBits) := fun e => do
  let lctx ← getLCtx
  for decl in lctx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if ← isDefEq lhs e then return .step rhs decl.toExpr
  return .rfl

set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
theorem translated_get : observeHead true getBytes (by change 27 ≤ Usize.max; scalar_tac) = ok (some (getBytes.length, .request (bytes "GET"))) := by
  rcases System.Platform.numBits_eq with width | width <;> cbv

set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
theorem translated_ok : observeHead false okBytes (by change 38 ≤ Usize.max; scalar_tac) =
    ok (some (okBytes.length, .response 200)) := by
  rcases System.Platform.numBits_eq with width | width <;> cbv

set_option maxRecDepth 8192 in
set_option cbv.maxSteps 1000000 in
theorem translated_malformed : observeHead true malformedBytes (by change 28 ≤ Usize.max; scalar_tac) =
    ok (some (malformedBytes.length, .rejected 400)) := by
  rcases System.Platform.numBits_eq with width | width <;> cbv

namespace Engine

open fictionet_core

abbrev Buffer := Slice U8
abbrev Parts := Buffer × Slice http1.decoder.Field
abbrev Runtime := Http1 Buffer Parts Unit Unit 112#usize 24#usize 3#usize 12#usize 6#usize

def refBuf : core.convert.AsRef Buffer (Slice U8) := ⟨fun b => ok b⟩
def mutBuf : core.convert.AsMut Buffer (Slice U8) := ⟨fun b => ok (b, id)⟩
def cloneBuf : core.clone.Clone Buffer := { clone := fun b => ok b }
def clock : Clock Unit := ⟨fun _ _ => ok none⟩
def fields : fields.Head Parts := ⟨fun h => ok h.1, fun h => ok (Slice.len h.2),
  fun h n => ok h.2.val[n.val]?⟩
def knowledge : http1.send.Knowledge Unit :=
  ⟨fun _ _ => ok false, fun _ _ => ok false, fun _ _ => ok false,
   fun _ _ => ok false, fun _ _ _ => ok false, fun _ _ => ok none,
   fun _ _ _ => ok false, fun _ _ _ => ok false, fun _ _ => ok false⟩

def start (server : Bool) : Result (Option Runtime) :=
  Http1.new _ _ _ _ _ refBuf mutBuf cloneBuf fields knowledge clock
    ⟨decoderConfig, none, 1000#u64, true, 128#usize, 128#usize, 128#usize, 128#usize,
      128#usize, false⟩ server () ()

def singletonSource (α : Type) : Source (Option α) α where
  next x := ok (x, none)
  ready x := ok (Slice.from x.toList (by cases x <;> simp; scalar_tac))
  skip x n := ok (if n.val = 0 then x else none)
  front x := ok x
  discard _ := ok none
  octets := Source.octets.default α

def receive (s : Runtime) (r : byte_stream.octets.Octets Buffer) :=
  Http1.Insts.Fictionet_coreSMUpEvent.step refBuf mutBuf cloneBuf fields knowledge clock
    (singletonSource _) s 0#u64 (some (.Data r))

def command (s : Runtime) (c : Command Buffer Parts) :=
  Http1.Insts.Fictionet_coreSMDownCommand.step refBuf mutBuf cloneBuf fields knowledge clock
    (singletonSource _) s 0#u64 (some c)

def poll (s : Runtime) :=
  Http1.Insts.Fictionet_coreSMUpEvent.step refBuf mutBuf cloneBuf fields knowledge clock
    (singletonSource _) s 0#u64 none

def pullUser (s : Runtime) :=
  Http1.Insts.Fictionet_coreSourceUpEvent.next refBuf mutBuf cloneBuf fields knowledge clock s

def pullWire (s : Runtime) :=
  Http1.Insts.Fictionet_coreSourceDownCommand.next refBuf mutBuf cloneBuf fields knowledge clock s

def range (b : Buffer) : byte_stream.octets.Octets Buffer := .Range ⟨b, 0#usize, Slice.len b⟩

def getRange := range (sliceOf getBytes (by change 27 ≤ Usize.max; scalar_tac))

/-- Start a server, offer one owned range, and pull both application events from
    the state returned by the preceding translated call. -/
def serveGet : Result (Option (Nat × Nat × Nat)) := do
  let initial ← start true
  match initial with
  | none => ok none
  | some s => do
    let (_, s, left) ← receive s getRange
    let (head, s) ← pullUser s
    let (ending, _) ← pullUser s
    match left, head, ending with
    | none, some (Event.RequestHead n), some (.EndMessage m trailers) => ok (some (n.val, m.val, trailers.val))
    | _, _, _ => ok none

set_option maxRecDepth 8192 in
set_option cbv.maxSteps 2000000 in
theorem serves_get : serveGet = ok (some (0, 0, 0)) := by
  rcases System.Platform.numBits_eq with width | width <;> cbv

def room : Buffer := Array.to_slice (Aeneas.Std.Array.repeat 64#usize 0#u8)

def oneField (nameStart nameEnd valueEnd : Usize) : Slice http1.decoder.Field :=
  Slice.from [⟨⟨nameStart, nameEnd⟩, ⟨nameEnd, valueEnd⟩⟩] (by change 1 ≤ Usize.max; scalar_tac)

def ask : Command Buffer Parts :=
  .Request (sliceOf (bytes "GET/http://a/Hosta") (by change 18 ≤ Usize.max; scalar_tac),
    oneField 13#usize 17#usize 18#usize) ⟨⟨4#usize, 13#usize⟩, false, false, false⟩
    ⟨0#usize, 3#usize⟩ ⟨3#usize, 4#usize⟩ http1.start.Version.HTTP_11 room .None false

def answer : Command Buffer Parts :=
  .Response (sliceOf (bytes "OKContent-Length0") (by change 17 ≤ Usize.max; scalar_tac),
    oneField 2#usize 16#usize 17#usize) ⟨some 0#u64, ⟨0#usize, 0#usize⟩, false⟩
    http1.start.Version.HTTP_11 200#u16 ⟨0#usize, 2#usize⟩ room (.Length 0#u64) true

def bytesOf (r : byte_stream.octets.Octets Buffer) : Result (List UInt8) := do
  let b ← byte_stream.octets.Octets.bytes refBuf r
  ok (b.val.map fun x => UInt8.ofNat x.val)

structure RequestView where
  method : List UInt8
  target : List UInt8
  major : Nat
  minor : Nat
  fieldName : List UInt8
  fieldValue : List UInt8

def spanBytes (b : Buffer) (p : fictionet_codec.parse.Span) :=
  ((b.val.take p.end.val).drop p.start.val).map fun x => UInt8.ofNat x.val

/-- Read a one-field request with the same public accessors available to the
    recorder when it receives RequestHead. -/
def requestView (s : Runtime) : Result (Option RequestView) := do
  let h ← Http1.request refBuf mutBuf cloneBuf fields knowledge clock s
  let b ← Http1.octets refBuf mutBuf cloneBuf fields knowledge clock s
  let count ← Http1.fields refBuf mutBuf cloneBuf fields knowledge clock s
  let row ← Http1.field refBuf mutBuf cloneBuf fields knowledge clock s 0#usize
  match row with
  | none => ok none
  | some r =>
    if count = 1#usize then
      ok (some ⟨spanBytes b h.method, spanBytes b h.target, h.version.major.val,
        h.version.minor.val, spanBytes b r.name, spanBytes b r.value⟩)
    else ok none

structure Exchange where
  request : List UInt8
  reply : List UInt8
  head : Option RequestView
  requestId : Nat
  requestEnd : Nat
  responseId : Nat
  responseEnd : Nat
  status : Nat

/-- Each leg supplies the TCP payload on the wire and the bytes actually
returned by the far socket. The Rust receiver takes a fresh owned buffer. -/
structure SocketRead where
  sent : List UInt8
  read : List UInt8
  deriving DecidableEq

structure SocketPair where
  query : SocketRead
  reply : SocketRead
  deriving DecidableEq

def SocketRead.buffer (leg : SocketRead) (written : List UInt8) :
    Result (byte_stream.octets.Octets Buffer) :=
  if written = leg.sent then
    if fits : leg.read.length ≤ Usize.max then ok (range (sliceOf leg.read fits)) else fail .maximumSizeExceeded
  else fail .assertionFailure

def goodSockets : SocketPair := ⟨⟨getBytes,getBytes⟩,⟨okBytes,okBytes⟩⟩

def exchange (client server : Runtime) (sockets : SocketPair) : Result (Option (Exchange × Runtime × Runtime)) := do
  let (_, client, left) ← command client ask
  let (write, client) ← pullWire client
  match left, write with
  | none, some (.Write q) => do
    let query ← bytesOf q
    let arrived ← sockets.query.buffer query
    let (_, server, left) ← receive server arrived
    let (head, server) ← pullUser server
    let seen ← requestView server
    let (ending, server) ← pullUser server
    match left, head, ending with
    | none, some (Event.RequestHead n), some (Event.EndMessage m reqTrailers) => do
      let (_, server, left) ← command server answer
      let (write, server) ← pullWire server
      match left, write with
      | none, some (.Write r) => do
        let reply ← bytesOf r
        let arrived ← sockets.reply.buffer reply
        let (_, client, left) ← receive client arrived
        let (head, client) ← pullUser client
        let (ending, client) ← pullUser client
        match left, head, ending with
        | none, some (Event.ResponseHead i status exposed), some (Event.EndMessage j resTrailers) =>
          if status = exposed ∧ reqTrailers.val = 0 ∧ resTrailers.val = 0 then
            ok (some (⟨query, reply, seen, n.val, m.val, i.val, j.val, status.val⟩, client, server))
          else ok none
        | _, _, _ => ok none
      | _, _ => ok none
    | _, _, _ => ok none
  | _, _ => ok none

def pairExchangeWith (sockets : SocketPair) : Result (Option Exchange) := do
  let c ← start false
  let s ← start true
  match c, s with
  | some client, some server => do
    let r ← exchange client server sockets
    ok (r.map Prod.fst)
  | _, _ => ok none

def pairExchange := pairExchangeWith goodSockets

def expected (n : Nat) : Exchange := ⟨getBytes, okBytes,
  some ⟨bytes "GET", bytes "/", 1, 1, bytes "Host", bytes "a"⟩, n, n, n, n, 200⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
set_option cbv.maxSteps 4000000 in
theorem translated_exchange : pairExchange = ok (some (expected 0)) := by
  rcases System.Platform.numBits_eq with width | width <;> cbv

def badReply := bytes "HTTP/1.1 400 \r\nContent-Length: 0\r\nConnection: close\r\n\r\n"

structure Rejection where
  request : List UInt8
  reply : List UInt8
  consumed : Nat
  status : Nat

/-- Inject an unencoded request on the open connection. Poll the server for
    the error write, the write-side finish and any application event. The peer
    receives the returned range, and its response decoder identifies the status
    on exactly those octets even though the raw sender has no queued request. -/
def badSockets : SocketPair := ⟨⟨malformedBytes,malformedBytes⟩,⟨badReply,badReply⟩⟩

def reject (client server : Runtime) (sockets : SocketPair) : Result (Option Rejection) := do
  let malformed := range (sliceOf malformedBytes (by change 28 ≤ Usize.max; scalar_tac))
  let request ← bytesOf malformed
  let arrived ← sockets.query.buffer request
  let (_, server, left) ← receive server arrived
  let (write, server) ← pullWire server
  let (finish, server) ← pullWire server
  let (user, _) ← pullUser server
  match left, write, finish, user with
  | none, some (.Write reply), some .FinishWrite, none => do
    let wire ← bytesOf reply
    let (_, client, _) ← poll client
    let arrived ← sockets.reply.buffer wire
    let (_, _, pending) ← receive client arrived
    let received ← bytesOf arrived
    if fits : received.length ≤ Usize.max then
      let response ← observeHead false received fits
      match pending, response with
      | none, some (consumed, .response status) => ok (some ⟨request, wire, consumed, status⟩)
      | _, _ => ok none
    else ok none
  | _, _, _, _ => ok none

def firstConnectionWith (good badWire : SocketPair) : Result (Option (Exchange × Rejection)) := do
  let c ← start false
  let s ← start true
  match c, s with
  | some client, some server => do
    let first ← exchange client server good
    match first with
    | some (observed, client, server) => do
      let bad ← reject client server badWire
      ok (bad.map fun r => (observed, r))
    | none => ok none
  | _, _ => ok none

def firstConnection := firstConnectionWith goodSockets badSockets

def expectedError : Rejection := ⟨malformedBytes, badReply, badReply.length, 400⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
set_option cbv.maxSteps 8000000 in
theorem valid_then_malformed : firstConnection = ok (some (expected 0, expectedError)) := by
  rcases System.Platform.numBits_eq with width | width <;> cbv

def controlWith (good badWire again : SocketPair) : Result (Option (Exchange × Rejection × Exchange)) := do
  let first ← firstConnectionWith good badWire
  match first with
  | some (get, bad) => do
    let repeated ← pairExchangeWith again
    ok (repeated.map fun r => (get, bad, r))
  | none => ok none

def control := controlWith goodSockets badSockets goodSockets

/-- Two separately constructed endpoint pairs. The malformed request uses the
    server and client returned from the first successful exchange. -/
theorem translated_control : control = ok (some (expected 0, expectedError, expected 0)) := by
  unfold control controlWith
  rw [show firstConnectionWith goodSockets badSockets = _ from valid_then_malformed]
  simp only [bind_ok]
  rw [show pairExchangeWith goodSockets = _ from translated_exchange]
  simp

#print axioms translated_control

end Engine
end EndToEnd.Http.Control
