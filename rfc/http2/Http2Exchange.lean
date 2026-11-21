import Http2Run
import Http2Messages
import HpackProperties
import Http2Liveness

set_option autoImplicit false

/-!
# An HTTP exchange on a conforming connection (RFC 9113 §8)

Satisfiable, for the HTTP message rules of `Http2Messages` together with the
connection rules of `Http2Connection`: `run` is an endless run of a client,
every step allowed by `Conn.Step`, that carries one request and its
response. After the preface exchange of `RunWitness` it opens stream 1 with a
HEADERS frame whose field block is an RFC 7541 encoding of a GET request,
receives the acknowledgement of its SETTINGS, receives the response's HEADERS
(":status" 200) and its DATA with END_STREAM, and passes the response to its
application (§6.8). It meets `Conn.Run.Conforms` (`run_conforms`).

The message rules hold for what the frames carry:
* the request field section is one an endpoint may generate (§8.2, §8.2.2,
  §8.3: `request_generated`), is not malformed (§8.1.1:
  `request_wellFormed`), and the HEADERS block is an encoding RFC 7541 lets the
  client's encoder send for it (`request_block`);
* the response block decodes to ":status" 200 in the client's decoding
  context (`response_block`); the response the client accepts, its field
  section and its DATA frame, is not malformed, so accepting it meets §8.1.1
  "Clients MUST NOT accept a malformed response" (`response_accepted`).

The connection runs over TLS as §3.2 and §9.2 require (`tls_carries`): ALPN
"h2" offered and selected, TLS 1.3, no compression, the server's name sent,
an implementation that supports what §9.2 and §9.2.2 require, and no
condition of Appendix A for INADEQUATE_SECURITY; the client's first octets
are the client magic and its SETTINGS (§3.4, `run_preface`).

The do-nothing behaviour fails the §8.1.1 MUSTs: a server that receives a
request without ":path" and sends nothing does not report it
(`silent_server_fails`), and a client that accepts a response without
":status" breaks `ClientAccepts` (`accept_any_fails`).
-/

namespace Http2.Properties.Exchange

open Http2 Http2.Properties.RunWitness Http2.Messages
open Http2.Layers (ascii)

/-- No extension negotiated extra pseudo-header fields. -/
def neg : Section → Bytes → Bool := fun _ _ => false

/-- The request: GET https://example.com/ . -/
def reqInputs : List Hpack.Input :=
  [⟨⟨ascii ":method", ascii "GET"⟩, false⟩, ⟨⟨ascii ":scheme", ascii "https"⟩, false⟩,
   ⟨⟨ascii ":authority", ascii "example.com"⟩, false⟩, ⟨⟨ascii ":path", ascii "/"⟩, false⟩]

def reqFields : List Http2.Layers.Field := reqInputs.map (·.field)

/-- RFC 7541: the block the client's encoder sends for the request. -/
def reqBlock : Bytes := Hpack.Properties.encBlock s3.encoder reqInputs

/-- RFC 7541 §6.1 and Appendix A: static index 8 is ":status" 200. -/
def respBlock : Bytes := [0x88]

def respFields : List Http2.Layers.Field := [⟨ascii ":status", ascii "200"⟩]

def body : Bytes := ascii "hi"

def fReq : Frame := .headers 1 true true none none reqBlock
def fResp : Frame := .headers 1 false true none none respBlock
def fBody : Frame := .data 1 true none body

def e3 : Conn := s3.afterSend fReq
def e4 : Conn := recvState e3 fAck
def e5 : Conn := recvState e4 fResp
def e6 : Conn := recvState e5 fBody
def e7 : Conn := e6.markProcessed 1

theorem fits3 : Hpack.Properties.Fits s3.encoder := by
  intro m hm
  have : s3.encoder.pendingMin = none := by decide +kernel
  rw [this] at hm
  cases hm

theorem request_block :
    Hpack.EncoderAllowed s3.encoder reqInputs reqBlock (Hpack.Properties.encNext s3.encoder) :=
  Hpack.Properties.encBlock_allowed s3.encoder fits3 reqInputs

theorem step3 : Conn.Step env0 s3 (.send fReq) e3 := by
  refine .send ⟨by decide +kernel, ?_⟩
  simp only [SendCompressionValid, fReq, Frame.fragment, Frame.endsBlock, Conn.sendPrefix,
    Frame.frameType]
  exact ⟨reqInputs, _, by simpa using request_block⟩

theorem step4 : Conn.Step env0 e3 (.recv (encode fAck) (.accept fAck) []) e4 :=
  recv_step (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (receiveAllowed_accept_of (by decide +kernel))

theorem step5 : Conn.Step env0 e4 (.recv (encode fResp) (.accept fResp) []) e5 :=
  recv_step (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (receiveAllowed_accept_of (by decide +kernel))

theorem step6 : Conn.Step env0 e5 (.recv (encode fBody) (.accept fBody) []) e6 :=
  recv_step (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (receiveAllowed_accept_of (by decide +kernel))

/-- §6.8: the response on stream 1 is passed to the application. -/
theorem step7 : Conn.Step env0 e6 (.process 1) e7 :=
  .process 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def state : Nat → Conn
  | 0 => s0
  | 1 => s1
  | 2 => s2
  | 3 => s3
  | 4 => e3
  | 5 => e4
  | 6 => e5
  | 7 => e6
  | _ => e7

def event : Nat → Event
  | 0 => .send fSettings
  | 1 => .recv (encode fSettings) (.accept fSettings) []
  | 2 => .send fAck
  | 3 => .send fReq
  | 4 => .recv (encode fAck) (.accept fAck) []
  | 5 => .recv (encode fResp) (.accept fResp) []
  | 6 => .recv (encode fBody) (.accept fBody) []
  | 7 => .process 1
  | _ => .peerSaw 0

/-- The run: every step allowed. -/
def run : Conn.Run where
  role := .client
  limits := L0
  state := state
  event := event
  env := fun _ => env0
  start := rfl
  step := fun i => match i with
    | 0 => step0
    | 1 => step1
    | 2 => step2
    | 3 => step3
    | 4 => step4
    | 5 => step5
    | 6 => step6
    | 7 => step7
    | _ + 8 => idle_step e7 (by decide +kernel) (by decide +kernel)

theorem event_late (k : Nat) (hk : 8 ≤ k) : event k = .peerSaw 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 8 := ⟨k - 8, by omega⟩
  rfl

theorem received_le (q : Frame → Bool) (i : Nat) : run.received q i ≤ run.received q 8 := by
  apply sumBelow_const
  intro k hk
  show (match (event k).accepted with | some f => if q f then 1 else 0 | none => 0) = 0
  rw [event_late k hk]
  rfl

theorem received_settings : run.received Frame.owesSettingsAck 8 = 1 := by decide +kernel
theorem sent_settingsAck : run.sent Frame.isSettingsAck 8 = 1 := by decide +kernel

theorem no_pings (payload : Bytes) :
    run.received (fun f => f == .ping false payload) 8 = 0 := by
  simp only [Conn.Run.received, sumBelow, run, event, Event.accepted, fSettings, fAck, fResp,
    fBody]
  simp

/-- §6.5.3, §6.7: every owed reply is sent. -/
theorem run_repliesSent : run.RepliesSent := by
  refine ⟨fun i => ⟨8, ?_⟩, fun payload i => ⟨8, ?_⟩⟩
  · have := received_le Frame.owesSettingsAck i
    rw [received_settings] at this
    rw [sent_settingsAck]
    exact this
  · have := received_le (fun f => f == .ping false payload) i
    rw [no_pings] at this
    omega

/-- §4.3: the request's field block is complete in one HEADERS frame. -/
theorem run_noBlock (i : Nat) : (run.state i).sendBlock = none := by
  show (state i).sendBlock = none
  match i with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | 2 => decide +kernel
  | 3 => decide +kernel
  | 4 => decide +kernel
  | 5 => decide +kernel
  | 6 => decide +kernel
  | 7 => decide +kernel
  | n + 8 => show e7.sendBlock = none; decide +kernel

/-- Satisfiable: the run conforms. -/
theorem run_conforms : run.Conforms :=
  ⟨run_repliesSent, fun i h => absurd (run_noBlock i) (by rw [Option.isSome_iff_ne_none] at h; exact h)⟩

/-- The run does real work: it opens stream 1 with the request (END_STREAM),
accepts the response's HEADERS and its DATA with END_STREAM, and delivers the
stream to the application; the stream ends closed. -/
theorem run_exchange :
    (run.event 3).sentFrames = [fReq] ∧ (run.event 5).accepted = some fResp ∧
      (run.event 6).accepted = some fBody ∧ run.event 7 = .process 1 ∧
      (run.state 4).streamState 1 = .halfClosedLocal ∧
      (run.state 8).streamState 1 = .closed (.peerClosed true) false false ∧
      1 ∈ (run.state 7).applicationStreams := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## The message rules for what the frames carry -/

/-- §8.2, §8.2.2, §8.3: the request field section is one an endpoint may
generate. -/
theorem request_generated : Generated neg .request reqFields := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- §8.1.1: the request (its header section with END_STREAM) is not
malformed. -/
theorem request_wellFormed : requestMalformed neg [.fields reqFields true] = false := by
  decide +kernel

/-- The HEADERS frame the run sends carries the encoding of exactly the
request's fields. -/
theorem request_carried : fReq.fragment = some reqBlock ∧ reqInputs.map (·.field) = reqFields :=
  ⟨rfl, rfl⟩

/-- RFC 7541 §3.2: the response block decodes, in the client's decoding
context when it arrives, to ":status" 200, following the encoder's rules. -/
theorem response_block :
    Hpack.Decodes L0 true e4.decoder respBlock [⟨⟨ascii ":status", ascii "200"⟩, false⟩]
      e4.decoder := by
  rw [← Hpack.Reference.decode_iff]
  decide +kernel

/-- §8.1.1: the response the client accepts, its field section and its DATA
frame of `body.length` octets with END_STREAM, is not malformed: "Clients
MUST NOT accept a malformed response." -/
theorem response_accepted :
    ClientAccepts neg (ascii "GET") [.fields respFields false, .data body.length true] := by
  unfold ClientAccepts
  decide +kernel

/-- The parts are what the frames carry: the response HEADERS has no
END_STREAM, its DATA carries `body` with END_STREAM. -/
theorem response_carried :
    fResp.fragment = some respBlock ∧ fResp.endsBlock = true ∧ fBody = .data 1 true none body := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## The connection under the exchange (§3.2, §3.4, §9.2) -/

open Http2.Layers in
/-- The TLS session the exchange runs over. -/
def session : TlsSession where
  version := 0x0304
  offered := [h2]
  selected := some h2
  compression := 0
  suite := "TLS_AES_128_GCM_SHA256"
  keyExchange := .ecdhe 256
  serverName := some (ascii "example.com")

open Http2.Layers in
/-- The client's TLS implementation. -/
def support : TlsSupport where
  serverName := true
  dhe := fun n => 2048 ≤ n && n ≤ 4096
  ecdhe := fun n => n == 256
  suites := ["TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256"]
  groups := ["secp256r1"]

open Http2.Layers in
/-- §3.2, §9.2, §9.2.2, Appendix A: the session carries HTTP/2 over TLS:
"h2" is negotiated, the version is at least TLS 1.2 without compression, the
client sent the server's name, the implementation supports what §9.2
requires, and the session gives no reason for INADEQUATE_SECURITY. -/
theorem tls_carries :
    TlsCarries session ∧ ClientServerName (.domain (ascii "example.com")) false session ∧
      Supports .client true support ∧ securityInadequate session = false := by
  refine ⟨?_, fun _ => rfl, ?_, by decide⟩
  · refine ⟨by unfold ClientOffer; decide +kernel, by unfold ServerSelection; decide +kernel, rfl,
      by decide, rfl⟩
  · refine ⟨rfl, fun _ => ⟨fun _ => ⟨⟨2048, by decide, by decide⟩, fun _ n h1 h2 => ?_⟩,
      fun _ => ⟨256, by decide, rfl⟩, by decide, by decide⟩⟩
    simp [support, h1, h2]

open Http2.Layers in
/-- §3.4: the client's first octets are the client magic and its preface
SETTINGS frame. -/
theorem run_preface : PrefaceOctets .client fSettings (Liveness.written run 1) :=
  ⟨[], [], rfl, by decide +kernel⟩

open Http2.Layers in
/-- §3.4: writing nothing is not a preface. -/
theorem silent_preface_fails : ¬ PrefaceOctets .client fSettings [] := by
  rintro ⟨ps, rest, -, h⟩
  have := congrArg List.length h
  simp [clientMagic] at this

/-! ## The do-nothing behaviour fails -/

/-- A request without ":path". -/
def badRequest : List Http2.Layers.Field :=
  [⟨ascii ":method", ascii "GET"⟩, ⟨ascii ":scheme", ascii "https"⟩,
   ⟨ascii ":authority", ascii "example.com"⟩]

theorem badRequest_malformed : requestMalformed neg [.fields badRequest true] = true := by
  decide +kernel

/-- §8.1.1: "Malformed requests or responses that are detected MUST be
treated as a stream error (Section 5.4.2) of type PROTOCOL_ERROR." A server
that sends nothing on detecting the malformed request does not report it. -/
theorem silent_server_fails : ¬ MalformedReported 1 [] := by
  rintro (⟨e, he, -⟩ | ⟨last, e, dbg, he, -⟩) <;> simp at he

/-- §8.1.1: "Clients MUST NOT accept a malformed response." A response
without ":status" cannot be accepted. -/
theorem accept_any_fails :
    ¬ ClientAccepts neg (ascii "GET") [.fields [⟨ascii "x", ascii "y"⟩] false, .data 2 true] := by
  unfold ClientAccepts
  decide +kernel

end Http2.Properties.Exchange
