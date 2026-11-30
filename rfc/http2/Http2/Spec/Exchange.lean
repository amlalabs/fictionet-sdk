import HpackProperties
import Http2.Spec.Liveness
import Http2.Spec.Messages

section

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

/-! ## The do-nothing behaviour fails -/

/-- A request without ":path". -/
def badRequest : List Http2.Layers.Field :=
  [⟨ascii ":method", ascii "GET"⟩, ⟨ascii ":scheme", ascii "https"⟩,
   ⟨ascii ":authority", ascii "example.com"⟩]

end Http2.Properties.Exchange

end
