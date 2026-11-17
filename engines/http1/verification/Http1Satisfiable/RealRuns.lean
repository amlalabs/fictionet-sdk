import Http1Satisfiable.Real
import Http1Satisfiable.Wire
import Http1Satisfiable.Joint

/-!
# The runs on real octets, through the reference codec

The runs of `RunA` and `RunBC` take decoder events as inputs. Here the same
engine steps are driven from wire octets (`Driven`): octets arrive, the
reference decoder (`Http1Spec.Ref.refDec`) reports on them, the lower layer
offers the inputs of that report (`Offered`, through `CodecFeeds`), the engine
accepts each, and a finished message hands over to the next (`Driven.next`).
What the engine writes goes through the reference encoder
(`Http1Spec.Ref.refEnc`) in the context its state gives (the `Encodes` proofs in
the step theorems), and the octets written are read back by the reference
decoder of the other side.

* `realA`: a server gets `POST` with `Expect: 100-continue`. The head arrives
  alone, the engine sends 100 before any content (RFC 9110 10.1.1), then the
  five octets of content arrive and reach the application.
* `realB`: a request whose first field line starts with a space (RFC 9112 2.2)
  is answered 400 with `Connection: close`.
* `realC`: a client sends `GET`, and a response with two octets of content
  reaches the application.
* `realD1`, `realD2`: one chunked request, the same octets, taken in two cuts.
  In the first all octets arrive at once and the engine takes the content as the
  report gives it. In the second the octets arrive in two segments that split a
  chunk; the decoder's second report re-cuts the content, and the engine takes
  it in three pieces that match neither the chunks nor the reports (RFC 9112
  2.2, 6.3, 7.1). Both end in the same engine state, and the application gets the
  same content octets (`realD_same`).

`http1_real_delivery` collects them, with what reached the application and what
was written. Each decoder and encoder fact is computed in the kernel
(`decide +kernel`); this file is imported only by the library root.
-/

namespace HttpSpec.Interface

open Http1Spec.Interface
open Http1Spec.Ref (refEnc refDec EncState serverConfig clientConfig)

set_option autoImplicit false

/-! ## Steps on content, for any state -/

/-- The engine takes content in a body, when it fits. -/
theorem take_content {s : State} {w : Option EncState} {rd : Receiving} {d : Bytes}
    (hr : s.read = .body rd) (hl : s.live = true)
    (hcan : CanTakeData rd.kind rd.count d.length)
    (hfit : QueueFits demoCfg (dataState s rd d)) :
    demo.take (s, w) (.content d) = some ((dataState s rd d, w), .silent) := by
  refine engine_step (fun o' t' h => ?_) (.move _ _ _ hl (.receiveData s rd d hr hcan)) ?_ hfit
  · obtain ⟨ho, _, hm⟩ := transition_move h (by simp) (by simp)
    refine ⟨ho, ?_⟩
    rcases move_content hm with ⟨rd', hr', rfl⟩ | ⟨hr', _⟩
    · rw [hr] at hr'; cases hr'; rfl
    · rw [hr] at hr'; cases hr'
  · intro outs hn
    rw [newWrites_unique hn (newWrites_of_append (outs := []) (by simp [dataState]))]
    exact .nil _

/-- The engine takes the end of a body with no trailer fields. -/
theorem take_endBody {s : State} {w : Option EncState} {rd : Receiving}
    (hr : s.read = .body rd) (hl : s.live = true) (hcan : CanEnd rd.kind rd.count [])
    (htr : (finishReceive (active s) rd []).transport = s.transport)
    (hfit : QueueFits demoCfg (finishReceive (active s) rd [])) :
    demo.take (s, w) (.endBody []) = some ((finishReceive (active s) rd [], w), .silent) := by
  refine engine_step (fun o' t' h => ?_) (.move _ _ _ hl (.receiveEnd s rd [] hr hcan)) ?_ hfit
  · obtain ⟨ho, _, hm⟩ := transition_move h (by simp) (by simp)
    refine ⟨ho, ?_⟩
    obtain ⟨rd', kept, hr', hk, rfl⟩ := move_endBody hm
    rw [hr] at hr'; cases hr'
    rw [List.sublist_nil.mp hk]
  · intro outs hn
    rw [newWrites_unique hn (newWrites_of_append (outs := []) (by rw [htr]; simp))]
    exact .nil _

/-! ## Run A on the wire -/

/-- The head of the request of Run A. -/
def postHeadOctets : Bytes :=
  bytes "POST / HTTP/1.1\r\nHost: a\r\nExpect: 100-continue\r\nContent-Length: 5\r\n\r\n"

/-- The lower layer's position in a request: the octets since its first one, and
the inputs given. -/
def reqWire (input : Bytes) (taken : List Input) : Wire := ⟨input, .open, some .request, taken⟩

/-- Run A from the wire: the head arrives, the engine takes it and sends 100 on
`drive`; then the content arrives and is taken, with the end of the body; the
message hands over; the application processes and answers; the transport
reports delivery. -/
theorem realA : Driven demo serverConfig refDec (a9, none) (reqWire [] []) := by
  have h0 : Driven demo serverConfig refDec (a0, none) ⟨[], .open, none, []⟩ := .start true none
  have h1 : Driven demo serverConfig refDec (a0, none) ⟨postHeadOctets, .open, none, []⟩ :=
    h0.arrive' postHeadOctets rfl rfl
  have h2 : Driven demo serverConfig refDec (a1, none)
      (reqWire postHeadOctets [.requestHead postReq (.length 5)]) :=
    h1.lower' (offered_of_report (side := .request) (cut := [.requestHead postReq (.length 5)])
      (ins := [.requestHead postReq (.length 5)]) (more := []) (.inl rfl) rfl rfl
      (by decide +kernel) rfl rfl) stepA0 rfl
  have h3 : Driven demo serverConfig refDec (a2, none)
      (reqWire postHeadOctets [.requestHead postReq (.length 5)]) := h2.other rfl stepA1
  have h4 : Driven demo serverConfig refDec (a2, none)
      (reqWire (postHeadOctets ++ bytes "hello") [.requestHead postReq (.length 5)]) :=
    h3.arrive' (bytes "hello") rfl rfl
  have h5 : Driven demo serverConfig refDec (a3, none)
      (reqWire (postHeadOctets ++ bytes "hello")
        [.requestHead postReq (.length 5), .content (bytes "hello")]) :=
    h4.lower' (offered_of_report (side := .request)
      (cut := [.requestHead postReq (.length 5), .content (bytes "hello"), .endBody []])
      (ins := [.requestHead postReq (.length 5), .content (bytes "hello"), .endBody []])
      (more := [.endBody []]) (.inr ⟨rdA, a2_read⟩) rfl rfl (by decide +kernel) rfl rfl)
      stepA2 rfl
  have h6 : Driven demo serverConfig refDec (a4, none)
      (reqWire (postHeadOctets ++ bytes "hello")
        [.requestHead postReq (.length 5), .content (bytes "hello"), .endBody []]) :=
    h5.lower' (offered_of_report (side := .request)
      (cut := [.requestHead postReq (.length 5), .content (bytes "hello"), .endBody []])
      (ins := [.requestHead postReq (.length 5), .content (bytes "hello"), .endBody []])
      (more := []) (.inr ⟨rdA3, a3_read⟩) rfl rfl (by decide +kernel) rfl rfl)
      stepA3 rfl
  have h7 : Driven demo serverConfig refDec (a4, none) (reqWire [] []) :=
    h6.next' (side := .request) (rest := []) rfl (by simp [reqWire]) (by decide +kernel)
      (feeds_of_report
        (cut := [.requestHead postReq (.length 5), .content (bytes "hello"), .endBody []])
        (by decide +kernel) rfl) rfl
  exact ((((h7.other rfl stepA4).other rfl stepA5).other rfl stepA6).other rfl stepA7).other rfl
    stepA8

/-- The final response of Run A on the wire. -/
def finalOctets : Bytes :=
  bytes "HTTP/1.1 200 OK\r\nContent-Length: 2\r\nConnection: close\r\n\r\nok"

/-- What Run A wrote, read back by a client's reference decoder that sent the
request: the 100, then the final response with its content, after which the
client closes. -/
theorem realA_read_back :
    (refDec.read clientConfig (.response postReq.method postReq.headers)
      (bytes "HTTP/1.1 100 \r\n\r\n" ++ finalOctets) .open).events =
        [.responseHead continueResponse .none] ∧
    (refDec.read clientConfig (.response postReq.method postReq.headers)
      (bytes "HTTP/1.1 100 \r\n\r\n" ++ finalOctets) .open).stop = some (.next finalOctets) ∧
    (refDec.read clientConfig (.response postReq.method postReq.headers) finalOctets .open).events =
        [.responseHead okClose (.length 2), .content (bytes "ok"), .endBody []] ∧
    (refDec.read clientConfig (.response postReq.method postReq.headers) finalOctets .open).stop =
        some .close :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## Run B on the wire -/

/-- A request whose first field line starts with a space (RFC 9112 2.2). -/
def badOctets : Bytes := bytes "GET / HTTP/1.1\r\n Host: a\r\n\r\n"

/-- Run B from the wire: the decoder rejects the head, the engine takes the
rejection and answers 400 on `drive`, and the transport reports delivery. -/
theorem realB : Driven demo serverConfig refDec (b3, none)
    (reqWire badOctets [.rejectedHead .malformed (bytes "GET")]) := by
  have h0 : Driven demo serverConfig refDec (b0, none) ⟨[], .open, none, []⟩ := .start true none
  have h1 : Driven demo serverConfig refDec (b0, none) ⟨badOctets, .open, none, []⟩ :=
    h0.arrive' badOctets rfl rfl
  have h2 : Driven demo serverConfig refDec (b1, none)
      (reqWire badOctets [.rejectedHead .malformed (bytes "GET")]) :=
    h1.lower' (offered_of_report (side := .request)
      (cut := [.rejectedHead .malformed (bytes "GET")])
      (ins := [.rejectedHead .malformed (bytes "GET")]) (more := []) (.inl rfl) rfl rfl
      (by decide +kernel) rfl rfl) stepB0 rfl
  exact (h2.other rfl stepB1).other rfl stepB2

/-- The 400 of Run B, read back by a client's reference decoder: an empty
response, after which the client closes. -/
theorem realB_read_back :
    (refDec.read clientConfig (.response (bytes "GET") [])
      (bytes "HTTP/1.1 400 \r\nContent-Length: 0\r\nConnection: close\r\n\r\n") .open).events =
        [.responseHead r400 (.length 0)] ∧
    (refDec.read clientConfig (.response (bytes "GET") [])
      (bytes "HTTP/1.1 400 \r\nContent-Length: 0\r\nConnection: close\r\n\r\n") .open).stop =
        some .close :=
  ⟨by decide +kernel, by decide +kernel⟩

/-! ## Run C on the wire -/

/-- The response of Run C. -/
def okOctets : Bytes := bytes "HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok"

/-- The lower layer's position in the response to the GET of Run C. -/
def respWire (input : Bytes) (taken : List Input) : Wire :=
  ⟨input, .open, some (.response getReq.method getReq.headers), taken⟩

/-- Run C from the wire: the application's request is written; the response
arrives and its head, content and end are taken; the message hands over; the
application closes. -/
theorem realC : Driven demo clientConfig refDec (c6, none) (respWire [] []) := by
  have h0 : Driven demo clientConfig refDec (c0, none) ⟨[], .open, none, []⟩ := .start false none
  have h1 : Driven demo clientConfig refDec (c1, none) ⟨[], .open, none, []⟩ :=
    h0.other rfl stepC0
  have h2 : Driven demo clientConfig refDec (c1, none) ⟨okOctets, .open, none, []⟩ :=
    h1.arrive' okOctets rfl rfl
  have h3 : Driven demo clientConfig refDec (c2, none)
      (respWire okOctets [.responseHead ok2 (.length 2)]) :=
    h2.lower' (offered_of_report (side := .response getReq.method getReq.headers)
      (cut := [.responseHead ok2 (.length 2), .content (bytes "ok"), .endBody []])
      (ins := [.responseHead ok2 (.length 2), .content (bytes "ok"), .endBody []])
      (more := [.content (bytes "ok"), .endBody []]) (.inl rfl) rfl rfl (by decide +kernel)
      rfl rfl) stepC1 rfl
  have h4 : Driven demo clientConfig refDec (c3, none)
      (respWire okOctets [.responseHead ok2 (.length 2), .content (bytes "ok")]) :=
    h3.lower' (offered_of_report (side := .response getReq.method getReq.headers)
      (cut := [.responseHead ok2 (.length 2), .content (bytes "ok"), .endBody []])
      (ins := [.responseHead ok2 (.length 2), .content (bytes "ok"), .endBody []])
      (more := [.endBody []]) (.inr ⟨rdC, c2_read⟩) rfl rfl (by decide +kernel) rfl rfl)
      stepC2 rfl
  have h5 : Driven demo clientConfig refDec (c4, none)
      (respWire okOctets [.responseHead ok2 (.length 2), .content (bytes "ok"), .endBody []]) :=
    h4.lower' (offered_of_report (side := .response getReq.method getReq.headers)
      (cut := [.responseHead ok2 (.length 2), .content (bytes "ok"), .endBody []])
      (ins := [.responseHead ok2 (.length 2), .content (bytes "ok"), .endBody []])
      (more := []) (.inr ⟨rdC3, c3_read⟩) rfl rfl (by decide +kernel) rfl rfl)
      stepC3 rfl
  have h6 : Driven demo clientConfig refDec (c4, none) (respWire [] []) :=
    h5.next' (side := .response getReq.method getReq.headers) (rest := []) rfl
      (by simp [respWire]) (by decide +kernel)
      (feeds_of_report
        (cut := [.responseHead ok2 (.length 2), .content (bytes "ok"), .endBody []])
        (by decide +kernel) rfl) rfl
  exact (h6.other rfl stepC4).other rfl stepC5

/-- The request of Run C, read back by a server's reference decoder. -/
theorem realC_read_back :
    (refDec.read serverConfig .request (bytes "GET / HTTP/1.1\r\nHost: a\r\n\r\n") .open).events =
        [.requestHead getReq .none] ∧
    (refDec.read serverConfig .request (bytes "GET / HTTP/1.1\r\nHost: a\r\n\r\n") .open).stop =
        some (.next []) :=
  ⟨by decide +kernel, by decide +kernel⟩

/-! ## Run D: one chunked request in two cuts -/

/-- A chunked request (RFC 9112 7.1). -/
def chunkedReq : Request :=
  { method := bytes "POST", target := .origin (bytes "/") none, version := ⟨1, 1⟩,
    headers := [⟨bytes "Host", bytes "a"⟩, ⟨bytes "Transfer-Encoding", bytes "chunked"⟩],
    content := [], codings := [], trailers := [], hostInfo := some (bytes "a") }

/-- Its head. -/
def chunkedHeadOctets : Bytes :=
  bytes "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n"

/-- Its body: `hello` and ` world` in two chunks, the last chunk, no trailers. -/
def chunkedBodyOctets : Bytes := bytes "5\r\nhello\r\n6\r\n world\r\n0\r\n\r\n"

/-- The head input of the chunked request. -/
def headD : Input := .requestHead chunkedReq (.chunked [])

def d0 : State := initial true none
def d1 : State := receiveRequest d0 chunkedReq (.chunked []) true
def rdD : Receiving := { exchange := exchange d0 chunkedReq (.chunked []) true, kind := .chunked [] }

/-- The reading position after `n` octets of content. -/
def rdDn (n : Nat) : Receiving := { rdD with count := n }

theorem d1_read : d1.read = .body rdD := rfl

theorem persists_chunkedReq : Persists chunkedReq.version chunkedReq.headers true := by
  unfold Persists; rw [ite_eq_right (by decide), ite_eq_left (by decide)]

theorem stepD0 : demo.take (d0, none) headD = some ((d1, none), .silent) := by
  have hmv : ∀ t, Move demoCfg demoFacts d0 headD t → t = d1 := by
    intro t hm
    obtain ⟨p, hp, rfl⟩ := move_requestHead hm
    rw [persists_unique hp persists_chunkedReq (.inl (by decide))]
    rfl
  refine engine_step (fun o' t' h => ?_) (.move _ _ _ rfl (.serverHead d0 chunkedReq (.chunked [])
    true rfl rfl rfl rfl rfl persists_chunkedReq (by decide) (by decide) rfl)) ?_
  · obtain ⟨ho, _, hm⟩ := transition_move h (by decide) (by decide)
    exact ⟨ho, hmv t' hm⟩
  · intro outs hn
    rw [newWrites_unique hn (newWrites_of_append (outs := []) (by rfl))]
    exact .nil _

/-! ### The first cut: all the octets at once, the content as reported -/

def p1 : State := dataState d1 rdD (bytes "hello world")
def e1 : State := finishReceive (active p1) (rdDn 11) []

theorem realD1 : Driven demo serverConfig refDec (e1, none) (reqWire [] []) := by
  have h0 : Driven demo serverConfig refDec (d0, none) ⟨[], .open, none, []⟩ := .start true none
  have h1 : Driven demo serverConfig refDec (d0, none)
      ⟨chunkedHeadOctets ++ chunkedBodyOctets, .open, none, []⟩ :=
    h0.arrive' (chunkedHeadOctets ++ chunkedBodyOctets) rfl rfl
  have h2 : Driven demo serverConfig refDec (d1, none)
      (reqWire (chunkedHeadOctets ++ chunkedBodyOctets) [headD]) :=
    h1.lower' (offered_of_report (side := .request)
      (cut := [.requestHead chunkedReq (.chunked []), .content (bytes "hello world"), .endBody []])
      (ins := [headD, .content (bytes "hello world"), .endBody []])
      (more := [.content (bytes "hello world"), .endBody []]) (.inl rfl) rfl rfl
      (by decide +kernel) rfl rfl) stepD0 rfl
  have h3 : Driven demo serverConfig refDec (p1, none)
      (reqWire (chunkedHeadOctets ++ chunkedBodyOctets) [headD, .content (bytes "hello world")]) :=
    h2.lower' (offered_of_report (side := .request)
      (cut := [.requestHead chunkedReq (.chunked []), .content (bytes "hello world"), .endBody []])
      (ins := [headD, .content (bytes "hello world"), .endBody []])
      (more := [.endBody []]) (.inr ⟨rdD, d1_read⟩) rfl rfl (by decide +kernel) rfl rfl)
      (take_content d1_read rfl ⟨by decide, trivial⟩ (by unfold QueueFits; decide)) rfl
  have h4 : Driven demo serverConfig refDec (e1, none)
      (reqWire (chunkedHeadOctets ++ chunkedBodyOctets)
        [headD, .content (bytes "hello world"), .endBody []]) :=
    h3.lower' (offered_of_report (side := .request)
      (cut := [.requestHead chunkedReq (.chunked []), .content (bytes "hello world"), .endBody []])
      (ins := [headD, .content (bytes "hello world"), .endBody []])
      (more := []) (.inr ⟨rdDn 11, rfl⟩) rfl rfl (by decide +kernel) rfl rfl)
      (take_endBody (rd := rdDn 11) rfl rfl trivial rfl (by unfold QueueFits; decide)) rfl
  exact h4.next' (side := .request) (rest := []) rfl (by simp [reqWire]) (by decide +kernel)
    (feeds_of_report
      (cut := [.requestHead chunkedReq (.chunked []), .content (bytes "hello world"), .endBody []])
      (by decide +kernel) rfl) rfl

/-! ### The second cut: two segments that split a chunk, three pieces -/

/-- The first segment: the head and the first three octets of the first chunk. -/
def segment1 : Bytes := chunkedHeadOctets ++ bytes "5\r\nhel"

/-- The second segment: the rest. `segment1 ++ segment2` are the octets of the
first cut. -/
def segment2 : Bytes := bytes "lo\r\n6\r\n world\r\n0\r\n\r\n"

theorem segments_same : segment1 ++ segment2 = chunkedHeadOctets ++ chunkedBodyOctets := by
  decide +kernel

def q1 : State := dataState d1 rdD (bytes "hel")
def q2 : State := dataState q1 (rdDn 3) (bytes "lo wor")
def q3 : State := dataState q2 (rdDn 9) (bytes "ld")
def e2 : State := finishReceive (active q3) (rdDn 11) []

/-- The content of the request in the pieces the engine takes in the second
cut. -/
def cut2 : List Event :=
  [.requestHead chunkedReq (.chunked []), .content (bytes "hel"), .content (bytes "lo wor"),
    .content (bytes "ld"), .endBody []]

/-- The inputs of `cut2`. -/
def ins2 : List Input :=
  [headD, .content (bytes "hel"), .content (bytes "lo wor"), .content (bytes "ld"), .endBody []]

theorem realD2 : Driven demo serverConfig refDec (e2, none) (reqWire [] []) := by
  have h0 : Driven demo serverConfig refDec (d0, none) ⟨[], .open, none, []⟩ := .start true none
  have h1 : Driven demo serverConfig refDec (d0, none) ⟨segment1, .open, none, []⟩ :=
    h0.arrive' segment1 rfl rfl
  -- the report on the first segment: the head and `hel`
  have h2 : Driven demo serverConfig refDec (d1, none) (reqWire segment1 [headD]) :=
    h1.lower' (offered_of_report (side := .request)
      (cut := [.requestHead chunkedReq (.chunked []), .content (bytes "hel")])
      (ins := [headD, .content (bytes "hel")]) (more := [.content (bytes "hel")]) (.inl rfl) rfl
      rfl (by decide +kernel) rfl rfl) stepD0 rfl
  have h3 : Driven demo serverConfig refDec (q1, none)
      (reqWire segment1 [headD, .content (bytes "hel")]) :=
    h2.lower' (offered_of_report (side := .request)
      (cut := [.requestHead chunkedReq (.chunked []), .content (bytes "hel")])
      (ins := [headD, .content (bytes "hel")]) (more := []) (.inr ⟨rdD, d1_read⟩) rfl rfl
      (by decide +kernel) rfl rfl)
      (take_content d1_read rfl ⟨by decide, trivial⟩ (by unfold QueueFits; decide)) rfl
  have h4 : Driven demo serverConfig refDec (q1, none)
      (reqWire (segment1 ++ segment2) [headD, .content (bytes "hel")]) :=
    h3.arrive' segment2 rfl rfl
  -- the report on both segments holds `hello world` as one event: the inputs
  -- taken are no prefix of it, and the lower layer offers the rest in any cut
  have h5 : Driven demo serverConfig refDec (q2, none)
      (reqWire (segment1 ++ segment2) [headD, .content (bytes "hel"), .content (bytes "lo wor")]) :=
    h4.lower' (offered_of_report (side := .request) (cut := cut2) (ins := ins2)
      (more := [.content (bytes "ld"), .endBody []]) (.inr ⟨rdDn 3, rfl⟩) rfl rfl
      (by decide +kernel) rfl rfl)
      (take_content (rd := rdDn 3) rfl rfl ⟨by decide, trivial⟩ (by unfold QueueFits; decide)) rfl
  have h6 : Driven demo serverConfig refDec (q3, none)
      (reqWire (segment1 ++ segment2)
        [headD, .content (bytes "hel"), .content (bytes "lo wor"), .content (bytes "ld")]) :=
    h5.lower' (offered_of_report (side := .request) (cut := cut2) (ins := ins2)
      (more := [.endBody []]) (.inr ⟨rdDn 9, rfl⟩) rfl rfl (by decide +kernel) rfl rfl)
      (take_content (rd := rdDn 9) rfl rfl ⟨by decide, trivial⟩ (by unfold QueueFits; decide)) rfl
  have h7 : Driven demo serverConfig refDec (e2, none) (reqWire (segment1 ++ segment2) ins2) :=
    h6.lower' (offered_of_report (side := .request) (cut := cut2) (ins := ins2)
      (more := []) (.inr ⟨rdDn 11, rfl⟩) rfl rfl (by decide +kernel) rfl rfl)
      (take_endBody (rd := rdDn 11) rfl rfl trivial rfl (by unfold QueueFits; decide)) rfl
  exact h7.next' (side := .request) (rest := []) rfl (by simp [reqWire, ins2])
    (by decide +kernel) (feeds_of_report (cut := cut2) (by decide +kernel) rfl) rfl

/-- The reports the second cut was driven from: on the first segment the
decoder reports `hel`; on both, `hello world` as one event. The earlier report
is no prefix of the later one. -/
theorem realD_reports :
    (refDec.read serverConfig .request segment1 .open).events =
      [.requestHead chunkedReq (.chunked []), .content (bytes "hel")] ∧
    (refDec.read serverConfig .request (segment1 ++ segment2) .open).events =
      [.requestHead chunkedReq (.chunked []), .content (bytes "hello world"), .endBody []] ∧
    ¬ (refDec.read serverConfig .request segment1 .open).events <+:
      (refDec.read serverConfig .request (segment1 ++ segment2) .open).events := by
  have h1 : (refDec.read serverConfig .request segment1 .open).events =
      [.requestHead chunkedReq (.chunked []), .content (bytes "hel")] := by decide +kernel
  have h2 : (refDec.read serverConfig .request (segment1 ++ segment2) .open).events =
      [.requestHead chunkedReq (.chunked []), .content (bytes "hello world"), .endBody []] := by
    decide +kernel
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  decide

/-- Both cuts end in the same engine state apart from how the application's
queue cuts the content, and the application gets the same content octets. -/
theorem realD_same :
    e1.user = [.requestHead 0 chunkedReq, .content 0 (bytes "hello world"), .endMessage 0 []] ∧
    e2.user = [.requestHead 0 chunkedReq, .content 0 (bytes "hel"), .content 0 (bytes "lo wor"),
      .content 0 (bytes "ld"), .endMessage 0 []] ∧
    bytes "hel" ++ bytes "lo wor" ++ bytes "ld" = bytes "hello world" ∧
    { e2 with user := [] } = { e1 with user := [] } :=
  ⟨rfl, rfl, by decide, by decide +kernel⟩

/-! ## The runs together -/

/-- Delivery through the real codec is not vacuous: each run is driven from
wire octets through the reference decoder, by calls the engine accepted, and
what it wrote is what the reference encoder writes, read back by the reference
decoder of the other side. -/
theorem http1_real_delivery :
    -- Run A: the request reaches the application; 100 is queued before the
    -- content arrives; the responses are written and read back
    (Driven demo serverConfig refDec (a9, none) (reqWire [] []) ∧
      a2.transport = [.writeResponse continueResponse .none] ∧
      a4.user = [.requestHead 0 postReq, .content 0 (bytes "hello"), .endMessage 0 []] ∧
      a8.transport = [.writeResponse continueResponse .none, .writeResponse okClose (.length 2),
        .data (bytes "ok"), .finish [], .halfClose] ∧
      refEnc.message .none (refEnc.response (respCtx dflt) continueResponse .none false) [] [] =
        some (bytes "HTTP/1.1 100 \r\n\r\n") ∧
      refEnc.message (.length 2) (refEnc.response (respCtx e6) okClose (.length 2) true)
        [bytes "ok"] [] = some finalOctets ∧
      (refDec.read clientConfig (.response postReq.method postReq.headers)
        (bytes "HTTP/1.1 100 \r\n\r\n" ++ finalOctets) .open).events =
          [.responseHead continueResponse .none] ∧
      (refDec.read clientConfig (.response postReq.method postReq.headers)
        (bytes "HTTP/1.1 100 \r\n\r\n" ++ finalOctets) .open).stop = some (.next finalOctets) ∧
      (refDec.read clientConfig (.response postReq.method postReq.headers) finalOctets .open).events =
        [.responseHead okClose (.length 2), .content (bytes "ok"), .endBody []]) ∧
    -- Run B: the malformed request is answered 400, and the 400 reads back
    (Driven demo serverConfig refDec (b3, none)
        (reqWire badOctets [.rejectedHead .malformed (bytes "GET")]) ∧
      b2.transport = [.writeResponse r400 (.length 0), .halfClose] ∧
      refEnc.message (.length 0) (refEnc.response (respCtx eB) r400 (.length 0) true) [] [] =
        some (bytes "HTTP/1.1 400 \r\nContent-Length: 0\r\nConnection: close\r\n\r\n") ∧
      (refDec.read clientConfig (.response (bytes "GET") [])
        (bytes "HTTP/1.1 400 \r\nContent-Length: 0\r\nConnection: close\r\n\r\n") .open).events =
          [.responseHead r400 (.length 0)]) ∧
    -- Run C: the request is written and reads back; the response reaches the
    -- application
    (Driven demo clientConfig refDec (c6, none) (respWire [] []) ∧
      c1.transport = [.writeRequest getReq .none] ∧
      refEnc.message .none (refEnc.request reqCtx getReq .none) [] [] =
        some (bytes "GET / HTTP/1.1\r\nHost: a\r\n\r\n") ∧
      (refDec.read serverConfig .request (bytes "GET / HTTP/1.1\r\nHost: a\r\n\r\n") .open).events =
        [.requestHead getReq .none] ∧
      c4.user = [.responseHead 0 ok2 200, .content 0 (bytes "ok"), .endMessage 0 []]) ∧
    -- Run D: the same octets in two cuts, the same content to the application
    (Driven demo serverConfig refDec (e1, none) (reqWire [] []) ∧
      Driven demo serverConfig refDec (e2, none) (reqWire [] []) ∧
      segment1 ++ segment2 = chunkedHeadOctets ++ chunkedBodyOctets ∧
      e1.user = [.requestHead 0 chunkedReq, .content 0 (bytes "hello world"), .endMessage 0 []] ∧
      e2.user = [.requestHead 0 chunkedReq, .content 0 (bytes "hel"), .content 0 (bytes "lo wor"),
        .content 0 (bytes "ld"), .endMessage 0 []] ∧
      { e2 with user := [] } = { e1 with user := [] }) :=
  ⟨⟨realA, rfl, rfl, rfl, continue_wire, final_wire, realA_read_back.1, realA_read_back.2.1,
      realA_read_back.2.2.1⟩,
    ⟨realB, rfl, error_wire, realB_read_back.1⟩,
    ⟨realC, rfl, request_wire, realC_read_back.1, rfl⟩,
    ⟨realD1, realD2, segments_same, realD_same.1, realD_same.2.1, realD_same.2.2.2⟩⟩

/-- Each driven run is a `Fed` derivation of the spec, by the engine's own
accepted calls (`Driven.fed`, with the obligations `http1_joint` gives). -/
theorem http1_real_fed :
    Fed demoCfg demoFacts serverConfig refDec a9 (reqWire [] []) ∧
    Fed demoCfg demoFacts serverConfig refDec b3
      (reqWire badOctets [.rejectedHead .malformed (bytes "GET")]) ∧
    Fed demoCfg demoFacts clientConfig refDec c6 (respWire [] []) ∧
    Fed demoCfg demoFacts serverConfig refDec e1 (reqWire [] []) ∧
    Fed demoCfg demoFacts serverConfig refDec e2 (reqWire [] []) :=
  ⟨(realA.fed (http1_joint_server demoCfg demoFacts demoSf).2.1).1,
    (realB.fed (http1_joint_server demoCfg demoFacts demoSf).2.1).1,
    (realC.fed (http1_joint_client demoCfg demoFacts demoSf).2.1).1,
    (realD1.fed (http1_joint_server demoCfg demoFacts demoSf).2.1).1,
    (realD2.fed (http1_joint_server demoCfg demoFacts demoSf).2.1).1⟩

#print axioms realA
#print axioms realA_read_back
#print axioms realB
#print axioms realB_read_back
#print axioms realC
#print axioms realC_read_back
#print axioms realD1
#print axioms realD2
#print axioms realD_reports
#print axioms realD_same
#print axioms http1_real_delivery
#print axioms http1_real_fed

end HttpSpec.Interface
