import Http1Satisfiable.Wire
import Http1Satisfiable.Capacity
import Http1Satisfiable.CodecCounterexample
import Http1Satisfiable.Retained
import Http1Satisfiable.Cuts
import Http1Satisfiable.Octets
import Http1Satisfiable.Joint

/-!
# HTTP/1 engine obligations and streaming runs

`http1_satisfiable`: one engine, `satEngine`, meets every field of
`Interface.Obligations` (`start`, `step`, `writes`, `accepts`, `consumes`) for
every configuration, application facts, sender facts, decoder configuration,
decoder and encoder; and the runs it makes meet the progress obligations of
`Live` (`InternalLive`, `ContinueLive`, `FinalLive`, `ErrorLive`,
`ClosureLive`). The same theorem checks the concrete requests and responses
against the protocol's sender and receiver relations, using the sender contexts
fixed by the engine state.

`http1_joint` (`Http1Satisfiable.Joint`) is the simultaneous witness of the
protocol and the engine: the reference codec meets every field of
`CodecObligations`, the engine writing through it meets every field of
`Obligations`, and `consumes` holds with its codec premise discharged.

The lower layer gives the content of a decoder's report in any cut (`Recut`
in `CodecFeeds`; RFC 9112 2.2, 6.3, 7.1), so `consumes` covers a decoder that
re-cuts content between reports. `Http1Satisfiable.Cuts` keeps the earlier
exact form: it implies the present one (`offered_of_exact`), it leaves a
segment reader stuck (`exact_feeds_reject_recut`), and every nonempty start of
an offered content input is offered too (`offered_shorter_cut`).

`http1_nonvacuous`: in those runs every progress obligation is discharged by
the engine acting while the connection is live, and the lower inputs reach
the application. The runs write through the reference encoder. Their inputs are
decoder events; `Http1Satisfiable.RealRuns` drives the same engine steps from
wire octets through the reference decoder (`http1_real_delivery`,
`http1_real_fed`), with a chunked request taken in two cuts. Accepted
calls preserve the configured bounds, in descriptors and in the content octets
of both queues (`QueueFits`, the second part of `http1_satisfiable`;
`calls_octets_bounded` for every engine that meets the obligations). The model
accepts the first head and blocks a full pipeline. `Http1Satisfiable.Octets`:
content beyond the octet budget stays below as pressure
(`large_content_is_blocked`), a piece that fits has room
(`content_cut_has_room`), and an engine with empty queues has room for every
head (`head_room`). The earlier descriptor-only bound held any number of
octets in one event (`descriptor_only_holds_any_octets`).

`http1_streaming_nonvacuous`: every finite chunked prefix can be accepted with
immediate application drains and no content retained in pending requests.
The old append-on-receive transition is rejected by every conforming engine
in `engine_rejects_legacy_retention`. Heads and trailer sections are bounded
by the decoder, not by this spec (the table at `QueueFits`).
-/

namespace HttpSpec.Interface

set_option autoImplicit false

theorem http1_satisfiable :
    (∀ (cfg : Config) (facts : ApplicationFacts) (sf : SendFacts)
      (dcfg : Http1Spec.Interface.DecoderConfig) (dec : Http1Spec.Interface.Decoder)
      (ε : Type) (enc : Http1Spec.Interface.Encoder ε),
      Obligations cfg facts sf dcfg dec enc (satEngine cfg facts sf enc)) ∧
    (∀ (cfg : Config) (facts : ApplicationFacts) (sf : SendFacts)
      (ε : Type) (enc : Http1Spec.Interface.Encoder ε) (st : State × Option ε),
      Calls (satEngine cfg facts sf enc) st → QueueFits cfg st.1) ∧
    Live runA ∧ Live runB ∧ Live runC ∧
    Http1Spec.ResponseSendRecommended (respCtx dflt) continueResponse
      (bytes "HTTP/1.1 100 \r\n\r\n") false ∧
    Http1Spec.ResponseSendRecommended (respCtx e6) { okClose with content := bytes "ok" }
      (bytes "HTTP/1.1 200 OK\r\nContent-Length: 2\r\nConnection: close\r\n\r\nok") true ∧
    Http1Spec.ResponseSendRecommended (respCtx eB) r400
      (bytes "HTTP/1.1 400 \r\nContent-Length: 0\r\nConnection: close\r\n\r\n") true ∧
    Http1Spec.RequestSendOk reqCtx getReq (bytes "GET / HTTP/1.1\r\nHost: a\r\n\r\n") ∧
    Http1Spec.RecvRequest Http1Spec.bigLimits Http1Spec.strictChoices
      (demoRequestHead postReq ++ bytes "hello") .open
      { postReq with content := bytes "hello" } []
      (Http1Spec.closeRequired Http1Spec.strictChoices Http1Spec.http11 postReq.headers) ∧
    Http1Spec.RecvResponse Http1Spec.strictChoices (bytes "GET")
      (demoResponseHead ok2 ++ bytes "ok") .open { ok2 with content := bytes "ok" } (.next []) :=
  ⟨fun cfg facts sf dcfg dec _ enc => satEngine_obligations cfg facts sf dcfg dec enc,
    fun cfg facts sf _ enc _ hc => satEngine_calls_fits cfg facts sf enc hc,
    runA_live, runB_live, runC_live, continue_sender, final_sender, error_sender,
    request_sender, post_receiver, response_receiver⟩

theorem http1_nonvacuous :
    -- InternalLive, ContinueLive: 100 sent on `drive`, while live
    ((runA.state 1).pending = [dflt] ∧ dflt.continueDue = true ∧
      (∃ t, Move demoCfg demoFacts (runA.state 1) .drive t) ∧ runA.input 1 = .drive ∧
      (runA.state 2).live = true ∧
      (∀ x ∈ (runA.state 2).pending, x.number = dflt.number → x.continueDue = false) ∧
      (runA.state 2).transport = [.writeResponse continueResponse .none]) ∧
    -- the request reaches the application
    (runA.state 4).user = [.requestHead 0 postReq, .content 0 (bytes "hello"), .endMessage 0 []] ∧
    -- FinalLive: the final response after 100 and the content, while live
    (e4 ∈ (runA.state 4).pending ∧ e4.sent100 = true ∧ e4.received = true ∧
      (runA.state 7).live = true ∧ (runA.state 7).pending = []) ∧
    -- ClosureLive: the announced close is carried out, while live
    ((runA.state 7).write = .body w7 ∧ w7.closing = true ∧
      (runA.state 8).write = .ended ∧ (runA.state 8).live = true) ∧
    -- ErrorLive: the diagnosed error is answered 400, while live
    (eB ∈ (runB.state 1).pending ∧ eB.error = some (.malformed, 400) ∧
      (runB.state 2).live = true ∧ (runB.state 2).pending = [] ∧
      (runB.state 2).transport = [.writeResponse r400 (.length 0), .halfClose] ∧
      r400.status = 400) ∧
    -- a client's response reaches the application
    ((runC.state 1).transport = [.writeRequest getReq .none] ∧
      (runC.state 4).user = [.responseHead 0 ok2 200, .content 0 (bytes "ok"), .endMessage 0 []]) := by
  obtain ⟨_, h1, h2, h3, h4, h5, h6, h7⟩ := runA_continue
  obtain ⟨f1, f2, f3, f4, f5, _⟩ := runA_final
  obtain ⟨c1, c2, c3, c4, _⟩ := runA_closure
  obtain ⟨b1, b2, b3, b4, b5, b6, _⟩ := runB_error
  obtain ⟨d1, d2, _, _⟩ := runC_delivered
  exact ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, runA_delivered, ⟨f1, f2, f3, f4, f5⟩, ⟨c1, c2, c3, c4⟩,
    ⟨b1, b2, b3, b4, b5, b6⟩, ⟨d1, d2⟩⟩

theorem http1_streaming_nonvacuous {ε : Type}
    (cfg : Config) (facts : ApplicationFacts) (sf : SendFacts)
    (dcfg : Http1Spec.Interface.DecoderConfig) (dec : Http1Spec.Interface.Decoder)
    (enc : Http1Spec.Interface.Encoder ε) (n : Nat) :
    ∃ st, ServerCalls (satEngine cfg facts sf enc) st ∧
      retainedRequestContent st.1 = 0 ∧ st.1.user = [] ∧ st.1.pending.length = 1 ∧
      ∃ rd, st.1.read = .body rd ∧ rd.count = n :=
  streaming_request_releases_content cfg facts sf dcfg dec enc
    (satEngine cfg facts sf enc) (satEngine_obligations cfg facts sf dcfg dec enc) n

#print axioms http1_streaming_nonvacuous
#print axioms http1_satisfiable
#print axioms http1_nonvacuous

end HttpSpec.Interface
