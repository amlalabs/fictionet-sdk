import Http1Satisfiable.RunBC

/-!
# The HTTP/1 engine spec is satisfiable

`http1_satisfiable`: one engine, `satEngine`, meets every field of
`Interface.Obligations` (`start`, `step`, `writes`, `accepts`, `consumes`) for
every configuration, application facts, sender facts, decoder configuration,
decoder and encoder; and the runs it makes meet the progress obligations of
`Live` (`InternalLive`, `ContinueLive`, `FinalLive`, `ErrorLive`,
`ClosureLive`).

`http1_nonvacuous`: in those runs every progress obligation is discharged by
the engine acting while the connection is live, and the decoder's events reach
the application. The engine spec has no capacity obligation: what a peer can
make it hold (pipelined requests) is left to transport flow control, which
belongs to the provider.
-/

namespace HttpSpec.Interface

set_option autoImplicit false

theorem http1_satisfiable :
    (∀ (cfg : Config) (facts : ApplicationFacts) (sf : SendFacts)
      (dcfg : Http1Spec.Interface.DecoderConfig) (dec : Http1Spec.Interface.Decoder)
      (ε : Type) (enc : Http1Spec.Interface.Encoder ε),
      Obligations cfg facts sf dcfg dec enc (satEngine cfg facts sf enc)) ∧
    Live runA ∧ Live runB ∧ Live runC :=
  ⟨fun cfg facts sf dcfg dec _ enc => satEngine_obligations cfg facts sf dcfg dec enc,
    runA_live, runB_live, runC_live⟩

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

#print axioms http1_satisfiable
#print axioms http1_nonvacuous

end HttpSpec.Interface
