import Http1Engine.PublicReturns
import Http1Engine.Top.RetryHeads
import Http1Engine.Top.RetryChecks

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EngineReturns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable (s : Http1 B H K C HEAD LINES PENDING USER WIRE)

open Http1EnginePorts Http1EngineRuns

variable (ops : Supplied aR aM cB hH kK cC)
  (queues : RetryQueues s) (safe : WriterSafe s)

include ops queues safe in
theorem request_dispatch (h ctx method target version room kind wait) :
    ∃ after done, CommandStepRun aR aM cB hH kK cC s after
      (.Request h ctx method target version room kind wait) done := by
  have calls := RetryCalls.of_callbacks hH kK ops.head ops.knowledge
  rcases request_cases aR aM cB hH kK cC calls.heads s
      h ctx method target version room kind wait with active | early
  · apply (active_dispatch_iff aR aM cB hH kK cC queues active).mpr
    simp only [RetryHeadResult, RequestEncodingReturns]
    obtain ⟨⟨_, _⟩, encoded⟩ := encode_request_returns aR aM cB hH kK cC
      (s := s) (h := h) (line := rules.RequestLine.mk (method := method) (target := target) (version := version))
      (kind := kind) (wait := wait)
      (ctx := ctx) ops.read (ops.write room) calls.heads calls.fields calls.options
    exact ⟨_, _, encoded, fun _ => Http1EngineRules.slot_returns _ _ safe.1.1 safe.pending⟩
  · exact ⟨_, _, early⟩

include ops queues in
theorem response_dispatch (h ctx version status reason room kind drain) :
    ∃ after done, CommandStepRun aR aM cB hH kK cC s after
      (.Response h ctx version status reason room kind drain) done := by
  have calls := RetryCalls.of_callbacks hH kK ops.head ops.knowledge
  refine (response_cases aR aM cB hH kK cC calls.heads s
      h ctx version status reason room kind drain).elim (fun active => ?_) (fun early => ⟨_, _, early⟩)
  · apply (active_dispatch_iff aR aM cB hH kK cC queues active).mpr
    simp only [ActiveRetryHead] at active
    obtain ⟨server, write, oldest, read⟩ := active
    refine oldest.elim fun info first => ?_
    refine read.elim fun facts found => ?_
    have ready : Response.Ready aR aM hH cC s info facts h room :=
      { queues, refs := ops.read, writable := ops.write room, heads := calls.heads,
        clock := ops.date, first, found }
    simp only [RetryHeadResult]
    apply (Response.respond_iff_checks aR aM cB hH kK cC ready server write drain).mpr
    exact Response.checks aR aM cB hH kK cC ops.read (ops.write room) calls ops.date first found

end Http1EngineReturns
