import Http1Engine.Effect.Overrun.Table

/-! # What a request puts out -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRules Http1EngineRuns
open Http1EngineLengthBody (bind_eq_ok usub_ok)
open Http1EngineRules (request_allowed_true send_took)

set_option autoImplicit false

namespace Http1Timeout

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

private theorem request_encoded {head line room kind wait ctx out}
    (run : rules.Http1.encode_request aR aM cB hH kK cC s head line room kind wait ctx =
      ok (out, next)) : ∃ e, next = { s with encoder := e } := by
  cases (encode_request_iff ..).mp run <;> grind only

private theorem Paired.took {info number r} (paired : Paired s)
    (allowed : connection.Rules.request_allowed s.rules = ok true)
    (run : connection.Rules.send_request s.rules info = ok (number, r)) :
    number = some s.rules.next_number ∧ Http1EngineRules.Took s.rules r info :=
  send_took paired.start (request_allowed_true allowed).2.2.2 paired.next run

private theorem started {number kind wait expects}
    (run : rules.Http1.start_request_body aR aM cB hH kK cC s number kind wait expects = ok next) :
    Fits s next 0 0 := by
  cases (start_request_body_iff ..).mp run <;> grind only [Fits]

theorem request_fits {head line room kind wait ctx done}
    (paired : s.rules.stop_requests = false → Paired s)
    (run : rules.Http1.client_request aR aM cB hH kK cC s head line room kind wait ctx =
      ok (done, next)) : Fits s next 0 1 := by
  cases (client_request_iff ..).mp run
  case overrun =>
    obtain ⟨_, rfl⟩ := request_encoded aR aM cB hH kK cC ‹_›
    have allowed := ‹connection.Rules.request_allowed _ = _›
    cases ((paired (request_allowed_true allowed).1).took allowed ‹_›).1
  case insertNone =>
    obtain ⟨_, rfl⟩ := request_encoded aR aM cB hH kK cC ‹_›
    have allowed := ‹connection.Rules.request_allowed _ = _›
    have paired := paired (request_allowed_true allowed).1
    obtain ⟨number, took⟩ := paired.took allowed ‹_›
    cases number
    have row := ‹rules.Http1.insert _ _ _ _ _ _ _ _ _ = _›
    exact absurd rfl (paired.inserts aR aM cB hH kK cC row rfl rfl took)
  case sent =>
    rename_i insert _ start send _
    split at start <;>
      grind only [Fits, → request_encoded, → insert_fits, active_eq, ok.injEq, → send_fits, → started]
  all_goals grind only [Fits, → request_encoded]

end Http1Timeout
