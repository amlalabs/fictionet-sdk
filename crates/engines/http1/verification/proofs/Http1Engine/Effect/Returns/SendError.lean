import Http1Engine.PublicReturns
import Http1Engine.Effect.Returns.ErrorHead
import Http1Engine.Effect.Http1.RetryResponseCases
import Http1Engine.Effect.Http1.RetryQueueResponse

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EngineReturns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable (s : Http1 B H K C HEAD LINES PENDING USER WIRE)

open Http1EnginePorts Http1EngineRuns
open fictionet_core.byte_stream.octets

variable {s}

private theorem send_prefix (held : RetryQueues s) (empty : Bool) (pfx : Short) :
    ∃ next, (if empty then ok s else rules.Http1.send aR aM cB hH kK cC s (.Octets (.Short pfx) false)) =
      ok next ∧ RetryQueues next ∧ next.rules = s.rules := by
  cases empty
  case true => exact ⟨_, rfl, held, rfl⟩
  obtain ⟨_, sent⟩ := send_returns aR aM cB hH kK cC held (.Octets (.Short pfx) false)
  exact ⟨_, sent, send_retryQueues aR aM cB hH kK cC held sent,
    (send_core aR aM cB hH kK cC _ _ _ sent).1.rules⟩

theorem send_error_returns (ops : Supplied aR aM cB hH kK cC) (held : RetryQueues s)
    {info : connection.Info} (oldest : connection.Rules.oldest s.rules = ok (some info)) :
    Returns (rules.Http1.send_error aR aM cB hH kK cC s info) := by
  simp only [Returns, send_error_iff]
  cases err : info.error with
  | none => exact ⟨_, .noError err rfl⟩
  | some pair =>
    obtain ⟨reason, status⟩ := pair
    have get := TableProofs.get_spec s.exchanges s.oldest
    generalize (s.exchanges.rows.val[s.oldest.val]?).bind TableProofs.valueOf = record at get
    cases record with
    | none => exact ⟨_, .noExchange _ _ err get rfl⟩
    | some req =>
      obtain ⟨date, today⟩ := date_returns aR aM cB hH kK cC ops.date s
      let kind : fictionet_proto_http1.http1.head.BodyKind :=
        match info.asked with | .Head => .None | _ => .Length 0#u64
      have calls := RetryCalls.of_callbacks hH kK ops.head ops.knowledge
      obtain ⟨⟨payload, e⟩, built⟩ := error_head_returns kK calls s.encoder req.request date
        info.received status kind
      cases payload with
      | none =>
        have queues : RetryQueues { s with encoder := e, overrun := true } := held
        obtain ⟨_, closed⟩ := close_returns aR aM cB hH kK cC queues
        exact ⟨_, .encodeNone _ _ _ _ _ err get today built closed⟩
      | some parts =>
        obtain ⟨pfx, head⟩ := parts
        obtain ⟨empty, check⟩ : Returns (Short.is_empty pfx) := ⟨_, rfl⟩
        have before : RetryQueues { s with encoder := e } := held
        obtain ⟨mid, sent, queues, same⟩ := send_prefix aR aM cB hH kK cC before empty pfx
        obtain ⟨_, removed⟩ := Response.remove (r := mid.rules) (info := info) (by rw [same]; exact oldest)
        obtain ⟨f⟩ := Response.start_final aR aM cB hH kK cC queues removed true
          (match info.asked with | .Connect => true | _ => false) kind true (.Short head)
        exact ⟨_, .commit _ _ _ _ _ _ _ _ _ _ _ mid.rules.first _ err get today built check sent rfl
          f.sent f.resume f.dropped f.started⟩

end Http1EngineReturns
