import Http1Engine.Effect.Http1.RetryOfferValues
import Http1Engine.Effect.Http1.RetryWriterCommand

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (Ok ok_eq_ok bind_eq_ok)
open Http1EngineRuns

set_option autoImplicit false

namespace Http1EnginePorts

variable {origin : Origin}
variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

namespace WriterSafe

theorem exposeFields {absolute}
    (run : rules.Http1.expose_request_fields aR aM cB hH kK cC s absolute = ok next) :
    Observed origin s → Observed origin next := by
  cases (expose_request_fields_iff aR aM cB hH kK cC _ _ _).mp run <;> subst next <;> exact id

theorem serverHead (run : rules.Http1.server_head aR aM cB hH kK cC s = ok next)
    (packed : Offer.Packed s.decoder.rows.val s.decoder.fields.val HEAD.val) :
    Observed origin s → Observed origin next := by
  cases (server_head_iff aR aM cB hH kK cC _ _).mp run
  case accepted p _ _ s1 _ _ _ _ _ _ _ _ added read row _ _ _ _ _ =>
    have same : s1.decoder = s.decoder :=
      (http1_insert_sameCore aR aM cB hH kK cC _ _ _ _ _ added).1.decoder
    rw [← same] at packed
    have fits := Offer.received aR aM cB hH kK cC packed read
    have save := Offers.record fits row
    have received := p.hrr
    grind only [Observed, WriterSafe, ReaderSafe, Tracks, → PendingFits.receive, → (@insert origin), → (@exposeFields origin), → (@active origin),
      → (@emit origin), ok.injEq]
  all_goals
    have received := (show ServerHeadPrefix aR aM cB hH kK cC s from by assumption).hrr
    grind only [Observed, WriterSafe, ReaderSafe, Tracks, → PendingFits.receive, → (@insert origin)]

theorem serverRejected {err}
    (run : rules.Http1.server_rejected aR aM cB hH kK cC s err = ok next)
    (packed : Offer.Packed s.decoder.rows.val s.decoder.fields.val HEAD.val) :
    Observed origin s → Observed origin next := by
  cases (server_rejected_iff aR aM cB hH kK cC _ _ _).mp run
  case inserted p _ _ _ _ _ _ _ _ row _ _ =>
    have fits := Offer.received aR aM cB hH kK cC packed p.hreq
    have save := Offers.record fits row
    have received := p.hrr
    grind only [Observed, WriterSafe, ReaderSafe, Tracks, → PendingFits.receive, → (@insert origin), → (@emit origin)]
  all_goals
    have received := (show ServerRejectedPrefix aR aM cB hH kK cC s err from by assumption).hrr
    grind only [Observed, WriterSafe, ReaderSafe, Tracks, → PendingFits.receive, → (@insert origin), → (@emit origin),
      Http1EngineRules.rules_end_requests_eq, ok.injEq, PendingFits]

end WriterSafe
end Http1EnginePorts
