import Http1Engine.Effect.Http1.RetryOfferValues
import Http1Engine.Effect.Http1.RetryWriterCommand

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (Ok ok_eq_ok bind_eq_ok)
open Http1EngineRuns

set_option autoImplicit false

namespace Http1EnginePorts

variable {B : Type} {origin : Origin B} {H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

namespace WriterSafe

theorem exposeFields {absolute}
    (run : rules.Http1.expose_request_fields aR aM cB hH kK cC s absolute = ok next)
    (count : s.decoder.fields.val ≤ LINES.val) :
    Observed origin s → Observed origin next := by
  cases (expose_request_fields_iff aR aM cB hH kK cC _ _ _).mp run <;>
    have same := expose_overrun aR aM cB hH kK cC count run <;>
    grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady]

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
    have clean := Replied.clean p.hinfo.error_eq
    have count : s1.decoder.fields.val ≤ LINES.val := by simpa using packed.count
    grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady, → PendingFits.receive, → (@insert B origin), → (@exposeFields B origin), → (@active B origin),
      → (@emit B origin), ok.injEq]
  all_goals
    have received := (show ServerHeadPrefix aR aM cB hH kK cC s from by assumption).hrr
    have clean := Replied.clean (show ServerHeadPrefix aR aM cB hH kK cC s from by assumption).hinfo.error_eq
    grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady, → PendingFits.receive, → (@insert B origin)]

private theorem _root_.Http1EngineRuns.ServerRejectedPrefix.replied {err}
    (p : ServerRejectedPrefix aR aM cB hH kK cC s err) : Replied p.info := by
  have status := p.hst
  rw [error_status_eq, ok.injEq] at status
  simp [Replied, p.hinfo.error_eq, ← status]

theorem serverRejected {err}
    (run : rules.Http1.server_rejected aR aM cB hH kK cC s err = ok next)
    (packed : Offer.Packed s.decoder.rows.val s.decoder.fields.val HEAD.val) :
    Observed origin s → Observed origin next := by
  cases (server_rejected_iff aR aM cB hH kK cC _ _ _).mp run
  case inserted p _ _ _ _ _ _ _ _ row _ _ =>
    have fits := Offer.received aR aM cB hH kK cC packed p.hreq
    have save := Offers.record fits row
    have received := p.hrr
    have right := p.replied
    grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady, → PendingFits.receive, → (@insert B origin), → (@emit B origin)]
  all_goals
    have received := (show ServerRejectedPrefix aR aM cB hH kK cC s err from by assumption).hrr
    have right := (show ServerRejectedPrefix aR aM cB hH kK cC s err from by assumption).replied
    grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady, → PendingFits.receive, → (@insert B origin), → (@emit B origin),
      Http1EngineRules.rules_end_requests_eq, ok.injEq, PendingFits]

end WriterSafe
end Http1EnginePorts
