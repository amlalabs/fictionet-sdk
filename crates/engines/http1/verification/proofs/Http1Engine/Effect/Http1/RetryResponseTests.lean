import Http1Engine.Effect.Http1.RetryResponseFacts

open Aeneas Aeneas.Std Result fictionet_proto_http1 fictionet_engine_http1
open http1.encoder http1.send

set_option autoImplicit false

namespace Http1EnginePorts

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s : Http1 B H K C HEAD LINES PENDING USER WIRE}

open Sender

theorem Sender.response_clean (heads : HeadCalls hH)
    {initial first written e : Encoder K LINES} {out version status reason buf h data output}
    {addClose : Bool}
    (started : Encoder.status_line kK initial out version status reason = ok (.Ok (), first, buf))
    (lines : rules.write_fields hH kK first buf h = ok (true, written, data))
    (extra : if addClose then
        Encoder.field kK written data closeName closeValue = ok (.Ok (), e, output)
      else e = written ∧ output = data) : Clean e output := by
  have zero := (Http1Bridge.Encoder.status_line_ok_inv kK started).2.1
  have base := Sender.fields kK hH heads (Sender.empty (status_started kK started) zero) lines
  split at extra
  · exact Sender.field kK base extra
  · rw [extra.1, extra.2]
    exact base

/-- The exact encoder and output passed to head validation, including
the optional Connection field. -/
def ResponseFieldTests (s : Engine) (h : H) (response : rules.ResponseMessage) (room : B)
    (closes : Bool) : Prop :=
  ∀ octets out back reason first buf written data facts e output req info date ctx,
    hH.octets h = ok octets → aM.as_mut room = ok (out, back) →
    fields.part octets response.reason.start response.reason.end = ok reason →
    Encoder.status_line kK s.encoder out response.version response.status reason = ok (.Ok (), first, buf) →
    rules.write_fields hH kK first buf h = ok (true, written, data) →
    fields.facts_of hH h = ok facts →
    (if closes && !facts.connection.close then
      Encoder.field kK written data closeName closeValue = ok (.Ok (), e, output)
    else e = written ∧ output = data) →
    fictionet_core.table.Table.get s.exchanges s.oldest = ok (some req) →
    connection.Rules.oldest s.rules = ok (some info) →
    rules.Http1.date aR aM cB hH kK cC { s with encoder := e } = ok date →
    rules.response_context req.request octets response.context date closes info.received = ok ctx →
    WrittenTests e output (fun enc headers => ResponseTests kK enc headers ctx)

theorem response_validation_iff_fields {h response room closes}
    (heads : HeadCalls hH) (calls : Queries kK) :
    ResponseValidation aR aM cB hH kK cC s h response room closes ↔
      ResponseFieldTests aR aM cB hH kK cC s h response room closes := by
  constructor <;> intro all octets out back reason first buf written data facts e output req info date
    ctx read view part started lines checked extra item current today context
  all_goals
    have clean := response_clean hH kK heads started lines extra
    have step := all octets out back reason first buf written data facts e output req info date ctx
      read view part started lines checked extra item current today context
  · refine (head_tests kK clean _ response.kind _ ?_).mp step
    exact fun enc _ good indexed => response_facts kK calls enc good indexed
  · refine (head_tests kK clean _ response.kind _ ?_).mpr step
    exact fun enc _ good indexed => response_facts kK calls enc good indexed

theorem encode_response_iff_fields {h response room closes info facts}
    (refs : ∀ b, ∃ bytes, aR.as_ref b = ok bytes)
    (writable : ∃ view, aM.as_mut room = ok view) (heads : HeadCalls hH) (calls : Queries kK)
    (clock : ∀ c t, ∃ date, cC.date c t = ok date)
    (oldest : connection.Rules.oldest s.rules = ok (some info))
    (found : fields.facts_of hH h = ok facts) :
    (∃ result, rules.Http1.encode_response aR aM cB hH kK cC s h response room closes = ok result) ↔
      ResponseFieldTests aR aM cB hH kK cC s h response room closes := by
  rw [encode_response_iff_validation aR aM cB hH kK cC refs writable heads clock oldest found,
    response_validation_iff_fields aR aM cB hH kK cC heads calls]

end Http1EnginePorts
