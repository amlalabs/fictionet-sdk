import Http1Engine.Effect.Http1.RetryRequestFacts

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

/-- Checks that still need a return proof after writing a request.
The body kind cannot change which of these checks is run. -/
def RequestFieldTests (s : Engine) (h : H) (line : rules.RequestLine) (room : B)
    (wait : Bool) (ctx : RequestContext) : Prop :=
  ∀ bytes method out back target first buf written data uri,
    hH.octets h = ok bytes →
    fields.part bytes line.method.start line.method.end = ok method →
    aM.as_mut room = ok (out, back) →
    fields.part bytes line.target.start line.target.end = ok target →
    Encoder.request_line kK s.encoder out method target line.version = ok (.Ok (), first, buf) →
    rules.write_fields hH kK first buf h = ok (true, written, data) →
    fields.part bytes ctx.target_uri.start ctx.target_uri.end = ok uri →
    WrittenTests written data (fun e headers => RequestFields kK e headers
      (ClientSendCtx.mk (target_uri := uri)
        (peer_is_11 := s.config.peer_known_11 || s.connection.peer11) (to_proxy := ctx.to_proxy)
        (server_wide := ctx.server_wide) (persistent := true) (waits_for_100 := wait)
        (server_rejected_higher_version := ctx.server_rejected_higher_version)))

theorem request_validation_iff_fields {h line room kind wait ctx}
    (heads : HeadCalls hH) (calls : Queries kK) :
    RequestValidation aM hH kK s h line room kind wait ctx ↔
      RequestFieldTests aM hH kK s h line room wait ctx := by
  constructor <;> intro all bytes method out back target first buf written data uri read meth view part
    started lines targetUri
  all_goals
    have zero := (Http1Bridge.Encoder.request_line_ok_inv kK started).2.1
    have clean := Sender.fields kK hH heads (Sender.empty (request_started kK started) zero) lines
    have step := all bytes method out back target first buf written data uri read meth view part started
      lines targetUri
  · refine (head_tests kK clean _ kind _ ?_).mp step
    exact fun e _ good indexed => request_facts kK calls e good indexed
  · refine (head_tests kK clean _ kind _ ?_).mpr step
    exact fun e _ good indexed => request_facts kK calls e good indexed

theorem encode_request_iff_fields {h line room kind wait ctx}
    (refs : ∀ b, ∃ bytes, aR.as_ref b = ok bytes)
    (writable : ∃ view, aM.as_mut room = ok view) (heads : HeadCalls hH) (calls : Queries kK) :
    (∃ result, rules.Http1.encode_request aR aM cB hH kK cC s h line room kind wait ctx = ok result) ↔
      RequestFieldTests aM hH kK s h line room wait ctx := by
  rw [encode_request_iff_validation aR aM cB hH kK cC refs writable heads,
    request_validation_iff_fields aM hH kK heads calls]

end Http1EnginePorts
