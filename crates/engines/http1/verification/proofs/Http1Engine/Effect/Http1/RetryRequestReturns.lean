import Http1Engine.Effect.Http1.RetryRequestTests
import Http1Engine.Effect.Http1.RetryKnownFields
import Http1Engine.Effect.Http1.RetryCombined
import Http1Engine.Effect.Http1.RetryConnectionOptions

open Aeneas Aeneas.Std Result fictionet_proto_http1 fictionet_engine_http1
open Http1Bridge http1.send
open CodecInputProofs (bind_total)

set_option autoImplicit false

namespace Http1EnginePorts

namespace Sender

variable {K : Type} (api : Knowledge K) {h : Headers} {src : Slice http1.lines.Row}
  {fs : List Http1Spec.Field}

theorem request_connection (calls : ConnectionQueries api) (k : K) (ctx : http1.send.ClientSendCtx)
    (chain : Chained h src fs) (count : h.count.val = fs.length) :
    ∃ b, http1.send.request_connection api k ctx h = ok b := by
  obtain ⟨_, check⟩ := connection_options api calls k chain
  have option := header_options chain
  simp only [http1.send.request_connection, Headers.lines, Headers.first, Head.lines_of_spec,
    Head.first_of_spec, check, lift, bind_ok]
  repeat' first
    | exact ⟨_, rfl⟩
    | refine bind_total _ _ (value_returns h _) (fun _ => ?_)
    | refine bind_total _ _ (combined chain count _ _) (fun _ => ?_)
    | refine bind_total _ _ (Te.returns _ _ _) ?_; rintro ⟨_, _, _⟩
    | refine bind_total _ _ (option _) (fun _ => ?_)
    | split

theorem request_fields {L : Usize} (calls : ConnectionQueries api) (e : http1.encoder.Encoder K L)
    (ctx : http1.send.ClientSendCtx) (chain : Chained h src fs) (count : h.count.val = fs.length) :
    RequestFields api e h ctx := by
  have tests (line : http1.start.RequestLine) : RequestTests api e.knowledge ctx line h := by
    intro _ _ _ _ _ _ _ _
    exact ⟨fields_ok h, request_connection api calls e.knowledge ctx chain count⟩
  unfold RequestFields
  split
  · exact tests _
  · exact fun _ _ _ _ => tests _

end Sender

open Sender

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : Knowledge K) (cC : Clock C)

variable {s : Http1 B H K C HEAD LINES PENDING USER WIRE}

/-- The encoder returns a result for every request, including a refusal
when the room is too small or the written head fails validation. -/
theorem encode_request_returns {h line room kind wait ctx}
    (refs : ∀ b, ∃ bytes, aR.as_ref b = ok bytes)
    (writable : ∃ view, aM.as_mut room = ok view) (heads : HeadCalls hH)
    (calls : Queries kK) (options : ConnectionQueries kK) :
    ∃ result, rules.Http1.encode_request aR aM cB hH kK cC s h line room kind wait ctx = ok result := by
  apply (encode_request_iff_fields aR aM cB hH kK cC refs writable heads calls).mpr
  intro bytes method out back target first buf written data uri _ _ _ _ started lines _
    _ sec rows prefixBytes headers names read view made _
  have zero := (Http1Bridge.Encoder.request_line_ok_inv kK started).2.1
  have clean := Sender.fields kK hH heads (Sender.empty (request_started kK started) zero) lines
  obtain ⟨_, _, chain, count⟩ := prepare_counted clean read view made
  exact request_fields kK options _ _ chain count

end Http1EnginePorts
