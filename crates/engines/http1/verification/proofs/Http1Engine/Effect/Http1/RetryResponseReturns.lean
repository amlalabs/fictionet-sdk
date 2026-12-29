import Http1Engine.Effect.Http1.RetryResponseTests
import Http1Engine.Effect.Http1.RetryKnownFields
import Http1Engine.Effect.Http1.RetryConnectionOptions
import Http1Engine.Effect.Http1.RetryResponseCodings
import Http1Engine.Effect.Http1.RetryResponseLength
import Http1Engine.Effect.Http1.RetryResponseUpgrade

open Aeneas Aeneas.Std Result fictionet_proto_http1 fictionet_engine_http1
open Http1Bridge http1.send

set_option autoImplicit false

namespace Http1EnginePorts

namespace Sender

variable {K : Type} (api : Knowledge K) {h : Headers} {src : Slice http1.lines.Row}
  {fs : List Http1Spec.Field}

theorem response_connection (calls : ConnectionQueries api) (k : K)
    (chain : Chained h src fs) (ctx : http1.send.ServerSendCtx) (status : U16) :
    ∃ b, http1.send.response_connection api k ctx h status = ok b := by
  obtain ⟨_, check⟩ := connection_options api calls k chain
  have option := header_options chain
  simp only [http1.send.response_connection, Headers.lines, Head.lines_of_spec, check, lift, bind_ok]
  repeat' first
    | exact ⟨_, rfl⟩
    | refine CodecInputProofs.bind_total _ _ (option _) (fun _ => ?_)
    | split

theorem response_fields {L : Usize} (options : ConnectionQueries api) (upgrade : UpgradeQueries api)
    (e : http1.encoder.Encoder K L) (ctx : http1.send.ServerSendCtx)
    (chain : Chained h src fs) (count : h.count.val = fs.length) : ResponseTests api e h ctx := by
  intro _ _ _ _ _ _ _
  obtain ⟨_, check⟩ := fields_ok h
  refine ⟨_, check, ?_⟩
  intro _ _ _ _ _
  exact {
    codings := response_codings chain count ctx e.version e.status
    length := response_length chain count ctx e.status
    upgrade := response_upgrade api upgrade e.knowledge chain count ctx e.status
    connection := response_connection api options e.knowledge chain ctx e.status }

end Sender

open Sender

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : Knowledge K) (cC : Clock C)

variable {s : Http1 B H K C HEAD LINES PENDING USER WIRE}

/-- With the exchange and field facts available, the encoder returns
a result even if it adds a close field or rejects the response. -/
theorem encode_response_returns {h response room closes info facts}
    (refs : ∀ b, ∃ bytes, aR.as_ref b = ok bytes)
    (writable : ∃ view, aM.as_mut room = ok view) (heads : HeadCalls hH)
    (calls : Queries kK) (options : ConnectionQueries kK) (upgrade : UpgradeQueries kK)
    (clock : ∀ c t, ∃ date, cC.date c t = ok date)
    (oldest : connection.Rules.oldest s.rules = ok (some info))
    (found : fields.facts_of hH h = ok facts) :
    ∃ result, rules.Http1.encode_response aR aM cB hH kK cC s h response room closes = ok result := by
  apply (encode_response_iff_fields aR aM cB hH kK cC refs writable heads calls clock oldest found).mpr
  intro octets out back reason first buf written data f e output req ex date ctx _ _ _ started lines _
    extra _ _ _ _ _ sec rows prefixBytes headers names read view made _
  have clean := response_clean hH kK heads started lines extra
  obtain ⟨_, _, chain, count⟩ := prepare_counted clean read view made
  exact response_fields kK options upgrade _ ctx chain count

end Http1EnginePorts
