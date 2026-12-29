import Http1Engine.Effect.Http1.RetryHeadWrites
import Http1Engine.Effect.Fields.MethodFacts

open Aeneas Aeneas.Std Result fictionet_proto_http1 fictionet_engine_http1
open http1.encoder http1.send Http1EngineRuns fictionet_core.piece
open Http1EngineLengthBody (bind_eq_ok)

set_option autoImplicit false

namespace Http1EnginePorts

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s : Http1 B H K C HEAD LINES PENDING USER WIRE}

theorem piece_returns (refs : ∀ b, ∃ bytes, aR.as_ref b = ok bytes) (buffer : B) (length : Usize) :
    ∃ range bytes, Piece.new aR buffer = ok range ∧ Piece.truncate aR range length = ok bytes := by
  obtain ⟨_, readable⟩ := refs buffer
  have made : ∃ range, Piece.new aR buffer = ok range := by
    unfold Piece.new
    rw [readable, bind_ok]
    exact ⟨_, rfl⟩
  obtain ⟨range, newPiece⟩ := made
  apply Exists.intro range
  simp only [newPiece, true_and, Piece.truncate, Piece.len, lift, bind_ok]
  split <;> exact ⟨_, rfl⟩

/-- Only a request whose start line and fields were written needs
protocol validation. The target URI is read from the original head. -/
def RequestValidation (s : Engine) (h : H) (line : rules.RequestLine) (room : B)
    (kind : http1.head.BodyKind) (wait : Bool) (ctx : RequestContext) : Prop :=
  ∀ bytes method out back target first buf written data uri,
    hH.octets h = ok bytes →
    fields.part bytes line.method.start line.method.end = ok method →
    aM.as_mut room = ok (out, back) →
    fields.part bytes line.target.start line.target.end = ok target →
    Encoder.request_line kK s.encoder out method target line.version = ok (.Ok (), first, buf) →
    rules.write_fields hH kK first buf h = ok (true, written, data) →
    fields.part bytes ctx.target_uri.start ctx.target_uri.end = ok uri →
    HeadValidation kK written data (.Request (ClientSendCtx.mk (target_uri := uri)
      (peer_is_11 := s.config.peer_known_11 || s.connection.peer11) (to_proxy := ctx.to_proxy)
      (server_wide := ctx.server_wide) (persistent := true) (waits_for_100 := wait)
      (server_rejected_higher_version := ctx.server_rejected_higher_version))) kind

theorem encode_request_iff_validation {h line room kind wait ctx}
    (refs : ∀ b, ∃ bytes, aR.as_ref b = ok bytes)
    (writable : ∃ view, aM.as_mut room = ok view) (heads : HeadCalls hH) :
    (∃ result, rules.Http1.encode_request aR aM cB hH kK cC s h line room kind wait ctx = ok result) ↔
      RequestValidation aM hH kK s h line room kind wait ctx := by
  constructor
  · rintro ⟨_, ran⟩ bytes method out back target first buf written data uri read meth view part
      started fieldsRead targetUri
    have state := request_started kK started
    have kept := (fields_safe kK hH state.safe fieldsRead).2 rfl state
    apply (head_iff_validation kK kept _ _).mp
    simp only [rules.Http1.encode_request, read, meth, method_facts_eq, at_least_11_spec, view, part,
      started, fieldsRead, targetUri, bind_ok, uncurry_apply_pair, ↓reduceIte] at ran
    obtain ⟨_, validated, _⟩ := bind_eq_ok.mp ran
    exact ⟨_, validated⟩
  · intro validate
    obtain ⟨bytes, read⟩ := heads.octets h
    obtain ⟨method, meth⟩ := part_returns bytes line.method.start line.method.end
    obtain ⟨⟨out, back⟩, view⟩ := writable
    obtain ⟨target, part⟩ := part_returns bytes line.target.start line.target.end
    refine (request_line_returns kK s.encoder out method target line.version).elim fun result started => ?_
    obtain ⟨answer, first, buf⟩ := result
    simp only [rules.Http1.encode_request, read, meth, method_facts_eq, at_least_11_spec, view, part,
      started, bind_ok, uncurry_apply_pair]
    cases answer with
    | Err _ => simp [bind_ok, uncurry_apply_pair]
    | Ok u =>
      cases u
      have state := request_started kK started
      refine (write_fields_returns kK hH heads state h).elim fun result spec => ?_
      obtain ⟨fieldsRead, kept⟩ := spec
      obtain ⟨good, written, data⟩ := result
      simp only [fieldsRead, bind_ok, uncurry_apply_pair]
      cases good with
      | false => exact ⟨_, rfl⟩
      | true =>
        obtain ⟨uri, targetUri⟩ := part_returns bytes ctx.target_uri.start ctx.target_uri.end
        have check := validate bytes method out back target first buf written data uri read meth view
          part started fieldsRead targetUri
        refine ((head_iff_validation kK (kept rfl) _ _).mpr check).elim fun result call => ?_
        obtain ⟨status, final, output⟩ := result
        simp only [targetUri, call, bind_ok, uncurry_apply_pair, ↓reduceIte]
        cases status with
        | Err _ => exact ⟨_, rfl⟩
        | Ok length =>
          obtain ⟨_, _, made, trunc⟩ := piece_returns aR refs (back output) length
          simp only [made, trunc, bind_ok]
          exact ⟨_, rfl⟩

end Http1EnginePorts
