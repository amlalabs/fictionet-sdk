import Http1Engine.PublicReturns
import Http1Engine.Effect.Http1.RetryResponseReturns
import Http1Engine.Top.RetryCallbacks

open Aeneas Aeneas.Std Result fictionet_engine_http1
open fictionet_core.byte_stream.octets

set_option autoImplicit false

namespace Http1EngineReturns

open fictionet_proto_http1 http1.encoder http1.send
open Http1EnginePorts Http1EnginePorts.Sender

variable {H K : Type} {L : Usize} {hH : fields.Head H} (kK : Knowledge K)
theorem automatic_head_returns (calls : RetryCalls hH kK)
    {e : Encoder K L} {out : Slice U8} (clean : Clean e out) (ctx : ServerSendCtx)
    (kind : http1.head.BodyKind) : Returns (Encoder.head kK e out (.Response ctx) kind) := by
  apply (head_iff_validation kK clean.started _ _).mpr
  apply (head_tests kK clean _ _ (fun enc headers => ResponseTests kK enc headers ctx)
    (fun enc _ good indexed => response_facts kK calls.fields enc good indexed)).mpr
  intro _ _ _ _ _ _ read view made _
  obtain ⟨_, _, chain, count⟩ := prepare_counted clean read view made
  exact response_fields kK calls.options calls.upgrade _ ctx chain count

theorem automatic_field {e : Encoder K L} {out : Slice U8} (clean : Clean e out)
    (nm value : Slice U8) :
    ∃ result, Encoder.field kK e out nm value = ok result ∧
      (result.1 = .Ok () → Clean result.2.1 result.2.2) := by
  obtain ⟨_, written⟩ := clean.started
  obtain ⟨_, _, _, rest⟩ := Http1Bridge.Encoder.field_spec kK e false
    (.inl ⟨written.st, rfl⟩) out nm value
  refine rest.elim fun _ spec => ⟨_, spec.1, ?_⟩
  intro success
  have added := spec.1
  dsimp only at success
  rw [success] at added
  exact Sender.field kK clean added

end Http1EngineReturns
