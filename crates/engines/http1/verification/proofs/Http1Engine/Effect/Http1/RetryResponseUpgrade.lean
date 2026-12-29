import Http1Engine.Effect.Http1.RetryCombined
import Http1Engine.Effect.Http1.RetryProtocolTokens
import Http1Engine.Effect.Http1.RetryCanonical
import Http1Engine.Effect.Http1.RetryProtocolLists

open Aeneas Aeneas.Std Result fictionet_proto_http1
open Http1Bridge http1.send
open CodecInputProofs (bind_total)

set_option autoImplicit false

namespace Http1EnginePorts.Sender

variable {K : Type} (api : Knowledge K)
variable {h : Headers} {src : Slice http1.lines.Row} {fs : List Http1Spec.Field}

private theorem other (ctx : http1.send.ServerSendCtx) (status : U16) :
    ∃ value, http1.send.upgrade_other ctx status = ok value := by
  simp only [http1.send.upgrade_other, lift, bind_ok]
  repeat' first | exact ⟨_, rfl⟩ | split

theorem response_upgrade (calls : UpgradeQueries api) (k : K)
    (chain : Chained h src fs) (count : h.count.val = fs.length)
    (ctx : http1.send.ServerSendCtx) (status : U16) :
    ∃ b, http1.send.response_upgrade api k ctx h status = ok b := by
  obtain ⟨_, lookup⟩ := other ctx status
  simp only [http1.send.response_upgrade, lift, bind_ok, at_least_11_spec,
    alloc.vec.Vec.is_empty, lookup, exact_spec]
  refine bind_total _ _ (combined_value chain count _) ?_
  rintro (_ | v)
  · exact ⟨_, rfl⟩
  obtain ⟨result, parse, bound⟩ := Protocol.tokens (alloc.vec.Vec.deref v)
  simp only [parse, bind_ok]
  cases result with
  | none => exact ⟨_, rfl⟩
  | some ps =>
    obtain ⟨stack, write⟩ := Protocol.canonical (alloc.vec.Vec.deref v) ps (bound ps rfl)
    obtain ⟨_, honors⟩ := calls.honors k (alloc.vec.Vec.deref stack)
    simp only [write, honors, bind_ok]
    have tokens (bytes : Slice U8) : ∃ qs, http1.send.tokens bytes true true = ok qs := by
      obtain ⟨_, run, _⟩ := Protocol.tokens bytes
      exact ⟨_, run⟩
    repeat' first
      | exact ⟨_, rfl⟩
      | exact Protocol.lists api calls k _ _ _ _ _
      | refine bind_total _ _ (tokens _) (fun _ => ?_)
      | split

end Http1EnginePorts.Sender
