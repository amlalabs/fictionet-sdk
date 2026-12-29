import Http1Engine.Effect.Http1.RetryTrailerWriter
import Http1Engine.Effect.Http1.RetryConnectionOptions
import Http1Engine.Effect.Http1.RetryProtocolLists

open Aeneas Aeneas.Std Result fictionet_engine_http1
open fictionet_proto_http1.http1.send

set_option autoImplicit false

namespace Http1EnginePorts

variable {H K : Type} (head : fields.Head H) (api : Knowledge K)

/-- The queries used by the three commands that can ask for more room. -/
structure RetryCalls : Prop where
  heads : HeadCalls head
  fields : Sender.Queries api
  options : Sender.ConnectionQueries api
  upgrade : Sender.UpgradeQueries api
  trailers : TrailerCalls api

theorem RetryCalls.of_callbacks :
    let returns := fun {A : Type} (call : Result A) => ∃ value, call = ok value
    (∀ h, returns (head.octets h) ∧ returns (head.fields h) ∧ ∀ i, returns (head.field h i)) →
    (∀ k,
      (∀ nm, returns (api.list_based k nm) ∧ returns (api.connection_specific k nm) ∧
        returns (api.end_to_end k nm) ∧ returns (api.trailer_allowed k nm)) ∧
      (∀ nm value, returns (api.sensitive_field k nm value)) ∧
      (∀ proto, returns (api.other_default_port k proto) ∧ returns (api.honors_request k proto)) ∧
      (∀ below above, returns (api.layer_below k below above)) ∧
      (∀ actual offered, returns (api.prefers k actual offered))) →
    RetryCalls head api := by
  intro returns heads knows
  have fields : Sender.Queries api := {
    list := fun k nm => ((knows k).1 nm).1
    sensitive := fun k => (knows k).2.1
    port := fun k proto => ((knows k).2.2.1 proto).1 }
  have options : Sender.ConnectionQueries api := {
    specific := fun k nm => ((knows k).1 nm).2.1
    endToEnd := fun k nm => ((knows k).1 nm).2.2.1 }
  have ordering k := (knows k).2.2.2
  exact {
    heads := {
      octets := fun h => (heads h).1
      count := fun h => (heads h).2.1
      field := fun h => (heads h).2.2 }
    fields
    options
    upgrade := {
      honors := fun k proto => ((knows k).2.2.1 proto).2
      layer := fun k => (ordering k).1
      prefers := fun k => (ordering k).2 }
    trailers := {
      list := fields.list
      specific := options.specific
      allowed := fun k nm => ((knows k).1 nm).2.2.2
      sensitive := fields.sensitive } }

end Http1EnginePorts
