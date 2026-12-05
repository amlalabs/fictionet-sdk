import FictionetEngineDns

/-! # `Queued::emit`, the one place proofs read it

`emit` turns a queued output into the engine's output of the same kind and
contents. The `queued_emit_*` equations give each kind; this is the only
file that unfolds `Queued.emit`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Lib

theorem queued_emit_query (handle : U64) (route : Route) (id : U16)
    (question : Question) (opt : Option U16) :
    Queued.emit (Queued.Query handle route id question opt) =
      ok (Output.Query handle route id question opt) := rfl

theorem queued_emit_connect (loc rem : Endpoint) :
    Queued.emit (Queued.Connect loc rem) = ok (Output.Connect loc rem) := rfl

theorem queued_emit_close (key : U64) :
    Queued.emit (Queued.Close key) = ok (Output.Close key) := rfl

theorem queued_emit_failed (handle : U64) (why : Failure) :
    Queued.emit (Queued.Failed handle why) = ok (Output.Failed handle why) := rfl

end DnsEffect.Lib
