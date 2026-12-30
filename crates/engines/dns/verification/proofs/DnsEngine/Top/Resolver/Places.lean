import DnsEngine.Record.Resolver.Blocked
import DnsEngine.Top.Resolver.Program

/-! # Which connection a resolver gives up

`MakesPlace mem b give`: the resolver closes a connection that a lookup can still use only when a
lookup needs its place. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P A : Type}

/-- When `give` asks to close the connection `key`, that is one the resolver may close
(`MayClose`). -/
def MakesPlace (mem : resolver.Memory M L S T C R D P) (b : builder.Builder A)
    (give : resolver.Resolver M L S T C R D P →
      Result (Option Output × resolver.Resolver M L S T C R D P)) : Prop :=
  ∀ (did : List Did) (r r' : resolver.Resolver M L S T C R D P) (key : U64), Ran mem b did r →
    (∀ asked answer, Did.above (.Lookup asked) answer ∈ did →
      DnsResponderRun.NameOk asked.question.name) →
    give r = ok (some (.Close key), r') →
    ∃ t, TablesOf mem r t ∧ MayClose r.settings t r.now key

end DnsResolver
