module
public import FictionetCore
public section

/-! # The defaults of five `Layer` calls

A layer that does not write `forward_refusal`, `resolving_v6`,
`take_failed_v6`, `unblocked` or `failed_v6` itself has these. The only
proofs that unfold them. -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines
namespace Calls

variable {S : Type} (Rq Rd N : Type)

/-- A refusal from below is handed on as it is. -/
theorem forward_refusal_default (s : S) (why : N) :
    layer.Layer.forward_refusal.default Rq Rd s why = ok why := rfl

/-- `resolving_v6` names no hop and changes nothing. -/
theorem resolving_v6_default (s : S) (request : Rq) :
    layer.Layer.resolving_v6.default Rd N s request = ok (none, s) := rfl

/-- `take_failed_v6` has no failure to hand up and changes nothing. -/
theorem take_failed_v6_default (s : S) :
    layer.Layer.take_failed_v6.default Rq Rd N s = ok (none, s) := rfl

/-- `unblocked` changes nothing. -/
theorem unblocked_default (s : S) : layer.Layer.unblocked.default Rq Rd N s = ok s := rfl

/-- `failed_v6` changes nothing. -/
theorem failed_v6_default (s : S) (now : U64) (hop : U128) :
    layer.Layer.failed_v6.default Rq Rd N s now hop = ok s := rfl

end Calls
end Machines
