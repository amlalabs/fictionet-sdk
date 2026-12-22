module
public import FictionetCore
public section

/-! # The defaults of three `Layer` calls

A layer that does not write `forward_refusal`, `unblocked` or `failed_v6`
itself has these. The only proofs that unfold them. -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines
namespace Calls

variable {S : Type} (Rq Rd N : Type)

/-- A refusal from below is handed on as it is. -/
theorem forward_refusal_default (s : S) (why : N) :
    layer.Layer.forward_refusal.default Rq Rd s why = ok why := rfl

/-- `unblocked` changes nothing. -/
theorem unblocked_default (s : S) : layer.Layer.unblocked.default Rq Rd N s = ok s := rfl

/-- `failed_v6` changes nothing. -/
theorem failed_v6_default (s : S) (now hop : U64) :
    layer.Layer.failed_v6.default Rq Rd N s now hop = ok s := rfl

end Calls
end Machines
