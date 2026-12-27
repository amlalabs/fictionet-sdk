import FictionetEngineDns
import DnsEngine.Effect.DomainNames.FoldCase

/-! # `message::compared`, the one place proofs read it

`compared` folds an ASCII upper-case letter when `case` is `Folded`
(`fold_case`) and leaves the octet as it is when `case` is `Exact`.
`compared_eq` is the only proof that unfolds `message.compared`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Message

/-- `octet` as `case` compares it: folded when `Folded`, unchanged when `Exact`. -/
def comparedOctet (octet : U8) (case : message.Case) : U8 :=
  match case with
  | .Folded => DnsEffect.DomainNames.foldCase octet
  | .Exact => octet

/-- The effect lemma of `message::compared`. -/
theorem compared_eq (octet : U8) (case : message.Case) :
    message.compared octet case = ok (comparedOctet octet case) := by
  unfold message.compared comparedOctet
  cases case with
  | Folded => exact DnsEffect.DomainNames.fold_case_eq octet
  | Exact => rfl

end DnsEffect.Message
