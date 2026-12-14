import LayerJoin

/-! # Merges grow by merges

`Merge` (`LayerJoin.lean`) says what crossed a pair of transports is what
crossed each, in its own order, a record from below going to the transport
its number names. A merge of what crossed before, followed by a merge of
what crossed after, is a merge of the whole: the driven stack's join kit
(`Lemmas/Driven/Joins.lean`) grows its pair log by segments this way. -/

open Aeneas Aeneas.Std Result
open fictionet_core
open Machines Machines.Calls

set_option autoImplicit false

namespace StackDriven

variable {Bl Ab₁ Ab₂ Rq₁ Rq₂ Ur₁ Ur₂ Rd Rf Q₁ Q₂ X₁ X₂ N : Type}

/-- Two merges, one after the other, are a merge of the two together. -/
theorem Merge.append {num : layer.Routed Bl} {n₁ n₂ : U8}
    {H E : List (Ev Bl (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd
      (layer.PairRefusal Bl Rf) (layer.Either Q₁ Q₂) (layer.Either X₁ X₂) N)}
    {h₁ e₁ : List (Ev Bl Ab₁ Rq₁ Ur₁ Rd Rf Q₁ X₁ N)} {h₂ e₂ : List (Ev Bl Ab₂ Rq₂ Ur₂ Rd Rf Q₂ X₂ N)}
    (m : Merge num n₁ n₂ H h₁ h₂) (k : Merge num n₁ n₂ E e₁ e₂) :
    Merge num n₁ n₂ (H ++ E) (h₁ ++ e₁) (h₂ ++ e₂) := by
  induction k with
  | nil => simpa using m
  | first es _ hn hf ih =>
    simpa only [List.append_assoc] using Merge.first es ih hn hf
  | second es _ hn hf ih =>
    simpa only [List.append_assoc] using Merge.second es ih hn hf
  | neither b n _ hn n1 n2 ih =>
    simpa only [List.append_assoc] using Merge.neither b n ih hn n1 n2
  | failed t _ ih =>
    simpa only [List.append_assoc] using Merge.failed t ih

end StackDriven
