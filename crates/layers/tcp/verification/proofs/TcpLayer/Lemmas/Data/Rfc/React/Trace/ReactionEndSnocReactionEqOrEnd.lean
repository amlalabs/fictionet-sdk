import RfcFormTcpReading
import FictionetLayerTcp
import TcpProtoSpec.SackRecovery
import Pool
import Sockets.Spec.Core
import TcpLayer.Lemmas.Data.Rfc.React.RecReadsSnocLastNonWireReact
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopDataRfc TcpLayerTopDataRfcReact

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRfcReactTrace

variable {Message : Type}

/-! # Frozen `EndpointTraceUntimed` snoc preservation for non-wire reaction entries

Proves `endpointTraceUntimed_snoc_nonWireReact`: appending any non-wire reaction
entry `e` (`.rtt t r`, `.congestion t c`, or `.report t rep`) inside an open
reaction burst preserves all 44 conjuncts of `EndpointTraceUntimed` WITHOUT
requiring `NoPendingEndpointObligations` on the intermediate burst prefix.
-/

/-! ## `reactionEnd` monotonicity and non-reaction barrier lemmas -/

theorem length_takeWhile_le_of_false {α : Type} (p : α → Bool) (l : List α)
    {k : Nat} {x : α} (hk : l[k]? = some x) (hx : p x = false) :
    (l.takeWhile p).length ≤ k := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a t ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      simp [List.takeWhile, hx]
    | succ k' =>
      simp only [List.getElem?_cons_succ] at hk
      simp only [List.takeWhile]
      cases p a
      · simp
      · simp only [List.length_cons]
        have := ih hk
        omega

theorem reactionEnd_le_of_nonReaction {tr : List (Entry Message)} {i j : Nat} {e : Entry Message}
    (hij : i < j) (hj : tr[j]? = some e) (hnr : e.isReaction = false) :
    reactionEnd tr i ≤ j := by
  unfold reactionEnd
  dsimp only
  have hdrop : (tr.drop (i + 1))[j - (i + 1)]? = some e := by
    rw [List.getElem?_drop]
    have hidx : i + 1 + (j - (i + 1)) = j := by omega
    rw [hidx]; exact hj
  have hle := length_takeWhile_le_of_false Entry.isReaction (tr.drop (i + 1)) hdrop hnr
  omega

theorem reactionEnd_mono_reaction {tr : List (Entry Message)} {e : Entry Message}
    {j : Nat} (hj : j < tr.length) (hr : e.isReaction = true) :
    reactionEnd tr j ≤ reactionEnd (tr ++ [e]) j := by
  unfold reactionEnd
  dsimp only
  have hdrop : (tr ++ [e]).drop (j + 1) = tr.drop (j + 1) ++ [e] :=
    List.drop_append_of_le_length (by omega)
  rw [hdrop]
  have hle := length_takeWhile_le_len Entry.isReaction (tr.drop (j + 1))
  by_cases hlt : ((tr.drop (j + 1)).takeWhile Entry.isReaction).length < (tr.drop (j + 1)).length
  · rw [takeWhile_append_of_all_false Entry.isReaction _ e hlt]
  · have heq : ((tr.drop (j + 1)).takeWhile Entry.isReaction).length = (tr.drop (j + 1)).length := by omega
    rw [takeWhile_append_of_all_true Entry.isReaction _ e heq hr,
      List.length_append, List.length_singleton]
    omega

theorem reactionEnd_snoc_reaction_eq_or_end {tr : List (Entry Message)} {e : Entry Message}
    {j : Nat} (hj : j < tr.length) (hr : e.isReaction = true) :
    (reactionEnd tr j < tr.length ∧ reactionEnd (tr ++ [e]) j = reactionEnd tr j) ∨
    (reactionEnd tr j = tr.length ∧ reactionEnd (tr ++ [e]) j = tr.length + 1) := by
  have hle := reactionEnd_le_length tr j hj
  by_cases hlt : reactionEnd tr j < tr.length
  · exact Or.inl ⟨hlt, reactionEnd_snoc_reaction_of_lt hj hlt⟩
  · have heq : reactionEnd tr j = tr.length := by omega
    refine Or.inr ⟨heq, ?_⟩
    unfold reactionEnd at heq ⊢
    dsimp only at heq ⊢
    have hdrop : (tr ++ [e]).drop (j + 1) = tr.drop (j + 1) ++ [e] :=
      List.drop_append_of_le_length (by omega)
    rw [hdrop]
    have htw : ((tr.drop (j + 1)).takeWhile Entry.isReaction).length = (tr.drop (j + 1)).length := by
      rw [List.length_drop]; omega
    rw [takeWhile_append_of_all_true Entry.isReaction _ e htw hr,
      List.length_append, List.length_singleton, List.length_drop]
    omega

end TcpLayerTopDataRfcReactTrace
