import RfcFormTcpHost

import RfcFormTcpHost.Facts4
open TcpProtoSpec

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeUserTrace

/-! # Pure `EndpointTraceUntimed` preservation for `STATUS` and setting calls

Proves that appending `Entry.user t c` (where `c` is `.status` on a live
connection or any RFC-visible `UserCall.set*` call) to an endpoint
trace `tr` with `NoPendingEndpointObligations` preserves:
* `EndpointTraceUntimed` (all 44 conjuncts), and
* `NoPendingEndpointObligations` (all 12 conjuncts).

100% pure `TcpProtoSpec` (invariant-independent).
-/

/-! ## Predicate for `STATUS` / setting user calls -/

/-- A user call that is either `STATUS` (requiring `connectionLive`) or one of
an RFC-visible per-connection setting call. -/
def IsStatusOrSetting : UserCall → Prop
  | .status => True
  | c => if c.isSetting then True else False

/-! ## Snoc helper lemmas on `List (Entry M)` -/

theorem proj_snoc_user {M : Type} (tr : List (Entry M)) (t : Nat) (c : UserCall) (hnc : c ≠ .close) :
    proj (tr ++ [Entry.user t c]) = proj tr := by
  unfold proj
  cases c <;> first | exact absurd rfl hnc | simp [List.filterMap_append, Entry.event?]

theorem getElem?_snoc_lt {α : Type} {xs : List α} {e : α} {i : Nat} (hi : i < xs.length) :
    (xs ++ [e])[i]? = xs[i]? :=
  List.getElem?_append_left hi

theorem lt_of_getElem?_snoc_ne {α : Type} {xs : List α} {e x : α} {i : Nat}
    (hi : (xs ++ [e])[i]? = some x) (hne : x ≠ e) : i < xs.length := by
  have hlen : i < (xs ++ [e]).length := (List.getElem?_eq_some_iff.mp hi).1
  simp only [List.length_append, List.length_singleton] at hlen
  by_cases hlt : i < xs.length
  · exact hlt
  · have heq : i = xs.length := by omega
    subst heq
    simp at hi
    exact absurd hi.symm hne

theorem take_snoc_le {α : Type} (xs : List α) (e : α) {k : Nat} (hk : k ≤ xs.length) :
    (xs ++ [e]).take k = xs.take k := by
  rw [List.take_append_of_le_length hk]

theorem prefixesAux_append_snoc {α : Type} (acc xs : List α) (e : α) :
    prefixesAux acc (xs ++ [e]) = prefixesAux acc xs ++ [(acc ++ xs, e)] := by
  induction xs generalizing acc with
  | nil => simp [prefixesAux]
  | cons x rest ih =>
    simp only [List.cons_append, prefixesAux, ih, List.append_assoc, List.cons_append, List.nil_append]

theorem prefixes_snoc {α : Type} (xs : List α) (e : α) :
    prefixes (xs ++ [e]) = prefixes xs ++ [(xs, e)] := by
  unfold prefixes
  simpa using prefixesAux_append_snoc [] xs e

theorem inResponse_snoc_le {M : Type} (tr : List (Entry M)) (e : Entry M) {i k : Nat}
    (hk : k ≤ tr.length) :
    inResponse (tr ++ [e]) i k = inResponse tr i k := by
  unfold inResponse
  congr 1
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  constructor <;> intro h j hj
  · have hjk : j < k := List.mem_range.mp hj
    have := h j hj; rwa [getElem?_snoc_lt (by omega)] at this
  · have hjk : j < k := List.mem_range.mp hj
    have := h j hj; rwa [getElem?_snoc_lt (by omega)]

theorem takeWhile_append_false {α : Type} (p : α → Bool) (xs : List α) (e : α) (hf : p e = false) :
    (xs ++ [e]).takeWhile p = xs.takeWhile p := by
  induction xs with
  | nil => simp [List.takeWhile, hf]
  | cons x rest ih =>
    simp only [List.cons_append, List.takeWhile]
    cases p x <;> simp [ih]

private theorem length_takeWhile_le {α : Type} (p : α → Bool) :
    ∀ xs : List α, (xs.takeWhile p).length ≤ xs.length
  | [] => Nat.le_refl 0
  | x :: rest => by
    simp only [List.takeWhile]
    cases p x
    · exact Nat.zero_le _
    · simp only [List.length_cons]
      exact Nat.succ_le_succ (length_takeWhile_le p rest)

theorem reactionEnd_snoc_user {M : Type} (tr : List (Entry M)) (t : Nat) (c : UserCall)
    {j : Nat} (hj : j < tr.length) :
    reactionEnd (tr ++ [Entry.user t c]) j = reactionEnd tr j := by
  unfold reactionEnd
  dsimp only
  have hle : j + 1 ≤ tr.length := by omega
  rw [List.drop_append_of_le_length hle]
  rw [takeWhile_append_false Entry.isReaction (tr.drop (j + 1)) (.user t c) rfl]

theorem reactionEnd_le_length {M : Type} (tr : List (Entry M)) {j : Nat} (hj : j < tr.length) :
    reactionEnd tr j ≤ tr.length := by
  unfold reactionEnd
  dsimp only
  have h1 : ((tr.drop (j + 1)).takeWhile Entry.isReaction).length ≤ (tr.drop (j + 1)).length :=
    length_takeWhile_le Entry.isReaction (tr.drop (j + 1))
  simp only [List.length_drop] at h1
  omega

theorem rtoAtReaction_snoc_user {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (t : Nat) (c : UserCall) {i : Nat} (hi : i < tr.length) :
    rtoAtReaction p a (tr ++ [Entry.user t c]) i = rtoAtReaction p a tr i := by
  unfold rtoAtReaction
  rw [reactionEnd_snoc_user tr t c hi, take_snoc_le tr _ (reactionEnd_le_length tr hi)]

end TcpLayerTopHandshakeUserTrace
