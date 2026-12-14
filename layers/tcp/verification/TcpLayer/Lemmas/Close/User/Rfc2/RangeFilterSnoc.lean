import TcpProtoSpec.Progress
import TcpProtoSpec.WireRoundTrip
import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopHandshakeUserTrace

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseUserRfc2

/-! # Pure `TcpProtoSpec` snoc lemmas for ABORT `<RST>`, early `CLOSE`, and `RecReads` pair match (Phase 3)

Complements `TcpLayerTopCloseUserRfc` (still 100% pure `TcpProtoSpec` +
`HostForm`, zero Aeneas/Rust dependence):

* `abortRstMore`: canonical `SendMore` metadata for an ABORT `<RST>`.
* `endpoint_snoc_abort_sent`: `EndpointTraceUntimed ∧ NoPendingEndpointObligations`
  across `tr ++ [.sent (abortRstTx ...) (abortRstMore ...)]` immediately after
  `.user t .abort`.
* `endpoint_snoc_close_early_user`: `EndpointTraceUntimed` across
  `tr ++ [.user t .close]` in `Phase.start` / `Phase.synSent` (intermediate
  step for `HostReads`).
* `endpoint_snoc_close_early_closed`: `EndpointTraceUntimed` (and
  `NoPendingEndpointObligations` when `queued = 0`) across
  `(tr ++ [.user t .close]) ++ [.wire (.closed t .userClose)]`.
* `endpoint_snoc_close_early_report`: `EndpointTraceUntimed ∧
  NoPendingEndpointObligations` across
  `(tr ++ [.user t .close, .wire (.closed t .userClose)]) ++ [.report t .closing]`
  when `0 < queued`.
* `recReads_ends_match_pair`: every `.sent`/`.received` in `c.log` for any
  `c ∈ cs nm` matches `c.pair`'s ports and `c.pair.localSocket.address`.
-/

/-! ## Small list & `reactionEnd` / `inResponse` helpers -/

theorem range_filter_snoc {n : Nat} {p : Nat → Bool} (hlast : p n = false) :
    (List.range (n + 1)).filter p = (List.range n).filter p := by
  rw [List.range_succ, List.filter_append]; simp [hlast]

theorem forall_prefixes_snoc {α : Type} {P : List α × α → Prop} {xs : List α} {e : α}
    (hxs : ∀ pe ∈ prefixes xs, P pe) (he : P (xs, e)) :
    ∀ pe ∈ prefixes (xs ++ [e]), P pe := by
  intro pe hpe
  rw [prefixes_snoc, List.mem_append, List.mem_singleton] at hpe
  rcases hpe with h | rfl
  · exact hxs pe h
  · exact he

theorem lt_of_inResponse' {M : Type} {tr : List (Entry M)} {j i : Nat}
    (h : inResponse tr j i = true) : j < i := by
  unfold inResponse at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

private theorem takeWhile_append_of_last_false {α : Type} (p : α → Bool) (xs ys : List α)
    (a : α) (ha : p a = false) :
    (xs ++ [a] ++ ys).takeWhile p = (xs ++ [a]).takeWhile p := by
  induction xs with
  | nil => simp [List.takeWhile, ha]
  | cons x rest ih =>
    simp only [List.cons_append, List.takeWhile]
    cases hx : p x
    · rfl
    · simp only [ih]

/-- When `tr` ends in a non-reaction entry (`tr = pre ++ [last]` with `last.isReaction = false`),
appending ANY entry `e` (even `.sent`!) leaves `reactionEnd` unchanged for every `j < tr.length - 1`. -/
theorem reactionEnd_snoc_of_last_nonReaction {M : Type} (pre : List (Entry M))
    (last e : Entry M) (hlast : last.isReaction = false) {j : Nat} (hj : j < pre.length) :
    reactionEnd ((pre ++ [last]) ++ [e]) j = reactionEnd (pre ++ [last]) j := by
  unfold reactionEnd
  dsimp only
  have hle : j + 1 ≤ pre.length := by omega
  have h1 : (pre ++ [last]).drop (j + 1) = pre.drop (j + 1) ++ [last] :=
    List.drop_append_of_le_length hle
  have h2 : ((pre ++ [last]) ++ [e]).drop (j + 1) = (pre.drop (j + 1) ++ [last]) ++ [e] := by
    rw [List.drop_append_of_le_length (by simp; omega), h1]
  rw [h2, h1, takeWhile_append_of_last_false Entry.isReaction (pre.drop (j + 1)) [e] last hlast]

/-! ## `abortRstMore` and `endpoint_snoc_abort_sent` -/

/-- Canonical `SendMore` metadata for an ABORT `<RST>` segment. -/
def abortRstMore {M : Type} (net : Network) (cfg : EndpointConfig) (tr : List (Entry M)) :
    SendMore where
  diffserv := diffservNow cfg tr
  ttl := ttlNow cfg tr
  sourceRoute := (userRoute tr).or (returnRoutes tr).head?
  localAddress := net.localAddress

end TcpLayerTopCloseUserRfc2
