import TcpProtoSpec.SendStream
import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser

open TcpProtoSpec
open TcpLayerTopHandshakeUserTrace

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeEstRxTrace

theorem takeWhile_eq_self_of_forall {α : Type} (p : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, p x = true) :
    xs.takeWhile p = xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.takeWhile, h a List.mem_cons_self]
    congr 1
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

/-! ## Absence of `.lossDetected` implies `lossEpisode.1 = none` -/

theorem lossEpisode_none_of_no_lossDetected {M : Type} {a : Agreed} {tr : List (Entry M)}
    (hno : ∀ e ∈ tr, ∀ ti y, e ≠ Entry.lossDetected ti y) :
    ∀ k, (lossEpisode a (tr.take k)).1 = none := by
  intro k
  suffices h : ∀ xs : List (Entry M), (∀ e ∈ xs, ∀ ti y, e ≠ Entry.lossDetected ti y) →
      (lossEpisode a xs).1 = none from
    h (tr.take k) (fun e he => hno e (List.mem_of_mem_take he))
  intro xs hxs
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton init e ih =>
    have hinit : (lossEpisode a init).1 = none :=
      ih (fun z hz => hxs z (List.mem_append_left _ hz))
    unfold lossEpisode
    rw [prefixes_snoc, List.foldl_append]
    change (List.foldl _ (lossEpisode a init) [(init, e)]).1 = none
    simp only [List.foldl_cons, List.foldl_nil]
    cases e with
    | lossDetected ti y => exact absurd rfl (hxs _ (List.mem_append_right _ List.mem_cons_self) ti y)
    | sent s n =>
      dsimp only; rw [hinit]
      cases (lossEpisode a init).2 with
      | none => exact hinit
      | some w =>
        dsimp only
        split
        · split <;> first | rfl | exact hinit
        · exact hinit
    | received r mr =>
      dsimp only; rw [hinit]
      cases (lossEpisode a init).2 with
      | none => exact hinit
      | some w => dsimp only; split <;> first | rfl | exact hinit
    | timerExpired ti => dsimp only
    | _ => exact hinit

theorem congestionNow_ne_none_of_mem {M : Type} {tr : List (Entry M)} {t : Nat} {c : CongestionVars}
    (h : Entry.congestion t c ∈ tr) : congestionNow tr ≠ none := by
  intro h0
  unfold congestionNow at h0
  rw [List.head?_eq_none_iff, List.filterMap_eq_nil_iff] at h0
  exact absurd (h0 (.congestion t c) (List.mem_reverse.mpr h)) (by simp)

end TcpLayerTopHandshakeEstRxTrace
