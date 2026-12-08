import TcpProtoSpec.Endpoint

/-! # Settings do not open a connection

A log of settings alone holds no active OPEN (`openedActively_of_settings`),
so a log opened actively is not all settings
(`not_all_settings_of_openedActively`): the peer's SYN on it is not a
TIME-WAIT reopen (`SynRequiresOpenOk`'s `reopen` marker).
-/

open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerTopCloseArriveReopenRfc

/-- The latest OPEN cannot be both active and passive. -/
theorem openedPassively_of_active {M : Type} {tr : List (Entry M)} :
    openedActively tr = true → openedPassively tr = false := by
  induction tr using List.reverseRecOn with
  | nil => exact fun h => nomatch h
  | append_singleton tr e ih =>
    unfold openedActively openedPassively at ih ⊢
    rw [lastCall_append, lastCall_append]
    cases e <;> first | exact ih | skip
    case user t c => cases c <;> first | exact ih | exact fun _ => rfl | exact fun h => nomatch h

theorem openedActively_of_settings {M : Type} (tr : List (Entry M))
    (hsettings : ∀ e ∈ tr, e.setting = true) : openedActively tr = false := by
  induction tr with
  | nil => rfl
  | cons e es ih =>
    have he := hsettings e List.mem_cons_self
    have previous := ih (fun e member => hsettings e (List.mem_cons_of_mem _ member))
    unfold openedActively at previous ⊢
    rw [show e :: es = [e] ++ es from rfl, lastCall_append]
    cases e with
    | user t c =>
      cases c <;> first
      | simpa [lastCall] using previous
      | exact False.elim (Bool.noConfusion he)
    | _ => exact False.elim (Bool.noConfusion he)

/-- A log opened actively is not all settings. -/
theorem not_all_settings_of_openedActively {M : Type} {tr : List (Entry M)}
    (h : openedActively tr = true) : tr.all Entry.setting = false := by
  cases hs : tr.all Entry.setting with
  | false => rfl
  | true =>
    rw [openedActively_of_settings tr (List.all_eq_true.mp hs)] at h
    cases h

end TcpLayerTopCloseArriveReopenRfc
