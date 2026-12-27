import RfcFormUdp.ResolutionForm

/-! # Events that end no send

An event that gives no receive port the bootstrap permission ends no held
send (`EndsSend` is false): the sends taken, and their occurrences in a
resolution-aware run, stay as they are. -/

set_option autoImplicit false

namespace Udp.Host

theorem endsSend_false {Message : Type} {st : State} {e : Event Message} {r : Result Message}
    (h : ∀ p, e = .permitBootstrap p → r = .bootstrap .permitted → False) (req : SendRequest) :
    EndsSend st e r req = false := by
  cases e with
  | permitBootstrap p =>
    cases r with
    | bootstrap b =>
      cases b with
      | permitted => exact (h p rfl rfl).elim
      | _ => rfl
    | _ => rfl
  | _ => rfl

theorem PendingSend.after_eq_self {Message : Type} {st : State} {e : Event Message}
    {r : Result Message} (h : ∀ p, e = .permitBootstrap p → r = .bootstrap .permitted → False)
    (packet : PendingSend) : packet.after st e r = packet := by
  simp [PendingSend.after, endsSend_false h]

theorem pending_after_eq_self {Message : Type} {st : State} {e : Event Message}
    {r : Result Message} (h : ∀ p, e = .permitBootstrap p → r = .bootstrap .permitted → False)
    (pending : List PendingSend) : pending.map (PendingSend.after st e r) = pending := by
  conv => rhs; rw [← List.map_id pending]
  exact List.map_congr_left (fun packet _ => PendingSend.after_eq_self h packet)

/-- A send already ended stays as it is. -/
theorem Taken.after_of_ended {Message : Type} {st : State} {e : Event Message} {r : Result Message}
    {t : Taken} (h : t.ended = true) : t.after st e r = t := by
  cases t
  simp_all [Taken.after]

/-- A send the event does not end stays as it is. -/
theorem Taken.after_of_not_ends {Message : Type} {st : State} {e : Event Message}
    {r : Result Message} {t : Taken} (h : EndsSend st e r t.req = false) : t.after st e r = t := by
  cases t
  simp_all [Taken.after]

/-- A send the event ends is ended. -/
theorem Taken.after_of_ends {Message : Type} {st : State} {e : Event Message}
    {r : Result Message} {t : Taken} (h : EndsSend st e r t.req = true) :
    t.after st e r = { t with ended := true } := by
  cases t
  simp_all [Taken.after]

/-- Recording a resolution failure changes no send taken. -/
theorem recordResolutionFailure_keeps_taken (notice : Nat) (pending : List PendingSend) :
    (recordResolutionFailure notice pending).map PendingSend.taken =
      pending.map PendingSend.taken := by
  simp [recordResolutionFailure, List.map_map, Function.comp_def, PendingSend.taken]

/-- A resolution notice changes no send taken: only the occurrences'
resolutions. -/
theorem ResolutionStep.keeps_taken {pending next : List PendingSend} {notice : ResolutionInput}
    (step : ResolutionStep pending notice next) :
    next.map PendingSend.taken = pending.map PendingSend.taken := by
  cases step with
  | waiting recorded =>
    cases recorded
    simp [PendingSend.taken]
  | failed token => exact recordResolutionFailure_keeps_taken token pending

end Udp.Host
