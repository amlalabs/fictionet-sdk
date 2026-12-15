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

end Udp.Host
