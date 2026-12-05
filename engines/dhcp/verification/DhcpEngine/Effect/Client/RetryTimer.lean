import FictionetEngineDhcp.Groups.Client_broadcast_tried
import DhcpEngine.Effect.Result
import DhcpEngine.Effect.Client.RetryOrGiveUp

/-! # `Client::retry_timer`, the one place proofs read it

`retry_timer` answers `retryOf`: the timer of a retransmission moment, by
phase (`retry_timer_eq`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpClientTimers

variable {B M V D W S : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- `Client.retry_timer`: the timer of a retransmission moment. -/
def retryOf (c : Client B M V D W S OFFERS OUT) : Option Timer :=
  match c.phase with
  | .Init | .InitReboot => some .Start
  | .Selecting | .Renewing | .Rebinding => some .Retry
  | .Requesting | .Rebooting =>
    if decide (c.config.request_attempts ≤ c.tries) && triedOf c then some .GiveUp
    else some .Retry
  | .Informing =>
    if (decide (c.tries ≥ 4#u64) || decide (c.started_at.val + 60000 ≤ c.now.val)) && triedOf c
    then some .GiveUp else some .Retry
  | .Bound | .Informed | .Stopped => none

/-- The give-up deadline INFORMING computes, `started_at + 60 s`, fits a
`U64`; `retry_timer` fails only when it does not. -/
def retryFits (c : Client B M V D W S OFFERS OUT) : Prop :=
  c.phase = .Informing → c.started_at.val + 60000 ≤ U64.max

/-- The effect lemma of `Client::retry_timer`. -/
theorem retry_timer_effect (c : Client B M V D W S OFFERS OUT) (o : Option Timer) :
    Client.retry_timer asRef cl inst c = ok o ↔ retryFits c ∧ o = retryOf c := by
  have h6 : (60000#u64).val = 60000 := rfl
  unfold Client.retry_timer retryFits retryOf
  cases hp : c.phase <;> dsimp only
  case Informing =>
    constructor
    · intro h
      obtain ⟨i, hi, h⟩ := DhcpEffect.bind_eq_ok.mp h
      have hv := DhcpEffect.add_val hi
      rw [h6] at hv
      have hle : decide (i ≤ c.now) = decide (c.started_at.val + 60000 ≤ c.now.val) :=
        decide_eq_decide.mpr (by rw [UScalar.le_equiv]; omega)
      rw [broadcast_tried_eq, bind_ok, hle, ite_ok] at h
      exact ⟨fun _ => by scalar_tac, (DhcpEffect.ok_inj h).symm⟩
    · rintro ⟨hf, rfl⟩
      obtain ⟨i, hi, hv⟩ := DhcpEffect.u64_add_ok c.started_at 60000#u64 (by have := hf rfl; omega)
      have hle : decide (i ≤ c.now) = decide (c.started_at.val + 60000 ≤ c.now.val) :=
        decide_eq_decide.mpr (by rw [UScalar.le_equiv]; omega)
      rw [hi, bind_ok, broadcast_tried_eq, bind_ok, hle, ite_ok]
  case Requesting | Rebooting =>
    rw [retry_or_give_up_eq]
    constructor
    · intro h; exact ⟨(fun e => nomatch e), (DhcpEffect.ok_inj h).symm⟩
    · rintro ⟨-, rfl⟩; rfl
  all_goals
    constructor
    · intro h; exact ⟨(fun e => nomatch e), (DhcpEffect.ok_inj h).symm⟩
    · rintro ⟨-, rfl⟩; rfl

theorem retry_timer_eq (c : Client B M V D W S OFFERS OUT)
    (hs : c.started_at.val + 60000 < 2 ^ 64) :
    Client.retry_timer asRef cl inst c = ok (retryOf c) :=
  (retry_timer_effect asRef cl inst c _).mpr
    ⟨fun _ => by rw [U64.max_eq]; have : (2 : Nat) ^ 64 = 18446744073709551616 := rfl; omega, rfl⟩

/-- A `retry_timer` that answered `o` answered `retryOf`. -/
theorem retry_timer_ok {c : Client B M V D W S OFFERS OUT} {o : Option Timer}
    (h : Client.retry_timer asRef cl inst c = ok o) : o = retryOf c :=
  ((retry_timer_effect asRef cl inst c o).mp h).2

end DhcpClientTimers
