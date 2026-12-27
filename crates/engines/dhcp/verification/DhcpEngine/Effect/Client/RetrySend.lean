import FictionetEngineDhcp.Groups.Client_resend
import DhcpEngine.Effect.Result
import FictionetEngineDhcp.Groups.Client_retry_send

/-! # `Client::retry_send`, the one place proofs read it

Form: Run + iff (`RetrySendRun`, `retry_send_effect`).

A retransmission's send: SELECTING first prepares the DHCPDISCOVER
(`Client.prepare_discover`); then the phase's resend (`Client.resend`)
queues its message (`Client.emit`) and times the next one with the backoff
(`Client.schedule_retry`) or toward the renewal target
(`Client.schedule_renewal`), or, with nothing to resend, clears the timer.
`retry_send_effect` states a run as `RetrySendRun`, with `RetryPrepared`
for its first part. It is the only proof that unfolds `Client.retry_send`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S E : Type _} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- The first part of a `retry_send`: SELECTING prepares the DHCPDISCOVER;
the other phases keep the client. -/
inductive RetryPrepared (c : Client B M V D W S OFFERS OUT) (old : U32) :
    Client B M V D W S OFFERS OUT → Prop
  | selecting {c₁ : Client B M V D W S OFFERS OUT} (phase : c.phase = Phase.Selecting)
      (prepare : Client.prepare_discover asRef cl inst c old = ok c₁) : RetryPrepared c old c₁
  | other (phase : c.phase ≠ Phase.Selecting) : RetryPrepared c old c

/-- A run of `Client::retry_send`: one constructor per resend outcome. -/
inductive RetrySendRun (c : Client B M V D W S OFFERS OUT) (entropy : E) (old : U32) :
    Client B M V D W S OFFERS OUT → Prop
  | backoff {c₁ c₂ c₃ : Client B M V D W S OFFERS OUT} {kind : Kind}
      (prepared : RetryPrepared asRef cl inst c old c₁)
      (resend : Client.resend asRef cl inst c₁ = ok (.Backoff kind))
      (emit : Client.emit asRef cl inst c₁ kind = ok c₂)
      (retry : Client.schedule_retry asRef cl inst EInst c₂ entropy = ok c₃) :
      RetrySendRun c entropy old c₃
  | renewal {c₁ c₂ c₃ : Client B M V D W S OFFERS OUT} {kind : Kind} {target : Option U64}
      (prepared : RetryPrepared asRef cl inst c old c₁)
      (resend : Client.resend asRef cl inst c₁ = ok (.Renewal kind target))
      (emit : Client.emit asRef cl inst c₁ kind = ok c₂)
      (renewal : Client.schedule_renewal asRef cl inst EInst c₂ entropy target = ok c₃) :
      RetrySendRun c entropy old c₃
  | nothing {c₁ : Client B M V D W S OFFERS OUT}
      (prepared : RetryPrepared asRef cl inst c old c₁)
      (resend : Client.resend asRef cl inst c₁ = ok .Nothing) :
      RetrySendRun c entropy old { c₁ with next_at := none }

/-- The effect lemma of `Client::retry_send`. -/
theorem retry_send_effect (c : Client B M V D W S OFFERS OUT) (entropy : E) (old : U32)
    (c' : Client B M V D W S OFFERS OUT) :
    Client.retry_send asRef cl inst EInst c entropy old = ok c' ↔
      RetrySendRun asRef cl inst EInst c entropy old c' := by
  unfold Client.retry_send
  constructor
  · intro h
    obtain ⟨c₁, h1, h⟩ := bind_eq_ok.mp h
    have p : RetryPrepared asRef cl inst c old c₁ := by
      cases hp : c.phase <;> rw [hp] at h1
      case Selecting => exact .selecting hp h1
      all_goals rw [← ok_inj h1]; exact .other (by simp [hp])
    obtain ⟨r, hr, h⟩ := bind_eq_ok.mp h
    cases r with
    | Backoff kind =>
      obtain ⟨c₂, he, h⟩ := bind_eq_ok.mp h
      exact .backoff p hr he h
    | Renewal kind target =>
      obtain ⟨c₂, he, h⟩ := bind_eq_ok.mp h
      exact .renewal p hr he h
    | Nothing =>
      rw [← ok_inj h]
      exact .nothing p hr
  · intro run
    cases run with
    | backoff p hr he hs =>
      refine bind_eq_ok.mpr ⟨_, ?_, bind_eq_ok.mpr ⟨_, hr, bind_eq_ok.mpr ⟨_, he, hs⟩⟩⟩
      cases p with
      | selecting hp hpd => rw [hp]; exact hpd
      | other hne => cases hp : c.phase <;> first | rfl | exact absurd hp hne
    | renewal p hr he hs =>
      refine bind_eq_ok.mpr ⟨_, ?_, bind_eq_ok.mpr ⟨_, hr, bind_eq_ok.mpr ⟨_, he, hs⟩⟩⟩
      cases p with
      | selecting hp hpd => rw [hp]; exact hpd
      | other hne => cases hp : c.phase <;> first | rfl | exact absurd hp hne
    | nothing p hr =>
      refine bind_eq_ok.mpr ⟨_, ?_, bind_eq_ok.mpr ⟨_, hr, rfl⟩⟩
      cases p with
      | selecting hp hpd => rw [hp]; exact hpd
      | other hne => cases hp : c.phase <;> first | rfl | exact absurd hp hne

end DhcpEffect
