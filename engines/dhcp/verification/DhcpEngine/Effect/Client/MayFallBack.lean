import FictionetEngineDhcp.Groups.Client_may_fall_back
import DhcpEngine.Effect.Result

/-! # `Client::may_fall_back`, the one place proofs read it

A rebooting client that gave up may fall back to the lease it remembers
when the configuration allows it, the lease has not expired, and no
DHCPNAK refused the reboot. Form: Run + iff (`MayFallBackRun`,
`may_fall_back_effect`); `may_fall_back_effect` is the only proof that
unfolds `Client.may_fall_back`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S : Type _} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- A run of `Client::may_fall_back`. -/
inductive MayFallBackRun (c : Client B M V D W S OFFERS OUT) : Bool → Prop
  | none (remembered : c.remembered = none) : MayFallBackRun c false
  | some {l : Lease B} {expired : Bool} (remembered : c.remembered = some l)
      (reached : reached c.now l.expires = ok expired) :
      MayFallBackRun c ((c.config.reboot_fallback && !expired) && !c.reboot_rejected)

private theorem decide_not (b : Bool) : decide (¬ b = true) = !b := by cases b <;> rfl

/-- The effect lemma of `Client::may_fall_back`. -/
theorem may_fall_back_effect (c : Client B M V D W S OFFERS OUT) (b : Bool) :
    Client.may_fall_back asRef cl inst c = ok b ↔ MayFallBackRun c b := by
  unfold Client.may_fall_back
  constructor
  · intro h
    cases hr : c.remembered with
    | none =>
      rw [hr] at h
      rw [← ok_inj h]
      exact .none hr
    | some l =>
      rw [hr] at h
      obtain ⟨e, he, h⟩ := bind_eq_ok.mp h
      rw [← ok_inj h]
      simp only [decide_not]
      exact .some hr he
  · intro run
    cases run with
    | none hr => rw [hr]
    | some hr he =>
      rw [hr]
      refine bind_eq_ok.mpr ⟨_, he, ?_⟩
      simp only [decide_not]

/-- What a fall-back to the remembered lease `l` needs: the lease
remembered and not expired, a configuration that allows it, and no refused
reboot. -/
structure FallBackAllowed (c : Client B M V D W S OFFERS OUT) (l : Lease B) : Prop where
  remembered : c.remembered = some l
  unexpired : reached c.now l.expires = ok false
  allowed : c.config.reboot_fallback = true
  accepted : c.reboot_rejected = false

/-- `Client::may_fall_back` answering `true`, read back from its run. -/
theorem may_fall_back_true (c : Client B M V D W S OFFERS OUT)
    (h : Client.may_fall_back asRef cl inst c = ok true) : ∃ l, FallBackAllowed c l := by
  have key : ∀ b, MayFallBackRun c b → b = true → ∃ l, FallBackAllowed c l := by
    intro b r hb
    cases r with
    | none hr => cases hb
    | @some l e hr he =>
      revert hb
      cases e <;> cases hf : c.config.reboot_fallback <;> cases hj : c.reboot_rejected <;>
        simp_all
      exact ⟨l, { remembered := hr, unexpired := he, allowed := hf, accepted := hj }⟩
  exact key true ((may_fall_back_effect asRef cl inst c true).mp h) rfl

end DhcpEffect
