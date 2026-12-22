import FictionetEngineDhcp.Groups.Client_inform_or_zero
import DhcpEngine.Effect.Result
import FictionetEngineDhcp.Groups.Client_give_up
import FictionetEngineDhcp.Groups.Client_give_up_inform

/-! # `Client::give_up`, the one place proofs read it

Form: Run + iff (`GiveUpRun`, `give_up_effect`).

`give_up` ends an exchange that ran out of tries: an INFORM exchange ends
with defaults (`Client.give_up_inform`), a reboot falls back to the
remembered lease when it may (`Client.may_fall_back`, `Client.fall_back`),
and everything else fails and restarts (`Client.fail`).
`give_up_effect` states a run as `GiveUpRun`. It is the only proof that
unfolds `Client.give_up`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S E : Type _} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- A run of `Client::give_up`: one constructor per outcome. -/
inductive GiveUpRun (c : Client B M V D W S OFFERS OUT) (entropy : E) :
    Client B M V D W S OFFERS OUT → Prop
  | inform {c₁ : Client B M V D W S OFFERS OUT} (phase : c.phase = Phase.Informing)
      (give_up : Client.give_up_inform asRef cl inst c = ok c₁) : GiveUpRun c entropy c₁
  | fall_back {c₁ : Client B M V D W S OFFERS OUT} (phase : c.phase = Phase.Rebooting)
      (may : Client.may_fall_back asRef cl inst c = ok true)
      (fall_back : Client.fall_back asRef cl inst c = ok c₁) : GiveUpRun c entropy c₁
  | reboot_fail {c₁ : Client B M V D W S OFFERS OUT} (phase : c.phase = Phase.Rebooting)
      (may : Client.may_fall_back asRef cl inst c = ok false)
      (fail : Client.fail asRef cl inst EInst c entropy = ok c₁) : GiveUpRun c entropy c₁
  | fail {c₁ : Client B M V D W S OFFERS OUT} (rebooting : c.phase ≠ Phase.Rebooting)
      (informing : c.phase ≠ Phase.Informing)
      (fail : Client.fail asRef cl inst EInst c entropy = ok c₁) : GiveUpRun c entropy c₁

/-- The effect lemma of `Client::give_up`. -/
theorem give_up_effect (c : Client B M V D W S OFFERS OUT) (entropy : E)
    (c' : Client B M V D W S OFFERS OUT) :
    Client.give_up asRef cl inst EInst c entropy = ok c' ↔
      GiveUpRun asRef cl inst EInst c entropy c' := by
  unfold Client.give_up
  constructor
  · intro h
    cases hp : c.phase <;> rw [hp] at h
    case Rebooting =>
      obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
      cases b
      · exact .reboot_fail hp hb h
      · exact .fall_back hp hb h
    case Informing => exact .inform hp h
    all_goals exact .fail (by simp [hp]) (by simp [hp]) h
  · intro run
    cases run with
    | inform hp h => rw [hp]; exact h
    | fall_back hp hb h => rw [hp]; exact bind_eq_ok.mpr ⟨_, hb, h⟩
    | reboot_fail hp hb h => rw [hp]; exact bind_eq_ok.mpr ⟨_, hb, h⟩
    | fail hr hi h =>
      cases hp : c.phase <;> first | exact h | exact absurd hp hr | exact absurd hp hi

end DhcpEffect
