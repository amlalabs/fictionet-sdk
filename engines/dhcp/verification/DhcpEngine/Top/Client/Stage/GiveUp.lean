import DhcpEngine.Step.Client.Stage.GiveUp.Inform
import DhcpEngine.Step.Client.Stage.GiveUp.Keep
import DhcpEngine.Step.Client.Stage.GiveUp.Fail

/-! # `GiveUpOk`: a give-up is the spec's `informGiveUp`, `giveUpKeep` or
`giveUp` step

The pump round that fires `Timer.GiveUp` runs `Client.give_up` in
INFORMING, REBOOTING or REQUESTING, at the retransmission moment, once the
exchange has broadcast. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)
open DhcpClientView

namespace DhcpClientStart

section GiveUp

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- `GiveUpOk`: the give-up step of every run. -/
theorem give_up_ok : GiveUpOk (OFFERS := OFFERS) (OUT := OUT) asRef cl inst EInst := by
  intro _ config vals entropy c c₁ g T hI hF ht hf
  obtain ⟨hcand, hnext, hbt, hph⟩ := timer_give_up asRef cl inst c ht
  rw [fire_ordinary_of asRef cl inst EInst entropy c .GiveUp ht (Or.inr (Or.inr rfl))] at hf
  obtain ⟨hroomb, hgu⟩ := fire_ordinary_true asRef cl inst EInst entropy c c₁ .GiveUp hf
  have hgu' : Client.give_up asRef cl inst EInst c entropy = ok c₁ := hgu
  have hroom := output_room_true asRef cl inst c hroomb _ hI.queue
  have htried : triedOf c = true := by
    rw [broadcast_tried_eq] at hbt; exact ok_inj hbt
  have hcfg := hI.config_eq
  subst hcfg
  have hev : eventOf asRef cl inst c .GiveUp = some (.giveUp c.now.val) := rfl
  rw [hev]
  unfold Client.give_up at hgu'
  rcases hph with (hp | hp) | hp
  · rw [hp] at hgu'
    exact give_up_fail_step asRef cl inst EInst vals entropy c c₁ g T hI hF (Or.inl hp) hcand
      hnext htried hroom hgu'
  · rw [hp] at hgu'
    obtain ⟨b, hb, hgu'⟩ := bind_eq_ok _ _ _ hgu'
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hgu'
      exact give_up_fail_step asRef cl inst EInst vals entropy c c₁ g T hI hF (Or.inr hp) hcand
        hnext htried hroom hgu'
    | true =>
      simp only [↓reduceIte] at hgu'
      obtain ⟨l, hl, hlive⟩ := may_fall_back_true asRef cl inst c hb
      exact give_up_keep_step asRef cl inst EInst vals entropy c c₁ g T hI hp hcand hnext htried
        hroom l hl hlive hgu'
  · rw [hp] at hgu'
    exact give_up_inform_step asRef cl inst EInst vals entropy c c₁ g T hI hp hcand hnext htried
      hroom hgu'

end GiveUp

end DhcpClientStart
