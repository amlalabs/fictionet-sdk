import DhcpEngine.Lemmas.Client.Stage
import DhcpEngine.Effect.Client.FireTimer
import DhcpEngine.Effect.Client.FireOrdinary
import DhcpEngine.Lemmas.Client.Run.Step

/-! # Which timer the client fires, read back from `Client.timer`

`Client.timer` (`crates/engines/dhcp/src/lib.rs`) names the due timer, expiry
first. The facts below read a named timer back into the state that named
it: a start comes only from INIT or INIT-REBOOT at the retransmission
moment, a choice only from SELECTING with an offer at the end of the
collection window, a give-up only from REQUESTING, REBOOTING or INFORMING at
the retransmission moment once the exchange has broadcast. None comes with
a lease under check. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpClientView (bind_eq_ok)

namespace DhcpClientStart

section Timer

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- A start is named only in INIT or INIT-REBOOT, with no lease under check,
once the retransmission moment has come. -/
theorem timer_start (c : Client B M V D W S OFFERS OUT)
    (h : Client.timer asRef cl inst c = ok (some .Start)) :
    (c.phase = .Init ∨ c.phase = .InitReboot) ∧ c.candidate = none ∧
      ∃ x, c.next_at = some x ∧ x.val ≤ c.now.val := by
  obtain ⟨hc, b2, b1, h⟩ := timer_ordinary asRef cl inst c .Start h (Or.inl rfl)
  rcases (timer_after_expiry_spec asRef cl inst c false b2 b1 .Start h (Or.inl rfl)).2 with
    ⟨h1, -⟩ | ⟨-, hn, hr⟩
  · cases h1
  · exact ⟨(retry_timer_spec asRef cl inst c _ hr).1 rfl, hc, hn⟩

/-- A choice is named only in SELECTING with an offer, with no lease under
check, once the collection window has closed. -/
theorem timer_choose (c : Client B M V D W S OFFERS OUT)
    (h : Client.timer asRef cl inst c = ok (some .Choose)) :
    c.phase = .Selecting ∧ c.candidate = none ∧ 0 < c.offer_count.val ∧
      ∃ x, c.choose_at = some x ∧ x.val ≤ c.now.val := by
  obtain ⟨hc, b2, b1, h⟩ := timer_ordinary asRef cl inst c .Choose h (Or.inr (Or.inl rfl))
  rcases (timer_after_expiry_spec asRef cl inst c false b2 b1 .Choose h (Or.inr (Or.inl rfl))).2
    with ⟨-, hp, ho, hx⟩ | ⟨h1, -⟩
  · exact ⟨hp, hc, ho, hx⟩
  · rcases h1 with h1 | h1 <;> cases h1

/-- A give-up is named only in REQUESTING or REBOOTING once the configured
attempts are made, or in INFORMING, with no lease under check, at the
retransmission moment, once the exchange has broadcast. -/
theorem timer_give_up (c : Client B M V D W S OFFERS OUT)
    (h : Client.timer asRef cl inst c = ok (some .GiveUp)) :
    c.candidate = none ∧ (∃ x, c.next_at = some x ∧ x.val ≤ c.now.val) ∧
      Client.broadcast_tried asRef cl inst c = ok true ∧
      ((c.phase = .Requesting ∨ c.phase = .Rebooting) ∨ c.phase = .Informing) := by
  obtain ⟨hc, b2, b1, h⟩ := timer_ordinary asRef cl inst c .GiveUp h (Or.inr (Or.inr rfl))
  rcases (timer_after_expiry_spec asRef cl inst c false b2 b1 .GiveUp h
    (Or.inr (Or.inr rfl))).2 with ⟨h1, -⟩ | ⟨-, hn, hr⟩
  · cases h1
  · rcases (retry_timer_spec asRef cl inst c _ hr).2.1 rfl with ⟨hp, -, hb⟩ | ⟨hp, hb⟩
    · exact ⟨hc, hn, hb, Or.inl hp⟩
    · exact ⟨hc, hn, hb, Or.inr hp⟩

end Timer

end DhcpClientStart
