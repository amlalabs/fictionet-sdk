import FictionetEngineDhcp.Groups.Client_broadcast_tried
import DhcpEngine.Effect.Result
import DhcpEngine.Effect.Client.Reached
import DhcpEngine.Effect.Client.BroadcastTried
import FictionetEngineDhcp.Groups.Client_retry_or_give_up

/-! # `Client::retry_or_give_up`, the one place proofs read it

Form: one equation lemma (`retry_or_give_up_eq`), since the call always answers.

`retry_or_give_up` gives up once the attempts are spent and the exchange has
broadcast, else retries (`retry_or_give_up_eq`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpClientTimers

variable {B M V D W S : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

theorem retry_or_give_up_eq (c : Client B M V D W S OFFERS OUT) :
    Client.retry_or_give_up asRef cl inst c =
      ok (if decide (c.config.request_attempts ≤ c.tries) && triedOf c then some .GiveUp
        else some .Retry) := by
  unfold Client.retry_or_give_up
  rw [broadcast_tried_eq, bind_ok, ite_ok]

end DhcpClientTimers

namespace DhcpClientStart

section Moved_8749

variable {B M V D W S : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- `Client.retry_or_give_up` names a give-up once the configured attempts
are made and the exchange has broadcast, else a retransmission. -/
theorem retry_or_give_up_spec (c : Client B M V D W S OFFERS OUT) (o : Option Timer)
    (h : Client.retry_or_give_up asRef cl inst c = ok o) :
    o = some .Retry ∨
      (o = some .GiveUp ∧ c.config.request_attempts.val ≤ c.tries.val ∧
        Client.broadcast_tried asRef cl inst c = ok true) := by
  unfold Client.retry_or_give_up at h
  obtain ⟨b, hb, h⟩ := DhcpEffect.bind_eq_ok.mp h
  by_cases hc : (c.config.request_attempts <= c.tries) && b
  · rw [ite_eq_left hc, Result.ok.injEq] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    right
    refine ⟨h.symm, (UScalar.le_equiv _ _).1 hc.1, ?_⟩
    rw [hb, hc.2]
  · rw [ite_eq_right hc, Result.ok.injEq] at h
    exact Or.inl h.symm

end Moved_8749

end DhcpClientStart

namespace DhcpClientStageRenew

section Moved_x

variable {B M V D W S : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- `Client.retry_or_give_up` answers a retransmission or a give-up. -/
theorem retry_or_give_up_cases (c : Client B M V D W S OFFERS OUT) (o : Option Timer)
    (h : Client.retry_or_give_up asRef cl inst c = ok o) :
    o = some .GiveUp ∨ o = some .Retry := by
  unfold Client.retry_or_give_up at h
  obtain ⟨b, -, h⟩ := DhcpEffect.bind_eq_ok.mp h
  split at h
  · exact Or.inl (DhcpEffect.ok_inj h).symm
  · exact Or.inr (DhcpEffect.ok_inj h).symm

end Moved_x

end DhcpClientStageRenew
