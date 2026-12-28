import TcpLayer.Lemmas.NoHangs.AskBit
import TcpLayer.Lemmas.NoHangs.Deferred.MarkedIdle
import TcpLayer.Lemmas.NoHangs.Prepare.Weight
import TcpLayer.Lemmas.Timers.Burst.ProbeWork

/-! # Marking a row deferred leaves it no more probes of a closed window to send -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec.HostForm
open TcpLayerTopTimersBurst
open TcpLayerTopTimersChosen (deferRow)

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {B E : Type} {now : U64} {c armed : conn.Conn B E} {plan : output.Plan}

/-- The mark keeps the persist timer or stops it, or, before the first probe, starts it at the row's clock. -/
theorem deferRow_persist (arm : ArmedOf now c armed) :
    (deferRow armed).incarnation.timers.persist = c.incarnation.timers.persist ∨
      (deferRow armed).incarnation.timers.persist = seq.FAR ∨
      c.incarnation.retrans.probe_ms = 0#u64 ∧
        (deferRow armed).incarnation.timers.persist = TcpEffect.persistFrom c c.now := by
  rcases arm with rfl | ⟨_, _, rfl⟩
  · change (TcpEffect.waitTimers armed).persist = _ ∨ (TcpEffect.waitTimers armed).persist = _ ∨
      _ ∧ (TcpEffect.waitTimers armed).persist = _
    unfold TcpEffect.waitTimers
    split
    · rcases TcpEffect.waitTimersFrom_cases armed armed.now with same | ⟨-, unprobed, -, -, -, -, moved⟩
      · exact .inl (by rw [same])
      · exact .inr (.inr ⟨unprobed, by rw [moved]⟩)
    · exact .inl rfl
  · have still := congrArg conn.Timers.persist (TcpEffect.waitTimers_deferred (self := TcpEffect.armDeferredRow c now) rfl)
    exact (TcpEffect.armDeferredPersist_or c now).imp still.trans fun far => .inl (still.trans far)

/-- The mark ends the wait for a next probe only while a probe is owed. -/
theorem armed_probe_ms (why : TcpEffect.ArmsDeferred c plan) :
    (TcpEffect.armDeferredRetrans c now).probe_ms = c.incarnation.retrans.probe_ms ∨
      (TcpEffect.armDeferredRetrans c now).probe_ms = 0#u64 ∧ c.incarnation.retrans.probe_owed = .Owed := by
  unfold TcpEffect.armDeferredRetrans
  cases handoff : c.incarnation.retrans.first_handoff with
  | None => exact (why.first handoff).2.imp Eq.symm fun owed => ⟨rfl, owed.1⟩
  | Deferred => exact .inl rfl

theorem deferRow_ask_le {e : Nat} (arm : ArmedOf now c armed) : askBit e (deferRow armed) ≤ askBit e c := by
  have sooner (_ : TcpEffect.probing c = true) (probed : c.incarnation.retrans.probe_ms ≠ 0#u64) :
      reachedAt (deferRow armed).incarnation.timers.persist e ≤ reachedAt c.incarnation.timers.persist e := by
    rcases deferRow_persist arm with same | far | ⟨unprobed, _⟩
    · rw [same]
    · rw [far, reachedAt_far]; exact Nat.zero_le _
    · exact absurd unprobed probed
  rcases arm with rfl | ⟨_, why, rfl⟩
  · exact askBit_persist_le (wake := armed.incarnation.timers.wake) sooner
  · rcases armed_probe_ms (now := now) why with same | ⟨-, owed⟩
    · exact (congrArg (fun ms => askBit e { c with
        incarnation.retrans.probe_ms := ms
        incarnation.timers.persist := (deferRow (TcpEffect.armDeferredRow c now)).incarnation.timers.persist })
        same).le.trans (askBit_persist_le (wake := c.incarnation.timers.wake) sooner)
    · exact ((askBit_of_owed (row := deferRow (TcpEffect.armDeferredRow c now)) owed).trans (askBit_of_owed owed).symm).le

/-- `since`: SND.UNA last moved at the row's clock or before, so the persist timer starts no sooner than the first
probe is due. -/
theorem deferRow_probeWork_le {clk : U64} (arm : ArmedOf now c armed)
    (since : c.incarnation.retrans.una_since.val ≤ c.now.val) :
    probeWork clk (deferRow armed) ≤ probeWork clk c := by
  have persist (probes : TcpEffect.probing c = true) :
      timerReached (deferRow armed).incarnation.timers.persist clk ≤ probeReached clk c := by
    rcases deferRow_persist arm with same | far | ⟨unprobed, at_⟩
    · rw [same]; exact le_max_right _ _
    · rw [far, timerReached_far]; exact Nat.zero_le _
    · refine (timerReached_later ?_ clk).trans (le_max_left _ _)
      rw [at_, TcpEffect.persistFrom_shut (TcpEffect.probing_iff.mp probes).1, TcpEffect.probeAt_of_unprobed unprobed,
        core.num.U64.saturating_add_val_eq, core.num.U64.saturating_add_val_eq]
      exact min_le_min le_rfl (Nat.add_le_add_right since _)
  rcases arm with rfl | ⟨_, why, rfl⟩
  · exact probeWork_le id id rfl rfl (.inr rfl) le_rfl persist
  · rcases armed_probe_ms why with same | ⟨unprobed, owed⟩
    · exact probeWork_le id id same rfl (.inr rfl) le_rfl persist
    · exact probeWork_le_of_owed id id unprobed owed (.inr rfl)

end TcpLayerNoHangs
