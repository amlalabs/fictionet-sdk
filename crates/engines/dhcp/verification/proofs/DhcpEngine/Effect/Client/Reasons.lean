import DhcpEngine.Effect.Client.Within
import DhcpEngine.Effect.Client.OutputRoom
import DhcpEngine.Effect.Client.Room
import DhcpEngine.Effect.Client.Tick
import DhcpEngine.Effect.Client.ElapsedTo

/-! # Reasons for declining a clock reading or returning a packet -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp DhcpEngineRfc

namespace DhcpEffect

variable {B M O Q V W S E : Type}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S) (EInst : Entropy E)
  {c : Client B M O Q V W S} {t : fictionet_core.Time}

theorem exceeded (h : Client.within asRef cl inst c = ok false) : clOutside c := by
  by_contra inside
  unfold Dhcp.ClientCountersExceeded at inside
  rw [DhcpEngineClient.within_true asRef cl inst c (by omega) (by omega) (by omega)] at h
  cases ok_inj h

theorem inside (h : Client.within asRef cl inst c = ok true) : ¬ clOutside c := by
  obtain ⟨_, _, _⟩ := DhcpClientView.within_fresh asRef cl inst c h
  unfold Dhcp.ClientCountersExceeded
  omega

theorem no_room (h : Client.room asRef cl inst c = ok false) : clNoRoom inst c := by
  have room := (room_effect asRef cl inst c false).mp h
  generalize e : false = b at room
  cases room with
  | full out => exact Or.inl (output_full asRef cl inst out)
  | room => contradiction
  | offer out phase view =>
    have bound := mt (UScalar.lt_equiv _ _).mpr (of_decide_eq_false e.symm)
    exact Or.inr ⟨phase, _, view, by simpa using Nat.le_of_not_gt bound⟩

theorem backwards (h : Client.elapsed_to asRef cl inst c t = ok none) :
    clBadTime c.config.opened_ms.val c t := by
  left
  apply Nat.lt_of_not_ge
  intro le
  obtain ⟨_, read, -⟩ := elapsed_of_le asRef cl inst c t le
  rw [read] at h
  cases ok_inj h

theorem advance_refused {c' : Client B M O Q V W S} {entropy : E} {ms : U64}
    (time : t.micros.val / 1000 = c.config.opened_ms.val + c.now.val + ms.val)
    (run : Client.advance asRef cl inst EInst c entropy ms = ok (false, c')) :
    c' = c ∧ clBadTime c.config.opened_ms.val c t := by
  cases (tick_effect asRef cl inst EInst c entropy ms _).mp run with
  | outside h => exact ⟨rfl, Or.inr (Or.inl (exceeded asRef cl inst h))⟩
  | too_far _ limit room far =>
    rw [DhcpEngineClient.limit_eq] at limit
    rw [← ok_inj limit, DhcpEngineClient.limit_val] at room
    have := (UScalar.lt_equiv _ _).mp far
    exact ⟨rfl, Or.inr (Or.inr (by omega))⟩

end DhcpEffect
