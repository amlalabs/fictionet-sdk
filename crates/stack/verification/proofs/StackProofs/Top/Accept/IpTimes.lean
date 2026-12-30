import IpLayer.Top.Runs.OwnClock
import StackProofs.Acceptance.WholeStack

/-! # The times on IP's record

They never go back, and none is after the last call (`IpTimes`): a call puts only events of its own time on record. -/

set_option autoImplicit false

namespace StackAccept

open IpLayerTop

/-- No time on the record `log` of IP is before that of an earlier event, and none is after `now`. -/
structure IpTimes (s : Settings) (log : List IpNativeRoutedEv) (now : Nat) : Prop where
  latest : (ipRules s).latest log ≤ now
  rise : TimesRise (ipRules s) log

namespace IpTimes

variable {s : Settings} {log more : List IpNativeRoutedEv} {now then_ : Nat}

theorem start (s : Settings) (now : Nat) : IpTimes s [] now where
  latest := Nat.zero_le _
  rise := fun _ _ _ _ is => absurd is.symm (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))

/-- A later call whose events have its time. -/
theorem step (old : IpTimes s log now) (later : now ≤ then_) (at_ : (ipRules s).At then_ more) : IpTimes s (log ++ more) then_ := by
  have latest : (ipRules s).latest (log ++ more) ≤ then_ := by
    rw [IpLayerTop.latest_append]
    exact max_le (old.latest.trans later) (latest_le_of_at _ _ _ at_)
  refine ⟨latest, fun before e after t is time => ?_⟩
  rcases List.append_eq_append_iff.mp is with ⟨new, rfl, rfl⟩ | ⟨rest, rfl, split⟩
  · rw [at_ e (by simp) t time]
    rw [← List.append_assoc, IpLayerTop.latest_append] at latest
    exact (Nat.le_max_left _ _).trans latest
  · cases rest with
    | nil =>
      obtain rfl : e :: after = more := split
      rw [at_ e List.mem_cons_self t time]
      rw [List.append_nil] at old
      exact old.latest.trans later
    | cons first rest =>
      obtain ⟨rfl, -⟩ := List.cons.inj split
      exact old.rise before e rest t rfl time

end IpTimes

end StackAccept
