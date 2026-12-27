import StackProofs.Acceptance.HopOctets
import StackProofs.Acceptance.LinkFailure
import StackProofs.Acceptance.WholeStack

/-! # In its first second a host has given up on no IPv4 hop

Link's rules give a next hop three questions a second apart before they say that nobody answered, so a connection
to an IPv4 address that is not a second old has no such notice to end it (`early_answered`). -/

open Aeneas Aeneas.Std Result fictionet_core FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackAccept

theorem msOf_mono {a b : Int} (le : a ≤ b) : msOf a ≤ msOf b := by unfold msOf; omega

theorem Clocked.after {g : Program} {step : Step} (clock : Clocked g step) : g.now ≤ step.now := by
  unfold Clocked at clock
  rw [clock]
  split <;> omega

/-- No event of Link's record is later than the last call. -/
theorem link_until {o : Offsets} {s : Settings} {steps : List Step} {g : Program} {r : Records} (replay : Replay o s steps g r) :
    (linkRules s).latest r.linkLog ≤ msOf g.now := by
  induction replay with
  | nil => exact Nat.zero_le _
  | next _ step more _ _ _ shown _ _ ih =>
    show (linkRules s).latest (_ ++ more.linkLog) ≤ msOf step.now
    rw [Machines.Calls.latest_append]
    have now := msOf_mono shown.clock.after
    have last := Machines.Calls.latest_le_at shown.link.1.at
    omega

theorem Replay.linkAllowed {o : Offsets} {s : Settings} {steps : List Step} {g : Program} {r : Records}
    (replay : Replay o s steps g r) (some_ : steps ≠ []) : (linkRules s).Allowed r.linkLog := by
  cases replay with
  | nil => exact (some_ rfl).elim
  | next _ _ _ _ _ hold => exact hold.crossed.lower.lower.allowed

/-- Before a second has passed, Link has said of no first hop to an IPv4 address that nobody answered. -/
theorem early_answered {o : Offsets} {s : Settings} {steps : List Step} {g : Program} {r : Records}
    (replay : Replay o s steps g r) (some_ : steps ≠ []) (early : msOf g.now < 1000) {before : Records} {now since : Nat}
    {path : PathKey} {hop : List UInt8} (goes : GoesTo s before now path hop) (v4 : path.ipv6 = false)
    (dst : path.destination.length = 4) : ¬ Unanswered s r since hop := by
  rintro ⟨-, e, mem, _, tells⟩
  exact early_no_failure (replay.linkAllowed some_) (Nat.lt_of_le_of_lt (link_until replay) early) (List.mem_of_mem_drop mem) tells
    (goes_to_four goes v4 dst)

end StackAccept
