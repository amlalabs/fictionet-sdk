import DnsEngine.Lemmas.Responder.Rate.Story

/-! # What a network that owes replies has asked for

An account is debited once for each reply and earns the rate each second. So its balance tells how much its network has asked for since the
account was last full (`Owes`), or since any reply before which nothing is known (`OwesFrom`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open responder.rate (Account Config Verdict)
open DnsEffect.Responder.Rate

set_option autoImplicit false

namespace DnsRate

/-- How many of these calls were made from the second `first` on. -/
def since (calls : List Asked) (first : Nat) : Nat := calls.countP fun one => first ≤ one.second

variable {settings : Config} {calls : List Asked} {one start : Asked} {old new : Account}

theorem askedSince_eq (network : Bool × List Bool) (first : Nat) (asked : List Asked) :
    askedSince settings network first asked = since (own settings network asked) first := by
  simp [askedSince, verdictsFor, since, own, List.countP_eq_length_filter, List.filter_filter, Bool.and_comm]

/-- The replies that the rate allows, as an integer. -/
theorem allowed_eq {first last : Nat} (inTime : first ≤ last) :
    (allowed settings first last : Int) = settings.responses_per_second.val * (last - first + 1) := by
  rw [allowed, Nat.cast_mul, Nat.cast_sub (by omega)]
  push_cast
  ring

private theorem since_append {first : Nat} (late : first ≤ one.second) : since (calls ++ [one]) first = since calls first + 1 := by
  simp [since, late]

/-- The account was full at one of the calls, and since then its network asked for all that the account now lacks. What the network asked for since
any later second, together with a window's worth, is no less than what the account lacks and what it earned since. -/
def Owes (settings : Config) (calls : List Asked) (account : Account) : Prop :=
  (∀ one, calls.getLast? = some one → account.second.val = one.second) ∧ ∃ full ∈ calls, full.second ≤ account.second.val ∧
    (settings.responses_per_second.val * (account.second.val - full.second + 1) : Int) ≤ account.balance.val + since calls full.second ∧
    ∀ first ≤ account.second.val, full.second ≤ first → (settings.responses_per_second.val * (account.second.val - first + 1) : Int) ≤
      account.balance.val + since calls first + settings.responses_per_second.val * settings.window_s.val

theorem owes_full (counted : Full settings one.second one.verdict new) : Owes settings (calls ++ [one]) new := by
  have some : 1 ≤ since (calls ++ [one]) one.second := by rw [since_append le_rfl]; omega
  have := earned_nonneg settings (Int.natCast_nonneg settings.window_s.val)
  refine ⟨by simp [counted.second], one, by simp, counted.second.ge, ?_, fun first early late => ?_⟩
  · rw [counted.second, counted.balance]
    linarith
  · obtain rfl : first = one.second := by have := counted.second; omega
    rw [counted.second, counted.balance]
    linarith

theorem owes_earned (before : Owes settings calls old) (sound : Sound settings old) (counted : Earned settings old one.second one.verdict new)
    (forward : old.second.val ≤ one.second) : Owes settings (calls ++ [one]) new := by
  have now_ : new.second.val = one.second := by have := counted.second; omega
  have debit := counted.debited.debit
  have owes := sound.owes
  obtain ⟨-, full, member, early, owed, all⟩ := before
  rw [now_] at debit
  refine ⟨by simp [now_], full, by simp [member], by omega, ?_, fun first inTime late => ?_⟩
  · rw [now_, since_append (by omega)]
    push_cast
    linarith
  · rw [now_] at inTime ⊢
    rw [since_append inTime]
    push_cast
    by_cases there : first ≤ old.second.val
    · have := all first there late
      linarith
    · have := earned_nonneg settings (seconds := first - old.second.val - 1) (by omega)
      linarith

/-- What is known of an account since a reply to its network at the second `first`: its clock may have been ahead by 5 seconds there, and it may
have owed a window's worth. -/
def OwesFrom (settings : Config) (first : Nat) (calls : List Asked) (account : Account) : Prop :=
  (∀ one ∈ calls, one.second ≤ account.second.val) ∧
    (settings.responses_per_second.val * (account.second.val - first) + 1 : Int) ≤
      account.balance.val + since calls first + settings.responses_per_second.val * (settings.window_s.val + 5)

theorem owesFrom_start (counted : Earned settings old start.second start.verdict new) : OwesFrom settings start.second [start] new := by
  have owes := counted.sound.owes
  have second := counted.second
  have := earned_nonneg settings (seconds := start.second + 5 - new.second.val)
    (by have := counted.back; omega)
  refine ⟨by simp [second], ?_⟩
  simp only [since, le_refl, decide_true, List.countP_cons_of_pos, List.countP_nil]
  push_cast
  linarith

theorem owesFrom_earned (before : OwesFrom settings start.second calls old) (counted : Earned settings old one.second one.verdict new)
    (forward : start.second ≤ one.second) : OwesFrom settings start.second (calls ++ [one]) new := by
  have debit := counted.debited.debit
  have second := counted.second
  refine ⟨fun other member => ?_, ?_⟩
  · rcases List.mem_append.mp member with member | member
    · exact (before.1 other member).trans (second ▸ le_max_left _ _)
    · exact List.mem_singleton.mp member ▸ second ▸ le_max_right _ _
  · rw [since_append forward]
    push_cast
    have := before.2
    linarith

end DnsRate
