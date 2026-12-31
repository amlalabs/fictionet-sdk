import DnsEngine.Lemmas.Responder.Rate.Story

/-! # Which of the replies held back go out truncated

An account counts the replies held back since the last truncated one, up to `slip`. So one in every `slip` of them is truncated (`Story.slips`),
and none with a `slip` of 0 (`Story.drops`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open fictionet_core.addresses (Address)
open responder.rate (Account Config Verdict)
open DnsEffect.Responder.Rate

set_option autoImplicit false

namespace DnsRate

variable {settings : Config} {keep : Address → Address} {accounts : Nat} {asked : List Asked} {rows : List Account}

/-- How many replies ago the last truncated one was, if all since then were held back, this one counted: `slip` after a round is full. -/
private def ago (settings : Config) (account : Account) : Nat := if account.slipped.val = 0 then settings.slip.val else account.slipped.val

/-- Among the last replies, all held back and no more than `slip`, one was truncated if they reach back that far. -/
private def Paced (settings : Config) (calls : List Asked) (account : Account) : Prop :=
  account.slipped.val < settings.slip.val ∧ ∀ held, held <:+ calls.map Asked.verdict → .Send ∉ held → held.length ≤ settings.slip.val →
    held.count .Slip = if ago settings account ≤ held.length then 1 else 0

/-- After a reply that went whole, none in a row were held back. -/
private theorem paced_sent {calls : List Asked} {one : Asked} {account : Account} (slipped : account.slipped.val < settings.slip.val)
    (sent : one.verdict = .Send) : Paced settings (calls ++ [one]) account := by
  refine ⟨slipped, fun held suffix none _ => ?_⟩
  rw [List.map_append, List.map_singleton, sent] at suffix
  rcases List.suffix_concat_iff.mp suffix with rfl | ⟨_, rfl, _⟩
  · have : ago settings account ≠ 0 := by unfold ago; split <;> omega
    simp [this]
  · simp at none

private theorem paced_lasts (slipping : settings.slip.val ≠ 0) : Lasts settings (Paced settings) where
  full counted := paced_sent (counted.sound.slipped slipping) counted.sent
  earned {calls one old new} before _ counted := by
    have slipped := counted.sound.slipped slipping
    by_cases sent : one.verdict = .Send
    · exact paced_sent slipped sent
    refine ⟨slipped, fun held suffix none few => ?_⟩
    obtain ⟨truncated, next⟩ := counted.debited.slips slipping sent
    rw [List.map_append, List.map_singleton] at suffix
    have round := before.1
    rcases List.suffix_concat_iff.mp suffix with rfl | ⟨earlier, rfl, suffix'⟩
    · have : ago settings new ≠ 0 := by unfold ago; split <;> omega
      simp [this]
    · have before := before.2 earlier suffix' (by simp_all) (by simp at few; omega)
      have wraps : (old.slipped.val + 1) % settings.slip.val = if old.slipped.val + 1 = settings.slip.val then 0 else old.slipped.val + 1 := by
        split
        · simp_all
        · exact Nat.mod_eq_of_lt (by omega)
      simp only [List.count_append, List.length_append, List.length_singleton, List.count_singleton, ago] at *
      grind

theorem Story.slips (keeps : Keeps settings keep) (slipping : settings.slip.val ≠ 0) (story : Story settings keep accounts asked rows)
    {network : Bool × List Bool} {held : List Verdict} (none : .Send ∉ held) (many : held.length = settings.slip.val) :
    held <:+: verdictsFor settings network asked → held.count .Slip = 1 := by
  induction story with
  | new => intro inARow; simp_all [verdictsFor]
  | @reply asked _ _ one before counts ih =>
    intro inARow
    by_cases same : networkOf settings one.client.address = network
    · subst same
      have calls : verdictsFor settings (networkOf settings one.client.address) (asked ++ [one]) =
          verdictsFor settings (networkOf settings one.client.address) asked ++ [one.verdict] := by simp [verdictsFor]
      rw [calls] at inARow
      rcases List.infix_concat_iff.mp inARow with suffix | earlier
      · obtain ⟨rest, rfl, -⟩ := (List.suffix_concat_iff.mp suffix).resolve_left (by rintro rfl; exact slipping many.symm)
        rw [← calls] at suffix
        obtain ⟨row, paced, -⟩ := (Story.reply one before counts).held keeps (paced_lasts slipping) (fun sent => none (by simp [sent]))
        have := paced.2 _ suffix none many.le
        have : ago settings row ≤ settings.slip.val := by have := paced.1; unfold ago; split <;> omega
        simp_all
      · exact ih earlier
    · exact ih (by simpa [verdictsFor, same] using inARow)

theorem Story.drops (never : settings.slip.val = 0) (story : Story settings keep accounts asked rows) : ∀ one ∈ asked, one.verdict ≠ .Slip := by
  induction story with
  | new => simp
  | reply one _ counts ih =>
    refine fun other member => (List.mem_append.mp member).elim (ih other) fun last => ?_
    obtain rfl := List.mem_singleton.mp last
    cases counts with
    | own _ _ _ _ _ counted => exact counted.elim (fun full => by simp [full.sent]) (·.debited.drops never)
    | made _ _ _ _ _ counted => simp [counted.sent]
    | lost _ _ sent => simp [sent]

end DnsRate
