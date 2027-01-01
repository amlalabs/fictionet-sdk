import CoreProofs.Lemmas.CountedBound
import DnsEncName

/-! # How a cursor moves over a name

Each label that is read is at least one octet of the size of the name, and a name is at most 255 octets. -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

set_option autoImplicit false

namespace DnsEncName

/-- `start` is at or before the end of the name's field, as far as it is known, and before the cursor while that is still in the field. -/
def After (start : Nat) (c : dns_message.Cursor) : Prop := start ≤ c.end.val ∧ (c.inline = true → start ≤ c.at.val)

/-- Follows a run that ends well through its branches. -/
local macro "ends_well " run:ident : tactic => `(tactic| repeat' (first
    | (simp only [ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at $run:ident; done)
    | (obtain ⟨_, _, inner⟩ := DnsEncEmit.bind_inv _ _ _ $run:ident; clear $run; have $run := inner; clear inner)
    | (split at $run:ident)
    | (dsimp only at $run:ident; split at $run:ident)))

theorem jump_moves {c c1 : dns_message.Cursor} {bytes : Slice U8} {ch : dns_message.Chains}
    (run : dns_message.Cursor.jump c bytes ch = ok (.Ok (), c1)) : c1.size = c.size ∧ ∀ start, After start c → After start c1 := by
  have place {start b} (after : After start c)
      (run : (if c.inline = true then do let i ← c.at + 2#usize; ok (false, i) else ok (c.inline, c.end)) = ok b) :
      start ≤ b.2.val ∧ b.1 = false := by
    split at run
    · obtain ⟨i, add, run⟩ := DnsEncEmit.bind_inv _ _ _ run
      simp only [ok.injEq] at run
      subst run
      have := Counted.uscalar_add_ok add
      have := after.2 ‹_›
      exact ⟨by scalar_tac, rfl⟩
    · simp only [ok.injEq] at run
      subst run
      exact ⟨after.1, by simp_all⟩
  unfold dns_message.Cursor.jump at run
  ends_well run
  all_goals
    simp only [ok.injEq, Prod.mk.injEq, true_and] at run
    subst run
  · exact ⟨rfl, fun _ => id⟩
  all_goals
    refine ⟨rfl, fun start after => ?_⟩
    have := place after (by assumption)
    exact ⟨this.1, by simp [this.2]⟩

theorem literal_moves {c c1 : dns_message.Cursor} {bytes : Slice U8} {span : fictionet_codec.parse.Span}
    (run : dns_message.Cursor.literal c bytes = ok (.Ok (some span), c1)) :
    c.size.val < c1.size.val ∧ c1.size.val ≤ 255 ∧ ∀ start, After start c → After start c1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := literal_inv c bytes span c1 run
  refine ⟨by omega, by omega, fun start after => ?_⟩
  unfold dns_message.Cursor.literal at run
  ends_well run
  all_goals
    simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq, Option.some.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    have := after.1
    refine ⟨by first | scalar_tac | (have := after.2 ‹_›; scalar_tac), fun inline => ?_⟩
    first | (have := after.2 inline; scalar_tac) | cases inline

theorem next_moves {c c1 : dns_message.Cursor} {bytes : Slice U8} {ch : dns_message.Chains} {found : Option fictionet_codec.parse.Span}
    (run : dns_message.Cursor.next c bytes ch = ok (.Ok found, c1)) (going : ¬c.done = true) :
    c.size.val < c1.size.val ∧ c1.size.val ≤ 255 ∧ ∀ start, After start c → After start c1 := by
  have direct {c0} (run : dns_message.Cursor.literal c0 bytes = ok (.Ok found, c1)) (size : c0.size = c.size)
      (keeps : ∀ start, After start c → After start c0) :
      c.size.val < c1.size.val ∧ c1.size.val ≤ 255 ∧ ∀ start, After start c → After start c1 := by
    cases found with
    | none => exact (literal_not_none c0 bytes c1 run).elim
    | some span =>
      obtain ⟨grows, fits, after⟩ := literal_moves run
      exact ⟨size ▸ grows, fits, fun start is => after start (keeps start is)⟩
  unfold dns_message.Cursor.next at run
  split at run
  · exact absurd ‹_› going
  obtain ⟨octet, -, run⟩ := DnsEncEmit.bind_inv _ _ _ run
  split at run
  · exact direct run rfl fun _ => id
  obtain ⟨_, -, run⟩ := DnsEncEmit.bind_inv _ _ _ run
  split at run
  · obtain ⟨⟨moved, c0⟩, jump, run⟩ := DnsEncEmit.bind_inv _ _ _ run
    cases moved with
    | Ok => exact direct (by simpa [core.result.Result.Insts.CoreOpsTry.branch] using run) (jump_moves jump).1 (jump_moves jump).2
    | Err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  · exact direct run rfl fun _ => id

/-- The label that is read starts at the cursor, where there is no pointer, and the cursor goes on from its end. -/
theorem next_label {c c1 : dns_message.Cursor} {bytes : Slice U8} {ch : dns_message.Chains} {span : fictionet_codec.parse.Span}
    (run : dns_message.Cursor.next c bytes ch = ok (.Ok (some span), c1)) :
    span.start.val < span.end.val ∧ c1.at = span.end ∧ (dns_message.pointer bytes c.at = ok none → span.start = c.at) := by
  have going : c.done = false := by
    by_contra done
    simp [next_done c bytes ch (by simpa using done)] at run
  have label {c0} (run : dns_message.Cursor.literal c0 bytes = ok (.Ok (some span), c1)) :
      span.start = c0.at ∧ span.start.val < span.end.val ∧ c1.at = span.end := by
    obtain ⟨_, _, _, start, _, _, _, _, place, _, _⟩ := literal_inv c0 bytes span c1 run
    exact ⟨start, by rw [start]; omega, place⟩
  have moves : span.start.val < span.end.val ∧ c1.at = span.end := by
    rcases next_cases c bytes ch _ c1 going run with run | ⟨_, _, ⟨_, _, run⟩ | ⟨_, bad⟩⟩
    · exact (label run).2
    · exact (label run).2
    · cases bad
  exact ⟨moves.1, moves.2, fun none' => (label (next_noptr c bytes ch going none' ▸ run)).1⟩

/-- There is no label only at a cursor that was done. -/
theorem next_none {c c1 : dns_message.Cursor} {bytes : Slice U8} {ch : dns_message.Chains}
    (run : dns_message.Cursor.next c bytes ch = ok (.Ok none, c1)) : c.done = true := by
  by_contra going
  rcases next_cases c bytes ch _ c1 (by simpa using going) run with run | ⟨_, _, ⟨_, _, run⟩ | ⟨_, bad⟩⟩
  · exact literal_not_none _ _ _ run
  · exact literal_not_none _ _ _ run
  · cases bad

end DnsEncName
