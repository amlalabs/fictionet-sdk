import FictionetProtoDnsCounted.dns_message_name_size_loop
import ProtoDnsWork.Cursor
import ProtoDnsWork.Gives

/-! # The work to measure a name

It is a constant for each octet of the name's size, when the name is a good one. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_dns.Counted

open DnsEncName

theorem dns_message.Cursor.next.gives {cursor : dns_message.Cursor} (bytes : Slice U8) (chains : dns_message.Chains) (going : ¬cursor.done = true) :
    Gives (dns_message.Cursor.next cursor bytes chains) fun answer c => c ≤ dns_message.Cursor.next.cost ∧
      ∀ found, answer.1 = .Ok found → cursor.size.val < answer.2.size.val ∧ answer.2.size.val ≤ 255 ∧
        ∀ start, After start cursor → After start answer.2 := by
  refine .of ?_
  rintro ⟨_, _⟩ c run
  refine ⟨(dns_message.Cursor.next.bounded ..).run_le run, ?_⟩
  rintro _ rfl
  exact next_moves ((dns_message.Cursor.next.erase ..).mpr ⟨_, run⟩) going

theorem dns_message.Cursor.next.label (cursor : dns_message.Cursor) (bytes : Slice U8) (chains : dns_message.Chains) :
    Gives (dns_message.Cursor.next cursor bytes chains) fun answer _ => (answer.1 = .Ok none → cursor.done = true) ∧
      ∀ span, answer.1 = .Ok (some span) → span.start.val < span.end.val ∧ answer.2.at = span.end ∧
        (fictionet_proto_dns.dns_message.pointer bytes cursor.at = ok none → span.start = cursor.at) := by
  refine (Gives.plain (dns_message.Cursor.next.erase cursor bytes chains)).mono ?_
  rintro ⟨_, _⟩ _ run
  exact ⟨by rintro rfl; exact next_none run, by rintro _ rfl; exact next_label run⟩

theorem dns_message.name_size_loop.failed (bytes : Slice U8) (chains : dns_message.Chains) (cursor : dns_message.Cursor) (error : dns_message.Error) :
    Gives (dns_message.name_size_loop bytes chains cursor (some error)) fun answer _ => answer.2 = some error := by
  rw [dns_message.name_size_loop]
  exact .ite (fun some' => by cases some') fun _ => .pure rfl

theorem dns_message.name_size_loop.gives (bytes : Slice U8) (chains : dns_message.Chains) (cursor : dns_message.Cursor) :
    Gives (dns_message.name_size_loop bytes chains cursor none) fun answer c =>
      answer.2 = none → cursor.size.val ≤ answer.1.size.val ∧ (∀ start, After start cursor → After start answer.1) ∧
        c ≤ 8 * (answer.1.size.val - cursor.size.val) + 1 := by
  generalize left : 255 - cursor.size.val = n
  induction n using Nat.strongRecOn generalizing cursor with
  | ind n ih =>
  have next := dns_message.Cursor.next.gives (cursor := cursor) bytes chains
  have failed := dns_message.name_size_loop.failed bytes chains
  rw [dns_message.name_size_loop]
  gives_walk
  all_goals simp_all only [dns_message.Cursor.next.cost, core.result.Result.Ok.injEq, forall_eq', reduceCtorEq, false_implies, true_implies]
  · exact ⟨le_rfl, by simp, by omega⟩
  · refine (ih _ (by omega) _ rfl).mono ?_
    grind
  · simp at *

/-- The name's size pays for the steps. -/
theorem dns_message.name_size.gives (bytes : Slice U8) (chains : dns_message.Chains) (start limit : Usize) :
    Gives (dns_message.name_size bytes chains start limit) fun answer c => ∀ size after, answer = .Ok (size, after) →
      start.val ≤ after.val ∧ c ≤ 8 * size.val + 4 := by
  have loop := dns_message.name_size_loop.gives bytes chains
  unfold dns_message.name_size dns_message.Cursor.new
  gives_walk
  · rintro _ _ ⟨⟩
    obtain ⟨-, keeps, _⟩ := ‹_ = none → _› rfl
    dsimp only at *
    exact ⟨(keeps _ ⟨le_rfl, fun _ => le_rfl⟩).1, by omega⟩
  · simp

end fictionet_proto_dns.Counted
