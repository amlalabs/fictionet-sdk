import FictionetProtoDnsCounted.dns_message_Pieces_name_loop
import ProtoDnsWork.NameSize

/-! # The work to take a name's labels in one piece

The octets of the piece pay for it. Where no piece comes of it, the size of a name is the bound. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_dns.Counted

theorem dns_message.Pieces.name_loop.gives (cursor : dns_message.Cursor) (bytes : Slice U8) (chains : dns_message.Chains) (start stop : Usize)
    (at' : cursor.at = stop) :
    Gives (dns_message.Pieces.name_loop cursor bytes chains start stop) fun answer c => ∀ piece, answer.1 = .Ok piece →
      ∃ span, piece = some (.Bytes span) ∧ span.start = start ∧ stop.val ≤ span.end.val ∧ c ≤ 12 * (span.end.val - stop.val) + 12 := by
  generalize left : 255 - cursor.size.val = n
  induction n using Nat.strongRecOn generalizing cursor stop with
  | ind n ih =>
  have next := fun going => (dns_message.Cursor.next.gives (cursor := cursor) bytes chains going).and
      (dns_message.Cursor.next.label cursor bytes chains)
  have pointer := Gives.both (dns_message.pointer.bounded bytes cursor.at) ((Gives.plain (dns_message.pointer.erase bytes cursor.at)).mono
    (more := fun found _ => core.option.Option.is_none found = true → fictionet_proto_dns.dns_message.pointer bytes cursor.at = ok none)
    fun found _ run none' => by cases found <;> [exact run; cases none'])
  rw [dns_message.Pieces.name_loop]
  gives_walk
  case h_2 =>
    refine (ih _ (by grind) _ _ (by grind) rfl).mono fun _ _ pays piece is => ?_
    obtain ⟨span, rfl, rfl, _, _⟩ := pays piece is
    exact ⟨span, rfl, rfl, by grind, by grind [dns_message.Cursor.next.cost, dns_message.pointer.cost]⟩
  all_goals grind [dns_message.Cursor.next.cost, dns_message.pointer.cost]

/-- There is no piece only when the cursor was done before; then the cursor stays and the part goes on. -/
theorem dns_message.Pieces.name.gives (self : dns_message.Pieces) (bytes : Slice U8) (chains : dns_message.Chains) («then» : dns_message.Part) :
    Gives (dns_message.Pieces.name self bytes chains «then») fun answer c =>
      answer.2.section = self.section ∧ answer.2.record = self.record ∧
      (answer.1 = .Ok none → self.cursor.done = true ∧ answer.2.part = «then» ∧ c ≤ 8) ∧
      ∀ piece, answer.1 = .Ok (some piece) → answer.2.part = self.part ∧
        ∃ span, piece = .Bytes span ∧ span.start.val < span.end.val ∧ c ≤ 12 * (span.end.val - span.start.val) + 20 := by
  have next := Gives.both (dns_message.Cursor.next.bounded self.cursor bytes chains) (dns_message.Cursor.next.label self.cursor bytes chains)
  unfold dns_message.Pieces.name
  gives_walk
  case h_2 span found =>
    refine (dns_message.Pieces.name_loop.gives _ bytes chains _ _ (found.2.2 span rfl).2.1).bind fun _ _ pays => .pure ?_
    grind [dns_message.Cursor.next.cost]
  all_goals grind [dns_message.Cursor.next.cost]

end fictionet_proto_dns.Counted
