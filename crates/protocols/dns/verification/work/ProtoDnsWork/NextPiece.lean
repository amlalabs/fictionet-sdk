import FictionetProtoDnsCounted.dns_message_Pieces_next_loop
import ProtoDnsWork.Advance

/-! # The work of `Pieces::next` -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_dns.Counted

variable (self : dns_message.Pieces) (questions : Slice dns_message.Question) (answers authorities additionals : Slice dns_message.Record)
  (bytes : Slice U8) (chains : dns_message.Chains)

theorem dns_message.Pieces.next_loop.found (piece : dns_message.Piece) (failed : Option dns_message.Error) :
    Gives (dns_message.Pieces.next_loop self questions answers authorities additionals bytes chains (some piece) failed) fun answer c =>
      answer = (self, some piece, failed) ∧ c = 0 := by
  rw [dns_message.Pieces.next_loop]
  gives_walk
  all_goals simp_all

theorem dns_message.Pieces.next_loop.failed (error : dns_message.Error) :
    Gives (dns_message.Pieces.next_loop self questions answers authorities additionals bytes chains none (some error)) fun answer _ =>
      answer.2.2 = some error := by
  rw [dns_message.Pieces.next_loop]
  gives_walk

theorem dns_message.Pieces.next_loop.gives :
    Gives (dns_message.Pieces.next_loop self questions answers authorities additionals bytes chains none none) fun answer c =>
      answer.2.2 = none → c + 12 * waiting answer.1 + copying answer.2.1 ≤ 12 * waiting self + finding answer.2.1 + 1 := by
  generalize left : waiting self = n
  induction n using Nat.strongRecOn generalizing self with
  | ind n ih =>
  have advance := dns_message.Pieces.advance.gives self questions answers authorities additionals bytes chains
  rw [dns_message.Pieces.next_loop]
  gives_walk
  case h_1 moved _ piece paid =>
    have paid := paid piece rfl
    cases piece with
    | none => exact (ih _ (by grind [finding, copying]) moved rfl).mono (by grind [finding, copying])
    | some piece => exact (next_loop.found moved questions answers authorities additionals bytes chains piece none).mono (by grind)
  case h_2 => exact (next_loop.failed ..).mono (by grind)
  all_goals grind [finding, copying]

theorem dns_message.Pieces.next.gives :
    Gives (dns_message.Pieces.next self questions answers authorities additionals bytes chains) fun answer c => ∀ found, answer.1 = .Ok found →
      c + 12 * waiting answer.2 + copying found ≤ 12 * waiting self + finding found + 2 := by
  have next := fun header => next_loop.gives { self with header } questions answers authorities additionals bytes chains
  have same : ∀ header, waiting { self with header } = waiting self := fun _ => rfl
  unfold dns_message.Pieces.next
  gives_walk
  all_goals rintro _ ⟨⟩
  all_goals grind [finding, copying]

end fictionet_proto_dns.Counted
