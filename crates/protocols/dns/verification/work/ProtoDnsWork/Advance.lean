import FictionetProtoDnsCounted.dns_message_Pieces_advance
import ProtoDnsWork.NamePiece
import ProtoDnsWork.Rdata

/-! # The work to find a message's next piece

Some steps only move from one part of an entry to the next. The piece that came before such moves pays for them too: `waiting` counts
how many of them can still come before a piece has to. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_dns.Counted

/-- The moves that can come before the next piece, with the sections still to end. -/
def waiting (pieces : dns_message.Pieces) : Nat :=
  4 - pieces.section.val + match pieces.part with
    | .Start => 1
    | .Owner => if pieces.cursor.done then 1 else 0
    | .Fixed => 0
    | .Prefix => 3
    | .Names => if pieces.cursor.done then 3 else 0
    | .Tail => 2

/-- What a piece pays for finding it, for the moves after it and for its copy. -/
def finding : Option dns_message.Piece → Nat
  | none => 0
  | some (.Bytes span) => 90 * (span.end.val - span.start.val)
  | some (.Record _ _ _ length) => 11 * length.val + 170
  | some _ => 70

/-- The steps left for copying a piece, apart from its octets. -/
def copying : Option dns_message.Piece → Nat
  | none => 0
  | some _ => 20

theorem is_none_eq {α : Type} {found : Option α} : core.option.Option.is_none found = true ↔ found = none := by
  cases found <;> simp [core.option.Option.is_none]

theorem dns_message.Cursor.new.gives (start limit : Usize) :
    Gives (dns_message.Cursor.new start limit) fun cursor c => c ≤ dns_message.Cursor.new.cost ∧ cursor.done = false := by
  refine .both (dns_message.Cursor.new.bounded ..) ?_
  unfold dns_message.Cursor.new
  gives_walk

theorem dns_message.nonempty.gives (start stop : Usize) :
    Gives (dns_message.nonempty start stop) fun piece c => c ≤ dns_message.nonempty.cost ∧
      (piece = none ∨ ∃ span, piece = some (.Bytes span) ∧ span.start.val < span.end.val) := by
  refine .both (dns_message.nonempty.bounded ..) ?_
  unfold dns_message.nonempty
  gives_walk
  · exact .inr ⟨_, rfl, by assumption⟩
  · exact .inl trivial

theorem dns_message.Pieces.fixed_piece.gives (self : dns_message.Pieces) (bytes : Slice U8) (chains : dns_message.Chains)
    (fixed : self.part = .Fixed) :
    Gives (dns_message.Pieces.fixed_piece self bytes chains) fun answer c => ∀ found, answer.1 = .Ok found →
      c + 12 * waiting answer.2 + copying found + 2 ≤ 12 * waiting self + finding found := by
  have walk := dns_message.rdata_walk.gives self.record bytes chains
  unfold dns_message.Pieces.fixed_piece dns_message.Pieces.finished
  gives_walk
  case refine_2.refine_1.refl.refine_2 walked paid _ most small _ cast =>
    simp only [Std.lift, ok.injEq] at most cast
    subst most cast
    have most : (core.convert.num.FromUsizeU16.from core.num.U16.MAX).val = 65535 := by
      rw [core.convert.num.FromUsizeU16.from_val_eq]; rfl
    have := UScalar.cast_val_mod_pow_of_inBounds_eq .U16 walked.size (by scalar_tac)
    have paid := paid walked rfl (by scalar_tac)
    rintro _ ⟨⟩
    simp only [waiting, finding, copying, fixed, dns_message.Walk.run.cost] at paid ⊢
    omega
  all_goals grind [waiting, finding, copying, dns_message.Walk.run.cost]

theorem dns_message.Pieces.advance.gives (self : dns_message.Pieces) (questions : Slice dns_message.Question)
    (answers authorities additionals : Slice dns_message.Record) (bytes : Slice U8) (chains : dns_message.Chains) (left : self.section.val < 4) :
    Gives (dns_message.Pieces.advance self questions answers authorities additionals bytes chains) fun answer c => ∀ found, answer.1 = .Ok found →
      c + 12 * waiting answer.2 + copying found + 1 ≤ 12 * waiting self + finding found := by
  have label := dns_message.Pieces.name.gives self bytes chains
  have new := dns_message.Cursor.new.gives
  have tail := dns_message.nonempty.gives
  have fixed := dns_message.Pieces.fixed_piece.gives self bytes chains
  unfold dns_message.Pieces.advance dns_message.Pieces.finished
  gives_walk
  case h_1 more =>
    have := uscalar_add_ok more
    grind [waiting, finding, copying, dns_message.Pieces.entry.cost]
  all_goals
    rintro (_ | _) _
    all_goals grind [waiting, finding, copying, is_none_eq, dns_message.Pieces.entry.cost, dns_message.Cursor.new.cost, dns_message.nonempty.cost]

end fictionet_proto_dns.Counted
