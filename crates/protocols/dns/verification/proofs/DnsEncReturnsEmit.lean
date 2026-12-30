import DnsEncReturnsEmitter
import DnsEncEmitElsewhere
import DnsEncEmitEntries

/-! # Writing a message returns

`emit` writes a message piece by piece. The pieces come from walking the entries of
the four sections in order, and in each entry its parts in order: the owner's name, the
fixed fields, the names in its data and the octets around them. Every step brings the
end nearer (`Nearer`), so the walk ends for any message, whatever its octets are. -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsEncReturns

variable (questions : Slice dns_message.Question) (answers authorities additionals : Slice dns_message.Record)

@[step]
theorem nonempty_returns (start stop : Usize) : dns_message.nonempty start stop ⦃ fun _ => True ⦄ := by
  unfold dns_message.nonempty
  step*

@[step]
theorem one_less_returns (count : U8) :
    lift (core.num.U8.saturating_sub count 1#u8) ⦃ fun less => less ≠ 0#u8 → less.val + 1 = count.val ⦄ := by
  have := DnsEncEmit.u8_sat_one count
  simp only [lift, WP.spec_ok]
  scalar_tac

/-- How many entries a section has. -/
def entries (part : Nat) : Nat :=
  match part with
  | 0 => questions.length
  | 1 => answers.length
  | 2 => authorities.length
  | _ => additionals.length

theorem left_most (cursor : dns_message.Cursor) : left cursor ≤ 256 := by grind [left]

/-- How much of an entry is left: its parts in order, and in a name the octets it may still have. -/
def rest (pieces : dns_message.Pieces) : Nat :=
  match pieces.part with
  | .Start => 78000
  | .Owner => 77002 + left pieces.cursor
  | .Fixed => 77001
  | .Prefix => 77000
  | .Names => 2 + 300 * pieces.names.val + left pieces.cursor
  | .Tail => 1

/-- The walk is at an entry that there is, and its name has at most 255 octets. -/
def Steady (pieces : dns_message.Pieces) : Prop :=
  pieces.cursor.size.val ≤ 255 ∧
    (pieces.part ≠ .Start → pieces.index.val < entries questions answers authorities additionals pieces.section.val)

theorem index_bound {pieces : dns_message.Pieces} (steady : Steady questions answers authorities additionals pieces)
    (inside : pieces.part ≠ .Start) : pieces.index.val < Usize.max := by
  have := steady.2 inside
  unfold entries at this
  split at this <;> scalar_tac

/-- `next` is nearer to the end of the message than `pieces`: in a later section, at a
later entry, or with less of the entry left. -/
def Nearer (next pieces : dns_message.Pieces) : Prop :=
  (pieces.section.val < 4 ∧ pieces.section.val < next.section.val) ∨
    next.section = pieces.section ∧
      ((pieces.index.val < entries questions answers authorities additionals pieces.section.val ∧
          pieces.index.val < next.index.val) ∨
        next.index = pieces.index ∧ rest next < rest pieces)

theorem Nearer.trans {later next pieces : dns_message.Pieces}
    (second : Nearer questions answers authorities additionals later next)
    (first : Nearer questions answers authorities additionals next pieces) :
    Nearer questions answers authorities additionals later pieces := by
  grind [Nearer]

@[step]
theorem name_loop_returns (cursor : dns_message.Cursor) (bytes : Slice U8) (chains : dns_message.Chains) (start stop : Usize)
    (short : cursor.size.val ≤ 255) :
    dns_message.Pieces.name_loop cursor bytes chains start stop ⦃ read moved => ∀ piece, read = .Ok piece →
      piece ≠ none ∧ moved.size.val ≤ 255 ∧ left moved ≤ left cursor ⦄ := by
  rw [dns_message.Pieces.name_loop]
  step* <;> grind [Reads]
termination_by left cursor
decreasing_by all_goals grind [Reads]

@[step]
theorem name_returns (pieces : dns_message.Pieces) (bytes : Slice U8) (chains : dns_message.Chains) (part : dns_message.Part)
    (short : pieces.cursor.size.val ≤ 255) :
    dns_message.Pieces.name pieces bytes chains part ⦃ read next => ∀ piece, read = .Ok piece →
      (piece = none ∧ next = { pieces with part }) ∨
        ∃ cursor, piece ≠ none ∧ next = { pieces with cursor } ∧ cursor.size.val ≤ 255 ∧ left cursor < left pieces.cursor ⦄ := by
  unfold dns_message.Pieces.name
  by_cases done : pieces.cursor.done
  · rw [DnsEncName.next_done _ _ _ done]
    step*
  · step* <;> grind [Reads]

@[step]
theorem entry_at_returns (pieces : dns_message.Pieces) :
    dns_message.Pieces.entry pieces questions answers authorities additionals ⦃ fun found =>
      ∀ record, found = some record →
        pieces.index.val < entries questions answers authorities additionals pieces.section.val ⦄ := by
  unfold dns_message.Pieces.entry entries
  split
  · step as ⟨found, inside⟩
    cases found <;> simp_all [core.option.Option.map,
      dns_message.Pieces.entry.closure.Insts.CoreOpsFunctionFnOnceTupleShared0QuestionRecord.call_once]
  all_goals step*

@[step]
theorem finished_returns (pieces : dns_message.Pieces) (more : pieces.index.val < Usize.max) :
    dns_message.Pieces.finished pieces ⦃ fun next =>
      next = { pieces with index := next.index, part := .Start } ∧ next.index.val = pieces.index.val + 1 ⦄ := by
  unfold dns_message.Pieces.finished
  step*

@[step]
theorem fixed_piece_returns (pieces : dns_message.Pieces) (bytes : Slice U8) (chains : dns_message.Chains)
    (more : pieces.index.val < Usize.max) :
    dns_message.Pieces.fixed_piece pieces bytes chains ⦃ read next => ∀ piece, read = .Ok piece →
      next.header = pieces.header ∧ next.cursor = pieces.cursor ∧ next.section = pieces.section ∧
        ((next.part = .Start ∧ next.index.val = pieces.index.val + 1) ∨
          (next.part = .Prefix ∧ next.index = pieces.index)) ⦄ := by
  unfold dns_message.Pieces.fixed_piece
  simp only [lift, bind_ok]
  step*

@[step]
theorem advance_returns (pieces : dns_message.Pieces) (bytes : Slice U8) (chains : dns_message.Chains)
    (steady : Steady questions answers authorities additionals pieces) (more : pieces.section.val < 4) :
    dns_message.Pieces.advance pieces questions answers authorities additionals bytes chains ⦃ read next =>
      ∀ piece, read = .Ok piece → next.header = pieces.header ∧ Steady questions answers authorities additionals next ∧
        Nearer questions answers authorities additionals next pieces ⦄ := by
  unfold dns_message.Pieces.advance
  have bound := index_bound questions answers authorities additionals steady
  cases part : pieces.part <;> simp only [← apply_ite ok, bind_ok] <;> step* <;> grind [Steady, Nearer, rest, left_most]

/-- The loop of `next` is over once it has a piece or an error. -/
theorem next_loop_over (pieces : dns_message.Pieces) (bytes : Slice U8) (chains : dns_message.Chains)
    (found : Option dns_message.Piece) (failed : Option dns_message.Error) (over : found ≠ none ∨ failed ≠ none) :
    dns_message.Pieces.next_loop pieces questions answers authorities additionals bytes chains found failed =
      ok (pieces, found, failed) := by
  rw [dns_message.Pieces.next_loop]
  cases found <;> cases failed <;> simp_all

@[step]
theorem next_loop_returns (pieces : dns_message.Pieces) (bytes : Slice U8) (chains : dns_message.Chains)
    (steady : Steady questions answers authorities additionals pieces) :
    dns_message.Pieces.next_loop pieces questions answers authorities additionals bytes chains none none
      ⦃ next found failed => failed = none → found ≠ none → next.header = pieces.header ∧
        Steady questions answers authorities additionals next ∧
          Nearer questions answers authorities additionals next pieces ⦄ := by
  rw [dns_message.Pieces.next_loop]
  step*
  · cases piece with
    | none => step*; grind [Nearer.trans]
    | some => rw [next_loop_over _ _ _ _ _ _ _ _ _ (.inl (by simp))]; step*
  · rw [next_loop_over _ _ _ _ _ _ _ _ _ (.inr (by simp))]
    step*
termination_by (4 - pieces.section.val,
  entries questions answers authorities additionals pieces.section.val - pieces.index.val, rest pieces)
decreasing_by grind [Nearer]

/-- What `next` leaves behind once it gave a piece: the header is written, and the walk is nearer to its end. -/
def Moved (next pieces : dns_message.Pieces) : Prop :=
  Steady questions answers authorities additionals next ∧ next.header = none ∧
    (pieces.header ≠ none ∨ Nearer questions answers authorities additionals next pieces)

@[step]
theorem next_piece_returns (pieces : dns_message.Pieces) (bytes : Slice U8) (chains : dns_message.Chains)
    (steady : Steady questions answers authorities additionals pieces) :
    dns_message.Pieces.next pieces questions answers authorities additionals bytes chains ⦃ read next =>
      ∀ piece, read = .Ok (some piece) → Moved questions answers authorities additionals next pieces ⦄ := by
  unfold dns_message.Pieces.next
  rw [Library.option_take]
  cases header : pieces.header <;> step* <;> grind [Moved, Steady, Nearer, rest]

@[step]
theorem part_copied (part out : Slice U8) (written : Usize) (inside : written.val ≤ out.length) :
    dns_message.copy_part part 0#usize out written ⦃ fun _ => True ⦄ := by
  obtain ⟨_, run⟩ := DnsEncEmit.copy_part_returns part out written inside
  simp [run]

@[step]
theorem fixed_copied {N : Usize} (part : Std.Array U8 N) (out : Slice U8) (written : Usize)
    (inside : written.val ≤ out.length) :
    dns_message.copy_fixed part 0#usize out written ⦃ fun _ => True ⦄ := by
  obtain ⟨_, run⟩ := DnsEncEmit.copy_fixed_returns part out written inside
  simp [run]

/-- `Piece::copy` returns. A piece that went out whole had room, and the output keeps its length. -/
@[step]
theorem copy_returns (piece : dns_message.Piece) (bytes out : Slice U8) (written : Usize) (inside : written.val ≤ out.length) :
    dns_message.Piece.copy piece bytes 0#usize out written ⦃ copied after => after.length = out.length ∧
      ∀ length, copied = some (length, true) → written.val + length.val ≤ out.length ⦄ := by
  have returns : dns_message.Piece.copy piece bytes 0#usize out written ⦃ fun _ => True ⦄ := by
    unfold dns_message.Piece.copy
    cases piece <;> simp only [dns_message.Header.pz_write_eq, bind_ok] <;> step*
  obtain ⟨⟨copied, after⟩, run, -⟩ := Library.ok_of_spec returns
  simp only [run, WP.spec_ok]
  exact ⟨(DnsEncEmit.copy_gen _ _ _ _ _ _ _ run).1, fun length whole =>
    (DnsEncEmit.copy_full _ _ _ _ length _ inside (whole ▸ run)).2.2.1⟩

@[step]
theorem emit_loop_returns (pieces : dns_message.Pieces) (bytes : Slice U8) (chains : dns_message.Chains) (place : Usize)
    (out : Slice U8) (written : Usize) (steady : Steady questions answers authorities additionals pieces)
    (inside : written.val ≤ out.length) :
    dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop none questions answers authorities additionals
      bytes chains pieces place out written ⦃ fun _ => True ⦄ := by
  rw [dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop, Library.option_take]
  step*
  obtain ⟨length, whole⟩ := p2
  step*
  grind [Moved]
termination_by (if pieces.header = none then 0 else 1, 4 - pieces.section.val,
  entries questions answers authorities additionals pieces.section.val - pieces.index.val, rest pieces)
decreasing_by grind [Moved, Nearer]

/-- A writer that has written nothing yet writes its message into any output, or as much of it as fits. -/
theorem emit_returns (writer : dns_message.WriteMessage) (out : Slice U8) (fresh : writer.current = none)
    (start : writer.pieces.part = .Start) (empty : writer.pieces.cursor.size.val = 0) :
    dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit writer out ⦃ _ _ written =>
      written.length = out.length ⦄ := by
  have returns : dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit writer out ⦃ fun _ => True ⦄ := by
    unfold dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit
    rw [fresh]
    step*
    grind [Steady]
  obtain ⟨⟨⟨_, _⟩, _, _⟩, run, -⟩ := Library.ok_of_spec returns
  simp only [run, WP.spec_ok]
  exact DnsEncEmit.emit_len _ _ _ _ _ _ run

end DnsEncReturns
