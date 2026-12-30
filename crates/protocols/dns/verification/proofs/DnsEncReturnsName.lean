import DnsEncName

/-! # Following a name on any octets

The encoder reads names in octets its caller hands it, so a name may be cut
short, may hold a compression pointer to anywhere, or may be no name at all.
These lemmas say that each step of the reading still returns. A field moves
forward through the octets at every label, and a name followed through its
pointers grows at every label and ends at 255 octets. -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsEncReturns

@[step]
theorem get_returns {α : Type} (items : Slice α) (place : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) items place ⦃ fun found =>
      ∀ item, found = some item → place.val < items.length ⦄ := by
  simp [core.slice.Slice.get, Slice.getElem?_Usize_eq]
  grind

@[step]
theorem flaw_returns (flaw : fictionet_codec.error.Flaw) :
    dns_message.Error.Insts.CoreConvertFromFlaw.from flaw ⦃ fun _ => True ⦄ := by
  unfold dns_message.Error.Insts.CoreConvertFromFlaw.from
  step*

@[step]
theorem widen_returns (octet : U8) :
    lift (core.convert.num.FromUsizeU8.from octet) ⦃ fun wide => wide.val = octet.val ⦄ := by
  simp [lift]

@[step]
theorem saturating_returns (a b : Usize) :
    lift (core.num.Usize.saturating_add a b) ⦃ fun sum => sum.val = min Usize.max (a.val + b.val) ⦄ := by
  simp [lift, Library.usize_sat_add_val]

@[step]
theorem residual_returns (T : Type) {E : Type} (residual : core.result.Result Never E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      T (core.convert.FromSame E) residual ⦃ fun outcome => ∃ error, outcome = .Err error ⦄ := by
  rcases residual with never | error
  · cases never
  · simp [Library.result_residual_same]

@[step]
theorem ok_or_returns {T E : Type} (found : Option T) (error : E) :
    core.option.Option.ok_or found error ⦃ fun outcome => ∀ value, outcome = .Ok value → found = some value ⦄ := by
  cases found <;> simp [core.option.Option.ok_or]

/-- A pointer read at `at` has both its octets inside, and names an offset of 14 bits. -/
@[step]
theorem pointer_returns (bytes : Slice U8) (place : Usize) :
    dns_message.pointer bytes place ⦃ fun target =>
      ∀ offset, target = some offset → place.val + 1 < bytes.length ∧ offset.val < 16384 ⦄ := by
  unfold dns_message.pointer
  step*

@[step]
theorem entry_returns (chains : dns_message.Chains) (bytes : Slice U8) (place : Usize) :
    dns_message.Chains.entry chains bytes place ⦃ fun _ => True ⦄ := by
  unfold dns_message.Chains.entry
  step*

@[step]
theorem last_returns (chains : dns_message.Chains) (place : Usize) :
    dns_message.Chains.impl.last chains place ⦃ fun _ => True ⦄ := by
  unfold dns_message.Chains.impl.last
  step*

@[step]
theorem get_mut_returns (items : Slice U16) (place : Usize) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice U16) items place ⦃ fun _ => True ⦄ := by
  simp only [core.slice.Slice.get_mut, core.slice.index.Usize.get_mut]
  step*

@[step]
theorem extend_loop_returns (last : Std.Array U16 16384#usize) (first : Usize) (bytes : Slice U8) (stop place : Usize) :
    dns_message.Chains.extend_loop last first bytes stop place ⦃ fun _ => True ⦄ := by
  rw [dns_message.Chains.extend_loop]
  step*
  cases o <;> simp only [bind_ok] <;> step*
termination_by stop.val - place.val
decreasing_by all_goals scalar_decr_tac

@[step]
theorem extend_returns (chains : dns_message.Chains) (bytes : Slice U8) (stop : Usize) :
    dns_message.Chains.extend chains bytes stop ⦃ fun _ => True ⦄ := by
  unfold dns_message.Chains.extend
  simp only [← apply_ite ok, bind_ok]
  step*

@[step]
theorem jump_returns (cursor : dns_message.Cursor) (bytes : Slice U8) (chains : dns_message.Chains) :
    dns_message.Cursor.jump cursor bytes chains ⦃ _ moved =>
      moved.size = cursor.size ∧ moved.done = cursor.done ⦄ := by
  unfold dns_message.Cursor.jump
  cases cursor.inline <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> step*

/-- How far a cursor is from the end of its name: 0 past the root, and before it at most 256,
since a name has at most 255 octets (RFC 1035 3.1). -/
def left (cursor : dns_message.Cursor) : Nat := if cursor.done then 0 else 256 - cursor.size.val

/-- What a cursor reads: a label or the root, which brings the end of the name nearer. -/
def Reads (cursor : dns_message.Cursor) (part : Option fictionet_codec.parse.Span) (moved : dns_message.Cursor) : Prop :=
  part ≠ none ∧ moved.size.val ≤ 255 ∧ left moved < left cursor

@[step]
theorem literal_returns (cursor : dns_message.Cursor) (bytes : Slice U8) (short : cursor.size.val ≤ 255)
    (more : ¬ cursor.done) :
    dns_message.Cursor.literal cursor bytes ⦃ read moved => ∀ part, read = .Ok part → Reads cursor part moved ⦄ := by
  unfold dns_message.Cursor.literal
  step* <;> grind [Reads, left]

@[step]
theorem next_returns (cursor : dns_message.Cursor) (bytes : Slice U8) (chains : dns_message.Chains)
    (short : cursor.size.val ≤ 255) (more : ¬ cursor.done) :
    dns_message.Cursor.next cursor bytes chains ⦃ read moved => ∀ part, read = .Ok part → Reads cursor part moved ⦄ := by
  unfold dns_message.Cursor.next
  step*
  grind [Reads, left]

@[step]
theorem name_size_loop_failed (bytes : Slice U8) (chains : dns_message.Chains) (cursor : dns_message.Cursor)
    (error : dns_message.Error) :
    dns_message.name_size_loop bytes chains cursor (some error) ⦃ fun _ => True ⦄ := by
  rw [dns_message.name_size_loop]
  simp

@[step]
theorem name_size_loop_returns (bytes : Slice U8) (chains : dns_message.Chains) (cursor : dns_message.Cursor)
    (short : cursor.size.val ≤ 255) :
    dns_message.name_size_loop bytes chains cursor none ⦃ fun _ => True ⦄ := by
  rw [dns_message.name_size_loop]
  step*
  grind [Reads]
termination_by left cursor
decreasing_by grind [Reads]

@[step]
theorem field_end_returns (bytes : Slice U8) (start limit : Usize) :
    dns_message.field_end bytes start limit ⦃ fun _ => True ⦄ := by
  unfold dns_message.field_end
  generalize left : limit.val - start.val = room
  induction room using Nat.strong_induction_on generalizing start with
  | _ room again =>
    replace again (next : Usize) (nearer : limit.val - next.val < room) := again _ nearer next rfl
    rw [dns_message.field_end_loop]
    split
    · step*
    step
    split
    · step*
    step
    split <;> step*
    have next := r_post val (by cases r <;> simp_all)
    have after := r1_post val1 (by cases r1 <;> simp_all)
    simp only [next, after] at o1_post o2_post
    obtain ⟨-, isNext, -⟩ := o1_post
    obtain ⟨-, isAfter, -⟩ := o2_post
    scalar_tac

@[step]
theorem name_size_returns (bytes : Slice U8) (chains : dns_message.Chains) (start limit : Usize) :
    dns_message.name_size bytes chains start limit ⦃ fun _ => True ⦄ := by
  unfold dns_message.name_size
  rw [DnsEncName.cursor_new_eq]
  step*

@[step]
theorem sized_returns (bytes : Slice U8) (chains : dns_message.Chains) (start limit target : Usize) :
    dns_message.sized bytes chains start limit target ⦃ fun _ => True ⦄ := by
  unfold dns_message.sized dns_message.extended
  step*

@[step]
theorem expand_returns (bytes : Slice U8) (chains : dns_message.Chains) (start limit : Usize) :
    dns_message.expand bytes chains start limit ⦃ fun _ => True ⦄ := by
  unfold dns_message.expand
  step*
  obtain ⟨_, _⟩ := val
  step*

@[step]
theorem span_returns (span : fictionet_codec.parse.Span) (bytes : Slice U8) :
    fictionet_codec.parse.Span.of span bytes ⦃ fun _ => True ⦄ := by
  unfold fictionet_codec.parse.Span.of core.slice.Slice.get
  simp only [core.slice.index.SliceIndexRangeUsizeSlice.get]
  split <;> step*

@[step]
theorem name_field_returns (field : dns_message.Name) (bytes : Slice U8) :
    dns_message.name_field field bytes ⦃ fun _ => True ⦄ := by
  unfold dns_message.name_field
  step*
  obtain ⟨_, _⟩ := val
  step*

@[step]
theorem expand_field_returns (field : dns_message.Name) (bytes : Slice U8) (chains : dns_message.Chains) :
    dns_message.expand_field field bytes chains ⦃ fun _ => True ⦄ := by
  unfold dns_message.expand_field
  step*
  obtain ⟨_, _⟩ := val1
  step*

end DnsEncReturns
