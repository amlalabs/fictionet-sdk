import DnsEngine.Effect.Names.ReadOctet

/-! # `names::Name::from_text`, the one place proofs read it

`from_text` writes the wire form of the name a text spells, label by label.
`Reads` is its walk over the text. `from_text_spec` says that the call returns
and that a name it answers with is the end of a walk. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Names

private theorem label_max_val : names.LABEL_MAX.val = 63 := by
  unfold names.LABEL_MAX; rfl

private theorem name_max_val : names.NAME_MAX.val = 255 := by
  unfold names.NAME_MAX; rfl

/-- What `from_text` has written: the open label's length octet at `start`, its
octets up to `stop`, then zeros. -/
structure Open (wire : Array U8 255#usize) (start stop : Nat) : Prop where
  after : start < stop
  inside : stop ≤ 255
  room : start + 1 < stop → stop ≤ 254
  short : stop - start ≤ 64
  tag : ∃ tag : U8, wire.val[start]? = some tag ∧ tag.val = stop - start - 1
  zeros : ∀ j, stop ≤ j → j < 255 → wire.val[j]? = some 0#u8

theorem Open.first : Open (Array.repeat 255#usize 0#u8) 0 1 := by
  have zeros : ∀ j, j < 255 → (Array.repeat 255#usize 0#u8).val[j]? = some 0#u8 := by
    intro j h
    rw [Array.repeat_val]
    exact List.getElem?_replicate_of_lt h
  exact { after := by simp, inside := by simp, room := by simp, short := by simp
          tag := ⟨0#u8, zeros 0 (by omega), by simp⟩, zeros := fun j _ h => zeros j h }

/-- A dot closes a label with octets and opens the next. -/
theorem Open.dot {wire : Array U8 255#usize} {start stop : Nat} (w : Open wire start stop)
    (some_ : start + 1 < stop) : Open wire stop (stop + 1) := by
  have := w.room some_
  exact { after := by omega, inside := by omega, room := by omega, short := by omega
          tag := ⟨0#u8, w.zeros _ (le_refl _) (by omega), by simp⟩, zeros := fun j h => w.zeros j (by omega) }

/-- The length octet of the open label counts the label's octets, also when
the next one is written. -/
theorem Open.count {wire wire1 : Array U8 255#usize} {start stop : Nat} {octet tag : U8} (w : Open wire start stop)
    (write : wire1.val = wire.val.set stop octet) (read : wire1.val[start]? = some tag) :
    tag.val = stop - start - 1 := by
  have := w.after
  obtain ⟨tag0, read0, count⟩ := w.tag
  rw [write, List.getElem?_set_ne (by omega), read0, Option.some.injEq] at read
  exact read ▸ count

/-- An octet goes into the open label, which has room, as has the name. -/
theorem Open.octet {wire grown : Array U8 255#usize} {start stop : Nat} {octet tag : U8}
    (w : Open wire start stop) (short : stop - start ≤ 63) (room : stop + 1 < 255) (count : tag.val = stop - start)
    (write : grown.val = (wire.val.set stop octet).set start tag) : Open grown start (stop + 1) := by
  have := w.after
  have size : wire.val.length = 255 := wire.property
  refine { after := by omega, inside := by omega, room := by omega, short := by omega
           tag := ⟨tag, ?_, by omega⟩, zeros := fun j h k => ?_ }
  · rw [write, List.getElem?_set_self (by simp; omega)]
  · rw [write, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    exact w.zeros j (by omega) k

/-- The walk of `from_text` to the name `nm`, with `wire` written so far, the
length octet of the open label at `start` and its next octet at `stop`. -/
inductive Reads : Array U8 255#usize → Nat → Nat → names.Name → Prop
  /-- The text is one dot. -/
  | oneDot {wire : Array U8 255#usize} {start stop : Nat} : Reads wire start stop names.Name.ROOT
  /-- A dot closes the open label, which has octets. -/
  | dot {wire : Array U8 255#usize} {start stop : Nat} {nm : names.Name} (opened : Open wire start stop)
      (some_ : start + 1 < stop) (rest : Reads wire stop (stop + 1) nm) : Reads wire start stop nm
  /-- An octet goes into the open label. -/
  | octet {wire grown : Array U8 255#usize} {start stop : Nat} {nm : names.Name} {octet tag : U8}
      (opened : Open wire start stop) (write : grown.val = (wire.val.set stop octet).set start tag)
      (rest : Reads grown start (stop + 1) nm) : Reads wire start stop nm
  /-- The text ends in a label with octets: the root octet follows it. -/
  | label {wire : Array U8 255#usize} {start stop : Nat} {len : U8} (opened : Open wire start stop)
      (some_ : start + 1 < stop) (root : len.val = stop + 1) : Reads wire start stop { len, wire }
  /-- The text ends in a dot: the open label is the root. -/
  | root {wire : Array U8 255#usize} {start : Nat} {len : U8} (opened : Open wire start (start + 1))
      (root : len.val = start + 1) : Reads wire start (start + 1) { len, wire }

private theorem from_text_loop_spec (text : Slice U8) (wire : Array U8 255#usize) (start stop at_ : Usize)
    (opened : Open wire start.val stop.val) :
    names.Name.from_text_loop text wire start stop at_ ⦃ r => ∀ nm, r = .Ok nm → Reads wire start.val stop.val nm ⦄ := by
  have := opened.after; have := opened.inside; have := opened.room; have := opened.short
  have := label_max_val; have := name_max_val
  have size : wire.val.length = 255 := wire.property
  unfold names.Name.from_text_loop
  step*
  · rintro _ ⟨⟩
    exact .oneDot
  · rw [end1_post]
    exact opened.dot (by scalar_tac)
  · exact .dot opened (by scalar_tac) (end1_post ▸ r_post nm r_post1)
  · obtain ⟨octet, next⟩ := read
    have ahead := r_post _ (by assumption)
    step* <;> have count := opened.count (octet := octet) (by simp [wire1_post])
      (i4_post ▸ List.getElem?_eq_getElem _)
    · scalar_tac
    · rw [i3_post]
      exact opened.octet (octet := octet) (tag := i5) (by scalar_tac) (by scalar_tac) (by scalar_tac)
        (by simp [a_post, wire1_post])
    · exact .octet (octet := octet) (tag := i5) opened (by simp [a_post, wire1_post])
        (i3_post ▸ r_post nm r_post1)
  · rintro _ ⟨⟩
    exact .label opened (by scalar_tac) (by scalar_tac)
  · rintro _ ⟨⟩
    obtain ended : stop.val = start.val + 1 := by scalar_tac
    rw [ended] at opened ⊢
    exact .root opened (by scalar_tac)
termination_by text.length - at_.val
decreasing_by all_goals scalar_tac

/-- `from_text` returns, and a name it answers with is the end of a walk. -/
theorem from_text_spec (text : Str) :
    names.Name.from_text text ⦃ r => ∀ nm, r = .Ok nm → Reads (Array.repeat 255#usize 0#u8) 0 1 nm ⦄ := by
  obtain ⟨octets, same⟩ : ∃ octets : Slice U8, core.str.Str.as_bytes text = ok octets := ⟨text, rfl⟩
  simp only [names.Name.from_text, same, Std.bind_ok]
  exact from_text_loop_spec octets _ 0#usize 1#usize 0#usize Open.first

end DnsEffect.Names
