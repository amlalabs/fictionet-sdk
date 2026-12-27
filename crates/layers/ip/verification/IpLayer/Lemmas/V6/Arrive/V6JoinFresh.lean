import IpLayer.Lemmas.Reassemble.UsedSlots
import IpLayer.Lemmas.V6.Arrive.V6KeepMoves

/-! # A new datagram is not finished by one fragment

A fragment that is not atomic lacks the first octets of its datagram, or the last ones: `v6.join` finishes no
datagram with it in a slot that was just opened. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
set_option autoImplicit false

namespace IpLayerMoves

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {r r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {i : Usize}

/-- A write that keeps what `P` reads keeps `P`. -/
theorem SlotSays.edited (laws : MemLaws mem) {P : reasm.Slot → Prop} {slots : Sl} {table : Slice reasm.Slot}
    {back : Slice reasm.Slot → Sl} {old new : reasm.Slot} {put : reasm.Slot → Slice reasm.Slot}
    (known : SlotSays mem slots i.val P)
    (taken : mem.coreconvertAsMutSelf_SlotsSliceSlotInst.as_mut slots = ok (table, back))
    (index : Slice.index_mut_usize table i = ok (old, put)) (same : P old → P new) :
    SlotSays mem (back (put new)) i.val P := by
  obtain ⟨read, set⟩ := slot_written laws taken index
  intro slot at_
  cases (set new).here.unique at_
  exact same (known old read)

/-- `mark` writes how far the octets reach, and nothing else of the slot. -/
theorem reasm_mark_says (laws : MemLaws mem) {start stop : Usize} (known : SlotSays mem r.slots i.val NoEnds)
    (ran : reasm.Reassembly.mark mem r i start stop = ok r') : SlotSays mem r'.slots i.val NoEnds := by
  walk ran r'
  unfold reasm.Reassembly.mark
  answer_steps
  all_goals (refine known.edited laws (by assumption) (by assumption) ?_; exact fun h => h)

theorem reasm_bring_says (laws : MemLaws mem) {start from_ len : Usize} {b : reasm.Placed}
    (known : SlotSays mem r.slots i.val NoEnds)
    (ran : reasm.Reassembly.bring mem r i start from_ len = ok (b, r')) : SlotSays mem r'.slots i.val NoEnds := by
  suffices all : ∀ out, reasm.Reassembly.bring mem r i start from_ len = ok out → SlotSays mem out.2.slots i.val NoEnds from
    all _ ran
  unfold reasm.Reassembly.bring
  answer_steps
  · exact known
  · refine reasm_mark_says laws ?_ ‹reasm.Reassembly.mark mem _ i _ _ = ok _›; exact known

/-- What is known of the ends of the datagram after a fragment that has not both of them. -/
def LacksEnd (more : Bool) (slot : reasm.Slot) : Prop := if more then slot.total = reasm.UNKNOWN else slot.head = 0#usize

theorem reasm_ends_says (laws : MemLaws mem) {last : Usize} {more b : Bool} (known : SlotSays mem r.slots i.val NoEnds)
    (ran : reasm.Reassembly.ends mem r i last more = ok (b, r')) : SlotSays mem r'.slots i.val (LacksEnd more) := by
  suffices all : ∀ out, reasm.Reassembly.ends mem r i last more = ok out → SlotSays mem out.2.slots i.val (LacksEnd more) from
    all _ ran
  have lacks : SlotSays mem r.slots i.val (LacksEnd more) := fun slot at_ => by
    unfold LacksEnd; split
    · exact (known slot at_).2
    · exact (known slot at_).1
  unfold reasm.Reassembly.ends
  answer_steps
  all_goals
    refine lacks.edited laws (by assumption) (by assumption) fun h => ?_
    first
      | exact h
      | (rename_i no _ _; unfold LacksEnd at h ⊢; rw [ite_eq_right no] at h ⊢; exact h)

theorem reasm_mark_ecn_says (laws : MemLaws mem) {more : Bool} {code : U8} {b : Bool}
    (known : SlotSays mem r.slots i.val (LacksEnd more))
    (ran : reasm.Reassembly.mark_ecn mem r i code = ok (b, r')) : SlotSays mem r'.slots i.val (LacksEnd more) := by
  suffices all : ∀ out, reasm.Reassembly.mark_ecn mem r i code = ok out → SlotSays mem out.2.slots i.val (LacksEnd more) from
    all _ ran
  unfold reasm.Reassembly.mark_ecn
  answer_steps
  refine known.edited laws (by assumption) (by assumption) ?_; exact fun h => h

theorem reasm_keep_headers_says (laws : MemLaws mem) {headers : Slice U8}
    (known : SlotSays mem r.slots i.val (LacksEnd true))
    (ran : reasm.Reassembly.keep_headers mem r i headers = ok r') : SlotSays mem r'.slots i.val (LacksEnd true) := by
  walk ran r'
  unfold reasm.Reassembly.keep_headers
  answer_steps
  refine known.edited laws (by assumption) (by assumption) ?_; exact fun h => h

/-- A datagram without one of its ends is not complete. -/
theorem reasm_complete_lacks {more : Bool} {b : Bool} (known : SlotSays mem r.slots i.val (LacksEnd more))
    (ran : reasm.Reassembly.complete mem r i = ok b) : b = false := by
  unfold reasm.Reassembly.complete at ran
  obtain ⟨table, read, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨slot, index, ran⟩ := Library.bind_ok_inv ran
  have lacks := known slot ⟨table, read, by
    unfold Slice.index_usize at index
    split at index
    · simp at index
    · rename_i found; rw [← Library.ok_inj index]; exact found⟩
  split at ran
  · exact (Library.ok_inj ran).symm
  · rename_i some_
    split at ran
    · exact (Library.ok_inj ran).symm
    · rename_i total_
      unfold LacksEnd at lacks
      split at lacks
      · exact absurd lacks total_
      · exact absurd lacks some_

/-- One fragment that is not atomic finishes no new datagram. -/
theorem v6_join_fresh (laws : MemLaws mem) {placed : reasm.Placed} {f : fictionet_proto_ip.ipv6.Fragment}
    {hd : fictionet_proto_ip.ipv6.Packet} {cast : fictionet_interface_packets.LinkCast} {head : Slice U8} {out}
    (part : f.more = true ∨ f.offset.val ≠ 0) (known : SlotSays mem r.slots i.val NoEnds)
    (ran : v6.join mem r i placed f hd cast head = ok out) : out.1 = false := by
  unfold v6.join at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  split at ran
  · obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran; rfl
  obtain ⟨off, cast_, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨start, times, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, r1⟩, ends, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  have known := reasm_ends_says laws known ends
  split at ran
  · obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨⟨_, r2⟩, ecn, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    have known := reasm_mark_ecn_says laws known ecn
    split at ran
    · split at ran
      · rename_i zero
        have more : f.more = true := part.resolve_right fun ne => ne (by
          have value := Library.mul_val times
          cases Library.ok_inj cast_
          rw [zero, U16.cast_Usize_val_eq] at value
          rw [show (8#usize : Usize).val = 8 from rfl, show (0#usize : Usize).val = 0 from rfl] at value
          omega)
        rw [more] at known
        obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
        obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
        split at ran
        · obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
          obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
          obtain ⟨r3, keep, ran⟩ := Library.bind_ok_inv ran
          obtain ⟨⟨_, _⟩, taken, ran⟩ := Library.bind_ok_inv ran
          simp only [Std.uncurry_apply_pair] at ran
          obtain ⟨⟨_, _⟩, index, ran⟩ := Library.bind_ok_inv ran
          simp only [Std.uncurry_apply_pair] at ran
          obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
          simp only [Std.uncurry_apply_pair] at ran
          obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
          obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
          obtain ⟨_, full, ran⟩ := Library.bind_ok_inv ran
          cases Library.ok_inj ran
          have kept := reasm_keep_headers_says laws known keep
          refine reasm_complete_lacks (more := true) ?_ full
          refine kept.edited laws taken index ?_; exact fun h => h
        · obtain ⟨_, full, ran⟩ := Library.bind_ok_inv ran
          cases Library.ok_inj ran
          exact reasm_complete_lacks known full
      · obtain ⟨_, full, ran⟩ := Library.bind_ok_inv ran
        cases Library.ok_inj ran
        exact reasm_complete_lacks known full
    · obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      cases Library.ok_inj ran; rfl
  · obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran; rfl

end IpLayerMoves
