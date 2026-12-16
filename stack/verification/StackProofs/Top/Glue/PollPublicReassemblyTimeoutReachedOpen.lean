import StackProofs.Top.Glue.PollPublicReassemblyTimeoutReachedSlots
import IpLayer.Lemmas.Reassemble.AnyMarkedLoop
import CoreProofs.Lemmas.Loop.Admissible

/-! # The slot a fragment goes to

A key already gathering goes to its slot, whose times stay. Any other key opens a slot with the
timeout the call is given, letting the earliest one go when all are in use. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

theorem SlotsTimed.trans {setting earliest latest : U64} {a b c : StackSlots}
    (first : SlotsTimed setting earliest latest a b) (next : SlotsTimed setting earliest latest b c) :
    SlotsTimed setting earliest latest a c := by
  intro i slot read used
  rcases next i slot read used with ⟨mid, midRead, midUsed, same⟩ | opened
  · rcases first i mid midRead midUsed with ⟨old, oldRead, oldUsed, was⟩ | opened
    · exact .inl ⟨old, oldRead, oldUsed, same.key.trans was.key, same.first.trans was.first,
        same.timeout.trans was.timeout, same.deadline.trans was.deadline⟩
    · refine .inr ⟨?_, ?_, ?_, ?_⟩
      · rw [same.timeout, same.key]; exact opened.timeout
      · rw [same.deadline, same.first, same.timeout]; exact opened.deadline
      · rw [same.first]; exact opened.after
      · rw [same.first]; exact opened.before
  · exact .inr opened

/-- A slot found for a key is in use and has that key. -/
theorem reassembly_find_hit {r : StackReasm R MB} {key : reasm.Key} {found : Usize}
    (ran : reasm.Reassembly.find (ipMem R MB) r key = ok found) (inside : found ≠ r.count) :
    ∃ slot, r.slots.val[found.val]? = some slot ∧ slot.key = key ∧
      (slot.phase = .Gathering ∨ slot.phase = .Abandoned) := by
  unfold reasm.Reassembly.find at ran
  obtain ⟨borrowed, taken, ran⟩ := Library.bind_ok_inv ran
  have loop : ∀ (i res : Usize), reasm.Reassembly.find_loop r.count key borrowed i = ok res →
      res = r.count ∨ ∃ slot, r.slots.val[res.val]? = some slot ∧ slot.key = key ∧
        (slot.phase = .Gathering ∨ slot.phase = .Abandoned) := by
    apply reasm.Reassembly.find_loop.fixpoint_induct r.count key borrowed
      (motive := fun f => ∀ i res, f i = ok res → res = r.count ∨
        ∃ slot, r.slots.val[res.val]? = some slot ∧ slot.key = key ∧
          (slot.phase = .Gathering ∨ slot.phase = .Abandoned))
    · exact Loop.answers_admissible1 _
    · intro f ih i res run
      dsimp only at run
      split at run
      · obtain ⟨slot, index, run⟩ := Library.bind_ok_inv run
        obtain ⟨used, phase, run⟩ := Library.bind_ok_inv run
        obtain ⟨same, keys, run⟩ := Library.bind_ok_inv run
        split at run
        · rename_i hit
          cases Library.ok_inj run
          simp only [Bool.and_eq_true] at hit
          obtain ⟨_, spec, iff⟩ := IpLayerReassemble.same_key_spec slot.key key
          cases Library.ok_inj (spec.symm.trans keys)
          refine .inr ⟨slot, slot_read taken index, iff.mp hit.2, ?_⟩
          cases h : slot.phase <;> rw [h] at phase <;> cases Library.ok_inj phase <;> simp_all
        · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          exact ih _ _ run
      · cases Library.ok_inj run; exact .inl rfl
  exact (loop _ _ ran).resolve_left inside

/-- What `open` writes when it finds a free slot. -/
structure OpenedSlot (slots : StackSlots) (i : Usize) (key : reasm.Key) (now ms : U64)
    (slot : reasm.Slot) : Prop where
  read : slots.val[i.val]? = some slot
  phase : slot.phase = .Gathering
  key : slot.key = key
  first : slot.first = now
  timeout : slot.timeout_ms = ms
  deadline : slot.deadline.val = min (now.val + ms.val) U64.max

/-- A free slot found is one of the table's. -/
theorem reassembly_first_free_lt {r : StackReasm R MB} {i : Usize}
    (ran : reasm.Reassembly.first_free (ipMem R MB) r = ok i) (found : i ≠ r.count) :
    i.val < r.count.val := by
  unfold reasm.Reassembly.first_free at ran
  obtain ⟨borrowed, _, ran⟩ := Library.bind_ok_inv ran
  have loop : ∀ (i res : Usize), reasm.Reassembly.first_free_loop r.count borrowed i = ok res →
      res = r.count ∨ res.val < r.count.val := by
    apply reasm.Reassembly.first_free_loop.fixpoint_induct r.count borrowed
      (motive := fun f => ∀ i res, f i = ok res → res = r.count ∨ res.val < r.count.val)
    · exact Loop.answers_admissible1 _
    · intro f ih i res run
      dsimp only at run
      split at run
      · rename_i inside
        iterate 2 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        split at run
        · cases Library.ok_inj run; exact .inr inside
        · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          exact ih _ _ run
      · cases Library.ok_inj run; exact .inl rfl
  exact (loop _ _ ran).resolve_left found

theorem reassembly_open_slots {r after : StackReasm R MB} {key : reasm.Key} {now ms : U64} {i : Usize}
    (ran : reasm.Reassembly.open (ipMem R MB) r key now ms = ok (i, after)) :
    after.count = r.count ∧ ((i = r.count ∧ after = r) ∨
      ∃ slot, i.val < r.count.val ∧ OpenedSlot after.slots i key now ms slot ∧ ∃ old, r.slots.val[i.val]? = some old ∧
        after.slots.val = r.slots.val.set i.val slot) := by
  unfold reasm.Reassembly.open at ran
  simp only [lift, Std.bind_ok] at ran
  split at ran
  · cases Library.ok_inj ran; exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  · obtain ⟨free, first, ran⟩ := Library.bind_ok_inv ran
    split at ran
    · cases Library.ok_inj ran; exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
    · rename_i some_
      have inside := reassembly_first_free_lt first some_
      obtain ⟨⟨_, _⟩, taken, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨⟨old, _⟩, index, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨read, written⟩ := slot_written taken index
      have deadline : (core.num.U64.saturating_add now ms).val = min (now.val + ms.val) U64.max := by
        rw [Library.u64_saturating_add_val, Nat.min_comm]
      split at ran <;>
      · cases Library.ok_inj ran
        exact ⟨rfl, .inr ⟨_, inside, ⟨(congrArg (·[i.val]?) (written _)).trans
          (List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1), rfl, rfl, rfl, rfl, deadline⟩,
          old, read, written _⟩⟩

theorem OpenedSlot.timed {before after : StackSlots} {i : Usize} {key : reasm.Key}
    {setting earliest latest now ms : U64} {slot : reasm.Slot}
    (opened : OpenedSlot after i key now ms slot) (written : after.val = before.val.set i.val slot)
    (timeout : ms = newSlotTimeout setting key.version) (early : earliest.val ≤ now.val)
    (late : now.val ≤ latest.val) : SlotsTimed setting earliest latest before after := by
  intro j got read used
  by_cases here : i.val = j
  · subst here
    rw [opened.read] at read; cases read
    exact .inr ⟨by rw [opened.timeout, opened.key]; exact timeout,
      by rw [opened.deadline, opened.first, opened.timeout], opened.first ▸ early, opened.first ▸ late⟩
  · rw [written, List.getElem?_set_ne here] at read
    exact .inl ⟨got, read, used, rfl, rfl, rfl, rfl⟩

/-- A live key: the table is returned as it was, whatever timeout is given. -/
theorem slot_for_live_key {r after : StackReasm R MB} {key : reasm.Key} {now ms : U64} {found i : Usize}
    (hit : reasm.Reassembly.find (ipMem R MB) r key = ok found) (inside : found.val < r.count.val)
    (ran : v4.slot_for (ipMem R MB) r key now ms = ok (i, after)) :
    after = r ∧ (i = found ∨ i = r.count) := by
  unfold v4.slot_for at ran
  rw [hit, Std.bind_ok] at ran
  rw [ite_eq_left (show found < r.count from inside)] at ran
  iterate 3 obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  split at ran
  · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran; exact ⟨rfl, .inr rfl⟩
  · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran; exact ⟨rfl, .inl rfl⟩

private theorem evict_for_slots {r after : StackReasm R MB} {key : reasm.Key} {now ms : U64} {i : Usize}
    (ran : v4.evict_for (ipMem R MB) r key now ms = ok (i, after)) :
    after.count = r.count ∧ ((i = r.count ∧ SlotsKept r.slots after.slots) ∨
      ∃ slot mid, i.val < r.count.val ∧ SlotsKept r.slots mid ∧ OpenedSlot after.slots i key now ms slot ∧
        after.slots.val = mid.val.set i.val slot) := by
  unfold v4.evict_for at ran
  obtain ⟨oldest, _, ran⟩ := Library.bind_ok_inv ran
  split at ran
  · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran; exact ⟨rfl, .inl ⟨rfl, .refl _⟩⟩
  · obtain ⟨freed, free, ran⟩ := Library.bind_ok_inv ran
    have count : freed.count = r.count := by
      unfold reasm.Reassembly.free at free
      iterate 3 obtain ⟨_, _, free⟩ := Library.bind_ok_inv free
      iterate 2
        obtain ⟨⟨_, _⟩, _, free⟩ := Library.bind_ok_inv free
        simp only [Std.uncurry_apply_pair] at free
      unfold reasm.Reassembly.recount at free
      iterate 2 obtain ⟨_, _, free⟩ := Library.bind_ok_inv free
      cases Library.ok_inj free; rfl
    have kept := reassembly_free_slots free
    obtain ⟨same, rest⟩ := reassembly_open_slots ran
    refine ⟨same.trans count, ?_⟩
    rcases rest with ⟨none_, rfl⟩ | ⟨slot, inside, opened, _, _, written⟩
    · exact .inl ⟨none_.trans count, kept⟩
    · exact .inr ⟨slot, freed.slots, count ▸ inside, kept, opened, written⟩

/-- A key with no slot: the slot it gets is opened now, with the timeout this call is given. -/
theorem slot_for_new_key {r after : StackReasm R MB} {key : reasm.Key} {now ms : U64} {i : Usize}
    (miss : reasm.Reassembly.find (ipMem R MB) r key = ok r.count)
    (ran : v4.slot_for (ipMem R MB) r key now ms = ok (i, after)) (got : i ≠ after.count) :
    ∃ slot, OpenedSlot after.slots i key now ms slot := by
  unfold v4.slot_for at ran
  rw [miss, Std.bind_ok, ite_eq_right (show ¬ r.count < r.count from Nat.lt_irrefl _)] at ran
  obtain ⟨⟨j, mid⟩, first, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨count, rest⟩ := reassembly_open_slots first
  split at ran
  · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    rcases rest with ⟨none_, rfl⟩ | ⟨slot, _, opened, _⟩
    · exact absurd none_ got
    · exact ⟨slot, opened⟩
  · obtain ⟨same, rest⟩ := evict_for_slots ran
    rcases rest with ⟨none_, _⟩ | ⟨slot, _, _, _, opened, _⟩
    · exact absurd (none_.trans same.symm) got
    · exact ⟨slot, opened⟩

/-- Both cases, as one step of the table, and the slot handed back is in use. -/
theorem slot_for_timed {r after : StackReasm R MB} {key : reasm.Key}
    {setting earliest latest now ms : U64} {i : Usize}
    (timeout : ms = newSlotTimeout setting key.version) (early : earliest.val ≤ now.val)
    (late : now.val ≤ latest.val)
    (ran : v4.slot_for (ipMem R MB) r key now ms = ok (i, after)) :
    SlotsTimed setting earliest latest r.slots after.slots ∧
      (i ≠ after.count → SlotUsed after.slots i.val) ∧
      (i = after.count → SlotsKept r.slots after.slots) := by
  have start := ran
  unfold v4.slot_for at ran
  obtain ⟨found, hit, ran⟩ := Library.bind_ok_inv ran
  split at ran
  · rename_i inside
    obtain ⟨rfl, place⟩ := slot_for_live_key hit inside start
    refine ⟨(SlotsKept.refl _).timed _ _ _, fun got => ?_, fun _ => .refl _⟩
    obtain rfl := place.resolve_right got
    obtain ⟨slot, read, _, phase⟩ := reassembly_find_hit hit got
    exact ⟨slot, read, by rcases phase with h | h <;> rw [h] <;> nofun⟩
  · obtain ⟨⟨j, mid⟩, first, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    obtain ⟨count, rest⟩ := reassembly_open_slots first
    split at ran
    · rename_i inside
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
      have got : j ≠ mid.count := fun same => absurd (same ▸ inside) (Nat.lt_irrefl _)
      rcases rest with ⟨none_, rfl⟩ | ⟨slot, _, opened, _, _, written⟩
      · exact absurd none_ got
      · exact ⟨opened.timed written timeout early late,
          fun _ => ⟨slot, opened.read, by rw [opened.phase]; nofun⟩, fun same => absurd same got⟩
    · rename_i outside
      have first : mid = r := by
        rcases rest with ⟨_, same⟩ | ⟨_, inside, _⟩
        · exact same
        · exact absurd (show j < mid.count from show j.val < mid.count.val by rw [count]; exact inside) outside
      rw [first] at ran
      obtain ⟨same, rest⟩ := evict_for_slots ran
      rcases rest with ⟨none_, kept⟩ | ⟨slot, _, inside, kept, opened, written⟩
      · exact ⟨kept.timed _ _ _, fun got => absurd (none_.trans same.symm) got, fun _ => kept⟩
      · refine ⟨kept.then_timed (opened.timed written timeout early late),
          fun _ => ⟨slot, opened.read, by rw [opened.phase]; nofun⟩, fun none_ => ?_⟩
        rw [none_, same] at inside
        exact absurd inside (Nat.lt_irrefl _)

/-- Under setting 0 a slot has ended at its own first clock. -/
theorem zero_timeout_expired {r : StackReasm R MB} {i : Usize} {key : reasm.Key} {now later : U64}
    {slot : reasm.Slot} {b : Bool} (opened : OpenedSlot r.slots i key now 0#u64 slot)
    (after : now.val ≤ later.val)
    (ran : reasm.Reassembly.expired (ipMem R MB) r i later = ok b) : b = true :=
  (reassembly_expired_iff opened.read ran).mpr
    ⟨.inl opened.phase, opened.first ▸ after, by rw [opened.first, opened.timeout]; simpa using after⟩

end StackGlue.Poll
