import IpLayer.Lemmas.Reassemble.ReasmFind

/-! # How many slots of a reassembly table are free

`more_free_than_spec`: `more_free_than` says whether the table has more than `kept` free slots. Every slot that is not free
gathers one datagram of the rules' table (`free_add_length`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
set_option autoImplicit false

namespace IpLayerReassemble

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {cfg : FictionetSpec.Ip.Host.HostConfig}
  {r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {table : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)}

/-- The slot gathers a datagram, or did till it was given up. -/
private def active (slot : reasm.Slot) : Bool := slot.phase.isActive

/-- From slot `k` on, the loop asks for more than `left` slots that are not active. -/
private theorem more_free_than_loop_spec (count : Usize) (slots : Slice reasm.Slot) (inside : count.val ≤ slots.val.length)
    (unheld : ∀ slot ∈ slots.val.take count.val, slot.phase ≠ .Held) :
    ∀ (n : Nat) (left k : Usize), count.val - k.val ≤ n →
      reasm.Reassembly.more_free_than_loop count slots left k =
        ok (decide (left.val < ((slots.val.take count.val).drop k.val).countP fun slot => !active slot)) := by
  intro n
  induction n with
  | zero =>
    intro left k near
    have past : ¬ k < count := fun lt => by have : k.val < count.val := lt; omega
    rw [reasm.Reassembly.more_free_than_loop, ite_eq_right past, List.drop_eq_nil_of_le (by simp; omega)]
    simp
  | succ n ih =>
    intro left k near
    by_cases lt : k < count
    · have lt' : k.val < count.val := lt
      obtain ⟨slot, read, value⟩ := slice_index_ok slots k (by simp only [Slice.length]; omega)
      obtain ⟨k1, next, next_val⟩ := usize_add1_ok k (by scalar_tac)
      have here : k.val < (slots.val.take count.val).length := by simp; omega
      have at_ : (slots.val.take count.val)[k.val] = slot := by rw [List.getElem_take]; exact value.symm
      have not_held := unheld slot (at_ ▸ List.getElem_mem here)
      have rest := fun left => ih left k1 (by omega)
      rw [reasm.Reassembly.more_free_than_loop, ite_eq_left lt, read, List.drop_eq_getElem_cons here, at_, List.countP_cons]
      rw [next_val] at rest
      cases phase : slot.phase with
      | Held => exact absurd phase not_held
      | Free =>
        have free : active slot = false := by rw [active, phase]; rfl
        simp only [bind_ok, phase, ↓reduceIte, free, Bool.not_false]
        by_cases none_left : left = 0#usize
        · simp [none_left]
        · have pos : left.val ≠ 0 := fun h => none_left (UScalar.eq_of_val_eq h)
          obtain ⟨less, sub, less_val, _⟩ := ok_of_spec (Usize.sub_spec (x := left) (y := 1#usize) (by scalar_tac))
          rw [ite_eq_right none_left, sub, bind_ok, next, bind_ok, rest]
          congr 2
          rw [eq_iff_iff, less_val, show (1#usize : Usize).val = 1 from rfl]
          omega
      | Gathering | Abandoned =>
        have busy : active slot = true := by rw [active, phase]; rfl
        simp [phase, busy, next, rest]
    · rw [reasm.Reassembly.more_free_than_loop, ite_eq_right lt,
        List.drop_eq_nil_of_le (by have : ¬ k.val < count.val := lt; simp; omega)]
      simp

/-- With no slot held, each is free or gathers one datagram of the table. -/
private theorem free_add_length (inv : ReasmInv mem cfg r table) {slots : Slice reasm.Slot}
    (read : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok slots) :
    ((slots.val.take r.count.val).countP fun slot => !active slot) + table.length = r.count.val := by
  obtain ⟨slots', octets, slices⟩ := inv.wf.memSlices
  cases Library.ok_inj (slices.slots_ref.symm.trans read)
  obtain ⟨-, entry_of, slot_of⟩ := inv.matchSlices _ octets read slices.memory_ref
  have length : (slots.val.take r.count.val).length = r.count.val := by
    have := slices.count_le; simp only [Slice.length] at this; simp; omega
  set gathering := (slots.val.take r.count.val).filter active
  have at_ : ∀ {i} (h : i < (slots.val.take r.count.val).length), i < r.count.val ∧ i < slots.val.length := by
    intro i h; rw [List.length_take] at h; omega
  have distinct : (gathering.map fun slot => keyOf slot.key).Nodup := by
    refine List.pairwise_map.mpr (List.pairwise_filter.mpr (List.pairwise_iff_getElem.mpr fun i j hi hj lt ai aj same => ?_))
    simp only [List.getElem_take] at ai aj same
    obtain ⟨_, _, mi⟩ := entry_of i (at_ hi).1 (at_ hi).2 ai
    obtain ⟨_, _, mj⟩ := entry_of j (at_ hj).1 (at_ hj).2 aj
    exact slices.keys_distinct i j (at_ hi).1 (at_ hj).1 (Nat.ne_of_lt lt) ai aj (keyOf_inj mi.keyCanon mj.keyCanon same)
  have same : gathering.length = table.length := by
    have up := (List.subperm_of_subset distinct (l₂ := table.map Prod.fst) fun k mem_ => by
      obtain ⟨slot, chosen, rfl⟩ := List.mem_map.mp mem_
      obtain ⟨inside, act⟩ := List.mem_filter.mp chosen
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem inside
      simp only [List.getElem_take] at act ⊢
      obtain ⟨q, entry, _⟩ := entry_of i (at_ hi).1 (at_ hi).2 act
      exact List.mem_map.mpr ⟨_, entry, rfl⟩).length_le
    have down := (List.subperm_of_subset (List.pairwise_map.mpr inv.pairwise)
      (l₂ := gathering.map fun slot => keyOf slot.key) fun k mem_ => by
        obtain ⟨⟨_, q⟩, entry, rfl⟩ := List.mem_map.mp mem_
        obtain ⟨i, slot⟩ := slot_of _ q entry
        refine List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨List.mem_take_iff_getElem.mpr
          ⟨i, Nat.lt_min.mpr ⟨slot.lt_count, slot.lt_len⟩, rfl⟩, slot.active⟩, slot.slot_matches.keyEq.symm⟩).length_le
    simp only [List.length_map] at up down
    omega
  have all := List.length_eq_countP_add_countP active (l := slots.val.take r.count.val)
  rw [length, List.countP_eq_length_filter] at all
  simp only [Bool.not_eq_true, Bool.decide_eq_false] at all
  change r.count.val = gathering.length + _ at all
  omega

/-- **`more_free_than`**: the table has more than `kept` slots that gather no datagram. -/
theorem more_free_than_spec (inv : ReasmInv mem cfg r table) (unheld : r.holding = r.count) (kept : Usize) :
    reasm.Reassembly.more_free_than mem r kept = ok (decide (kept.val + table.length < r.count.val)) := by
  obtain ⟨slots, octets, slices⟩ := inv.wf.memSlices
  have free := free_add_length inv slices.slots_ref
  have inside : r.count.val ≤ slots.val.length := by simpa only [Slice.length] using slices.count_le
  unfold reasm.Reassembly.more_free_than
  rw [slices.slots_ref, bind_ok, more_free_than_loop_spec r.count slots inside (fun slot member held => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem member
    rw [List.length_take] at hi
    rw [List.getElem_take] at held
    have := (slices.held_iff i (by omega)).mp held
    rw [unheld] at this; omega) _ kept 0#usize (Nat.le_refl _)]
  congr 2
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, eq_iff_iff]
  omega

end IpLayerReassemble
