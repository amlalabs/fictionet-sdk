import FictionetLayerIp.Groups.reasm_Reassembly_local_scratch
import IpLayer.Inv.Reasm.Builders
import IpLayer.Inv.Reasm.Inv
import IpLayer.Lemmas.Reassemble.AllMarkedLoop

/-! # The room for a packet that stays inside the host

`local_scratch` names octets behind every reassembly slot, so writing there keeps every reassembly. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerReassemble

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- The room starts where the last slot ends. -/
theorem local_scratch_place {len place : Usize} (wf : ReasmWf mem r)
    (run : reasm.Reassembly.local_scratch mem r len = ok (some place)) :
    place.val = slotBase r.data_max.val r.count.val := by
  obtain ⟨_, bytes, slices⟩ := wf.memSlices
  obtain ⟨base, reads, value⟩ :=
    base_spec mem r r.count wf.dataMaxBound ((Nat.le_of_add_right_le slices.memory_fit).trans bytes.property)
  unfold reasm.Reassembly.local_scratch at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · cases Library.ok_inj run
  rw [reads, bind_ok] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  dsimp only at run
  split at run <;> cases Library.ok_inj run
  exact value

/-- **The search for room returns.** The room it finds is within the octets, and a packet no longer than a slot finds some. -/
theorem local_scratch_returns (len : Usize) {bytes : Slice U8} (wf : ReasmWf mem r)
    (read : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bytes) :
    ∃ answer, reasm.Reassembly.local_scratch mem r len = ok answer ∧ (len.val ≤ 128 + r.data_max.val → answer.isSome) ∧
      ∀ place, answer = some place → ∃ stop, place + len = ok stop ∧ stop.val ≤ bytes.length := by
  have most := wf.dataMaxBound
  have slot : 128 + r.data_max.val ≤ slotBytesNat r.data_max.val := Nat.le_add_right _ _
  have behind : slotBase r.data_max.val r.count.val + slotBytesNat r.data_max.val ≤ bytes.length := by
    obtain ⟨_, _, slices⟩ := wf.memSlices
    obtain rfl := Library.ok_inj (slices.memory_ref.symm.trans read)
    exact slices.memory_fit
  have bound := bytes.property
  obtain ⟨base, reads, value⟩ := base_spec mem r r.count most (by unfold slotBase at behind; scalar_tac)
  have head : (reasm.HEAD).val = 128 := by unfold reasm.HEAD; rfl
  obtain ⟨whole, sum, wholeVal⟩ := Library.ok_of_spec (Usize.add_spec (x := reasm.HEAD) (y := r.data_max) (by scalar_tac))
  unfold reasm.Reassembly.local_scratch
  rw [sum, bind_ok]
  by_cases short : len > whole
  · exact ⟨none, by simp only [short, ↓reduceIte], fun fits => by scalar_tac, nofun⟩
  obtain ⟨stop, ends, stopVal⟩ := Library.ok_of_spec (Usize.add_spec (x := base) (y := len) (by scalar_tac))
  have inside : ¬ stop > Slice.len bytes := by scalar_tac
  refine ⟨some base, by simp only [short, reads, ends, read, bind_ok, inside, ↓reduceIte], fun _ => rfl, fun _ is => ?_⟩
  cases is
  exact ⟨stop, ends, by scalar_tac⟩

/-- Writing behind the last slot keeps every reassembly. -/
theorem ReasmInv.scratch {cfg : HostConfig} {table : List (Key × Reassembly)} {memory' : Re} {bytes bytes' : Slice U8}
    (inv : ReasmInv mem cfg r table)
    (before : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bytes)
    (after : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref memory' = ok bytes')
    (long : bytes'.val.length = bytes.val.length)
    (slots : ∀ p < slotBase r.data_max.val r.count.val, bytes'.val[p]? = bytes.val[p]?) :
    ReasmInv mem cfg { r with memory := memory' } table := by
  obtain ⟨ss, bs, slices⟩ := inv.wf.memSlices
  cases Library.ok_inj (slices.memory_ref.symm.trans before)
  have ends {i : Nat} (lt : i < r.count.val) :
      slotBase r.data_max.val (i + 1) ≤ slotBase r.data_max.val r.count.val := Nat.mul_le_mul_right _ lt
  have fit : slotBase r.data_max.val r.count.val ≤ bytes.val.length := Nat.le_of_add_right_le slices.memory_fit
  have aligned := inv.wf.dataMaxAligned
  have kept {i : Nat} {slot : reasm.Slot} {k : Key} {q : Reassembly} (lt : i < r.count.val)
      (held : SlotMatches cfg r.data_max.val bytes i slot k q) : SlotMatches cfg r.data_max.val bytes' i slot k q :=
    slotMatches_of_mem_eq aligned (Nat.le_trans (ends lt) fit) long
      (fun p _ below => slots p (Nat.lt_of_lt_of_le below (ends lt))) held
  refine inv.frame [.part .memory] (fun p other => ?_) fun f touched => ?_
  · cases p with
    | part p => cases p <;> first | rfl | exact absurd (List.mem_singleton.2 rfl) other
    | table => rfl
  · cases f with
    | wf =>
      exact inv.wf.with_memory slices bytes' after (slices.memory_fit.trans long.ge) fun i lt _ =>
        slotWf_of_mem_eq aligned (fun p _ below => slots p (Nat.lt_of_lt_of_le below (ends lt))) (slices.slot_wf i lt)
    | matchSlices =>
      intro ss bs readsSlots readsBytes
      cases Library.ok_inj (after.symm.trans readsBytes)
      obtain ⟨earliest, held, all⟩ := inv.matchSlices ss bytes readsSlots before
      refine ⟨earliest, fun i lt here active => ?_, fun k q entry => ?_⟩
      · obtain ⟨q, entry, same⟩ := held i lt here active
        exact ⟨q, entry, kept lt same⟩
      · obtain ⟨i, slot⟩ := all k q entry
        exact ⟨i, { slot with slot_matches := kept slot.lt_count slot.slot_matches }⟩
    | pairwise => cases touched
    | turnOrder => cases touched

end IpLayerReassemble
