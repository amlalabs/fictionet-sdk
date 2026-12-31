import CallTime
import FictionetLayerIp.Groups.Ip_end_slot
import IpLayer.Lemmas.Reassemble.AllMarkedLoop
import IpLayer.Lemmas.Reassemble.ReasmFreeWfExc
import IpLayer.Top.LaterClock

/-! # What `Ip::end_slot` does to the table

`end_slot_frees`: the slot is freed whatever `timed_out` does to the host, for an IPv4 and an IPv6 key.
`SlotMatches.no_first`: a slot `timed_out` is not called for has no first fragment to report about. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines (call_time_eq callNow_of_lt)
set_option autoImplicit false

namespace IpLayerReassemble

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

private theorem end_bind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {y : β}
    (hx : x = ok a) (hf : f a = ok y) : (x >>= f) = ok y := by
  rw [hx, bind_tc_ok, hf]

/-- The table `r1` is `r` with the slot `at_` freed: its reassembly is gone, every other one is kept. -/
structure FreedSlot (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (entries : List (Host.Key × Host.Reassembly))
    (at_ : Usize) (slots : Slice reasm.Slot) (inside : at_.val < slots.val.length)
    (r1 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  table : ReasmInv mem cfg r1 (entries.filter fun p => decide (p.1 ≠ keyOf (slots.val[at_.val]'inside).key))
  fewer : (entries.filter fun p => decide (p.1 ≠ keyOf (slots.val[at_.val]'inside).key)).length < entries.length
  count : r1.count = r.count
  data_max : r1.data_max = r.data_max
  holding : r1.holding = r.holding
  slots_freed : ∀ slots1, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok slots1 →
    slots1.val = slots.val.set at_.val { slots.val[at_.val]'inside with phase := .Free }

/-- `Ip::end_slot` on a slot that gathers or has given up: it sets the clock, calls `timed_out` when the slot
gathers and has its first fragment, and frees the slot. -/
theorem end_slot_frees {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {cfg : HostConfig}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {entries : List (Host.Key × Host.Reassembly)}
    (table : ReasmInv mem cfg s.reasm entries) {at_ : Usize} (below : at_.val < s.reasm.count.val) {now : U64}
    (later : s.host.now.val ≤ now.val) (small : now.val < U64.max) {slots : Slice reasm.Slot}
    (read : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok slots)
    (inside : at_.val < slots.val.length) (active : (slots.val[at_.val]'inside).phase.isActive = true) :
    let slot := slots.val[at_.val]'inside
    let host := { s.host with now }
    ∃ r1, FreedSlot mem cfg s.reasm entries at_ slots inside r1 ∧
      ∀ h1, (if slot.phase = .Gathering ∧ 0 < slot.head.val then
          match slot.key.version with
          | .V4 => v4.timed_out mem host s.reasm at_
          | .V6 => v6.timed_out mem host s.reasm at_ now
        else ok host) = ok h1 →
        Ip.end_slot mem s at_ now = ok { s with host := h1, reasm := r1 } := by
  intro slot host
  obtain ⟨_, slotRun⟩ := reasm_slot_spec mem s.reasm at_ table.wf below slots read
  obtain ⟨slots0, octets, slices⟩ := table.wf.memSlices
  obtain rfl := Library.ok_inj (read.symm.trans slices.slots_ref)
  have notHeld : s.reasm.holding.val ≠ at_.val := fun same => by
    have held : slot.phase = .Held := (slices.held_iff at_.val below).mpr same.symm
    rw [show (slots.val[at_.val]'inside).phase = .Held from held] at active; cases active
  obtain ⟨_, r1, freed⟩ := reasm_free_spec mem cfg s.reasm entries at_ table below notHeld slots read
  have kept := freed.inv
  simp only [active, ↓reduceIte] at kept
  obtain ⟨_, held, _⟩ := (table.matchSlices slots octets read slices.memory_ref).2.1 at_.val below inside active
  refine ⟨r1, ⟨kept, List.length_filter_lt_length_iff_exists.mpr ⟨_, held, by simp⟩, freed.count_eq, freed.data_max_eq, freed.holding_eq, fun slots1 read1 => ?_⟩, fun h1 ran => ?_⟩
  · obtain ⟨r1', again⟩ := reasm_free_wf_spec mem s.reasm at_ table.wf.laws table.wf.dataMaxBound
      table.wf.dataMaxAligned table.wf.holdingBound below notHeld
      ⟨slots, octets, read, slices.memory_ref, slices.count_le, slices.memory_fit, slices.slot_wf,
        fun i low _ => slices.held_iff i low, slices.keys_distinct, slices.turns_valid⟩
    obtain rfl := Library.ok_inj (freed.ok_eq.symm.trans again.ok_eq)
    obtain ⟨slots1', octets1, slices1⟩ := again.wf.memSlices
    obtain rfl := Library.ok_inj (read1.symm.trans slices1.slots_ref)
    obtain ⟨_, _, _, set_, _⟩ := again.slices_after slots octets slots1 octets1 read slices.memory_ref read1
      slices1.memory_ref
    exact set_ inside
  · unfold Ip.end_slot
    rw [call_time_eq, bind_ok, callNow_of_lt small, IpLayerHost.later_clock_of_le later, bind_ok]
    refine end_bind slotRun (end_bind (a := decide (slot.phase = .Gathering)) (by cases slot.phase <;> simp)
      (end_bind (a := h1) ?_ (end_bind freed.ok_eq rfl)))
    have same : ((decide (slot.phase = .Gathering) && decide (slot.head > 0#usize)) = true) ↔
        (slot.phase = .Gathering ∧ 0 < slot.head.val) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact Iff.rfl
    rw [← ran]
    exact if_congr same rfl rfl

/-- A slot that has given up or has no first fragment holds a reassembly that owes no Time Exceeded. -/
theorem SlotMatches.no_first {cfg : HostConfig} {dataMax : Nat} {octets : Slice U8} {at_ : Nat} {slot : reasm.Slot}
    {k : Host.Key} {r : Host.Reassembly} (same : SlotMatches cfg dataMax octets at_ slot k r)
    (none_ : ¬ (slot.phase = .Gathering ∧ 0 < slot.head.val)) : r.zero = none ∨ r.abandoned = true := by
  rcases same.phaseMatch with ⟨gathering, _⟩ | ⟨_, abandoned⟩
  · exact .inl ((same.gathering gathering).head_zero_iff.mp (by
      have := mt (And.intro gathering) none_; omega))
  · exact .inr abandoned

end IpLayerReassemble
