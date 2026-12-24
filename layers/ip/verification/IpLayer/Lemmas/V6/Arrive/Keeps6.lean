import IpLayer.Lemmas.Sound
import IpLayer.Lemmas.SpecFields.StepReasm6
import IpLayer.Lemmas.Reassemble.ReasmPlaceExc
import IpLayer.Lemmas.V6.Reasm.ReasmNotAccOfDecodeErr

/-! # What `v6.keep` makes of an IPv6 fragment

The reassembly table is all that `v6.keep` changes, so this says nothing of the rest of IP's state: `Table6` is what it
reads of the table, `Next6` what it leaves there, and `Keeps6` the step of the rules it takes. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- The table `r` has the reassemblies `entries`, and no slot is held. `tables` is the host that opened the IPv4 ones. -/
structure Table6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (tables : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (entries : List (Key × Reassembly)) : Prop where
  inv : ReasmInv mem tables r entries
  none_held : r.holding = r.count
  stored : ReasmV6Inv tables entries
  sound : ∀ e ∈ entries, IpLayerRuns.Sound e.2

/-- The table `r'` with `after` comes from `r` with `before`: only an IPv6 reassembly is new. -/
structure Next6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (tables : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (before : List (Key × Reassembly))
    (r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (after : List (Key × Reassembly)) : Prop
    extends Table6 mem tables r' after where
  count : r'.count = r.count
  data_max : r'.data_max = r.data_max
  added : ∀ e ∈ after, e ∈ before ∨ ∃ s d i, e.1 = .v6 s d i

/-- What the rules keep of every reassembly of an IPv6 datagram `k`. -/
def Stored6 (tables : HostConfig) (k : Key) (entry : Reassembly) : Prop :=
  (∀ z, entry.zero = some z → V6ZeroStored (protocolConfig6 tables) z) ∧ (∀ f ∈ entry.fragments, f.start < f.finish) ∧
    ∀ z, entry.zero = some z → ∀ source destination ident, k = .v6 source destination ident →
      destination6 z.header = destination

/-- The slot `i` of `r` has the whole datagram `k`: what `v6.reassembled` reads of it. -/
structure Finished6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (tables : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (i : Usize) (k : Key) (entry : Reassembly)
    (slots : Slice reasm.Slot) (octets : Slice U8) : Prop where
  slices : ReasmSlices mem r slots octets
  inside : i.val < r.count.val
  slot : ∃ within : i.val < slots.val.length,
    (slots.val[i.val]'within).phase = .Gathering ∧ (slots.val[i.val]'within).key.version = .V6 ∧
    SlotMatches tables r.data_max.val octets i.val (slots.val[i.val]'within) k entry ∧
    (slots.val[i.val]'within).total ≠ reasm.UNKNOWN ∧
    ∃ z, Finished entry (slots.val[i.val]'within).total.val z ∧
      Reassembles entry.fragments (slots.val[i.val]'within).total.val
        (wire (slotDataBytes octets r.data_max.val i.val (slots.val[i.val]'within).total.val))

/-- The rules drop such a reassembly at once: CE with Not-ECT (RFC 3168 5.3), or data past its last octet. -/
def Unfit6 (entry : Reassembly) : Prop :=
  (¬ ∃ code, ReassemblyEcn entry.fragments code) ∨ ∃ last extra, FragmentPastFinal entry last extra

theorem Unfit6.reason {entry : Reassembly} (unfit : Unfit6 entry) (cfg : HostConfig) (ch : Choices) (q : Whole.State) :
    Nonempty (Reasm6DropReason cfg ch q entry) := by
  rcases unfit with mixed | ⟨last, extra, past⟩
  · exact ⟨.conflictingEcn mixed⟩
  · exact ⟨.pastLastFragment last extra past⟩

/-- What `v6.keep` does at `t` with the fragment `p` that it does not drop unread: the step of the rules from `q`, whose
reassemblies are those of `r`, the table it leaves, and the slot of the datagram that is now whole. -/
inductive Keeps6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (tables host : HostConfig) (q : Whole.State)
    (t : Nat) (p : List UInt8) (group : Bool) (position field : Nat)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    Option Usize → reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Prop where
  /-- Every slot is in use. -/
  | full (step : Whole.Step host ipChoices q (.dropFull6 t p group) q) :
      Keeps6 mem tables host q t p group position field r none r
  /-- The datagram waits for more. -/
  | waits {r' entries} (step : Whole.Step host ipChoices q (.frag6 t p group position field) { q with reasm := entries })
      (next : Next6 mem tables r q.reasm r' entries) (unfinished : ∀ e ∈ entries, ¬ ∃ n z, Finished e.2 n z) :
      Keeps6 mem tables host q t p group position field r none r'
  /-- Its reassembly ends with this fragment, which had a slot. -/
  | ends {r' k entry q1} (keyed : k = .v6 (source6 p) (destination6 p) (fragId p position))
      (step : Whole.Step host ipChoices q (.frag6 t p group position field) q1)
      (stored : (k, entry) ∈ q1.reasm) (unfit : Unfit6 entry)
      (slot : (q.reasm.filter fun e => decide (e.1 ≠ k)).length < r.count.val)
      (rest : { q with reasm := q.reasm.filter fun e => decide (e.1 ≠ k) } =
        { q1 with reasm := q1.reasm.filter (fun e => decide (e.1 ≠ k)), held := if q1.held = some k then none else q1.held })
      (next : Next6 mem tables r q.reasm r' (q.reasm.filter fun e => decide (e.1 ≠ k))) :
      Keeps6 mem tables host q t p group position field r none r'
  /-- The datagram is whole. It had a reassembly before: a fragment alone is never a whole datagram. -/
  | whole {r' i k entry slots octets} (keyed : k = .v6 (source6 p) (destination6 p) (fragId p position))
      (step : Whole.Step host ipChoices q (.frag6 t p group position field)
        { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)) ++ [(k, entry)], held := some k })
      (next : Next6 mem tables r q.reasm r' (q.reasm.filter (fun e => decide (e.1 ≠ k)) ++ [(k, entry)]))
      (finished : Finished6 mem tables r' i k entry slots octets)
      (fewer : (q.reasm.filter fun e => decide (e.1 ≠ k)).length < q.reasm.length) :
      Keeps6 mem tables host q t p group position field r (some i) r'

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {tables host : HostConfig}
  {r r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} {t : Nat} {p : List UInt8} {group : Bool}
  {position field : Nat} {k : Key} {entry : Reassembly} {entries : List (Key × Reassembly)}

/-- The table without the reassembly of `k`. -/
theorem Table6.without (table : Table6 mem tables r entries)
    (inv : ReasmInv mem tables r' (entries.filter fun e => decide (e.1 ≠ k))) (count : r'.count = r.count)
    (data_max : r'.data_max = r.data_max) (holding : r'.holding = r.holding) :
    Next6 mem tables r entries r' (entries.filter fun e => decide (e.1 ≠ k)) where
  inv := inv
  none_held := by rw [holding, count, table.none_held]
  stored := reasmV6Stored_filter table.stored _
  sound := fun e member => table.sound e (List.mem_filter.mp member).1
  count := count
  data_max := data_max
  added := fun _ member => .inl (List.mem_filter.mp member).1

/-- The table with `entry` as the reassembly of `k`. -/
theorem Table6.replaced (table : Table6 mem tables r entries)
    (inv : ReasmInv mem tables r' (entries.filter (fun e => decide (e.1 ≠ k)) ++ [(k, entry)]))
    (count : r'.count = r.count) (data_max : r'.data_max = r.data_max) (holding : r'.holding = r.holding)
    (six : ∃ s d i, k = .v6 s d i) (stored : Stored6 tables k entry) (sound : IpLayerRuns.Sound entry) :
    Next6 mem tables r entries r' (entries.filter (fun e => decide (e.1 ≠ k)) ++ [(k, entry)]) where
  inv := inv
  none_held := by rw [holding, count, table.none_held]
  stored := reasmV6Stored_append_v6 (reasmV6Stored_filter table.stored _) stored.1 stored.2.1 stored.2.2
  sound := fun e member => by
    rcases List.mem_append.mp member with old | new
    · exact table.sound e (List.mem_filter.mp old).1
    · rw [List.mem_singleton.mp new]; exact sound
  count := count
  data_max := data_max
  added := fun e member => by
    rcases List.mem_append.mp member with old | new
    · exact .inl (List.mem_filter.mp old).1
    · rw [List.mem_singleton.mp new]; exact .inr six

/-- The step that takes the fragment in leaves `entry` as the reassembly of `k`, held when it is finished. -/
structure Takes6 (host : HostConfig) (q : Whole.State) (t : Nat) (p : List UInt8) (group : Bool) (position field : Nat)
    (k : Key) (entry : Reassembly) : Prop where
  waits : (¬ ∃ n z, Finished entry n z) → Whole.Step host ipChoices q (.frag6 t p group position field)
    { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)) ++ [(k, entry)] }
  whole : (∃ n z, Finished entry n z) → Whole.Step host ipChoices q (.frag6 t p group position field)
    { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)) ++ [(k, entry)], held := some k }

/-- An entry that does not fit ends, and its slot is free. -/
theorem Takes6.ends (takes : Takes6 host q t p group position field k entry) (free : q.held = none)
    (keyed : k = .v6 (source6 p) (destination6 p) (fragId p position)) (unfit : Unfit6 entry)
    (slot : (q.reasm.filter fun e => decide (e.1 ≠ k)).length < r.count.val)
    (next : Next6 mem tables r q.reasm r' (q.reasm.filter fun e => decide (e.1 ≠ k))) :
    Keeps6 mem tables host q t p group position field r none r' := by
  have rest : (q.reasm.filter (fun e => decide (e.1 ≠ k)) ++ [(k, entry)]).filter (fun e => decide (e.1 ≠ k)) =
      q.reasm.filter fun e => decide (e.1 ≠ k) := by simp
  by_cases finished : ∃ n z, Finished entry n z
  · exact .ends keyed (takes.whole finished) (List.mem_append_right _ List.mem_cons_self) unfit slot
      (by dsimp only; rw [rest, free, ite_eq_left rfl]) next
  · exact .ends keyed (takes.waits finished) (List.mem_append_right _ List.mem_cons_self) unfit slot
      (by dsimp only; rw [rest, free, ite_eq_right nofun]) next

/-- An entry that waits. -/
theorem Takes6.kept (takes : Takes6 host q t p group position field k entry)
    (unfinished : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z) (open_ : ¬ ∃ n z, Finished entry n z)
    (next : Next6 mem tables r q.reasm r' (q.reasm.filter (fun e => decide (e.1 ≠ k)) ++ [(k, entry)])) :
    Keeps6 mem tables host q t p group position field r none r' :=
  .waits (takes.waits open_) next fun e member => by
    rcases List.mem_append.mp member with old | new
    · exact unfinished e (List.mem_filter.mp old).1
    · rw [List.mem_singleton.mp new]; exact open_

/-- An entry that fits waits, or `Reassembly::complete` finds the datagram whole. -/
theorem Takes6.settles (takes : Takes6 host q t p group position field k entry) (table : Table6 mem tables r q.reasm)
    (unfinished : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (inv : ReasmInv mem tables r' (q.reasm.filter (fun e => decide (e.1 ≠ k)) ++ [(k, entry)]))
    (count : r'.count = r.count) (data_max : r'.data_max = r.data_max) (holding : r'.holding = r.holding)
    (keyed : k = .v6 (source6 p) (destination6 p) (fragId p position)) (stored : Stored6 tables k entry)
    (fewer : (∃ n z, Finished entry n z) → (q.reasm.filter fun e => decide (e.1 ≠ k)).length < q.reasm.length)
    {i : Usize} (inside : i.val < r'.count.val) {slots : Slice reasm.Slot} {octets : Slice U8}
    (slots_ref : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok slots)
    (memory_ref : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r'.memory = ok octets)
    (within : i.val < slots.val.length) (gathering : (slots.val[i.val]'within).phase = .Gathering)
    (version : (slots.val[i.val]'within).key.version = .V6)
    (matches_ : SlotMatches tables r'.data_max.val octets i.val (slots.val[i.val]'within) k entry) :
    ∃ whole, reasm.Reassembly.complete mem r' i = ok whole ∧
      Keeps6 mem tables host q t p group position field r (if whole then some i else none) r' := by
  obtain ⟨slots1, octets1, slices⟩ := inv.wf.memSlices
  obtain rfl := Library.ok_inj (slots_ref.symm.trans slices.slots_ref)
  obtain rfl := Library.ok_inj (memory_ref.symm.trans slices.memory_ref)
  have wf := slices.slot_wf i.val inside
  have next := table.replaced inv count data_max holding ⟨_, _, _, keyed⟩ stored (IpLayerSound.sound_of_slot matches_ gathering wf)
  have busy : (slots.val[i.val]'within).phase ≠ .Free := by rw [gathering]; nofun
  have fits : (slots.val[i.val]'within).total ≠ reasm.UNKNOWN →
      (slots.val[i.val]'within).total.val ≤ r'.data_max.val := fun known => ((wf.totalBound busy).resolve_left known).2
  obtain ⟨_, whole, run, iff_⟩ := reasm_complete_spec mem r' i inv.wf inside
    (fun _ read _ => by obtain rfl := Library.ok_inj (slots_ref.symm.trans read); exact busy) slots octets slots_ref memory_ref
  refine ⟨whole, run, ?_⟩
  cases whole with
  | false =>
    exact takes.kept unfinished (reasm_incomplete_unfinished matches_ gathering inv.wf.dataMaxAligned fits
      fun all => Bool.false_ne_true (iff_.mpr all)) next
  | true =>
    obtain ⟨headed, known, all⟩ := iff_.mp rfl
    obtain ⟨z, finished, bytes⟩ := reasm_complete_rfc matches_ gathering inv.wf.dataMaxAligned
      (Nat.le_trans (Nat.mul_le_mul_right _ inside) slices.memory_fit) headed known (fits known) all
    exact .whole keyed (takes.whole ⟨_, z, finished⟩) next
      ⟨slices, inside, within, gathering, version, matches_, known, z, finished, bytes.reassembles⟩ (fewer ⟨_, z, finished⟩)

end IpLayerV6
