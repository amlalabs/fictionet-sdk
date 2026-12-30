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
  /-- The datagram waits for more. -/
  | waits {r' entries} (step : Whole.Step host ipChoices q (.frag6 t p group position field) { q with reasm := entries })
      (next : Next6 mem tables r q.reasm r' entries) (unfinished : ∀ e ∈ entries, ¬ ∃ n z, Finished e.2 n z) :
      Keeps6 mem tables host q t p group position field r none r'
  /-- Its reassembly ends with this fragment. -/
  | ends {r' k entry q1 rest} (keyed : k = .v6 (source6 p) (destination6 p) (fragId p position))
      (step : Whole.Step host ipChoices q (.frag6 t p group position field) q1)
      (stored : (k, entry) ∈ q1.reasm) (unfit : Unfit6 entry)
      (rest_eq : rest = q1.reasm.filter fun e => decide (e.1 ≠ k))
      (sub : ∀ e ∈ rest, e ∈ q.reasm)
      (dropped : { q with reasm := rest } =
        { q1 with reasm := rest, held := if q1.held = some k then none else q1.held })
      (next : Next6 mem tables r q.reasm r' rest) :
      Keeps6 mem tables host q t p group position field r none r'
  /-- The datagram is whole. It had a reassembly before: a fragment alone is never a whole datagram. -/
  | whole {r' i k entry slots octets} (keyed : k = .v6 (source6 p) (destination6 p) (fragId p position))
      (step : Whole.Step host ipChoices q (.frag6 t p group position field)
        { q with reasm := q.keep k entry, held := some k })
      (stored : (k, entry) ∈ q.keep k entry)
      (rest_eq : (q.keep k entry).filter (fun e => decide (e.1 ≠ k)) = q.reasm.filter (fun e => decide (e.1 ≠ k)))
      (next : Next6 mem tables r q.reasm r' (q.keep k entry))
      (finished : Finished6 mem tables r' i k entry slots octets)
      (fewer : (q.reasm.filter fun e => decide (e.1 ≠ k)).length < q.reasm.length) :
      Keeps6 mem tables host q t p group position field r (some i) r'

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {tables host : HostConfig}
  {r r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} {t : Nat} {p : List UInt8} {group : Bool}
  {position field : Nat} {k : Key} {entry : Reassembly} {entries : List (Key × Reassembly)}

theorem mem_keep_self (q : Whole.State) (k : Key) (entry : Reassembly) : (k, entry) ∈ q.keep k entry := by
  unfold Whole.State.keep
  split
  · rename_i hany
    obtain ⟨e, he, hkeq⟩ := List.any_eq_true.mp hany
    exact List.mem_map.mpr ⟨e, he, by simp [of_decide_eq_true hkeq]⟩
  · exact List.mem_append_right _ List.mem_cons_self

theorem filter_map_keep (l : List (Key × Reassembly)) (k : Key) (entry : Reassembly) :
    (l.map fun e => if e.1 = k then (k, entry) else e).filter (fun e => decide (e.1 ≠ k)) =
      l.filter fun e => decide (e.1 ≠ k) := by
  induction l with
  | nil => rfl
  | cons e es ih =>
    by_cases h : e.1 = k
    · simp only [List.map_cons, List.filter_cons, h, ↓reduceIte, ne_eq, not_true_eq_false, decide_false]
      exact ih
    · simp only [List.map_cons, List.filter_cons, h, ↓reduceIte, ne_eq, not_false_eq_true, decide_true]
      exact congrArg (e :: ·) ih

/-- The table with a subset `rest` of the reassemblies `entries`. -/
theorem Table6.without (table : Table6 mem tables r entries) {rest : List (Key × Reassembly)}
    (inv : ReasmInv mem tables r' rest) (sub : ∀ e ∈ rest, e ∈ entries)
    (count : r'.count = r.count) (data_max : r'.data_max = r.data_max) (holding : r'.holding = r.holding) :
    Next6 mem tables r entries r' rest where
  inv := inv
  none_held := by rw [holding, count, table.none_held]
  stored := fun k entry member six => table.stored k entry (sub _ member) six
  sound := fun e member => table.sound e (sub e member)
  count := count
  data_max := data_max
  added := fun e member => .inl (sub e member)

/-- The table with `entry` as the reassembly of `k` (via `q.keep k entry`). -/
theorem Table6.replaced (table : Table6 mem tables r q.reasm)
    (inv : ReasmInv mem tables r' (q.keep k entry))
    (count : r'.count = r.count) (data_max : r'.data_max = r.data_max) (holding : r'.holding = r.holding)
    (six : ∃ s d i, k = .v6 s d i) (stored : Stored6 tables k entry) (sound : IpLayerRuns.Sound entry) :
    Next6 mem tables r q.reasm r' (q.keep k entry) where
  inv := inv
  none_held := by rw [holding, count, table.none_held]
  stored := fun k' e member six' => by
    rcases IpLayerRuns.mem_keep_old member with ⟨rfl, rfl⟩ | ⟨_, old⟩
    · exact stored
    · exact table.stored k' e old six'
  sound := fun e member => by
    rcases IpLayerRuns.mem_keep_old member with ⟨rfl, rfl⟩ | ⟨_, old⟩
    · exact sound
    · exact table.sound e old
  count := count
  data_max := data_max
  added := fun e member => by
    rcases IpLayerRuns.mem_keep_old member with ⟨rfl, rfl⟩ | ⟨_, old⟩
    · exact .inr six
    · exact .inl old

/-- The step that takes the fragment in leaves `entry` as the reassembly of `k`, held when it is finished. -/
structure Takes6 (host : HostConfig) (q : Whole.State) (t : Nat) (p : List UInt8) (group : Bool) (position field : Nat)
    (k : Key) (entry : Reassembly) : Prop where
  waits : (¬ ∃ n z, Finished entry n z) → Whole.Step host ipChoices q (.frag6 t p group position field)
    { q with reasm := q.keep k entry }
  whole : (∃ n z, Finished entry n z) → Whole.Step host ipChoices q (.frag6 t p group position field)
    { q with reasm := q.keep k entry, held := some k }

/-- An entry that does not fit ends, and its slot is free. -/
theorem Takes6.ends (takes : Takes6 host q t p group position field k entry) (free : q.held = none)
    (keyed : k = .v6 (source6 p) (destination6 p) (fragId p position)) (unfit : Unfit6 entry)
    {rest : List (Key × Reassembly)} (rest_eq : rest = (q.keep k entry).filter fun e => decide (e.1 ≠ k))
    (next : Next6 mem tables r q.reasm r' rest) :
    Keeps6 mem tables host q t p group position field r none r' := by
  have sub : ∀ e ∈ rest, e ∈ q.reasm := fun e he => by
    rw [rest_eq, List.mem_filter] at he
    rcases IpLayerRuns.mem_keep_old he.1 with ⟨hk, _⟩ | ⟨_, old⟩
    · exact absurd hk (of_decide_eq_true he.2)
    · exact old
  by_cases finished : ∃ n z, Finished entry n z
  · exact .ends keyed (takes.whole finished) (mem_keep_self q k entry) unfit rest_eq sub
      (by dsimp only; rw [free, ite_eq_left rfl]) next
  · exact .ends keyed (takes.waits finished) (mem_keep_self q k entry) unfit rest_eq sub
      (by dsimp only; rw [free, ite_eq_right nofun]) next

/-- An entry that waits. -/
theorem Takes6.kept (takes : Takes6 host q t p group position field k entry)
    (unfinished : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z) (open_ : ¬ ∃ n z, Finished entry n z)
    (next : Next6 mem tables r q.reasm r' (q.keep k entry)) :
    Keeps6 mem tables host q t p group position field r none r' :=
  .waits (takes.waits open_) next fun e member => by
    rcases IpLayerRuns.mem_keep_old member with ⟨rfl, rfl⟩ | ⟨_, old⟩
    · exact open_
    · exact unfinished e old

/-- An entry that fits waits, or `Reassembly::complete` finds the datagram whole. -/
theorem Takes6.settles (takes : Takes6 host q t p group position field k entry) (table : Table6 mem tables r q.reasm)
    (unfinished : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (inv : ReasmInv mem tables r' (q.keep k entry))
    (count : r'.count = r.count) (data_max : r'.data_max = r.data_max) (holding : r'.holding = r.holding)
    (keyed : k = .v6 (source6 p) (destination6 p) (fragId p position)) (stored : Stored6 tables k entry)
    (had : (∃ n z, Finished entry n z) → ∃ base, (k, base) ∈ q.reasm)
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
      (Nat.le_trans (Nat.mul_le_mul_right _ inside) (Nat.le_of_add_right_le slices.memory_fit)) headed known (fits known) all
    obtain ⟨base, old⟩ := had ⟨_, z, finished⟩
    have hany : (q.reasm.any fun e => decide (e.1 = k)) = true :=
      List.any_eq_true.mpr ⟨(k, base), old, by simp⟩
    have rest_eq : (q.keep k entry).filter (fun e => decide (e.1 ≠ k)) = q.reasm.filter (fun e => decide (e.1 ≠ k)) := by
      unfold Whole.State.keep
      simp only [hany, ↓reduceIte]
      exact filter_map_keep q.reasm k entry
    exact .whole keyed (takes.whole ⟨_, z, finished⟩) (mem_keep_self q k entry) rest_eq next
      ⟨slices, inside, within, gathering, version, matches_, known, z, finished, bytes.reassembles⟩
      (List.length_filter_lt_length_iff_exists.mpr ⟨_, old, by simp⟩)

end IpLayerV6
