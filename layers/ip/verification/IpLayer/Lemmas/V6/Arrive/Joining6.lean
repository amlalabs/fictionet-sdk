import IpLayer.Lemmas.ExpireKey
import IpLayer.Lemmas.V6.Arrive.Keeps6
import IpLayer.Lemmas.V6.Arrive.Piece6
import IpLayer.Lemmas.V6.Arrive.V6GatherCarriedInv

/-! # An IPv6 fragment and the slot it goes to

`Arrived6`: the fragment, as IP and the rules read it. `Joining6`: the slot that `v4.slot_for` found for its datagram.
`Joining6.overlap`: data that overlaps abandons the datagram (RFC 5722 4). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- The fragment `p` with data, its Fragment header at `at_f`, addressed to `host`. -/
structure Arrived6 (host : HostConfig) (p : Slice U8) (h : fictionet_proto_ip.ipv6.Packet) (at_f : Usize)
    (f : fictionet_proto_ip.ipv6.Fragment) (start from_ : Usize) (data : Slice U8) : Prop where
  well : WellFormed6 (wire p.val)
  addressed : Addressed6 host (wire p.val)
  walk : walkFrom host (wire p.val) (limit6 (wire p.val)) (byteAt (wire p.val) 6) 40 6 true = .fragment at_f.val h.field.val
  queueable : Queueable host (wire p.val) (limit6 (wire p.val)) at_f.val
  position : 40 ≤ at_f.val
  headed : at_f.val + 8 ≤ h.end.val
  within : h.end.val ≤ p.length
  end_eq : h.end.val = limit6 (wire p.val)
  field : h.field.val = 6 ∨ (40 ≤ h.field.val ∧ h.field.val < at_f.val)
  /-- The first fragment has more behind it, and its headers up to the upper layer in it (RFC 8200 4.5, RFC 7112). -/
  first : fragOffset (wire p.val) at_f.val = 0 → fragMore (wire p.val) at_f.val = true ∧
    v6ErrorInspectLength ((wire p.val).take (limit6 (wire p.val))) = limit6 (wire p.val) ∧
    (∃ e ∈ (ipv6Walk (protocolConfig6 host) ((wire p.val).take (limit6 (wire p.val)))).exts,
      ∃ i, e.ext = .fragment 0 true i) ∧
    chainUpperBy true (v6NextHeader ((wire p.val).take (limit6 (wire p.val)))) 40
        (slice ((wire p.val).take (limit6 (wire p.val))) 40 (limit6 (wire p.val) - 40)) =
      (chainUpperBy true (fragNext (wire p.val) at_f.val) 0
        (((wire p.val).take (limit6 (wire p.val))).drop (at_f.val + 8))).map fun pr => (pr.1, pr.2 + at_f.val + 8)
  reads : GatherReads p h at_f f start from_ data
  piece : Piece6 p h at_f f start from_ data
  some_ : 0 < data.length
  aligned : Aligned (piece6 (wire p.val) (limit6 (wire p.val)) at_f.val)
  near : at_f.val ≤ 128

/-- The reassembly `base` with the fragment `p` in it. -/
def joined6 (host : HostConfig) (p : List UInt8) (position field : Nat) (group : Bool) (base : Reassembly) : Reassembly :=
  let g := piece6 p (limit6 p) position
  { base with
    fragments := base.fragments ++ [g]
    last := if g.more then base.last else some g.finish
    zero := match base.zero with | some z => some z | none => zeroIf6 host p (limit6 p) position field group g }

/-- The fragment `p` goes to the slot `i` of the table `r0`, which `v4.slot_for` left of `r`. The slot matches `base`, the
reassembly of the datagram `k`, a new one when the rules had none. -/
structure Joining6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (tables host : HostConfig) (q : Whole.State)
    (t : Nat) (group : Bool) (p : Slice U8) (h : fictionet_proto_ip.ipv6.Packet) (at_f : Usize) (key : reasm.Key)
    (r r0 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (i : Usize) (before : List (Key × Reassembly))
    (slots : Slice reasm.Slot) (octets : Slice U8) (k : Key) (base : Reassembly) : Prop where
  /-- Both hosts read IPv6 headers alike. -/
  native : protocolConfig6 host = protocolConfig6 tables
  table : Table6 mem tables r q.reasm
  free : q.held = none
  unfinished : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z
  key_eq : k = .v6 (source6 (wire p.val)) (destination6 (wire p.val)) (fragId (wire p.val) at_f.val)
  version : key.version = .V6
  gathering : Gathering6 mem tables key k i r0 before (q.reasm.filter fun e => decide (e.1 ≠ k)) slots octets
  count : r0.count = r.count
  data_max : r0.data_max = r.data_max
  holding : r0.holding = r.holding
  matches_ : ∀ within : i.val < slots.val.length,
    SlotMatches tables r0.data_max.val octets i.val (slots.val[i.val]'within) k base
  stored : Stored6 tables k base
  old : (k, base) ∈ q.reasm ∨ base.fragments = [] ∧ base.last = none ∧ base.zero = none
  /-- The rules' step, with data that overlaps and without. -/
  abandons : (∃ g ∈ base.fragments, Overlap (piece6 (wire p.val) (limit6 (wire p.val)) at_f.val) g) →
    Takes6 host q t (wire p.val) group at_f.val h.field.val k { base with abandoned := true }
  joins : (¬ ∃ g ∈ base.fragments, Overlap (piece6 (wire p.val) (limit6 (wire p.val)) at_f.val) g) →
    Takes6 host q t (wire p.val) group at_f.val h.field.val k (joined6 host (wire p.val) at_f.val h.field.val group base)

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {tables host : HostConfig} {q : Whole.State} {t : Nat}
  {group : Bool} {p : Slice U8} {h : fictionet_proto_ip.ipv6.Packet} {at_f : Usize} {key : reasm.Key}
  {r r0 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {i : Usize} {before : List (Key × Reassembly)}
  {slots : Slice reasm.Slot} {octets : Slice U8} {k : Key} {base : Reassembly}

theorem Joining6.six (j : Joining6 mem tables host q t group p h at_f key r r0 i before slots octets k base) :
    ∃ s d ident, k = .v6 s d ident := ⟨_, _, _, j.key_eq⟩

/-- The slot lies in the table and gathers. -/
theorem Joining6.slot (j : Joining6 mem tables host q t group p h at_f key r r0 i before slots octets k base) :
    ∃ within : i.val < slots.val.length, (slots.val[i.val]'within).phase = .Gathering ∧ (slots.val[i.val]'within).key = key := by
  have within : i.val < slots.val.length := by
    have := j.gathering.slices.count_le; have := j.gathering.inside; simp only [Slice.length] at *; omega
  exact ⟨within, j.gathering.gathers within⟩

/-- The other reassemblies leave a slot for this one. -/
theorem Joining6.free_slot (j : Joining6 mem tables host q t group p h at_f key r r0 i before slots octets k base) :
    (q.reasm.filter fun e => decide (e.1 ≠ k)).length < r.count.val := by
  obtain ⟨within, gathers, keyed⟩ := j.slot
  obtain ⟨-, active, -⟩ := j.gathering.inv.matchSlices _ _ j.gathering.slices.slots_ref j.gathering.slices.memory_ref
  obtain ⟨entry, inside, -⟩ := active i.val j.gathering.inside within (by rw [gathers]; rfl)
  rw [keyed, j.gathering.key_eq] at inside
  have distinct : ((k, entry) :: q.reasm.filter fun e => decide (e.1 ≠ k)).Nodup := List.nodup_cons.mpr
    ⟨fun old => j.gathering.apart _ old rfl, j.gathering.distinct.imp fun apart same => apart (congrArg Prod.fst same)⟩
  have fewer := (List.subperm_of_subset distinct (List.cons_subset.mpr
    ⟨inside, fun e old => (j.gathering.others e.1 e.2 (j.gathering.apart e old)).mpr old⟩)).length_le
  have := IpLayerExpire.reasm_length_le j.gathering.inv
  rw [List.length_cons] at fewer
  rw [← j.count]
  omega

/-- The slot is freed, whatever was written in it: the reassembly of `k` is gone. -/
theorem Joining6.freed (j : Joining6 mem tables host q t group p h at_f key r r0 i before slots octets k base)
    {r1 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (wf : ReasmWfExc mem r1 i.val) (count : r1.count = r0.count)
    (data_max : r1.data_max = r0.data_max) (holding : r1.holding = r0.holding) {slots1 : Slice reasm.Slot}
    {octets1 : Slice U8} (slots_ref : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok slots1)
    (memory_ref : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r1.memory = ok octets1)
    {own : reasm.Slot} (wrote : slots1.val = slots.val.set i.val own) (long : octets1.length = octets.length)
    (others : ∀ j, j ≠ i.val → ∀ pos, slotBase r0.data_max.val j ≤ pos → pos < slotBase r0.data_max.val (j + 1) →
      octets1.val[pos]? = octets.val[pos]?) :
    ∃ r2, reasm.Reassembly.free mem r1 i = ok r2 ∧
      Next6 mem tables r q.reasm r2 (q.reasm.filter fun e => decide (e.1 ≠ k)) := by
  obtain ⟨within, gathers, _⟩ := j.slot
  have not_held : r0.holding.val ≠ i.val := fun same => by
    have held := (j.gathering.slices.held_iff i.val j.gathering.inside).mpr same.symm
    rw [gathers] at held; cases held
  obtain ⟨r2, run, inv, count2, data_max2, holding2⟩ := j.gathering.freed not_held r1 wf count data_max holding
    (fun _ read => by obtain rfl := Library.ok_inj (memory_ref.symm.trans read); exact ⟨long, others⟩)
    (fun _ read => by
      obtain rfl := Library.ok_inj (slots_ref.symm.trans read)
      exact ⟨by simp only [Slice.length, wrote, List.length_set],
        fun n _ other => by simp only [wrote, List.getElem_set_ne (Ne.symm other)]⟩)
  exact ⟨r2, run, j.table.without inv (count2.trans j.count) (data_max2.trans j.data_max) (holding2.trans j.holding)⟩

/-- Data that overlaps: the datagram is abandoned, and waits for its deadline. -/
theorem Joining6.overlap (j : Joining6 mem tables host q t group p h at_f key r r0 i before slots octets k base)
    (over : ∃ g ∈ base.fragments, Overlap (piece6 (wire p.val) (limit6 (wire p.val)) at_f.val) g) :
    ∃ r1, reasm.Reassembly.abandon mem r0 i = ok r1 ∧
      Keeps6 mem tables host q t (wire p.val) group at_f.val h.field.val r none r1 := by
  have old : (k, base) ∈ q.reasm := j.old.resolve_right fun ⟨none_, _⟩ => by
    obtain ⟨_, inside, _⟩ := over; rw [none_] at inside; cases inside
  obtain ⟨within, gathers, keyed⟩ := j.slot
  have slices := j.gathering.slices
  obtain ⟨r1, post⟩ := reasm_abandon_wf_spec mem r0 i j.gathering.inv.wf j.gathering.inside fun _ read _ => by
    obtain rfl := Library.ok_inj (slices.slots_ref.symm.trans read); rw [gathers]; rfl
  obtain ⟨slots1, octets1, slices1⟩ := post.wf.memSlices
  obtain rfl : octets1 = octets := Library.ok_inj (slices1.memory_ref.symm.trans (post.memory_eq ▸ slices.memory_ref))
  obtain ⟨long, wrote⟩ := post.slots_after slots slots1 slices.slots_ref slices1.slots_ref
  have wrote := wrote within
  have within1 : i.val < slots1.val.length := by simp only [Slice.length] at long; omega
  have own : slots1.val[i.val]'within1 = { slots.val[i.val]'within with phase := .Abandoned } := by
    simp only [wrote, List.getElem_set_self]
  have matches1 : SlotMatches tables r0.data_max.val octets1 i.val (slots1.val[i.val]'within1) k
      { base with abandoned := true } := by
    rw [own]
    refine SlotMatches.frame (j.matches_ within) [.slot .phase, .entry .abandoned] (fun p hp => ?_) (fun f hf => ?_)
    · rcases p with p | p | _ | _
      · cases p <;> first | (exfalso; revert hp; decide) | exact rfl
      · cases p <;> first | (exfalso; revert hp; decide) | exact rfl
      · exact rfl
      · exact rfl
    cases f
    all_goals try (exfalso; revert hf; decide)
    · exact Or.inr ⟨rfl, rfl⟩
    · exact fun hc => by cases hc
    · exact fun hc => by cases hc
  have inv := j.gathering.written { base with abandoned := true } r1 slots1 octets1 post.wf post.count_eq post.data_max_eq
    post.earliest_eq slices1.slots_ref slices1.memory_ref long rfl
    (fun n _ other => by simp only [wrote, List.getElem_set_ne (Ne.symm other)])
    (fun _ _ => ⟨by rw [own]; rfl, by rw [own], by rw [own]; exact keyed, matches1⟩) fun _ _ _ _ _ => rfl
  have sound := j.table.sound _ old
  exact ⟨r1, post.ok_eq, (j.abandons over).kept j.unfinished (j.unfinished _ old)
    (j.table.replaced inv (post.count_eq.trans j.count) (post.data_max_eq.trans j.data_max)
      (post.holding_eq.trans j.holding) j.six j.stored
      { ecn := sound.ecn, within_known_end := sound.within_known_end, within_final_fragment := sound.within_final_fragment })⟩

end IpLayerV6
