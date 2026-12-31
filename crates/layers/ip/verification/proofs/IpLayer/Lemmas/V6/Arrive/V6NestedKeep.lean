import IpLayer.Lemmas.V6.Arrive.V6GatherRun
import IpLayer.Lemmas.Reassemble.DataKept
import IpLayer.Lemmas.Reassemble.Bring
import IpLayer.Lemmas.ExpireKey
import IpLayer.Lemmas.V4.SlotFor4
import IpLayer.Lemmas.WireMut

/-! # A packet put together that is a fragment itself

`v6.nested` copies such a packet's data from its freed slot into the slot of its own datagram. Nothing that runs
between writes there, so it is `v6.keep` on the packet, with the slot freed (`v6_nested_of_keep`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerReassemble
open fictionet_core.layer (Arrival)
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

private theorem add_val {x y z : Usize} (run : x + y = ok z) : z.val = x.val + y.val := by
  have sum := UScalar.add_equiv x y
  rw [run] at sum
  exact sum.2.1

/-- The first octets of an array, written and read again. -/
private theorem head_copied {part : Slice U8} {last : Usize} (size : part.length = last.val) (room : last.val ≤ 136) :
    ∃ (old : Slice U8) (back : Slice U8 → Array U8 136#usize), core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) (Array.repeat 136#usize 0#u8) { «end» := last } =
        ok (old, back) ∧ core.slice.Slice.copy_from_slice core.marker.CopyU8 old part = ok part ∧
      core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8)) (back part)
        { «end» := last } = ok part := by
  obtain ⟨old, back, run, window⟩ := array_to_mut_ok (Array.repeat 136#usize 0#u8) { «end» := last } (by scalar_tac)
  refine ⟨old, back, run, slice_copy_u8_ok old part (window.length_eq.trans size.symm), ?_⟩
  obtain ⟨again, again_run, value, _⟩ := ok_of_spec (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
    { «end» := last } (back part).to_slice (by simp only [Array.length_to_slice]; scalar_tac))
  refine again_run.trans (congrArg ok (Slice.ext _ _ ?_))
  rw [value]
  simp only [Slice.length] at size
  rw [show (back part).to_slice.val = (back part).val by simp [Array.to_slice], window.back_eq part]
  refine List.ext_getElem? fun n => ?_
  have long : (List.setSlice! (Array.repeat 136#usize 0#u8).val 0 part.val).length = 136 := by
    rw [List.length_setSlice!]; exact (Array.repeat 136#usize 0#u8).property
  by_cases below : n < last.val
  · rw [List.getElem?_slice 0 last.val n _ ⟨by omega, by omega⟩, Nat.zero_add,
      List.setSlice!_getElem?_middle _ _ 0 n ⟨by omega, by omega, by simp; omega⟩, Nat.sub_zero]
  · rw [List.getElem?_eq_none (by rw [List.slice_length]; dsimp only; omega), List.getElem?_eq_none (by omega)]

/-- The headers and the data of slot `i` lie within the slot. -/
def UnitFits (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (i : Usize) : Prop :=
  ∀ slots own, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok slots →
    Slice.index_usize slots i = ok own → own.head.val ≤ 128 ∧ own.reach.val ≤ r.data_max.val ∧
      (own.total = reasm.UNKNOWN ∨ own.total.val ≤ r.data_max.val)

/-- The octets of a slot's unit are those of the memory from the slot's first octet on. -/
theorem unit_position {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {i base : Usize} {whole bs : Slice U8}
    (memory : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs)
    (base_run : reasm.Reassembly.base mem r i = ok base)
    (fits : UnitFits mem r i)
    (unit : reasm.Reassembly.unit mem r i = ok whole) {octet : Usize} (within : octet.val ≤ whole.length) :
    ∃ from_, reasm.Reassembly.position mem r i octet = ok from_ ∧ base.val + octet.val ≤ from_.val ∧
      from_.val + (whole.length - octet.val) ≤ base.val + 128 + r.data_max.val ∧
      from_.val + (whole.length - octet.val) ≤ bs.length ∧
      ∀ j < whole.length - octet.val, whole.val[octet.val + j]? = bs.val[from_.val + j]? := by
  unfold reasm.Reassembly.unit at unit
  obtain ⟨slots, slots_run, unit⟩ := Library.bind_ok_inv unit
  obtain ⟨own, own_run, unit⟩ := Library.bind_ok_inv unit
  obtain ⟨_, base_run', unit⟩ := Library.bind_ok_inv unit
  cases Library.ok_inj (base_run.symm.trans base_run')
  obtain ⟨i1, i1_run, unit⟩ := Library.bind_ok_inv unit
  obtain ⟨first, first_run, unit⟩ := Library.bind_ok_inv unit
  obtain ⟨size, size_run, unit⟩ := Library.bind_ok_inv unit
  obtain ⟨_, memory', unit⟩ := Library.bind_ok_inv unit
  cases Library.ok_inj (memory.symm.trans memory')
  obtain ⟨i2, i2_run, unit⟩ := Library.bind_ok_inv unit
  cases Library.ok_inj (i1_run.symm.trans i2_run)
  obtain ⟨last, last_run, unit⟩ := Library.bind_ok_inv unit
  obtain ⟨least, reach, total⟩ := fits slots own slots_run own_run
  have last_val := add_val last_run
  have short : size.val ≤ r.data_max.val := by
    by_cases known : own.total = reasm.UNKNOWN
    · rw [ite_eq_left known] at size_run
      rw [← Library.ok_inj size_run]; exact reach
    · rw [ite_eq_right known] at size_run
      rw [← Library.ok_inj size_run]; exact total.resolve_left known
  have at_ : i1.val = base.val + 128 := by
    have := add_val i1_run; rwa [show (reasm.HEAD : Usize).val = 128 by simp [reasm.HEAD]] at this
  have first_val : first.val = i1.val - own.head.val := by
    obtain ⟨z, run, value, _⟩ := ok_of_spec (UScalar.sub_spec (x := i1) (y := own.head) (by scalar_tac))
    rw [← Library.ok_inj (run.symm.trans first_run)]; exact value
  obtain ⟨ordered, whole_in⟩ : first.val ≤ last.val ∧ last.val ≤ bs.length := by
    rw [Slice.index_SliceIndexRangeUsizeSliceInst] at unit
    simp only [core.slice.index.SliceIndexRangeUsizeSlice.index, UScalar.le_equiv] at unit
    split at unit
    · assumption
    · exact absurd unit fail_not_ok
  obtain ⟨part, part_run, part_val, part_len⟩ := slice_range_index_ok bs first last ordered whole_in
  cases Library.ok_inj (unit.symm.trans part_run)
  obtain ⟨from_, run, value⟩ := usize_add_ok first octet (by have := bs.property; scalar_tac)
  refine ⟨from_, ?_, by omega, by omega, by omega, fun j below => ?_⟩
  · unfold reasm.Reassembly.position
    simp only [base_run, i1_run, slots_run, own_run, first_run, run, bind_ok]
  · rw [part_val, List.getElem?_slice first.val last.val _ bs.val ⟨by simpa [Slice.length] using whole_in, by omega⟩]
    congr 1; omega

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {s s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {r r1 r2 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {i to_ : Usize} {whole : Slice U8}
  {h : fictionet_proto_ip.ipv6.Packet} {at_f : Usize} {f : fictionet_proto_ip.ipv6.Fragment} {start from_ : Usize}
  {data : Slice U8} {now : U64}

/-- One that is not kept is dropped with its slot. -/
theorem v6_nested_dropped (kept : DataKept mem r r1) (freed : reasm.Reassembly.free mem r i = ok r1)
    (unit : reasm.Reassembly.unit mem r i = ok whole) (reads : GatherReads whole h at_f f start from_ data)
    (why : data.length = 0 ∨ 128 < at_f.val ∨ r.data_max.val < start.val + data.length)
    (cast : fictionet_interface_packets.LinkCast) :
    v6.nested mem { s with reasm := r } now i cast h at_f =
      v6.keep mem { s with reasm := r1 } now cast whole h at_f := by
  unfold v6.nested v6.keep
  simp only [unit, fragment_of_none reads why, fragment_of_none reads (room := r1.data_max)
    (by rw [kept.data_max]; exact why), bind_ok, freed]

/-- Its data, brought from its freed slot into the slot of its own datagram, is placed there. -/
theorem nested_placed (wf : ReasmWf mem r) (kept : DataKept mem r r2) (inside : i.val < r.count.val)
    (used : IpLayerMoves.SlotUsed mem r.slots i.val) (unit : reasm.Reassembly.unit mem r i = ok whole)
    (reads : GatherReads whole h at_f f start from_ data) (some_ : 0 < data.length)
    (room : start.val + data.length ≤ r.data_max.val) :
    ∃ pos, reasm.Reassembly.position mem r i from_ = ok pos ∧
      (to_.val < r.count.val → reasm.Reassembly.bring mem r2 to_ start pos (Slice.len data) =
        reasm.Reassembly.place mem r2 to_ start data .Refused) := by
  obtain ⟨ordered, within, value, size⟩ := reads.within
  obtain ⟨ss, bs, slices⟩ := wf.memSlices
  have ends_in : ∀ j < r.count.val, slotBlocksOff r.data_max.val j ≤ bs.length := fun j below =>
    (slotBlocksOff_le _ j).trans ((Nat.mul_le_mul_right _ below).trans (Nat.le_of_add_right_le slices.memory_fit))
  have most : bs.length ≤ Usize.max := bs.property
  have here := ends_in i.val inside
  obtain ⟨base, base_run, base_val⟩ := base_spec mem r i wf.dataMaxBound
    (by unfold slotBlocksOff slotBase at here; omega)
  have fits : UnitFits mem r i := fun slots own slots_run own_run => by
    cases Library.ok_inj (slices.slots_ref.symm.trans slots_run)
    have count := slices.count_le
    obtain ⟨own', run, own_val⟩ := ok_of_spec (Slice.index_usize_spec ss i (by omega))
    cases Library.ok_inj (own_run.symm.trans run)
    have slot := slices.slot_wf i.val inside
    have same : ss.val[i.val]'(by simp only [Slice.length] at count; omega) = own := by
      rw [own_val]
    rw [same] at slot
    have busy : own.phase ≠ .Free := by
      obtain ⟨_, ⟨_, read, get⟩, live⟩ := used
      cases Library.ok_inj (slices.slots_ref.symm.trans read)
      rw [List.getElem?_eq_getElem (by simp only [Slice.length] at count; omega), same] at get
      cases get; exact live
    exact ⟨slot.headBound busy, slot.reachBound, (slot.totalBound busy).imp id (·.2)⟩
  obtain ⟨pos, pos_run, low, high, _, held⟩ := unit_position slices.memory_ref base_run fits unit
    (octet := from_) (by omega)
  obtain ⟨bs2, memory2, size2, same2⟩ := kept.octets bs slices.memory_ref
  refine ⟨pos, pos_run, fun to_in => ?_⟩
  have there := ends_in to_.val to_in
  exact bring_eq_place wf.laws.2 r2 to_ start pos data bs2 memory2 some_
    (by rw [kept.data_max]; exact wf.dataMaxBound) (by unfold slotBlocksOff at here; omega)
    (by rw [kept.data_max]; unfold slotBlocksOff at there; omega) fun j below => by
    rw [same2 i.val (pos.val + j) (by omega) (by unfold slotBlocksOff; omega), ← held j (by omega), value,
      List.getElem?_slice from_.val h.end.val j whole.val ⟨by simpa [Slice.length] using within, by omega⟩]

/-- One that finds no place is dropped after the expiry. -/
theorem v6_nested_unplaced (freed : reasm.Reassembly.free mem r i = ok r1)
    (unit : reasm.Reassembly.unit mem r i = ok whole) (reads : GatherReads whole h at_f f start from_ data)
    (some_ : 0 < data.length) (near : at_f.val ≤ 128) (room : start.val + data.length ≤ r.data_max.val)
    (expired : Ip.expire_key mem { s with reasm := r1 } (gatherKey h f) now = ok s1)
    (unplaced : Ip.unplaced mem s1 (gatherKey h f) = ok true)
    (at_ : ∃ pos, reasm.Reassembly.position mem r i from_ = ok pos)
    (cast : fictionet_interface_packets.LinkCast) :
    v6.nested mem { s with reasm := r } now i cast h at_f = ok (none, s1) := by
  obtain ⟨head, heads⟩ := reads.head
  obtain ⟨pos, at_⟩ := at_
  have from_val : from_.val = at_f.val + 8 := add_val reads.data_at
  obtain ⟨old, back, array_run, copied, again⟩ := head_copied (part := head) (last := from_)
    (congrArg UScalar.val heads.size) (by omega)
  unfold v6.nested
  simp only [unit, fragment_of_some reads some_ near room, bind_ok, Std.uncurry_apply_pair, reads.data_at, array_run,
    heads.run, copied, at_, freed, expired, unplaced, ↓reduceIte]

/-- What `v6.nested` does with any other, once the expiry before it and `slot_for` have run. -/
theorem v6_nested_run (freed : reasm.Reassembly.free mem r i = ok r1)
    (unit : reasm.Reassembly.unit mem r i = ok whole) (reads : GatherReads whole h at_f f start from_ data)
    (some_ : 0 < data.length) (near : at_f.val ≤ 128) (room : start.val + data.length ≤ r.data_max.val)
    (expired : Ip.expire_key mem { s with reasm := r1 } (gatherKey h f) now = ok s1)
    (placed : Ip.unplaced mem s1 (gatherKey h f) = ok false)
    (found : v4.slot_for mem s1.reasm (gatherKey h f) now v6.REASSEMBLY_MS = ok (to_, r2)) {pos : Usize}
    (at_ : reasm.Reassembly.position mem r i from_ = ok pos) {head : Slice U8}
    (heads : HeadReads whole h at_f from_ data head) (cast : fictionet_interface_packets.LinkCast) :
    v6.nested mem { s with reasm := r } now i cast h at_f =
      if to_ = r2.count then ok (none, { s1 with reasm := r2 }) else (do
        let (placed, r3) ← reasm.Reassembly.bring mem r2 to_ start pos (Slice.len data)
        let (b, r4) ← v6.join mem r3 to_ placed f h cast head
        if b then ok (some to_, { s1 with reasm := r4 }) else ok (none, { s1 with reasm := r4 })) := by
  have rest : h.end - from_ = ok (Slice.len data) := heads.size ▸ heads.len
  have from_val : from_.val = at_f.val + 8 := add_val reads.data_at
  obtain ⟨old, back, array_run, copied, again⟩ := head_copied (part := head) (last := from_)
    (congrArg UScalar.val heads.size) (by omega)
  unfold v6.nested
  simp only [unit, fragment_of_some reads some_ near room, bind_ok, Std.uncurry_apply_pair, reads.data_at, array_run,
    heads.run, copied, at_, freed, expired, placed, found, Bool.false_eq_true, ↓reduceIte, lift, reads.start, rest, again]

/-- Any other is kept as the same fragment is that comes whole, with its slot freed. -/
theorem v6_nested_kept (laws : MemLaws mem) (wf : ReasmWf mem r) (wf1 : ReasmWf mem r1) (kept : DataKept mem r r1)
    (inside : i.val < r.count.val) (used : IpLayerMoves.SlotUsed mem r.slots i.val)
    (freed : reasm.Reassembly.free mem r i = ok r1) (unit : reasm.Reassembly.unit mem r i = ok whole)
    (reads : GatherReads whole h at_f f start from_ data) (some_ : 0 < data.length) (near : at_f.val ≤ 128)
    (room : start.val + data.length ≤ r.data_max.val) (clock : s.host.now = now)
    (expired : Ip.expire_key mem { s with reasm := r1 } (gatherKey h f) now = ok s1)
    (placed : Ip.unplaced mem s1 (gatherKey h f) = ok false)
    (found : v4.slot_for mem s1.reasm (gatherKey h f) now v6.REASSEMBLY_MS = ok (to_, r2))
    (cast : fictionet_interface_packets.LinkCast) :
    v6.nested mem { s with reasm := r } now i cast h at_f =
      v6.keep mem { s with reasm := r1 } now cast whole h at_f := by
  obtain ⟨head, heads⟩ := reads.head
  have at_now : s1.host.now = now := by
    have moves := (IpLayerMoves.ip_expire_key_moves laws expired).host
    have low := moves.clock
    have high := moves.late
    dsimp only at low high
    rw [clock] at low high
    exact UScalar.eq_of_val_eq (by omega)
  have same_host : ({ s1.host with now := now } : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) = s1.host := by
    rw [← at_now]
  obtain ⟨wf_s1, kept1⟩ := expire_key_kept wf1 expired
  have kept2 := slot_for_kept wf_s1 found
  have all : DataKept mem r r2 := (kept.trans kept1).trans kept2
  have within : to_.val ≤ s1.reasm.count.val := by
    have found : v4.slot_for mem s1.reasm (gatherKey h f) now
        (IpLayerMoves.slotTimeout 0#u64 (gatherKey h f).version) = ok (to_, r2) := by
      simpa only [IpLayerMoves.slotTimeout, v6.REASSEMBLY_MS] using found
    exact (IpLayerMoves.v4_slot_for_slots laws found).within
  obtain ⟨pos, at_, brought⟩ := nested_placed wf all inside used unit reads some_ room (to_ := to_)
  rw [v6_keep_run (cast := cast) (s := { s with reasm := r1 }) reads some_ near
      (by dsimp only; rw [kept.data_max]; exact room) (by dsimp only; rw [clock]; exact ite_self _) expired placed found heads,
    same_host, v6_nested_run freed unit reads some_ near room expired placed found at_ heads]
  by_cases full : to_ = r2.count
  · rw [ite_eq_left full, ite_eq_left full]
  have apart : to_.val ≠ r2.count.val := fun same => full (UScalar.eq_of_val_eq same)
  rw [kept2.count] at apart
  rw [ite_eq_right full, ite_eq_right full, brought (by rw [← (kept.trans kept1).count]; omega)]

/-- A packet put together that is a fragment itself is kept from its freed slot as the same fragment is that comes
whole. -/
theorem v6_nested_of_keep (laws : MemLaws mem) (wf : ReasmWf mem r) (inside : i.val < r.count.val)
    (used : IpLayerMoves.SlotUsed mem r.slots i.val) (free_ : r.holding.val ≠ i.val) (freed : reasm.Reassembly.free mem r i = ok r1)
    (unit : reasm.Reassembly.unit mem r i = ok whole) (reads : GatherReads whole h at_f f start from_ data)
    (clock : s.host.now = now) (cast : fictionet_interface_packets.LinkCast) {out}
    (ran : v6.keep mem { s with reasm := r1 } now cast whole h at_f = ok out) :
    v6.nested mem { s with reasm := r } now i cast h at_f = ok out := by
  obtain ⟨wf1, kept⟩ := reasm_free_kept wf inside free_ freed
  by_cases why : data.length = 0 ∨ 128 < at_f.val ∨ r.data_max.val < start.val + data.length
  · exact (v6_nested_dropped kept freed unit reads why cast).trans ran
  · have some_ : 0 < data.length := by omega
    have near : at_f.val ≤ 128 := by omega
    have room : start.val + data.length ≤ r.data_max.val := by omega
    have steps := ran
    unfold v6.keep at steps
    dsimp only at steps
    rw [fragment_of_some reads some_ near (by rw [kept.data_max]; exact room), bind_ok] at steps
    simp only [Std.uncurry_apply_pair, clock, ite_self, bind_ok] at steps
    obtain ⟨s1, expired, steps⟩ := Library.bind_ok_inv steps
    obtain ⟨none_, asked, steps⟩ := Library.bind_ok_inv steps
    cases none_ with
    | true =>
      rw [v6_keep_unplaced reads some_ near (by dsimp only; rw [kept.data_max]; exact room)
        (by dsimp only; rw [clock]; exact ite_self _) expired asked] at ran
      exact (v6_nested_unplaced freed unit reads some_ near room expired asked
        ((nested_placed wf (to_ := i) (.refl _) inside used unit reads some_ room).imp fun _ => And.left) cast).trans ran
    | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at steps
    obtain ⟨⟨to_, r2⟩, found, _⟩ := Library.bind_ok_inv steps
    exact (v6_nested_kept laws wf wf1 kept inside used freed unit reads some_ near room clock expired asked found cast).trans ran

end IpLayerV6
