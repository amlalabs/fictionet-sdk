import IpLayer.Lemmas.Reassemble.ReasmFreeWfExc
import IpLayer.Lemmas.Reassemble.ReasmUnitMut
import IpLayer.Lemmas.V6.Arrive.Keeps6
import IpLayer.Lemmas.V6.Reasm.Rejoined6
import IpLayer.Lemmas.V6.Reasm.Turns6
import IpLayer.Lemmas.V6.Reasm.V6RejoinStatic

/-! # The packet a finished IPv6 slot makes

`Table6.made`: what `v6.reassembled` writes over a slot whose datagram is whole is the packet of RFC 8200 4.5
(`Packet6`), or that packet would be too long. The slot can then be freed or held (`Made6`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- `made` is over slot `i` of the table `r1`, that is `r` elsewhere, and the slot can be freed or held. Then the
table has the reassemblies `others`. -/
structure Made6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (tables : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (i : Usize) (k : Key) (others : List (Key × Reassembly))
    (slot : reasm.Slot) (fits : Bool) (made : Slice U8) (r1 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop
    extends Rejoined6 mem r i slot fits made r1 where
  wf : ReasmWf mem r1
  count : r1.count = r.count
  data_max : r1.data_max = r.data_max
  holding : r1.holding = r.holding
  inside : i.val < r1.count.val
  used : IpLayerMoves.SlotUsed mem r1.slots i.val
  not_held : r1.holding.val ≠ i.val
  frees : ∃ free, FreeOtherPost mem tables r1 others i free
  holds : ∃ kept, HoldPost mem tables r1 others i k kept ∧ reasm.Reassembly.unit mem kept i = ok made ∧
    ∀ slots, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref kept.slots = ok slots →
      ∃ within : i.val < slots.val.length, (slots.val[i.val]'within).key.version = .V6 ∧
        (slots.val[i.val]'within).cast = slot.cast

/-- The packet `made` that the reassembly `entry` of `k` makes, `cast` as its first fragment came. -/
structure Packet6 (k : Key) (entry : Reassembly) (cast : fictionet_interface_packets.LinkCast) (made : Slice U8) :
    Prop where
  completes : Completes6 k entry (wire made.val) (cast != .Unicast)
  long : 40 ≤ made.length
  short : made.length ≤ 65575
  limit : limit6 (wire made.val) = made.length
  version : v6Version (wire made.val) = 6
  source : multicast6 (source6 (wire made.val)) = false ∧ loopback6 (source6 (wire made.val)) = false
  destination : ∀ source destination ident, k = .v6 source destination ident →
    destination6 (wire made.val) = destination

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {tables : HostConfig}
  {r r1 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {i : Usize} {k : Key} {entry : Reassembly}
  {entries : List (Key × Reassembly)} {slots : Slice reasm.Slot} {octets octets1 : Slice U8}

/-- A packet whose Payload Length counts all its octets after the fixed header ends where they end. -/
private theorem limit6_whole {p : List UInt8} (long : 40 ≤ p.length) (payload : v6PayloadLength p = p.length - 40) :
    limit6 p = p.length := by
  unfold limit6 payloadLength6 v6PacketPayloadLength
  split
  · rw [show v6ValidJumboField p = none by
      unfold v6ValidJumboField v6JumboField
      rw [v6_if_f (fun read => by have := read.2; omega)]; rfl]
    simp only [Option.map_none, Option.getD_none]; omega
  · omega

/-- The other slots match the other reassemblies, whatever is written over slot `i`. -/
private theorem others_match (inv : ReasmInv mem tables r entries)
    (slices : ReasmSlices mem r slots octets) (inside : i.val < r.count.val) (within : i.val < slots.val.length)
    (active : (slots.val[i.val]'within).phase.isActive = true)
    (mine : SlotMatches tables r.data_max.val octets i.val (slots.val[i.val]'within) k entry)
    (kept : UnitMemoryKept mem r r1 i octets octets1) :
    let others := entries.filter fun e => decide (e.1 ≠ k)
    (∀ j, j < r.count.val → ∀ (at_ : j < slots.val.length), j ≠ i.val → (slots.val[j]'at_).phase.isActive = true →
      ∃ q, (keyOf (slots.val[j]'at_).key, q) ∈ others ∧
        SlotMatches tables r.data_max.val octets1 j (slots.val[j]'at_) (keyOf (slots.val[j]'at_).key) q) ∧
    ∀ k0 q, (k0, q) ∈ others → ∃ j, j < r.count.val ∧ ∃ at_ : j < slots.val.length, j ≠ i.val ∧
      (slots.val[j]'at_).phase.isActive = true ∧
      SlotMatches tables r.data_max.val octets1 j (slots.val[j]'at_) k0 q := by
  obtain ⟨-, match_, slot_of⟩ := inv.matchSlices slots octets slices.slots_ref slices.memory_ref
  have moved : ∀ {j k0 q} (_ : j < r.count.val) (at_ : j < slots.val.length), j ≠ i.val →
      SlotMatches tables r.data_max.val octets j (slots.val[j]'at_) k0 q →
      SlotMatches tables r.data_max.val octets1 j (slots.val[j]'at_) k0 q := fun below _ apart matches_ =>
    slotMatches_of_mem_eq inv.wf.dataMaxAligned
      ((Nat.mul_le_mul_right _ below).trans (Nat.le_of_add_right_le slices.memory_fit)) kept.len_eq (kept.others_same _ apart)
          matches_
  refine ⟨fun j below at_ apart live => ?_, fun k0 q member => ?_⟩
  · obtain ⟨q, member, matches_⟩ := match_ j below at_ live
    have hkne : keyOf (slots.val[j]'at_).key ≠ k := fun key =>
      absurd (keyOf_inj matches_.keyCanon mine.keyCanon (key.trans mine.keyEq))
        (slices.keys_distinct j i.val below inside apart live active)
    exact ⟨q, List.mem_filter.mpr ⟨member, decide_eq_true hkne⟩, moved below at_ apart matches_⟩
  · obtain ⟨member, hne⟩ := List.mem_filter.mp member
    obtain ⟨j, below, at_, live, matches_⟩ := slot_of k0 q member
    have apart : j ≠ i.val := by
      rintro rfl
      exact (of_decide_eq_true hne) (matches_.keyEq.trans mine.keyEq.symm)
    exact ⟨j, below, at_, apart, live, moved below at_ apart matches_⟩

/-- A slot with any octets written over its packet can be freed or held. -/
private theorem Rejoined6.made {slot : reasm.Slot} {fits : Bool} {made : Slice U8}
    (at_ : Rejoined6 mem r i slot fits made r1) (table : Table6 mem tables r entries)
    (slices : ReasmSlices mem r slots octets) (inside : i.val < r.count.val) (within : i.val < slots.val.length)
    (read : slots.val[i.val]'within = slot) (gathering : slot.phase = .Gathering) (six : slot.key.version = .V6)
    (mine : SlotMatches tables r.data_max.val octets i.val slot k entry)
    (written : UnitWrittenBack mem r i octets made r1) :
    Made6 mem tables r i k (entries.filter fun e => decide (e.1 ≠ k)) slot fits made r1 := by
  subst read
  let others := entries.filter fun e => decide (e.1 ≠ k)
  obtain ⟨octets1, kept⟩ := written.memory
  have active : (slots.val[i.val]'within).phase.isActive = true := by rw [gathering]; rfl
  obtain ⟨match_, slot_of⟩ := others_match table.inv slices inside within active mine kept
  have pairwise := pairwise_filter table.inv.pairwise k
  have slots_ : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok slots := by
    rw [written.slots_eq]; exact slices.slots_ref
  have not_held : r1.holding.val ≠ i.val := by rw [written.holding_eq, table.none_held]; omega
  have inside1 : i.val < r1.count.val := by rw [written.count_eq]; exact inside
  obtain ⟨slots', octets', slices1⟩ := written.wf.memSlices
  obtain rfl := Library.ok_inj (slots_.symm.trans slices1.slots_ref)
  obtain rfl := Library.ok_inj (kept.memory_ref.symm.trans slices1.memory_ref)
  have turn_others : TurnsOrdered r1.count.val slots others := by
    rw [written.count_eq]
    exact (table.inv.turnOrder slots slices.slots_ref).of_filter _
  rw [← written.count_eq, ← written.data_max_eq] at match_ slot_of
  obtain ⟨table', holds⟩ := reasm_hold_other_spec mem tables r1 others i k written.wf inside1 not_held
    (fun q member => (of_decide_eq_true (List.mem_filter.mp member).2) rfl)
    pairwise (fun slots2 read2 => by obtain rfl := Library.ok_inj (slots_.symm.trans read2); exact turn_others)
    fun slots2 octets2 read2 octets2_ => by
      obtain rfl := Library.ok_inj (slots_.symm.trans read2)
      obtain rfl := Library.ok_inj (kept.memory_ref.symm.trans octets2_)
      exact ⟨fun _ => ⟨by rw [gathering]; nofun, mine.keyEq.symm⟩, match_, slot_of⟩
  exact { at_ with
    wf := written.wf, count := written.count_eq, data_max := written.data_max_eq, holding := written.holding_eq
    inside := inside1, not_held
    used := ⟨_, ⟨slots, slots_, List.getElem?_eq_getElem within⟩, by rw [gathering]; nofun⟩
    frees := reasm_free_other_spec mem tables r1 others i written.wf.laws written.wf.dataMaxBound
      written.wf.dataMaxAligned
      written.wf.holdingBound inside1 not_held pairwise
      ⟨slots, octets1, slots_, kept.memory_ref, slices1.count_le, slices1.memory_fit, slices1.slot_wf,
        fun j below _ => slices1.held_iff j below, slices1.keys_distinct, slices1.turns_valid, match_, slot_of,
        turn_others⟩
    holds := by
      refine ⟨table', holds, ?_, fun slots2 read2 => ?_⟩
      · have held := holds.held_eq.trans at_.unit
        have open_ : ¬ i ≥ table'.count := by rw [holds.count_eq]; scalar_tac
        unfold reasm.Reassembly.held at held
        simpa only [holds.held_inv.holdingEq, open_, ↓reduceIte] using held
      · obtain ⟨slots3, _, slices3⟩ := holds.held_inv.wf.memSlices
        obtain rfl := Library.ok_inj (read2.symm.trans slices3.slots_ref)
        have within2 : i.val < slots2.val.length := Nat.lt_of_lt_of_le holds.held_inv.heldLt slices3.count_le
        obtain ⟨key, cast⟩ := holds.slot_kept slots slots2 slots_ read2 within within2
        exact ⟨within2, by rw [key]; exact six, cast⟩ }

/-- **The slot of a whole datagram makes its packet**, or the packet would be too long. -/
theorem Table6.made (table : Table6 mem tables r entries) (stored_mem : (k, entry) ∈ entries)
    (finished : Finished6 mem tables r i k entry slots octets) :
    (∃ source destination ident, k = .v6 source destination ident) ∧ ∃ slot made r1,
      (Made6 mem tables r i k (entries.filter fun e => decide (e.1 ≠ k)) slot false made r1 ∧
        ∃ n z, Finished entry n z ∧ 65535 < z.header.length - 40 + n) ∨
      (Made6 mem tables r i k (entries.filter fun e => decide (e.1 ≠ k)) slot true made r1 ∧
        Packet6 k entry slot.cast made) := by
  obtain ⟨slices, inside, within, gathering, version, mine, known, z, whole, bytes⟩ := finished
  have six : ∃ source destination ident, k = .v6 source destination ident :=
    ⟨_, _, _, mine.keyEq.trans (by unfold keyOf; rw [version])⟩
  refine ⟨six, ?_⟩
  set slot := slots.val[i.val]'within with slot_
  have wf := table.inv.wf
  have busy : slot.phase ≠ .Free := by rw [gathering]; nofun
  have slotWf : SlotWf r.data_max.val octets i.val slot := slices.slot_wf i.val inside
  obtain ⟨reached, room⟩ := (slotWf.totalBound busy).resolve_left known
  have gathered := mine.gathering gathering
  obtain ⟨-, head, group, kept⟩ := gathered.zero_kept z whole.2.2
  rw [version] at kept
  obtain ⟨-, -, field, headed, -, ecn, -⟩ := kept
  obtain ⟨zeros, -, keyed⟩ := table.stored k entry stored_mem six
  have stored := zeros z whole.2.2
  obtain ⟨_, slot_run⟩ := reasm_slot_spec mem r i wf inside slots slices.slots_ref
  obtain ⟨_, unit, back, opened⟩ := reasm_unit_mut_spec mem r i wf inside (fun slots' read _ => by
    obtain rfl := Library.ok_inj (slices.slots_ref.symm.trans read); exact busy) slots octets slices.slots_ref
      slices.memory_ref
  have length := opened.len_eq
  have value := opened.val_eq
  rw [← slot_] at length value
  simp only [known, ↓reduceIte] at length value
  -- The unit is the headers kept and the data.
  have aligned : ceilDiv8 r.data_max.val = r.data_max.val / 8 := by unfold ceilDiv8; have := wf.dataMaxAligned; omega
  have fits : slotBase r.data_max.val i.val + 128 + slot.total.val ≤ octets.val.length := by
    have := (Nat.mul_le_mul_right (slotBytesNat r.data_max.val) inside).trans (Nat.le_of_add_right_le slices.memory_fit)
    unfold slotBase slotBytesNat at *
    rw [Nat.succ_mul, aligned] at this
    rw [aligned]
    simp only [Slice.length] at this
    omega
  have parts : wire unit.val = wire (slotHeadBytes octets r.data_max.val i.val slot.head.val) ++
      wire (slotDataBytes octets r.data_max.val i.val slot.total.val) := by
    rw [value, slotUnitBytes_eq_append octets _ _ _ _ head fits, wire_append]
  have size : z.header.length = slot.head.val := by
    have same := congrArg List.length headed
    rw [List.length_set] at same
    have data : (wire (slotDataBytes octets r.data_max.val i.val slot.total.val)).length = slot.total.val := by
      rw [wire_length]; unfold slotDataBytes; rw [List.slice_length]; omega
    have := congrArg List.length parts
    rw [List.length_append, wire_length, data] at this
    simp only [Slice.length] at length
    omega
  have long : 40 ≤ unit.length := by have := stored.head40; omega
  -- The codepoint of the packet is that of RFC 3168 5.3.
  obtain ⟨seen, seen_run, seen_, -⟩ := ok_of_spec (Ipv6Write.ipv6_ecn_read unit (by omega))
  have first : seen.val % 4 ∈ entry.fragments.map Fragment.ecn := by
    have same : byteAt (wire unit.val) 1 = byteAt z.header 1 := by
      have := stored.head40
      have := congrArg List.length headed
      rw [List.length_set] at this
      rw [parts, ← headed]
      unfold byteAt
      rw [List.getElem?_append_left (by omega), List.getElem?_set_ne
        (by rw [field]; rcases stored.fieldPos with six | ⟨_, _⟩ <;> omega)]
    rw [seen_]
    unfold ecnField
    rw [show List.map (fun x : U8 => ({ toBitVec := x.bv } : UInt8)) unit.val = wire unit.val from rfl, same]
    simpa using ecn
  obtain ⟨code, code_run, code_⟩ := ecn_rfc _ slot.ecn seen gathered.ecn_eq first (by
    rintro ⟨plain, congested⟩
    refine (mark_ecn_bit_iff slot.ecn.val).mp gathered.ecn_no_mix ?_
    rw [gathered.ecn_eq, testBit_fold, testBit_fold]
    simp [plain, congested])
  by_cases small : unit.length - 40 ≤ 65535
  · obtain ⟨made, joined⟩ := ipv6_rejoin_eq_rebuildEcn6_static unit slot.field slot.next code _ _ z parts headed field
      stored.head40 stored.fieldPos code_.1 small
    have written := opened.write_back made joined.length
    have join : Rejoined6 mem r i slot true made (back made) :=
      ⟨⟨unit, back, seen, code, slot_run, opened.ok_eq, seen_run, code_run, joined.rejoin_ok, rfl⟩, written.unit_eq⟩
    refine ⟨slot, made, _, .inr ⟨join.made table slices inside within rfl gathering version mine written, ?_⟩⟩
    have same := joined.length
    have size_ : (wire made.val).length = made.length := wire_length _
    exact {
      completes := ⟨_, z, _, code.val, six,
        (mine.phaseMatch.resolve_right fun no => by rw [gathering] at no; cases no.1).2, fun ⟨z', zero, over⟩ => by
          rw [whole.2.2, Option.some.injEq] at zero; subst zero
          have := gathered.reach_eq; have := stored.head40; omega,
        whole, bytes, code_, joined.wire_eq, by rw [group]; cases slot.cast <;> simp [linkOf, bne]⟩
      long := by omega
      short := by omega
      limit := (limit6_whole (by omega) (by rw [joined.payload_length, size_])).trans size_
      version := by
        rw [joined.wire_eq]
        unfold rebuildEcn6 rebuild v6Version byteAt
        rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
          List.getElem?_append_left (by have := stored.head40; omega)]
        exact stored.headerV6
      source := by rw [joined.source]; exact stored.headerSource
      destination := fun source destination ident key => by
        rw [joined.destination]; exact keyed z whole.2.2 source destination ident key }
  · obtain ⟨⟨fits, made⟩, run, iff_, kept_, -⟩ := ok_of_spec (Ipv6Write.ipv6_rejoin unit slot.field slot.next code)
    obtain rfl : fits = false := Bool.eq_false_iff.mpr fun yes => small (iff_.mp yes).2.1
    obtain rfl : made = unit := kept_ rfl
    have written := opened.write_back made rfl
    have join : Rejoined6 mem r i slot false made (back made) :=
      ⟨⟨made, back, seen, code, slot_run, opened.ok_eq, seen_run, code_run, run, rfl⟩, written.unit_eq⟩
    exact ⟨slot, made, _, .inl ⟨join.made table slices inside within rfl gathering version mine written, _, z,
      whole, by omega⟩⟩

end IpLayerV6
