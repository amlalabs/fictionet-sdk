import StackProofs.Top.Glue.PollNativeIpAdmissionGather6
import StackProofs.Top.Glue.PollNativeReassembledV6Destination
import IpLayer.Lemmas.V6.Arrive.V6GatherCarriedEntry

/-! What a gathering slot keeps of an IPv6 datagram's first fragment, through the placing of one more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {r after : StackReasm R MB} {slot : Usize} {destination : U128} {n : Nat}

/-- The headers that slot `i` keeps, when it keeps any, are those of an IPv6 packet to `destination`. -/
def HeadNamed6 (octets : Slice U8) (dataMax i : Nat) (found : reasm.Slot) (destination : U128) : Prop :=
  found.head.val ≠ 0 → 40 ≤ found.head.val ∧ found.head.val ≤ 128 ∧ (found.field.val = 6 ∨ 40 ≤ found.field.val) ∧
    destination6 (wire (slotHeadBytes octets dataMax i found.head.val)) = natBytes 16 destination.val

/-- `slot` gathers, `n` octets of data reach into it, and the headers it keeps go to `destination`. -/
def SlotNamed6 (r : StackReasm R MB) (slot : Usize) (destination : U128) (n : Nat) : Prop :=
  ReasmWf (ipMem R MB) r ∧ slot.val < r.count.val ∧ ∃ slots octets,
    (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok slots ∧
    (ipMem R MB).coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok octets ∧
    ∃ here : slot.val < slots.val.length, (slots.val[slot.val]'here).phase = .Gathering ∧
      n ≤ (slots.val[slot.val]'here).reach.val ∧
      HeadNamed6 octets r.data_max.val slot.val (slots.val[slot.val]'here) destination

/-- The kept headers read the octets in front of the slot's data, and no others. -/
theorem slotHeadBytes_same {octets later : Slice U8} {dataMax i head : Nat} (short : head ≤ 128)
    (same : ∀ p, slotBase dataMax i ≤ p → p < slotBase dataMax i + 128 → later.val[p]? = octets.val[p]?) :
    slotHeadBytes later dataMax i head = slotHeadBytes octets dataMax i head := by
  unfold slotHeadBytes List.slice
  apply List.ext_getElem?
  intro k
  simp only [List.getElem?_take, List.getElem?_drop]
  split
  · by_cases low : slotBase dataMax i ≤ slotBase dataMax i + 128 - head + k
    · exact same _ low (by omega)
    · omega
  · rfl

theorem gathers_of_ref {slots : Slice reasm.Slot}
    (ref : (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok slots)
    (here : slot.val < slots.val.length) (gathers : (slots.val[slot.val]'here).phase = .Gathering) :
    ∀ other, (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok other →
      ∀ h : slot.val < other.val.length, (other.val[slot.val]'h).phase = .Gathering := by
  intro other again h; cases Library.ok_inj (ref.symm.trans again); exact gathers

/-- One more fragment is placed, and its end agrees. -/
theorem SlotNamed6.placed (named : SlotNamed6 r slot destination 0) {start stop : Usize} {data : Slice U8}
    (some : 0 < data.length) (fits : start.val + data.length ≤ r.data_max.val)
    (stopping : start + Slice.len data = ok stop) {put : StackReasm R MB}
    (placing : reasm.Reassembly.place (ipMem R MB) r slot start data .Refused = ok (.In, put)) {more : Bool}
    (ending : reasm.Reassembly.ends (ipMem R MB) put slot stop more = ok (true, after)) :
    SlotNamed6 after slot destination data.length ∧ after.data_max = r.data_max := by
  obtain ⟨wf, inside, slots, octets, slotsRef, octetsRef, here, gathers, _, head⟩ := named
  have stopVal : stop.val = start.val + data.length := by
    have most := wf.dataMaxBound
    have big := IpLayerReassemble.usize_max_ge
    obtain ⟨_, run, value⟩ := usize_add_ok start (Slice.len data) (by change start.val + data.length ≤ _; omega)
    cases Library.ok_inj (run.symm.trans stopping)
    exact value
  obtain ⟨_, laid, post⟩ := reasm_place_exc_spec (ipMem R MB) r slot start data .Refused wf inside fits
    (gathers_of_ref slotsRef here gathers)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (post.ok_eq.symm.trans placing))
  obtain ⟨slots1, octets1, slices1⟩ := post.wf.memSlices
  obtain ⟨_, _, inn⟩ := post.on_data some slots octets slots1 octets1 slotsRef octetsRef slices1.slots_ref slices1.memory_ref
  obtain ⟨len1, _, set1, headSame, _⟩ := inn rfl
  obtain ⟨reach, reachVal, set1⟩ := set1 here
  have here1 : slot.val < slots1.val.length := by rw [set1, List.length_set]; exact here
  have slot1 : slots1.val[slot.val]'here1 = { slots.val[slot.val]'here with reach := reach } := by
    simp only [set1, List.getElem_set_self]
  have inside1 : slot.val < laid.count.val := by rw [post.count_eq]; exact inside
  by_cases room : (slots.val[slot.val]'here).total = reasm.UNKNOWN ∨ stop.val ≤ (slots.val[slot.val]'here).total.val
  swap
  · obtain ⟨_, bad⟩ := reasm_ends_bad_spec (ipMem R MB) laid slot stop more post.wf inside1 (by
      intro other again h
      cases Library.ok_inj (slices1.slots_ref.symm.trans again)
      rw [slot1]
      exact ⟨fun same => room (.inl same), by
        change (slots.val[slot.val]'here).total.val < _
        by_contra no; exact room (.inr (by omega))⟩)
    cases (Prod.mk.inj (Library.ok_inj (bad.ok_eq.symm.trans ending))).1
  obtain ⟨old, octets0, slices0⟩ := wf.memSlices
  cases Library.ok_inj (slotsRef.symm.trans slices0.slots_ref)
  cases Library.ok_inj (octetsRef.symm.trans slices0.memory_ref)
  have wf1 : ReasmWf (ipMem R MB) laid := post.wf.toWf (by
    intro other again h
    cases Library.ok_inj (slices1.slots_ref.symm.trans again)
    rw [post.data_max_eq, slot1]
    exact slotTotalOk_reach (slices0.slot_wf slot.val inside).totalBound (by rw [reachVal, stopVal]) room)
  have gathers1 : (slots1.val[slot.val]'here1).phase = .Gathering := by rw [slot1]; exact gathers
  obtain ⟨_, _, ends⟩ := reasm_ends_spec (ipMem R MB) laid slot stop more wf1 inside1
    (by rw [post.data_max_eq, stopVal]; exact fits) (gathers_of_ref slices1.slots_ref here1 gathers1)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (ends.ok_eq.symm.trans ending))
  obtain ⟨slots2, octets2, slices2⟩ := ends.wf.memSlices
  have octets2Eq : octets2 = octets1 :=
    Library.ok_inj (slices2.memory_ref.symm.trans (by rw [ends.memory_eq]; exact slices1.memory_ref))
  subst octets2Eq
  obtain ⟨_, set2⟩ := ends.slots_after slots1 slots2 slices1.slots_ref slices2.slots_ref
  have total : ∃ total, slots2.val = slots1.val.set slot.val { slots1.val[slot.val]'here1 with total := total } := by
    obtain ⟨going, last⟩ := set2 here1
    cases more with
    | true => exact ⟨(slots1.val[slot.val]'here1).total, by rw [(going rfl).2, List.set_getElem_self]⟩
    | false => exact ⟨stop, ((last rfl).2.2 rfl).1⟩
  obtain ⟨total, set2⟩ := total
  have here2 : slot.val < slots2.val.length := by rw [set2, List.length_set]; exact here1
  have slot2 : slots2.val[slot.val]'here2 = { slots.val[slot.val]'here with reach := reach, total := total } := by
    simp only [set2, List.getElem_set_self, slot1]
  refine ⟨⟨ends.wf, by rw [ends.count_eq]; exact inside1, slots2, octets2, slices2.slots_ref, slices2.memory_ref, here2,
    by rw [slot2]; exact gathers, by rw [slot2]; change _ ≤ reach.val; omega, ?_⟩, ends.data_max_eq.trans post.data_max_eq⟩
  rw [slot2, ends.data_max_eq, post.data_max_eq]
  intro kept
  obtain ⟨long, short, field, named⟩ := head kept
  exact ⟨long, short, field, by
    change destination6 (wire (slotHeadBytes octets2 _ _ (slots.val[slot.val]'here).head.val)) = _
    rw [slotHeadBytes_same short headSame]; exact named⟩

/-- The fragment's ECN code is marked. -/
theorem SlotNamed6.marked (named : SlotNamed6 r slot destination n) {code : U8} {kept : Bool}
    (marking : reasm.Reassembly.mark_ecn (ipMem R MB) r slot code = ok (kept, after)) :
    SlotNamed6 after slot destination n := by
  obtain ⟨wf, inside, slots, octets, slotsRef, octetsRef, here, gathers, reaches, head⟩ := named
  obtain ⟨_, _, post⟩ := reasm_mark_ecn_spec (ipMem R MB) r slot code wf inside
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (post.ok_eq.symm.trans marking))
  obtain ⟨slots1, octets1, slices1⟩ := post.wf.memSlices
  have octetsEq : octets1 = octets :=
    Library.ok_inj (slices1.memory_ref.symm.trans (by rw [post.memory_eq]; exact octetsRef))
  subst octetsEq
  obtain ⟨_, set1⟩ := post.slots_after slots slots1 slotsRef slices1.slots_ref
  obtain ⟨ecn, _, set1, _⟩ := set1 here
  have here1 : slot.val < slots1.val.length := by rw [set1, List.length_set]; exact here
  have slot1 : slots1.val[slot.val]'here1 = { slots.val[slot.val]'here with ecn := ecn } := by
    simp only [set1, List.getElem_set_self]
  exact ⟨post.wf, by rw [post.count_eq]; exact inside, slots1, octets1, slices1.slots_ref, slices1.memory_ref, here1,
    by rw [slot1]; exact gathers, by rw [slot1]; exact reaches, by rw [slot1, post.data_max_eq]; exact head⟩

#print axioms SlotNamed6.placed
#print axioms SlotNamed6.marked

end StackGlue.Poll
