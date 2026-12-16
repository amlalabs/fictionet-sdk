import StackProofs.Top.Glue.PollNativeIpAdmissionCompletedSlot
import IpLayer.Inv.Reasm.Builders
import IpLayer.Inv.IpInv.FrameTactic

/-! The headers of a first fragment are kept, and the whole datagram read back: both name the fragment's destination. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {r after : StackReasm R MB} {slot : Usize} {destination : U128}

/-- A first fragment leaves its headers in the slot, unless the slot has some. -/
theorem SlotNamed6.kept {data : Slice U8} (named : SlotNamed6 r slot destination data.length) {start at_ : Usize}
    {packet : Slice U8} {link : fictionet_interface_packets.LinkCast} {fragment : fictionet_proto_ip.ipv6.Fragment}
    {header : fictionet_proto_ip.ipv6.Packet} (long : 40 ≤ at_.val) (short : at_.val ≤ 128)
    (inPacket : at_.val ≤ packet.length)     (field : header.field.val = 6 ∨ 40 ≤ header.field.val)
    (goes : destination6 (wire packet.val) = natBytes 16 destination.val)
    (keeping : keepHeaders6 r slot start at_ packet data link fragment header = ok after) :
    SlotNamed6 after slot destination data.length := by
  unfold keepHeaders6 at keeping
  rcases branch_inv keeping with ⟨_, keeping⟩ | ⟨_, keeping⟩
  swap
  · rw [← Library.ok_inj keeping]; exact named
  obtain ⟨slots0, reading, keeping⟩ := Library.bind_ok_inv keeping
  obtain ⟨found, _, keeping⟩ := Library.bind_ok_inv keeping
  rcases branch_inv keeping with ⟨_, keeping⟩ | ⟨_, keeping⟩
  swap
  · rw [← Library.ok_inj keeping]; exact named
  obtain ⟨headers, cutting, keeping⟩ := Library.bind_ok_inv keeping
  obtain ⟨held, holding, keeping⟩ := Library.bind_ok_inv keeping
  obtain ⟨⟨_, _⟩, opening, keeping⟩ := Library.bind_ok_inv keeping
  obtain ⟨⟨_, _⟩, pointing, keeping⟩ := Library.bind_ok_inv keeping
  obtain ⟨⟨quote, unquote⟩, quoting, keeping⟩ := Library.bind_ok_inv keeping
  obtain ⟨_, _, keeping⟩ := Library.bind_ok_inv keeping
  obtain ⟨_, _, keeping⟩ := Library.bind_ok_inv keeping
  obtain ⟨copied, _, keeping⟩ := Library.bind_ok_inv keeping
  obtain ⟨wf, inside, slots, octets, slotsRef, octetsRef, here, gathers, reaches, _⟩ := named
  obtain ⟨_, cut, headersVal, headersLen⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := at_ } packet inPacket)
  cases Library.ok_inj (cut.symm.trans cutting)
  dsimp only at headersVal headersLen
  obtain ⟨_, post⟩ := reasm_keep_headers_spec (ipMem R MB) r slot headers wf inside (by omega)
    (gathers_of_ref slotsRef here gathers)
  cases Library.ok_inj (post.ok_eq.symm.trans holding)
  obtain ⟨slots1, octets1, slices1⟩ := post.wf.memSlices
  have keeps := post.slices_after slots octets slots1 octets1 slotsRef octetsRef slices1.slots_ref slices1.memory_ref
  have set1 := keeps.slot_set here
  have here1 : slot.val < slots1.val.length := by rw [set1, List.length_set]; exact here
  have slot1 : slots1.val[slot.val]'here1 = { slots.val[slot.val]'here with head := Slice.len headers } := by
    simp only [set1, List.getElem_set_self]
  obtain ⟨back, mut1, backRef⟩ := sliceLawful_as_mut post.wf.laws.1 held.slots slots1 slices1.slots_ref
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (mut1.symm.trans opening))
  obtain ⟨old, _, index⟩ := slice_index_mut_ok slots1 slot (by simpa [Slice.length] using here1)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (index.ok_eq.symm.trans pointing))
  have oldEq := index.x_eq
  rw [index.back_eq] at keeping
  have inside1 : slot.val < held.count.val := by rw [post.count_eq]; exact inside
  generalize newEq : ({ old with
    zero := Slice.len data, cast := link, next := fragment.next_header, field := header.field
    zero_quote := unquote copied } : reasm.Slot) = new at keeping
  have set2 : (Slice.set slots1 slot new).val = slots1.val.set slot.val new := Slice.set_val_eq slots1 slot new
  have len2 : (Slice.set slots1 slot new).length = slots1.length := by simp only [Slice.length, set2, List.length_set]
  have here2 : slot.val < (Slice.set slots1 slot new).val.length := by rw [set2, List.length_set]; exact here1
  have ref2 := backRef (Slice.set slots1 slot new) len2
  have slot2 : (Slice.set slots1 slot new).val[slot.val]'here2 = new := by simp only [set2, List.getElem_set_self]
  have oldFields : old = { slots.val[slot.val]'here with head := Slice.len headers } := oldEq.trans slot1
  have wf2 : ReasmWf (ipMem R MB) { held with slots := back (Slice.set slots1 slot new) } := by
    refine post.wf.with_slots slices1 _ ref2 (by rw [len2]; exact slices1.count_le) ?_ ?_ ?_
    · intro i hi hl
      rw [show (Slice.set slots1 slot new).val[i]'hl = (slots1.val.set slot.val new)[i]'(by rw [← set2]; exact hl) by
        simp only [set2]]
      by_cases same : i = slot.val
      · subst same
        rw [List.getElem_set_self, ← newEq]
        refine (slices1.slot_wf slot.val hi).frame [.slot .zero, .slot .cast, .slot .next, .slot .field, .slot .zeroQuote]
          (by reasm_same [oldEq]) ?_
        reasm_rest
        case zeroBound => exact fun _ => by change data.length ≤ old.reach.val; rw [oldFields]; exact reaches
      · rw [List.getElem_set_ne (Ne.symm same)]; exact slices1.slot_wf i hi
    · intro i hi hl
      rw [show (Slice.set slots1 slot new).val[i]'hl = (slots1.val.set slot.val new)[i]'(by rw [← set2]; exact hl) by
        simp only [set2]]
      by_cases same : i = slot.val
      · subst same
        rw [List.getElem_set_self, ← newEq]; dsimp only; rw [oldEq]; exact slices1.held_iff slot.val hi
      · rw [List.getElem_set_ne (Ne.symm same)]; exact slices1.held_iff i hi
    · have key (i : Nat) (hl : i < (Slice.set slots1 slot new).val.length) (hi : i < slots1.val.length) :
          ((Slice.set slots1 slot new).val[i]'hl).key = (slots1.val[i]'hi).key ∧
            ((Slice.set slots1 slot new).val[i]'hl).phase = (slots1.val[i]'hi).phase := by
        rw [show (Slice.set slots1 slot new).val[i]'hl = (slots1.val.set slot.val new)[i]'(by rw [← set2]; exact hl) by
          simp only [set2]]
        by_cases same : i = slot.val
        · subst same; rw [List.getElem_set_self, ← newEq]; dsimp only; rw [oldEq]; exact ⟨rfl, rfl⟩
        · rw [List.getElem_set_ne (Ne.symm same)]; exact ⟨rfl, rfl⟩
      intro i j hi hj hli hlj ne activeI activeJ
      have li : i < slots1.val.length := by rw [set2, List.length_set] at hli; exact hli
      have lj : j < slots1.val.length := by rw [set2, List.length_set] at hlj; exact hlj
      rw [(key i hli li).1, (key j hlj lj).1]
      rw [(key i hli li).2] at activeI
      rw [(key j hlj lj).2] at activeJ
      exact slices1.keys_distinct i j hi hj ne activeI activeJ
  rw [← Library.ok_inj keeping]
  refine ⟨wf2, inside1, _, octets1, ref2, slices1.memory_ref, here2, ?_, ?_, ?_⟩
  · rw [slot2, ← newEq]; dsimp only; rw [oldFields]; exact gathers
  · rw [slot2, ← newEq]; dsimp only; rw [oldFields]; exact reaches
  · rw [slot2, ← newEq]
    intro _
    have headEq : old.head.val = headers.length := by rw [oldFields]; rfl
    change 40 ≤ old.head.val ∧ old.head.val ≤ 128 ∧ _ ∧ destination6 (wire (slotHeadBytes octets1 held.data_max.val _ old.head.val)) = _
    rw [headEq, post.data_max_eq, keeps.head_written]
    refine ⟨by omega, by omega, field, ?_⟩
    rw [← goes, headersVal]
    unfold destination6 FictionetSpec.Ip.slice List.slice
    simp only [List.drop_zero, Nat.sub_zero, wire_take, List.drop_take, List.take_take]
    congr 1
    omega

/-- The datagram that a complete slot gives back goes where its kept headers go. -/
theorem SlotNamed6.whole {ip : StackEffect.StackIp R MB} {n : Nat} (named : SlotNamed6 ip.reasm slot destination n)
    (completing : reasm.Reassembly.complete (ipMem R MB) ip.reasm slot = ok true) :
    WholeNamed6 ip slot destination := by
  obtain ⟨wf, inside, slots, octets, slotsRef, octetsRef, here, gathers, _, head⟩ := named
  have used : ∀ other, (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref ip.reasm.slots = ok other →
      ∀ h : slot.val < other.val.length, (other.val[slot.val]'h).phase ≠ .Free := fun other again h free => by
    rw [gathers_of_ref slotsRef here gathers other again h] at free; cases free
  obtain ⟨_, _, run, complete⟩ := reasm_complete_spec (ipMem R MB) ip.reasm slot wf inside used slots octets slotsRef octetsRef
  cases Library.ok_inj (run.symm.trans completing)
  obtain ⟨long, short, field, goes⟩ := head (complete.mp rfl).1
  intro found unit back code joined whole header finding reading joining packing parse
  obtain ⟨_, slotRun⟩ := reasm_slot_spec (ipMem R MB) ip.reasm slot wf inside slots slotsRef
  cases Library.ok_inj (slotRun.symm.trans finding)
  obtain ⟨_, _, _, post⟩ := reasm_unit_mut_spec (ipMem R MB) ip.reasm slot wf inside used slots octets slotsRef octetsRef
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (post.ok_eq.symm.trans reading))
  refine native_ipv6_reassembly_readback_destination post field ?_ joining packing parse
  rw [← goes, post.val_eq]
  unfold slotUnitBytes slotHeadBytes destination6 FictionetSpec.Ip.slice List.slice
  simp only [wire_take, wire_drop, List.drop_take, List.take_take]
  congr 1
  omega

#print axioms SlotNamed6.kept
#print axioms SlotNamed6.whole

end StackGlue.Poll
