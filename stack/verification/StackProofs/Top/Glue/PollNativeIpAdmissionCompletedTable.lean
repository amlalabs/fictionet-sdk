import StackProofs.Top.Glue.PollNativeIpAdmissionCompletedSlot
import IpLayer.Lemmas.V4.SlotFor4

/-! IP's reassembly slots before a fragment comes, through the expiry of its key and the choice of its slot. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerReassemble IpLayerV6 IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {ip done : StackEffect.StackIp R MB}

/-- The slots of IP's memory are a table in which the kept first fragment of each IPv6 key
names the key's destination, under some lifetimes that give an IPv6 key its sixty seconds.
No slot is held. -/
def ReasmNamed6 (ip : StackEffect.StackIp R MB) : Prop :=
  ∃ cfg life protocol table, (∀ src dst id, life (.v6 src dst id) = 60000) ∧
    ReasmInv (life := life) (ipMem R MB) cfg ip.reasm table ∧ ReasmV6Stored protocol table ∧
    ip.reasm.holding = ip.reasm.count

/-- The end of a reassembly frees its slot. -/
theorem ReasmNamed6.expire_key (named : ReasmNamed6 ip) {key : reasm.Key} {now : U64}
    (run : Ip.expire_key (ipMem R MB) ip key now = ok done) :
    ReasmNamed6 done ∧ done.reasm.data_max = ip.reasm.data_max := by
  unfold Ip.expire_key at run
  obtain ⟨at_, _, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨inside, run⟩ | ⟨_, run⟩
  swap
  · rw [← Library.ok_inj run]; exact ⟨named, rfl⟩
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  rcases branch_inv run with ⟨_, run⟩ | ⟨_, run⟩
  swap
  · rw [← Library.ok_inj run]; exact ⟨named, rfl⟩
  unfold Ip.end_slot at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨freed, freeing, run⟩ := Library.bind_ok_inv run
  rw [← Library.ok_inj run]
  obtain ⟨cfg, life, protocol, table, six, inv, stored, none⟩ := named
  obtain ⟨slots, _, slices⟩ := inv.wf.memSlices
  have inside : at_.val < ip.reasm.count.val := inside
  obtain ⟨_, _, post⟩ := reasm_free_spec (ipMem R MB) cfg ip.reasm table at_ inv inside
    (by rw [none]; omega) slots slices.slots_ref
  cases Library.ok_inj (post.ok_eq.symm.trans freeing)
  refine ⟨⟨cfg, life, protocol, _, six, post.inv, fun k r member => stored k r ?_,
    by rw [post.holding_eq, post.count_eq]; exact none⟩, post.data_max_eq⟩
  split at member
  · exact (List.mem_filter.mp member).1
  · exact member

/-- The slot chosen for an IPv6 key keeps no headers yet, or those of a packet to the key's destination. -/
theorem ReasmNamed6.slot_for (named : ReasmNamed6 ip) {key : reasm.Key} (version : key.version = .V6)
    (canonical : KeyCanonical key) {now : U64} (room : 0 < ip.reasm.data_max.val) {slot : Usize} {opened : StackReasm R MB}
    (run : v4.slot_for (ipMem R MB) ip.reasm key now v6.REASSEMBLY_MS = ok (slot, opened)) (some : slot ≠ opened.count) :
    SlotNamed6 opened slot key.destination 0 ∧ opened.data_max = ip.reasm.data_max := by
  obtain ⟨cfg, life, protocol, table, six, inv, stored, none⟩ := named
  have named : keyOf key = .v6 (natBytes 16 key.source.val) (natBytes 16 key.destination.val) key.id.val := by
    unfold keyOf; rw [version]
  obtain ⟨at_, _, post⟩ := v4_slot_for_spec (ipMem R MB) cfg ip.reasm table key now v6.REASSEMBLY_MS inv canonical none room
    (by rw [named, six]; unfold v6.REASSEMBLY_MS; rfl)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (post.run.symm.trans run))
  have inside : at_.val < ip.reasm.count.val := by
    have most := post.idx_le
    have other : at_.val ≠ ip.reasm.count.val := fun same => some (UScalar.eq_of_val_eq (by rw [post.count]; exact same))
    omega
  obtain ⟨later, inv1, grown, gathering⟩ := post.slot inside
  obtain ⟨slots, octets, slices⟩ := inv1.wf.memSlices
  obtain ⟨here, entry, gathers⟩ := gathering slots octets slices.slots_ref slices.memory_ref
  have member : (keyOf key, entry) ∈ table ∨ entry.zero = Option.none := by
    have mem := gathers.mem
    rcases grown with ⟨same, _⟩ | ⟨_, same⟩ | ⟨_, _, _, _, _, _, same⟩ <;> rw [same] at mem
    · exact .inl mem
    · rcases List.mem_append.mp mem with old | fresh
      · exact .inl old
      · rw [(Prod.mk.inj (List.mem_singleton.mp fresh)).2]; exact .inr rfl
    · rcases List.mem_append.mp mem with old | fresh
      · exact .inl (List.mem_filter.mp old).1
      · rw [(Prod.mk.inj (List.mem_singleton.mp fresh)).2]; exact .inr rfl
  have held := gathers.slot_matches.gathering gathers.phase_gathering
  refine ⟨⟨inv1.wf, by rw [post.count]; exact inside, slots, octets, slices.slots_ref, slices.memory_ref, here,
    gathers.phase_gathering, Nat.zero_le _, fun kept => ?_⟩, post.data_max⟩
  have zero : entry.zero ≠ Option.none := fun no => kept (held.head_zero_iff.mpr no)
  have old := member.resolve_right zero
  obtain ⟨first, is⟩ := Option.ne_none_iff_exists'.mp zero
  obtain ⟨facts, _, goes⟩ := stored _ _ old ⟨_, _, _, named⟩
  have facts := facts first is
  obtain ⟨_, short, _, octetsOf⟩ := held.zero_kept first is
  rw [gathers.key_eq, version] at octetsOf
  obtain ⟨_, _, field, header, _⟩ := octetsOf
  have long : 40 ≤ (slots.val[at_.val]'here).head.val := by
    have := facts.head40
    rw [← header, List.length_set, wire_length] at this
    unfold slotHeadBytes List.slice at this
    simp only [List.length_take, List.length_drop] at this
    omega
  refine ⟨long, short, ?_, ?_⟩
  · rw [field]; exact facts.fieldPos.imp id (·.1)
  · rw [← goes first is _ _ _ named, ← header]
    have apart : (slots.val[at_.val]'here).field.val < 24 ∨ 40 ≤ (slots.val[at_.val]'here).field.val := by
      rw [field]; exact facts.fieldPos.imp (by omega) (·.1)
    unfold destination6 FictionetSpec.Ip.slice
    apply List.ext_getElem?
    intro k
    simp only [List.getElem?_take, List.getElem?_drop]
    split
    · rw [List.getElem?_set_ne (by omega)]
    · rfl

#print axioms ReasmNamed6.expire_key
#print axioms ReasmNamed6.slot_for

end StackGlue.Poll
