import IpLayer.Effect.IcmpNew
import IpLayer.Inv.Roomy
import IpLayer.Lemmas.Build
import IpLayer.Top.Layout

/-! # A new ring of ICMP messages owes nothing and has all its room -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire

set_option autoImplicit false

namespace IpLayerQueue

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {limits : memory.Limits} {layout : memory.Layout} {queue : Ms} {bytes : Mb} {ms : Slice icmp.Message} {mb : Slice U8}
  {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- `Icmp::new` on arenas that fit the layout of the limits, which have a place past those of the reassemblies. -/
theorem new_ring (laws : MemLaws mem) (made : icmp.Icmp.new mem queue bytes layout = ok q) (sizes : IpLayerTop.LayoutOf limits layout)
    (past : limits.slots.val < limits.messages.val) (few : limits.messages.val + limits.messages.val ≤ Usize.max)
    (places : mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref queue = ok ms) (enough : limits.messages.val ≤ ms.length)
    (octets_ : mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref bytes = ok mb) (whole : layout.messages_bytes.val ≠ Usize.max)
    (first : mem.MESSAGE_BYTES_GROW = ok true ∧ layout.first_messages_bytes.val ≤ mb.length ∨ layout.messages_bytes.val ≤ mb.length) :
    Holds mem q [] ∧ Roomy mem q layout.data_max.val (Ip.Calls.refused mem bytes) := by
  obtain ⟨_, ring⟩ := IpEffect.icmp_new_to_run mem _ _ _ _ made
  obtain ⟨back, taken, reads⟩ := laws.mutM queue ms places
  obtain ⟨eq, eq'⟩ := Library.ok_pair_inj (ring.queueMut.symm.trans taken)
  obtain ⟨filled, fill, length⟩ :=
    IpLayerBuild.slice_fill_len icmp.Message.Insts.CoreCloneClone (fun _ => rfl) ms icmp.NO_MESSAGE
  have fill' := ring.queueFill
  rw [eq, fill, Result.ok.injEq] at fill'
  have count : q.count = limits.messages := ring.countEq.trans sizes.messages
  have most : q.most.val = limits.messages.val - limits.slots.val := by
    rw [← sizes.messages, ← sizes.slots]; exact (Library.sub_ok_val ring.mostEq).2
  have all := sizes.messages_bytes
  have keep := sizes.kept_bytes
  have start := sizes.first_messages_bytes
  have short : errorLong (layout.data_max.val + 40) ≤ layout.data_max.val + 40 := Nat.min_le_left ..
  have long : layout.data_max.val + 40 ≤ (limits.messages.val - limits.slots.val) * (layout.data_max.val + 40) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have less : mb.length ≤ Usize.max := mb.property
  have size_eq : size mem q.bytes = mb.length := by rw [ring.bytesEq]; exact size_eq octets_
  have slots : q.count.val - q.most.val = limits.slots.val := by rw [count, most]; omega
  have roomy : Roomy mem q layout.data_max.val (Ip.Calls.refused mem bytes) :=
    { kept := by rw [ring.keptEq, keep, slots]; omega
      limit := by rw [ring.limitEq, ring.keptEq, most, all, keep]; omega
      size := by
        rw [size_eq, ring.keptEq, ring.limitEq]
        rcases first with ⟨grows, first⟩ | first
        · by_cases fits : limits.slots.val * errorLong (layout.data_max.val + 40) + 4 * 576 ≤ Usize.max
          · exact .inl ⟨grows, by omega⟩
          · exact .inr (by omega)
        · exact .inr first
      refused _ := by rw [ring.bytesEq] }
  have longest_eq := roomy.longest (by omega)
  refine ⟨?_, roomy⟩
  exact
    { start_lt := by rw [ring.startEq, count]; scalar_tac
      len_le := by rw [ring.lenEq]; scalar_tac
      count_twice := by rw [count]; exact few
      held_len := by rw [ring.lenEq]; rfl
      sound := by simp
      begun := by simp
      slices := ⟨filled, mb, 0,
        { queue_ref := by rw [ring.queueEq, eq', ← fill']; exact reads filled length
          bytes_ref := by rw [ring.bytesEq]; exact octets_
          message_room := by rw [count, length]; exact enough
          row := trivial
          tail := by rw [ring.tailEq]; rfl
          empty := fun _ => rfl }⟩
      packed := .nil (by
        have := roomy.size; have := roomy.kept; have := roomy.limit
        rw [longest_eq]; omega)
      longest_le := by rw [longest_eq, sizes.data_max]; omega }

end IpLayerQueue
