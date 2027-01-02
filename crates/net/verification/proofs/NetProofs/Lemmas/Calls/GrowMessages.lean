import NetProofs.Acceptance.Heap
import NetProofs.Lemmas.Calls.TableSlices
import RfcFormIpCalls.Memory
import BlockProofs.Storage

/-! # The octets of IP's messages grow from the heap

`messagesOn` is their memory in a network: a table that asks the heap `later` for more, when that has any to give (`LATER`). It
answers whole, or refuses, and what the heap has on record of that the octets have (`messages_records`). -/

open Aeneas Aeneas.Std Result
open Machines.Storage SameVec
open NetAccept (RecordsRefusals Grows)
open fictionet_block.table (Table)
open fictionet_net.iface.heap (Heap OnHeap)
open fictionet_net.iface.heap.OnHeapU8AH.Insts (Fictionet_layer_ipMemoryMessageOctets)

set_option autoImplicit false

namespace NetCalls

variable {A G : Type}

/-- The loop fills a table that has the places up to `len` octets, and leaves those there were. -/
private theorem fills (len : Usize) {t : Table U8 A} (few : t.written.len.val ≤ len.val) (places : len.val ≤ t.size.val) :
    ∃ t', Fictionet_layer_ipMemoryMessageOctets.more_loop t len = ok t' ∧
      t'.written.len = len ∧ t.written.slice.val <+: t'.written.slice.val := by
  induction left : len.val - t.written.len.val generalizing t with
  | zero =>
    refine ⟨t, ?_, UScalar.eq_of_val_eq (by omega), List.prefix_rfl⟩
    rw [Fictionet_layer_ipMemoryMessageOctets.more_loop, Table.len]
    exact thenOk rfl (ite_eq_right (by scalar_tac))
  | succ n ih =>
    obtain ⟨t₁, pushed, one, size⟩ := table_push (t := t) (by scalar_tac) 0#u8
    have longer : t₁.written.len.val = t.written.len.val + 1 :=
      (congrArg List.length one).trans List.length_append
    obtain ⟨t', run, whole, more⟩ := ih (t := t₁) (by omega) (size ▸ places) (by omega)
    refine ⟨t', ?_, whole, (one ▸ List.prefix_append _ _).trans more⟩
    rw [Fictionet_layer_ipMemoryMessageOctets.more_loop, Table.len]
    exact thenOk rfl ((ite_eq_left (by scalar_tac)).trans (thenOk pushed (thenOk rfl ((ite_eq_left rfl).trans run))))

/-- A request is one of the heap's: the octets grow to all it asks for, or stay. -/
private theorem more_run {heap : Heap G A} (grows : Grows heap) (x : OnHeap U8 A G) {len : Usize}
    (few : x.table.written.len.val < len.val) : ∃ (grown : Bool) (g : G) (table t : Table U8 A),
    heap.grow x.heap x.table len = ok (grown, g, table) ∧ Fictionet_layer_ipMemoryMessageOctets.more heap x len = ok ⟨t, g⟩ ∧
      if grown then t.written.len = len ∧ x.table.written.slice.val <+: t.written.slice.val else t = x.table := by
  obtain ⟨grown, g, table, run, written, whole, same⟩ := grows.grow x.heap x.table len
  unfold Fictionet_layer_ipMemoryMessageOctets.more
  cases grown with
  | false =>
    cases same rfl
    exact ⟨_, g, _, x.table, run, thenOk run rfl, rfl⟩
  | true =>
    obtain ⟨t, filled, long, more⟩ := fills len (written ▸ few.le) (whole rfl)
    exact ⟨_, g, _, t, run, thenOk run (thenOk filled rfl), long, written ▸ more⟩

/-- A request is answered whole, or refused. -/
theorem messages_grow {heap : Heap G A} (grows : Grows heap) :
    GrowLawful (OnHeap.Insts.CoreConvertAsRefSlice U8 A G) (Fictionet_layer_ipMemoryMessageOctets.more heap) := by
  intro x len s read few
  cases Library.ok_inj ((on_heap_as_ref x).symm.trans read)
  obtain ⟨grown, g, _, t, -, more, is⟩ := more_run grows x few
  refine ⟨⟨t, g⟩, _, more, on_heap_as_ref _, ?_⟩
  cases grown with
  | false => exact .inr (is ▸ rfl)
  | true => exact .inl ⟨is.1.symm.le, is.2⟩

/-- A record of what the heap refused is one of what the octets were refused. -/
theorem messages_records {heap : Heap G A} (grows : Grows heap) {record : G → List Refusal} (records : RecordsRefusals heap record) :
    Records (OnHeap.Insts.CoreConvertAsRefSlice U8 A G) (OnHeap.Insts.CoreConvertAsMutSlice U8 A G)
      (Fictionet_layer_ipMemoryMessageOctets.more heap) fun octets => record octets.heap where
  asked {x _ _ _ _} read few run read' := by
    cases Library.ok_inj ((on_heap_as_ref x).symm.trans read)
    obtain ⟨grown, _, _, _, asked, more, is⟩ := more_run grows x few
    cases Library.ok_inj (more.symm.trans run)
    cases Library.ok_inj ((on_heap_as_ref _).symm.trans read')
    rw [records.grow asked]
    cases grown with
    | false => cases is; exact congrArg _ (ite_eq_right (Nat.not_le.mpr few)).symm
    | true => exact congrArg _ (ite_eq_left is.1.symm.le).symm
  written run _ _ := by
    cases Library.ok_inj ((on_heap_as_mut _).symm.trans run)
    rfl

/-- The memory of the messages' octets on a heap that a network grows from. -/
noncomputable abbrev messagesOn {heap : Heap G A} (grows : Grows heap) : Ip.Calls.MessageMemory where
  MessageBytes := OnHeap U8 A G
  messageBytesRef := OnHeap.Insts.CoreConvertAsRefSlice U8 A G
  messageBytesMut := OnHeap.Insts.CoreConvertAsMutSlice U8 A G
  messageBytesLaw := on_heap_lawful U8 A G
  grows := grows.later.choose
  more := Fictionet_layer_ipMemoryMessageOctets.more heap
  answers _ := messages_grow grows

/-- The memory of IP on such octets is `memory::OwnedIp` as translated. -/
theorem heap_ip_is_translated {heap : Heap G A} (grows : Grows heap) : (messagesOn grows).owned.mem =
    fictionet_layer_ip.memory.OwnedIp.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64BoxedArrayRoute48ABoxedArrayRoute68ABoxedArraySlot4ABlockU8ABlockMessageABBoxedArrayPathMtu461ABoxedArrayPmtu661A
      A (Fictionet_layer_ipMemoryMessageOctets heap) := by
  simp only [fictionet_layer_ip.memory.OwnedIp.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64BoxedArrayRoute48ABoxedArrayRoute68ABoxedArraySlot4ABlockU8ABlockMessageABBoxedArrayPathMtu461ABoxedArrayPmtu661A,
    fictionet_layer_ip.memory.OwnedIp.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64BoxedArrayRoute48ABoxedArrayRoute68ABoxedArraySlot4ABlockU8ABlockMessageABBoxedArrayPathMtu461ABoxedArrayPmtu661A.MESSAGE_BYTES_GROW,
    Fictionet_layer_ipMemoryMessageOctets.GROW, BlockProofs.block_as_mut, BlockProofs.boxed_as_ref, BlockProofs.boxed_as_mut]
  rw [grows.later.choose_spec]
  rfl

end NetCalls
