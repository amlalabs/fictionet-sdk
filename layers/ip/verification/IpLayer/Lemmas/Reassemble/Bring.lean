import FictionetLayerIp.Groups.reasm_Reassembly_bring
import IpLayer.Lemmas.Reassemble.Shift
import IpLayer.Lemmas.Reassemble.AnyMarkedLoop

/-! # Placing octets that are in the reassembly memory already

`bring` is `place` with the octets that the memory held at its source. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
set_option autoImplicit false

namespace IpLayerReassemble

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

theorem bring_eq_place {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (bytes : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_ReassemblySliceU8Inst
      mem.coreconvertAsMutSelf_ReassemblySliceU8Inst)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (idx start from_ : Usize) (data bs : Slice U8)
    (memory : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs) (some_ : 0 < data.length)
    (small : r.data_max.val ≤ 65472) (source : from_.val + data.length ≤ bs.length)
    (target : slotBase r.data_max.val idx.val + 128 + start.val + data.length ≤ bs.length)
    (held : ∀ i < data.length, data.val[i]? = bs.val[from_.val + i]?) :
    reasm.Reassembly.bring mem r idx start from_ (Slice.len data) =
      reasm.Reassembly.place mem r idx start data .Refused := by
  have most : bs.length ≤ Usize.max := bs.property
  have size : (Slice.len data).val = data.length := rfl
  obtain ⟨stop, stop_run, stop_val⟩ := usize_add_ok start (Slice.len data) (by omega)
  have moved : stop ≠ start := fun same => by have := congrArg UScalar.val same; omega
  obtain ⟨i, base_run, base_val⟩ := base_spec mem r idx small (by unfold slotBase at target; omega)
  obtain ⟨i1, head_run, head_at⟩ := usize_add_ok i reasm.HEAD (by rw [head_val]; omega)
  rw [head_val] at head_at
  obtain ⟨to_, to_run, to_val⟩ := usize_add_ok i1 start (by omega)
  obtain ⟨past, past_run, past_val⟩ := usize_add_ok to_ (Slice.len data) (by omega)
  obtain ⟨back, mut_run, _⟩ := sliceLawful_as_mut bytes r.memory bs memory
  obtain ⟨after, shift_run, after_size, after_held⟩ := shift_spec bs from_ to_ (Slice.len data)
    (by omega) (by omega)
  obtain ⟨part, put, part_run⟩ := slice_range_index_mut_ok bs to_ past (by omega) (by omega)
  have copied := slice_copy_u8_ok part data (by rw [part_run.len_eq]; omega)
  have same : put data = after := by
    rw [part_run.back_eq data]
    refine Slice.ext _ _ (List.ext_getElem? fun p => ?_)
    rw [after_held p, Slice.setSlice!_val]
    simp only [Slice.length] at *
    split_ifs with inside
    · rw [List.setSlice!_getElem?_middle bs.val data.val to_.val p ⟨inside.1, by omega, by omega⟩]
      exact held _ (by omega)
    · exact List.setSlice!_getElem?_same bs.val data.val to_.val p (by omega)
  unfold reasm.Reassembly.bring reasm.Reassembly.place
  simp only [stop_run, moved, base_run, head_run, to_run, mut_run, bind_ok, ↓reduceIte, Std.uncurry_apply_pair]
  refine congrArg (Std.bind _) (funext fun over => ?_)
  cases over <;> simp only [Bool.false_eq_true, ↓reduceIte]
  rw [shift_run, bind_ok, past_run, bind_ok, part_run.ok_eq, bind_ok]
  show _ = Std.bind (core.slice.Slice.copy_from_slice core.marker.CopyU8 part data) _
  rw [copied, bind_ok, same]

end IpLayerReassemble
