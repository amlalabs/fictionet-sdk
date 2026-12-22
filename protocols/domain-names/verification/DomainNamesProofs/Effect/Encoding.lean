module

public import DomainNamesProofs.Effect.Base
import all FictionetProtoDomainNames.Groups.Label_Insts_Fictionet_proto_domain_namesLabelBytes_bytes
import all FictionetProtoDomainNames.Groups.uncompressed_loop_body
import all FictionetProtoDomainNames.Groups.write_label

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open fictionet_proto_domain_names

namespace DomainNamesProofs.Effect

set_option backward.isDefEq.respectTransparency false

local notation "labelInst" =>
  fictionet_proto_domain_names.Label.Insts.Fictionet_proto_domain_namesLabelBytes

/-! ## Uncompressed wire encoding -/

def encodedLabels (n : List (List U8)) : List U8 :=
  (n.map (fun l => Wire.byte l.length :: l)).flatten

theorem encodedLabels_nil : encodedLabels [] = [] := rfl

theorem encodedLabels_cons (l : List U8) (n : List (List U8)) :
    encodedLabels (l :: n) = (Wire.byte l.length :: l) ++ encodedLabels n := rfl

theorem encodedLabels_length (n : List (List U8)) :
    (encodedLabels n).length = (n.map (fun l => l.length + 1)).sum := by
  simp [encodedLabels, List.length_flatten, Function.comp_def, Nat.add_comm]

/-- Outcome of `Array::index_mut` on a range of a 255-byte buffer. -/
private structure SliceMutOutcome (arr : Array U8 255#usize) (body last : Usize) where
  slice : Slice U8
  back : Slice U8 → Array U8 255#usize
  call : core.array.Array.index_mut (core.ops.index.IndexMutSlice
    (core.slice.index.SliceIndexRangeUsizeSlice U8)) arr { start := body, «end» := last } =
      ok (slice, back)
  valEq : slice.val = arr.val.slice body.val last.val
  lenEq : slice.val.length = last.val - body.val
  backEq : ∀ s', (back s').val = arr.val.setSlice! body.val s'.val

private theorem slice_mut_effect (arr : Array U8 255#usize) (body last : Usize)
    (h1 : body.val ≤ last.val) (h2 : last.val ≤ 255) :
    Nonempty (SliceMutOutcome arr body last) := by
  have hslice := Array.index_mut_SliceIndexRangeUsizeSlice.step arr
    { start := body, «end» := last } (by scalar_tac) (by scalar_tac)
  cases he : core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice U8)) arr
      { start := body, «end» := last } <;> simp_all
  rename_i pair
  rcases pair with ⟨slice, back⟩
  exact ⟨{
    slice := slice
    back := back
    call := by simpa using he
    valEq := hslice.1
    lenEq := hslice.2.1
    backEq := hslice.2.2
  }⟩

/-- Outcome of `write_label`. -/
structure WriteLabelOutcome (label : Slice U8) (output : Array U8 255#usize) (start : Usize) where
  last : Usize
  next : Array U8 255#usize
  call : fictionet_proto_domain_names.write_label label output start = ok (last, next)
  lastVal : last.val = start.val + 1 + label.val.length
  takeEq : next.val.take last.val = output.val.take start.val ++ [Wire.byte label.val.length] ++ label.val

theorem write_label_effect (label : Slice U8) (output : Array U8 255#usize) (start : Usize)
    (hlen : label.val.length ≤ 63) (hbound : start.val + 1 + label.val.length ≤ 255) :
    Nonempty (WriteLabelOutcome label output start) := by
  have hstart : start.val < output.val.length := by rw [output.property]; scalar_tac
  have hheader : UScalar.cast .U8 (Slice.len label) = Wire.byte label.val.length := by
    apply UScalar.eq_of_val_eq
    simp only [UScalar.cast_val_eq, Slice.len, Wire.byte_val]
    rfl
  have hupdate : Array.update output start (Wire.byte label.val.length) =
      ok (output.set start (Wire.byte label.val.length)) := by
    have hs := Array.update_spec output start (Wire.byte label.val.length) hstart
    cases he : Array.update output start (Wire.byte label.val.length) <;> simp_all
  obtain ⟨body, hb, hbv⟩ := add_one start (by scalar_tac)
  obtain ⟨last, hl, hlv⟩ := add_ok body (Slice.len label) (by scalar_tac)
  let changed := output.set start (Wire.byte label.val.length)
  have hlv' : last.val = body.val + label.val.length := by simpa [Slice.len_val] using hlv
  obtain ⟨sm⟩ := slice_mut_effect changed body last (by scalar_tac) (by scalar_tac)
  have hcopy : core.slice.Slice.copy_from_slice core.marker.CopyU8 sm.slice label = ok label := by
    have hp := core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 sm.slice label (by
      simp only [Slice.length, sm.lenEq]; omega)
    cases he : core.slice.Slice.copy_from_slice core.marker.CopyU8 sm.slice label <;> simp_all
  refine ⟨{
    last := last
    next := sm.back label
    call := ?_
    lastVal := by omega
    takeEq := ?_
  }⟩
  · simp only [fictionet_proto_domain_names.write_label, lift, bind_ok, hheader, hupdate, hb, hl,
      show output.set start (Wire.byte label.val.length) = changed from rfl, sm.call]
    change (do let s ← core.slice.Slice.copy_from_slice core.marker.CopyU8 sm.slice label
               ok (last, sm.back s)) = ok (last, sm.back label)
    rw [hcopy]
    simp only [bind_ok]
  · rw [sm.backEq]
    have hcl : changed.val.length = 255 := by rw [changed.property]; rfl
    have htake : changed.val.take body.val = output.val.take start.val ++ [Wire.byte label.val.length] := by
      simp only [changed, Array.set_val_eq, hbv]
      rw [List.take_add_one, List.getElem?_set_self hstart, List.take_set_of_le (Nat.le_refl _)]
      rfl
    have hwrite : changed.val.setSlice! body.val label.val =
        (changed.val.take body.val ++ label.val) ++ changed.val.drop last.val := by
      simp only [List.setSlice!, hcl,
        show min label.val.length (255 - body.val) = label.val.length by omega,
        List.take_length, ← hlv', List.append_assoc]
    have hp : (changed.val.take body.val ++ label.val).length = last.val := by
      simp only [List.length_append, List.length_take, hcl,
        Nat.min_eq_left (by omega : body.val ≤ 255)]
      exact hlv'.symm
    rw [hwrite, ← hp, List.take_left, htake]

/-- Outcome of `uncompressed_loop`. -/
structure UncompressedLoopOutcome (labels : Slice fictionet_proto_domain_names.Label)
    (output : Array U8 255#usize) (i used : Usize) where
  next : Array U8 255#usize
  nextUsed : Usize
  call : fictionet_proto_domain_names.uncompressed_loop labelInst labels output i used =
    ok (next, nextUsed)
  usedVal : nextUsed.val = used.val + (encodedLabels ((labelList labels).drop i.val)).length
  takeEq : next.val.take nextUsed.val =
    output.val.take used.val ++ encodedLabels ((labelList labels).drop i.val)

theorem uncompressed_loop_body_effect (labels : Slice fictionet_proto_domain_names.Label)
    (output : Array U8 255#usize) (i used : Usize) :
    fictionet_proto_domain_names.uncompressed_loop.body labelInst labels output i used =
      if h : i.val < labels.val.length then do
        let (nextUsed, next) ← fictionet_proto_domain_names.write_label labels.val[i.val].octets output used
        let j ← i + 1#usize
        ok (cont (next, j, nextUsed))
      else ok (done (output, used)) := by
  unfold fictionet_proto_domain_names.uncompressed_loop.body
  by_cases h : i.val < labels.val.length
  · have hi : i < Slice.len labels := by scalar_tac
    have hx : Slice.index_usize labels i = ok labels.val[i.val] := by
      have hs := Slice.index_usize_spec labels i h
      cases he : Slice.index_usize labels i <;> simp_all
    simp only [hi, h, ↓reduceIte, ↓reduceDIte, hx, bind_ok, label_bytes_effect]
  · have hi : ¬ i < Slice.len labels := by scalar_tac
    simp only [hi, h, ↓reduceIte, ↓reduceDIte]

theorem uncompressed_loop_effect (labels : Slice fictionet_proto_domain_names.Label)
    (output : Array U8 255#usize) (i used : Usize)
    (hi : i.val ≤ labels.val.length)
    (hvalid : ((labelList labels).drop i.val).all labelOk = true)
    (hbound : used.val + (encodedLabels ((labelList labels).drop i.val)).length < 255) :
    Nonempty (UncompressedLoopOutcome labels output i used) := by
  generalize hk : labels.val.length - i.val = k
  induction k using Nat.strong_induction_on generalizing output i used with
  | _ k ih =>
    by_cases h : i.val < labels.val.length
    · have hd : (labelList labels).drop i.val = labels.val[i.val].octets.val ::
          (labelList labels).drop (i.val + 1) := by
        simp only [labelList]
        rw [← List.map_drop, List.drop_eq_getElem_cons h, List.map_cons, List.map_drop]
      have hv : labelOk labels.val[i.val].octets.val = true ∧
          ((labelList labels).drop (i.val + 1)).all labelOk = true := by
        simpa only [hd, List.all_cons, Bool.and_eq_true] using hvalid
      have hlen : labels.val[i.val].octets.val.length ≤ 63 := by
        simp only [labelOk, decide_eq_true_eq] at hv
        exact hv.1.2
      have hb : used.val + 1 + labels.val[i.val].octets.val.length +
          (encodedLabels ((labelList labels).drop (i.val + 1))).length < 255 := by
        simpa only [hd, encodedLabels_cons, List.length_append, List.length_cons,
          Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hbound
      obtain ⟨w⟩ := write_label_effect labels.val[i.val].octets output used hlen (by omega)
      obtain ⟨j, hj, hjv⟩ := add_one i (by scalar_tac)
      have hjvalid : ((labelList labels).drop j.val).all labelOk = true := by
        simpa only [hjv] using hv.2
      have hjbound : w.last.val + (encodedLabels ((labelList labels).drop j.val)).length < 255 := by
        rw [hjv, w.lastVal]; omega
      obtain ⟨f⟩ := ih (labels.val.length - j.val) (by omega) w.next j w.last (by omega) hjvalid hjbound rfl
      refine ⟨{
        next := f.next
        nextUsed := f.nextUsed
        call := ?_
        usedVal := ?_
        takeEq := ?_
      }⟩
      · rw [fictionet_proto_domain_names.uncompressed_loop, loop]
        dsimp only
        rw [uncompressed_loop_body_effect]
        simp only [h, ↓reduceDIte, w.call, hj, bind_ok, uncurry_apply_pair]
        simpa only [fictionet_proto_domain_names.uncompressed_loop] using f.call
      · rw [hd, encodedLabels_cons]
        simp only [List.length_append, List.length_cons]
        rw [f.usedVal, hjv, w.lastVal]
        omega
      · rw [f.takeEq, w.takeEq, hd, encodedLabels_cons, hjv]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
    · have hz : i.val = labels.val.length := by omega
      have hd : (labelList labels).drop i.val = [] := by
        simp [labelList, hz]
      refine ⟨{
        next := output
        nextUsed := used
        call := ?_
        usedVal := by simp only [hd, encodedLabels_nil, List.length_nil, Nat.add_zero]
        takeEq := by simp only [hd, encodedLabels_nil, List.append_nil]
      }⟩
      rw [fictionet_proto_domain_names.uncompressed_loop, loop]
      simp only [uncompressed_loop_body_effect, h, ↓reduceDIte, bind_ok]

/-- Outcome of `uncompressed`. -/
structure UncompressedOutcome (labels : Slice fictionet_proto_domain_names.Label) where
  answer : Option (Array U8 255#usize × Usize)
  call : fictionet_proto_domain_names.uncompressed labelInst labels = ok answer
  bytesEq : answer.map (fun entry => entry.1.val.take entry.2.val) =
    if nameOk (labelList labels) then some (encodedLabels (labelList labels) ++ [0#u8]) else none
  bound : ∀ output used, answer = some (output, used) → used.val ≤ 255

theorem uncompressed_effect (labels : Slice fictionet_proto_domain_names.Label) :
    Nonempty (UncompressedOutcome labels) := by
  by_cases hv : nameOk (labelList labels) = true
  · have hvalid : (labelList labels).all labelOk = true := by
      simp only [nameOk, Bool.and_eq_true, decide_eq_true_eq] at hv
      exact hv.1
    have hlen : (encodedLabels (labelList labels)).length < 255 := by
      have hs := encodedLabels_length (labelList labels)
      simp only [nameOk, Bool.and_eq_true, decide_eq_true_eq] at hv
      omega
    obtain ⟨u⟩ := uncompressed_loop_effect labels (Array.repeat 255#usize 0#u8) 0#usize 0#usize
      (by simp) (by simpa using hvalid) (by simpa using hlen)
    have hu : u.nextUsed.val = (encodedLabels (labelList labels)).length := by
      simpa using u.usedVal
    have hused : u.nextUsed.val < u.next.val.length := by rw [u.next.property]; scalar_tac
    have hupdate : Array.update u.next u.nextUsed 0#u8 = ok (u.next.set u.nextUsed 0#u8) := by
      have hs := Array.update_spec u.next u.nextUsed 0#u8 hused
      cases hh : Array.update u.next u.nextUsed 0#u8 <;> simp_all
    obtain ⟨last, hl, hlv⟩ := add_one u.nextUsed (by scalar_tac)
    refine ⟨{
      answer := some (u.next.set u.nextUsed 0#u8, last)
      call := ?_
      bytesEq := ?_
      bound := fun _ _ hn => by cases hn; omega
    }⟩
    · rw [fictionet_proto_domain_names.uncompressed, name_valid_effect]
      simp only [hv, ↓reduceIte, bind_ok, u.call]
      change (do let output ← Array.update u.next u.nextUsed 0#u8
                 let n ← u.nextUsed + 1#usize
                 ok (some (output, n))) = ok (some (u.next.set u.nextUsed 0#u8, last))
      rw [hupdate, hl]
      simp only [bind_ok]
    · simp only [Option.map_some, hv, ↓reduceIte, Option.some.injEq, Array.set_val_eq, hlv]
      rw [List.take_add_one, List.getElem?_set_self hused, List.take_set_of_le (Nat.le_refl _)]
      have hp : u.next.val.take u.nextUsed.val = encodedLabels (labelList labels) := by
        simpa using u.takeEq
      rw [hp]
      rfl
  · have hf := Bool.eq_false_iff.mpr hv
    refine ⟨{
      answer := none
      call := by
        rw [fictionet_proto_domain_names.uncompressed, name_valid_effect]
        simp only [hf, Bool.false_eq_true, ↓reduceIte, bind_ok]
      bytesEq := by simp only [Option.map_none, hf, Bool.false_eq_true, ↓reduceIte]
      bound := fun _ _ hn => by cases hn
    }⟩

end DomainNamesProofs.Effect
