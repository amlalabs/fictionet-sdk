module

public import DomainNamesProofs.Lemmas.Proofs
public import DomainNamesProofs.Lemmas.EncodingFacts

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open fictionet_proto_domain_names

namespace DomainNameEncoding

set_option backward.isDefEq.respectTransparency false

local notation "labelInst" => fictionet_proto_domain_names.Label.Insts.Fictionet_proto_domain_namesLabelBytes

theorem write_label_spec (label : Slice U8) (output : Array U8 255#usize) (start : Usize)
    (hlen : label.val.length ≤ 63) (hbound : start.val + 1 + label.val.length ≤ 255) :
    ∃ last next, fictionet_proto_domain_names.write_label label output start = ok (last, next) ∧
      last.val = start.val + 1 + label.val.length ∧
      next.val.take last.val = output.val.take start.val ++ [Wire.byte label.val.length] ++ label.val := by
  have hstart : start.val < output.val.length := by rw [output.property]; scalar_tac
  have hheader : UScalar.cast .U8 (Slice.len label) = Wire.byte label.val.length := by
    apply UScalar.eq_of_val_eq
    simp only [UScalar.cast_val_eq, Slice.len, Wire.byte_val]
    rfl
  have hupdate : Array.update output start (Wire.byte label.val.length) =
      ok (output.set start (Wire.byte label.val.length)) := by
    have hs := Array.update_spec output start (Wire.byte label.val.length) hstart
    cases he : Array.update output start (Wire.byte label.val.length) <;> simp_all
  obtain ⟨body, hb, hbv⟩ : ∃ body, start + 1#usize = ok body ∧ body.val = start.val + 1 := by
    have hs := Usize.add_spec (x := start) (y := 1#usize) (by scalar_tac)
    cases he : start + 1#usize <;> simp_all
  obtain ⟨last, hl, hlv⟩ : ∃ last, body + Slice.len label = ok last ∧
      last.val = body.val + label.val.length := by
    have hs := Usize.add_spec (x := body) (y := Slice.len label) (by scalar_tac)
    cases he : body + Slice.len label <;> simp_all
  let changed := output.set start (Wire.byte label.val.length)
  have hslice := Array.index_mut_SliceIndexRangeUsizeSlice.step changed
    { start := body, «end» := last } (by scalar_tac) (by scalar_tac)
  obtain ⟨slice, back, hs, hsv, hsl, hback⟩ : ∃ slice back,
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) changed
        { start := body, «end» := last } = ok (slice, back) ∧
      slice.val = changed.val.slice body.val last.val ∧
      slice.val.length = last.val - body.val ∧
      ∀ s', (back s').val = changed.val.setSlice! body.val s'.val := by
    cases he : core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) changed
        { start := body, «end» := last } <;> simp_all
    rename_i pair
    rcases pair with ⟨slice, back⟩
    exact ⟨slice, back, rfl, hslice⟩
  have hcopy : core.slice.Slice.copy_from_slice core.marker.CopyU8 slice label = ok label := by
    have hp := core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 slice label (by
      simp only [Slice.length]; omega)
    cases he : core.slice.Slice.copy_from_slice core.marker.CopyU8 slice label <;> simp_all
  refine ⟨last, back label, ?_, by omega, ?_⟩
  · simp only [fictionet_proto_domain_names.write_label, lift, bind_ok, hheader, hupdate, hb, hl,
      show output.set start (Wire.byte label.val.length) = changed from rfl, hs]
    change (do let s ← core.slice.Slice.copy_from_slice core.marker.CopyU8 slice label
               ok (last, back s)) = ok (last, back label)
    rw [hcopy]
    simp only [bind_ok]
  · rw [hback]
    have hcl : changed.val.length = 255 := by rw [changed.property]; rfl
    have htake : changed.val.take body.val = output.val.take start.val ++ [Wire.byte label.val.length] := by
      simp only [changed, Array.set_val_eq, hbv]
      rw [List.take_add_one, List.getElem?_set_self hstart, List.take_set_of_le (Nat.le_refl _)]
      rfl
    have hwrite : changed.val.setSlice! body.val label.val =
        (changed.val.take body.val ++ label.val) ++ changed.val.drop last.val := by
      simp only [List.setSlice!, hcl,
        show min label.val.length (255 - body.val) = label.val.length by omega,
        List.take_length, ← hlv, List.append_assoc]
    have hp : (changed.val.take body.val ++ label.val).length = last.val := by
      simp only [List.length_append, List.length_take, hcl,
        Nat.min_eq_left (by omega : body.val ≤ 255)]
      exact hlv.symm
    rw [hwrite, ← hp, List.take_left, htake]

theorem uncompressed_loop_body_spec (labels : Slice fictionet_proto_domain_names.Label)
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
    simp only [hi, h, ↓reduceIte, ↓reduceDIte, hx, bind_ok, DomainNameProofs.label_bytes_spec]
  · have hi : ¬ i < Slice.len labels := by scalar_tac
    simp only [hi, h, ↓reduceIte, ↓reduceDIte]

theorem uncompressed_loop_spec (labels : Slice fictionet_proto_domain_names.Label)
    (output : Array U8 255#usize) (i used : Usize)
    (hi : i.val ≤ labels.val.length)
    (hvalid : ((DomainNameProofs.nameView labels).drop i.val).all DomainNames.labelValid = true)
    (hbound : used.val + (DomainNameEncodingFacts.encoded
      ((DomainNameProofs.nameView labels).drop i.val)).length < 255) :
    ∃ next nextUsed, fictionet_proto_domain_names.uncompressed_loop labelInst labels output i used = ok (next, nextUsed) ∧
      nextUsed.val = used.val + (DomainNameEncodingFacts.encoded
        ((DomainNameProofs.nameView labels).drop i.val)).length ∧
      next.val.take nextUsed.val = output.val.take used.val ++
        DomainNameEncodingFacts.encoded ((DomainNameProofs.nameView labels).drop i.val) := by
  generalize hk : labels.val.length - i.val = k
  induction k using Nat.strong_induction_on generalizing output i used with
  | _ k ih =>
    rw [fictionet_proto_domain_names.uncompressed_loop, loop]
    simp only []
    rw [uncompressed_loop_body_spec]
    by_cases h : i.val < labels.val.length
    · simp only [h, ↓reduceDIte]
      have hd : (DomainNameProofs.nameView labels).drop i.val = labels.val[i.val].octets.val ::
          (DomainNameProofs.nameView labels).drop (i.val + 1) := by
        simp only [DomainNameProofs.nameView]
        rw [← List.map_drop, List.drop_eq_getElem_cons h, List.map_cons, List.map_drop]
      have hv : DomainNames.labelValid labels.val[i.val].octets.val = true ∧
          ((DomainNameProofs.nameView labels).drop (i.val + 1)).all DomainNames.labelValid = true := by
        simpa only [hd, List.all_cons, Bool.and_eq_true] using hvalid
      have hlen : labels.val[i.val].octets.val.length ≤ 63 := by
        simp only [DomainNames.labelValid, Bool.and_eq_true, decide_eq_true_eq] at hv
        exact hv.1.2
      have hb : used.val + 1 + labels.val[i.val].octets.val.length +
          (DomainNameEncodingFacts.encoded ((DomainNameProofs.nameView labels).drop (i.val + 1))).length < 255 := by
        simpa only [hd, DomainNameEncodingFacts.encoded_cons, List.length_append,
          List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hbound
      obtain ⟨n, next, hw, hnv, hp⟩ := write_label_spec labels.val[i.val].octets output used hlen (by omega)
      obtain ⟨j, hj, hjv⟩ : ∃ j, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
        have hs := Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac)
        cases he : i + 1#usize <;> simp_all
      have hjvalid : ((DomainNameProofs.nameView labels).drop j.val).all DomainNames.labelValid = true := by
        simpa only [hjv] using hv.2
      have hjbound : n.val + (DomainNameEncodingFacts.encoded
          ((DomainNameProofs.nameView labels).drop j.val)).length < 255 := by
        rw [hjv, hnv]
        omega
      obtain ⟨final, finalUsed, hf, hfv, hfp⟩ :=
        ih (labels.val.length - j.val) (by omega) next j n (by omega) hjvalid hjbound rfl
      refine ⟨final, finalUsed, ?_, ?_, ?_⟩
      · simp only [hw, hj, bind_ok, uncurry_apply_pair]
        simpa only [fictionet_proto_domain_names.uncompressed_loop] using hf
      · rw [hd, DomainNameEncodingFacts.encoded_cons]
        simp only [List.length_append, List.length_cons]
        rw [hfv, hjv, hnv]
        omega
      · rw [hfp, hp, hd, DomainNameEncodingFacts.encoded_cons, hjv]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
    · have hz : i.val = labels.val.length := by omega
      have hd : (DomainNameProofs.nameView labels).drop i.val = [] := by
        simp [DomainNameProofs.nameView, hz]
      refine ⟨output, used, by simp only [h, ↓reduceDIte, bind_ok], ?_, ?_⟩ <;>
        simp only [hd, DomainNameEncodingFacts.encoded_nil, List.length_nil, Nat.add_zero, List.append_nil]

theorem uncompressed_spec (labels : Slice fictionet_proto_domain_names.Label) :
    ∃ answer, fictionet_proto_domain_names.uncompressed labelInst labels = ok answer ∧
      answer.map (fun entry => entry.1.val.take entry.2.val) =
        DomainNames.uncompressed (DomainNameProofs.nameView labels) ∧
      ∀ output used, answer = some (output, used) → used.val ≤ 255 := by
  rw [fictionet_proto_domain_names.uncompressed, DomainNameProofs.name_valid_spec]
  by_cases hv : DomainNames.nameValid (DomainNameProofs.nameView labels) = true
  · have hvalid : (DomainNameProofs.nameView labels).all DomainNames.labelValid = true := by
      simp only [DomainNames.nameValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      exact hv.1
    have hlen : (DomainNameEncodingFacts.encoded (DomainNameProofs.nameView labels)).length < 255 := by
      have hs := DomainNameEncodingFacts.encoded_wire_length (DomainNameProofs.nameView labels)
      simp only [DomainNames.nameValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      omega
    obtain ⟨next, used, he, huv, hprefix⟩ := uncompressed_loop_spec labels
      (Array.repeat 255#usize 0#u8) 0#usize 0#usize (by simp) (by simpa using hvalid) (by simpa using hlen)
    have hu : used.val = (DomainNameEncodingFacts.encoded (DomainNameProofs.nameView labels)).length := by
      simpa using huv
    have hused : used.val < next.val.length := by rw [next.property]; scalar_tac
    have hupdate : Array.update next used 0#u8 = ok (next.set used 0#u8) := by
      have hs := Array.update_spec next used 0#u8 hused
      cases hh : Array.update next used 0#u8 <;> simp_all
    obtain ⟨last, hl, hlv⟩ : ∃ last, used + 1#usize = ok last ∧ last.val = used.val + 1 := by
      have hs := Usize.add_spec (x := used) (y := 1#usize) (by scalar_tac)
      cases hh : used + 1#usize <;> simp_all
    refine ⟨some (next.set used 0#u8, last), ?_, ?_, ?_⟩
    · simp only [hv, ↓reduceIte, bind_ok, he]
      change (do let output ← Array.update next used 0#u8
                 let n ← used + 1#usize
                 ok (some (output, n))) = ok (some (next.set used 0#u8, last))
      rw [hupdate, hl]
      simp only [bind_ok]
    · simp only [Option.map_some, DomainNames.uncompressed, hv, ↓reduceIte, Option.some.injEq,
        Array.set_val_eq, hlv]
      rw [List.take_add_one, List.getElem?_set_self hused, List.take_set_of_le (Nat.le_refl _)]
      have hp : next.val.take used.val = DomainNameEncodingFacts.encoded (DomainNameProofs.nameView labels) := by
        simpa using hprefix
      rw [hp]
      rfl
    · intro output n hn
      cases hn
      omega
  · have hf := Bool.eq_false_iff.mpr hv
    refine ⟨none, by simp only [hf, Bool.false_eq_true, ↓reduceIte, bind_ok], ?_, ?_⟩
    · simp only [Option.map_none, DomainNames.uncompressed, hf, Bool.false_eq_true, ↓reduceIte]
    · intro output used hn
      cases hn

#print axioms uncompressed_spec

end DomainNameEncoding
