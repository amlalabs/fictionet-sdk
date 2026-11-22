import ProtoHttp2Read
import Library

/-! # The frame writer, step by step

What the translated `Frame::emitter` does on each frame: the Pad Length
octet and padding (`emit_padding`), the fixed fields (`emit_payload`), the
header (`finish_emitter`), and what the `PutFrame` it builds writes. Nothing
here is about RFC 9113 yet: this is the writer's own behaviour, read off its
translation. -/

open Aeneas Aeneas.Std Result fictionet_proto_http2

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace ProtoHttp2

/-! ## Spans of the storage -/

/-- Whether a span lies inside the octets `b`. -/
def Inside (s : fictionet_codec.parse.Span) (b : List U8) : Prop :=
  s.start.val ≤ s.end.val ∧ s.end.val ≤ b.length

instance (s : fictionet_codec.parse.Span) (b : List U8) : Decidable (Inside s b) := by
  unfold Inside; infer_instance

/-- The octets of `b` a span names. -/
def bytesOf (s : fictionet_codec.parse.Span) (b : List U8) : List U8 :=
  (b.drop s.start.val).take (s.end.val - s.start.val)

theorem span_of_eq (s : fictionet_codec.parse.Span) (st : Slice U8) :
    ∃ o, fictionet_codec.parse.Span.of s st = ok o ∧
      match o with
      | some v => Inside s st.val ∧ v.val = bytesOf s st.val
      | none => ¬ Inside s st.val := by
  unfold fictionet_codec.parse.Span.of
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get]
  by_cases h : s.start ≤ s.end ∧ s.end ≤ Slice.length st
  · simp only [h, and_self, ↓reduceIte]
    refine ⟨_, rfl, ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := h
      constructor <;> scalar_tac
    · simp [List.slice, bytesOf]
  · simp only [h, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    rintro ⟨h1, h2⟩
    apply h
    constructor <;> scalar_tac

theorem bytesOf_length (s : fictionet_codec.parse.Span) (b : List U8) (h : Inside s b) :
    (bytesOf s b).length = s.end.val - s.start.val := by
  unfold bytesOf
  obtain ⟨h1, h2⟩ := h
  simp
  omega

/-! ## The padding check -/

theorem iter_next_some (sl : Slice U8) (i : Nat) (hi : i < sl.val.length) :
    core.slice.iter.IteratorSliceIter.next ⟨sl, i⟩ = ok (some (sl.val[i]'hi), ⟨sl, i + 1⟩) := by
  have : i < sl.len.val := by simpa [Slice.len] using hi
  simp only [core.slice.iter.IteratorSliceIter.next, this, ↓reduceDIte]
  rfl

theorem padding_loop (sl : Slice U8) : ∀ (n i : Nat) (acc : Bool), sl.val.length - i = n →
    http2.Frame.emit_padding_loop ⟨sl, i⟩ acc =
      ok (acc || (sl.val.drop i).any (fun b => b != 0#u8)) := by
  intro n
  induction n with
  | zero =>
    intro i acc hn
    rw [http2.Frame.emit_padding_loop]
    have : ¬ i < sl.len.val := by simp [Slice.len]; omega
    simp only [core.slice.iter.IteratorSliceIter.next, this, ↓reduceDIte, bind_ok]
    have hd : sl.val.drop i = [] := by simp; omega
    simp [hd]
  | succ n ih =>
    intro i acc hn
    rw [http2.Frame.emit_padding_loop]
    have hi : i < sl.val.length := by omega
    rw [iter_next_some sl i hi, bind_ok]
    show http2.Frame.emit_padding_loop ⟨sl, i + 1⟩ (acc || sl.val[i] != 0#u8) = _
    rw [ih (i + 1) _ (by omega)]
    rw [List.drop_eq_getElem_cons hi]
    simp only [List.any_cons, Bool.or_assoc]

/-! ## The fixed fields -/

theorem get_mut_range_spec (s : Slice U8) (r : core.ops.range.Range Usize)
    (h : r.start ≤ r.end ∧ r.end.val ≤ s.length) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) s r ⦃ o back =>
      ∃ out : Slice U8, o = some out ∧ out.val.length = r.end.val - r.start.val ∧
        ∀ t : Slice U8, t.val.length = r.end.val - r.start.val →
          (back (some t)).val = s.val.setSlice! r.start.val t.val ⦄ := by
  simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeUsizeSlice.get_mut, h,
    and_self, ↓reduceIte, WP.spec_ok]
  refine ⟨_, rfl, ?_, fun t ht => ?_⟩
  · simp [List.slice]; scalar_tac
  · simp only
    rw [dite_eq_left_of_eq_true (by simp; scalar_tac)]
    simp

theorem take_setSlice (l d : List U8) (a : Nat) (h : a + d.length ≤ l.length) :
    (l.setSlice! a d).take (a + d.length) = l.take a ++ d := by
  unfold List.setSlice!
  have hm : min d.length (l.length - a) = d.length := by omega
  simp only [hm, List.take_of_length_le (Nat.le_refl d.length)]
  have ha : (l.take a).length = a := by simp; omega
  rw [List.append_assoc, List.take_append, ha, List.take_of_length_le (by omega),
    Nat.add_sub_cancel_left, List.take_append, List.take_of_length_le (le_refl _), Nat.sub_self,
    List.take_zero, List.append_nil]

theorem put_fields_spec (fields : Std.Array U8 8#usize) (len : Usize) (bytes : Slice U8)
    (h : len.val + bytes.val.length ≤ 8) :
    http2.put_fields fields len bytes ⦃ r fields' N =>
      r = .Ok () ∧ N.val = len.val + bytes.val.length ∧
      fields'.val.take N.val = fields.val.take len.val ++ bytes.val ⦄ := by
  unfold http2.put_fields
  step as ⟨o, ho⟩
  rcases o with _ | z
  · simp only at ho; scalar_tac
  · obtain ⟨-, hz, -⟩ := ho
    have hzl : z.val = len.val + bytes.val.length := by rw [hz]; simp [Slice.len]
    simp only [ok_or_some]
    step*
    step with get_mut_range_spec as ⟨o1, back, out, ho1, hol, hback⟩
    subst ho1
    have hvz : val.val = z.val := by simp_all
    step*
    · scalar_tac
    · have hbl : bytes.val.length = val.val - len.val := by omega
      refine ⟨by omega, ?_⟩
      rw [output1_post, to_slice_mut_back_post, Array.from_slice_val _ _ (by
        rw [hback bytes hbl, List.length_setSlice!, s_post]; simp), hback bytes hbl, s_post, hvz, hzl]
      exact take_setSlice _ _ _ (by simp; omega)

/-! ## The Pad Length octet and the padding -/

/-- The padding span of a payload that can be padded (DATA, HEADERS,
PUSH_PROMISE), `none` for the others. -/
def padSpanOf : http2.Payload → Option (Option fictionet_codec.parse.Span)
  | .Data _ p => some p
  | .Headers _ _ p => some p
  | .PushPromise _ _ p => some p
  | _ => none

/-- What `emit_padding` accepts, from the storage `st`: the fixed fields so
far (the Pad Length octet) and the padding, or `none` for a refusal. -/
def padN (f : http2.Frame) (st : List U8) : Option (List U8 × List U8) :=
  match padSpanOf f.payload with
  | none => some ([], [])
  | some p =>
    if p.isSome = bitN f.flags.val 3 then
      match p with
      | none => some ([], [])
      | some sp =>
        if Inside sp st then
          if 255 < (bytesOf sp st).length then none
          else if (bytesOf sp st).any (fun b => b != 0#u8) then none
          else some ([u8 (bytesOf sp st).length], bytesOf sp st)
        else none
    else none

theorem empty_index_eq :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8))
      (Std.Array.empty U8) () = ok (Array.to_slice (Std.Array.empty U8)) := rfl

theorem empty_arr_val : (Std.Array.empty U8).val = [] := by
  simp [Std.Array.empty]

theorem empty_val : (Array.to_slice (Std.Array.empty U8)).val = [] := by
  simp [Array.val_to_slice, Std.Array.empty]

theorem u8_max_usize : core.convert.num.FromUsizeU8.from core.num.U8.MAX = 255#usize := by
  rw [from_u8_uz]
  apply UScalar.eq_of_val_eq
  rw [uz_val_lt _ (by simp [core.num.U8.MAX, U8.rMax])]
  simp [core.num.U8.MAX, U8.rMax]

theorem emit_padding_spec (f : http2.Frame) (st : Slice U8) (fields : Std.Array U8 8#usize) :
    http2.Frame.emit_padding f st fields 0#usize ⦃ r fields' len =>
      match padN f st.val, r with
      | some (fb, pad), .Ok v => v.val = pad ∧ len.val = fb.length ∧ fields'.val.take len.val = fb
      | none, .Err _ => True
      | _, _ => False ⦄ := by
  obtain ⟨stream, flags, payload⟩ := f
  unfold http2.Frame.emit_padding
  cases payload <;> simp only [padN, padSpanOf]
  all_goals simp only [empty_index_eq, bind_ok, bind_tc_ok]
  all_goals try (simp only [WP.spec_ok, WP.uncurry'_pair]; refine ⟨empty_val, ?_, ?_⟩ <;> simp; done)
  all_goals step as ⟨i, hi⟩
  all_goals rename_i pad _
  all_goals have hi' : i = flags &&& 8#u8 := UScalar.eq_of_val_eq hi
  all_goals subst hi'
  all_goals simp only [bne8]
  all_goals by_cases hb : bitN flags.val 3 = true
  all_goals rcases pad with _ | sp
  all_goals try (simp_all [WP.spec_ok, WP.uncurry'_pair, empty_val, empty_arr_val]; done)
  all_goals simp only [hb, Option.isSome_some, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  all_goals obtain ⟨o, ho, hm⟩ := span_of_eq sp st
  all_goals simp only [ho, bind_ok]
  all_goals rcases o with _ | v
  all_goals try (simp only at hm; simp [hm, ok_or_none, branch_err, residual_err, bind_ok, WP.spec_ok,
    WP.uncurry'_pair]; done)
  all_goals obtain ⟨hin, hv⟩ := hm
  all_goals simp only [ok_or_some, branch_ok, bind_ok, hin, ↓reduceIte, lift, u8_max_usize]
  all_goals have hvl : v.val.length = (bytesOf sp st.val).length := by rw [hv]
  all_goals by_cases hl : 255 < (bytesOf sp st.val).length
  all_goals try (have hgt : v.len > 255#usize := by scalar_tac
                 simp [hgt, hl, WP.spec_ok, WP.uncurry'_pair]; done)
  all_goals have hng : ¬ (v.len > 255#usize) := by scalar_tac
  all_goals have hpl := padding_loop v (v.val.length - 0) 0 false rfl
  all_goals simp only [hng, hl, ↓reduceIte, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    bind_ok, hpl, Bool.false_or, List.drop_zero, hv]
  all_goals by_cases hz : (bytesOf sp st.val).any (fun b => b != 0#u8) = true
  all_goals try (simp [hz, WP.spec_ok, WP.uncurry'_pair]; done)
  all_goals have hcast : UScalar.cast .U8 v.len = u8 (bytesOf sp st.val).length := (by apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq, u8_val]; simp [Slice.len, hvl])
  all_goals simp only [hz, Bool.false_eq_true, ↓reduceIte, hcast]
  all_goals step with put_fields_spec as ⟨r1, fields1, len1, hr1, hlen1, htake⟩
  all_goals subst hr1
  all_goals simp only [Array.val_to_slice, Array.make, List.length_singleton, zero_add,
    List.take_zero, List.nil_append] at hlen1 htake
  all_goals simp only [branch_ok, bind_ok, WP.spec_ok, WP.uncurry'_pair]
  all_goals exact ⟨hv, by rw [hlen1]; rfl, by rw [hlen1] at htake ⊢; exact htake⟩

end ProtoHttp2
