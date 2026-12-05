import Http2Proofs.Effect.Header
import CodecMeaning.Emit

/-! # Pure effect lemma for `PutFrame::emit`

Owns `PutFrame::emit`: given a `PutFrame` whose header and fields start at 0
with at most 8 field bytes and enough room in `out`, `emit` writes header,
fixed fields, content, and padding in order and reports completion.
No RFC specifications are imported here. -/

open Aeneas Aeneas.Std Result fictionet_proto_http2

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace ProtoHttp2

/-- Outcome of one complete emit call into a slice with enough room. -/
structure WritesAllOut {S : Type} (I : fictionet_codec.emit.Emit S) (e : S) (W : List U8) (out : Slice U8) where
  n : Usize
  e' : S
  out' : Slice U8
  call : I.emit e out = ok ((n, true), e', out')
  lenEq : n.val = W.length
  outEq : out'.val = W ++ out.val.drop W.length

theorem writes_all {S : Type} {I : fictionet_codec.emit.Emit S} {e : S} {W : List U8}
    (h : CodecMeaning.Writes I e W) (out : Slice U8) (hr : W.length ≤ out.val.length) :
    Nonempty (WritesAllOut I e W out) := by
  have hst := h.step out
  cases hst with | intro n hst =>
  cases hst with | intro done hst =>
  cases hst with | intro e' hst =>
  cases hst with | intro out' hbody =>
  have h1 : I.emit e out = ok ((n, done), e', out') := by tauto
  have h2 : n.val = min out.val.length W.length := by tauto
  have h3 : out'.val = W.take n.val ++ out.val.drop n.val := by tauto
  have h4 : done = true ↔ n.val = W.length := by tauto
  have hn : n.val = W.length := by rw [h2]; omega
  have hd : done = true := h4.mpr hn
  subst hd
  refine ⟨{ n := n, e' := e', out' := out', call := h1, lenEq := hn, outEq := ?_ }⟩
  rw [h3, hn, List.take_of_length_le (le_refl _)]

theorem get_range_eq (s : Slice U8) (a b : Usize) (h : a ≤ b ∧ b.val ≤ s.length) :
    core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8) s
        (core.ops.range.Range.mk a b) =
      ok (some (Slice.from (s.val.slice a.val b.val) (by scalar_tac))) := by
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get, h, and_self,
    ↓reduceIte]

theorem putFrame_emit (e : http2.PutFrame) (hha : e.header.at.val = 0) (hat : e.at.val = 0)
    (hlen : e.len.val ≤ 8) (out : Slice U8)
    (hroom : 9 + e.len.val + e.content.rest.val.length + e.padding.rest.val.length ≤ out.val.length) :
    ∃ n e' out', http2.PutFrame.Insts.Fictionet_codecEmitEmit.emit e out = ok ((n, true), e', out') ∧
      out'.val.take n.val = e.header.bytes.val ++ e.fields.val.take e.len.val ++
        e.content.rest.val ++ e.padding.rest.val := by
  cases e with | mk hdr fields len at_ content padding =>
  cases hdr with | mk hb ha =>
  simp only at hha hat hlen hroom ⊢
  have ha0 : ha = 0#usize := UScalar.eq_of_val_eq hha
  have hat0 : at_ = 0#usize := UScalar.eq_of_val_eq hat
  subst ha0 hat0
  have hb9 : hb.val.length = 9 := by simp
  obtain ⟨w1⟩ := writes_all
    (CodecMeaning.putArray_writes hb (fictionet_codec.emit.PutArray.mk hb 0#usize) rfl) out (by omega)
  have he1' : fictionet_codec.emit.PutArray.Insts.Fictionet_codecEmitEmit.emit
      (fictionet_codec.emit.PutArray.mk hb 0#usize) out = ok ((w1.n, true), w1.e', w1.out') := w1.call
  have hfl : fields.val.length = 8 := by simp
  have hget := get_range_eq (Array.to_slice fields) 0#usize len
    ⟨by scalar_tac, by rw [Array.length_to_slice]; scalar_tac⟩
  generalize hx : (Slice.from (List.slice (0#usize).val len.val (Array.to_slice fields).val)
    (by scalar_tac) : Slice U8) = x at hget
  have hxv : x.val = fields.val.take len.val := by
    rw [← hx] <;> simp [List.slice, Array.val_to_slice]
  have hr1 : w1.n.val ≤ w1.out'.val.length := by rw [w1.lenEq, w1.outEq]; simp
  have hrm1 := CodecMeaning.room_eq w1.out' w1.n hr1
  cases hrm1 with | intro rest1 hrm1 =>
  cases hrm1 with | intro back1 hrm1 =>
  obtain ⟨hroom1, hrest1, hback1⟩ := hrm1
  have hrest1l : rest1.val.length = out.val.length - 9 := by
    rw [hrest1, w1.lenEq, w1.outEq, hb9]; simp <;> omega
  obtain ⟨w2⟩ := writes_all
    (CodecMeaning.putBytes_writes x (fictionet_codec.emit.PutBytes.mk x) rfl) rest1
    (by rw [hxv, hrest1l]; simp; omega)
  have he2' : fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit.emit
      (fictionet_codec.emit.PutBytes.mk x) rest1 = ok ((w2.n, true), w2.e', w2.out') := w2.call
  suffices key : http2.PutFrame.Insts.Fictionet_codecEmitEmit.emit
      (http2.PutFrame.mk (fictionet_codec.emit.PutArray.mk hb 0#usize) fields len 0#usize content padding) out
      ⦃ r e' out' =>
        r.2 = true ∧ out'.val.take r.1.val = hb.val ++ fields.val.take len.val ++
          content.rest.val ++ padding.rest.val ⦄ by
    obtain ⟨⟨⟨n, d⟩, e', out'⟩, h1, h2, h3⟩ := Library.ok_of_spec key
    simp only at h2 h3
    subst h2
    exists n, e', out'
  unfold http2.PutFrame.Insts.Fictionet_codecEmitEmit.emit
  step with spec_of_eq he1' as ⟨nd, pa', o1, h1⟩
  rename_i hpa ho1
  subst h1 hpa ho1
  step*
  subst s_post
  step with spec_of_eq hget as ⟨o, ho⟩
  subst ho
  step as ⟨s1, hs1⟩
  step as ⟨f1, hf1⟩
  simp only [core.option.Option.unwrap_or] at hf1
  subst hf1
  step with spec_of_eq (CodecMeaning.putBytes_new _) as ⟨pb, hpb⟩
  subst hpb
  step with spec_of_eq hroom1 as ⟨s2, rb, hs2, hrb⟩
  subst hs2 hrb
  step with spec_of_eq he2' as ⟨cd, pbx', s3', hcd⟩
  rename_i hpbx hs3'
  subst hcd hpbx hs3'
  step*
  step with spec_of_eq (lift_eq _) as ⟨i, hi⟩
  step with spec_of_eq (lift_eq _) as ⟨u1, hu1⟩
  have hmb := max_big
  have hf1l : f1.val.length = len.val := by rw [hxv]; simp; omega
  have hu1v : u1.val = 9 + len.val := by
    rw [hu1, sat_add_val _ _ (by rw [w1.lenEq, hb9, w2.lenEq, hf1l]; omega), w1.lenEq, hb9, w2.lenEq, hf1l]
  have hs3l : w2.out'.val.length = s2.val.length := by rw [w2.outEq]; simp; omega
  have hrb : (rb w2.out').val = hb.val ++ fields.val.take len.val ++ s2.val.drop len.val := by
    rw [hback1 w2.out' hs3l, w2.outEq, w1.outEq, w1.lenEq, List.take_left, hf1l, hxv, List.append_assoc]
  step*
  have hrbl : (rb w2.out').val.length = out.val.length := by rw [hrb]; simp; omega
  have hrm2 := CodecMeaning.room_eq (rb w2.out') u1 (by rw [hu1v, hrbl]; omega)
  cases hrm2 with | intro s4 hrm2 =>
  cases hrm2 with | intro rb1 hrm2 =>
  obtain ⟨hroom2, hs4, hback2⟩ := hrm2
  step with spec_of_eq hroom2 as ⟨s4', rb1', h4a, h4b⟩
  subst h4a h4b
  have hs4v : s4'.val = s2.val.drop len.val := by
    rw [hs4, hrb, hu1v]
    rw [show 9 + len.val = (hb.val ++ List.take len.val fields.val).length by simp [hb9]; omega]
    simp only [List.drop_left]
  have hs4l : s4'.val.length = out.val.length - 9 - len.val := by rw [hs4v]; simp; omega
  obtain ⟨w3⟩ := writes_all
    (CodecMeaning.putBytes_writes content.rest content rfl) s4' (by rw [hs4l]; omega)
  have he3' : fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit.emit content s4' =
      ok ((w3.n, true), w3.e', w3.out') := w3.call
  step with spec_of_eq he3' as ⟨cd2, pb1', s5', h5a⟩
  rename_i h5b h5c
  subst h5a h5b h5c
  step with spec_of_eq (lift_eq _) as ⟨u2, hu2⟩
  have hol : out.val.length ≤ Usize.max := out.property
  have hu2v : u2.val = 9 + len.val + content.rest.val.length := by
    rw [hu2, sat_add_val _ _ (by rw [hu1v, w3.lenEq]; omega), hu1v, w3.lenEq]
  step*
  have hs5l : w3.out'.val.length = s4'.val.length := by
    rw [w3.outEq, List.length_append, List.length_drop]; omega
  have hrb1 : (rb1' w3.out').val = hb.val ++ fields.val.take len.val ++ content.rest.val ++
      s4'.val.drop content.rest.val.length := by
    rw [hback2 w3.out' hs5l, w3.outEq, hrb, hu1v]
    rw [show 9 + len.val = (hb.val ++ List.take len.val fields.val).length by simp [hb9]; omega]
    rw [List.take_left]
    simp only [List.append_assoc]
  have hrb1l : (rb1' w3.out').val.length = out.val.length := by rw [hrb1]; simp; omega
  have hrm3 := CodecMeaning.room_eq (rb1' w3.out') u2 (by rw [hu2v, hrb1l]; omega)
  cases hrm3 with | intro s6 hrm3 =>
  cases hrm3 with | intro rb2 hrm3 =>
  obtain ⟨hroom3, hs6, hback3⟩ := hrm3
  step with spec_of_eq hroom3 as ⟨s6', rb2', h6a, h6b⟩
  subst h6a h6b
  have hs6v : s6'.val = s4'.val.drop content.rest.val.length := by
    rw [hs6, hrb1, hu2v]
    rw [show 9 + len.val + content.rest.val.length =
      (hb.val ++ List.take len.val fields.val ++ content.rest.val).length by simp [hb9]; omega]
    simp only [List.drop_left]
  have hs6l : s6'.val.length = out.val.length - 9 - len.val - content.rest.val.length := by
    rw [hs6v]; simp; omega
  obtain ⟨w4⟩ := writes_all
    (CodecMeaning.putBytes_writes padding.rest padding rfl) s6' (by rw [hs6l]; omega)
  have he4' : fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit.emit padding s6' =
      ok ((w4.n, true), w4.e', w4.out') := w4.call
  step with spec_of_eq he4' as ⟨cd3, pb2', s7', h7a⟩
  rename_i h7b h7c
  subst h7a h7b h7c
  step with spec_of_eq (lift_eq _) as ⟨i1, hi1⟩
  have hi1v : i1.val = 9 + len.val + content.rest.val.length + padding.rest.val.length := by
    rw [hi1, sat_add_val _ _ (by rw [hu2v, w4.lenEq]; omega), hu2v, w4.lenEq]
  have hs7l : w4.out'.val.length = s6'.val.length := by
    rw [w4.outEq, List.length_append, List.length_drop]; omega
  rw [hback3 w4.out' hs7l, w4.outEq, hrb1, hu2v, hi1v]
  rw [show 9 + len.val + content.rest.val.length =
    (hb.val ++ List.take len.val fields.val ++ content.rest.val).length by simp [hb9]; omega]
  rw [List.take_left]
  rw [show (hb.val ++ List.take len.val fields.val ++ content.rest.val).length +
      padding.rest.val.length =
    (hb.val ++ List.take len.val fields.val ++ content.rest.val ++ padding.rest.val).length by
      simp only [List.length_append]]
  rw [← List.append_assoc, List.take_left]

end ProtoHttp2
