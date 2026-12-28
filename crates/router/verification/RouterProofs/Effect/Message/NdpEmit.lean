import FictionetProtoLink.Groups.ndp_PutMessage_Insts_Fictionet_codecEmitEmit_emit
import Library

/-! # Totality and length preservation of `ndp.PutMessage::emit`

`ndp.PutMessage::emit` terminates unconditionally on every `(pm, out)` and
preserves `out.length`. -/

open Aeneas Aeneas.Std Result fictionet_proto_link

set_option autoImplicit false

namespace RouterProofs.Effect.Message

private theorem slice_get_range_to_spec (s : Slice U8) (n : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8) s { «end» := n } ⦃ o =>
      ∀ sub, o = some sub → n.val ≤ s.length ∧ sub.length = n.val ⦄ := by
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get]
  split
  · rename_i h
    simp only [WP.spec_ok]
    intro sub hsub; cases hsub
    refine ⟨by scalar_tac, ?_⟩
    simp [Slice.length]; scalar_tac
  · simp only [WP.spec_ok]; intro sub hsub; cases hsub

private theorem slice_get_range_from_spec (s : Slice U8) (n : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8) s { start := n } ⦃ _ =>
      True ⦄ := by
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get]
  split <;> simp [WP.spec_ok]

private theorem slice_get_range_spec (s : Slice U8) (a b : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8) s
      { start := a, «end» := b } ⦃ o =>
      ∀ sub, o = some sub → a.val ≤ b.val ∧ b.val ≤ s.length ∧ sub.length = b.val - a.val ⦄ := by
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get]
  split
  · rename_i h
    simp only [WP.spec_ok]
    intro sub hsub; cases hsub
    refine ⟨by scalar_tac, by scalar_tac, ?_⟩
    simp [Slice.length]; scalar_tac
  · simp only [WP.spec_ok]; intro sub hsub; cases hsub

private theorem slice_get_mut_range_to_spec (s : Slice U8) (n : Usize) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8) s { «end» := n } ⦃ r =>
      (∀ sub, r.1 = some sub → n.val ≤ s.length ∧ sub.length = n.val) ∧
      (∀ o', (r.2 o').length = s.length) ⦄ := by
  simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeToUsizeSlice.get_mut]
  split
  · rename_i h
    simp only [WP.spec_ok]
    refine ⟨fun sub hsub => ?_, fun o' => ?_⟩
    · cases hsub
      refine ⟨by scalar_tac, ?_⟩
      simp [Slice.length]; scalar_tac
    · cases o' with
      | none => rfl
      | some x => dsimp only; split <;> simp [Slice.length, List.length_setSlice!]
  · simp [WP.spec_ok]

private theorem emit_room_spec (out : Slice U8) (used : Usize) (h : used.val ≤ out.length) :
    fictionet_codec.emit.room out used ⦃ r =>
      ∀ s1 : Slice U8, s1.length = r.1.length → (r.2 s1).length = out.length ⦄ := by
  have hm : core.cmp.impls.OrdUsize.min used (Slice.len out) = used := by
    simp only [core.cmp.impls.OrdUsize.min]
    split <;> scalar_tac
  have hs : used.val ≤ out.length := h
  have hroom : ∃ rest back, fictionet_codec.emit.room out used = ok (rest, back) ∧
      rest.val = out.val.drop used.val ∧
      ∀ s1 : Slice U8, s1.val.length = rest.val.length →
        (back s1).val = out.val.take used.val ++ s1.val := by
    simp only [fictionet_codec.emit.room, lift, bind_ok, hm, core.slice.Slice.split_at_mut, hs,
      ↓reduceDIte]
    refine ⟨_, _, rfl, by simp, fun s1 hl => ?_⟩
    simp only at hl ⊢
    rw [dite_eq_left_of_eq_true]
    · simp
    · simp [List.splitAt_eq] at hl ⊢
      scalar_tac
  obtain ⟨rest, back, hok, hrest, hback⟩ := hroom
  rw [hok, WP.spec_ok]
  intro s1 hl
  show (back s1).val.length = out.val.length
  rw [hback s1 hl, List.length_append, List.length_take]
  have hrl : rest.val.length = out.val.length - used.val := by rw [hrest, List.length_drop]
  have : s1.val.length = rest.val.length := hl
  omega

private theorem put_bytes_emit_spec (pb : fictionet_codec.emit.PutBytes) (out : Slice U8) :
    fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit.emit pb out ⦃ r =>
      r.2.2.length = out.length ⦄ := by
  unfold fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit.emit
  simp only [lift, bind_ok]
  set count := core.cmp.impls.OrdUsize.min (Slice.len pb.rest) (Slice.len out)
  step with slice_get_range_to_spec pb.rest count as ⟨o, ho⟩
  cases o with
  | none =>
    step as ⟨_, _⟩
  | some now =>
    have hnow_len : now.length = count.val := (ho now rfl).2
    step with slice_get_range_from_spec pb.rest count as ⟨o1⟩
    cases o1 with
    | none =>
      step as ⟨_, _⟩
    | some later =>
      step with slice_get_mut_range_to_spec out count as ⟨o2, back, ho2, hback⟩
      cases o2 with
      | none =>
        dsimp only
        simp only [bind_ok]
        step as ⟨_, _⟩
        exact hback none
      | some toSlice =>
        have hto_len : toSlice.length = count.val := (ho2 toSlice rfl).2
        step with core.slice.Slice.copy_from_slice.step_spec _ toSlice now
          (by rw [hto_len, hnow_len]) as ⟨to1, _⟩
        step as ⟨_, _⟩
        exact hback (some to1)

theorem ndp_put_message_emit_spec (pm : ndp.PutMessage) (out : Slice U8) :
    ndp.PutMessage.Insts.Fictionet_codecEmitEmit.emit pm out ⦃ r =>
      r.2.2.length = out.length ⦄ := by
  unfold ndp.PutMessage.Insts.Fictionet_codecEmitEmit.emit
  simp only [lift, bind_ok]
  set count := core.cmp.impls.OrdUsize.min (core.num.Usize.saturating_sub pm.length pm.at) (Slice.len out)
  set endPos := core.num.Usize.saturating_add pm.at count
  have hcount_le : count.val ≤ out.length := by
    simp only [count, core.cmp.impls.OrdUsize.min]
    split <;> scalar_tac
  step with slice_get_range_spec (Array.to_slice pm.header) pm.at endPos as ⟨o, ho⟩
  step with slice_get_mut_range_to_spec out count as ⟨o1, back, ho1, hback⟩
  have htail : ∀ (out1 : Slice U8), out1.length = out.length →
      (if endPos < pm.length then
        ok ((count, false),
          ({ header := pm.header, length := pm.length, «at» := endPos, options := pm.options } : ndp.PutMessage),
          out1)
      else do
        let (s1, room_back) ← fictionet_codec.emit.room out1 count
        let ((more, done1), pb, s2) ← fictionet_codec.emit.PutBytes.Insts.Fictionet_codecEmitEmit.emit pm.options s1
        ok ((core.num.Usize.saturating_add count more, done1),
          ({ header := pm.header, length := pm.length, «at» := endPos, options := pb } : ndp.PutMessage),
          room_back s2)) ⦃ r =>
        r.2.2.length = out.length ⦄ := by
    intro out1 hout1_len
    by_cases hlt : endPos < pm.length
    · rw [ite_eq_left hlt, WP.spec_ok]; exact hout1_len
    · rw [ite_eq_right hlt]
      step with emit_room_spec out1 count (by omega) as ⟨s1, room_back, hroom_back⟩
      step with put_bytes_emit_spec pm.options s1 as ⟨res, _, s2, hs2_len⟩
      rcases res with ⟨_, _⟩
      simp only [Std.uncurry_apply_pair, WP.spec_ok]
      exact (hroom_back s2 hs2_len).trans hout1_len
  cases o with
  | none =>
    simp only [bind_ok]
    exact htail (back o1) (hback o1)
  | some fromSlice =>
    cases o1 with
    | none =>
      simp only [bind_ok]
      exact htail (back none) (hback none)
    | some toSlice =>
      obtain ⟨hge, hle40, hfrom_len⟩ := ho fromSlice rfl
      have hle40' : endPos.val ≤ 40 := by simpa [Array.length_to_slice] using hle40
      have hend_eq : endPos.val = pm.at.val + count.val := by
        have hsat : endPos.val = min Usize.max (pm.at.val + count.val) :=
          Library.usize_sat_add_val pm.at count
        have hmax_ge : 40 < Usize.max := by scalar_tac
        omega
      have hto_len : toSlice.length = count.val := (ho1 toSlice rfl).2
      step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 toSlice fromSlice
        (by rw [hto_len, hfrom_len, hend_eq]; omega) as ⟨to1, _⟩
      exact htail (back (some to1)) (hback (some to1))

end RouterProofs.Effect.Message
