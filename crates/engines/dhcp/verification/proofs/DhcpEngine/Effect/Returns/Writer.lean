import DhcpEngine.Effect.Returns.Spill

/-! # The client writer keeps space for the end marker -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpRead DhcpDecode DhcpEncode DhcpWriter

set_option autoImplicit false

namespace DhcpReturns

structure Cursor (w : dhcp.Writer) : Prop where
  plain : w.overload = .None
  room : w.opt_pos.val < w.limit.val

def Writes (act : Result (Bool × dhcp.Writer × Slice U8)) : Prop :=
  ∃ r, act = ok r ∧ Cursor r.2.1

theorem skip_write {w : dhcp.Writer} (h : Cursor w) (out : Slice U8) (b : Bool) :
    Writes (ok (b, w, out)) := ⟨_, rfl, h⟩

theorem put_returns {w : dhcp.Writer} (h : Cursor w) (code : U8) (v out : Slice U8) :
    Writes (put w code v out) := by
  simp only [put, dhcp.Writer.option]
  split
  · rw [bind_ok₃]
    exact skip_write h out false
  split
  · rw [bind_ok₃]
    exact skip_write h out false
  next inside =>
    have empty : core.slice.Slice.is_empty v = ok (decide (v.val.length = 0)) := by
      simp [core.slice.Slice.is_empty]
    have room := h.room
    obtain ⟨last, sub, lv, -⟩ := Library.ok_of_spec
      (Usize.sub_spec (x := w.limit) (y := 1#usize) (by scalar_tac))
    obtain ⟨result, write, le⟩ := spill_returns code v last out w.opt_pos
      (by scalar_tac) (by scalar_tac)
    have file : dhcp.Overload.file w.overload = ok false := by rw [overload_file_eq, h.plain]
    have hsname : dhcp.Overload.sname w.overload = ok false := by rw [overload_sname_eq, h.plain]
    simp only [empty, ← apply_ite ok, bind_ok, sub, write, uncurry,
      file, hsname, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    generalize (if decide (v.val.length = 0) = true then 1#usize else v.len) = target
    by_cases more : result.1 < target <;> simp only [more, ↓reduceIte]
    · exact skip_write h _ false
    · exact ⟨_, rfl, h.plain, lt_of_le_of_lt le (show last.val < w.limit.val by scalar_tac)⟩

theorem start_returns (fx : dhcp.Fixed) (plain : fx.overload = .None)
    (sn fl out : Slice U8) :
    ∃ r, dhcp.Writer.start fx sn fl out = ok r ∧
      ∀ w, r.1 = .Ok w → Cursor w := by
  obtain ⟨res, bytes, wrote, -⟩ := write_fixed_spec fx sn fl out
  rw [dhcp.Writer.start, wrote, bind_ok₂]
  cases res with
  | Err e =>
    simp only [Library.result_branch_err, Library.result_residual_same, bind_ok]
    exact ⟨_, rfl, fun _ h => nomatch h⟩
  | Ok u =>
    cases u
    have file : dhcp.Overload.file fx.overload = ok false := by rw [overload_file_eq, plain]
    have hsname : dhcp.Overload.sname fx.overload = ok false := by rw [overload_sname_eq, plain]
    simp only [Library.result_branch_ok, bind_ok, ← apply_ite ok]
    generalize (if bytes.len > dhcp.MAX_MESSAGE then dhcp.MAX_MESSAGE else bytes.len) = limit
    split
    · exact ⟨_, rfl, fun _ h => nomatch h⟩
    next h =>
      simp only [file, hsname, bind_ok, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, rfl, ?_⟩
      intro w hw
      cases core.result.Result.Ok.inj hw
      exact ⟨plain, by dsimp only; scalar_tac⟩

theorem finish_returns {w : dhcp.Writer} (h : Cursor w) (n : Usize) (out : Slice U8) :
    Returns (dhcp.Writer.finish w n out) := by
  simp only [dhcp.Writer.finish]
  split
  · exact ⟨_, rfl⟩
  split
  · exact ⟨_, rfl⟩
  obtain ⟨x, back, hmut, facts⟩ := slice_index_mut_ok out w.opt_pos (by scalar_tac)
  have len : (back 255#u8).val.length = out.val.length := by
    have eq : (back 255#u8).val = out.val.set w.opt_pos.val 255#u8 := by grind only
    rw [eq, List.length_set]
  obtain ⟨total, ht, tv⟩ := Library.ok_of_spec
    (Usize.add_spec (x := w.opt_pos) (y := 1#usize) (by scalar_tac))
  have file : dhcp.Overload.file w.overload = ok false := by rw [overload_file_eq, h.plain]
  have hsname : dhcp.Overload.sname w.overload = ok false := by rw [overload_sname_eq, h.plain]
  simp only [hmut, bind_ok, uncurry_apply_pair, ht, file, hsname, Bool.false_eq_true, ↓reduceIte]
  split
  · split
    · exact ⟨_, rfl⟩
    obtain ⟨s, undo, edit, -⟩ :=
      DhcpValues.range_index_mut (back 255#u8) total n (by scalar_tac) (by scalar_tac)
    obtain ⟨s1, fill, -⟩ := slice_fill_ok s 0#u8
    rw [edit, bind_ok₂, fill, bind_ok]
    exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

end DhcpReturns
