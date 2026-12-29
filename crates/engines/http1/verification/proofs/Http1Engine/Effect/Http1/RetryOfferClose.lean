import Http1Engine.Effect.Http1.RetryOfferWindow

open Aeneas Aeneas.Std Result fictionet_proto_http1
open Http1EngineLengthBody (Ok bind_eq_ok ok_eq_ok)
open Http1Bridge http1.lines

set_option autoImplicit false

namespace Http1EnginePorts.Offer

variable {H L : Usize} {bd : Bounds} {s t : Scanner} {rs rt : Array Row L} {f : Found}

private theorem narrow {x : Usize} (le : x.val ≤ 4294967295) :
    (UScalar.cast .U32 x : U32).val = x.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by change x.val < 4294967296; omega)

theorem close {bytes lf} (lim : Limits H bd) (scan : Scan H bd s rs)
    (before : s.line.val < lf.val) (cap : lf.val + 1 < H.val)
    (first : s.started = false → lf.val + 1 ≤ bd.max_method.val + bd.max_target.val + 15)
    (run : s.close bytes rs bd lf = ok (f, t, rt)) : After H bd f t rt := by
  have sub := wsub_val lf 1#usize (by scalar_tac)
  have add := wadd_val lf 1#usize (by scalar_tac)
  have rows := scan.raw.more scan.cap
  have past : s.line.val ≤ (core.num.Usize.wrapping_add lf 1#usize).val := by scalar_tac
  simp only [Scanner.close, lift, bind_ok, lim.whole, lim.words, lim.counts,
    Bool.false_eq_true, ↓reduceIte] at run
  iterate 3 obtain ⟨_, _, run⟩ := bind_eq_ok.mp run
  split at run
  · cases ok_eq_ok.mp run
    exact scan.after
  split at run
  · rename_i started
    split at run
    · split at run <;> cases ok_eq_ok.mp run <;> exact ⟨rows, by simp⟩
    obtain ⟨_, _, run⟩ := bind_eq_ok.mp run
    split at run
    · cases ok_eq_ok.mp run
      exact ⟨rows, by simp⟩
    rename_i room
    simp only [Array.to_slice_mut, Http1BridgeLines.set_row_eq, bind_ok] at run
    cases ok_eq_ok.mp run
    apply Scan.after
    have top := lim.narrow
    have step := wadd_val s.count 1#usize (by scalar_tac)
    refine {
      cap := by dsimp; scalar_tac, cursor := le_rfl, cr := by simp,
      first := by simp [started], base := fun _ => scan.base started, raw := ?_ }
    dsimp only
    rw [Array.from_slice_val _ _ (by simp), Slice.from_val, step,
      show rs.to_slice.val = rs.val by simp [Array.to_slice], show (1#usize).val = 1 by rfl]
    apply Raw.store scan.raw (by simp; scalar_tac)
    · exact narrow (by omega)
    · dsimp only
      rw [narrow (by scalar_tac)]
      scalar_tac
    · dsimp only
      rw [narrow (by scalar_tac)]
      scalar_tac
    · simp [Http1BridgeLines.row_EMPTY_eq]
  · rename_i notStarted
    have hs : s.started = false := by simpa using notStarted
    split at run
    · rename_i empty
      obtain ⟨eq, lt⟩ := Bool.and_eq_true _ _ |>.mp empty
      simp only [decide_eq_true_eq, UScalar.lt_equiv, lim.skip] at eq lt
      have inc := wadd_val s.empties 1#usize (by scalar_tac)
      have old := scan.first hs
      cases ok_eq_ok.mp run
      apply Scan.after
      refine {
        raw := scan.raw.more past, cap := by dsimp; scalar_tac, cursor := le_rfl,
        cr := by simp, base := by simp [hs], first := ?_ }
      simp only [inc, add]
      rw [eq] at sub
      scalar_tac
    obtain ⟨w, read, run⟩ := bind_eq_ok.mp run
    obtain ⟨⟨a, _⟩, keep, run⟩ := bind_eq_ok.mp run
    have same : a = w := by split at keep <;> cases ok_eq_ok.mp keep <;> rfl
    subst a
    obtain ⟨o, _, run⟩ := bind_eq_ok.mp run
    cases o <;> cases ok_eq_ok.mp run <;> rw [words read]
    · apply Scan.after
      have := first hs
      exact {
        raw := scan.raw.more past, cap := by dsimp; scalar_tac, cursor := le_rfl,
        cr := by simp, first := by simp, base := by dsimp; scalar_tac }
    · exact ⟨rows, by simp⟩

end Http1EnginePorts.Offer
