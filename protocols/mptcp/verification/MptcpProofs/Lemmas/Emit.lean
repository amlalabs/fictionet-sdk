import MptcpProofs.Lemmas.Decode

/-! # The MPTCP option encoder's buffer

`Encoder` keeps the option it writes in forty octets (`bytes`), how many it
has written (`length`) and how many it has handed out (`at`). `enc l` is the
encoder holding the octets `l`; `put`, `finish` and `emit` are stated on it:
`put` appends (`put_enc`) or refuses when the option would pass forty
octets (`put_full`), `finish` writes the Length octet (`finish_enc`), and
`emit` hands the octets out (`emit_enc`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_mptcp MptcpOptionBytes

namespace MptcpOptionEmit

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-- The encoder holding the octets `l`, none handed out. -/
def enc (l : List U8) : mptcp.Encoder :=
  if h : l.length ≤ 40 then
    { bytes := Std.Array.make 40#usize (l ++ List.replicate (40 - l.length) 0#u8) (by simp; omega),
      length := ⟨BitVec.ofNat 8 l.length⟩,
      «at» := 0#u8 }
  else { bytes := Std.Array.repeat 40#usize 0#u8, length := 0#u8, «at» := 0#u8 }

theorem enc_bytes {l : List U8} (h : l.length ≤ 40) :
    (enc l).bytes.val = l ++ List.replicate (40 - l.length) 0#u8 := by
  simp [enc, h]

theorem enc_length {l : List U8} (h : l.length ≤ 40) : (enc l).length.val = l.length := by
  simp only [enc, h, _root_.dite_true]
  show (BitVec.ofNat 8 l.length).toNat = _
  rw [BitVec.toNat_ofNat]
  omega

theorem enc_at (l : List U8) : (enc l).at = 0#u8 := by
  unfold enc
  split <;> rfl

theorem enc_ext {e : mptcp.Encoder} {l : List U8} (h : l.length ≤ 40)
    (hb : e.bytes.val = l ++ List.replicate (40 - l.length) 0#u8) (hl : e.length.val = l.length)
    (ha : e.at = 0#u8) : e = enc l := by
  rcases e with ⟨b, len, a⟩
  simp only at hb hl ha
  subst ha
  simp only [enc, h, _root_.dite_true, mptcp.Encoder.mk.injEq, and_true]
  refine ⟨Std.Array.ext _ _ (by rw [hb]; simp), ?_⟩
  apply UScalar.eq_of_val_eq
  rw [hl]
  show _ = (BitVec.ofNat 8 l.length).toNat
  rw [BitVec.toNat_ofNat]
  omega

theorem enc_nil : ({ bytes := Std.Array.repeat 40#usize 0#u8, length := 0#u8, «at» := 0#u8 } : mptcp.Encoder) =
    enc [] :=
  enc_ext (by simp) (by simp [Std.Array.repeat_val]) rfl rfl

theorem usize_checked_add_some (x y : Usize) (h : x.val + y.val < 4294967296) :
    Usize.checked_add x y = some (UScalar.ofNatCore (x.val + y.val) (by scalar_tac)) := by
  have spec := Usize.checked_add_bv_spec x y
  cases hAdd : Usize.checked_add x y with
  | none => rw [hAdd] at spec; simp at spec; scalar_tac
  | some result =>
    rw [hAdd] at spec
    exact congrArg some (UScalar.eq_of_val_eq (by simp at spec ⊢; omega))

theorem setSlice_eq (s s' : List U8) (i : Nat) (h : i + s'.length ≤ s.length) :
    s.setSlice! i s' = s.take i ++ s' ++ s.drop (i + s'.length) := by
  simp only [List.setSlice!]
  rw [show min s'.length (s.length - i) = s'.length by omega, List.take_of_length_le (Nat.le_refl _)]

theorem setSlice_append {l xs : List U8} (h : l.length + xs.length ≤ 40) :
    (l ++ List.replicate (40 - l.length) 0#u8).setSlice! l.length xs =
      (l ++ xs) ++ List.replicate (40 - (l ++ xs).length) 0#u8 := by
  rw [setSlice_eq _ _ _ (by simp; omega), List.take_left' rfl, List.drop_append,
    List.drop_replicate]
  simp [Nat.sub_sub]

/-- `put` appends the octets when the option stays within forty. -/
theorem put_enc (l : List U8) (xs : Slice U8) (h : l.length + xs.length ≤ 40) :
    mptcp.Encoder.put (enc l) xs = ok (.Ok (), enc (l ++ xs.val)) := by
  have h40 : l.length ≤ 40 := by omega
  have hb := enc_bytes h40
  have hl := enc_length h40
  have hadd := usize_checked_add_some (core.convert.num.FromUsizeU8.from (enc l).length) (Slice.len xs)
    (by simp [core.convert.num.FromUsizeU8.from_val_eq, hl]; scalar_tac)
  unfold mptcp.Encoder.put
  simp only [lift, bind_ok, hadd, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    Array.to_slice_mut, core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeUsizeSlice]
  have hx : xs.length = xs.val.length := rfl
  have hfit : xs.val.length ≤ 40 - l.length := by omega
  have hsl : (List.slice l.length (l.length + xs.val.length) (l ++ List.replicate (40 - l.length) 0#u8)).length =
      xs.val.length := by
    simp [List.slice]; omega
  simp [core.slice.index.SliceIndexRangeUsizeSlice.get_mut, core.convert.num.FromUsizeU8.from_val_eq, hl,
    Array.to_slice, core.slice.Slice.copy_from_slice, hb, hfit, Slice.len, hsl]
  have hlen : (l ++ xs.val).length ≤ 40 := by simp; omega
  apply enc_ext hlen
  · rw [Array.from_slice_val _ _ (by simp; omega), Slice.from_val, setSlice_append (by omega)]
  · simp [UScalar.cast_val_eq]
    omega
  · exact enc_at l

/-- `put` refuses an option that would pass forty octets. -/
theorem put_full (l : List U8) (xs : Slice U8) (h40 : l.length ≤ 40) (h : 40 < l.length + xs.length) :
    ∃ e, mptcp.Encoder.put (enc l) xs = ok (.Err .Length, e) := by
  have hl := enc_length h40
  have hx : xs.length = xs.val.length := rfl
  unfold mptcp.Encoder.put
  simp only [lift, bind_ok, core.option.Option.ok_or]
  have spec := Usize.checked_add_bv_spec (core.convert.num.FromUsizeU8.from (enc l).length) (Slice.len xs)
  cases hs : Usize.checked_add (core.convert.num.FromUsizeU8.from (enc l).length) (Slice.len xs) with
  | none =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | some z =>
    rw [hs] at spec
    have hz : z.val = l.length + xs.val.length := by
      simp [core.convert.num.FromUsizeU8.from_val_eq, hl] at spec; omega
    have hnf : ¬ (l.length ≤ z.val ∧ z.val ≤ l.length + (40 - l.length)) := by omega
    simp [core.result.Result.Insts.CoreOpsTry.branch, Array.to_slice_mut, core.slice.Slice.get_mut,
      core.slice.index.SliceIndexRangeUsizeSlice, core.slice.index.SliceIndexRangeUsizeSlice.get_mut,
      core.convert.num.FromUsizeU8.from_val_eq, hl, Array.to_slice, enc_bytes h40, hnf]

theorem set_opt_some (l : List U8) (i : Nat) (x : U8) : l.set_opt i (some x) = l.set i x := by
  induction l generalizing i with
  | nil => simp
  | cons hd tl ih =>
    cases i with
    | zero => simp
    | succ i => simp [List.set_opt, ih]

/-- `finish` writes Length, the octets written, as the second octet. -/
theorem finish_enc (l : List U8) (h2 : 2 ≤ l.length) (h40 : l.length ≤ 40) :
    mptcp.Encoder.finish (enc l) = ok (.Ok (enc (l.set 1 ⟨BitVec.ofNat 8 l.length⟩))) := by
  have hb := enc_bytes h40
  have hi : 1 < (enc l).bytes.val.length := by simp
  unfold mptcp.Encoder.finish
  simp [lift, Array.to_slice_mut, core.slice.Slice.get_mut, Array.to_slice, Slice.getElem?_Usize_eq,
    List.getElem?_eq_getElem hi]
  apply enc_ext (by simp; omega)
  · rw [Array.from_slice_val _ _ (by simp [Slice.set_opt])]
    simp [Slice.set_opt, hb, set_opt_some, List.set_append_left _ _ (show 1 < l.length by omega)]
    simp [enc, h40]
  · simp [enc_length h40]
  · exact enc_at l

/-- The copy loop of `emit`: it copies `count` octets from `remaining`. -/
theorem emit_loop_copies (remaining : Slice U8) (count : Usize) :
    ∀ (k : Nat) (out : Slice U8) (copied : Usize), count.val - copied.val = k →
      copied.val ≤ count.val → count.val ≤ out.length → count.val ≤ remaining.length →
      out.val.take copied.val = remaining.val.take copied.val →
      ∃ out', mptcp.Encoder.Insts.Fictionet_codecEmitEmit.emit_loop out remaining count copied = ok out' ∧
        out'.val.take count.val = remaining.val.take count.val := by
  intro k
  induction k with
  | zero =>
    intro out copied hk hc hout hrem htake
    refine ⟨out, ?_, ?_⟩
    · unfold mptcp.Encoder.Insts.Fictionet_codecEmitEmit.emit_loop
      have : ¬ copied < count := by show ¬ copied.val < count.val; omega
      simp only [this, ↓reduceIte]
    · have : copied.val = count.val := by omega
      rw [← this, htake]
  | succ k ih =>
    intro out copied hk hc hout hrem htake
    have hlt : copied < count := by show copied.val < count.val; omega
    obtain ⟨c1, hc1, hc1v⟩ : ∃ c1 : Usize, copied + 1#usize = ok c1 ∧ c1.val = copied.val + 1 := by
      obtain ⟨z, hz, hzv⟩ := returns (Usize.add_spec (x := copied) (y := 1#usize) (by scalar_tac))
      exact ⟨z, hz, by simpa using hzv⟩
    have hio : copied.val < out.val.length := by simp at hout; omega
    have hir : copied.val < remaining.val.length := by simp at hrem; omega
    let out1 := out.set_opt copied (some remaining.val[copied.val])
    have hlen1 : out1.length = out.length := by simp [out1, Slice.set_opt]
    have htake1 : out1.val.take c1.val = remaining.val.take c1.val := by
      simp only [out1, Slice.set_opt, set_opt_some, hc1v, Slice.from_val]
      rw [List.take_add_one, List.take_add_one, List.take_set_of_le (Nat.le_refl _), htake,
        List.getElem?_set_self hio, List.getElem?_eq_getElem hir]
    obtain ⟨out', hl, ht⟩ := ih out1 c1 (by omega) (by omega) (by rw [hlen1]; exact hout) hrem htake1
    refine ⟨out', ?_, ht⟩
    unfold mptcp.Encoder.Insts.Fictionet_codecEmitEmit.emit_loop
    simp [hlt, core.slice.Slice.get_mut, core.slice.Slice.get, Slice.getElem?_Usize_eq,
      List.getElem?_eq_getElem hio, List.getElem?_eq_getElem hir, hc1]
    exact hl

/-- `emit` into room for forty octets hands out the whole option and says it
is done. -/
theorem emit_enc (l : List U8) (out : Slice U8) (h40 : l.length ≤ 40) (hout : 40 ≤ out.length) :
    ∃ n e out', mptcp.Encoder.Insts.Fictionet_codecEmitEmit.emit (enc l) out = ok ((n, true), e, out') ∧
      n.val = l.length ∧ out'.val.take l.length = l := by
  have hb := enc_bytes h40
  have hl := enc_length h40
  have hget : ∃ R : Slice U8, core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (Array.to_slice (enc l).bytes)
      ({ start := core.convert.num.FromUsizeU8.from (enc l).at,
         «end» := core.convert.num.FromUsizeU8.from (enc l).length } : core.ops.range.Range Usize) =
        ok (some R) ∧ R.val = l := by
    have hc : core.convert.num.FromUsizeU8.from (enc l).at ≤ core.convert.num.FromUsizeU8.from (enc l).length ∧
        (core.convert.num.FromUsizeU8.from (enc l).length).val ≤ (Array.to_slice (enc l).bytes).length := by
      constructor
      · show (core.convert.num.FromUsizeU8.from (enc l).at).val ≤ (core.convert.num.FromUsizeU8.from (enc l).length).val
        simp [core.convert.num.FromUsizeU8.from_val_eq, enc_at, hl]
      · simp [core.convert.num.FromUsizeU8.from_val_eq, hl, Array.to_slice]
        omega
    refine ⟨_, by
      simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice,
        core.slice.index.SliceIndexRangeUsizeSlice.get, hc, and_self, ↓reduceIte]
      rfl, ?_⟩
    simp [List.slice, core.convert.num.FromUsizeU8.from_val_eq, enc_at, hl, Array.to_slice, hb]
  obtain ⟨R, hR, hRv⟩ := hget
  have hRl : R.val.length = l.length := by rw [hRv]
  have hout' : 40 ≤ out.val.length := hout
  have hcount : (core.cmp.impls.OrdUsize.min (Slice.len R) (Slice.len out)).val = l.length := by
    simp only [core.cmp.impls.OrdUsize.min_val, Slice.len_val, Slice.length]
    omega
  obtain ⟨out', hloop, htake⟩ := emit_loop_copies R (core.cmp.impls.OrdUsize.min (Slice.len R) (Slice.len out))
    _ out 0#usize rfl (Nat.zero_le _) (by rw [hcount]; show l.length ≤ out.val.length; omega)
    (by rw [hcount]; show l.length ≤ R.val.length; omega) (by simp)
  unfold mptcp.Encoder.Insts.Fictionet_codecEmitEmit.emit
  simp only [lift, bind_ok, hR, hloop]
  let a1 := core.num.U8.saturating_add (enc l).at
    (UScalar.cast UScalarTy.U8 (core.cmp.impls.OrdUsize.min (Slice.len R) (Slice.len out)))
  refine ⟨core.cmp.impls.OrdUsize.min (Slice.len R) (Slice.len out), { (enc l) with «at» := a1 },
    out', ?_, hcount, ?_⟩
  · have hdone : core.num.U8.saturating_add (enc l).at (UScalar.cast UScalarTy.U8
        (core.cmp.impls.OrdUsize.min (Slice.len R) (Slice.len out))) = (enc l).length := by
      apply UScalar.eq_of_val_eq
      rw [core.num.U8.saturating_add_val_eq, enc_at, UScalar.cast_val_eq, hcount, hl]
      have hmax : U8.max = 255 := U8.max_eq
      simp [hmax]
      omega
    simp [a1, hdone]
  · rw [← hcount, htake, hcount, ← hRl, List.take_length, hRv]

end MptcpOptionEmit
