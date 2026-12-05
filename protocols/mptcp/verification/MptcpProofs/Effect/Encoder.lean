import MptcpProofs.Effect.Bytes

open Aeneas Aeneas.Std Result
open fictionet_proto_mptcp

namespace MptcpProofs.Effect

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-! ## `Encoder` buffer operations -/

/-- The encoder holding the octets `l`, none handed out. -/
def enc (l : List U8) : mptcp.Encoder :=
  if h : l.length ≤ 40 then
    mptcp.Encoder.mk
      (Std.Array.make 40#usize (l ++ List.replicate (40 - l.length) 0#u8) (by simp; omega))
      ⟨BitVec.ofNat 8 l.length⟩
      0#u8
  else mptcp.Encoder.mk (Std.Array.repeat 40#usize 0#u8) 0#u8 0#u8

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

theorem enc_nil :
    mptcp.Encoder.mk (Std.Array.repeat 40#usize 0#u8) 0#u8 0#u8 = enc [] :=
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

theorem put_enc_effect (l : List U8) (xs : Slice U8) (h : l.length + xs.length ≤ 40) :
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

theorem put_full_effect (l : List U8) (xs : Slice U8) (h40 : l.length ≤ 40)
    (h : 40 < l.length + xs.length) :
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

theorem set_opt_some_enc (l : List U8) (i : Nat) (x : U8) : l.set_opt i (some x) = l.set i x := by
  induction l generalizing i with
  | nil => simp
  | cons hd tl ih =>
    cases i with
    | zero => simp
    | succ i => simp [List.set_opt, ih]

theorem finish_enc_effect (l : List U8) (h2 : 2 ≤ l.length) (h40 : l.length ≤ 40) :
    mptcp.Encoder.finish (enc l) = ok (.Ok (enc (l.set 1 ⟨BitVec.ofNat 8 l.length⟩))) := by
  have hb := enc_bytes h40
  have hi : 1 < (enc l).bytes.val.length := by simp
  unfold mptcp.Encoder.finish
  simp [lift, Array.to_slice_mut, core.slice.Slice.get_mut, Array.to_slice, Slice.getElem?_Usize_eq,
    List.getElem?_eq_getElem hi]
  apply enc_ext (by simp; omega)
  · rw [Array.from_slice_val _ _ (by simp [Slice.set_opt])]
    simp [Slice.set_opt, hb, set_opt_some_enc, List.set_append_left _ _ (show 1 < l.length by omega)]
    simp [enc, h40]
  · simp [enc_length h40]
  · exact enc_at l

theorem emit_loop_effect (remaining : Slice U8) (count : Usize) :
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
      simp only [out1, Slice.set_opt, set_opt_some_enc, hc1v, Slice.from_val]
      rw [List.take_add_one, List.take_add_one, List.take_set_of_le (Nat.le_refl _), htake,
        List.getElem?_set_self hio, List.getElem?_eq_getElem hir]
    obtain ⟨out', hl, ht⟩ := ih out1 c1 (by omega) (by omega) (by rw [hlen1]; exact hout) hrem htake1
    refine ⟨out', ?_, ht⟩
    unfold mptcp.Encoder.Insts.Fictionet_codecEmitEmit.emit_loop
    simp [hlt, core.slice.Slice.get_mut, core.slice.Slice.get, Slice.getElem?_Usize_eq,
      List.getElem?_eq_getElem hio, List.getElem?_eq_getElem hir, hc1]
    exact hl

/-- Outcome of `Encoder::emit` into a buffer of at least 40 octets. -/
structure EmitEncOutcome (l : List U8) (out : Slice U8) where
  n : Usize
  enc' : mptcp.Encoder
  out' : Slice U8
  call : mptcp.Encoder.Insts.Fictionet_codecEmitEmit.emit (enc l) out = ok ((n, true), enc', out')
  lenEq : n.val = l.length
  takeEq : out'.val.take l.length = l

theorem emit_enc_effect (l : List U8) (out : Slice U8) (h40 : l.length ≤ 40) (hout : 40 ≤ out.length) :
    Nonempty (EmitEncOutcome l out) := by
  have hb := enc_bytes h40
  have hl := enc_length h40
  have hget : ∃ R : Slice U8, core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (Array.to_slice (enc l).bytes)
      (core.ops.range.Range.mk (core.convert.num.FromUsizeU8.from (enc l).at)
        (core.convert.num.FromUsizeU8.from (enc l).length)) =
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
  obtain ⟨out', hloop, htake⟩ := emit_loop_effect R (core.cmp.impls.OrdUsize.min (Slice.len R) (Slice.len out))
    _ out 0#usize rfl (Nat.zero_le _) (by rw [hcount]; show l.length ≤ out.val.length; omega)
    (by rw [hcount]; show l.length ≤ R.val.length; omega) (by simp)
  let a1 := core.num.U8.saturating_add (enc l).at
    (UScalar.cast UScalarTy.U8 (core.cmp.impls.OrdUsize.min (Slice.len R) (Slice.len out)))
  refine ⟨{
    n := core.cmp.impls.OrdUsize.min (Slice.len R) (Slice.len out)
    enc' := { (enc l) with «at» := a1 }
    out' := out'
    call := by
      unfold mptcp.Encoder.Insts.Fictionet_codecEmitEmit.emit
      simp only [lift, bind_ok, hR, hloop]
      have hdone : core.num.U8.saturating_add (enc l).at (UScalar.cast UScalarTy.U8
          (core.cmp.impls.OrdUsize.min (Slice.len R) (Slice.len out))) = (enc l).length := by
        apply UScalar.eq_of_val_eq
        rw [core.num.U8.saturating_add_val_eq, enc_at, UScalar.cast_val_eq, hcount, hl]
        have hmax : U8.max = 255 := U8.max_eq
        simp [hmax]
        omega
      simp [a1, hdone]
    lenEq := hcount
    takeEq := by rw [← hcount, htake, hcount, ← hRl, List.take_length, hRv]
  }⟩

/-! ## `Sequence::width`, `Encoder::sequence`, `Dss::valid_fin`, `Capable::sendable` -/

theorem sequence_width_effect (s : mptcp.Sequence) :
    mptcp.Sequence.width s = ok (match s with | .Short _ => 4#u8 | .Long _ => 8#u8) := by
  cases s <;> unfold mptcp.Sequence.width <;> rfl

def seqBytes : mptcp.Sequence → List U8
  | .Short x => (core.num.U32.to_be_bytes x).val
  | .Long x => (core.num.U64.to_be_bytes x).val

theorem encoder_sequence_effect (l : List U8) (s : mptcp.Sequence)
    (h : l.length + (seqBytes s).length ≤ 40) :
    mptcp.Encoder.sequence (enc l) s = ok (.Ok (), enc (l ++ seqBytes s)) := by
  cases s with
  | Short x =>
    unfold mptcp.Encoder.sequence
    simp only [lift, bind_ok, seqBytes] at h ⊢
    simpa using put_enc_effect l (Array.to_slice (core.num.U32.to_be_bytes x)) (by simpa using h)
  | Long x =>
    unfold mptcp.Encoder.sequence
    simp only [lift, bind_ok, seqBytes] at h ⊢
    simpa using put_enc_effect l (Array.to_slice (core.num.U64.to_be_bytes x)) (by simpa using h)

def finValid (d : mptcp.Dss) : Prop :=
  d.data_fin = true → ∃ m, d.mapping = some m ∧ m.data_level_length.val ≠ 0

instance (d : mptcp.Dss) : Decidable (finValid d) := by
  unfold finValid
  rcases d with ⟨ack, mp, fin⟩
  cases fin
  · exact isTrue (fun h => by cases h)
  · rcases mp with _ | ⟨dsn, ssn, dll, cs⟩
    · exact isFalse (fun h => by obtain ⟨m, hm, _⟩ := h rfl; cases hm)
    · by_cases h0 : dll.val = 0
      · exact isFalse (fun h => by obtain ⟨m, hm, hne⟩ := h rfl; cases hm; exact hne h0)
      · exact isTrue (fun _ => ⟨_, rfl, h0⟩)

theorem dss_valid_fin_effect (d : mptcp.Dss) :
    mptcp.Dss.valid_fin d = ok (decide (finValid d)) := by
  rcases d with ⟨ack, mp, fin⟩
  unfold mptcp.Dss.valid_fin finValid
  cases fin
  · simp
  · rcases mp with _ | ⟨dsn, ssn, dll, cs⟩
    · simp
    · simp only [u16_bne_zero, ok.injEq]
      by_cases h0 : dll.val = 0 <;> simp [h0]

def capableSendable (c : mptcp.Capable) : Prop :=
  (c.version = 0#u8 ∧ c.no_new_subflows = false ∧ c.algorithms = 1#u8 ∧
    ((∃ k, c.keys = .Sender k) ∨ ∃ k r, c.keys = .Both k r)) ∨
  (c.version = 1#u8 ∧ c.algorithms = 1#u8)

instance (c : mptcp.Capable) : Decidable (capableSendable c) := by
  unfold capableSendable
  by_cases h1 : c.version = 1#u8 ∧ c.algorithms = 1#u8
  · exact isTrue (Or.inr h1)
  · by_cases h0 : c.version = 0#u8 ∧ c.no_new_subflows = false ∧ c.algorithms = 1#u8
    · cases hk : c.keys with
      | Absent => exact isFalse (by rintro (⟨_, _, _, ⟨_, h⟩ | ⟨_, _, h⟩⟩ | h2) <;> simp_all)
      | Sender k => exact isTrue (Or.inl ⟨h0.1, h0.2.1, h0.2.2, Or.inl ⟨k, rfl⟩⟩)
      | Both k r => exact isTrue (Or.inl ⟨h0.1, h0.2.1, h0.2.2, Or.inr ⟨k, r, rfl⟩⟩)
      | Data _ _ _ _ => exact isFalse (by rintro (⟨_, _, _, ⟨_, h⟩ | ⟨_, _, h⟩⟩ | h2) <;> simp_all)
    · exact isFalse (by rintro (⟨a, b, d, _⟩ | h2); exact h0 ⟨a, b, d⟩; exact h1 h2)

private theorem capable_sendable_fields (ver : U8) (csr nns : Bool) (alg : U8) (keys : mptcp.Keys) :
    mptcp.Capable.sendable (mptcp.Capable.mk ver csr nns alg keys) =
      ok (decide (capableSendable (mptcp.Capable.mk ver csr nns alg keys))) := by
  unfold mptcp.Capable.sendable capableSendable
  simp only [version_eq, alg_hmac_sha256_eq, ok.injEq]
  by_cases hv1 : ver ≤ 1#u8
  · have hv1' : ver.val ≤ 1 := by scalar_tac
    by_cases halg : alg = 1#u8
    · rcases (show ver.val = 0 ∨ ver.val = 1 by omega) with h0 | h1
      · have hv0 : ver = 0#u8 := UScalar.eq_of_val_eq (by simpa using h0)
        cases nns <;> cases keys <;> simp [hv1, hv0, halg]
      · have hv1e : ver = 1#u8 := UScalar.eq_of_val_eq (by simpa using h1)
        cases nns <;> cases keys <;> simp [hv1, hv1e, halg]
    · cases keys <;> simp [hv1, halg]
  · have hv1' : 1 < ver.val := by scalar_tac
    have hne0 : ver ≠ 0#u8 := fun e => by rw [e] at hv1'; simp at hv1'
    have hne1 : ver ≠ 1#u8 := fun e => by rw [e] at hv1'; simp at hv1'
    cases keys <;> simp [hv1, hne0, hne1]

theorem capable_sendable_effect (c : mptcp.Capable) :
    mptcp.Capable.sendable c = ok (decide (capableSendable c)) :=
  capable_sendable_fields c.version c.checksum_required c.no_new_subflows c.algorithms c.keys

/-! ## `MptcpOption::emitter` -/

local macro "emitter_ok_run" : tactic => `(tactic| (
  unfold mptcp.MptcpOption.emitter
  simp only [lift, bind_ok, enc_nil]
  simp [put_enc_effect, core.result.Result.Insts.CoreOpsTry.branch, finish_enc_effect, kind_eq]
  try rfl))

theorem emitter_prio_effect (b : Bool) (bytes : Slice U8) :
    mptcp.MptcpOption.emitter (.Prio b) bytes =
      ok (.Ok (enc [30#u8, 3#u8, 80#u8 ||| core.convert.num.FromU8Bool.from b])) := by
  emitter_ok_run

theorem emitter_fail_effect (n : U64) (bytes : Slice U8) :
    mptcp.MptcpOption.emitter (.Fail n) bytes =
      ok (.Ok (enc ([30#u8, 12#u8, 96#u8, 0#u8] ++ (core.num.U64.to_be_bytes n).val))) := by
  emitter_ok_run

theorem emitter_fastclose_effect (n : U64) (bytes : Slice U8) :
    mptcp.MptcpOption.emitter (.FastClose n) bytes =
      ok (.Ok (enc ([30#u8, 12#u8, 112#u8, 0#u8] ++ (core.num.U64.to_be_bytes n).val))) := by
  emitter_ok_run

theorem emitter_tcprst_effect (t : Bool) (r : U8) (bytes : Slice U8) :
    mptcp.MptcpOption.emitter (.TcpRst t r) bytes =
      ok (.Ok (enc [30#u8, 4#u8, 128#u8 ||| core.convert.num.FromU8Bool.from t, r])) := by
  emitter_ok_run

theorem emitter_join_syn_effect (b : Bool) (id : U8) (tok rnd : U32) (bytes : Slice U8) :
    mptcp.MptcpOption.emitter (.Join (.Syn b id tok rnd)) bytes =
      ok (.Ok (enc ([30#u8, 12#u8, 16#u8 ||| core.convert.num.FromU8Bool.from b, id] ++
        (core.num.U32.to_be_bytes tok).val ++ (core.num.U32.to_be_bytes rnd).val))) := by
  emitter_ok_run

theorem emitter_join_synack_effect (b : Bool) (id : U8) (h : Std.Array U8 8#usize) (rnd : U32)
    (bytes : Slice U8) :
    mptcp.MptcpOption.emitter (.Join (.SynAck b id h rnd)) bytes =
      ok (.Ok (enc ([30#u8, 16#u8, 16#u8 ||| core.convert.num.FromU8Bool.from b, id] ++
        h.val ++ (core.num.U32.to_be_bytes rnd).val))) := by
  emitter_ok_run

theorem emitter_join_ack_effect (h : Std.Array U8 20#usize) (bytes : Slice U8) :
    mptcp.MptcpOption.emitter (.Join (.Ack h)) bytes =
      ok (.Ok (enc ([30#u8, 24#u8, 16#u8, 0#u8] ++ h.val))) := by
  emitter_ok_run

theorem emitter_remove_ok_effect (sp : fictionet_codec.parse.Span) (bytes : Slice U8)
    (h : SpanIn sp bytes) (hn : 1 ≤ sp.«end».val - sp.start.val)
    (hm : sp.«end».val - sp.start.val ≤ 37) :
    mptcp.MptcpOption.emitter (.RemoveAddr sp) bytes =
      ok (.Ok (enc ([30#u8, ⟨BitVec.ofNat 8 (3 + (sp.«end».val - sp.start.val))⟩, 64#u8] ++
        List.slice sp.start.val sp.«end».val bytes.val))) := by
  obtain ⟨s, hs, hsv⟩ := span_of_effect h
  have hlen : s.val.length = sp.«end».val - sp.start.val := by
    rw [hsv]; simp [List.slice]; have := h.2; simp at this; omega
  have hne : ¬ s.val = [] := fun e => by rw [e] at hlen; simp at hlen; omega
  have hgt : ¬ 37 < s.val.length := by omega
  have hfit : 3 + s.val.length ≤ 40 := by omega
  unfold mptcp.MptcpOption.emitter
  simp only [lift, bind_ok, enc_nil]
  simp [put_enc_effect, core.result.Result.Insts.CoreOpsTry.branch, hs, core.option.Option.ok_or,
    core.slice.Slice.is_empty, hne, max_remove_ids_eq, hgt, Slice.len, hfit, kind_eq]
  rw [finish_enc_effect _ (by simp) (by simp; omega)]
  simp only [hsv, List.cons_append, List.nil_append, List.length_cons]
  rw [show (List.slice sp.start.val sp.«end».val bytes.val).length + 1 + 1 + 1 =
    3 + (sp.«end».val - sp.start.val) by rw [← hsv, hlen]; omega]
  rfl

theorem emitter_remove_span_err_effect (sp : fictionet_codec.parse.Span) (bytes : Slice U8)
    (h : ¬ SpanIn sp bytes) :
    mptcp.MptcpOption.emitter (.RemoveAddr sp) bytes = ok (.Err .Span) := by
  unfold mptcp.MptcpOption.emitter
  simp only [lift, bind_ok, enc_nil]
  simp [put_enc_effect, core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, span_none_effect h]

theorem emitter_remove_len_err_effect (sp : fictionet_codec.parse.Span) (bytes : Slice U8)
    (h : SpanIn sp bytes) (hn : ¬ (1 ≤ sp.«end».val - sp.start.val ∧ sp.«end».val - sp.start.val ≤ 37)) :
    mptcp.MptcpOption.emitter (.RemoveAddr sp) bytes = ok (.Err .Length) := by
  obtain ⟨s, hs, hsv⟩ := span_of_effect h
  have hlen : s.val.length = sp.«end».val - sp.start.val := by
    rw [hsv]; simp [List.slice]; have := h.2; simp at this; omega
  unfold mptcp.MptcpOption.emitter
  simp only [lift, bind_ok, enc_nil]
  by_cases he : s.val = []
  · simp [put_enc_effect, core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.ok_or,
      hs, core.slice.Slice.is_empty, he]
  · have hgt : 37 < s.val.length := by
      have : s.val.length ≠ 0 := fun e => he (List.eq_nil_of_length_eq_zero e)
      omega
    simp [put_enc_effect, core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.ok_or,
      hs, core.slice.Slice.is_empty, he, max_remove_ids_eq, Slice.len, hgt]

theorem emitter_experimental_ok_effect (lo : U8) (sp : fictionet_codec.parse.Span) (bytes : Slice U8)
    (h : SpanIn sp bytes) (hlo : lo.val ≤ 15) (hm : sp.«end».val - sp.start.val ≤ 37) :
    mptcp.MptcpOption.emitter (.Experimental lo sp) bytes =
      ok (.Ok (enc ([30#u8, ⟨BitVec.ofNat 8 (3 + (sp.«end».val - sp.start.val))⟩, 240#u8 ||| lo] ++
        List.slice sp.start.val sp.«end».val bytes.val))) := by
  obtain ⟨s, hs, hsv⟩ := span_of_effect h
  have hlen : s.val.length = sp.«end».val - sp.start.val := by
    rw [hsv]; simp [List.slice]; have := h.2; simp at this; omega
  have hgt : ¬ 15 < lo.val := by omega
  have hfit : 3 + s.val.length ≤ 40 := by omega
  unfold mptcp.MptcpOption.emitter
  simp only [lift, bind_ok, enc_nil]
  simp [put_enc_effect, core.result.Result.Insts.CoreOpsTry.branch, hs, core.option.Option.ok_or,
    hgt, Slice.len, hfit, kind_eq]
  rw [finish_enc_effect _ (by simp) (by simp; omega)]
  simp only [hsv, List.cons_append, List.nil_append, List.length_cons]
  rw [show (List.slice sp.start.val sp.«end».val bytes.val).length + 1 + 1 + 1 =
    3 + (sp.«end».val - sp.start.val) by rw [← hsv, hlen]; omega]
  rfl

theorem emitter_experimental_span_err_effect (lo : U8) (sp : fictionet_codec.parse.Span)
    (bytes : Slice U8) (h : ¬ SpanIn sp bytes) :
    mptcp.MptcpOption.emitter (.Experimental lo sp) bytes = ok (.Err .Span) := by
  unfold mptcp.MptcpOption.emitter
  simp only [lift, bind_ok, enc_nil]
  simp [put_enc_effect, core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, span_none_effect h]

theorem emitter_experimental_val_err_effect (lo : U8) (sp : fictionet_codec.parse.Span)
    (bytes : Slice U8) (h : SpanIn sp bytes) (hlo : 15 < lo.val) :
    mptcp.MptcpOption.emitter (.Experimental lo sp) bytes = ok (.Err .Value) := by
  obtain ⟨s, hs, _⟩ := span_of_effect h
  unfold mptcp.MptcpOption.emitter
  simp only [lift, bind_ok, enc_nil]
  simp [put_enc_effect, core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.ok_or,
    hs, hlo]

theorem emitter_experimental_len_err_effect (lo : U8) (sp : fictionet_codec.parse.Span)
    (bytes : Slice U8) (h : SpanIn sp bytes) (hlo : lo.val ≤ 15)
    (hm : 37 < sp.«end».val - sp.start.val) :
    mptcp.MptcpOption.emitter (.Experimental lo sp) bytes = ok (.Err .Length) := by
  obtain ⟨s, hs, hsv⟩ := span_of_effect h
  have hlen : s.val.length = sp.«end».val - sp.start.val := by
    rw [hsv]; simp [List.slice]; have := h.2; simp at this; omega
  have hgt : ¬ 15 < lo.val := by omega
  obtain ⟨e, he⟩ := put_full_effect [30#u8, 0#u8, 240#u8 ||| lo] s (by simp)
    (by simp [Slice.length]; omega)
  unfold mptcp.MptcpOption.emitter
  simp only [lift, bind_ok, enc_nil]
  simp [put_enc_effect, core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hs, hgt, kind_eq, he]

def addAddrBytes (a : mptcp.AddAddr) : List U8 :=
  let echo := a.hmac.isNone
  let addrB := match a.address with | .V4 o => o.val | .V6 o => o.val
  let portB := match a.port with | none => [] | some p => (core.num.U16.to_be_bytes p).val
  let hmacB := match a.hmac with | none => [] | some h => h.val
  let body := [48#u8 ||| core.convert.num.FromU8Bool.from echo, a.address_id] ++ addrB ++ portB ++ hmacB
  [30#u8, ⟨BitVec.ofNat 8 (2 + body.length)⟩] ++ body

theorem emitter_add_addr_effect (a : mptcp.AddAddr) (bytes : Slice U8) :
    mptcp.MptcpOption.emitter (.AddAddr a) bytes = ok (.Ok (enc (addAddrBytes a))) := by
  rcases a with ⟨id, addr, port, hmac⟩
  rcases addr with o | o <;> rcases port with _ | p <;> rcases hmac with _ | h <;>
  · unfold addAddrBytes
    emitter_ok_run

def capableBytes (c : mptcp.Capable) : List U8 :=
  let fl := (c.algorithms ||| (if c.checksum_required then 128#u8 else 0#u8)) |||
    (if c.no_new_subflows then 32#u8 else 0#u8)
  let tail := match c.keys with
    | .Absent => []
    | .Sender k => (core.num.U64.to_be_bytes k).val
    | .Both k r => (core.num.U64.to_be_bytes k).val ++ (core.num.U64.to_be_bytes r).val
    | .Data k r n none =>
        (core.num.U64.to_be_bytes k).val ++ (core.num.U64.to_be_bytes r).val ++
          (core.num.U16.to_be_bytes n).val
    | .Data k r n (some cs) =>
        (core.num.U64.to_be_bytes k).val ++ (core.num.U64.to_be_bytes r).val ++
          (core.num.U16.to_be_bytes n).val ++ (core.num.U16.to_be_bytes cs).val
  let body := [c.version, fl] ++ tail
  [30#u8, ⟨BitVec.ofNat 8 (2 + body.length)⟩] ++ body

theorem emitter_capable_ok_effect (c : mptcp.Capable) (bytes : Slice U8) (hc : capableSendable c) :
    mptcp.MptcpOption.emitter (.Capable c) bytes = ok (.Ok (enc (capableBytes c))) := by
  have hs : mptcp.Capable.sendable c = ok true := by
    rw [capable_sendable_effect]; simp [hc]
  rcases hkeys : c.keys with _ | k | ⟨k, r⟩ | ⟨k, r, n, _ | cs⟩ <;>
    cases hcsr : c.checksum_required <;> cases hnns : c.no_new_subflows <;>
  · unfold mptcp.MptcpOption.emitter capableBytes
    simp only [lift, bind_ok, enc_nil, hs, ↓reduceIte, hkeys, hcsr, hnns]
    simp [put_enc_effect, core.result.Result.Insts.CoreOpsTry.branch, finish_enc_effect,
      kind_eq, capable_a_eq, capable_c_eq]
    try rfl

theorem emitter_capable_err_effect (c : mptcp.Capable) (bytes : Slice U8) (hc : ¬ capableSendable c) :
    mptcp.MptcpOption.emitter (.Capable c) bytes = ok (.Err .Value) := by
  have hs : mptcp.Capable.sendable c = ok false := by
    rw [capable_sendable_effect]; simp [hc]
  unfold mptcp.MptcpOption.emitter
  simp only [lift, bind_ok, enc_nil, hs, Bool.false_eq_true, ↓reduceIte]
  simp [put_enc_effect, core.result.Result.Insts.CoreOpsTry.branch]

def dssFlags (d : mptcp.Dss) : U8 :=
  let f0 := if d.data_fin then 16#u8 else 0#u8
  let f1 := match d.data_ack with
    | none => f0
    | some (.Short _) => f0 ||| 1#u8
    | some (.Long _) => (f0 ||| 1#u8) ||| 2#u8
  match d.mapping with
  | none => f1
  | some m =>
    match m.data_sequence_number with
    | .Short _ => f1 ||| 4#u8
    | .Long _ => (f1 ||| 4#u8) ||| 8#u8

def dssBytes (d : mptcp.Dss) : List U8 :=
  let ackB := match d.data_ack with | none => [] | some s => seqBytes s
  let mapB := match d.mapping with
    | none => []
    | some m =>
      seqBytes m.data_sequence_number ++ (core.num.U32.to_be_bytes m.subflow_sequence_number).val ++
        (core.num.U16.to_be_bytes m.data_level_length).val ++
        (match m.checksum with | none => [] | some c => (core.num.U16.to_be_bytes c).val)
  let body := [32#u8, dssFlags d] ++ ackB ++ mapB
  [30#u8, ⟨BitVec.ofNat 8 (2 + body.length)⟩] ++ body

theorem emitter_dss_ok_effect (d : mptcp.Dss) (bytes : Slice U8) (hv : finValid d) :
    mptcp.MptcpOption.emitter (.Dss d) bytes = ok (.Ok (enc (dssBytes d))) := by
  have hf : mptcp.Dss.valid_fin d = ok true := by
    rw [dss_valid_fin_effect]; simp [hv]
  rcases d with ⟨ack, mp, fin⟩
  rcases mp with _ | ⟨dsn, ssn, dll, cs⟩
  · cases fin
    · rcases ack with _ | ⟨x | x⟩ <;>
      · unfold mptcp.MptcpOption.emitter dssBytes dssFlags
        simp only [lift, bind_ok, enc_nil, hf, ↓reduceIte]
        simp [put_enc_effect, encoder_sequence_effect, sequence_width_effect,
          core.result.Result.Insts.CoreOpsTry.branch, finish_enc_effect, seqBytes,
          kind_eq, dss_data_fin_eq, dss_ack_eq, dss_long_ack_eq, dss_mapping_eq, dss_long_dsn_eq]
        try rfl
    · exfalso; obtain ⟨m, hm, _⟩ := hv rfl; cases hm
  · cases fin <;> rcases ack with _ | ⟨x | x⟩ <;> rcases dsn with y | y <;> rcases cs with _ | c <;>
    · unfold mptcp.MptcpOption.emitter dssBytes dssFlags
      simp only [lift, bind_ok, enc_nil, hf, ↓reduceIte]
      simp [put_enc_effect, encoder_sequence_effect, sequence_width_effect,
        core.result.Result.Insts.CoreOpsTry.branch, finish_enc_effect, seqBytes,
        kind_eq, dss_data_fin_eq, dss_ack_eq, dss_long_ack_eq, dss_mapping_eq, dss_long_dsn_eq]
      try rfl

theorem emitter_dss_err_effect (d : mptcp.Dss) (bytes : Slice U8) (hv : ¬ finValid d) :
    mptcp.MptcpOption.emitter (.Dss d) bytes = ok (.Err .Value) := by
  have hf : mptcp.Dss.valid_fin d = ok false := by
    rw [dss_valid_fin_effect]; simp [hv]
  unfold mptcp.MptcpOption.emitter
  simp only [lift, bind_ok, enc_nil, hf, Bool.false_eq_true, ↓reduceIte]
  simp [put_enc_effect, core.result.Result.Insts.CoreOpsTry.branch]

end MptcpProofs.Effect
