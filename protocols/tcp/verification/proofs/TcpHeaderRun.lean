import FictionetProtoTcp
import CodecMeaning.TakeBytes

/-! # The TCP header parser's run

`run` takes the fixed header's first nineteen bytes at once when they are
all there and `byte` would take every one of them. `run_takes`: it takes a
prefix of what it is given and leaves the state the translated `byte`
leaves taking that prefix one byte at a time (`RunTakes`), over the whole
translation of `protocols/tcp/src/tcp.rs`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_tcp fictionet_codec CodecMeaning

namespace TcpHeaderRun

/-- The parser's `Bytewise` instance. -/
noncomputable abbrev bytes := tcp.HeaderParser.Insts.Fictionet_codecParseBytewise

/-- When the parser is full: it has finished or holds an output. -/
def full (s : tcp.HeaderParser) : Bool := s.done || s.out.isSome

theorem full_spec (s : tcp.HeaderParser) :
    tcp.HeaderParser.Insts.Fictionet_codecParseBytewise.full s = ok (full s) := by
  unfold tcp.HeaderParser.Insts.Fictionet_codecParseBytewise.full full
  cases s.done <;> simp [core.option.Option.is_some]

/-! ## The operations both paths take, as values -/

theorem shl8_u16 (x : U16) : x <<< 8#i32 = ok ⟨x.bv.shiftLeft 8⟩ := by
  show UScalar.shiftLeft_IScalar x 8#i32 = _
  rfl

theorem shl8_u32 (x : U32) : x <<< 8#i32 = ok ⟨x.bv.shiftLeft 8⟩ := by
  show UScalar.shiftLeft_IScalar x 8#i32 = _
  rfl

theorem shr4_u8 (x : U8) : x >>> 4#i32 = ok ⟨x.bv.ushiftRight 4⟩ := by
  show UScalar.shiftRight_IScalar x 4#i32 = _
  rfl

/-- One past a position inside the fixed header. -/
theorem checked_add_one (x : Usize) (h : x.val < 60) :
    Usize.checked_add x 1#usize =
      some (UScalar.ofNatCore (x.val + 1) (by scalar_tac)) := by
  have spec := Usize.checked_add_bv_spec x 1#usize
  cases hAdd : Usize.checked_add x 1#usize with
  | none => rw [hAdd] at spec; simp at spec; scalar_tac
  | some result =>
    rw [hAdd] at spec
    exact congrArg some (UScalar.eq_of_val_eq (by simp at spec ⊢; omega))

theorem usize_lt (x y : Usize) : (x < y) = (x.val < y.val) := rfl

theorem usize_eq (x y : Usize) : (x = y) = (x.val = y.val) := by
  apply propext
  constructor
  · intro h; rw [h]
  · exact UScalar.eq_of_val_eq

theorem usize_ne (x y : Usize) : (x != y) = !decide (x.val = y.val) := by
  by_cases h : x.val = y.val
  · have := UScalar.eq_of_val_eq h
    subst this
    simp
  · have hne : x ≠ y := fun e => h (by rw [e])
    simp [hne, h]

/-! ## The nineteen bytes -/

/-- A list of at least nineteen, cut after nineteen. -/
theorem nineteen (l : List U8) (h : 19 ≤ l.length) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 : U8,
    ∃ rest : List U8,
      l = b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 ::
        b13 :: b14 :: b15 :: b16 :: b17 :: b18 :: rest := by
  rcases l with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15, _ | ⟨b16,
    _ | ⟨b17, _ | ⟨b18, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at h
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    rest, rfl⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
/-- From a state that is not full, `fixed_run` takes a prefix of what it is
given, and taking that prefix one byte at a time leaves what it leaves. -/
theorem fixed_run_takes (s : tcp.HeaderParser) (r : Slice U8) (hs : full s = false) :
    ∃ n t, tcp.HeaderParser.fixed_run s r = ok (n, t) ∧ n.val ≤ r.val.length ∧
      takeBytes bytes full s (r.val.take n.val) = ok (n.val, t) := by
  have hdone : s.done = false := by
    simp only [full, Bool.or_eq_false_iff] at hs; exact hs.1
  have hout : s.out = none := by
    simp only [full, Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]
      at hs
    exact hs.2
  generalize hrun : tcp.HeaderParser.fixed_run s r = res
  -- Every way `fixed_run` gives up takes nothing.
  have zero : ok (0#usize, s) = res → ∃ n t, res = ok (n, t) ∧ n.val ≤ r.val.length ∧
      takeBytes bytes full s (r.val.take n.val) = ok (n.val, t) :=
    fun h => ⟨0#usize, s, h.symm, by simp, by simp [takeBytes]⟩
  unfold tcp.HeaderParser.fixed_run at hrun
  rw [full_spec, hs] at hrun
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at hrun
  split at hrun
  · exact zero hrun
  rename_i hat
  have hat0 : s.at.val = 0 := by
    rw [usize_ne] at hat
    simp at hat
    exact hat
  split at hrun
  · exact zero hrun
  rename_i hstart
  have hstart' : 20 ≤ s.length.val := by
    rw [usize_lt] at hstart
    simp [tcp.HEADER_LEN] at hstart
    omega
  by_cases hlen : 19 ≤ r.val.length
  swap
  · have hget : core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8) r
        { «end» := tcp.FIXED_RUN } = ok none := by
      simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get, tcp.FIXED_RUN]
      omega
    rw [hget, bind_ok] at hrun
    exact zero hrun
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    rest, hr⟩ := nineteen r.val hlen
  have hget : core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8) r
      { «end» := tcp.FIXED_RUN } = ok (some (Slice.from [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9,
        b10, b11, b12, b13, b14, b15, b16, b17, b18] (by simp; scalar_tac))) := by
    simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
      tcp.FIXED_RUN]
    rw [ite_eq_left_iff.mpr (fun h => absurd (by simp; omega) h)]
    congr 2
    apply Slice.ext
    simp [hr, List.slice]
  rw [hget, bind_ok] at hrun
  simp only [Slice.index_usize, Slice.getElem?_Usize_eq, Slice.from_val, List.getElem?_cons_succ,
    List.getElem?_cons_zero, UScalar.ofNatCore_val_eq, shr4_u8, shl8_u16, shl8_u32, bind_ok,
    lift] at hrun
  split at hrun
  · exact zero hrun
  rename_i hwords
  split at hrun
  · exact zero hrun
  rename_i length hmul
  -- The Data Offset, at least five words.
  -- `hwords` with its numbers as the byte path's `simp` leaves them.
  have hw : ¬ (UScalar.val _ < 5) := hwords
  have hlong : 20 ≤ length.val := by
    have spec := Usize.checked_mul_bv_spec (core.convert.num.FromUsizeU8.from
      (⟨b12.bv.ushiftRight 4⟩ : U8)) 4#usize
    rw [hmul] at spec
    have hv := core.convert.num.FromUsizeU8.from_val_eq (⟨b12.bv.ushiftRight 4⟩ : U8)
    have hlv : length.val = (core.convert.num.FromUsizeU8.from
        (⟨b12.bv.ushiftRight 4⟩ : U8)).val * 4 := by
      simp only at spec
      exact spec.2.1
    rw [hlv, hv]
    have h5 : 5 ≤ (⟨b12.bv.ushiftRight 4⟩ : U8).val := Nat.le_of_not_lt hw
    omega
  have hne : ∀ k, k < 20 → (k = length.val) = False := fun k hk => by simp; omega
  have hne' : ∀ k, k < 20 → (k = s.length.val) = False := fun k hk => by simp; omega
  simp at hrun
  subst hrun
  refine ⟨_, _, rfl, by simp [hr, tcp.FIXED_RUN], ?_⟩
  have hat' : s.at = 0#usize := UScalar.eq_of_val_eq (by simp [hat0])
  simp (maxSteps := 20000000) [hr, takeBytes, full, bytes, tcp.FIXED_RUN, tcp.HEADER_LEN,
    tcp.HeaderParser.Insts.Fictionet_codecParseBytewise.byte,
    tcp.HeaderParser.Insts.Fictionet_codecParseBytewise.full, tcp.HeaderParser.advance_byte,
    tcp.HeaderParser.fixed, tcp.HeaderParser.finish_byte, hdone, hout, hat', checked_add_one,
    usize_eq, hne, hne', hmul, hw, -BitVec.ushiftRight_eq, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.is_some, lift, shl8_u16,
    shl8_u32, shr4_u8]

/-- The parser's `run` takes a prefix of what it is given and leaves the
state its `byte` leaves taking that prefix one byte at a time. -/
theorem run_takes : RunTakes bytes full :=
  fun s r hs => fixed_run_takes s r hs

#print axioms run_takes

end TcpHeaderRun
