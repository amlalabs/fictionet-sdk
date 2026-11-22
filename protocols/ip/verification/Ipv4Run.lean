import FictionetProtoIp
import CodecMeaning.TakeBytes
import CodecMeaning.Checksum

/-! # The IPv4 header parser's run

`run` takes a whole header without options at once (`whole_run`), or else the
fixed header's first nineteen bytes at once, when they are
all there and `byte` would take every one of them. `run_takes`: it takes a
prefix of what it is given and leaves the state the translated `byte`
leaves taking that prefix one byte at a time (`RunTakes`), over the whole
translation of `protocols/ip/src/ip.rs`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip fictionet_codec CodecMeaning

namespace Ipv4Run

/-- The parser's `Bytewise` instance. -/
abbrev bytes := ip.ReadIpv4.Insts.Fictionet_codecParseBytewise

/-- When the parser is full: it has finished or holds an output. -/
def full (s : ip.ReadIpv4) : Bool := s.done || s.out.isSome

theorem full_spec (s : ip.ReadIpv4) :
    ip.ReadIpv4.Insts.Fictionet_codecParseBytewise.full s = ok (full s) := by
  unfold ip.ReadIpv4.Insts.Fictionet_codecParseBytewise.full full
  cases s.done <;> simp [core.option.Option.is_some]

/-! ## The operations both paths take, as values -/

theorem shl8_u16 (x : U16) : x <<< 8#i32 = ok ⟨x.bv.shiftLeft 8⟩ := by
  show UScalar.shiftLeft_IScalar x 8#i32 = _
  rfl

theorem shr4_u8 (x : U8) : x >>> 4#i32 = ok ⟨x.bv.ushiftRight 4⟩ := by
  show UScalar.shiftRight_IScalar x 4#i32 = _
  rfl

/-- One past a position inside the header. -/
theorem checked_add_one (x : Usize) (h : x.val < 60) :
    Usize.checked_add x 1#usize =
      some (UScalar.ofNatCore (x.val + 1) (by scalar_tac)) := by
  have spec := Usize.checked_add_bv_spec x 1#usize
  cases hAdd : Usize.checked_add x 1#usize with
  | none => rw [hAdd] at spec; simp at spec; scalar_tac
  | some result =>
    rw [hAdd] at spec
    exact congrArg some (UScalar.eq_of_val_eq (by simp at spec ⊢; omega))

/-- A position less a smaller one. -/
theorem checked_sub_le (x y : Usize) (h : y.val ≤ x.val) :
    Usize.checked_sub x y =
      some (UScalar.ofNatCore (x.val - y.val) (by scalar_tac)) := by
  have spec := Usize.checked_sub_bv_spec x y
  cases hSub : Usize.checked_sub x y with
  | none => rw [hSub] at spec; simp at spec; omega
  | some result =>
    rw [hSub] at spec
    exact congrArg some (UScalar.eq_of_val_eq (by simp at spec ⊢; omega))

theorem usize_lt (x y : Usize) : (x < y) = (x.val < y.val) := rfl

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

/-- A list of four. -/
theorem four (l : List U8) (h : l.length = 4) : ∃ a0 a1 a2 a3 : U8, l = [a0, a1, a2, a3] := by
  match l, h with
  | [a0, a1, a2, a3], _ => exact ⟨a0, a1, a2, a3, rfl⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
/-- From a state that is not full, `fixed_run` takes a prefix of what it is
given, and taking that prefix one byte at a time leaves what it leaves. -/
theorem fixed_run_takes (s : ip.ReadIpv4) (r : Slice U8) (hs : full s = false) :
    ∃ n t, ip.ReadIpv4.fixed_run s r = ok (n, t) ∧ n.val ≤ r.val.length ∧
      takeBytes bytes full s (r.val.take n.val) = ok (n.val, t) := by
  have hdone : s.done = false := by
    simp only [full, Bool.or_eq_false_iff] at hs; exact hs.1
  have hout : s.out = none := by
    simp only [full, Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]
      at hs
    exact hs.2
  generalize hrun : ip.ReadIpv4.fixed_run s r = res
  -- Every way `fixed_run` gives up takes nothing.
  have zero : ok (0#usize, s) = res → ∃ n t, res = ok (n, t) ∧ n.val ≤ r.val.length ∧
      takeBytes bytes full s (r.val.take n.val) = ok (n.val, t) :=
    fun h => ⟨0#usize, s, h.symm, by simp, by simp [takeBytes]⟩
  unfold ip.ReadIpv4.fixed_run at hrun
  rw [full_spec, hs] at hrun
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at hrun
  split at hrun
  · exact zero hrun
  rename_i hat
  have hat0 : s.at.val = 0 := by
    rw [usize_ne] at hat
    simp at hat
    exact hat
  by_cases hlen : 19 ≤ r.val.length
  swap
  · have hget : core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8) r
        { «end» := ip.FIXED_RUN } = ok none := by
      simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get, ip.FIXED_RUN]
      omega
    rw [hget, bind_ok] at hrun
    exact zero hrun
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    rest, hr⟩ := nineteen r.val hlen
  have hget : core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8) r
      { «end» := ip.FIXED_RUN } = ok (some (Slice.from [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9,
        b10, b11, b12, b13, b14, b15, b16, b17, b18] (by simp; scalar_tac))) := by
    simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
      ip.FIXED_RUN]
    rw [ite_eq_left_iff.mpr (fun h => absurd (by simp; omega) h)]
    congr 2
    apply Slice.ext
    simp [hr, List.slice]
  rw [hget, bind_ok] at hrun
  simp only [Slice.index_usize, Slice.getElem?_Usize_eq, Slice.from_val, List.getElem?_cons_succ,
    List.getElem?_cons_zero, UScalar.ofNatCore_val_eq, shr4_u8, bind_ok, lift] at hrun
  split at hrun
  · exact zero hrun
  rename_i hver
  split at hrun
  · exact zero hrun
  rename_i length hmul
  split at hrun
  · exact zero hrun
  rename_i hlong
  split at hrun
  · exact zero hrun
  rename_i hflags
  have hlong' : 20 ≤ length.val := by rw [usize_lt] at hlong; simp at hlong; omega
  have hne : ∀ k, k < 20 → (k = length.val) = False := fun k hk => by simp; omega
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    hrest, hh⟩ := nineteen s.header.val (by simp)
  have hrest_len : hrest.length = 41 := by
    have := congrArg List.length hh
    simp at this
    omega
  simp [Array.to_slice_mut, Array.to_slice, Array.from_slice, core.slice.Slice.get_mut,
    core.slice.index.SliceIndexRangeToUsizeSlice.get_mut, core.slice.Slice.copy_from_slice,
    ip.FIXED_RUN, List.slice, List.setSlice!, hh,
    hrest_len, Slice.len] at hrun
  subst hrun
  refine ⟨_, _, rfl, by simp [hr], ?_⟩
  have hat' : s.at = 0#usize := UScalar.eq_of_val_eq (by simp [hat0])
  have hl20 : (length.val < 20) = False := by simp; omega
  simp at hver hflags
  simp (maxSteps := 20000000) [hr, takeBytes, full, bytes,
    ip.ReadIpv4.Insts.Fictionet_codecParseBytewise.byte,
    ip.ReadIpv4.Insts.Fictionet_codecParseBytewise.full, ip.ReadIpv4.advance_byte,
    ip.ReadIpv4.header_byte, ip.ReadIpv4.finish_byte, hdone, hout, hat', hl20, checked_add_one,
    usize_ne, hne, hmul, hver, hflags,
    Array.to_slice_mut, Array.to_slice, Array.from_slice, core.slice.Slice.get_mut,
    core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, set_opt_some,
    Slice.set_opt, core.option.Option.is_some, hh, hrest_len, lift, shl8_u16, shr4_u8]

/-! ## The whole header -/

/-- A list of at least twenty, cut after twenty. -/
theorem twenty (l : List U8) (h : 20 ≤ l.length) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 : U8,
    ∃ rest : List U8,
      l = b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 ::
        b13 :: b14 :: b15 :: b16 :: b17 :: b18 :: b19 :: rest := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    rest, hr⟩ := nineteen l (by omega)
  rcases rest with _ | ⟨b19, rest⟩
  · subst hr
    simp at h
  · exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
      b19, rest, hr⟩

/-- A first byte of 0x45 gives a header of twenty bytes. -/
theorem length_45 :
    Usize.checked_mul (core.convert.num.FromUsizeU8.from (69#u8 &&& 15#u8)) 4#usize =
      some 20#usize := by
  have v : (core.convert.num.FromUsizeU8.from (69#u8 &&& 15#u8)).val = 5 := by
    rw [core.convert.num.FromUsizeU8.from_val_eq]
    rfl
  have spec := Usize.checked_mul_bv_spec (core.convert.num.FromUsizeU8.from (69#u8 &&& 15#u8))
    4#usize
  cases h : Usize.checked_mul (core.convert.num.FromUsizeU8.from (69#u8 &&& 15#u8)) 4#usize with
  | none =>
    rw [h] at spec
    simp only at spec
    rw [v] at spec
    scalar_tac
  | some z =>
    rw [h] at spec
    exact congrArg some (UScalar.eq_of_val_eq (by rw [spec.2.1, v]; simp))

/-- A first byte of 0x45 is version 4. -/
theorem version_45 : (69#u8 >>> 4#i32) = ok 4#u8 := by
  rw [shr4_u8]
  rfl

/-- The checksum never fails. -/
theorem internet_ok (b : Slice U8) : ∃ c, fictionet_codec.checksum.internet b = ok c := by
  have h := CodecMeaning.internet_spec b
  cases hc : fictionet_codec.checksum.internet b <;> simp_all

/-- The option contents check has nothing to read once it is at the end of
the header. -/
theorem contents_end (header : Std.Array U8 60#usize) (L : Usize) (d : ip.Direction) (p : Usize)
    (seen : U8) (h : L.val ≤ p.val) :
    ip.check_v4_option_contents_loop header L d p seen = ok (.Ok ()) := by
  rw [ip.check_v4_option_contents_loop]
  have : ¬ p < L := by scalar_tac
  simp only [this, ↓reduceIte]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
/-- From a state that is not full, `whole_run` takes nothing and changes
nothing, or takes twenty bytes, and taking them one at a time leaves what it
leaves. -/
theorem whole_run_takes (s : ip.ReadIpv4) (r : Slice U8) (hs : full s = false) :
    ∃ n t, ip.ReadIpv4.whole_run s r = ok (n, t) ∧
      ((n = 0#usize ∧ t = s) ∨
        (n.val = 20 ∧ n.val ≤ r.val.length ∧
          takeBytes bytes full s (r.val.take n.val) = ok (n.val, t))) := by
  have hdone : s.done = false := by
    simp only [full, Bool.or_eq_false_iff] at hs; exact hs.1
  have hout : s.out = none := by
    simp only [full, Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]
      at hs
    exact hs.2
  generalize hrun : ip.ReadIpv4.whole_run s r = res
  -- Every way `whole_run` gives up takes nothing.
  have zero : ok (0#usize, s) = res → ∃ n t, res = ok (n, t) ∧
      ((n = 0#usize ∧ t = s) ∨
        (n.val = 20 ∧ n.val ≤ r.val.length ∧
          takeBytes bytes full s (r.val.take n.val) = ok (n.val, t))) :=
    fun h => ⟨0#usize, s, h.symm, Or.inl ⟨rfl, rfl⟩⟩
  unfold ip.ReadIpv4.whole_run at hrun
  rw [full_spec, hs] at hrun
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at hrun
  split at hrun
  · exact zero hrun
  rename_i hat
  split at hrun
  · exact zero hrun
  rename_i hol
  split at hrun
  · exact zero hrun
  rename_i hleft
  have hat0 : s.at.val = 0 := by
    rw [usize_ne] at hat
    simp at hat
    exact hat
  have hleft0 : s.option_left.val = 0 := by
    rw [usize_ne] at hleft
    simp at hleft
    exact hleft
  by_cases hlen : 20 ≤ r.val.length
  swap
  · have hget : core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8) r
        { «end» := ip.WHOLE_RUN } = ok none := by
      simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get, ip.WHOLE_RUN]
      omega
    rw [hget, bind_ok] at hrun
    exact zero hrun
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
    b19, rest, hr⟩ := twenty r.val hlen
  have hget : core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8) r
      { «end» := ip.WHOLE_RUN } = ok (some (Slice.from [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9,
        b10, b11, b12, b13, b14, b15, b16, b17, b18, b19] (by simp; scalar_tac))) := by
    simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
      ip.WHOLE_RUN]
    rw [ite_eq_left_iff.mpr (fun h => absurd (by simp; omega) h)]
    congr 2
    apply Slice.ext
    simp [hr, List.slice]
  rw [hget, bind_ok] at hrun
  obtain ⟨c, hc⟩ := internet_ok (Slice.from [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9,
    b10, b11, b12, b13, b14, b15, b16, b17, b18, b19] (by simp; scalar_tac))
  simp only [Slice.index_usize, Slice.getElem?_Usize_eq, Slice.from_val, List.getElem?_cons_succ,
    List.getElem?_cons_zero, UScalar.ofNatCore_val_eq, shl8_u16, bind_ok, lift, hc] at hrun
  split at hrun
  · exact zero hrun
  rename_i hver
  split at hrun
  · exact zero hrun
  rename_i hflags
  split at hrun
  · exact zero hrun
  rename_i payload hpl
  split at hrun
  · exact zero hrun
  rename_i hsum
  have hb0 : b0 = 69#u8 := UScalar.eq_of_val_eq (by simpa using hver)
  subst hb0
  have hc0 : c = 0#u16 := UScalar.eq_of_val_eq (by simpa using hsum)
  subst hc0
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    hrest, hh⟩ := nineteen s.header.val (by simp)
  have hrest_len : hrest.length = 41 := by
    have := congrArg List.length hh
    simp at this
    omega
  obtain ⟨h19, hrest', hh'⟩ : ∃ h19 hrest', hrest = h19 :: hrest' := by
    rcases hrest with _ | ⟨h19, hrest'⟩
    · simp at hrest_len
    · exact ⟨h19, hrest', rfl⟩
  subst hh'
  have hrest_len' : hrest'.length = 40 := by simpa using hrest_len
  simp [Array.to_slice_mut, Array.to_slice, Array.from_slice, core.slice.Slice.get_mut,
    core.slice.index.SliceIndexRangeToUsizeSlice.get_mut, core.slice.Slice.copy_from_slice,
    core.slice.index.SliceIndexRangeUsizeSlice.get_mut, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    ip.WHOLE_RUN, List.slice, List.setSlice!, hh,
    hrest_len', Slice.len] at hrun
  subst hrun
  refine ⟨_, _, rfl, Or.inr ⟨by simp, by simp [hr], ?_⟩⟩
  have hat' : s.at = 0#usize := UScalar.eq_of_val_eq (by simp [hat0])
  have hleft' : s.option_left = 0#usize := UScalar.eq_of_val_eq (by simp [hleft0])
  have hne : ∀ k, k < 20 → (k = 20) = False := fun k hk => by simp; omega
  simp at hflags
  simp [ip.WHOLE_RUN] at hpl
  simp (maxSteps := 40000000) [hr, takeBytes, full, bytes,
    ip.ReadIpv4.Insts.Fictionet_codecParseBytewise.byte,
    ip.ReadIpv4.Insts.Fictionet_codecParseBytewise.full, ip.ReadIpv4.advance_byte,
    ip.ReadIpv4.header_byte, ip.ReadIpv4.finish_byte, contents_end, hdone, hout, hat', hol, hleft',
    checked_add_one, usize_ne, hne, length_45, hflags, hpl, hc,
    core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get, Array.index_usize,
    Array.getElem?_Usize_eq,
    Array.to_slice_mut, Array.to_slice, Array.from_slice, core.slice.Slice.get_mut,
    core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, set_opt_some,
    Slice.set_opt, core.option.Option.is_some, hh, hrest_len', lift, shl8_u16, version_45]

/-- The parser's `run` takes a prefix of what it is given and leaves the
state its `byte` leaves taking that prefix one byte at a time. -/
theorem run_takes : RunTakes bytes full := by
  intro s r hs
  obtain ⟨n, t, hw, h⟩ := whole_run_takes s r hs
  rcases h with ⟨rfl, rfl⟩ | ⟨h20, hle, htake⟩
  · obtain ⟨m, u, hf, hle, htake⟩ := fixed_run_takes _ r hs
    refine ⟨m, u, ?_, hle, htake⟩
    show ip.ReadIpv4.Insts.Fictionet_codecParseBytewise.run _ r = ok (m, u)
    unfold ip.ReadIpv4.Insts.Fictionet_codecParseBytewise.run
    simp [hw, hf]
  · refine ⟨n, t, ?_, hle, htake⟩
    show ip.ReadIpv4.Insts.Fictionet_codecParseBytewise.run s r = ok (n, t)
    unfold ip.ReadIpv4.Insts.Fictionet_codecParseBytewise.run
    simp [hw, usize_ne, h20]

#print axioms run_takes

end Ipv4Run
