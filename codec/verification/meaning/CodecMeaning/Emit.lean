module

import all Aeneas.Std.Scalar.SaturatingOps
import all Aeneas.Data.List.List
import all Init.Data.List.Control
public import CodecMeaning
public import CodecMeaning.Uint

@[expose] public section

/-! # What an emitter writes

An emitter holds what is left to write. `emit` gives it room: a slice of
any length. It writes as much as fits at the start of the room, leaves the
rest of the room as it was, and says whether everything has now been
written. A value may be written across any number of calls with rooms of
any sizes.

An emitter state *writes* `W` when every call does that with `W`: given a
room of `k` bytes it writes the first `min k |W|` bytes of `W`, says it is
done exactly when they were all of `W`, and the state after it writes the
rest of `W`. A finished emitter writes the empty string: every later call
writes nothing and says it is done.

The theorems for codec's emitters are below, each from the emitter's
constructor. A combinator's theorem takes its parts' theorems as
hypotheses. -/

open Aeneas Aeneas.Std Result
open fictionet_codec CodecInputProofs Library Wire

namespace CodecMeaning

/-- A byte emitter starts with the entire borrowed slice remaining. -/
theorem putBytes_new (bytes : Slice U8) : emit.PutBytes.new bytes = ok ⟨bytes⟩ := rfl

#print axioms putBytes_new

section Framework

variable {S : Type} (I : emit.Emit S)

/-- One call to `emit` from state `e` writes the first bytes of `W` that
fit in the room, keeps the rest of the room, says it is done exactly when
it wrote all of `W`, and leaves a state of which `P` holds with the bytes
of `W` still to write. -/
def EmitStep (P : S → Bytes → Prop) (e : S) (W : Bytes) : Prop :=
  ∀ out : Slice U8, ∃ (n : Usize) (done : Bool) (e' : S) (out' : Slice U8),
    I.emit e out = ok ((n, done), e', out') ∧
    n.val = min out.val.length W.length ∧
    out'.val = W.take n.val ++ out.val.drop n.val ∧
    (done = true ↔ n.val = W.length) ∧
    P e' (W.drop n.val)

/-- `e` writes `W` for the next `m` calls, whatever their rooms. -/
def WritesFor : Nat → S → Bytes → Prop
  | 0, _, _ => True
  | m + 1, e, W => EmitStep I (WritesFor m) e W

/-- The emitter at state `e` writes `W`: across any number of calls with
any rooms, each call writes the next bytes of `W` that fit, and nothing
else. -/
def Writes (e : S) (W : Bytes) : Prop := ∀ m, WritesFor I m e W

variable {I}

theorem EmitStep.mono {P Q : S → Bytes → Prop} (hPQ : ∀ e W, P e W → Q e W) {e : S}
    {W : Bytes} (h : EmitStep I P e W) : EmitStep I Q e W := by
  intro out
  obtain ⟨n, done, e', out', h1, h2, h3, h4, h5⟩ := h out
  exact ⟨n, done, e', out', h1, h2, h3, h4, hPQ _ _ h5⟩

/-- To show a state writes `W`, give a relation that holds of it and that
every call keeps. -/
theorem writes_of_step (R : S → Bytes → Prop) (hR : ∀ e W, R e W → EmitStep I R e W)
    {e : S} {W : Bytes} (h : R e W) : Writes I e W := by
  intro m
  induction m generalizing e W with
  | zero => trivial
  | succ m ih => exact EmitStep.mono (fun _ _ => ih) (hR e W h)

/-- A state that writes `W` takes one call as `Writes` says. -/
theorem Writes.step {e : S} {W : Bytes} (h : Writes I e W) : EmitStep I (Writes I) e W := by
  intro out
  obtain ⟨n, done, e', out', h1, h2, h3, h4, -⟩ := h 1 out
  refine ⟨n, done, e', out', h1, h2, h3, h4, fun m => ?_⟩
  obtain ⟨n2, done2, e2, out2, g1, -, -, -, g5⟩ := h (m + 1) out
  rw [h1] at g1
  simp only [ok.injEq, Prod.mk.injEq] at g1
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := g1
  exact g5

variable (I) in
/-- The bytes each call writes, one call per room in turn, and the state
after the last. -/
def emitAll (e : S) : List (Slice U8) → Result (Bytes × S)
  | [] => ok ([], e)
  | out :: rooms => do
    let ((n, _), e', out') ← I.emit e out
    let (rest, e'') ← emitAll e' rooms
    ok (out'.val.take n.val ++ rest, e'')

omit I in
/-- A call with room `k` writes the first `min k |W|` bytes of `W`; `t` more
bytes after them are the first `k + t`. -/
theorem take_drop_min (W : Bytes) (k t : Nat) :
    W.take (min k W.length) ++ (W.drop (min k W.length)).take t = W.take (k + t) ∧
      (W.drop (min k W.length)).drop t = W.drop (k + t) := by
  by_cases hk : k ≤ W.length
  · rw [Nat.min_eq_left hk, List.drop_drop, ← List.take_add]
    exact ⟨rfl, by rw [Nat.add_comm]⟩
  · rw [Nat.min_eq_right (by omega)]
    simp only [List.take_length, List.drop_length, List.take_nil, List.drop_nil,
      List.append_nil]
    rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega)]
    exact ⟨rfl, rfl⟩

/-- What a state that writes `W` writes over any rooms: the first bytes of
`W`, as many as the rooms hold together, in order; and the state after
writes the rest of `W`. -/
theorem writes_rooms {e : S} {W : Bytes} (h : Writes I e W) (rooms : List (Slice U8)) :
    ∃ e', emitAll I e rooms = ok (W.take (rooms.map (·.val.length)).sum, e') ∧
      Writes I e' (W.drop (rooms.map (·.val.length)).sum) := by
  induction rooms generalizing e W with
  | nil => exact ⟨e, by simp [emitAll], by simpa using h⟩
  | cons out rooms ih =>
    obtain ⟨n, done, e1, out1, h1, h2, h3, -, h5⟩ := h.step out
    obtain ⟨e2, g1, g2⟩ := ih h5
    have ht : out1.val.take n.val = W.take n.val := by
      rw [h3, List.take_append_of_le_length (by simp; omega)]
      simp
    obtain ⟨htake, hdrop⟩ := take_drop_min W out.val.length (rooms.map (·.val.length)).sum
    rw [← h2] at htake hdrop
    refine ⟨e2, ?_, ?_⟩
    · simp only [emitAll, h1, bind_ok, List.map_cons, List.sum_cons]
      simp only [uncurry_apply_pair]
      rw [g1, ht]
      simp only [bind_ok, uncurry_apply_pair, htake]
    · simp only [List.map_cons, List.sum_cons, ← hdrop]
      exact g2

end Framework

#print axioms writes_rooms

/-! ## The room after the bytes written -/

/-- `room out used`, with `used` at most the room's length: the bytes after
the first `used`, and putting a slice of the same length back after them. -/
theorem room_eq (out : Slice U8) (used : Usize) (h : used.val ≤ out.val.length) :
    ∃ rest back, emit.room out used = ok (rest, back) ∧
      rest.val = out.val.drop used.val ∧
      ∀ s1 : Slice U8, s1.val.length = rest.val.length →
        (back s1).val = out.val.take used.val ++ s1.val := by
  have hm : core.cmp.impls.OrdUsize.min used (Slice.len out) = used := by
    simp only [core.cmp.impls.OrdUsize.min]
    split <;> scalar_tac
  have hs : used ≤ out.length := by scalar_tac
  simp only [emit.room, lift, bind_ok, hm, core.slice.Slice.split_at_mut, hs, ↓reduceDIte]
  refine ⟨_, _, rfl, by simp, fun s1 hl => ?_⟩
  simp only at hl ⊢
  rw [dite_eq_left_of_eq_true]
  · simp
  · simp [List.splitAt_eq] at hl ⊢
    scalar_tac

/-! ## `PutBytes` -/

/-- `PutBytes::new(s)` writes the bytes of `s`. -/
theorem putBytes_writes (s : Slice U8) (e : emit.PutBytes) (he : emit.PutBytes.new s = ok e) :
    Writes emit.PutBytes.Insts.Fictionet_codecEmitEmit e s.val := by
  simp only [emit.PutBytes.new, ok.injEq] at he
  subst he
  refine writes_of_step (fun e W => e.rest.val = W) ?_ rfl
  intro e W hW out
  subst hW
  generalize hc : core.cmp.impls.OrdUsize.min (Slice.len e.rest) (Slice.len out) = c
  have hcv : c.val = min e.rest.val.length out.val.length := by rw [← hc]; simp
  have h1 : c.val ≤ e.rest.length := by scalar_tac
  have h2 : c.val ≤ out.length := by scalar_tac
  simp only [emit.PutBytes.Insts.Fictionet_codecEmitEmit.emit, lift, bind_ok, hc,
    core.slice.Slice.get, core.slice.Slice.get_mut,
    core.slice.index.SliceIndexRangeToUsizeSlice.get,
    core.slice.index.SliceIndexRangeToUsizeSlice.get_mut,
    core.slice.index.SliceIndexRangeFromUsizeSlice.get, h1, h2, ↓reduceIte,
    core.slice.Slice.copy_from_slice, core.slice.Slice.is_empty]
  simp only [uncurry_apply_pair]
  have hl : (Slice.from (List.slice 0 c.val out.val) (by scalar_tac) : Slice U8).len =
      (Slice.from (List.slice 0 c.val e.rest.val) (by scalar_tac) : Slice U8).len := by
    apply UScalar.eq_of_val_eq
    simp [List.slice]
    omega
  have hlen : (Slice.from (List.slice 0 c.val e.rest.val) (by scalar_tac) : Slice U8).length =
      c.val := by
    simp [List.slice]
    omega
  simp only [hl, ↓reduceIte, bind_ok, uncurry_apply_pair, hlen, ↓reduceDIte]
  refine ⟨c, _, _, _, rfl, by rw [hcv, Nat.min_comm], ?_, ?_, ?_⟩
  · simp only [Slice.from_val, List.setSlice!, List.slice, List.take_zero, List.nil_append,
      List.drop_zero, Nat.sub_zero, List.length_take, Nat.zero_add]
    rw [show min (min c.val e.rest.val.length) out.val.length = c.val by omega]
    simp
  · simp
    omega
  · simp

#print axioms putBytes_writes

/-! ## `PutArray` -/

/-- `PutArray::new(a)` writes the bytes of `a`. -/
theorem putArray_writes {N : Usize} (a : Array U8 N) (e : emit.PutArray N)
    (he : emit.PutArray.new a = ok e) :
    Writes (emit.PutArray.Insts.Fictionet_codecEmitEmit N) e a.val := by
  simp only [emit.PutArray.new, ok.injEq] at he
  subst he
  refine writes_of_step (fun e W => W = e.bytes.val.drop e.at.val) ?_ (by simp)
  intro e W hW out
  subst hW
  have hN : e.bytes.val.length = N.val := e.bytes.property
  generalize ha : core.cmp.impls.OrdUsize.min e.at N = a
  have hav : a.val = min e.at.val N.val := by rw [← ha]; simp
  have hsub : (core.num.Usize.saturating_sub N a).val = N.val - a.val := usize_sat_sub_val N a
  generalize hi : core.num.Usize.saturating_sub N a = i at hsub
  generalize hc : core.cmp.impls.OrdUsize.min i (Slice.len out) = c
  have hcv : c.val = min (N.val - a.val) out.val.length := by rw [← hc]; simp [hsub]
  have hadd : (core.num.Usize.saturating_add a c).val = a.val + c.val := by
    have := usize_sat_add_val a c
    scalar_tac
  generalize hd : core.num.Usize.saturating_add a c = d at hadd
  have h1 : a ≤ d ∧ d.val ≤ (Array.to_slice e.bytes).length := by
    simp [Array.to_slice, hN]; scalar_tac
  have h2 : c.val ≤ out.length := by scalar_tac
  simp only [
    emit.PutArray.Insts.Fictionet_codecEmitEmit.emit, lift, bind_ok, ha, hi, hc, hd,
    core.slice.Slice.get, core.slice.Slice.get_mut,
    core.slice.index.SliceIndexRangeUsizeSlice.get,
    core.slice.index.SliceIndexRangeToUsizeSlice.get_mut, h1, h2, and_self, ↓reduceIte,
    core.slice.Slice.copy_from_slice, uncurry_apply_pair]
  have hl : (Slice.from (List.slice 0 c.val out.val) (by scalar_tac) : Slice U8).len =
      (Slice.from (List.slice a.val d.val (Array.to_slice e.bytes).val) (by scalar_tac) :
        Slice U8).len := by
    apply UScalar.eq_of_val_eq
    simp [List.slice, Array.to_slice, hN]
    omega
  have hlen : (Slice.from (List.slice a.val d.val (Array.to_slice e.bytes).val) (by scalar_tac) :
      Slice U8).length = c.val := by
    simp [List.slice, Array.to_slice, hN]
    omega
  simp only [hl, ↓reduceIte, bind_ok, hlen, ↓reduceDIte]
  have hda : e.bytes.val.drop e.at.val = e.bytes.val.drop a.val := by
    by_cases h : e.at.val ≤ N.val
    · rw [hav, Nat.min_eq_left h]
    · rw [List.drop_of_length_le (by omega), List.drop_of_length_le (by omega)]
  have hW : (e.bytes.val.drop a.val).length = N.val - a.val := by simp [hN]
  rw [hda]
  refine ⟨c, _, _, _, rfl, by rw [hcv, hW, Nat.min_comm], ?_, ?_, ?_⟩
  · simp only [Slice.from_val, List.setSlice!, List.slice, List.take_zero, List.nil_append,
      Nat.sub_zero, List.length_take, Nat.zero_add, Array.to_slice]
    rw [show d.val - a.val = c.val by omega, hW,
      show min (min c.val (N.val - a.val)) out.val.length = c.val by omega, List.take_take,
      Nat.min_self]
  · rw [hW]
    simp only [decide_eq_true_eq]
    scalar_tac
  · simp only [List.drop_drop, hadd]

#print axioms putArray_writes

/-! ## `PutUint` -/

/-- What a byte order's `Endian::byte` must do for `PutUint` to write
`enc w v`, the number `v` in `w` bytes: `enc w v` has `w` bytes, and
`byte(v, i, w)` gives byte `i` of it. Proved below for `Be` and `Le`. -/
structure EndianBytes {E : Type} (I : parse.Endian E) (enc : Nat → Nat → Bytes) : Prop where
  length : ∀ w n, (enc w n).length = w
  byte : ∀ (w : Nat) (v : U64) (i wi : U32), w ≤ 8 → wi.val = w → i.val < w →
    ∃ b, I.byte v i wi = ok b ∧ (enc w v.val)[i.val]? = some b

theorem u32_sat_sub_val (a b : U32) :
    (core.num.U32.saturating_sub a b).val = a.val - b.val := by
  change (max 0 (a.val - b.val)) % 2 ^ UScalarTy.U32.numBits = _
  rw [Nat.zero_max, Nat.mod_eq_of_lt]
  have := a.hmax
  have := Nat.two_pow_pos UScalarTy.U32.numBits
  scalar_tac

/-- `shifted_down(v, k)`, for `k < 8`: the digit of `256 ^ k`. -/
theorem shifted_down_eq (v : U64) (k : U32) (hk : k.val < 8) :
    parse.shifted_down v k = ok (byte (v.val / 256 ^ k.val)) := by
  have hk' : k < 8#u32 := by scalar_tac
  obtain ⟨m, hm, hmv⟩ := ok_of_spec (U32.mul_spec (x := k) (y := 8#u32) (by scalar_tac))
  have hmv' : m.val = 8 * k.val := by rw [hmv]; simp; ring
  obtain ⟨z, hz, hzv, -⟩ := ok_of_spec (U64.ShiftRight_spec v m (by scalar_tac))
  simp only [parse.shifted_down, hk', ↓reduceIte, hm, bind_ok, hz]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq, byte_val, hzv, Nat.shiftRight_eq_div_pow, hmv', pow_mul]
  rfl

/-- `Be` writes a number most significant byte first. -/
theorem be_bytes : EndianBytes parse.Be.Insts.Fictionet_codecParseEndian beBytes := by
  refine ⟨length_beBytes, fun w v i wi hw hwi hi => ?_⟩
  refine ⟨_, ?_, beBytes_getElem? w v.val i.val hi⟩
  simp only [parse.Be.Insts.Fictionet_codecParseEndian.byte, lift, bind_ok]
  have h1 : (core.num.U32.saturating_add i 1#u32).val = i.val + 1 := by
    rw [core.num.U32.saturating_add_val_eq]; scalar_tac
  generalize core.num.U32.saturating_add i 1#u32 = j at h1 ⊢
  have h2 : (core.num.U32.saturating_sub wi j).val = w - 1 - i.val := by
    rw [u32_sat_sub_val]; omega
  generalize core.num.U32.saturating_sub wi j = k at h2 ⊢
  rw [shifted_down_eq v k (by omega), h2]

#print axioms be_bytes

/-- `Le` writes a number least significant byte first. -/
theorem le_bytes : EndianBytes parse.Le.Insts.Fictionet_codecParseEndian leBytes := by
  refine ⟨length_leBytes, fun w v i wi hw hwi hi => ?_⟩
  refine ⟨_, ?_, leBytes_getElem? w v.val i.val hi⟩
  simp only [parse.Le.Insts.Fictionet_codecParseEndian.byte]
  rw [shifted_down_eq v i (by omega)]

#print axioms le_bytes

section PutUint

variable {E : Type} (I : parse.Endian E) (enc : Nat → Nat → Bytes) (law : EndianBytes I enc)
  {N : Usize}

include law in
/-- The loop of `PutUint::emit`: from byte `at` of the number and place
`written` of the room, it writes bytes of `enc N value` into the room
until either runs out. -/
theorem putUint_loop (hN : N.val ≤ 8) (width : U32) (hwid : width.val = N.val) :
    ∀ (m : Nat) (self : emit.PutUint E N) (out : Slice U8) (written : Usize),
    out.val.length - written.val = m → self.at.val ≤ N.val → written.val ≤ out.val.length →
    ∃ self' out' written',
      emit.PutUint.Insts.Fictionet_codecEmitEmit.emit_loop I self out width written =
        ok (self', out', written') ∧
      written'.val = written.val + min m (N.val - self.at.val) ∧
      self'.at.val = self.at.val + min m (N.val - self.at.val) ∧
      self'.value = self.value ∧
      out'.val = out.val.take written.val ++
        ((enc N.val self.value.val).drop self.at.val).take (min m (N.val - self.at.val)) ++
        out.val.drop (written.val + min m (N.val - self.at.val)) := by
  intro m
  induction m with
  | zero =>
    intro self out written hm hat hw
    have hlt : ¬ written < Slice.len out := by scalar_tac
    rw [emit.PutUint.Insts.Fictionet_codecEmitEmit.emit_loop]
    simp only [hlt, ↓reduceIte]
    refine ⟨self, out, written, rfl, by simp, by simp, rfl, ?_⟩
    simp
  | succ m ih =>
    intro self out written hm hat hw
    have hlt : written < Slice.len out := by scalar_tac
    by_cases hdone : self.at.val = N.val
    · have hge : ¬ core.convert.num.FromUsizeU8.from self.at < N := by
        have := core.convert.num.FromUsizeU8.from_val_eq self.at
        scalar_tac
      rw [emit.PutUint.Insts.Fictionet_codecEmitEmit.emit_loop]
      simp only [hlt, ↓reduceIte, lift, bind_ok, hge]
      refine ⟨self, out, written, rfl, by simp [hdone], by simp [hdone], rfl, ?_⟩
      simp [hdone]
    · have hat' : core.convert.num.FromUsizeU8.from self.at < N := by
        have := core.convert.num.FromUsizeU8.from_val_eq self.at
        scalar_tac
      have hi : (core.convert.num.FromU32U8.from self.at).val < N.val := by
        rw [core.convert.num.FromU32U8.from_val_eq]; omega
      obtain ⟨b, hb, hbv⟩ := law.byte N.val self.value (core.convert.num.FromU32U8.from self.at)
        width hN hwid hi
      rw [core.convert.num.FromU32U8.from_val_eq] at hbv
      have hget : out[written]? = some (out.val[written.val]'(by scalar_tac)) := by
        simp [Slice.getElem?_Usize_eq]
      have hsa : (core.num.U8.saturating_add self.at 1#u8).val = self.at.val + 1 := by
        rw [core.num.U8.saturating_add_val_eq]; scalar_tac
      have hsw : (core.num.Usize.saturating_add written 1#usize).val = written.val + 1 := by
        rw [usize_sat_add_val]; scalar_tac
      rw [emit.PutUint.Insts.Fictionet_codecEmitEmit.emit_loop]
      simp only [hlt, ↓reduceIte, lift, bind_ok, hat', core.slice.Slice.get_mut,
        core.slice.index.Usize.get_mut, hget, hb]
      obtain ⟨self', out', written', hl, h1, h2, h3, h4⟩ :=
        ih { self with «at» := core.num.U8.saturating_add self.at 1#u8 }
          (out.set_opt written (some b)) (core.num.Usize.saturating_add written 1#usize)
          (by simp [hsw]; omega) (by simp [hsa]; omega) (by simp [hsw]; omega)
      simp only [hsa, hsw] at h1 h2 h3 h4
      refine ⟨self', out', written', hl, ?_, ?_, h3, ?_⟩
      · rw [h1]; omega
      · rw [h2]; omega
      · have hk : min (m + 1) (N.val - self.at.val) = min m (N.val - (self.at.val + 1)) + 1 := by
          omega
        have hlen : (enc N.val self.value.val).length = N.val := law.length _ _
        have hd : (enc N.val self.value.val).drop self.at.val =
            b :: (enc N.val self.value.val).drop (self.at.val + 1) := by
          rw [List.drop_eq_getElem_cons (by omega)]
          congr 1
          rw [List.getElem?_eq_getElem (by omega)] at hbv
          exact Option.some.inj hbv
        rw [h4, hk, hd, List.take_succ_cons]
        simp only [Slice.set_opt_val_eq, set_opt_some]
        rw [take_set_succ _ _ _ (by scalar_tac), List.drop_set_of_lt (by omega)]
        rw [show written.val + (min m (N.val - (self.at.val + 1)) + 1) =
          written.val + 1 + min m (N.val - (self.at.val + 1)) by omega]
        simp

include law in
/-- `PutUint<N, E>::new(v)` writes `enc N v`, given that `E`'s
`Endian::byte` gives the bytes of `enc`. -/
theorem putUint_writes (v : U64) (e : emit.PutUint E N) (he : emit.PutUint.new E N v = ok e) :
    Writes (emit.PutUint.Insts.Fictionet_codecEmitEmit N I) e (enc N.val v.val) := by
  have hN : 1 ≤ N.val ∧ N.val ≤ 8 := by
    unfold emit.PutUint.new emit.PutUint.WIDTH at he
    simp only [massert] at he
    split at he <;> simp_all
    split at he <;> simp_all
  have he' : e = { value := v, «at» := 0#u8, order := () } := by
    unfold emit.PutUint.new emit.PutUint.WIDTH at he
    simp only [massert] at he
    split at he <;> simp_all
  subst he'
  refine writes_of_step (fun e W => e.value = v ∧ e.at.val ≤ N.val ∧
    W = (enc N.val v.val).drop e.at.val) ?_ ⟨rfl, by simp, by simp⟩
  rintro e W ⟨hv, hat, rfl⟩ out
  have hlen : (enc N.val v.val).length = N.val := law.length _ _
  have hmin : core.cmp.impls.OrdUsize.min N 8#usize = N := by
    simp only [core.cmp.impls.OrdUsize.min]; split <;> scalar_tac
  have hwid : (UScalar.cast .U32 N).val = N.val := by
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)]
  obtain ⟨self', out', written', hl, h1, h2, h3, h4⟩ :=
    putUint_loop I enc law hN.2 _ hwid out.val.length e out 0#usize (by simp) hat (by simp)
  have h0 : (0#usize : Usize).val = 0 := rfl
  have hW : ((enc N.val v.val).drop e.at.val).length = N.val - e.at.val := by simp [hlen]
  simp only [h0, Nat.zero_add, hv, List.take_zero, List.nil_append] at h1 h2 h4
  simp only [emit.PutUint.Insts.Fictionet_codecEmitEmit.emit, lift, bind_ok, hmin, hl,
    uncurry_apply_pair]
  have hfrom := core.convert.num.FromUsizeU8.from_val_eq self'.at
  refine ⟨_, _, _, _, rfl, by rw [h1, hW], by rw [h4, h1], ?_, ?_⟩
  · rw [h1, hW, decide_eq_true_eq]
    constructor
    · intro h
      have : self'.at.val ≥ N.val := by scalar_tac
      omega
    · intro h
      scalar_tac
  · refine ⟨by rw [h3, hv], by omega, ?_⟩
    rw [List.drop_drop, h1, h2]

end PutUint

#print axioms putUint_writes

/-- `PutUint<N, Be>::new(v)` writes `v` big-endian in `N` bytes. -/
theorem putUint_be_writes {N : Usize} (v : U64) (e : emit.PutUint parse.Be N)
    (he : emit.PutUint.new parse.Be N v = ok e) :
    Writes (emit.PutUint.Insts.Fictionet_codecEmitEmit N parse.Be.Insts.Fictionet_codecParseEndian)
      e (beBytes N.val v.val) :=
  putUint_writes _ _ be_bytes v e he

/-- `PutUint<N, Le>::new(v)` writes `v` little-endian in `N` bytes. -/
theorem putUint_le_writes {N : Usize} (v : U64) (e : emit.PutUint parse.Le N)
    (he : emit.PutUint.new parse.Le N v = ok e) :
    Writes (emit.PutUint.Insts.Fictionet_codecEmitEmit N parse.Le.Insts.Fictionet_codecParseEndian)
      e (leBytes N.val v.val) :=
  putUint_writes _ _ le_bytes v e he

#print axioms putUint_be_writes
#print axioms putUint_le_writes

/-! ## `Seq` -/

section Seq

variable {A B : Type} (IA : emit.Emit A) (IB : emit.Emit B)

/-- What a `Seq` emitter state has left to write: the second part's bytes,
after the first part's unless it is on the second. -/
def SeqLeft (s : parse.Seq A B) (W : Bytes) : Prop :=
  ∃ WB, Writes IB s.second WB ∧
    if s.on_second then W = WB else ∃ WA, Writes IA s.first WA ∧ W = WA ++ WB

theorem seqLeft_step (s : parse.Seq A B) (W : Bytes) (h : SeqLeft IA IB s W) :
    EmitStep (parse.Seq.Insts.Fictionet_codecEmitEmit IA IB) (SeqLeft IA IB) s W := by
  intro out
  obtain ⟨WB, hb, hW⟩ := h
  cases hon : s.on_second
  · simp only [hon, Bool.false_eq_true, ↓reduceIte] at hW
    obtain ⟨WA, ha, rfl⟩ := hW
    obtain ⟨c, d, t, out1, h1, h2, h3, h4, h5⟩ := ha.step out
    simp only [
      parse.Seq.Insts.Fictionet_codecEmitEmit.emit, hon, Bool.false_eq_true, ↓reduceIte, h1,
      bind_ok, uncurry_apply_pair]
    cases d
    · have hc : c.val < WA.length := by
        have := h4.not.mp (by simp); omega
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨c, false, _, out1, rfl, by simp; omega, ?_, by simp; omega, ?_⟩
      · rw [h3, List.take_append_of_le_length (by omega)]
      · refine ⟨WB, hb, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, h5, by rw [List.drop_append_of_le_length (by omega)]⟩
    · have hc : c.val = WA.length := h4.mp rfl
      simp only [↓reduceIte]
      obtain ⟨rest, back, hr, hrv, hback⟩ := room_eq out1 c (by rw [h3]; simp; omega)
      obtain ⟨c1, d1, t1, s1, g1, g2, g3, g4, g5⟩ := hb.step rest
      have hrl : rest.val.length = out.val.length - WA.length := by
        rw [hrv, h3]; simp; omega
      have hsum : (core.num.Usize.saturating_add c c1).val = c.val + c1.val := by
        rw [usize_sat_add_val]
        have : c.val + c1.val ≤ out.val.length := by omega
        have := out.property
        omega
      simp only [hr, bind_ok, g1, uncurry_apply_pair, lift]
      refine ⟨_, d1, _, _, rfl, by rw [hsum]; simp; omega, ?_, ?_, ?_⟩
      · have hA : out1.val.take c.val = WA := by rw [h3, hc]; simp
        have hR : rest.val = out.val.drop WA.length := by rw [hrv, h3, hc]; simp
        rw [hback s1 (by rw [g3]; simp; omega), hsum, g3, hA, hR, hc, List.drop_drop,
          List.take_length_add_append, List.append_assoc]
      · rw [hsum, g4, List.length_append]; omega
      · refine ⟨_, g5, ?_⟩
        simp only [↓reduceIte]
        rw [hsum, hc, List.drop_length_add_append]
  · simp only [hon, ↓reduceIte] at hW
    subst hW
    obtain ⟨rest, back, hr, hrv, hback⟩ := room_eq out 0#usize (by simp)
    obtain ⟨c1, d1, t1, s1, g1, g2, g3, g4, g5⟩ := hb.step rest
    have hrv' : rest.val = out.val := by rw [hrv]; rfl
    have hsum : (core.num.Usize.saturating_add 0#usize c1).val = c1.val := by
      rw [usize_sat_add_val, show (0#usize : Usize).val = 0 from rfl, Nat.zero_add]
      have : c1.val ≤ out.val.length := by rw [← hrv']; omega
      have := out.property
      omega
    simp only [
      parse.Seq.Insts.Fictionet_codecEmitEmit.emit, hon, ↓reduceIte, hr, bind_ok, g1, lift,
      uncurry_apply_pair]
    refine ⟨_, d1, _, _, rfl, by rw [hsum, g2, hrv'], ?_, by rw [hsum]; exact g4, ?_⟩
    · rw [hback s1 (by rw [g3]; simp; omega), hsum, g3, hrv']
      rfl
    · refine ⟨_, g5, ?_⟩
      simp only [↓reduceIte, hsum]

/-- A `Seq` of emitters, from `Seq::new(a, b)`, writes what `a` writes and
then what `b` writes. -/
theorem seq_writes {a : A} {b : B} {WA WB : Bytes} (ha : Writes IA a WA) (hb : Writes IB b WB)
    (s : parse.Seq A B) (hs : parse.Seq.new a b = ok s) :
    Writes (parse.Seq.Insts.Fictionet_codecEmitEmit IA IB) s (WA ++ WB) := by
  simp only [parse.Seq.new, ok.injEq] at hs
  subst hs
  refine writes_of_step (SeqLeft IA IB) (seqLeft_step IA IB) ⟨WB, hb, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact ⟨WA, ha, rfl⟩

end Seq

#print axioms seq_writes


/-! ## What a `Layout`'s `emitter` gives

`Layout::emitter` either refuses a value or gives an emitter for it. The
outcome is stated as the bytes the emitter writes or the refusal. -/

/-- The call `r` to an emitter constructor gives an emitter that writes
`W`, when the outcome is `Ok W`, or refuses with `f`, when it is `Err f`. -/
def EmitsAs {S ε : Type} (I : emit.Emit S) (r : Result (core.result.Result S ε)) :
    core.result.Result Bytes ε → Prop
  | .Ok W => ∃ e, r = ok (.Ok e) ∧ Writes I e W
  | .Err f => r = ok (.Err f)

/-! ### Numbers and arrays -/

/-- A `u8` field writes its one byte. -/
theorem u8_emitter (x : U8) (bytes : Slice U8) :
    EmitsAs U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError.emitEmitInst
      (U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError.emitter x bytes)
      (.Ok (beBytes 1 x.val)) := by
  have hv := core.convert.num.FromU64U8.from_val_eq x
  obtain ⟨e, he⟩ : ∃ e, emit.PutUint.new parse.Be 1#usize (core.convert.num.FromU64U8.from x) =
      ok e := ⟨_, by unfold emit.PutUint.new emit.PutUint.WIDTH; simp [massert]; rfl⟩
  refine ⟨e, by simp [
    U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError.emitter, lift, he], ?_⟩
  have := putUint_be_writes _ e he
  rwa [hv] at this

section Int

variable {E : Type} (I : parse.Endian E) (enc : Nat → Nat → Bytes) (law : EndianBytes I enc)

include law in
/-- An `Int<u16, E>` field writes `enc 2 x`. -/
theorem int16_emitter (x : U16) (bytes : Slice U8) :
    EmitsAs
      (layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError
        I).emitEmitInst
      ((layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError
        I).emitter x bytes)
      (.Ok (enc 2 x.val)) := by
  have hv := core.convert.num.FromU64U16.from_val_eq x
  obtain ⟨e, he⟩ : ∃ e, emit.PutUint.new E 2#usize (core.convert.num.FromU64U16.from x) =
      ok e := ⟨_, by unfold emit.PutUint.new emit.PutUint.WIDTH; simp [massert]; rfl⟩
  refine ⟨e, by simp [
    layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError.emitter,
    lift, he], ?_⟩
  have := putUint_writes I enc law _ e he
  rwa [hv] at this

include law in
/-- An `Int<u32, E>` field writes `enc 4 x`. -/
theorem int32_emitter (x : U32) (bytes : Slice U8) :
    EmitsAs
      (layout.IntU32E.Insts.Fictionet_codecLayoutLayoutAU32FlawUintEU324PutUintE4UintError
        I).emitEmitInst
      ((layout.IntU32E.Insts.Fictionet_codecLayoutLayoutAU32FlawUintEU324PutUintE4UintError
        I).emitter x bytes)
      (.Ok (enc 4 x.val)) := by
  have hv := core.convert.num.FromU64U32.from_val_eq x
  obtain ⟨e, he⟩ : ∃ e, emit.PutUint.new E 4#usize (core.convert.num.FromU64U32.from x) =
      ok e := ⟨_, by unfold emit.PutUint.new emit.PutUint.WIDTH; simp [massert]; rfl⟩
  refine ⟨e, by simp [
    layout.IntU32E.Insts.Fictionet_codecLayoutLayoutAU32FlawUintEU324PutUintE4UintError.emitter,
    lift, he], ?_⟩
  have := putUint_writes I enc law _ e he
  rwa [hv] at this

include law in
/-- An `Int<u64, E>` field writes `enc 8 x`. -/
theorem int64_emitter (x : U64) (bytes : Slice U8) :
    EmitsAs
      (layout.IntU64E.Insts.Fictionet_codecLayoutLayoutAU64FlawUintEU648PutUintE8UintError
        I).emitEmitInst
      ((layout.IntU64E.Insts.Fictionet_codecLayoutLayoutAU64FlawUintEU648PutUintE8UintError
        I).emitter x bytes)
      (.Ok (enc 8 x.val)) := by
  obtain ⟨e, he⟩ : ∃ e, emit.PutUint.new E 8#usize x = ok e :=
    ⟨_, by unfold emit.PutUint.new emit.PutUint.WIDTH; simp [massert]; rfl⟩
  refine ⟨e, by simp [
    layout.IntU64E.Insts.Fictionet_codecLayoutLayoutAU64FlawUintEU648PutUintE8UintError.emitter,
    lift, core.convert.FromSame.from, he], ?_⟩
  exact putUint_writes I enc law _ e he

end Int

#print axioms int16_emitter

/-- A `[u8; N]` field writes its bytes. -/
theorem array_emitter {N : Usize} (a : Array U8 N) (bytes : Slice U8) :
    EmitsAs
      (ArrayU8N.Insts.Fictionet_codecLayoutLayoutAArrayU8NFlawReadArrayPutArrayCut N).emitEmitInst
      ((ArrayU8N.Insts.Fictionet_codecLayoutLayoutAArrayU8NFlawReadArrayPutArrayCut N).emitter
        a bytes)
      (.Ok a.val) :=
  ⟨_, by simp [
    ArrayU8N.Insts.Fictionet_codecLayoutLayoutAArrayU8NFlawReadArrayPutArrayCut.emitter,
    emit.PutArray.new], putArray_writes a _ rfl⟩

#print axioms u8_emitter
#print axioms array_emitter

/-! ### `Prefixed<P>` -/

/-- The prelude's span with the ends of a translated span. -/
def wireSpan (s : parse.Span) : Wire.Span := ⟨s.start.val, s.end.val⟩

/-- What `Prefixed<P>`'s emitter does with `span` of `bytes`, when `P`'s
numbers go up to `max` and `P` writes `n` as `enc n`: a span that is not
inside `bytes` is refused with `Span`; a span longer than `max` is refused
with `Size`; any other span is written as its length and then its bytes. -/
def prefixedWrites (max : Nat) (enc : Nat → Bytes) (span : parse.Span) (bytes : Bytes) :
    core.result.Result Bytes error.Flaw :=
  if (wireSpan span).start ≤ (wireSpan span).stop ∧ (wireSpan span).stop ≤ bytes.length then
    if (wireSpan span).len ≤ max then
      .Ok (enc (wireSpan span).len ++ (wireSpan span).of bytes)
    else .Err .Size
  else .Err .Span

/-- `Prefixed<P>`'s emitter writes `prefixedWrites`: the payload span's
length as `P` writes it, then the payload, and refuses exactly the spans
outside `bytes` and the lengths `P` cannot hold. Given that `P`'s numbers
narrow as `NumberReads` says (each length `n` up to `max` to `ofNat n`), and
that `P`'s emitter writes each such `ofNat n` as `enc n`. -/
theorem prefixed_emitter {P V PP PE PE2 : Type} (LP : layout.Layout P V error.Flaw PP PE PE2)
    (NI : parse.Number V) (max : Nat) (ofNat : Nat → V) (hN : NumberReads NI max ofNat)
    (enc : Nat → Bytes) (bytes : Slice U8)
    (hP : ∀ n, n ≤ max → EmitsAs LP.emitEmitInst (LP.emitter (ofNat n) bytes) (.Ok (enc n)))
    (span : parse.Span) :
    EmitsAs
      (layout.Prefixed.Insts.Fictionet_codecLayoutLayoutASpanFlawCountedSeqClause0_EmitterPutBytesFlaw
        LP NI).emitEmitInst
      ((layout.Prefixed.Insts.Fictionet_codecLayoutLayoutASpanFlawCountedSeqClause0_EmitterPutBytesFlaw
        LP NI).emitter span bytes)
      (prefixedWrites max enc span bytes.val) := by
  simp only [prefixedWrites, wireSpan, Wire.Span.len, Wire.Span.of,
    layout.Prefixed.Insts.Fictionet_codecLayoutLayoutASpanFlawCountedSeqClause0_EmitterPutBytesFlaw.emitter,
    parse.Span.of, core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get]
  by_cases hs : span.start.val ≤ span.end.val ∧ span.end.val ≤ bytes.val.length
  · have hs' : span.start ≤ span.end ∧ span.end.val ≤ bytes.length := ⟨hs.1, hs.2⟩
    simp only [hs', hs, and_self, ↓reduceIte, bind_ok, lift]
    obtain ⟨payload, hpe, hpv⟩ : ∃ p : Slice U8,
        Slice.from (List.slice span.start.val span.end.val bytes.val) (by scalar_tac) = p ∧
        p.val = (bytes.val.drop span.start.val).take (span.end.val - span.start.val) :=
      ⟨_, rfl, Slice.from_val _ _⟩
    simp only [hpe]
    have hlen : payload.len.val = span.end.val - span.start.val := by
      rw [Slice.len_val, Slice.length, hpv]; simp; omega
    have hcast : (UScalar.cast UScalarTy.U64 payload.len).val = span.end.val - span.start.val := by
      rw [UScalar.cast_val_eq, hlen, Nat.mod_eq_of_lt]
      have := payload.len.hBounds
      cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]; omega
    generalize UScalar.cast UScalarTy.U64 payload.len = i1 at hcast
    obtain ⟨M, hM, hMv⟩ := hN.max_eq
    simp only [parse.narrow, hM, bind_ok]
    by_cases hle : span.end.val - span.start.val ≤ max
    · have hiM : i1 ≤ M := by scalar_tac
      have hx := hN.narrow i1 (by omega)
      obtain ⟨h, hh, hwr⟩ := hP i1.val (by omega)
      simp only [hiM, ↓reduceIte, hx, bind_ok, hh, emit.PutBytes.new, parse.Seq.new, hle]
      refine ⟨_, rfl, ?_⟩
      rw [hcast] at hwr
      rw [← hpv]
      exact seq_writes _ _ hwr (putBytes_writes payload _ rfl) _ rfl
    · have hiM : ¬ i1 ≤ M := by scalar_tac
      simp only [hiM, ↓reduceIte, hle, bind_ok]
      rfl
  · have hs' : ¬ (span.start ≤ span.end ∧ span.end.val ≤ bytes.length) := fun h => hs ⟨h.1, h.2⟩
    simp only [hs', hs, ↓reduceIte, bind_ok]
    rfl

#print axioms prefixed_emitter

/-! ### The `Prefixed` length types codec has -/

/-- `bytes(u8)`: the length in one byte, then the payload; refused when the
span is outside `bytes` or longer than 255. -/
theorem prefixed_u8_emitter (bytes : Slice U8) (span : parse.Span) :
    EmitsAs
      (layout.Prefixed.Insts.Fictionet_codecLayoutLayoutASpanFlawCountedSeqClause0_EmitterPutBytesFlaw
        U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError
        U8.Insts.Fictionet_codecParseNumber).emitEmitInst
      ((layout.Prefixed.Insts.Fictionet_codecLayoutLayoutASpanFlawCountedSeqClause0_EmitterPutBytesFlaw
        U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError
        U8.Insts.Fictionet_codecParseNumber).emitter span bytes)
      (prefixedWrites 255 (beBytes 1) span bytes.val) := by
  refine prefixed_emitter _ _ 255 (uintOf .U8) u8_number (beBytes 1) bytes
    (fun n hn => ?_) span
  have hv : (uintOf .U8 n).val = n := by rw [uintOf_val]; simp [UScalarTy.numBits]; omega
  have := u8_emitter (uintOf .U8 n) bytes
  rwa [hv] at this

section PrefixedInt

variable {E : Type} (I : parse.Endian E) (enc : Nat → Nat → Bytes) (law : EndianBytes I enc)

include law in
/-- `bytes(u16)` in byte order `E`: the length as `enc 2`, then the payload;
refused when the span is outside `bytes` or longer than 65535. -/
theorem prefixed_int16_emitter (bytes : Slice U8) (span : parse.Span) :
    EmitsAs
      (layout.Prefixed.Insts.Fictionet_codecLayoutLayoutASpanFlawCountedSeqClause0_EmitterPutBytesFlaw
        (layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError I)
        U16.Insts.Fictionet_codecParseNumber).emitEmitInst
      ((layout.Prefixed.Insts.Fictionet_codecLayoutLayoutASpanFlawCountedSeqClause0_EmitterPutBytesFlaw
        (layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError I)
        U16.Insts.Fictionet_codecParseNumber).emitter span bytes)
      (prefixedWrites 65535 (enc 2) span bytes.val) := by
  refine prefixed_emitter _ _ 65535 (uintOf .U16) u16_number (enc 2) bytes
    (fun n hn => ?_) span
  have hv : (uintOf .U16 n).val = n := by rw [uintOf_val]; simp [UScalarTy.numBits]; omega
  have := int16_emitter I enc law (uintOf .U16 n) bytes
  rwa [hv] at this

include law in
/-- `bytes(u32)` in byte order `E`: the length as `enc 4`, then the payload;
refused when the span is outside `bytes` or longer than `2^32 - 1`. -/
theorem prefixed_int32_emitter (bytes : Slice U8) (span : parse.Span) :
    EmitsAs
      (layout.Prefixed.Insts.Fictionet_codecLayoutLayoutASpanFlawCountedSeqClause0_EmitterPutBytesFlaw
        (layout.IntU32E.Insts.Fictionet_codecLayoutLayoutAU32FlawUintEU324PutUintE4UintError I)
        U32.Insts.Fictionet_codecParseNumber).emitEmitInst
      ((layout.Prefixed.Insts.Fictionet_codecLayoutLayoutASpanFlawCountedSeqClause0_EmitterPutBytesFlaw
        (layout.IntU32E.Insts.Fictionet_codecLayoutLayoutAU32FlawUintEU324PutUintE4UintError I)
        U32.Insts.Fictionet_codecParseNumber).emitter span bytes)
      (prefixedWrites 4294967295 (enc 4) span bytes.val) := by
  refine prefixed_emitter _ _ 4294967295 (uintOf .U32) u32_number (enc 4) bytes
    (fun n hn => ?_) span
  have hv : (uintOf .U32 n).val = n := by rw [uintOf_val]; simp [UScalarTy.numBits]; omega
  have := int32_emitter I enc law (uintOf .U32 n) bytes
  rwa [hv] at this

include law in
/-- `bytes(u64)` in byte order `E`: the length as `enc 8`, then the payload;
refused when the span is outside `bytes` or longer than `2^64 - 1`. -/
theorem prefixed_int64_emitter (bytes : Slice U8) (span : parse.Span) :
    EmitsAs
      (layout.Prefixed.Insts.Fictionet_codecLayoutLayoutASpanFlawCountedSeqClause0_EmitterPutBytesFlaw
        (layout.IntU64E.Insts.Fictionet_codecLayoutLayoutAU64FlawUintEU648PutUintE8UintError I)
        U64.Insts.Fictionet_codecParseNumber).emitEmitInst
      ((layout.Prefixed.Insts.Fictionet_codecLayoutLayoutASpanFlawCountedSeqClause0_EmitterPutBytesFlaw
        (layout.IntU64E.Insts.Fictionet_codecLayoutLayoutAU64FlawUintEU648PutUintE8UintError I)
        U64.Insts.Fictionet_codecParseNumber).emitter span bytes)
      (prefixedWrites 18446744073709551615 (enc 8) span bytes.val) := by
  refine prefixed_emitter _ _ 18446744073709551615 (uintOf .U64) u64_number (enc 8) bytes
    (fun n hn => ?_) span
  have hv : (uintOf .U64 n).val = n := by rw [uintOf_val]; simp [UScalarTy.numBits]; omega
  have := int64_emitter I enc law (uintOf .U64 n) bytes
  rwa [hv] at this

end PrefixedInt

/-- `bytes(u16)` big-endian: the length in two bytes, most significant first. -/
theorem prefixed_u16_be_emitter (bytes : Slice U8) (span : parse.Span) :
    EmitsAs
      (layout.Prefixed.Insts.Fictionet_codecLayoutLayoutASpanFlawCountedSeqClause0_EmitterPutBytesFlaw
        (layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError
          parse.Be.Insts.Fictionet_codecParseEndian)
        U16.Insts.Fictionet_codecParseNumber).emitEmitInst
      ((layout.Prefixed.Insts.Fictionet_codecLayoutLayoutASpanFlawCountedSeqClause0_EmitterPutBytesFlaw
        (layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError
          parse.Be.Insts.Fictionet_codecParseEndian)
        U16.Insts.Fictionet_codecParseNumber).emitter span bytes)
      (prefixedWrites 65535 (beBytes 2) span bytes.val) :=
  prefixed_int16_emitter _ _ be_bytes bytes span

/-- `bytes(u16)` little-endian: the length in two bytes, least significant
first. -/
theorem prefixed_u16_le_emitter (bytes : Slice U8) (span : parse.Span) :
    EmitsAs
      (layout.Prefixed.Insts.Fictionet_codecLayoutLayoutASpanFlawCountedSeqClause0_EmitterPutBytesFlaw
        (layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError
          parse.Le.Insts.Fictionet_codecParseEndian)
        U16.Insts.Fictionet_codecParseNumber).emitEmitInst
      ((layout.Prefixed.Insts.Fictionet_codecLayoutLayoutASpanFlawCountedSeqClause0_EmitterPutBytesFlaw
        (layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError
          parse.Le.Insts.Fictionet_codecParseEndian)
        U16.Insts.Fictionet_codecParseNumber).emitter span bytes)
      (prefixedWrites 65535 (leBytes 2) span bytes.val) :=
  prefixed_int16_emitter _ _ le_bytes bytes span

/-- `bytes(u32)` big-endian: the length in four bytes, most significant
first. -/
theorem prefixed_u32_be_emitter (bytes : Slice U8) (span : parse.Span) :
    EmitsAs
      (layout.Prefixed.Insts.Fictionet_codecLayoutLayoutASpanFlawCountedSeqClause0_EmitterPutBytesFlaw
        (layout.IntU32E.Insts.Fictionet_codecLayoutLayoutAU32FlawUintEU324PutUintE4UintError
          parse.Be.Insts.Fictionet_codecParseEndian)
        U32.Insts.Fictionet_codecParseNumber).emitEmitInst
      ((layout.Prefixed.Insts.Fictionet_codecLayoutLayoutASpanFlawCountedSeqClause0_EmitterPutBytesFlaw
        (layout.IntU32E.Insts.Fictionet_codecLayoutLayoutAU32FlawUintEU324PutUintE4UintError
          parse.Be.Insts.Fictionet_codecParseEndian)
        U32.Insts.Fictionet_codecParseNumber).emitter span bytes)
      (prefixedWrites 4294967295 (beBytes 4) span bytes.val) :=
  prefixed_int32_emitter _ _ be_bytes bytes span

/-- `bytes(u32)` little-endian: the length in four bytes, least significant
first. -/
theorem prefixed_u32_le_emitter (bytes : Slice U8) (span : parse.Span) :
    EmitsAs
      (layout.Prefixed.Insts.Fictionet_codecLayoutLayoutASpanFlawCountedSeqClause0_EmitterPutBytesFlaw
        (layout.IntU32E.Insts.Fictionet_codecLayoutLayoutAU32FlawUintEU324PutUintE4UintError
          parse.Le.Insts.Fictionet_codecParseEndian)
        U32.Insts.Fictionet_codecParseNumber).emitEmitInst
      ((layout.Prefixed.Insts.Fictionet_codecLayoutLayoutASpanFlawCountedSeqClause0_EmitterPutBytesFlaw
        (layout.IntU32E.Insts.Fictionet_codecLayoutLayoutAU32FlawUintEU324PutUintE4UintError
          parse.Le.Insts.Fictionet_codecParseEndian)
        U32.Insts.Fictionet_codecParseNumber).emitter span bytes)
      (prefixedWrites 4294967295 (leBytes 4) span bytes.val) :=
  prefixed_int32_emitter _ _ le_bytes bytes span

/-- `bytes(u64)` big-endian: the length in eight bytes, most significant
first. -/
theorem prefixed_u64_be_emitter (bytes : Slice U8) (span : parse.Span) :
    EmitsAs
      (layout.Prefixed.Insts.Fictionet_codecLayoutLayoutASpanFlawCountedSeqClause0_EmitterPutBytesFlaw
        (layout.IntU64E.Insts.Fictionet_codecLayoutLayoutAU64FlawUintEU648PutUintE8UintError
          parse.Be.Insts.Fictionet_codecParseEndian)
        U64.Insts.Fictionet_codecParseNumber).emitEmitInst
      ((layout.Prefixed.Insts.Fictionet_codecLayoutLayoutASpanFlawCountedSeqClause0_EmitterPutBytesFlaw
        (layout.IntU64E.Insts.Fictionet_codecLayoutLayoutAU64FlawUintEU648PutUintE8UintError
          parse.Be.Insts.Fictionet_codecParseEndian)
        U64.Insts.Fictionet_codecParseNumber).emitter span bytes)
      (prefixedWrites 18446744073709551615 (beBytes 8) span bytes.val) :=
  prefixed_int64_emitter _ _ be_bytes bytes span

/-- `bytes(u64)` little-endian: the length in eight bytes, least significant
first. -/
theorem prefixed_u64_le_emitter (bytes : Slice U8) (span : parse.Span) :
    EmitsAs
      (layout.Prefixed.Insts.Fictionet_codecLayoutLayoutASpanFlawCountedSeqClause0_EmitterPutBytesFlaw
        (layout.IntU64E.Insts.Fictionet_codecLayoutLayoutAU64FlawUintEU648PutUintE8UintError
          parse.Le.Insts.Fictionet_codecParseEndian)
        U64.Insts.Fictionet_codecParseNumber).emitEmitInst
      ((layout.Prefixed.Insts.Fictionet_codecLayoutLayoutASpanFlawCountedSeqClause0_EmitterPutBytesFlaw
        (layout.IntU64E.Insts.Fictionet_codecLayoutLayoutAU64FlawUintEU648PutUintE8UintError
          parse.Le.Insts.Fictionet_codecParseEndian)
        U64.Insts.Fictionet_codecParseNumber).emitter span bytes)
      (prefixedWrites 18446744073709551615 (leBytes 8) span bytes.val) :=
  prefixed_int64_emitter _ _ le_bytes bytes span

/-- An `Int<u16, Be>` field writes its two bytes, most significant first. -/
theorem int16_be_emitter (x : U16) (bytes : Slice U8) :
    EmitsAs
      (layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError
        parse.Be.Insts.Fictionet_codecParseEndian).emitEmitInst
      ((layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError
        parse.Be.Insts.Fictionet_codecParseEndian).emitter x bytes)
      (.Ok (beBytes 2 x.val)) :=
  int16_emitter _ _ be_bytes x bytes

/-- An `Int<u16, Le>` field writes its two bytes, least significant first. -/
theorem int16_le_emitter (x : U16) (bytes : Slice U8) :
    EmitsAs
      (layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError
        parse.Le.Insts.Fictionet_codecParseEndian).emitEmitInst
      ((layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError
        parse.Le.Insts.Fictionet_codecParseEndian).emitter x bytes)
      (.Ok (leBytes 2 x.val)) :=
  int16_emitter _ _ le_bytes x bytes

/-- An `Int<u32, Be>` field writes its four bytes, most significant first. -/
theorem int32_be_emitter (x : U32) (bytes : Slice U8) :
    EmitsAs
      (layout.IntU32E.Insts.Fictionet_codecLayoutLayoutAU32FlawUintEU324PutUintE4UintError
        parse.Be.Insts.Fictionet_codecParseEndian).emitEmitInst
      ((layout.IntU32E.Insts.Fictionet_codecLayoutLayoutAU32FlawUintEU324PutUintE4UintError
        parse.Be.Insts.Fictionet_codecParseEndian).emitter x bytes)
      (.Ok (beBytes 4 x.val)) :=
  int32_emitter _ _ be_bytes x bytes

/-- An `Int<u32, Le>` field writes its four bytes, least significant first. -/
theorem int32_le_emitter (x : U32) (bytes : Slice U8) :
    EmitsAs
      (layout.IntU32E.Insts.Fictionet_codecLayoutLayoutAU32FlawUintEU324PutUintE4UintError
        parse.Le.Insts.Fictionet_codecParseEndian).emitEmitInst
      ((layout.IntU32E.Insts.Fictionet_codecLayoutLayoutAU32FlawUintEU324PutUintE4UintError
        parse.Le.Insts.Fictionet_codecParseEndian).emitter x bytes)
      (.Ok (leBytes 4 x.val)) :=
  int32_emitter _ _ le_bytes x bytes

/-- An `Int<u64, Be>` field writes its eight bytes, most significant first. -/
theorem int64_be_emitter (x : U64) (bytes : Slice U8) :
    EmitsAs
      (layout.IntU64E.Insts.Fictionet_codecLayoutLayoutAU64FlawUintEU648PutUintE8UintError
        parse.Be.Insts.Fictionet_codecParseEndian).emitEmitInst
      ((layout.IntU64E.Insts.Fictionet_codecLayoutLayoutAU64FlawUintEU648PutUintE8UintError
        parse.Be.Insts.Fictionet_codecParseEndian).emitter x bytes)
      (.Ok (beBytes 8 x.val)) :=
  int64_emitter _ _ be_bytes x bytes

/-- An `Int<u64, Le>` field writes its eight bytes, least significant first. -/
theorem int64_le_emitter (x : U64) (bytes : Slice U8) :
    EmitsAs
      (layout.IntU64E.Insts.Fictionet_codecLayoutLayoutAU64FlawUintEU648PutUintE8UintError
        parse.Le.Insts.Fictionet_codecParseEndian).emitEmitInst
      ((layout.IntU64E.Insts.Fictionet_codecLayoutLayoutAU64FlawUintEU648PutUintE8UintError
        parse.Le.Insts.Fictionet_codecParseEndian).emitter x bytes)
      (.Ok (leBytes 8 x.val)) :=
  int64_emitter _ _ le_bytes x bytes

#print axioms prefixed_u8_emitter
#print axioms prefixed_u16_be_emitter
#print axioms prefixed_u16_le_emitter
#print axioms prefixed_u32_be_emitter
#print axioms prefixed_u32_le_emitter
#print axioms prefixed_u64_be_emitter
#print axioms prefixed_u64_le_emitter
#print axioms int16_be_emitter
#print axioms int16_le_emitter
#print axioms int32_be_emitter
#print axioms int32_le_emitter
#print axioms int64_be_emitter
#print axioms int64_le_emitter

/-! ### `layout::tagged` -/

/-- What `layout::tagged` does, from what the tag's and the choice's
emitters do: when both give emitters, an emitter that writes the tag's
bytes and then the choice's; when the choice refuses, its refusal; when
only the tag refuses, the tag's refusal. Each refusal goes through
`From` into the layout's error. -/
theorem tagged_emitter {G T E V0 Er0 P0 Em0 C0 V1 Er1 P1 Em1 C1 : Type}
    (LG : layout.Layout G V0 Er0 P0 Em0 C0) (LT : layout.Layout T V1 Er1 P1 Em1 C1)
    (FG : core.convert.From E Er0) (FT : core.convert.From E Er1) (tag : V0) (value : V1)
    (bytes : Slice U8) (oG : core.result.Result Bytes Er0) (oT : core.result.Result Bytes Er1)
    (hG : EmitsAs LG.emitEmitInst (LG.emitter tag bytes) oG)
    (hT : EmitsAs LT.emitEmitInst (LT.emitter value bytes) oT) :
    match oT, oG with
    | .Ok WT, .Ok WG =>
      EmitsAs (parse.Seq.Insts.Fictionet_codecEmitEmit LG.emitEmitInst LT.emitEmitInst)
        (layout.tagged LG LT FG FT tag value bytes) (.Ok (WG ++ WT))
    | .Err f, _ => layout.tagged LG LT FG FT tag value bytes =
        (do let t ← FT.from f; ok (.Err t))
    | .Ok _, .Err f => layout.tagged LG LT FG FT tag value bytes =
        (do let t ← FG.from f; ok (.Err t)) := by
  cases oT with
  | Err f =>
    simp only [EmitsAs] at hT
    simp only [layout.tagged, hT, bind_ok]
  | Ok WT =>
    obtain ⟨c, hc, hcw⟩ := hT
    cases oG with
    | Err f =>
      simp only [EmitsAs] at hG
      simp only [layout.tagged, hc, hG, bind_ok]
    | Ok WG =>
      obtain ⟨g, hg, hgw⟩ := hG
      simp only [layout.tagged, hc, hg, bind_ok, parse.Seq.new]
      exact ⟨_, rfl, seq_writes _ _ hgw hcw _ rfl⟩

#print axioms tagged_emitter

/-! ## `PutLine` -/

/-- `contains` on bytes: whether the byte is one of them. -/
theorem slice_contains (s : Slice U8) (x : U8) :
    core.slice.Slice.contains core.cmp.PartialEqU8 s x = ok (decide (x ∈ s.val)) := by
  simp only [core.slice.Slice.contains]
  generalize s.val = l
  induction l with
  | nil => rfl
  | cons y l ih =>
    by_cases h : x = y
    · simp [List.anyM, h]; rfl
    · simp [List.anyM, h, ih]

/-- What a `PutLine` state has left to write: what its line emitter has
left and then the delimiter, or nothing once the delimiter is written. -/
def LineLeft (DELIM : U8) (e : emit.PutLine DELIM) (W : Bytes) : Prop :=
  (e.ended = false ∧ ∃ L, Writes emit.PutBytes.Insts.Fictionet_codecEmitEmit e.line L ∧
    W = L ++ [DELIM]) ∨
  (e.ended = true ∧ Writes emit.PutBytes.Insts.Fictionet_codecEmitEmit e.line [] ∧ W = [])

theorem lineLeft_step (DELIM : U8) (e : emit.PutLine DELIM) (W : Bytes)
    (h : LineLeft DELIM e W) :
    EmitStep (emit.PutLine.Insts.Fictionet_codecEmitEmit DELIM) (LineLeft DELIM) e W := by
  intro out
  rcases h with ⟨hend, L, hL, rfl⟩ | ⟨hend, hL, rfl⟩
  · obtain ⟨n, d, pb, out1, h1, h2, h3, h4, h5⟩ := hL.step out
    simp only at h1
    simp only [
      emit.PutLine.Insts.Fictionet_codecEmitEmit.emit, h1, bind_ok, uncurry_apply_pair, hend]
    cases d
    · have hn : n.val < L.length := by have := h4.not.mp (by simp); omega
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨n, false, _, out1, rfl, by simp; omega, ?_, by simp; omega, ?_⟩
      · rw [h3, List.take_append_of_le_length (by omega)]
      · exact Or.inl ⟨rfl, _, h5, by rw [List.drop_append_of_le_length (by omega)]⟩
    · have hn : n.val = L.length := h4.mp rfl
      simp only [↓reduceIte, Bool.false_eq_true]
      obtain ⟨rest, back, hr, hrv, hback⟩ := room_eq out1 n (by rw [h3]; simp; omega)
      simp only [hr, bind_ok, uncurry_apply_pair, core.slice.Slice.get_mut,
        core.slice.index.Usize.get_mut, Slice.getElem?_Usize_eq]
      have h5' : Writes emit.PutBytes.Insts.Fictionet_codecEmitEmit pb [] := by
        rw [hn, List.drop_length] at h5; exact h5
      have hA : out1.val.take n.val = L := by rw [h3, hn]; simp
      have hR : rest.val = out.val.drop L.length := by rw [hrv, h3, hn]; simp
      by_cases hk : out.val.length = L.length
      · have hnone : rest.val[(0#usize : Usize).val]? = none := by
          rw [hR]; simp [hk]
        simp only [hnone]
        refine ⟨n, false, _, _, rfl, by simp; omega, ?_, by simp; omega, ?_⟩
        · have hs : rest.set_opt 0#usize none = rest := Slice.ext _ _ (by
            rw [Slice.set_opt_val_eq]; cases rest.val <;> simp [List.set_opt])
          rw [hs, hback rest rfl, hA, hR, hn]
          simp
        · exact Or.inl ⟨rfl, [], h5', by rw [hn]; simp⟩
      · have hlt : L.length < out.val.length := by omega
        have hsome : rest.val[(0#usize : Usize).val]? =
            some (out.val[L.length]'hlt) := by
          rw [hR]; simp
        have hsum : (core.num.Usize.saturating_add n 1#usize).val = n.val + 1 := by
          rw [usize_sat_add_val, show (1#usize : Usize).val = 1 from rfl]
          have := out.property
          omega
        simp only [hsome, lift, bind_ok]
        have hset : (rest.set_opt 0#usize (some DELIM)).val = DELIM :: out.val.drop (L.length + 1) := by
          rw [Slice.set_opt_val_eq, set_opt_some, hR, List.drop_eq_getElem_cons hlt]
          rfl
        refine ⟨_, true, _, _, rfl, by rw [hsum]; simp; omega, ?_, by rw [hsum]; simp; omega, ?_⟩
        · rw [hback _ (by rw [hset, hR]; simp; omega), hA, hset, hsum, hn]
          rw [List.take_of_length_le (by simp)]
          simp
        · exact Or.inr ⟨rfl, h5', by rw [hsum, hn]; simp⟩
  · obtain ⟨n, d, pb, out1, h1, h2, h3, h4, h5⟩ := hL.step out
    simp only at h1
    have hn : n.val = 0 := by simp at h2; omega
    have hd : d = true := by simpa [hn] using h4
    subst hd
    simp only [emit.PutLine.Insts.Fictionet_codecEmitEmit.emit, h1, bind_ok, uncurry_apply_pair,
      hend, ↓reduceIte]
    refine ⟨n, true, _, out1, rfl, by simp [hn], by rw [h3, hn], by simp [hn], ?_⟩
    exact Or.inr ⟨rfl, by simpa [hn] using h5, by simp⟩

/-- `PutLine::new(line)`: refuses a line that holds the delimiter, and
otherwise gives an emitter that writes the line and then the delimiter. -/
theorem putLine_emitter (DELIM : U8) (line : Slice U8) :
    EmitsAs (emit.PutLine.Insts.Fictionet_codecEmitEmit DELIM) (emit.PutLine.new DELIM line)
      (if DELIM ∈ line.val then .Err () else .Ok (line.val ++ [DELIM])) := by
  simp only [emit.PutLine.new, slice_contains, bind_ok]
  by_cases h : DELIM ∈ line.val
  · simp [h, EmitsAs]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, emit.PutBytes.new, bind_ok]
    refine ⟨_, rfl, writes_of_step (LineLeft DELIM) (lineLeft_step DELIM) ?_⟩
    exact Or.inl ⟨rfl, line.val, putBytes_writes line _ rfl, rfl⟩

#print axioms putLine_emitter

/-! ## `Each` -/

section Each

variable {I Item : Type} (II : core.iter.traits.iterator.Iterator I Item) (IE : emit.Emit Item)

/-- The iterator gives nothing now and at every later call. -/
def Exhausted (it : I) : Prop :=
  ∃ R : I → Prop, R it ∧ ∀ x, R x → ∃ x', II.next x = ok (none, x') ∧ R x'

/-- The iterator gives emitters that write `Ws` in turn, and then is
exhausted. -/
def Yields : I → List Bytes → Prop
  | it, [] => Exhausted II it
  | it, W :: Ws => ∃ item it', II.next it = ok (some item, it') ∧ Writes IE item W ∧
      Yields it' Ws

/-- What an `Each` state has left to write: the rest of the emitter it is
on, if any, then what the iterator's emitters write. -/
def EachLeft (e : emit.Each I Item) (W : Bytes) : Prop :=
  ∃ Ws, (e.now = none ∧ Yields II IE e.rest Ws ∧ W = Ws.flatten) ∨
    (∃ item Wi, e.now = some item ∧ Writes IE item Wi ∧ Yields II IE e.rest Ws ∧
      W = Wi ++ Ws.flatten)

/-- The loop's result from `written` in a room `out`: it wrote `m` more
bytes of `W`, the most the room holds, said finished exactly when that was
all of `W`, and left a state that writes the rest. -/
def LoopDone (out : Slice U8) (w : Nat) (W : Bytes)
    (r : emit.Each I Item × Slice U8 × Usize × Bool) : Prop :=
  r.2.2.1.val = w + min (out.val.length - w) W.length ∧
  r.2.1.val = out.val.take w ++ W.take (min (out.val.length - w) W.length) ++
    out.val.drop (w + min (out.val.length - w) W.length) ∧
  (r.2.2.2 = true ↔ min (out.val.length - w) W.length = W.length) ∧
  EachLeft II IE r.1 (W.drop (min (out.val.length - w) W.length))

theorem each_stopped (e : emit.Each I Item) (out : Slice U8) (w : Usize) (fin : Bool) :
    emit.Each.Insts.Fictionet_codecEmitEmit.emit_loop II IE e out w true fin =
      ok (e, out, w, fin) := by
  rw [emit.Each.Insts.Fictionet_codecEmitEmit.emit_loop]; simp

theorem each_loop (Ws : List Bytes) :
    (∀ (rest : I) (out : Slice U8) (w : Usize), Yields II IE rest Ws →
      w.val ≤ out.val.length → ∃ r,
        emit.Each.Insts.Fictionet_codecEmitEmit.emit_loop II IE { rest, now := none } out w
          false false = ok r ∧ LoopDone II IE out w.val Ws.flatten r) ∧
    (∀ (rest : I) (item : Item) (Wi : Bytes) (out : Slice U8) (w : Usize), Writes IE item Wi →
      Yields II IE rest Ws → w.val ≤ out.val.length → ∃ r,
        emit.Each.Insts.Fictionet_codecEmitEmit.emit_loop II IE { rest, now := some item } out w
          false false = ok r ∧ LoopDone II IE out w.val (Wi ++ Ws.flatten) r) := by
  -- The step on an emitter `item` the loop is on, given the loop from the
  -- next state with the same `Ws`.
  have onItem : ∀ (Ws : List Bytes) (item : Item) (Wi : Bytes) (out : Slice U8)
      (w : Usize) (t : I),
      (∀ (out : Slice U8) (w : Usize), w.val ≤ out.val.length → ∃ r,
        emit.Each.Insts.Fictionet_codecEmitEmit.emit_loop II IE { rest := t, now := none } out w
          false false = ok r ∧ LoopDone II IE out w.val Ws.flatten r) →
      Writes IE item Wi → Yields II IE t Ws → w.val ≤ out.val.length →
      ∃ r, (do
        let (s, room_back) ← emit.room out w
        let ((count, done1), emitter1, s1) ← IE.emit item s
        let written1 ← lift (core.num.Usize.saturating_add w count)
        if done1 then
          emit.Each.Insts.Fictionet_codecEmitEmit.emit_loop II IE { rest := t, now := none }
            (room_back s1) written1 false false
        else
          emit.Each.Insts.Fictionet_codecEmitEmit.emit_loop II IE
            { rest := t, now := some emitter1 } (room_back s1) written1 true false) = ok r ∧
        LoopDone II IE out w.val (Wi ++ Ws.flatten) r := by
    intro Ws item Wi out w t hA hi hy hw
    obtain ⟨room, back, hr, hrv, hback⟩ := room_eq out w hw
    obtain ⟨c, d, item1, s1, g1, g2, g3, g4, g5⟩ := hi.step room
    have hrl : room.val.length = out.val.length - w.val := by rw [hrv]; simp
    have hsum : (core.num.Usize.saturating_add w c).val = w.val + c.val := by
      rw [usize_sat_add_val]
      have := out.property
      omega
    have hout1 : (back s1).val = out.val.take w.val ++ (Wi.take c.val ++
        out.val.drop (w.val + c.val)) := by
      rw [hback s1 (by rw [g3]; simp; omega), g3, hrv, List.drop_drop]
    simp only [hr, bind_ok, uncurry_apply_pair, g1, lift]
    cases d
    · have hc : c.val < Wi.length := by have := g4.not.mp (by simp); omega
      simp only [Bool.false_eq_true, ↓reduceIte, each_stopped]
      refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩ <;> simp only
      · rw [hsum]; simp; omega
      · rw [hout1, show min (out.val.length - w.val) (Wi ++ Ws.flatten).length = c.val by
          simp; omega, List.take_append_of_le_length (by omega)]
        simp
      · simp; omega
      · rw [show min (out.val.length - w.val) (Wi ++ Ws.flatten).length = c.val by simp; omega,
          List.drop_append_of_le_length (by omega)]
        exact ⟨Ws, Or.inr ⟨item1, _, rfl, g5, hy, rfl⟩⟩
    · have hc : c.val = Wi.length := g4.mp rfl
      simp only [↓reduceIte]
      have hL : (back s1).val.length = out.val.length := by rw [hout1]; simp; omega
      have hTw : (out.val.take w.val).length = w.val := by simp; omega
      have hT : (back s1).val.take (w.val + c.val) = out.val.take w.val ++ Wi := by
        rw [hout1, hc, List.take_append, hTw, List.take_of_length_le (by simp),
          Nat.add_sub_cancel_left, List.take_append_of_le_length (by simp), List.take_take]
        simp
      have hD : ∀ j, (back s1).val.drop (w.val + c.val + j) = out.val.drop (w.val + c.val + j) := by
        intro j
        rw [hout1, hc, show w.val + Wi.length + j =
            (out.val.take w.val).length + ((Wi.take Wi.length).length + j) by simp; omega,
          List.drop_length_add_append, List.drop_length_add_append, List.drop_drop]
        congr 1
        simp
        omega
      obtain ⟨r, hr1, d1, d2, d3, d4⟩ := hA (back s1) (core.num.Usize.saturating_add w c)
        (by rw [hsum, hL]; omega)
      rw [hsum, hL] at d1 d2 d3 d4
      have hm : min (out.val.length - w.val) (Wi ++ Ws.flatten).length =
          c.val + min (out.val.length - (w.val + c.val)) Ws.flatten.length := by
        simp; omega
      refine ⟨r, hr1, ?_, ?_, ?_, ?_⟩
      · rw [d1, hm]; omega
      · rw [d2, hm, hT, ← Nat.add_assoc, hD, hc, List.take_length_add_append]
        simp
      · rw [d3, hm]; simp; omega
      · rw [hc] at d4
        rw [hm, hc, ← List.drop_drop, List.drop_left]
        exact d4
  induction Ws with
  | nil =>
    have hA : ∀ (rest : I) (out : Slice U8) (w : Usize), Yields II IE rest [] →
        w.val ≤ out.val.length → ∃ r,
          emit.Each.Insts.Fictionet_codecEmitEmit.emit_loop II IE { rest, now := none } out w
            false false = ok r ∧ LoopDone II IE out w.val ([] : List Bytes).flatten r := by
      intro rest out w hy hw
      obtain ⟨R, hR0, hR⟩ := hy
      obtain ⟨x', hx, hRx⟩ := hR rest hR0
      rw [emit.Each.Insts.Fictionet_codecEmitEmit.emit_loop]
      simp only [Bool.false_eq_true, ↓reduceIte, core.option.Option.is_none, Option.isNone,
        hx, bind_ok, uncurry_apply_pair, each_stopped]
      refine ⟨_, rfl, by simp, by simp, by simp, ⟨[], Or.inl ⟨rfl, ⟨R, hRx, hR⟩, by simp⟩⟩⟩
    refine ⟨hA, fun rest item Wi out w hi hy hw => ?_⟩
    rw [emit.Each.Insts.Fictionet_codecEmitEmit.emit_loop]
    simp only [Bool.false_eq_true, ↓reduceIte, core.option.Option.is_none, Option.isNone,
      bind_ok, uncurry_apply_pair]
    exact onItem [] item Wi out w rest (fun out w hw => hA rest out w hy hw) hi hy hw
  | cons W Ws ih =>
    have hA : ∀ (rest : I) (out : Slice U8) (w : Usize), Yields II IE rest (W :: Ws) →
        w.val ≤ out.val.length → ∃ r,
          emit.Each.Insts.Fictionet_codecEmitEmit.emit_loop II IE { rest, now := none } out w
            false false = ok r ∧ LoopDone II IE out w.val (W :: Ws).flatten r := by
      intro rest out w hy hw
      obtain ⟨item, it', hn, hi, hy'⟩ := hy
      rw [emit.Each.Insts.Fictionet_codecEmitEmit.emit_loop]
      simp only [Bool.false_eq_true, ↓reduceIte, core.option.Option.is_none, Option.isNone,
        hn, bind_ok, uncurry_apply_pair, List.flatten_cons]
      exact onItem Ws item W out w it' (fun out w hw => ih.1 it' out w hy' hw) hi hy' hw
    refine ⟨hA, fun rest item Wi out w hi hy hw => ?_⟩
    rw [emit.Each.Insts.Fictionet_codecEmitEmit.emit_loop]
    simp only [Bool.false_eq_true, ↓reduceIte, core.option.Option.is_none, Option.isNone,
      bind_ok, uncurry_apply_pair]
    exact onItem (W :: Ws) item Wi out w rest (fun out w hw => hA rest out w hy hw) hi hy hw

/-- `Each::new(items)` writes what the iterator's emitters write, one after
another, given that the iterator gives emitters writing `Ws` and is then
exhausted. -/
theorem each_writes (items : I) (Ws : List Bytes) (hy : Yields II IE items Ws)
    (e : emit.Each I Item) (he : emit.Each.new II IE items = ok e) :
    Writes (emit.Each.Insts.Fictionet_codecEmitEmit II IE) e Ws.flatten := by
  simp only [emit.Each.new, ok.injEq] at he
  subst he
  refine writes_of_step (EachLeft II IE) ?_ ⟨Ws, Or.inl ⟨rfl, hy, rfl⟩⟩
  intro e W hW out
  obtain ⟨Ws, hc⟩ := hW
  have run : ∃ r, emit.Each.Insts.Fictionet_codecEmitEmit.emit_loop II IE e out 0#usize false false =
      ok r ∧ LoopDone II IE out 0 W r := by
    rcases hc with ⟨hnow, hy, rfl⟩ | ⟨item, Wi, hnow, hi, hy, rfl⟩
    · obtain ⟨r, h1, h2⟩ := (each_loop II IE Ws).1 e.rest out 0#usize hy (by simp)
      cases e; simp only at hnow; subst hnow; exact ⟨r, h1, h2⟩
    · obtain ⟨r, h1, h2⟩ := (each_loop II IE Ws).2 e.rest item Wi out 0#usize hi hy (by simp)
      cases e; simp only at hnow; subst hnow; exact ⟨r, h1, h2⟩
  obtain ⟨⟨e', out', w', fin⟩, h1, d1, d2, d3, d4⟩ := run
  simp only [Nat.sub_zero, Nat.zero_add, List.take_zero, List.nil_append] at d1 d2 d3 d4
  rw [← d1] at d2 d3 d4
  refine ⟨w', fin, e', out', ?_, d1, d2, d3, d4⟩
  simp [emit.Each.Insts.Fictionet_codecEmitEmit.emit, h1]

end Each

#print axioms each_writes

end CodecMeaning
