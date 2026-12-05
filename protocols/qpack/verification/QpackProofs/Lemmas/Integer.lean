module

public import FictionetProtoQpack
public import QpackProofs.Lemmas.ReadInt
public import PrefixIntProofs.Lemmas.Reader

@[expose] public section

set_option autoImplicit false

/-! # Reading an integer

`decoder::read_int` drives a prefix-int reader over the octets from a
position until the reader is full or the octets end. `read_int_spec`: what it
returns is `Qpack.readInt` on the octets at that position, under the
decoder's limits (`limitsOf`): the integer and the position after it, or the
failure `readInt` reports. The integer itself is the prefix-int proof's
(`PrefixIntRefines.decode_from`, against `PrefixInt.DecoderMust`), read
through `readIntAt_of_must`. -/

open Aeneas Aeneas.Std Result
open Library CodecInputProofs
open fictionet_proto_qpack
open PrefixIntRefines

namespace QpackRefines

/-- The octets a translated byte list holds. -/
def octs (l : List U8) : List UInt8 := l.map oct

theorem octs_drop (l : List U8) (k : Nat) : octs (l.drop k) = (octs l).drop k := by
  simp [octs, List.map_drop]

/-- The decoder's failure as the spec's. -/
def failOf : decoder.Fail → Qpack.Fail
  | .Truncated => .truncated
  | .OverLimit => .overLimit
  | .BadHuffman => .badHuffman

/-- The spec's limits for a decoder's limits: every integer up to 2^62 - 1,
the decoder's continuation octets (at least the floor of nine), and its
longest string. -/
def limitsOf (L : decoder.Limits) : Qpack.Limits where
  maxValue := fun _ => 2 ^ 62 - 1
  maxOctets := fun _ => max 9 L.octets_max.val
  maxStringLength := L.string_max.val
  value_floor := fun _ => Nat.le_refl _
  octets_floor := fun _ => Nat.le_max_left _ _

/-- The limits `Decoder::new` accepts. -/
def Valid (L : decoder.Limits) : Prop :=
  9 ≤ L.octets_max.val ∧ L.octets_max.val + 2 ≤ Usize.max

theorem limitsOf_octets {L : decoder.Limits} (hL : Valid L) (u : Qpack.IntUse) :
    (limitsOf L).maxOctets u = L.octets_max.val := by
  simp only [limitsOf]; have := hL.1; omega

theorem value_max_val : decoder.VALUE_MAX.val = 2 ^ 62 - 1 := by
  unfold decoder.VALUE_MAX; rfl

/-- The reader loop over the octets, as the codec's `feed`. -/
theorem read_int_loop_feed (block : Slice U8) :
    ∀ (k : Nat) (s : fictionet_proto_prefix_int.prefix_int.Integer) (pos : Usize),
      pos.val ≤ block.val.length → block.val.length - pos.val = k →
      ∃ pos', decoder.read_int_loop block s pos =
          ok ((feed fullF byteF s (block.val.drop pos.val)).1, pos') ∧
        block.val.drop pos'.val = (feed fullF byteF s (block.val.drop pos.val)).2 ∧
        pos.val ≤ pos'.val ∧ pos'.val ≤ block.val.length := by
  intro k
  induction k with
  | zero =>
    intro s pos hle hk
    have hd : block.val.drop pos.val = [] := List.drop_eq_nil_of_le (by omega)
    refine ⟨pos, ?_, ?_, Nat.le_refl _, hle⟩
    · rw [decoder.read_int_loop]
      have : ¬ pos < Slice.len block := by
        intro h
        have := (UScalar.lt_equiv _ _).mp h
        simp at this
        omega
      simp only [this, ↓reduceIte, hd, feed]
    · simp [hd, feed]
  | succ k ih =>
    intro s pos hle hk
    have hlt : pos.val < block.val.length := by omega
    have hlt' : pos < Slice.len block := by
      apply (UScalar.lt_equiv _ _).mpr
      simpa [Slice.len_val] using hlt
    rw [decoder.read_int_loop]
    simp only [hlt', ↓reduceIte, full_eq', bind_ok]
    have hdrop := List.drop_eq_getElem_cons hlt
    by_cases hf : fullF s = true
    · simp only [hf, ↓reduceIte]
      refine ⟨pos, ?_, ?_, Nat.le_refl _, hle⟩
      · rw [feed_full fullF byteF s _ hf]
      · rw [feed_full fullF byteF s _ hf]
    · have hf' : fullF s = false := by simpa using hf
      simp only [hf', Bool.false_eq_true, ↓reduceIte]
      obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec block pos (by simpa using hlt))
      obtain ⟨t1, ht1, ht1v⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := 1#usize)
        (by have := block.property; scalar_tac))
      have h1 : (1#usize).val = 1 := rfl
      rw [h1] at ht1v
      simp only [hx, bind_ok, byte_eq' s x, ht1]
      obtain ⟨pos', hloop, hrest, h1, h2⟩ := ih (byteF s x) t1 (by omega) (by omega)
      have hfeed : feed fullF byteF s (block.val.drop pos.val) =
          feed fullF byteF (byteF s x) (block.val.drop t1.val) := by
        rw [hdrop, ht1v, ← hxv]
        simp only [feed, hf', Bool.false_eq_true, ↓reduceIte]
      refine ⟨pos', ?_, ?_, by omega, h2⟩
      · rw [hfeed]; exact hloop
      · rw [hfeed]; exact hrest

/-- An integer read consumes its first octet. -/
theorem readIntAt_shorter {lim : Qpack.Limits} {u : Qpack.IntUse} {n : Nat} {input r : Qpack.Bytes}
    {v : Nat} (h : readIntAt lim u n input = .ok (v, r)) : r.length < input.length := by
  cases input with
  | nil => cases h
  | cons b rest =>
    simp only [readIntAt, Qpack.readInt, Qpack.readIntCont] at h
    split at h
    · cases h; simp
    · split at h
      · rename_i v' r' hr
        cases h
        obtain ⟨cs, rfl, _⟩ := PrefixInt.readCont_value _ _ _ _ _ _ _ hr
        simp
      · cases h
      · cases h

/-- `read_int` after its loop: the reader's `next`, read as the result. -/
theorem read_int_after (block : Slice U8) (here : Usize) (p : U8) (L : decoder.Limits)
    (i : Usize) (s0 s1 : fictionet_proto_prefix_int.prefix_int.Integer) (pos : Usize)
    (hi : L.octets_max + 2#usize = ok i)
    (h0 : fictionet_proto_prefix_int.prefix_int.Integer.with_limits p decoder.VALUE_MAX i = ok s0)
    (hloop : decoder.read_int_loop block s0 here = ok (s1, pos)) :
    decoder.read_int block here p L = (do
      let (o, _) ← fictionet_proto_prefix_int.prefix_int.Integer.Insts.Fictionet_codecMachineSourceResultFedU64Error.next s1
      match o with
      | none => ok (core.result.Result.Err decoder.Fail.Truncated)
      | some r =>
        match r with
        | core.result.Result.Ok f =>
          match f with
          | fictionet_codec.parse.Fed.More _ => ok (core.result.Result.Err decoder.Fail.OverLimit)
          | fictionet_codec.parse.Fed.Last value =>
            let i1 ← pos - here
            let i2 ← L.octets_max + 1#usize
            if i1 > i2 then ok (core.result.Result.Err decoder.Fail.OverLimit)
            else ok (core.result.Result.Ok (value, pos))
        | core.result.Result.Err _ => ok (core.result.Result.Err decoder.Fail.OverLimit)) := by
  unfold decoder.read_int
  rw [hi]
  simp only [bind_ok]
  rw [h0]
  simp only [bind_ok]
  rw [hloop]
  simp only [bind_ok]
  rfl

/-- What `read_int` returns: `readInt` on the octets at `here`, under the
decoder's limits, for any use `u` (the decoder's limits are the same for
every use). -/
theorem read_int_spec (L : decoder.Limits) (hL : Valid L) (u : Qpack.IntUse) (block : Slice U8)
    (here : Usize) (p : U8) (N : PrefixInt.PrefixSize) (hp : p.val = N.n)
    (hat : here.val ≤ block.val.length) :
    ∃ r, decoder.read_int block here p L = ok r ∧
      match r with
      | .Ok (v, next) =>
        readIntAt (limitsOf L) u N.n (octs (block.val.drop here.val)) =
          .ok (v.val, octs (block.val.drop next.val)) ∧
        here.val < next.val ∧ next.val ≤ block.val.length
      | .Err f => readIntAt (limitsOf L) u N.n (octs (block.val.drop here.val)) = .error (failOf f) := by
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := L.octets_max) (y := 2#usize)
    (by have := hL.2; simp; omega))
  have h2 : (2#usize).val = 2 := rfl
  rw [h2] at hiv
  obtain ⟨s0, h0, hinv⟩ := with_limits_spec N p hp decoder.VALUE_MAX i
  obtain ⟨pos', hloop, hrest, hle, hlen⟩ :=
    read_int_loop_feed block _ s0 here hat rfl
  obtain ⟨_, o, s2, hnext, out, hout, must⟩ := decode_from N p hp decoder.VALUE_MAX i
    s0 hinv (block.val.drop here.val)
  have hb : lim decoder.VALUE_MAX i = wideLimits (limitsOf L) u := by
    simp only [lim, wideLimits, value_max_val, limitsOf_octets hL, hiv]
    rfl
  rw [hb] at must
  have read := readIntAt_of_must (limitsOf L) u N _ out must
  have used : (block.val.drop here.val).length -
      (feed fullF byteF s0 (block.val.drop here.val)).2.length = pos'.val - here.val := by
    rw [← hrest]
    simp only [List.length_drop]
    omega
  rw [used] at hout
  rw [read_int_after block here p L i s0 _ pos' hi h0 hloop, hnext]
  simp only [bind_ok]
  unfold outcome at hout
  have input : (block.val.drop here.val).map oct = octs (block.val.drop here.val) := rfl
  rw [input] at read
  cases o with
  | none =>
    simp only [Option.some.injEq] at hout
    subst hout
    exact ⟨_, rfl, by rw [read]; rfl⟩
  | some r =>
    cases r with
    | Err e =>
      cases e with
      | Overflow =>
        simp only [Option.some.injEq] at hout
        subst hout
        exact ⟨_, rfl, by rw [read]; rfl⟩
      | _ => simp at hout
    | Ok f =>
      cases f with
      | More v => simp at hout
      | Last v =>
        simp only [Option.some.injEq] at hout
        subst hout
        obtain ⟨d, hd, hdv⟩ := ok_of_spec (Usize.sub_spec (x := pos') (y := here) (by scalar_tac))
        obtain ⟨m, hm, hmv⟩ := ok_of_spec (Usize.add_spec (x := L.octets_max) (y := 1#usize)
          (by have := hL.2; simp; omega))
        have h1 : (1#usize).val = 1 := rfl
        rw [h1] at hmv
        simp only [hd, hm, bind_ok]
        simp only [ofOutcome, limitsOf_octets hL] at read
        by_cases over : L.octets_max.val + 1 < pos'.val - here.val
        · have gt : d > m := by
            apply (UScalar.lt_equiv _ _).mpr; omega
          simp only [gt, ↓reduceIte]
          rw [ite_eq_left over] at read
          exact ⟨_, rfl, read⟩
        · have ngt : ¬ d > m := by
            intro hgt
            have := (UScalar.lt_equiv _ _).mp hgt
            omega
          simp only [ngt, ↓reduceIte]
          rw [ite_eq_right over] at read
          have after : (octs (block.val.drop here.val)).drop (pos'.val - here.val) =
              octs (block.val.drop pos'.val) := by
            rw [← octs_drop, List.drop_drop]
            congr 2
            omega
          rw [after] at read
          refine ⟨_, rfl, read, ?_, hlen⟩
          have shorter := readIntAt_shorter read
          simp only [octs, List.length_map, List.length_drop] at shorter
          omega


/-- A `usize` fits 64 bits on every platform Aeneas models. -/
theorem usize_lt (x : Usize) : x.val < 2 ^ 64 := by
  have := x.hBounds
  have : 2 ^ UScalarTy.Usize.numBits ≤ 2 ^ 64 := by
    cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *]
  omega

end QpackRefines
