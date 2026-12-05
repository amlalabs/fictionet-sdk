module

public import FictionetProtoHpack
public import HpackReference
public import PrefixIntProofs.Lemmas.Reader

@[expose] public section

set_option autoImplicit false

/-! # Reading an integer from the block

`decoder::read_integer` drives a prefix-int reader over the block from a
position until the reader is full or the block ends. `read_integer_spec`:
what it returns is what `Hpack.Reference.readInt` reads from the octets at
that position, under the reader's limits. The integer itself is the
prefix-int proof's (`PrefixIntRefines.decode_from`, against
`PrefixInt.DecoderMust`). -/

open Aeneas Aeneas.Std Result
open Library CodecInputProofs
open fictionet_proto_hpack
open PrefixIntRefines

namespace HpackRefines

/-- The octets a translated byte list holds. -/
def octs (l : List U8) : List UInt8 := l.map oct

/-- The prefix-int reader loop over the block, as the codec's `feed`. -/
theorem read_integer_loop_feed (block : Slice U8) :
    ∀ (k : Nat) (s : fictionet_proto_prefix_int.prefix_int.Integer) (pos : Usize),
      pos.val ≤ block.val.length → block.val.length - pos.val = k →
      ∃ pos', decoder.read_integer_loop block s pos =
          ok ((feed fullF byteF s (block.val.drop pos.val)).1, pos') ∧
        block.val.drop pos'.val = (feed fullF byteF s (block.val.drop pos.val)).2 ∧
        pos.val ≤ pos'.val ∧ pos'.val ≤ block.val.length := by
  intro k
  induction k with
  | zero =>
    intro s pos hle hk
    have hd : block.val.drop pos.val = [] := List.drop_eq_nil_of_le (by omega)
    refine ⟨pos, ?_, ?_, Nat.le_refl _, hle⟩
    · rw [decoder.read_integer_loop]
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
    rw [decoder.read_integer_loop]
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

/-- `readInt` from the prefix-int outcome, read through `outcome`. -/
theorem readInt_of_outcome (L : Hpack.Limits) (u : Hpack.IntUse) (N : PrefixInt.PrefixSize)
    (input : List UInt8) (o : PrefixInt.Outcome)
    (must : PrefixInt.DecoderMust N (Hpack.Reference.bound L u) input o) :
    Hpack.Reference.readInt L u N.n input =
      match o with
      | .value v k => some (v, input.drop k)
      | _ => none :=
  Hpack.Reference.readInt_eq_outcome L u N input o must

/-- `read_integer` after its loop: the reader's `next`, read as the result. -/
theorem read_integer_after (block : Slice U8) (here : Usize) (p : U8) (bound : decoder.Bound)
    (s0 s1 : fictionet_proto_prefix_int.prefix_int.Integer) (pos : Usize)
    (h0 : fictionet_proto_prefix_int.prefix_int.Integer.with_limits p bound.value_max bound.octets_max = ok s0)
    (hloop : decoder.read_integer_loop block s0 here = ok (s1, pos)) :
    decoder.read_integer block here p bound = (do
      let (o, _) ← fictionet_proto_prefix_int.prefix_int.Integer.Insts.Fictionet_codecMachineSourceResultFedU64Error.next s1
      match o with
      | none => ok (core.result.Result.Err decoder.DecodeError.Compression)
      | some r =>
        match r with
        | core.result.Result.Ok f =>
          match f with
          | fictionet_codec.parse.Fed.More _ => ok (core.result.Result.Err decoder.DecodeError.Compression)
          | fictionet_codec.parse.Fed.Last value => ok (core.result.Result.Ok (value, pos))
        | core.result.Result.Err _ => ok (core.result.Result.Err decoder.DecodeError.Compression)) := by
  unfold decoder.read_integer
  rw [h0]
  simp only [bind_ok]
  rw [hloop]
  simp only [bind_ok]
  rfl

/-- What `read_integer` returns, against `readInt`: the integer at `at`
and the position after it, or the decoding error exactly when `readInt`
reads none. `L` and `u` are any limits whose bounds for `u` are the
reader's. -/
theorem read_integer_spec (L : Hpack.Limits) (u : Hpack.IntUse) (block : Slice U8) (here : Usize)
    (p : U8) (N : PrefixInt.PrefixSize) (hp : p.val = N.n) (bound : decoder.Bound)
    (hv : bound.value_max.val = L.maxValue u) (ho : bound.octets_max.val = L.maxOctets u)
    (hat : here.val ≤ block.val.length) :
    ∃ r, decoder.read_integer block here p bound = ok r ∧
      match r with
      | .Ok (v, next) =>
        Hpack.Reference.readInt L u N.n (octs (block.val.drop here.val)) =
          some (v.val, octs (block.val.drop next.val)) ∧
        here.val < next.val ∧ next.val ≤ block.val.length
      | .Err e =>
        e = .Compression ∧ Hpack.Reference.readInt L u N.n (octs (block.val.drop here.val)) = none := by
  obtain ⟨s0, h0, hinv⟩ := with_limits_spec N p hp bound.value_max bound.octets_max
  obtain ⟨pos', hloop, hrest, hle, hlen⟩ :=
    read_integer_loop_feed block _ s0 here hat rfl
  obtain ⟨_, o, s2, hnext, out, hout, must⟩ := decode_from N p hp bound.value_max bound.octets_max
    s0 hinv (block.val.drop here.val)
  have hb : lim bound.value_max bound.octets_max = Hpack.Reference.bound L u := by
    simp only [lim, Hpack.Reference.bound, hv, ho]
  rw [hb] at must
  have read := readInt_of_outcome L u N _ out must
  have used : (block.val.drop here.val).length -
      (feed fullF byteF s0 (block.val.drop here.val)).2.length = pos'.val - here.val := by
    rw [← hrest]
    simp only [List.length_drop]
    omega
  rw [used] at hout
  rw [read_integer_after block here p bound s0 _ pos' h0 hloop, hnext]
  simp only [bind_ok]
  unfold outcome at hout
  cases o with
  | none =>
    simp only [Option.some.injEq] at hout
    subst hout
    refine ⟨.Err .Compression, rfl, rfl, ?_⟩
    simpa [octs] using read
  | some r =>
    cases r with
    | Err e =>
      cases e with
      | Overflow =>
        simp only [Option.some.injEq] at hout
        subst hout
        refine ⟨.Err .Compression, rfl, rfl, ?_⟩
        simpa [octs] using read
      | _ => simp at hout
    | Ok f =>
      cases f with
      | More v => simp at hout
      | Last v =>
        simp only [Option.some.injEq] at hout
        subst hout
        simp only at read
        have after : ((block.val.drop here.val).map oct).drop (pos'.val - here.val) =
            octs (block.val.drop pos'.val) := by
          simp only [octs, ← List.map_drop, List.drop_drop]
          congr 2
          omega
        rw [after] at read
        refine ⟨.Ok (v, pos'), rfl, read, ?_, hlen⟩
        have shorter := Hpack.Reference.readInt_consumes L u N read
        simp only [octs, List.length_map, List.length_drop] at shorter
        omega

end HpackRefines
