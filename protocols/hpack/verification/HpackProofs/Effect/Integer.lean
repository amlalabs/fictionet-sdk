module

public import FictionetProtoHpack
public import PrefixIntProofs.Lemmas.Reader
import all FictionetProtoHpack.Groups.decoder_read_integer_loop

@[expose] public section

set_option autoImplicit false

/-! # Effect lemmas for `decoder.read_integer` and `decoder.read_integer_loop`

Single owning `Effect` module for `decoder.read_integer` and
`decoder.read_integer_loop`. -/

open Aeneas Aeneas.Std Result
open Library CodecInputProofs
open fictionet_proto_hpack
open PrefixIntRefines

namespace HpackRefines

/-- Named result of `decoder.read_integer_loop` against `feed`. -/
structure ReadIntLoopOut (block : Slice U8)
    (s : fictionet_proto_prefix_int.prefix_int.Integer) (pos : Usize) where
  pos' : Usize
  loop_eq : decoder.read_integer_loop block s pos =
    ok ((feed fullF byteF s (block.val.drop pos.val)).1, pos')
  rest_eq : block.val.drop pos'.val = (feed fullF byteF s (block.val.drop pos.val)).2
  pos_le : pos.val ≤ pos'.val
  pos'_le : pos'.val ≤ block.val.length

/-- The prefix-int reader loop over the block, as the codec's `feed`. -/
theorem read_integer_loop_feed (block : Slice U8) :
    ∀ (k : Nat) (s : fictionet_proto_prefix_int.prefix_int.Integer) (pos : Usize),
      pos.val ≤ block.val.length → block.val.length - pos.val = k →
      Nonempty (ReadIntLoopOut block s pos) := by
  intro k
  induction k with
  | zero =>
    intro s pos hle hk
    have hd : block.val.drop pos.val = [] := List.drop_eq_nil_of_le (by omega)
    refine ⟨{ pos' := pos, loop_eq := ?_, rest_eq := ?_, pos_le := Nat.le_refl _, pos'_le := hle }⟩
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
    have hdrop := List.drop_eq_getElem_cons hlt
    by_cases hf : fullF s = true
    · refine ⟨{ pos' := pos, loop_eq := ?_, rest_eq := ?_, pos_le := Nat.le_refl _, pos'_le := hle }⟩
      · rw [decoder.read_integer_loop]
        simp only [hlt', ↓reduceIte, full_eq', bind_ok, hf]
        rw [feed_full fullF byteF s _ hf]
      · rw [feed_full fullF byteF s _ hf]
    · have hf' : fullF s = false := by simpa using hf
      obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec block pos (by simpa using hlt))
      obtain ⟨t1, ht1, ht1v⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := 1#usize)
        (by have := block.property; scalar_tac))
      have h1 : (1#usize).val = 1 := rfl
      rw [h1] at ht1v
      obtain ⟨rl⟩ := ih (byteF s x) t1 (by omega) (by omega)
      have hfeed : feed fullF byteF s (block.val.drop pos.val) =
          feed fullF byteF (byteF s x) (block.val.drop t1.val) := by
        rw [hdrop, ht1v, ← hxv]
        simp only [feed, hf', Bool.false_eq_true, ↓reduceIte]
      refine ⟨{
        pos' := rl.pos'
        loop_eq := ?_
        rest_eq := ?_
        pos_le := (by have := rl.pos_le; omega)
        pos'_le := rl.pos'_le
      }⟩
      · rw [decoder.read_integer_loop]
        simp only [hlt', ↓reduceIte, full_eq', bind_ok, hf', Bool.false_eq_true,
          hx, byte_eq' s x, ht1]
        rw [hfeed]
        exact rl.loop_eq
      · rw [hfeed]
        exact rl.rest_eq

/-- `read_integer` after its loop: the reader's `next`, read as the result. -/
theorem read_integer_after (block : Slice U8) (here : Usize) (p : U8) (bound : decoder.Bound)
    (s0 s1 : fictionet_proto_prefix_int.prefix_int.Integer) (pos : Usize)
    (h0 : fictionet_proto_prefix_int.prefix_int.Integer.with_limits p bound.value_max bound.octets_max = ok s0)
    (hloop : decoder.read_integer_loop block s0 here = ok (s1, pos)) :
    decoder.read_integer block here p bound = (do
      let (o, _) ← fictionet_proto_prefix_int.prefix_int.Integer.Insts.Fictionet_codecParseParseU64Error.next s1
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

namespace Work

theorem bind_ok_inv {α β : Type} {x : Result α} {f : α → Result β} {r : β}
    (h : (x >>= f) = ok r) : ∃ a, x = ok a ∧ f a = ok r := by
  cases x with
  | ret a => exact ⟨a, rfl, by simpa only [bind_tc_ok] using h⟩
  | vis e k => simp only [bind_tc_vis] at h; exact absurd h (by simp)
  | div => simp only [bind_tc_div] at h; exact absurd h (by simp)

abbrev intFull := fictionet_proto_prefix_int.prefix_int.Integer.Insts.Fictionet_codecParseBytewise.full
abbrev intByte := fictionet_proto_prefix_int.prefix_int.Integer.Insts.Fictionet_codecParseBytewise.byte

/-- The iterations of `read_integer_loop`, the final check included. -/
inductive IntRun (block : Slice U8) :
    fictionet_proto_prefix_int.prefix_int.Integer → Usize → Nat →
      fictionet_proto_prefix_int.prefix_int.Integer × Usize → Prop
  | ended (s : fictionet_proto_prefix_int.prefix_int.Integer) (pos : Usize)
      (h : ¬ pos < Slice.len block) : IntRun block s pos 1 (s, pos)
  | full (s : fictionet_proto_prefix_int.prefix_int.Integer) (pos : Usize)
      (h : pos < Slice.len block) (hf : intFull s = ok true) : IntRun block s pos 1 (s, pos)
  | step {s s1 : fictionet_proto_prefix_int.prefix_int.Integer} {pos p1 : Usize} {b : U8} {n : Nat}
      {r : fictionet_proto_prefix_int.prefix_int.Integer × Usize}
      (h : pos < Slice.len block) (hf : intFull s = ok false)
      (hb : Slice.index_usize block pos = ok b) (hs : intByte s b = ok s1)
      (hp : pos + 1#usize = ok p1) (rest : IntRun block s1 p1 n r) :
      IntRun block s pos (n + 1) r

theorem IntRun.realizes {block : Slice U8} {s : fictionet_proto_prefix_int.prefix_int.Integer}
    {pos : Usize} {n : Nat} {r : fictionet_proto_prefix_int.prefix_int.Integer × Usize}
    (run : IntRun block s pos n r) : decoder.read_integer_loop block s pos = ok r := by
  induction run with
  | ended s pos h => rw [decoder.read_integer_loop]; simp [h]
  | full s pos h hf => rw [decoder.read_integer_loop]; simp [h, hf]
  | step h hf hb hs hp rest ih => rw [decoder.read_integer_loop]; simp [h, hf, hb, hs, hp, ih]

/-- Each iteration but the last reads one octet. -/
theorem IntRun.count {block : Slice U8} {s : fictionet_proto_prefix_int.prefix_int.Integer}
    {pos : Usize} {n : Nat} {r : fictionet_proto_prefix_int.prefix_int.Integer × Usize}
    (run : IntRun block s pos n r) : pos.val ≤ r.2.val ∧ n = r.2.val - pos.val + 1 := by
  induction run with
  | ended => simp
  | full => simp
  | @step s s1 pos p1 b n r h hf hb hs hp rest ih =>
    obtain ⟨p1', hp1, hv⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := 1#usize)
      (by have := (UScalar.lt_equiv _ _).mp h; have := block.property; simp at *; scalar_tac))
    rw [hp1] at hp
    have := Result.ok_injective hp
    subst this
    have h1 : (1#usize).val = 1 := rfl
    rw [h1] at hv
    omega

theorem IntRun.of_ok (block : Slice U8) : ∀ (k : Nat) (s : fictionet_proto_prefix_int.prefix_int.Integer)
    (pos : Usize) (r : fictionet_proto_prefix_int.prefix_int.Integer × Usize),
    block.length - pos.val = k → decoder.read_integer_loop block s pos = ok r →
    ∃ n, IntRun block s pos n r := by
  intro k
  induction k with
  | zero =>
    intro s pos r hk h
    have c : ¬ pos < Slice.len block := fun c => by
      have := (UScalar.lt_equiv _ _).mp c; simp at this; simp only [Slice.length] at hk; omega
    rw [decoder.read_integer_loop] at h
    simp only [c, ↓reduceIte] at h
    exact ⟨1, Result.ok_injective h ▸ IntRun.ended s pos c⟩
  | succ k ih =>
    intro s pos r hk h
    by_cases c : pos < Slice.len block
    · rw [decoder.read_integer_loop] at h
      simp only [c, ↓reduceIte] at h
      obtain ⟨b, hf, h⟩ := bind_ok_inv h
      cases b with
      | true =>
        simp only [↓reduceIte] at h
        exact ⟨1, Result.ok_injective h ▸ IntRun.full s pos c hf⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨x, hx, h⟩ := bind_ok_inv h
        obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
        obtain ⟨p1, hp1, h⟩ := bind_ok_inv h
        obtain ⟨p1', hp1', hv⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := 1#usize)
          (by have := (UScalar.lt_equiv _ _).mp c; have := block.property; simp at *; scalar_tac))
        rw [hp1'] at hp1
        have := Result.ok_injective hp1
        subst this
        have h1 : (1#usize).val = 1 := rfl
        rw [h1] at hv
        obtain ⟨n, run⟩ := ih s1 p1' r (by
          have := (UScalar.lt_equiv _ _).mp c; simp at this; simp only [Slice.length] at hk ⊢
          omega) h
        exact ⟨n + 1, IntRun.step c hf hx hs1 hp1' run⟩
    · rw [decoder.read_integer_loop] at h
      simp only [c, ↓reduceIte] at h
      exact ⟨1, Result.ok_injective h ▸ IntRun.ended s pos c⟩

end Work

end HpackRefines
