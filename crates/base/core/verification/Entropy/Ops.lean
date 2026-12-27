module

public import FictionetCore
public import EntropySpec
public import Table
public import EntropyFacts
public import CryptoSpec.Montgomery
import all FictionetCore.Groups.core_num_U64_wrapping_neg
import all FictionetCore.Groups.entropy_KEYSTREAM_BYTES
import all FictionetCore.Groups.entropy_Stream
import all FictionetCore.Groups.entropy_StreamChaCha20_new
import all FictionetCore.Groups.entropy_Stream_Insts_CoreCloneClone_clone
import all FictionetCore.Groups.entropy_Stream_Insts_CoreCmpPartialEqStream_eq_loop_body
import all FictionetCore.Groups.entropy_Stream_can_draw
import all FictionetCore.Groups.entropy_Stream_fill_loop_body
import all FictionetCore.Groups.entropy_Stream_fork
import all FictionetCore.Groups.entropy_Stream_next_block
import all FictionetCore.Groups.entropy_Stream_next_byte
import all FictionetCore.Groups.entropy_Stream_position
import all FictionetCore.Groups.entropy_Stream_random_below_loop_body
import all FictionetCore.Groups.entropy_Stream_random_f64_bits
import all FictionetCore.Groups.entropy_Stream_random_u32
import all FictionetCore.Groups.entropy_Stream_random_u64
import all FictionetCore.Groups.entropy_unit_bits

@[expose] public section

/-! # The random stream

Theorems about the Aeneas translation of `crates/base/core/src/entropy.rs`, one per
translated function, for every input.

The stream is generic over its generator. Its theorems hold for every
generator instance `inst` and generator value `g` such that `inst` computes
a spec generator `gen` at `g` (`Computes`): its block function at `g`
returns `gen`'s block for every seed and counter, and `g == g`. A generator
whose value carries a key has one spec generator per value. The stream's
proofs use nothing else about it.

A state stands for the spec stream `view m`: its seed, at position
`64 * counter + used`. It keeps `Inv`: it holds `g`, at most 64 bytes of the
block are used, and the block is the generator's block for the counter.

`stream_obligations` is the spec's `StreamObligations` for the translated
functions (`streamImplementation`), for every generator that computes its
spec generator. The ChaCha20 block function is proved equal to the spec's
`Generator.chacha20` (`block_spec`, through `CryptoSpec.chachaBlock`), so
`chacha20_stream_obligations`, the theorem for `Stream::new`, has no
hypothesis.
-/

open Aeneas Aeneas.Std Result
open fictionet_core
open TableProofs (ok_of_spec)
open EntropyFacts

namespace EntropyProofs

open EntropySpec (Generator Seed keystreamLength)

/-- `u32::from` on a `u8` is the zero-extending cast `as u32`. -/
theorem from_u8 (x : U8) : core.convert.num.FromU32U8.from x = UScalar.cast .U32 x := rfl

/-- `u64::from` on a `u32` is the zero-extending cast `as u64`. -/
theorem from_u32 (x : U32) : core.convert.num.FromU64U32.from x = UScalar.cast .U64 x := rfl

variable {G : Type}

/-- A 32-byte array as a spec seed. -/
def seedOf (a : Array U8 32#usize) : Seed := ⟨a.val, by simp⟩

/-- The generator instance computes the spec generator `gen` at the generator
value `g`: its block for every seed and counter is `gen`'s block, and `g`
equals itself (the `Eq` contract the trait asks for). A generator that
reads its own state, such as a keyed one, has one `gen` per value. -/
def Computes (inst : entropy.Generator G) (gen : Generator) (g : G) : Prop :=
  (∀ a c, ∃ b, inst.block g a c = ok b ∧ b.val = gen.block (seedOf a) c.val) ∧
    inst.corecmpEqInst.partialEqInst.eq g g = ok true

/-- The spec stream a state stands for. -/
def view (m : entropy.Stream G) : EntropySpec.Stream :=
  ⟨seedOf m.seed, 64 * m.counter.val + m.used.val⟩

/-- The state holds the generator value `g`, its block is `gen`'s block for
its counter, and at most 64 of its bytes are used. -/
def Inv (gen : Generator) (g : G) (m : entropy.Stream G) : Prop :=
  m.used.val ≤ 64 ∧ m.block.val = gen.block (seedOf m.seed) m.counter.val ∧ m.generator = g

theorem counter_lt (m : entropy.Stream G) : m.counter.val < 2 ^ 64 := by scalar_tac

/-- Every position a state stands for is inside the keystream. -/
theorem view_pos_le (gen : Generator) (g : G) (m : entropy.Stream G) (h : Inv gen g m) :
    (view m).pos ≤ keystreamLength := by
  have := counter_lt m
  have := h.1
  simp only [view, keystreamLength]
  omega

/-- A call on state `m` that draws `n` bytes and gives a value meeting `P`:
when the bytes fit in the keystream, it returns such a value and a state that
keeps `Inv` and stands for `view m` advanced by `n`; when they do not, it does
not return. -/
def Advances {α : Type} (gen : Generator) (g : G) (r : Result (α × entropy.Stream G))
    (m : entropy.Stream G) (n : Nat) (P : α → Prop) : Prop :=
  if (view m).pos + n ≤ keystreamLength then
    ∃ a m', r = ok (a, m') ∧ P a ∧ Inv gen g m' ∧ view m' = (view m).skip n
  else ∀ x, r ≠ ok x

theorem Advances.iff_of_le {α : Type} {gen : Generator} {g : G} {r : Result (α × entropy.Stream G)}
    {m : entropy.Stream G} {n : Nat} {P : α → Prop} (h : (view m).pos + n ≤ keystreamLength) :
    Advances gen g r m n P ↔
      ∃ a m', r = ok (a, m') ∧ P a ∧ Inv gen g m' ∧ view m' = (view m).skip n := by
  simp only [Advances, h, ↓reduceIte]

theorem Advances.iff_of_not_le {α : Type} {gen : Generator} {g : G} {r : Result (α × entropy.Stream G)}
    {m : entropy.Stream G} {n : Nat} {P : α → Prop} (h : ¬ (view m).pos + n ≤ keystreamLength) :
    Advances gen g r m n P ↔ ∀ x, r ≠ ok x := by
  simp only [Advances, h, ↓reduceIte]

/-- A bind on a call that does not return does not return. -/
theorem bind_ne_ok {α β : Type} {r : Result α} (hr : ∀ x, r ≠ ok x) (f : α → Result β) :
    ∀ y, (r >>= f) ≠ ok y := by
  intro y hy
  cases r with
  | ret x => exact hr x rfl
  | vis i k => simp at hy
  | div => simp at hy

/-- Drawing `n₁` bytes and then, from the state reached, `n₂` more. -/
theorem Advances.bind {α β : Type} {gen : Generator} {g : G} {r : Result (α × entropy.Stream G)}
    {f : α × entropy.Stream G → Result (β × entropy.Stream G)} {m : entropy.Stream G}
    {n₁ n₂ : Nat} {P : α → Prop} {Q : β → Prop}
    (hr : Advances gen g r m n₁ P)
    (hf : ∀ a m', P a → Inv gen g m' → view m' = (view m).skip n₁ →
      Advances gen g (f (a, m')) m' n₂ Q) :
    Advances gen g (r >>= f) m (n₁ + n₂) Q := by
  by_cases h : (view m).pos + (n₁ + n₂) ≤ keystreamLength
  · rw [Advances.iff_of_le (show (view m).pos + n₁ ≤ keystreamLength by omega)] at hr
    obtain ⟨a, m', hr, hp, hi, hv⟩ := hr
    have hf' := hf a m' hp hi hv
    rw [Advances.iff_of_le (show (view m').pos + n₂ ≤ keystreamLength by rw [hv, pos_skip]; omega)]
      at hf'
    obtain ⟨b, m'', hb, hq, hi', hv'⟩ := hf'
    rw [Advances.iff_of_le h]
    refine ⟨b, m'', by simp [hr, hb], hq, hi', ?_⟩
    rw [hv', hv, EntropySpec.Stream.skip_skip]
  · rw [Advances.iff_of_not_le h]
    by_cases h1 : (view m).pos + n₁ ≤ keystreamLength
    · rw [Advances.iff_of_le h1] at hr
      obtain ⟨a, m', hr, hp, hi, hv⟩ := hr
      have hf' := hf a m' hp hi hv
      rw [Advances.iff_of_not_le (show ¬ (view m').pos + n₂ ≤ keystreamLength by rw [hv, pos_skip]; omega)]
        at hf'
      rw [hr]
      simpa using hf'
    · rw [Advances.iff_of_not_le h1] at hr
      exact bind_ne_ok hr f

/-- A call that returns without drawing. -/
theorem Advances.zero {α : Type} {gen : Generator} {g : G} {m : entropy.Stream G} {a : α} {P : α → Prop}
    (hm : Inv gen g m) (ha : P a) : Advances gen g (ok (a, m)) m 0 P := by
  rw [Advances.iff_of_le (show (view m).pos + 0 ≤ keystreamLength by
    have := view_pos_le gen g m hm; omega)]
  exact ⟨a, m, rfl, ha, hm, by simp [EntropySpec.Stream.skip]⟩

theorem Advances.mono {α : Type} {gen : Generator} {g : G} {r : Result (α × entropy.Stream G)}
    {m : entropy.Stream G} {n : Nat} {P Q : α → Prop} (h : Advances gen g r m n P)
    (hpq : ∀ a, P a → Q a) : Advances gen g r m n Q := by
  unfold Advances at h ⊢
  split_ifs at h ⊢ with hn
  · obtain ⟨a, m', hr, hp, hi, hv⟩ := h
    exact ⟨a, m', hr, hpq a hp, hi, hv⟩
  · exact h

/-! ## One theorem per translated function -/

theorem with_generator_spec (inst : entropy.Generator G) (gen : Generator)
    (g : G) (hc : Computes inst gen g) (a : Array U8 32#usize) :
    ∃ m, entropy.Stream.with_generator inst g a = ok m ∧ Inv gen g m ∧
      view m = EntropySpec.Stream.new (seedOf a) := by
  obtain ⟨b, hb, hbv⟩ := hc.1 a 0#u64
  refine ⟨{ generator := g, seed := a, counter := 0#u64, block := b, used := 0#usize },
    by simp [entropy.Stream.with_generator, hb], ⟨by simp, by simpa using hbv, rfl⟩, rfl⟩

/-- `Stream::new` is `with_generator` for ChaCha20. -/
theorem new_spec (a : Array U8 32#usize) :
    entropy.StreamChaCha20.new a =
      entropy.Stream.with_generator entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator () a :=
  by rfl

/-- A bind (as the loops write it) on a call that does not return does not
return. -/
theorem bind_ne_ok' {α β : Type} {r : Result α} (hr : ∀ x, r ≠ ok x) (f : α → Result β) :
    ∀ y, Aeneas.Std.bind r f ≠ ok y :=
  bind_ne_ok hr f

/-- `next_block`: the next block of the keystream with none of it drawn, the
stream at the same position; no return at the end of the keystream. -/
theorem next_block_spec (inst : entropy.Generator G) (gen : Generator) (g : G)
    (hc : Computes inst gen g) (m : entropy.Stream G) (hm : Inv gen g m)
    (hfull : m.used.val = 64) :
    if (view m).pos + 1 ≤ keystreamLength then
      ∃ m1, entropy.Stream.next_block inst m = ok m1 ∧ Inv gen g m1 ∧ m1.used.val = 0 ∧
        view m1 = view m
    else ∀ x, entropy.Stream.next_block inst m ≠ ok x := by
  obtain ⟨_, _, hg⟩ := hm
  have hcb := counter_lt m
  split_ifs with hfit
  · have hmax : m.counter.val + 1 < 2 ^ 64 := by
      simp only [view, keystreamLength, hfull] at hfit; omega
    have hlt : m.counter < core.num.U64.MAX := by
      rw [UScalar.lt_equiv]; simp [core.num.U64.MAX, U64.rMax]; omega
    obtain ⟨c1, hc1, hc1v⟩ := ok_of_spec (U64.add_spec (x := m.counter) (y := 1#u64)
      (by simp [U64.max, U64.numBits]; omega))
    obtain ⟨b1, hb1, hb1v⟩ := hc.1 m.seed c1
    refine ⟨{ m with counter := c1, block := b1, used := 0#usize }, ?_,
      ⟨by simp, by simpa using hb1v, hg⟩, rfl, ?_⟩
    · simp [entropy.Stream.next_block, massert, hlt, hc1, hg, hb1]
    · simp [view, hfull, hc1v]; omega
  · have hnlt : ¬ m.counter < core.num.U64.MAX := by
      rw [UScalar.lt_equiv]; simp [core.num.U64.MAX, U64.rMax]
      simp only [view, keystreamLength, hfull] at hfit; omega
    intro x hx
    simp [entropy.Stream.next_block, massert, hnlt] at hx

/-- The step `next_byte` and `fill` take before reading: a fresh block when
the current one is used up. Inside the keystream it gives a state at the
same position with a byte left in its block; at the end it does not
return. -/
theorem next_block_if_full (inst : entropy.Generator G) (gen : Generator) (g : G)
    (hc : Computes inst gen g) (m : entropy.Stream G) (hm : Inv gen g m) :
    if (view m).pos + 1 ≤ keystreamLength then
      ∃ m1, (if m.used ≥ 64#usize then entropy.Stream.next_block inst m else ok m) = ok m1 ∧
        Inv gen g m1 ∧ m1.used.val < 64 ∧ view m1 = view m
    else ∀ x, (if m.used ≥ 64#usize then entropy.Stream.next_block inst m else ok m) ≠ ok x := by
  by_cases hfull : m.used.val = 64
  · have hge : m.used ≥ 64#usize := (UScalar.le_equiv _ _).mpr (by simp [hfull])
    simp only [hge, ↓reduceIte]
    have h := next_block_spec inst gen g hc m hm hfull
    split_ifs at h ⊢
    · obtain ⟨m1, h1, hi, hu, hv⟩ := h
      exact ⟨m1, h1, hi, by omega, hv⟩
    · exact h
  · have hlt : m.used.val < 64 := by have := hm.1; omega
    have hng : ¬ m.used ≥ 64#usize := by
      intro h; have := (UScalar.le_equiv _ _).mp h; simp at this; omega
    have hfit : (view m).pos + 1 ≤ keystreamLength := by
      have := counter_lt m; simp only [view, keystreamLength]; omega
    simp only [hng, hfit, ↓reduceIte]
    exact ⟨m, rfl, hm, hlt, rfl⟩

/-- `next_byte`: the keystream byte at the position, or no return at the end
of the keystream. -/
theorem next_byte_spec (inst : entropy.Generator G) (gen : Generator) (g : G)
    (hc : Computes inst gen g) (m : entropy.Stream G) (hm : Inv gen g m) :
    Advances gen g (entropy.Stream.next_byte inst m) m 1
      (fun b => b = gen.byteAt (view m).seed (view m).pos) := by
  have hr := next_block_if_full inst gen g hc m hm
  unfold entropy.Stream.next_byte
  by_cases hfit : (view m).pos + 1 ≤ keystreamLength
  · simp only [hfit, ↓reduceIte] at hr
    obtain ⟨m1, h1, hm1, hu1, hv1⟩ := hr
    obtain ⟨_, hb, hg⟩ := hm1
    have hlen : m1.used.val < m1.block.val.length := by simp; omega
    obtain ⟨u1, hu1', hu1v⟩ := ok_of_spec (Usize.add_spec (x := m1.used) (y := 1#usize)
      (by scalar_tac))
    rw [Advances.iff_of_le hfit]
    refine ⟨m1.block.val[m1.used.val], { m1 with used := u1 }, ?_, ?_,
      ⟨by simp [hu1v]; omega, hb, hg⟩, ?_⟩
    · rw [h1, bind_ok]
      simp [Array.index_usize, List.getElem?_eq_getElem hlen, hu1']
    · rw [← hv1]
      simp only [Generator.byteAt, view]
      have e1 : (64 * m1.counter.val + m1.used.val) / 64 = m1.counter.val := by omega
      have e2 : (64 * m1.counter.val + m1.used.val) % 64 = m1.used.val := by omega
      rw [e1, e2, ← hb]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
    · rw [← hv1]; simp [view, EntropySpec.Stream.skip, hu1v]; omega
  · simp only [hfit, ↓reduceIte] at hr
    rw [Advances.iff_of_not_le hfit]
    exact bind_ne_ok hr _

/-- The next `n` bytes of a state's block are the keystream window at its
position. -/
theorem block_window (gen : Generator) (g : G) (m : entropy.Stream G) (hm : Inv gen g m)
    (n : Nat) (h : m.used.val + n ≤ 64) :
    m.block.val.slice m.used.val (m.used.val + n) = gen.window (view m).seed (view m).pos n := by
  obtain ⟨_, hb, _⟩ := hm
  apply List.ext_getElem
  · simp [List.slice_length]; omega
  · intro i h1 h2
    simp only [Generator.length_window] at h2
    rw [List.getElem_slice _ _ _ _ ⟨by simp; omega, by omega⟩, Generator.getElem_window]
    simp only [Generator.byteAt, view]
    have e1 : (64 * m.counter.val + m.used.val + i) / 64 = m.counter.val := by omega
    have e2 : (64 * m.counter.val + m.used.val + i) % 64 = m.used.val + i := by omega
    have hl : m.used.val + i < m.block.val.length := by simp; omega
    rw [e1, e2, ← hb]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]

/-- Writing `w` at `i` leaves the first `i` bytes and puts `w` after them. -/
theorem take_setSlice (l w : List U8) (i : Nat) (h : i + w.length ≤ l.length) :
    (l.setSlice! i w).take (i + w.length) = l.take i ++ w := by
  have hn : min w.length (l.length - i) = w.length := by omega
  have hi : (l.take i).length = i := by simp; omega
  have e : l.setSlice! i w = l.take i ++ (w ++ l.drop (i + w.length)) := by
    simp only [List.setSlice!, hn, List.take_length, List.append_assoc]
  rw [e, List.take_append, hi, List.take_take, Nat.min_eq_right (by omega), Nat.add_sub_cancel_left,
    List.take_left' rfl]

/-- The loop of `fill`: from slot `d` on, every slot gets the next keystream
byte, copied a span of the block at a time; no return when the slots left
do not fit in the keystream. -/
theorem fill_loop_spec (inst : entropy.Generator G) (gen : Generator) (g : G)
    (hc : Computes inst gen g) :
    ∀ (k : Nat) (m : entropy.Stream G) (out : Slice U8) (d : Usize),
      out.val.length - d.val = k → d.val ≤ out.val.length → Inv gen g m →
      if (view m).pos + k ≤ keystreamLength then
        ∃ m' out', entropy.Stream.fill_loop inst m out d = ok (m', out') ∧ Inv gen g m' ∧
          view m' = (view m).skip k ∧
          out'.val = out.val.take d.val ++ gen.window (view m).seed (view m).pos k
      else ∀ x, entropy.Stream.fill_loop inst m out d ≠ ok x := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro m out d hk hle hm
  by_cases hk0 : k = 0
  · subst hk0
    have hn : ¬ d < Slice.len out := by
      rw [UScalar.lt_equiv, Slice.len_val]; simp only [Slice.length]; omega
    have hfit : (view m).pos + 0 ≤ keystreamLength := by
      have := view_pos_le gen g m hm; omega
    simp only [hfit, ↓reduceIte]
    refine ⟨m, out, ?_, hm, by simp [EntropySpec.Stream.skip], ?_⟩
    · unfold entropy.Stream.fill_loop
      rw [loop]
      simp [entropy.Stream.fill_loop.body, hn]
    · simp [Generator.window, show d.val = out.val.length by omega]
  · have hlt : d.val < out.val.length := by omega
    have hy : d < Slice.len out := by
      rw [UScalar.lt_equiv, Slice.len_val]; simpa using hlt
    have hr := next_block_if_full inst gen g hc m hm
    by_cases hfit1 : (view m).pos + 1 ≤ keystreamLength
    · simp only [hfit1, ↓reduceIte] at hr
      obtain ⟨m1, h1, hm1, hu1, hv1⟩ := hr
      obtain ⟨wanted, hw, hwv⟩ := ok_of_spec (Usize.sub_spec (x := Slice.len out) (y := d)
        (by rw [Slice.len_val]; simp only [Slice.length]; omega))
      rw [Slice.len_val] at hwv
      simp only [Slice.length] at hwv
      obtain ⟨left, hl, hlv⟩ := ok_of_spec (Usize.sub_spec (x := 64#usize) (y := m1.used)
        (by simp; omega))
      simp only [show (64#usize).val = 64 from rfl] at hlv
      set c := if wanted < left then wanted else left with hcdef
      have hcv : c.val = min k (64 - m1.used.val) := by
        rw [hcdef]
        split_ifs with hwl
        · rw [UScalar.lt_equiv] at hwl; omega
        · rw [UScalar.lt_equiv] at hwl; omega
      have hc0 : 0 < c.val := by omega
      obtain ⟨d2, hd2, hd2v⟩ := ok_of_spec (Usize.add_spec (x := d) (y := c)
        (by have := out.property; scalar_tac))
      obtain ⟨u2, hu2, hu2v⟩ := ok_of_spec (Usize.add_spec (x := m1.used) (y := c)
        (by scalar_tac))
      set src := m1.block.val.slice m1.used.val u2.val with hsrc
      have hsrcl : src.length = c.val := by simp [hsrc, List.slice_length]; omega
      set out1 : Slice U8 := Slice.from (out.val.setSlice! d.val src) (by simp)
      set m2 : entropy.Stream G := { m1 with used := u2 }
      have hcnt : (if wanted < left then ok wanted else ok left : Result Usize) = ok c := by
        rw [hcdef]; split_ifs <;> rfl
      have hbody : entropy.Stream.fill_loop.body inst m out d = ok (ControlFlow.cont (m2, out1, d2)) := by
        simp only [entropy.Stream.fill_loop.body, hy, ↓reduceIte, h1, bind_ok, hw, hl, hcnt,
          hd2, hu2]
        simp [core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice,
          core.slice.index.SliceIndexRangeUsizeSlice.index_mut, core.array.Array.index,
          core.ops.index.IndexSlice, core.slice.index.Slice.index,
          core.slice.index.SliceIndexRangeUsizeSlice.index, core.slice.Slice.copy_from_slice,
          Array.to_slice, hd2v, hu2v, hsrc, out1, m2, Slice.len, Slice.length]
        have hA : d.val + c.val ≤ out.val.length := by omega
        have hB : m1.used.val + c.val ≤ 64 := by omega
        have hl1 : (List.slice d.val (d.val + c.val) out.val).length = c.val := by
          simp [List.slice_length]; omega
        have hl2 : (List.slice m1.used.val (m1.used.val + c.val) m1.block.val).length = c.val := by
          simp [List.slice_length]; omega
        simp [hA, hB, hl1, hl2]
      have hm2 : Inv gen g m2 := ⟨by simp [m2, hu2v]; omega, hm1.2.1, hm1.2.2⟩
      have hv2 : view m2 = (view m).skip c.val := by
        rw [← hv1]; simp [m2, view, EntropySpec.Stream.skip, hu2v]; omega
      have hunf : entropy.Stream.fill_loop inst m out d = entropy.Stream.fill_loop inst m2 out1 d2 := by
        conv => lhs; unfold entropy.Stream.fill_loop; rw [loop]
        simp only [hbody, bind_ok]
        rfl
      have hrest := ih (k - c.val) (by omega) m2 out1 d2 (by simp [out1, hd2v]; omega)
        (by simp [out1, hd2v]; omega) hm2
      rw [hv2, pos_skip, seed_skip] at hrest
      rw [hunf]
      by_cases hfit : (view m).pos + k ≤ keystreamLength
      · simp only [show (view m).pos + c.val + (k - c.val) ≤ keystreamLength by omega,
          hfit, ↓reduceIte] at hrest ⊢
        obtain ⟨m', out', hl', hm', hv', ho'⟩ := hrest
        refine ⟨m', out', hl', hm', ?_, ?_⟩
        · rw [hv', EntropySpec.Stream.skip_skip]; congr 1; omega
        · have hwin : src = gen.window (view m).seed (view m).pos c.val := by
            rw [hsrc, hu2v, ← hv1]
            exact block_window gen g m1 hm1 c.val (by omega)
          rw [ho', hd2v]
          simp only [out1, Slice.from_val]
          rw [← hsrcl, take_setSlice out.val src d.val (by omega), hsrcl, hwin,
            List.append_assoc, ← Generator.window_add]
          congr 2
          omega
      · simp only [show ¬ (view m).pos + c.val + (k - c.val) ≤ keystreamLength by omega,
          hfit, ↓reduceIte] at hrest ⊢
        exact hrest
    · have hfit : ¬ (view m).pos + k ≤ keystreamLength := by omega
      simp only [hfit1, ↓reduceIte] at hr
      simp only [hfit, ↓reduceIte]
      intro x hx
      unfold entropy.Stream.fill_loop at hx
      rw [loop] at hx
      simp only [entropy.Stream.fill_loop.body, hy, ↓reduceIte] at hx
      exact bind_ne_ok' (bind_ne_ok' hr _) _ x hx

/-- `fill`: every byte of `out` from the keystream, the stream advanced by
its length; no return when they do not fit. -/
theorem fill_spec (inst : entropy.Generator G) (gen : Generator) (g : G)
    (hc : Computes inst gen g) (m : entropy.Stream G) (hm : Inv gen g m) (out : Slice U8) :
    if (view m).pos + out.val.length ≤ keystreamLength then
      ∃ m' out', entropy.Stream.fill inst m out = ok (m', out') ∧ Inv gen g m' ∧
        view m' = (view m).skip out.val.length ∧
        out'.val = gen.window (view m).seed (view m).pos out.val.length
    else ∀ x, entropy.Stream.fill inst m out ≠ ok x := by
  have h := fill_loop_spec inst gen g hc out.val.length m out 0#usize (by simp) (by simp) hm
  simpa using h

/-- `random_u32`: four keystream bytes as a little-endian number. -/
theorem random_u32_spec (inst : entropy.Generator G) (gen : Generator) (g : G) (hc : Computes inst gen g)
    (m : entropy.Stream G) (hm : Inv gen g m) :
    Advances gen g (entropy.Stream.random_u32 inst m) m 4
      (fun v => v.val = Wire.leNat (gen.window (view m).seed (view m).pos 4)) := by
  unfold entropy.Stream.random_u32
  rw [show (4 : Nat) = 1 + (1 + (1 + (1 + 0))) from rfl]
  apply Advances.bind (next_byte_spec inst gen g hc m hm)
  intro x0 m1 hx0 hm1 hv1
  simp only [uncurry_apply_pair, lift, from_u8, bind_ok]
  apply Advances.bind (next_byte_spec inst gen g hc m1 hm1)
  intro x1 m2 hx1 hm2 hv2
  simp only [uncurry_apply_pair]
  apply Advances.bind (next_byte_spec inst gen g hc m2 hm2)
  intro x2 m3 hx2 hm3 hv3
  simp only [uncurry_apply_pair]
  apply Advances.bind (next_byte_spec inst gen g hc m3 hm3)
  intro x3 m4 hx4 hm4 hv4
  simp only [uncurry_apply_pair]
  have h0 : (UScalar.cast .U32 x0).val = x0.val := by simp
  have h1 : (UScalar.cast .U32 x1).val = x1.val := by simp
  have h2 : (UScalar.cast .U32 x2).val = x2.val := by simp
  have h3 : (UScalar.cast .U32 x3).val = x3.val := by simp
  have b0 : x0.val < 256 := by scalar_tac
  have b1 : x1.val < 256 := by scalar_tac
  have b2 : x2.val < 256 := by scalar_tac
  have b3 : x3.val < 256 := by scalar_tac
  obtain ⟨i4, e4, v4⟩ := ok_of_spec (U32.mul_spec (x := UScalar.cast .U32 x1) (y := 256#u32)
    (by simp only [h1]; simp [U32.max, U32.numBits]; omega))
  obtain ⟨i5, e5, v5⟩ := ok_of_spec (U32.add_spec (x := UScalar.cast .U32 x0) (y := i4)
    (by simp only [h0, v4, h1]; simp [U32.max, U32.numBits]; omega))
  obtain ⟨i6, e6, v6⟩ := ok_of_spec (U32.mul_spec (x := UScalar.cast .U32 x2) (y := 65536#u32)
    (by simp only [h2]; simp [U32.max, U32.numBits]; omega))
  obtain ⟨i7, e7, v7⟩ := ok_of_spec (U32.add_spec (x := i5) (y := i6)
    (by simp only [v5, h0, v4, h1, v6, h2]; simp [U32.max, U32.numBits]; omega))
  obtain ⟨i8, e8, v8⟩ := ok_of_spec (U32.mul_spec (x := UScalar.cast .U32 x3)
    (y := 16777216#u32) (by simp only [h3]; simp [U32.max, U32.numBits]; omega))
  obtain ⟨i9, e9, v9⟩ := ok_of_spec (U32.add_spec (x := i7) (y := i8)
    (by simp only [v7, v5, h0, v4, h1, v6, h2, v8, h3]; simp [U32.max, U32.numBits]; omega))
  simp only [e4, e5, e6, e7, e8, e9, bind_ok]
  apply Advances.zero hm4
  have p2 : view m2 = (view m).skip 2 := by rw [hv2, hv1, EntropySpec.Stream.skip_skip]
  have p3 : view m3 = (view m).skip 3 := by rw [hv3, p2, EntropySpec.Stream.skip_skip]
  rw [hv1, pos_skip, seed_skip] at hx1
  rw [p2, pos_skip, seed_skip] at hx2
  rw [p3, pos_skip, seed_skip] at hx4
  rw [window_four, ← hx0, ← hx1, ← hx2, ← hx4]
  simp only [v9, v7, v5, h0, v4, h1, v6, h2, v8, h3, Wire.leNat]
  simp
  omega

/-- `random_u64`: eight keystream bytes as a little-endian number. -/
theorem random_u64_spec (inst : entropy.Generator G) (gen : Generator) (g : G) (hc : Computes inst gen g)
    (m : entropy.Stream G) (hm : Inv gen g m) :
    Advances gen g (entropy.Stream.random_u64 inst m) m 8
      (fun v => v.val = Wire.leNat (gen.window (view m).seed (view m).pos 8)) := by
  unfold entropy.Stream.random_u64
  rw [show (8 : Nat) = 4 + (4 + 0) from rfl]
  apply Advances.bind (random_u32_spec inst gen g hc m hm)
  intro lo m1 hlo hm1 hv1
  simp only [uncurry_apply_pair, lift, from_u32, bind_ok]
  apply Advances.bind (random_u32_spec inst gen g hc m1 hm1)
  intro hi m2 hhi hm2 hv2
  simp only [uncurry_apply_pair]
  rw [hv1, pos_skip, seed_skip] at hhi
  have hl : (UScalar.cast .U64 lo).val = lo.val := by simp
  have hh : (UScalar.cast .U64 hi).val = hi.val := by simp
  have bl : lo.val < 2 ^ 32 := by scalar_tac
  have bh : hi.val < 2 ^ 32 := by scalar_tac
  obtain ⟨i2, e2, v2⟩ := ok_of_spec (U64.mul_spec (x := UScalar.cast .U64 hi)
    (y := 4294967296#u64) (by simp only [hh]; simp [U64.max, U64.numBits]; omega))
  obtain ⟨i3, e3, v3⟩ := ok_of_spec (U64.add_spec (x := UScalar.cast .U64 lo) (y := i2)
    (by simp only [hl, v2, hh]; simp [U64.max, U64.numBits]; omega))
  simp only [e2, e3, bind_ok]
  apply Advances.zero hm2
  rw [show 4 + (4 + 0) = 4 + 4 from rfl, Generator.window_add, CryptoSpec.leNat_append]
  simp only [v3, hl, v2, hh, hlo, hhi, Generator.length_window]
  simp
  ring


/-- `unit_bits`: the IEEE 754 binary64 bits of the spec's `unitBits`. -/
theorem unit_bits_spec (w : U64) :
    ∃ b, entropy.unit_bits w = ok b ∧ b.val = EntropySpec.unitBits w.val := by
  obtain ⟨v, hv, hvv, -⟩ := ok_of_spec (U64.ShiftRight_IScalar_spec w 11#i32 (by decide)
    (by decide))
  have hwv : w.val < 2 ^ 64 := by scalar_tac
  have hval : v.val = w.val / 2 ^ 11 := by
    rw [hvv, Nat.shiftRight_eq_div_pow]; rfl
  have hv53 : v.val < 2 ^ 53 := by rw [hval]; omega
  unfold entropy.unit_bits
  simp only [hv, bind_ok]
  by_cases h0 : v.val = 0
  · have hz : v = 0#u64 := UScalar.eq_of_val_eq (by simp [h0])
    refine ⟨0#u64, by simp [hz], ?_⟩
    simp [EntropySpec.unitBits]; omega
  · have hnz : v ≠ 0#u64 := fun h => h0 (by simp [h])
    set k := Nat.log 2 v.val with hk
    have hpow : 2 ^ k ≤ v.val := Nat.pow_log_le_self 2 h0
    have hlt : v.val < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have hk52 : k ≤ 52 := by
      by_contra hc
      have : 2 ^ 53 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    -- The leading zeros of a nonzero value below 2^53.
    have hbv : v.bv ≠ 0 := by
      intro h; apply h0; rw [← UScalar.bv_toNat, h]; rfl
    have hlz : BitVec.leadingZeros v.bv = 63 - k := by
      simp only [BitVec.leadingZeros, hbv, ↓reduceIte, UScalar.bv_toNat, ← hk]
      rw [show UScalarTy.U64.numBits = 64 from rfl]; omega
    have hzv : (core.num.U64.leading_zeros v).val = 63 - k := by
      simp only [core.num.U64.leading_zeros, hlz]
      simp [UScalar.val]; omega
    obtain ⟨e, he, hev⟩ := ok_of_spec (U64.sub_spec (x := 1033#u64)
      (y := UScalar.cast .U64 (core.num.U64.leading_zeros v)) (by simp [hzv]; omega))
    obtain ⟨s, hs, hsv⟩ := ok_of_spec (U32.sub_spec (x := core.num.U64.leading_zeros v)
      (y := 11#u32) (by simp [hzv]; omega))
    have hsv' : s.val = 52 - k := by rw [hsv.1, hzv]; simp; omega
    obtain ⟨t, ht, htv, -⟩ := ok_of_spec (U64.ShiftLeft_spec v s (by rw [hsv']; omega))
    have hshift : v.val * 2 ^ (52 - k) < 2 ^ 53 := by
      calc v.val * 2 ^ (52 - k) < 2 ^ (k + 1) * 2 ^ (52 - k) :=
            Nat.mul_lt_mul_of_pos_right hlt (by positivity)
        _ = 2 ^ 53 := by rw [← Nat.pow_add]; congr 1; omega
    have htv' : t.val = v.val * 2 ^ (52 - k) := by
      rw [htv, hsv', Nat.shiftLeft_eq, U64.size]
      apply Nat.mod_eq_of_lt
      simp [U64.numBits]; omega
    obtain ⟨x, hx, hxv, -⟩ := ok_of_spec (U64.ShiftLeft_IScalar_spec e 52#i32 (by decide)
      (by decide))
    have hev' : e.val = 970 + k := by rw [hev.1]; simp [hzv]; omega
    have hxv' : x.val = (970 + k) * 2 ^ 52 := by
      rw [hxv, hev', Nat.shiftLeft_eq, U64.size]
      apply Nat.mod_eq_of_lt
      simp [U64.numBits]
      have : (970 + k) * 2 ^ 52 ≤ 1022 * 2 ^ 52 := Nat.mul_le_mul_right _ (by omega)
      omega
    simp only [hnz, ↓reduceIte, lift, bind_ok, he, hs, ht, hx]
    refine ⟨_, rfl, ?_⟩
    -- The fraction field: the value without its leading one, shifted to 52 bits.
    have hr : v.val * 2 ^ (52 - k) = 2 ^ 52 + (v.val - 2 ^ k) * 2 ^ (52 - k) := by
      have h52 : 2 ^ k * 2 ^ (52 - k) = 2 ^ 52 := by rw [← Nat.pow_add]; congr 1; omega
      rw [Nat.sub_mul, h52]
      have : 2 ^ 52 ≤ v.val * 2 ^ (52 - k) := by
        rw [← h52]; exact Nat.mul_le_mul_right _ hpow
      omega
    have hfr : (v.val - 2 ^ k) * 2 ^ (52 - k) < 2 ^ 52 := by omega
    have hfrac : (t &&& 4503599627370495#u64).val = (v.val - 2 ^ k) * 2 ^ (52 - k) := by
      rw [UScalar.val_and, htv', show (4503599627370495#u64).val = 2 ^ 52 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, hr, Nat.add_mod_left, Nat.mod_eq_of_lt hfr]
    rw [UScalar.val_or, hxv', hfrac, Nat.mul_comm (970 + k),
      ← Nat.two_pow_add_eq_or_of_lt hfr]
    simp only [EntropySpec.unitBits, ← hval, h0, ↓reduceIte, Nat.log2_eq_log_two, ← hk]
    ring

/-- `random_f64_bits`: a `random_u64` word as the bits `unit_bits` gives, the
spec's `randomF64Bits`. -/
theorem random_f64_bits_spec (inst : entropy.Generator G) (gen : Generator) (g : G)
    (hc : Computes inst gen g) (m : entropy.Stream G) (hm : Inv gen g m) :
    Advances gen g (entropy.Stream.random_f64_bits inst m) m 8
      (fun b => b.val = (EntropySpec.randomF64Bits gen (view m)).1) := by
  unfold entropy.Stream.random_f64_bits
  rw [show (8 : Nat) = 8 + 0 from rfl]
  apply Advances.bind (random_u64_spec inst gen g hc m hm)
  intro w m' hw hm' _
  obtain ⟨b, hb, hbv⟩ := unit_bits_spec w
  simp only [uncurry_apply_pair, hb, bind_ok]
  apply Advances.zero hm'
  simp only [hbv, hw, EntropySpec.randomF64Bits, EntropySpec.randomU64, EntropySpec.fill]

/-- The rejection loop of `random_below`, when word `k` is the first word at
or above the threshold and it fits in the keystream. -/
theorem random_below_loop_found (inst : entropy.Generator G) (gen : Generator)
    (g : G) (hc : Computes inst gen g) (t : U64) :
    ∀ (k : Nat) (m : entropy.Stream G), Inv gen g m →
      (∀ j < k, EntropySpec.wordAt gen (view m) j < t.val) →
      t.val ≤ EntropySpec.wordAt gen (view m) k →
      (view m).pos + 8 * (k + 1) ≤ keystreamLength →
      ∃ m' v, entropy.Stream.random_below_loop inst m t = ok (m', v) ∧ Inv gen g m' ∧
        v.val = EntropySpec.wordAt gen (view m) k ∧ view m' = (view m).skip (8 * (k + 1)) := by
  intro k
  induction k with
  | zero =>
    intro m hm _ hacc hfit
    have hr := random_u64_spec inst gen g hc m hm
    rw [Advances.iff_of_le (show (view m).pos + 8 ≤ keystreamLength by omega)] at hr
    obtain ⟨a, m1, hr, ha, hm1, hv1⟩ := hr
    have hav : a.val = EntropySpec.wordAt gen (view m) 0 := by
      rw [ha]; simp [EntropySpec.wordAt]
    have hge : a ≥ t := (UScalar.le_equiv _ _).mpr (by rw [hav]; exact hacc)
    refine ⟨m1, a, ?_, hm1, hav, by rw [hv1]⟩
    unfold entropy.Stream.random_below_loop
    rw [loop]
    simp only [entropy.Stream.random_below_loop.body, hr, uncurry_apply_pair, bind_ok, hge,
      ↓reduceIte]
  | succ k ih =>
    intro m hm hbefore hacc hfit
    have hr := random_u64_spec inst gen g hc m hm
    rw [Advances.iff_of_le (show (view m).pos + 8 ≤ keystreamLength by omega)] at hr
    obtain ⟨a, m1, hr, ha, hm1, hv1⟩ := hr
    have hav : a.val = EntropySpec.wordAt gen (view m) 0 := by
      rw [ha]; simp [EntropySpec.wordAt]
    have hng : ¬ a ≥ t := by
      intro h; have := (UScalar.le_equiv _ _).mp h; have := hbefore 0 (by omega); omega
    have hrest := ih m1 hm1
      (fun j hj => by rw [hv1, wordAt_skip]; exact hbefore (j + 1) (by omega))
      (by rw [hv1, wordAt_skip]; exact hacc)
      (by rw [hv1, pos_skip]; omega)
    obtain ⟨m', v, hl, hm', hvv, hv'⟩ := hrest
    refine ⟨m', v, ?_, hm', by rw [hvv, hv1, wordAt_skip], ?_⟩
    · unfold entropy.Stream.random_below_loop
      rw [loop]
      simp only [entropy.Stream.random_below_loop.body, hr, uncurry_apply_pair, bind_ok, hng,
        ↓reduceIte]
      unfold entropy.Stream.random_below_loop at hl
      exact hl
    · rw [hv', hv1, EntropySpec.Stream.skip_skip]
      congr 1
      ring

/-- The rejection loop of `random_below` does not return when no word that
fits in the keystream reaches the threshold. -/
theorem random_below_loop_none (inst : entropy.Generator G) (gen : Generator)
    (g : G) (hc : Computes inst gen g) (t : U64) :
    ∀ (n : Nat) (m : entropy.Stream G), keystreamLength - (view m).pos = n → Inv gen g m →
      (∀ j, (view m).pos + 8 * (j + 1) ≤ keystreamLength →
        EntropySpec.wordAt gen (view m) j < t.val) →
      ∀ x, entropy.Stream.random_below_loop inst m t ≠ ok x := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m hn hm hall x hx
    have hr := random_u64_spec inst gen g hc m hm
    unfold entropy.Stream.random_below_loop at hx
    rw [loop] at hx
    simp only [entropy.Stream.random_below_loop.body] at hx
    by_cases hfit : (view m).pos + 8 ≤ keystreamLength
    · rw [Advances.iff_of_le hfit] at hr
      obtain ⟨a, m1, hr, ha, hm1, hv1⟩ := hr
      have hav : a.val = EntropySpec.wordAt gen (view m) 0 := by
        rw [ha]; simp [EntropySpec.wordAt]
      have hng : ¬ a ≥ t := by
        intro h; have := (UScalar.le_equiv _ _).mp h; have := hall 0 (by omega); omega
      simp only [hr, uncurry_apply_pair, bind_ok, hng, ↓reduceIte] at hx
      have hpos : (view m1).pos = (view m).pos + 8 := by rw [hv1, pos_skip]
      have hle := view_pos_le gen g m1 hm1
      refine ih (keystreamLength - (view m1).pos) (by omega) m1 rfl hm1 ?_ x ?_
      · intro j hj
        rw [hv1, wordAt_skip]
        exact hall (j + 1) (by rw [hpos] at hj; omega)
      · unfold entropy.Stream.random_below_loop
        exact hx
    · rw [Advances.iff_of_not_le hfit] at hr
      exact bind_ne_ok' (bind_ne_ok' hr _) _ x hx

theorem wrapping_neg_spec (b : U64) (hb : b.val ≠ 0) :
    ∃ i, core.num.U64.wrapping_neg b = ok i ∧ i.val = 2 ^ 64 - b.val := by
  refine ⟨_, rfl, ?_⟩
  have : b.val < 2 ^ 64 := by scalar_tac
  simp [U64.size, U64.numBits]
  omega

/-- `random_below`: the spec's `randomBelow` when its loop ends inside the
keystream, and no return otherwise. -/
theorem random_below_spec (inst : entropy.Generator G) (gen : Generator) (g : G) (hc : Computes inst gen g)
    (m : entropy.Stream G) (hm : Inv gen g m) (bound : U64) :
    match EntropySpec.randomBelow gen (view m) bound.val with
    | some (v, s') =>
      if s'.pos ≤ keystreamLength then
        ∃ r m', entropy.Stream.random_below inst m bound = ok (r, m') ∧ r.val = v ∧
          Inv gen g m' ∧ view m' = s'
      else ∀ x, entropy.Stream.random_below inst m bound ≠ ok x
    | none => ∀ x, entropy.Stream.random_below inst m bound ≠ ok x := by
  by_cases hb : bound.val = 0
  · have hz : bound = 0#u64 := UScalar.eq_of_val_eq (by simp [hb])
    have hs : EntropySpec.randomBelow gen (view m) bound.val = some (0, view m) := by
      rw [hb]; exact EntropySpec.randomBelow_zero gen (view m)
    rw [hs]
    simp only [view_pos_le gen g m hm, ↓reduceIte]
    exact ⟨0#u64, m, by simp [entropy.Stream.random_below, hz], rfl, hm, rfl⟩
  · have hnz : bound ≠ 0#u64 := fun h => hb (by simp [h])
    obtain ⟨i, hi, hiv⟩ := wrapping_neg_spec bound hb
    obtain ⟨t, ht, htv⟩ := ok_of_spec (U64.rem_spec i (y := bound) hb)
    have htv' : t.val = EntropySpec.threshold bound.val := by
      rw [htv, hiv]; rfl
    have hunf : entropy.Stream.random_below inst m bound =
        Aeneas.Std.bind (entropy.Stream.random_below_loop inst m t)
          (uncurry fun self1 value => Aeneas.Std.bind (value % bound) fun i1 => ok (i1, self1)) := by
      simp only [entropy.Stream.random_below, hnz, ↓reduceIte, hi, ht, bind_ok]
    rcases randomBelow_cases gen (view m) bound.val hb with ⟨hnone, hall⟩ | ⟨k, hbefore, hacc, hsome⟩
    · rw [hnone, hunf]
      refine bind_ne_ok' (random_below_loop_none inst gen g hc t _ m rfl hm ?_) _
      intro j _
      rw [htv']; exact hall j
    · rw [hsome]
      simp only [pos_skip]
      by_cases hfit : (view m).pos + 8 * (k + 1) ≤ keystreamLength
      · simp only [hfit, ↓reduceIte]
        obtain ⟨m', v, hl, hm', hvv, hv'⟩ := random_below_loop_found inst gen g hc t k m hm
          (fun j hj => by rw [htv']; exact hbefore j hj) (by rw [htv']; exact hacc) hfit
        obtain ⟨r, hr, hrv⟩ := ok_of_spec (U64.rem_spec v (y := bound) hb)
        exact ⟨r, m', by simp [hunf, hl, hr], by rw [hrv, hvv], hm', hv'⟩
      · simp only [hfit, ↓reduceIte]
        rw [hunf]
        refine bind_ne_ok' (random_below_loop_none inst gen g hc t _ m rfl hm ?_) _
        intro j hj
        by_contra hc'
        have hle : k ≤ j := by
          by_contra hkj
          have := hbefore j (by omega)
          omega
        omega

/-- `fork`: a child at position zero of the parent's next 32 bytes, and the
parent advanced by 32; no return when 32 bytes do not fit. -/
theorem fork_spec (inst : entropy.Generator G) (gen : Generator) (g : G) (hc : Computes inst gen g)
    (m : entropy.Stream G) (hm : Inv gen g m) :
    if (view m).pos + 32 ≤ keystreamLength then
      ∃ c m', entropy.Stream.fork inst m = ok (c, m') ∧ Inv gen g c ∧ Inv gen g m' ∧
        view c = (EntropySpec.fork gen (view m)).1 ∧ view m' = (EntropySpec.fork gen (view m)).2
    else ∀ x, entropy.Stream.fork inst m ≠ ok x := by
  have hf := fill_spec inst gen g hc m hm (Array.to_slice (Array.repeat 32#usize 0#u8))
  have hlen : (Array.to_slice (Array.repeat 32#usize 0#u8)).val.length = 32 := by
    simp [Array.to_slice]
  rw [hlen] at hf
  have hunf : entropy.Stream.fork inst m =
      (do let (self1, s1) ← entropy.Stream.fill inst m
            (Array.to_slice (Array.repeat 32#usize 0#u8))
          let s2 ← entropy.Stream.with_generator inst self1.generator
            (Array.from_slice (Array.repeat 32#usize 0#u8) s1)
          ok (s2, self1)) := by
    simp [entropy.Stream.fork, lift, Array.to_slice_mut]
  rw [hunf]
  split_ifs at hf ⊢ with hfit
  · obtain ⟨m1, out, hl, hm1, hv1, ho⟩ := hf
    obtain ⟨c, hcw, hcm, hcv⟩ := with_generator_spec inst gen g hc
      (Array.from_slice (Array.repeat 32#usize 0#u8) out)
    refine ⟨c, m1, by simp [hl, hm1.2.2, hcw], hcm, hm1, ?_, hv1⟩
    rw [hcv]
    simp only [EntropySpec.fork, EntropySpec.Stream.new, EntropySpec.childSeed]
    congr 1
    apply EntropySpec.Seed.ext
    simp only [seedOf]
    rw [Array.from_slice_val _ _ (by rw [ho]; simp), ho]
  · exact bind_ne_ok hf _

/-- `position`: 64 bytes per block before the current one, then the bytes
drawn from it. -/
theorem position_spec (inst : entropy.Generator G) (m : entropy.Stream G) :
    ∃ p, entropy.Stream.position inst m = ok p ∧ p.val = 64 * m.counter.val + m.used.val := by
  have hc := counter_lt m
  have hu : m.used.val < 2 ^ 64 := by
    have hle : m.used.val ≤ Usize.max := by scalar_tac
    rcases Usize.bounds_eq with h | h <;> rw [h] at hle <;>
      simp [U32.max, U64.max, U32.numBits, U64.numBits] at hle <;> omega
  obtain ⟨a, ha, hav⟩ := ok_of_spec (U128.mul_spec (x := UScalar.cast .U128 m.counter)
    (y := 64#u128) (by simp [U128.max, U128.numBits]; omega))
  obtain ⟨b, hb, hbv⟩ := ok_of_spec (U128.add_spec (x := a)
    (y := UScalar.cast .U128 m.used) (by simp [hav, U128.max, U128.numBits]; omega))
  refine ⟨b, by simp [entropy.Stream.position, lift, ha, hb], ?_⟩
  rw [hbv, hav]
  simp
  omega

/-- `can_draw n`: whether `n` more bytes fit before the end of the keystream,
the bound every draw is proved under (`Advances`). -/
theorem can_draw_spec (inst : entropy.Generator G) (m : entropy.Stream G) (n : U64) :
    entropy.Stream.can_draw inst m n = ok (decide ((view m).pos + n.val ≤ keystreamLength)) := by
  obtain ⟨p, hp, hpv⟩ := position_spec inst m
  have hc := counter_lt m
  have hu : m.used.val < 2 ^ 64 := by
    have hle : m.used.val ≤ Usize.max := by scalar_tac
    rcases Usize.bounds_eq with h | h <;> rw [h] at hle <;>
      simp [U32.max, U64.max, U32.numBits, U64.numBits] at hle <;> omega
  have hn : n.val < 2 ^ 64 := by scalar_tac
  obtain ⟨b, hb, hbv⟩ := ok_of_spec (U128.add_spec (x := p) (y := UScalar.cast .U128 n)
    (by simp [hpv, U128.max, U128.numBits]; omega))
  obtain ⟨k, hk, hkv⟩ : ∃ k : U128, entropy.KEYSTREAM_BYTES = ok k ∧ k.val = 2 ^ 70 :=
    ⟨1180591620717411303424#u128, by unfold entropy.KEYSTREAM_BYTES; rfl,
      rfl⟩
  simp only [entropy.Stream.can_draw, hp, lift, bind_ok, hb, hk, ok.injEq,
    decide_eq_decide]
  rw [UScalar.le_equiv, hbv, hpv, hkv]
  simp [view, keystreamLength]

/-- The loop of `==`: from byte `i` on, the seeds are compared; at the end
the positions are. -/
theorem eq_loop_spec (inst : entropy.Generator G) (m n : entropy.Stream G) :
    ∀ (k : Nat) (i : Usize), 32 - i.val = k → i.val ≤ 32 →
      (∀ j < i.val, m.seed.val[j]? = n.seed.val[j]?) →
      entropy.Stream.Insts.CoreCmpPartialEqStream.eq_loop inst m.generator m.seed m.counter
          m.block m.used n.generator n.seed n.counter n.block n.used i =
        ok (decide (m.seed.val = n.seed.val ∧
          64 * m.counter.val + m.used.val = 64 * n.counter.val + n.used.val)) := by
  have hlm : m.seed.val.length = 32 := by simp
  have hln : n.seed.val.length = 32 := by simp
  intro k
  induction k with
  | zero =>
    intro i hk hle hbefore
    have hi : i.val = 32 := by omega
    have hn : ¬ i < 32#usize := by rw [UScalar.lt_equiv]; simp [hi]
    obtain ⟨p, hp, hpv⟩ := position_spec inst m
    obtain ⟨q, hq, hqv⟩ := position_spec inst n
    have hseed : m.seed.val = n.seed.val :=
      List.ext_getElem? (fun j => by
        by_cases hj : j < 32
        · exact hbefore j (by omega)
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)])
    unfold entropy.Stream.Insts.CoreCmpPartialEqStream.eq_loop
    rw [loop]
    simp only [entropy.Stream.Insts.CoreCmpPartialEqStream.eq_loop.body, hn, ↓reduceIte,
      hp, hq, bind_ok]
    have hpq : (p = q) ↔ (64 * m.counter.val + m.used.val = 64 * n.counter.val + n.used.val) := by
      rw [← hpv, ← hqv]
      exact ⟨fun h => by rw [h], fun h => UScalar.eq_of_val_eq h⟩
    simp [hseed, hpq]
  | succ k ih =>
    intro i hk hle hbefore
    have hi : i.val < 32 := by omega
    have hy : i < 32#usize := by rw [UScalar.lt_equiv]; simpa using hi
    have him : i.val < m.seed.val.length := by omega
    have hin : i.val < n.seed.val.length := by omega
    have hm1 : Array.index_usize m.seed i = ok m.seed.val[i.val] := by
      simp [Array.index_usize, List.getElem?_eq_getElem him]
    have hn1 : Array.index_usize n.seed i = ok n.seed.val[i.val] := by
      simp [Array.index_usize, List.getElem?_eq_getElem hin]
    unfold entropy.Stream.Insts.CoreCmpPartialEqStream.eq_loop
    rw [loop]
    simp only [entropy.Stream.Insts.CoreCmpPartialEqStream.eq_loop.body, hy, ↓reduceIte, hm1,
      hn1, bind_ok]
    by_cases hne : m.seed.val[i.val] = n.seed.val[i.val]
    · obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
        (by scalar_tac))
      have hb : (m.seed.val[i.val] != n.seed.val[i.val]) = false := by simp [hne]
      simp only [hb, Bool.false_eq_true, ↓reduceIte, hi1, bind_ok]
      have := ih i1 (by simp [hi1v]; omega) (by simp [hi1v]; omega) (fun j hj => by
        by_cases hji : j = i.val
        · subst hji
          rw [List.getElem?_eq_getElem him, List.getElem?_eq_getElem hin, hne]
        · exact hbefore j (by simp [hi1v] at hj; omega))
      unfold entropy.Stream.Insts.CoreCmpPartialEqStream.eq_loop at this
      exact this
    · have hb : (m.seed.val[i.val] != n.seed.val[i.val]) = true := by simpa using hne
      simp only [hb, ↓reduceIte, bind_ok]
      have hseed : m.seed.val ≠ n.seed.val := fun h => hne (by simp [h])
      simp [hseed]

/-- `==`: the generators' `==`; when it holds, whether both states stand for
the same stream, the same seed at the same position. -/
theorem eq_spec (inst : entropy.Generator G) (m n : entropy.Stream G) (b : Bool)
    (hg : inst.corecmpEqInst.partialEqInst.eq m.generator n.generator = ok b) :
    ∃ r, entropy.Stream.Insts.CoreCmpPartialEqStream.eq inst m n = ok r ∧
      (r = true ↔ b = true ∧ view m = view n) := by
  have h := eq_loop_spec inst m n 32 0#usize (by simp) (by simp) (fun j hj => by simp at hj)
  cases b with
  | false => exact ⟨false, by simp [entropy.Stream.Insts.CoreCmpPartialEqStream.eq, hg], by simp⟩
  | true =>
    have he : entropy.Stream.Insts.CoreCmpPartialEqStream.eq inst m n =
        ok (decide (m.seed.val = n.seed.val ∧
          64 * m.counter.val + m.used.val = 64 * n.counter.val + n.used.val)) := by
      simp only [entropy.Stream.Insts.CoreCmpPartialEqStream.eq, hg, bind_ok, ↓reduceIte, h]
    refine ⟨_, he, ?_⟩
    simp only [decide_eq_true_eq, view, EntropySpec.Stream.mk.injEq, true_and]
    constructor
    · rintro ⟨hs, hp⟩
      exact ⟨EntropySpec.Seed.ext hs, hp⟩
    · rintro ⟨hs, hp⟩
      exact ⟨congrArg EntropySpec.Seed.bytes hs, hp⟩

/-- `clone`: the same state. -/
theorem clone_spec (inst : entropy.Generator G) (m : entropy.Stream G) :
    entropy.Stream.Insts.CoreCloneClone.clone inst m = ok m := by rfl



end EntropyProofs
