module

public import FictionetCore
public import EntropySpec
public import Table
public import EntropyFacts
public import CryptoSpec.Montgomery

@[expose] public section

/-! # The random stream

Theorems about the Aeneas translation of `base/core/src/entropy.rs`, one per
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
  rfl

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
    entropy.Stream.Insts.CoreCloneClone.clone inst m = ok m := rfl


/-! ## ChaCha20 (RFC 8439 2.1 to 2.3, Bernstein's counter layout) -/

/-- A Rust `u32` as the `UInt32` the crypto spec computes with. -/
def uint32Of (x : U32) : UInt32 := UInt32.ofBitVec x.bv

/-- A ChaCha20 state as the crypto spec's array of words. -/
def stateOf (s : Std.Array U32 16#usize) : _root_.Array UInt32 := (s.val.map uint32Of).toArray

/-- `wrapping_add` is `UInt32` addition. -/
theorem uint32Of_wrapping_add (x y : U32) : uint32Of (core.num.U32.wrapping_add x y) = uint32Of x + uint32Of y := rfl

/-- `^` is `UInt32` exclusive or. -/
theorem uint32Of_xor (x y : U32) : uint32Of (x ^^^ y) = uint32Of x ^^^ uint32Of y := rfl

/-- `rotate_left` by 1 to 31 is the crypto spec's rotation. -/
theorem uint32Of_rotate_left (x r : U32) (h0 : 0 < r.val) (h : r.val < 32) :
    uint32Of (core.num.U32.rotate_left x r) =
      (uint32Of x <<< uint32Of r) ||| (uint32Of x >>> (32 - uint32Of r)) := by
  apply UInt32.toBitVec_inj.mp
  simp only [uint32Of, core.num.U32.rotate_left, UScalar.rotate_left, UInt32.toBitVec_or,
    UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight, UInt32.toBitVec_sub]
  rw [BitVec.rotateLeft_def]
  have hr : r.bv.toNat = r.val := rfl
  rw [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']
  show (x.bv <<< _ ||| x.bv >>> _) = _
  simp only [UScalarTy.U32_numBits_eq, BitVec.toNat_umod, BitVec.toNat_sub, hr]
  congr 2
  simp
  omega

/-- Reading an array inside its bounds. -/
theorem index_ok {α : Type} {n : Usize} (s : Std.Array α n) (i : Usize) (h : i.val < n.val) :
    Std.Array.index_usize s i = ok (s.val[i.val]'(by simp; omega)) := by
  have hl : i.val < s.val.length := by simp; omega
  simp [Std.Array.index_usize, List.getElem?_eq_getElem hl]

/-- Writing an array inside its bounds. -/
theorem update_ok {α : Type} {n : Usize} (s : Std.Array α n) (i : Usize) (x : α)
    (h : i.val < n.val) : Std.Array.update s i x = ok (s.set i x) := by
  have hl : i.val < s.val.length := by simp; omega
  simp [Std.Array.update, List.getElem?_eq_getElem hl, Std.Array.set]

theorem uint32Of_rotate_left_16 (x : U32) : uint32Of (core.num.U32.rotate_left x 16#u32) =
    (uint32Of x <<< 16) ||| (uint32Of x >>> (32 - 16)) := uint32Of_rotate_left x 16#u32 (by decide) (by decide)
theorem uint32Of_rotate_left_12 (x : U32) : uint32Of (core.num.U32.rotate_left x 12#u32) =
    (uint32Of x <<< 12) ||| (uint32Of x >>> (32 - 12)) := uint32Of_rotate_left x 12#u32 (by decide) (by decide)
theorem uint32Of_rotate_left_8 (x : U32) : uint32Of (core.num.U32.rotate_left x 8#u32) =
    (uint32Of x <<< 8) ||| (uint32Of x >>> (32 - 8)) := uint32Of_rotate_left x 8#u32 (by decide) (by decide)
theorem uint32Of_rotate_left_7 (x : U32) : uint32Of (core.num.U32.rotate_left x 7#u32) =
    (uint32Of x <<< 7) ||| (uint32Of x >>> (32 - 7)) := uint32Of_rotate_left x 7#u32 (by decide) (by decide)

theorem quarter_round_spec (s : Std.Array U32 16#usize) (a b c d : Usize)
    (ha : a.val < 16) (hb : b.val < 16) (hc : c.val < 16) (hd : d.val < 16)
    (hab : a.val ≠ b.val) (hac : a.val ≠ c.val) (had : a.val ≠ d.val)
    (hbc : b.val ≠ c.val) (hbd : b.val ≠ d.val) (hcd : c.val ≠ d.val) :
    ∃ s', entropy.quarter_round s a b c d = ok s' ∧
      stateOf s' = CryptoSpec.chachaQuarter (stateOf s) a.val b.val c.val d.val := by
  unfold entropy.quarter_round
  simp only [index_ok (n := 16#usize) _ _ ha, index_ok (n := 16#usize) _ _ hb, index_ok (n := 16#usize) _ _ hc, index_ok (n := 16#usize) _ _ hd, lift, bind_ok,
    update_ok (n := 16#usize) _ _ _ ha, update_ok (n := 16#usize) _ _ _ hb, update_ok (n := 16#usize) _ _ _ hc, update_ok (n := 16#usize) _ _ _ hd]
  refine ⟨_, rfl, ?_⟩
  have hl : s.val.length = 16 := by simp
  have ea : (stateOf s).getD a.val 0 = uint32Of s.val[a.val] := by
    simp [stateOf, Array.getD_eq_getD_getElem?, List.getElem?_eq_getElem (show a.val < s.val.length by omega)]
  have eb : (stateOf s).getD b.val 0 = uint32Of s.val[b.val] := by
    simp [stateOf, Array.getD_eq_getD_getElem?, List.getElem?_eq_getElem (show b.val < s.val.length by omega)]
  have ec : (stateOf s).getD c.val 0 = uint32Of s.val[c.val] := by
    simp [stateOf, Array.getD_eq_getD_getElem?, List.getElem?_eq_getElem (show c.val < s.val.length by omega)]
  have ed : (stateOf s).getD d.val 0 = uint32Of s.val[d.val] := by
    simp [stateOf, Array.getD_eq_getD_getElem?, List.getElem?_eq_getElem (show d.val < s.val.length by omega)]
  simp only [CryptoSpec.chachaQuarter, ea, eb, ec, ed]
  simp only [Std.Array.set_val_eq, List.getElem_set, Ne.symm hab, Ne.symm hac, Ne.symm had,
    Ne.symm hbc, Ne.symm hbd, Ne.symm hcd, hab, hac, had, hbc, hbd, hcd, ite_false, ite_true]
  apply Array.ext
  · simp [stateOf]
  · intro j h1 h2
    simp only [stateOf, Std.Array.set_val_eq, List.getElem_toArray, List.getElem_map, List.getElem_set,
      Array.set!_eq_setIfInBounds]
    by_cases jd : d.val = j
    · subst jd; simp [hbd, hcd, uint32Of_wrapping_add, uint32Of_xor, uint32Of_rotate_left_16, uint32Of_rotate_left_12, uint32Of_rotate_left_8]
    by_cases jc : c.val = j
    · subst jc; simp [hbc, Ne.symm hcd, uint32Of_wrapping_add, uint32Of_xor, uint32Of_rotate_left_16, uint32Of_rotate_left_12, uint32Of_rotate_left_8]
    by_cases jb : b.val = j
    · simp [jb, jc, jd, uint32Of_wrapping_add, uint32Of_xor, uint32Of_rotate_left_16, uint32Of_rotate_left_12, uint32Of_rotate_left_8, uint32Of_rotate_left_7]
    by_cases ja : a.val = j
    · simp [ja, jb, jc, jd, uint32Of_wrapping_add, uint32Of_xor, uint32Of_rotate_left_16, uint32Of_rotate_left_12]
    simp [ja, jb, jc, jd]

/-- The spec's double round: the `double` of `CryptoSpec.chachaBlock`. -/
def chachaDouble (s : _root_.Array UInt32) : _root_.Array UInt32 :=
  let s := CryptoSpec.chachaQuarter s 0 4 8 12
  let s := CryptoSpec.chachaQuarter s 1 5 9 13
  let s := CryptoSpec.chachaQuarter s 2 6 10 14
  let s := CryptoSpec.chachaQuarter s 3 7 11 15
  let s := CryptoSpec.chachaQuarter s 0 5 10 15
  let s := CryptoSpec.chachaQuarter s 1 6 11 12
  let s := CryptoSpec.chachaQuarter s 2 7 8 13
  CryptoSpec.chachaQuarter s 3 4 9 14

theorem double_round_spec (s : Std.Array U32 16#usize) :
    ∃ s', entropy.double_round s = ok s' ∧ stateOf s' = chachaDouble (stateOf s) := by
  obtain ⟨s1, h1, e1⟩ := quarter_round_spec s 0#usize 4#usize 8#usize 12#usize
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨s2, h2, e2⟩ := quarter_round_spec s1 1#usize 5#usize 9#usize 13#usize
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨s3, h3, e3⟩ := quarter_round_spec s2 2#usize 6#usize 10#usize 14#usize
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨s4, h4, e4⟩ := quarter_round_spec s3 3#usize 7#usize 11#usize 15#usize
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨s5, h5, e5⟩ := quarter_round_spec s4 0#usize 5#usize 10#usize 15#usize
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨s6, h6, e6⟩ := quarter_round_spec s5 1#usize 6#usize 11#usize 12#usize
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨s7, h7, e7⟩ := quarter_round_spec s6 2#usize 7#usize 8#usize 13#usize
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨s8, h8, e8⟩ := quarter_round_spec s7 3#usize 4#usize 9#usize 14#usize
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  refine ⟨s8, by simp only [entropy.double_round, h1, h2, h3, h4, h5, h6, h7, h8, bind_ok], ?_⟩
  simp only [e8, e7, e6, e5, e4, e3, e2, e1, chachaDouble]
  simp

/-- The loop of the 20 rounds: from round `r` on, `10 - r` double rounds. -/
theorem chacha20_block_loop1_spec :
    ∀ (k : Nat) (s : Std.Array U32 16#usize) (r : I32), 0 ≤ r.val → r.val + k = 10 →
      ∃ s', entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop1 s r = ok s' ∧
        stateOf s' = chachaDouble^[k] (stateOf s) := by
  intro k
  induction k with
  | zero =>
    intro s r _ hk
    have hn : ¬ r < 10#i32 := by rw [IScalar.lt_equiv]; simp; omega
    refine ⟨s, ?_, rfl⟩
    unfold entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop1
    rw [loop]
    simp [entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop1.body, hn]
  | succ k ih =>
    intro s r h0 hk
    have hy : r < 10#i32 := by rw [IScalar.lt_equiv]; simp; omega
    obtain ⟨s1, h1, e1⟩ := double_round_spec s
    obtain ⟨r1, hr1, hr1v⟩ := TableProofs.ok_of_spec (I32.add_spec (x := r) (y := 1#i32)
      (by scalar_tac) (by scalar_tac))
    obtain ⟨s', h', e'⟩ := ih s1 r1 (by simp [hr1v]; omega) (by simp [hr1v]; omega)
    refine ⟨s', ?_, by rw [e', e1, Function.iterate_succ_apply]⟩
    unfold entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop1
    rw [loop]
    simp only [entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop1.body, hy,
      ↓reduceIte, h1, hr1, bind_ok]
    unfold entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop1 at h'
    exact h'

/-- A `u32` is the `UInt32` of its value. -/
theorem uint32Of_eq_ofNat (x : U32) : uint32Of x = UInt32.ofNat x.val := by
  apply UInt32.toBitVec_inj.mp
  show x.bv = BitVec.ofNat 32 x.bv.toNat
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt x.bv.isLt).symm

/-- Word `j` of the key, as `CryptoSpec.chachaBlock` reads it. -/
def keyWord (seed : Std.Array U8 32#usize) (j : Nat) : UInt32 :=
  CryptoSpec.leWord ((seed.val.drop (4 * j)).take 4)

/-- Four bytes from `4 j`. -/
theorem take_four_drop (l : List U8) (j : Nat) (h : 4 * j + 4 ≤ l.length) :
    (l.drop (4 * j)).take 4 =
      [l[4 * j]'(by omega), l[4 * j + 1]'(by omega), l[4 * j + 2]'(by omega), l[4 * j + 3]'(by omega)] := by
  apply List.ext_getElem
  · simp; omega
  · intro k h1 h2
    simp only [List.length_cons, List.length_nil] at h2
    simp only [List.getElem_take, List.getElem_drop]
    obtain h | h | h | h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    all_goals subst h; rfl

/-- The key loop: from word `i` on, state word `4 + j` is key word `j`. -/
theorem chacha20_block_loop0_spec (seed : Std.Array U8 32#usize) :
    ∀ (k : Nat) (init : Std.Array U32 16#usize) (i : Usize), i.val + k = 8 →
      ∃ init', entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop0 seed init i =
          ok init' ∧
        ∀ t (ht : t < 16), uint32Of (init'.val[t]'(by simp; omega)) =
          if 4 + i.val ≤ t ∧ t < 12 then keyWord seed (t - 4)
          else uint32Of (init.val[t]'(by simp; omega)) := by
  have hs : seed.val.length = 32 := by simp
  intro k
  induction k with
  | zero =>
    intro init i hk
    have hn : ¬ i < 8#usize := by rw [UScalar.lt_equiv]; simp; omega
    refine ⟨init, ?_, fun t ht => by simp; omega⟩
    unfold entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop0
    rw [loop]
    simp [entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop0.body, hn]
  | succ k ih =>
    intro init i hk
    have hi : i.val < 8 := by omega
    have hy : i < 8#usize := by rw [UScalar.lt_equiv]; simpa using hi
    obtain ⟨at4, h1, v1⟩ := TableProofs.ok_of_spec (Usize.mul_spec (x := 4#usize) (y := i) (by scalar_tac))
    simp only [show (4#usize).val = 4 from rfl] at v1
    obtain ⟨a1, ha1, va1⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := at4) (y := 1#usize) (by scalar_tac))
    obtain ⟨a2, ha2, va2⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := at4) (y := 2#usize) (by scalar_tac))
    obtain ⟨a3, ha3, va3⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := at4) (y := 3#usize) (by scalar_tac))
    simp only [show (1#usize).val = 1 from rfl, show (2#usize).val = 2 from rfl,
      show (3#usize).val = 3 from rfl] at va1 va2 va3
    set b0 := seed.val[4 * i.val]'(by omega) with hb0
    set b1 := seed.val[4 * i.val + 1]'(by omega) with hb1
    set b2 := seed.val[4 * i.val + 2]'(by omega) with hb2
    set b3 := seed.val[4 * i.val + 3]'(by omega) with hb3
    have r0 : Std.Array.index_usize seed at4 = ok b0 := by
      rw [index_ok seed at4 (show at4.val < 32 by omega)]; simp [hb0, v1]
    have r1 : Std.Array.index_usize seed a1 = ok b1 := by
      rw [index_ok seed a1 (show a1.val < 32 by omega)]; simp [hb1, va1, v1]
    have r2 : Std.Array.index_usize seed a2 = ok b2 := by
      rw [index_ok seed a2 (show a2.val < 32 by omega)]; simp [hb2, va2, v1]
    have r3 : Std.Array.index_usize seed a3 = ok b3 := by
      rw [index_ok seed a3 (show a3.val < 32 by omega)]; simp [hb3, va3, v1]
    have c0 : (UScalar.cast .U32 b0).val = b0.val := by simp
    have c1 : (UScalar.cast .U32 b1).val = b1.val := by simp
    have c2 : (UScalar.cast .U32 b2).val = b2.val := by simp
    have c3 : (UScalar.cast .U32 b3).val = b3.val := by simp
    have l0 : b0.val < 256 := by scalar_tac
    have l1 : b1.val < 256 := by scalar_tac
    have l2 : b2.val < 256 := by scalar_tac
    have l3 : b3.val < 256 := by scalar_tac
    obtain ⟨i6, e6, v6⟩ := TableProofs.ok_of_spec (U32.mul_spec (x := UScalar.cast .U32 b1) (y := 256#u32)
      (by simp only [c1]; simp [U32.max, U32.numBits]; omega))
    obtain ⟨i7, e7, v7⟩ := TableProofs.ok_of_spec (U32.add_spec (x := UScalar.cast .U32 b0) (y := i6)
      (by simp only [c0, v6, c1]; simp [U32.max, U32.numBits]; omega))
    obtain ⟨i11, e11, v11⟩ := TableProofs.ok_of_spec (U32.mul_spec (x := UScalar.cast .U32 b2) (y := 65536#u32)
      (by simp only [c2]; simp [U32.max, U32.numBits]; omega))
    obtain ⟨i12, e12, v12⟩ := TableProofs.ok_of_spec (U32.add_spec (x := i7) (y := i11)
      (by simp only [v7, c0, v6, c1, v11, c2]; simp [U32.max, U32.numBits]; omega))
    obtain ⟨i16, e16, v16⟩ := TableProofs.ok_of_spec (U32.mul_spec (x := UScalar.cast .U32 b3)
      (y := 16777216#u32) (by simp only [c3]; simp [U32.max, U32.numBits]; omega))
    obtain ⟨i17, e17, v17⟩ := TableProofs.ok_of_spec (U32.add_spec (x := i12) (y := i16)
      (by simp only [v12, v7, c0, v6, c1, v11, c2, v16, c3]; simp [U32.max, U32.numBits]; omega))
    obtain ⟨i18, e18, v18⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := 4#usize) (y := i) (by scalar_tac))
    simp only [show (4#usize).val = 4 from rfl] at v18
    obtain ⟨i19, e19, v19⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    simp only [show (1#usize).val = 1 from rfl] at v19
    have hu : Std.Array.update init i18 i17 = ok (init.set i18 i17) :=
      update_ok init i18 i17 (show i18.val < 16 by omega)
    obtain ⟨init', h', e'⟩ := ih (init.set i18 i17) i19 (by omega)
    refine ⟨init', ?_, ?_⟩
    · have hbody : entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop0.body seed init i =
          ok (ControlFlow.cont (init.set i18 i17, i19)) := by
        simp only [entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop0.body, hy,
          ↓reduceIte, h1, r0, r1, r2, r3, ha1, ha2, ha3, lift, from_u8, bind_ok, e6, e7, e11, e12, e16, e17,
          e18, hu, e19]
      unfold entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop0
      rw [loop]
      simp only [hbody, bind_ok]
      unfold entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop0 at h'
      exact h'
    · intro t ht
      rw [e' t ht]
      simp only [Std.Array.set_val_eq, List.getElem_set, v18, v19]
      by_cases hti : t = 4 + i.val
      · subst hti
        have hw : uint32Of i17 = keyWord seed i.val := by
          rw [uint32Of_eq_ofNat, keyWord, take_four_drop seed.val i.val (by omega), CryptoSpec.leWord]
          simp only [v17, v12, v7, c0, v6, c1, v11, c2, v16, c3, Wire.leNat, ← hb0, ← hb1, ← hb2, ← hb3,
            show (256#u32).val = 256 from rfl, show (65536#u32).val = 65536 from rfl,
            show (16777216#u32).val = 16777216 from rfl]
          show UInt32.ofNat _ = UInt32.ofNat _
          congr 1
          omega
        simp [hw, show 4 + i.val < 12 by omega]
      · have : ¬ (4 + i.val = t) := fun h => hti h.symm
        simp only [this, ↓reduceIte]
        by_cases hr : 4 + (i.val + 1) ≤ t ∧ t < 12
        · simp only [hr, and_self, ↓reduceIte]
          have : 4 + i.val ≤ t ∧ t < 12 := ⟨by omega, hr.2⟩
          simp [this]
        · simp only [hr, ↓reduceIte]
          have : ¬ (4 + i.val ≤ t ∧ t < 12) := by omega
          simp [this]

/-- The output loop: from word `i` on, bytes `4 i` to 63 are the words of
`state + init`, little-endian. -/
theorem chacha20_block_loop2_spec (init state : Std.Array U32 16#usize) :
    ∀ (k : Nat) (out : Std.Array U8 64#usize) (i : Usize), i.val + k = 16 →
      ∃ out', entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop2 init state out i =
          ok out' ∧
        ∀ t (ht : t < 64), out'.val[t]'(by simp; omega) =
          if 4 * i.val ≤ t then
            Wire.byte ((core.num.U32.wrapping_add (state.val[t / 4]'(by simp; omega))
              (init.val[t / 4]'(by simp; omega))).val / 256 ^ (t % 4))
          else out.val[t]'(by simp; omega) := by
  intro k
  induction k with
  | zero =>
    intro out i hk
    have hn : ¬ i < 16#usize := by rw [UScalar.lt_equiv]; simp; omega
    refine ⟨out, ?_, fun t ht => by simp; omega⟩
    unfold entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop2
    rw [loop]
    simp [entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop2.body, hn]
  | succ k ih =>
    intro out i hk
    have hi : i.val < 16 := by omega
    have hy : i < 16#usize := by rw [UScalar.lt_equiv]; simpa using hi
    set w := core.num.U32.wrapping_add (state.val[i.val]'(by simp; omega))
      (init.val[i.val]'(by simp; omega)) with hw
    have rs : Std.Array.index_usize state i = ok (state.val[i.val]'(by simp; omega)) :=
      index_ok state i (show i.val < 16 by omega)
    have ri : Std.Array.index_usize init i = ok (init.val[i.val]'(by simp; omega)) :=
      index_ok init i (show i.val < 16 by omega)
    obtain ⟨at4, h1, v1⟩ := TableProofs.ok_of_spec (Usize.mul_spec (x := 4#usize) (y := i) (by scalar_tac))
    simp only [show (4#usize).val = 4 from rfl] at v1
    obtain ⟨a1, ha1, va1⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := at4) (y := 1#usize) (by scalar_tac))
    obtain ⟨a2, ha2, va2⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := at4) (y := 2#usize) (by scalar_tac))
    obtain ⟨a3, ha3, va3⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := at4) (y := 3#usize) (by scalar_tac))
    simp only [show (1#usize).val = 1 from rfl, show (2#usize).val = 2 from rfl,
      show (3#usize).val = 3 from rfl] at va1 va2 va3
    obtain ⟨w8, e8, v8, -⟩ := TableProofs.ok_of_spec (U32.ShiftRight_IScalar_spec w 8#i32 (by decide) (by decide))
    obtain ⟨w16, e16, v16, -⟩ := TableProofs.ok_of_spec (U32.ShiftRight_IScalar_spec w 16#i32 (by decide) (by decide))
    obtain ⟨w24, e24, v24, -⟩ := TableProofs.ok_of_spec (U32.ShiftRight_IScalar_spec w 24#i32 (by decide) (by decide))
    obtain ⟨i13, e13, v13⟩ := TableProofs.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    simp only [show (1#usize).val = 1 from rfl] at v13
    set o1 := out.set at4 (UScalar.cast .U8 w) with ho1
    set o2 := o1.set a1 (UScalar.cast .U8 w8) with ho2
    set o3 := o2.set a2 (UScalar.cast .U8 w16) with ho3
    set o4 := o3.set a3 (UScalar.cast .U8 w24) with ho4
    have u1 : Std.Array.update out at4 (UScalar.cast .U8 w) = ok o1 := update_ok _ _ _ (show at4.val < 64 by omega)
    have u2 : Std.Array.update o1 a1 (UScalar.cast .U8 w8) = ok o2 := update_ok _ _ _ (show a1.val < 64 by omega)
    have u3 : Std.Array.update o2 a2 (UScalar.cast .U8 w16) = ok o3 := update_ok _ _ _ (show a2.val < 64 by omega)
    have u4 : Std.Array.update o3 a3 (UScalar.cast .U8 w24) = ok o4 := update_ok _ _ _ (show a3.val < 64 by omega)
    obtain ⟨out', h', e'⟩ := ih o4 i13 (by omega)
    refine ⟨out', ?_, ?_⟩
    · have hbody : entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop2.body init state out i =
          ok (ControlFlow.cont (o4, i13)) := by
        simp only [entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop2.body, hy,
          ↓reduceIte, rs, ri, lift, bind_ok, h1, ha1, ha2, ha3, e8, e16, e24, e13, u1, u2, u3, u4, ← hw]
      unfold entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop2
      rw [loop]
      simp only [hbody, bind_ok]
      unfold entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block_loop2 at h'
      exact h'
    · intro t ht
      rw [e' t ht, v13]
      by_cases hlo : 4 * (i.val + 1) ≤ t
      · have : 4 * i.val ≤ t := by omega
        simp [hlo, this]
      · simp only [hlo, ↓reduceIte]
        have hbyte : ∀ (x : U32) (n : Nat), x.val = w.val / 256 ^ n →
            UScalar.cast .U8 x = Wire.byte (w.val / 256 ^ n) := by
          intro x n hx
          apply UScalar.eq_of_val_eq
          rw [Wire.byte_val, ← hx]
          simp
        by_cases hge : 4 * i.val ≤ t
        · simp only [hge, ↓reduceIte]
          have hq : t / 4 = i.val := by omega
          simp only [hq, ← hw]
          simp only [ho4, ho3, ho2, ho1, Std.Array.set_val_eq, List.getElem_set, v1, va1, va2, va3]
          obtain h | h | h | h : t = 4 * i.val ∨ t = 4 * i.val + 1 ∨ t = 4 * i.val + 2 ∨
              t = 4 * i.val + 3 := by omega
          · subst h
            simp only [show 4 * i.val + 3 ≠ 4 * i.val by omega, show 4 * i.val + 2 ≠ 4 * i.val by omega,
              show 4 * i.val + 1 ≠ 4 * i.val by omega, ↓reduceIte]
            simp only [Nat.mul_mod_right, pow_zero, Nat.div_one]
            simpa using hbyte w 0 (by simp)
          · subst h
            simp only [show 4 * i.val + 3 ≠ 4 * i.val + 1 by omega,
              show 4 * i.val + 2 ≠ 4 * i.val + 1 by omega, ↓reduceIte]
            rw [show (4 * i.val + 1) % 4 = 1 by omega]
            exact hbyte w8 1 (by rw [v8, Nat.shiftRight_eq_div_pow]; rfl)
          · subst h
            simp only [show 4 * i.val + 3 ≠ 4 * i.val + 2 by omega, ↓reduceIte]
            rw [show (4 * i.val + 2) % 4 = 2 by omega]
            exact hbyte w16 2 (by rw [v16, Nat.shiftRight_eq_div_pow]; rfl)
          · subst h
            simp only [↓reduceIte]
            rw [show (4 * i.val + 3) % 4 = 3 by omega]
            exact hbyte w24 3 (by rw [v24, Nat.shiftRight_eq_div_pow]; rfl)
        · simp only [hge, ↓reduceIte]
          simp only [ho4, ho3, ho2, ho1, Std.Array.set_val_eq, List.getElem_set, v1, va1, va2, va3]
          simp only [show ¬ (4 * i.val + 3 = t) by omega, show ¬ (4 * i.val + 2 = t) by omega,
            show ¬ (4 * i.val + 1 = t) by omega, show ¬ (4 * i.val = t) by omega, ↓reduceIte]

/-- The initial state of `CryptoSpec.chachaBlock`. -/
def chachaInit (key : Wire.Bytes) (counter : Nat) (nonce : Wire.Bytes) : _root_.Array UInt32 :=
  let words := fun (l : Wire.Bytes) (n : Nat) =>
    (List.range n).map fun i => CryptoSpec.leWord ((l.drop (4 * i)).take 4)
  #[0x61707865, 0x3320646e, 0x79622d32, 0x6b206574] ++ (words key 8).toArray ++
    #[counter.toUInt32] ++ (words nonce 3).toArray

/-- A fold over `range n` that ignores the index is `n` iterations. -/
theorem foldl_range_eq_iterate {α : Type} (f : α → α) (n : Nat) (x : α) :
    (List.range n).foldl (fun s _ => f s) x = f^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, ih, Function.iterate_succ_apply']; rfl

/-- `CryptoSpec.chachaBlock`: 20 rounds from `chachaInit`, the input state
added, written little-endian. -/
theorem chachaBlock_eq (key : Wire.Bytes) (counter : Nat) (nonce : Wire.Bytes) :
    CryptoSpec.chachaBlock key counter nonce =
      (List.range 16).flatMap fun i =>
        Wire.leBytes 4 (((chachaDouble^[10] (chachaInit key counter nonce)).getD i 0 +
          (chachaInit key counter nonce).getD i 0).toNat) := by
  simp only [CryptoSpec.chachaBlock]
  rw [foldl_range_eq_iterate]
  rfl

/-- Byte `t` of pieces of four bytes each is byte `t % 4` of piece `t / 4`. -/
theorem getElem_flatMap_four {α : Type} (g : Nat → List α) (hg : ∀ i, (g i).length = 4) :
    ∀ (n t : Nat) (h : t < ((List.range n).flatMap g).length),
      ((List.range n).flatMap g)[t] = (g (t / 4))[t % 4]'(by rw [hg]; omega) := by
  have hlen : ∀ n, ((List.range n).flatMap g).length = 4 * n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.flatMap_append]; simp [ih, hg]; ring
  intro n
  induction n with
  | zero => intro t h; simp at h
  | succ n ih =>
    intro t h
    have hl := hlen n
    have ht' : t < 4 * (n + 1) := by rw [hlen] at h; exact h
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil] at h ⊢
    by_cases ht : t < 4 * n
    · rw [List.getElem_append_left (by omega), ih t (by omega)]
    · rw [List.getElem_append_right (by omega)]
      have hq : t / 4 = n := by omega
      simp only [hq, hl]
      congr 1
      omega

/-- Byte `i` of a little-endian number. -/
theorem leBytes_getElem (w n i : Nat) (h : i < (Wire.leBytes w n).length) :
    (Wire.leBytes w n)[i] = Wire.byte (n / 256 ^ i) := by
  have := Wire.leBytes_getElem? w n i (by simpa using h)
  rw [List.getElem?_eq_getElem h] at this
  exact Option.some.inj this

/-- The crypto spec's word of four little-endian bytes of `x`. -/
theorem leWord_leBytes (x : Nat) :
    CryptoSpec.leWord (Wire.leBytes 4 x) = UInt32.ofNat (x % 4294967296) := by
  simp only [CryptoSpec.leWord, Wire.leNat_leBytes]
  rfl

/-- The value of a `u32` as a `UInt32`. -/
theorem toNat_uint32Of (x : U32) : (uint32Of x).toNat = x.val := rfl

/-- Word `i` of a state, as the crypto spec reads it. -/
theorem getD_stateOf (s : Std.Array U32 16#usize) (i : Nat) (h : i < 16) :
    (stateOf s).getD i 0 = uint32Of (s.val[i]'(by simp; omega)) := by
  simp [stateOf, Array.getD_eq_getD_getElem?, List.getElem?_eq_getElem (show i < s.val.length by simp; omega)]

/-- `ChaCha20::block`: the spec generator's block for the seed and counter. -/
theorem chacha20_block_spec (seed : Std.Array U8 32#usize) (counter : U64) :
    ∃ out, entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block () seed counter = ok out ∧
      out.val = CryptoSpec.chachaBlock seed.val (counter.val % 2 ^ 32)
        (Wire.leBytes 4 (counter.val / 2 ^ 32) ++ Wire.leBytes 8 0) := by
  set z := Std.Array.repeat 16#usize 0#u32 with hz
  have hzl : z.val.length = 16 := by simp
  set i1 := z.set 0#usize 1634760805#u32
  set i2 := i1.set 1#usize 857760878#u32
  set i3 := i2.set 2#usize 2036477234#u32
  set i4 := i3.set 3#usize 1797285236#u32
  have u1 : Std.Array.update z 0#usize 1634760805#u32 = ok i1 := update_ok _ _ _ (by simp)
  have u2 : Std.Array.update i1 1#usize 857760878#u32 = ok i2 := update_ok _ _ _ (by simp)
  have u3 : Std.Array.update i2 2#usize 2036477234#u32 = ok i3 := update_ok _ _ _ (by simp)
  have u4 : Std.Array.update i3 3#usize 1797285236#u32 = ok i4 := update_ok _ _ _ (by simp)
  obtain ⟨k4, hk4, ek4⟩ := chacha20_block_loop0_spec seed 8 i4 0#usize (by simp)
  set lo := UScalar.cast .U32 counter with hlo
  obtain ⟨sh, esh, vsh, -⟩ := TableProofs.ok_of_spec (U64.ShiftRight_IScalar_spec counter 32#i32
    (by decide) (by decide))
  set hi := UScalar.cast .U32 sh with hhi
  set k5 := k4.set 12#usize lo
  set k6 := k5.set 13#usize hi
  have u5 : Std.Array.update k4 12#usize lo = ok k5 := update_ok _ _ _ (by simp)
  have u6 : Std.Array.update k5 13#usize hi = ok k6 := update_ok _ _ _ (by simp)
  obtain ⟨st, hst, est⟩ := chacha20_block_loop1_spec 10 k6 0#i32 (by simp) (by simp)
  obtain ⟨out, hout, eout⟩ := chacha20_block_loop2_spec k6 st 16 (Std.Array.repeat 64#usize 0#u8) 0#usize
    (by simp)
  refine ⟨out, ?_, ?_⟩
  · simp only [entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block, ← hz, u1, u2, u3, u4,
      bind_ok, hk4, lift, ← hlo, u5, esh, ← hhi, u6, hst, hout]
  -- The initial states agree.
  have hinit : stateOf k6 = chachaInit seed.val (counter.val % 2 ^ 32)
      (Wire.leBytes 4 (counter.val / 2 ^ 32) ++ Wire.leBytes 8 0) := by
    have hshv : sh.val = counter.val / 2 ^ 32 := by
      rw [vsh, Nat.shiftRight_eq_div_pow]; rfl
    apply Array.ext
    · simp [stateOf, chachaInit]
    · intro t h1 h2
      have ht : t < 16 := by simpa [stateOf] using h1
      simp only [stateOf, List.getElem_toArray, List.getElem_map]
      have e4 := ek4 t ht
      simp only [show (0#usize).val = 0 from rfl, Nat.add_zero] at e4
      simp only [k6, k5, Std.Array.set_val_eq, List.getElem_set, show (12#usize).val = 12 from rfl,
        show (13#usize).val = 13 from rfl]
      obtain h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h :
          t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨
            t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 := by omega
      all_goals subst h
      all_goals first
        | (simp [e4, i4, i3, i2, i1, hz, chachaInit, keyWord, uint32Of_eq_ofNat, hlo, hhi, hshv]; done)
        | (simp [e4, i4, i3, i2, i1, hz, chachaInit, uint32Of_eq_ofNat, hhi, hshv, leWord_leBytes]; done)
        | simp [e4, i4, i3, i2, i1, hz, chachaInit, uint32Of_eq_ofNat, CryptoSpec.leWord, Wire.leBytes,
            Wire.leNat, Wire.byte_val]
  rw [chachaBlock_eq, ← hinit, ← est]
  apply List.ext_getElem
  · simp [List.length_flatMap]
  · intro t h1 h2
    have ht : t < 64 := by simpa using h1
    rw [getElem_flatMap_four _ (fun i => by simp) 16 t h2, eout t ht]
    simp only [show (0#usize).val = 0 from rfl, Nat.mul_zero, Nat.zero_le, ↓reduceIte,
      leBytes_getElem]
    rw [getD_stateOf _ _ (by omega), getD_stateOf _ _ (by omega), ← uint32Of_wrapping_add, toNat_uint32Of]

/-! ## The translated stream as the spec's implementation -/

/-- A call's result as an option: `none` when the call does not return. -/
def toOption {α : Type} (r : Result α) : Option α :=
  match r.match with
  | .ok a => some a
  | _ => none

theorem toOption_ok {α : Type} (a : α) : toOption (ok a) = some a := by
  simp [toOption]

theorem toOption_eq_none {α : Type} {r : Result α} (h : ∀ x, r ≠ ok x) : toOption r = none := by
  unfold toOption
  cases r with
  | ret x => exact absurd rfl (h x)
  | vis i k => simp
  | div => simp

theorem eq_ok_of_toOption {α : Type} {r : Result α} {a : α} (h : toOption r = some a) :
    r = ok a := by
  unfold toOption at h
  cases r with
  | ret x => simp at h; rw [h]
  | vis i k => simp at h
  | div => simp at h

/-- A spec seed as a 32-byte array. -/
def seedArray (s : Seed) : Array U8 32#usize := Array.from s.bytes (by simp [s.length_eq])

theorem seedOf_seedArray (s : Seed) : seedOf (seedArray s) = s :=
  EntropySpec.Seed.ext (by simp [seedOf, seedArray, Array.from_val])

theorem replicate_length_le_max (n : Nat) (h : n < 2 ^ 32) :
    (List.replicate n (0#u8)).length ≤ Usize.max := by
  simp only [List.length_replicate]
  rcases Usize.bounds_eq with e | e <;> rw [e] <;>
    simp [U32.max, U64.max, U32.numBits, U64.numBits] <;> omega

/-- `n` zero bytes, the slice the spec's `fill` call fills. -/
def zeros (n : Nat) (h : n < 2 ^ 32) : Slice U8 :=
  Slice.from (List.replicate n 0#u8) (replicate_length_le_max n h)

theorem zeros_length (n : Nat) (h : n < 2 ^ 32) : (zeros n h).val.length = n := by
  simp [zeros, Slice.from_val]

/-- A number below 2^64 as a `u64`. -/
def u64Of (n : Nat) : U64 := ⟨BitVec.ofNat _ n⟩

theorem u64Of_val (n : Nat) (h : n < 2 ^ 64) : (u64Of n).val = n := by
  show (BitVec.ofNat 64 n).toNat = n
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- The translated functions as the spec's `StreamImplementation`, for the
generator value `g`. -/
@[reducible] def streamImplementation (inst : entropy.Generator G) (g : G) :
    EntropySpec.StreamImplementation where
  Machine := entropy.Stream G
  view := view
  new seed :=
    match toOption (entropy.Stream.with_generator inst g (seedArray seed)) with
    | some m => m
    | none =>
      { generator := g, seed := seedArray seed, counter := 0#u64,
        block := Array.repeat 64#usize 0#u8, used := 0#usize }
  clone m :=
    match toOption (entropy.Stream.Insts.CoreCloneClone.clone inst m) with
    | some m' => m'
    | none => m
  fill m n :=
    if h : n < 2 ^ 32 then
      (toOption (entropy.Stream.fill inst m (zeros n h))).map fun r => (r.2.val, r.1)
    else none
  randomU32 m := (toOption (entropy.Stream.random_u32 inst m)).map fun r => (r.1.val, r.2)
  randomU64 m := (toOption (entropy.Stream.random_u64 inst m)).map fun r => (r.1.val, r.2)
  randomF64Bits m := (toOption (entropy.Stream.random_f64_bits inst m)).map fun r => (r.1.val, r.2)
  randomBelow m bound :=
    if bound < 2 ^ 64 then
      (toOption (entropy.Stream.random_below inst m (u64Of bound))).map fun r => (r.1.val, r.2)
    else none
  fork m := toOption (entropy.Stream.fork inst m)
  eq m n :=
    match toOption (entropy.Stream.Insts.CoreCmpPartialEqStream.eq inst m n) with
    | some b => b
    | none => false

/-- A call that advances returns only states that keep `Inv`. -/
theorem Advances.inv {α : Type} {gen : Generator} {g : G} {r : Result (α × entropy.Stream G)}
    {m : entropy.Stream G} {n : Nat} {P : α → Prop} (h : Advances gen g r m n P) {a : α}
    {m' : entropy.Stream G} (hr : r = Result.ok (a, m')) : Inv gen g m' := by
  by_cases hf : (view m).pos + n ≤ keystreamLength
  · rw [Advances.iff_of_le hf] at h
    obtain ⟨a0, m0, h0, -, hi, -⟩ := h
    rw [hr] at h0
    simp only [Result.ok.injEq, Prod.mk.injEq] at h0
    rw [h0.2]; exact hi
  · rw [Advances.iff_of_not_le hf] at h
    exact absurd hr (h _)

/-- An advancing call, read as the spec reads it. -/
theorem consumes_of_advances {α : Type} {gen : Generator} {g : G} {r : Result (α × entropy.Stream G)}
    {m : entropy.Stream G} {n : Nat} (f : α → Nat) (v : Nat)
    (h : Advances gen g r m n (fun a => f a = v)) :
    EntropySpec.Consumes view ((toOption r).map fun x => (f x.1, x.2)) (view m) n v := by
  unfold EntropySpec.Consumes
  by_cases hf : (view m).pos + n ≤ keystreamLength
  · rw [Advances.iff_of_le hf] at h
    obtain ⟨a, m', hr, hp, -, hv⟩ := h
    simp only [hf, ↓reduceIte]
    exact ⟨m', by rw [hr, toOption_ok]; simp [hp], hv⟩
  · rw [Advances.iff_of_not_le hf] at h
    simp only [hf, ↓reduceIte]
    rw [toOption_eq_none h]
    rfl

theorem random_below_inv (inst : entropy.Generator G) (gen : Generator) (g : G) (hc : Computes inst gen g)
    (m : entropy.Stream G) (hm : Inv gen g m) (bound : U64) {r : U64} {m' : entropy.Stream G}
    (h : entropy.Stream.random_below inst m bound = ok (r, m')) : Inv gen g m' := by
  have hs := random_below_spec inst gen g hc m hm bound
  split at hs
  · split_ifs at hs
    · obtain ⟨r0, m0, h0, -, hi, -⟩ := hs
      rw [h] at h0
      simp only [Result.ok.injEq, Prod.mk.injEq] at h0
      rw [h0.2]; exact hi
    · exact absurd h (hs _)
  · exact absurd h (hs _)

/-- Every state reachable through the API keeps `Inv`. -/
theorem reachable_inv (inst : entropy.Generator G) (gen : Generator) (g : G) (hc : Computes inst gen g)
    (m : (streamImplementation inst g).Machine) (h : (streamImplementation inst g).Reachable m) :
    Inv gen g m := by
  induction h with
  | new seed =>
    obtain ⟨m0, h0, hi, -⟩ := with_generator_spec inst gen g hc (seedArray seed)
    show Inv gen g (match toOption (entropy.Stream.with_generator inst g (seedArray seed)) with
      | some m => m | none => _)
    rw [h0, toOption_ok]
    exact hi
  | @clone m _ ih =>
    have hcl : (streamImplementation inst g).clone m = m := by
      simp [streamImplementation, clone_spec, toOption_ok]
    rw [hcl]
    exact ih
  | @fill m m' n b _ hf ih =>
    simp only [streamImplementation] at hf
    split_ifs at hf with hn
    obtain ⟨⟨m1, out⟩, ho, he⟩ := Option.map_eq_some_iff.mp hf
    simp only [Prod.mk.injEq] at he
    have hspec := fill_spec inst gen g hc m ih (zeros n hn)
    split_ifs at hspec with hfit
    · obtain ⟨m0, out0, h0, hi, -⟩ := hspec
      rw [eq_ok_of_toOption ho] at h0
      simp only [Result.ok.injEq, Prod.mk.injEq] at h0
      rw [← he.2, h0.1]; exact hi
    · exact absurd (eq_ok_of_toOption ho) (hspec _)
  | @randomU32 m m' v _ hf ih =>
    obtain ⟨⟨x, m1⟩, ho, he⟩ := Option.map_eq_some_iff.mp hf
    simp only [Prod.mk.injEq] at he
    rw [← he.2]
    exact (random_u32_spec inst gen g hc m ih).inv (eq_ok_of_toOption ho)
  | @randomU64 m m' v _ hf ih =>
    obtain ⟨⟨x, m1⟩, ho, he⟩ := Option.map_eq_some_iff.mp hf
    simp only [Prod.mk.injEq] at he
    rw [← he.2]
    exact (random_u64_spec inst gen g hc m ih).inv (eq_ok_of_toOption ho)
  | @randomF64Bits m m' v _ hf ih =>
    obtain ⟨⟨x, m1⟩, ho, he⟩ := Option.map_eq_some_iff.mp hf
    simp only [Prod.mk.injEq] at he
    rw [← he.2]
    exact (random_f64_bits_spec inst gen g hc m ih).inv (eq_ok_of_toOption ho)
  | @randomBelow m m' bound v _ hf ih =>
    simp only [streamImplementation] at hf
    split_ifs at hf with hb
    obtain ⟨⟨x, m1⟩, ho, he⟩ := Option.map_eq_some_iff.mp hf
    simp only [Prod.mk.injEq] at he
    rw [← he.2]
    exact random_below_inv inst gen g hc m ih _ (eq_ok_of_toOption ho)
  | @forkChild m c m' _ hf ih =>
    have hspec := fork_spec inst gen g hc m ih
    split_ifs at hspec with hfit
    · obtain ⟨c0, m0, h0, hc0, -, -⟩ := hspec
      rw [eq_ok_of_toOption hf] at h0
      simp only [Result.ok.injEq, Prod.mk.injEq] at h0
      rw [h0.1]; exact hc0
    · exact absurd (eq_ok_of_toOption hf) (hspec _)
  | @forkParent m c m' _ hf ih =>
    have hspec := fork_spec inst gen g hc m ih
    split_ifs at hspec with hfit
    · obtain ⟨c0, m0, h0, -, hm0, -⟩ := hspec
      rw [eq_ok_of_toOption hf] at h0
      simp only [Result.ok.injEq, Prod.mk.injEq] at h0
      rw [h0.2]; exact hm0
    · exact absurd (eq_ok_of_toOption hf) (hspec _)

/-- The final theorem: for every generator instance that computes the spec
generator `gen`, and every generator value, the translated stream meets
every obligation of `StreamObligations`. -/
theorem stream_obligations (inst : entropy.Generator G) (gen : Generator)
    (g : G) (hc : Computes inst gen g) :
    EntropySpec.StreamObligations gen (streamImplementation inst g) where
  new_view seed := by
    obtain ⟨m0, h0, -, hv⟩ := with_generator_spec inst gen g hc (seedArray seed)
    show view (match toOption (entropy.Stream.with_generator inst g (seedArray seed)) with
      | some m => m | none => _) = _
    rw [h0, toOption_ok]
    simp only [hv, seedOf_seedArray]
  clone_view m _ := by
    show view (match toOption (entropy.Stream.Insts.CoreCloneClone.clone inst m) with
      | some m' => m' | none => m) = view m
    rw [clone_spec, toOption_ok]
  fill_spec n hn m hr := by
    have hm := reachable_inv inst gen g hc m hr
    have hspec := fill_spec inst gen g hc m hm (zeros n hn)
    have hlen := zeros_length n hn
    rw [hlen] at hspec
    show EntropySpec.Consumes view (if h : n < 2 ^ 32 then
      (toOption (entropy.Stream.fill inst m (zeros n h))).map fun r => (r.2.val, r.1)
      else none) (view m) n _
    simp only [hn, ↓reduceDIte]
    unfold EntropySpec.Consumes
    split_ifs at hspec ⊢ with hfit
    · obtain ⟨m', out', h0, -, hv, ho⟩ := hspec
      exact ⟨m', by rw [h0, toOption_ok]; simp [ho, EntropySpec.fill], hv⟩
    · rw [toOption_eq_none hspec]; rfl
  randomU32_spec m hr := by
    have hm := reachable_inv inst gen g hc m hr
    exact consumes_of_advances (fun a : U32 => a.val) _
      ((random_u32_spec inst gen g hc m hm).mono (fun a ha => by
        simp only [ha, EntropySpec.randomU32, EntropySpec.fill]))
  randomU64_spec m hr := by
    have hm := reachable_inv inst gen g hc m hr
    exact consumes_of_advances (fun a : U64 => a.val) _
      ((random_u64_spec inst gen g hc m hm).mono (fun a ha => by
        simp only [ha, EntropySpec.randomU64, EntropySpec.fill]))
  randomF64Bits_spec m hr := by
    have hm := reachable_inv inst gen g hc m hr
    exact consumes_of_advances (fun a : U64 => a.val) _ (random_f64_bits_spec inst gen g hc m hm)
  randomBelow_spec bound hb m hr := by
    have hm := reachable_inv inst gen g hc m hr
    have hs := random_below_spec inst gen g hc m hm (u64Of bound)
    rw [u64Of_val bound hb] at hs
    show (match EntropySpec.randomBelow gen (view m) bound with
      | some (v, s') => if s'.pos ≤ keystreamLength then
          ∃ m', (if bound < 2 ^ 64 then (toOption (entropy.Stream.random_below inst m
            (u64Of bound))).map fun r => (r.1.val, r.2) else none) = some (v, m') ∧ view m' = s'
          else (if bound < 2 ^ 64 then (toOption (entropy.Stream.random_below inst m
            (u64Of bound))).map fun r => (r.1.val, r.2) else none) = none
      | none => (if bound < 2 ^ 64 then (toOption (entropy.Stream.random_below inst m
            (u64Of bound))).map fun r => (r.1.val, r.2) else none) = none)
    simp only [hb, ↓reduceIte]
    split at hs
    · rename_i v s' _
      split_ifs at hs ⊢
      · obtain ⟨r, m', h0, hrv, -, hv⟩ := hs
        exact ⟨m', by rw [h0, toOption_ok]; simp [hrv], hv⟩
      · rw [toOption_eq_none hs]; rfl
    · rw [toOption_eq_none hs]; rfl
  fork_spec m hr := by
    have hm := reachable_inv inst gen g hc m hr
    have hspec := fork_spec inst gen g hc m hm
    show if (view m).pos + 32 ≤ keystreamLength then
      ∃ c m', toOption (entropy.Stream.fork inst m) = some (c, m') ∧ view c = _ ∧ view m' = _
      else toOption (entropy.Stream.fork inst m) = none
    split_ifs at hspec ⊢
    · obtain ⟨c, m', h0, -, -, hc', hm'⟩ := hspec
      exact ⟨c, m', by rw [h0, toOption_ok], hc', hm'⟩
    · exact toOption_eq_none hspec
  eq_sound m n hrm hrn he := by
    have hgm := (reachable_inv inst gen g hc m hrm).2.2
    have hgn := (reachable_inv inst gen g hc n hrn).2.2
    obtain ⟨r, hr, hrv⟩ := eq_spec inst m n true (by rw [hgm, hgn]; exact hc.2)
    have he' : (match toOption (entropy.Stream.Insts.CoreCmpPartialEqStream.eq inst m n) with
      | some b => b | none => false) = true := he
    rw [hr, toOption_ok] at he'
    have hv : view m = view n := (hrv.mp he').2
    intro k
    show gen.byteAt (view m).seed ((view m).pos + k) = gen.byteAt (view n).seed ((view n).pos + k)
    rw [hv]
  eq_complete m n hrm hrn hv := by
    have hgm := (reachable_inv inst gen g hc m hrm).2.2
    have hgn := (reachable_inv inst gen g hc n hrn).2.2
    obtain ⟨r, hr, hrv⟩ := eq_spec inst m n true (by rw [hgm, hgn]; exact hc.2)
    show (match toOption (entropy.Stream.Insts.CoreCmpPartialEqStream.eq inst m n) with
      | some b => b | none => false) = true
    rw [hr, toOption_ok]
    exact hrv.mpr ⟨rfl, hv⟩

/-- ChaCha20 computes the spec's default generator: its block is
`Generator.chacha20`'s for every seed and counter, and `()` equals itself. -/
theorem chacha20_computes :
    Computes entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator Generator.chacha20 () := by
  refine ⟨fun a c => ?_, rfl⟩
  obtain ⟨b, hb, hbv⟩ := chacha20_block_spec a c
  exact ⟨b, hb, hbv⟩

/-- `ChaCha20`'s derived traits: a unit value, equal to itself. -/
theorem chacha20_clone_spec (x : entropy.ChaCha20) :
    entropy.ChaCha20.Insts.CoreCloneClone.clone x = ok x := rfl

theorem chacha20_default_spec : entropy.ChaCha20.Insts.CoreDefaultDefault.default = ok () := rfl

theorem chacha20_eq_spec (x y : entropy.ChaCha20) :
    entropy.ChaCha20.Insts.CoreCmpPartialEqChaCha20.eq x y = ok true := rfl

theorem chacha20_assert_fields_are_eq_spec (x : entropy.ChaCha20) :
    entropy.ChaCha20.Insts.CoreCmpEq.assert_fields_are_eq x = ok () := rfl

/-- The translated stream engines use, with `Stream::new` as its
constructor, as the spec's implementation. -/
def chacha20StreamImplementation : EntropySpec.StreamImplementation :=
  { streamImplementation entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator () with
    new := fun seed =>
      match toOption (entropy.StreamChaCha20.new (seedArray seed)) with
      | some m => m
      | none =>
        { generator := (), seed := seedArray seed, counter := 0#u64,
          block := Array.repeat 64#usize 0#u8, used := 0#usize } }

/-- The final theorem for the stream engines use: `Stream::new` and every
draw meet every obligation of `StreamObligations` for the spec's default
generator, with no hypothesis. -/
theorem chacha20_stream_obligations :
    EntropySpec.StreamObligations Generator.chacha20 chacha20StreamImplementation := by
  have h : chacha20StreamImplementation =
      streamImplementation entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator () := by
    simp only [chacha20StreamImplementation, streamImplementation, new_spec]
    congr 1
    funext seed
    cases toOption (entropy.Stream.with_generator entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator ()
      (seedArray seed)) <;> rfl
  rw [h]
  exact stream_obligations entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator Generator.chacha20 ()
    chacha20_computes

#print axioms stream_obligations
#print axioms chacha20_stream_obligations
#print axioms can_draw_spec

end EntropyProofs
