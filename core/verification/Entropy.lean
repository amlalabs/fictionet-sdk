import FictionetCore
import EntropySpec
import Table
import EntropyFacts

/-! # The random stream

Theorems about the Aeneas translation of `core/src/entropy.rs`, one per
translated function of `Stream`, for every input and for every generator the
stream is given. A generator instance `inst` computes the spec generator
`gen` when its block function returns `gen`'s block for every seed and
counter (`Computes`); the stream's proofs use nothing else about it.

A state stands for the spec stream `view m`: its seed, at position
`64 * counter + used`. It keeps `Inv`: at most 64 bytes of the block are
used, and the block is the generator's block for the counter.

The final theorem, `stream_obligations`, is the spec's `StreamObligations`
for the translated functions (`streamImplementation`).
-/

open Aeneas Aeneas.Std Result
open fictionet_core
open TableProofs (ok_of_spec)
open EntropyFacts

namespace EntropyProofs

open EntropySpec (Generator Seed keystreamLength)

variable {G : Type}

/-- A 32-byte array as a spec seed. -/
def seedOf (a : Array U8 32#usize) : Seed := ⟨a.val, by simp⟩

/-- The generator instance computes the spec generator `gen`: its block for
every seed and counter is `gen`'s block. -/
def Computes (inst : entropy.Generator G) (gen : Generator) : Prop :=
  ∀ g a c, ∃ b, inst.block g a c = ok b ∧ b.val = gen.block (seedOf a) c.val

/-- The spec stream a state stands for. -/
def view (m : entropy.Stream G) : EntropySpec.Stream :=
  ⟨seedOf m.seed, 64 * m.counter.val + m.used.val⟩

/-- The state's block is the generator's block for its counter, and at most
64 of its bytes are used. -/
def Inv (gen : Generator) (m : entropy.Stream G) : Prop :=
  m.used.val ≤ 64 ∧ m.block.val = gen.block (seedOf m.seed) m.counter.val

theorem counter_lt (m : entropy.Stream G) : m.counter.val < 2 ^ 64 := by scalar_tac

/-- Every position a state stands for is inside the keystream. -/
theorem view_pos_le (gen : Generator) (m : entropy.Stream G) (h : Inv gen m) :
    (view m).pos ≤ keystreamLength := by
  have := counter_lt m
  have := h.1
  simp only [view, keystreamLength]
  omega

/-- A call on state `m` that draws `n` bytes and gives a value meeting `P`:
when the bytes fit in the keystream, it returns such a value and a state that
keeps `Inv` and stands for `view m` advanced by `n`; when they do not, it does
not return. -/
def Advances {α : Type} (gen : Generator) (r : Result (α × entropy.Stream G))
    (m : entropy.Stream G) (n : Nat) (P : α → Prop) : Prop :=
  if (view m).pos + n ≤ keystreamLength then
    ∃ a m', r = ok (a, m') ∧ P a ∧ Inv gen m' ∧ view m' = (view m).skip n
  else ∀ x, r ≠ ok x

theorem Advances.iff_of_le {α : Type} {gen : Generator} {r : Result (α × entropy.Stream G)}
    {m : entropy.Stream G} {n : Nat} {P : α → Prop} (h : (view m).pos + n ≤ keystreamLength) :
    Advances gen r m n P ↔
      ∃ a m', r = ok (a, m') ∧ P a ∧ Inv gen m' ∧ view m' = (view m).skip n := by
  simp only [Advances, h, ↓reduceIte]

theorem Advances.iff_of_not_le {α : Type} {gen : Generator} {r : Result (α × entropy.Stream G)}
    {m : entropy.Stream G} {n : Nat} {P : α → Prop} (h : ¬ (view m).pos + n ≤ keystreamLength) :
    Advances gen r m n P ↔ ∀ x, r ≠ ok x := by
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
theorem Advances.bind {α β : Type} {gen : Generator} {r : Result (α × entropy.Stream G)}
    {f : α × entropy.Stream G → Result (β × entropy.Stream G)} {m : entropy.Stream G}
    {n₁ n₂ : Nat} {P : α → Prop} {Q : β → Prop}
    (hr : Advances gen r m n₁ P)
    (hf : ∀ a m', P a → Inv gen m' → view m' = (view m).skip n₁ →
      Advances gen (f (a, m')) m' n₂ Q) :
    Advances gen (r >>= f) m (n₁ + n₂) Q := by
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
theorem Advances.zero {α : Type} {gen : Generator} {m : entropy.Stream G} {a : α} {P : α → Prop}
    (hm : Inv gen m) (ha : P a) : Advances gen (ok (a, m)) m 0 P := by
  rw [Advances.iff_of_le (show (view m).pos + 0 ≤ keystreamLength by
    have := view_pos_le gen m hm; omega)]
  exact ⟨a, m, rfl, ha, hm, by simp [EntropySpec.Stream.skip]⟩

theorem Advances.mono {α : Type} {gen : Generator} {r : Result (α × entropy.Stream G)}
    {m : entropy.Stream G} {n : Nat} {P Q : α → Prop} (h : Advances gen r m n P)
    (hpq : ∀ a, P a → Q a) : Advances gen r m n Q := by
  unfold Advances at h ⊢
  split_ifs at h ⊢ with hn
  · obtain ⟨a, m', hr, hp, hi, hv⟩ := h
    exact ⟨a, m', hr, hpq a hp, hi, hv⟩
  · exact h

/-! ## One theorem per translated function -/

theorem with_generator_spec (inst : entropy.Generator G) (gen : Generator)
    (hc : Computes inst gen) (g : G) (a : Array U8 32#usize) :
    ∃ m, entropy.Stream.with_generator inst g a = ok m ∧ Inv gen m ∧
      view m = EntropySpec.Stream.new (seedOf a) := by
  obtain ⟨b, hb, hbv⟩ := hc g a 0#u64
  refine ⟨{ generator := g, seed := a, counter := 0#u64, block := b, used := 0#usize },
    by simp [entropy.Stream.with_generator, hb], ⟨by simp, by simpa using hbv⟩, rfl⟩

/-- `Stream::new` is `with_generator` for ChaCha20. -/
theorem new_spec (a : Array U8 32#usize) :
    entropy.StreamChaCha20.new a =
      entropy.Stream.with_generator entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator () a :=
  rfl

/-- `next_byte`: the keystream byte at the position, or no return at the end
of the keystream. -/
theorem next_byte_spec (inst : entropy.Generator G) (gen : Generator) (hc : Computes inst gen)
    (m : entropy.Stream G) (hm : Inv gen m) :
    Advances gen (entropy.Stream.next_byte inst m) m 1
      (fun b => b = gen.byteAt (view m).seed (view m).pos) := by
  obtain ⟨hu, hb⟩ := hm
  have hcb := counter_lt m

  by_cases hfull : m.used.val = 64
  · have hge : m.used ≥ 64#usize := (UScalar.le_equiv _ _).mpr (by simp [hfull])
    by_cases hmax : m.counter.val + 1 < 2 ^ 64
    · have hlt : m.counter < core.num.U64.MAX := by
        rw [UScalar.lt_equiv]; simp [core.num.U64.MAX, U64.rMax]; omega
      obtain ⟨c1, hc1, hc1v⟩ := ok_of_spec (U64.add_spec (x := m.counter) (y := 1#u64)
        (by simp [U64.max, U64.numBits]; omega))
      obtain ⟨b1, hb1, hb1v⟩ := hc m.generator m.seed c1
      obtain ⟨u1, hu1, hu1v⟩ := ok_of_spec (Usize.add_spec (x := 0#usize) (y := 1#usize)
        (by scalar_tac))
      have hlen : (0 : Nat) < b1.val.length := by simp
      rw [Advances.iff_of_le (show (view m).pos + 1 ≤ keystreamLength by simp [view, keystreamLength, hfull]; omega)]
      refine ⟨b1.val[0], { m with counter := c1, block := b1, used := u1 }, ?_, ?_,
        ⟨by simp [hu1v], by simpa [hc1v] using hb1v⟩, ?_⟩
      · simp [entropy.Stream.next_byte, massert, hge, hlt, hc1, hb1, hu1,
          Array.index_usize]
      · simp only [Generator.byteAt, view, hfull]
        have h1 : (64 * m.counter.val + 64) / 64 = c1.val := by rw [hc1v]; simp
        have h2 : (64 * m.counter.val + 64) % 64 = 0 := by omega
        rw [h1, h2, ← hb1v]
        simp [List.getD_eq_getElem?_getD]
      · simp [view, EntropySpec.Stream.skip, hfull, hc1v, hu1v]; omega
    · have hnlt : ¬ m.counter < core.num.U64.MAX := by
        rw [UScalar.lt_equiv]; simp [core.num.U64.MAX, U64.rMax]; omega
      rw [Advances.iff_of_not_le (show ¬ (view m).pos + 1 ≤ keystreamLength by simp [view, keystreamLength, hfull]; omega)]
      intro x hx
      simp [entropy.Stream.next_byte, massert, hge, hnlt] at hx
  · have hlt64 : m.used.val < 64 := by omega
    have hng : ¬ m.used ≥ 64#usize := by
      intro h; have := (UScalar.le_equiv _ _).mp h; simp at this; omega
    have hlen : m.used.val < m.block.val.length := by simp; omega
    obtain ⟨u1, hu1, hu1v⟩ := ok_of_spec (Usize.add_spec (x := m.used) (y := 1#usize)
      (by scalar_tac))
    rw [Advances.iff_of_le (show (view m).pos + 1 ≤ keystreamLength by simp [view, keystreamLength]; omega)]
    refine ⟨m.block.val[m.used.val], { m with used := u1 }, ?_, ?_,
      ⟨by simp [hu1v]; omega, hb⟩, ?_⟩
    · simp [entropy.Stream.next_byte, massert, hng, hu1, Array.index_usize,
        List.getElem?_eq_getElem hlen]
    · simp only [Generator.byteAt, view]
      have h1 : (64 * m.counter.val + m.used.val) / 64 = m.counter.val := by omega
      have h2 : (64 * m.counter.val + m.used.val) % 64 = m.used.val := by omega
      rw [h1, h2, ← hb]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
    · simp [view, EntropySpec.Stream.skip, hu1v]; omega


/-- A bind (as the loops write it) on a call that does not return does not
return. -/
theorem bind_ne_ok' {α β : Type} {r : Result α} (hr : ∀ x, r ≠ ok x) (f : α → Result β) :
    ∀ y, Aeneas.Std.bind r f ≠ ok y :=
  bind_ne_ok hr f

/-- The loop of `fill`: from slot `i` on, every slot gets the next keystream
byte, or no return when the slots left do not fit in the keystream. -/
theorem fill_loop_spec (inst : entropy.Generator G) (gen : Generator) (hc : Computes inst gen) :
    ∀ (k : Nat) (m : entropy.Stream G) (out : Slice U8) (i : Usize),
      out.val.length - i.val = k → i.val ≤ out.val.length → Inv gen m →
      if (view m).pos + k ≤ keystreamLength then
        ∃ m' out', entropy.Stream.fill_loop inst m out i = ok (m', out') ∧ Inv gen m' ∧
          view m' = (view m).skip k ∧
          out'.val = out.val.take i.val ++ gen.window (view m).seed (view m).pos k
      else ∀ x, entropy.Stream.fill_loop inst m out i ≠ ok x := by
  intro k
  induction k with
  | zero =>
    intro m out i hk hle hm
    have hn : ¬ i < Slice.len out := by
      rw [UScalar.lt_equiv, Slice.len_val]; simp only [Slice.length]; omega
    have hfit : (view m).pos + 0 ≤ keystreamLength := by
      have := view_pos_le gen m hm; omega
    simp only [hfit, ↓reduceIte]
    refine ⟨m, out, ?_, hm, by simp [EntropySpec.Stream.skip], ?_⟩
    · unfold entropy.Stream.fill_loop
      rw [loop]
      simp [entropy.Stream.fill_loop.body, hn]
    · simp [Generator.window, show i.val = out.val.length by omega]
  | succ k ih =>
    intro m out i hk hle hm
    have hlt : i.val < out.val.length := by omega
    have hy : i < Slice.len out := by
      rw [UScalar.lt_equiv, Slice.len_val]; simpa using hlt
    have hnb := next_byte_spec inst gen hc m hm
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
      (by scalar_tac))
    have hupd : ∀ b : U8, Slice.update out i b = ok (out.set i b) := by
      intro b
      simp [Slice.update, Slice.set, Slice.setAtNat, List.getElem?_eq_getElem hlt]
    have hunf : ∀ b m1, entropy.Stream.next_byte inst m = ok (b, m1) →
        entropy.Stream.fill_loop inst m out i =
          entropy.Stream.fill_loop inst m1 (out.set i b) i1 := by
      intro b m1 hb
      conv => lhs; unfold entropy.Stream.fill_loop; rw [loop]
      simp [entropy.Stream.fill_loop.body, hy, hb, hupd, hi1]
      rfl
    by_cases hfit : (view m).pos + (k + 1) ≤ keystreamLength
    · simp only [hfit, ↓reduceIte]
      rw [Advances.iff_of_le (show (view m).pos + 1 ≤ keystreamLength by omega)] at hnb
      obtain ⟨b, m1, hb, hbv, hm1, hv1⟩ := hnb
      have hrest := ih m1 (out.set i b) i1 (by simp [hi1v]; omega) (by simp [hi1v]; omega) hm1
      rw [hv1] at hrest
      simp only [pos_skip, seed_skip, show (view m).pos + 1 + k ≤ keystreamLength by omega,
        ↓reduceIte] at hrest
      obtain ⟨m', out', hl, hm', hv', ho⟩ := hrest
      refine ⟨m', out', by rw [hunf b m1 hb, hl], hm', ?_, ?_⟩
      · rw [hv', EntropySpec.Stream.skip_skip, Nat.add_comm 1 k]
      · rw [ho, window_succ, ← hbv]
        simp only [Slice.set_val_eq, hi1v, show (1#usize).val = 1 from rfl]
        rw [List.take_add_one, List.getElem?_set_self hlt, List.take_set_of_le (Nat.le_refl _)]
        simp
    · simp only [hfit, ↓reduceIte]
      intro x hx
      by_cases h1 : (view m).pos + 1 ≤ keystreamLength
      · rw [Advances.iff_of_le h1] at hnb
        obtain ⟨b, m1, hb, hbv, hm1, hv1⟩ := hnb
        have hrest := ih m1 (out.set i b) i1 (by simp [hi1v]; omega) (by simp [hi1v]; omega)
          hm1
        rw [hv1] at hrest
        simp only [pos_skip, show ¬ (view m).pos + 1 + k ≤ keystreamLength by omega,
          ↓reduceIte] at hrest
        exact hrest x (by rw [← hunf b m1 hb]; exact hx)
      · rw [Advances.iff_of_not_le h1] at hnb
        unfold entropy.Stream.fill_loop at hx
        rw [loop] at hx
        simp only [entropy.Stream.fill_loop.body, hy, ↓reduceIte] at hx
        exact bind_ne_ok' (bind_ne_ok' hnb _) _ x hx

/-- `fill`: every byte of `out` from the keystream, the stream advanced by
its length; no return when they do not fit. -/
theorem fill_spec (inst : entropy.Generator G) (gen : Generator) (hc : Computes inst gen)
    (m : entropy.Stream G) (hm : Inv gen m) (out : Slice U8) :
    if (view m).pos + out.val.length ≤ keystreamLength then
      ∃ m' out', entropy.Stream.fill inst m out = ok (m', out') ∧ Inv gen m' ∧
        view m' = (view m).skip out.val.length ∧
        out'.val = gen.window (view m).seed (view m).pos out.val.length
    else ∀ x, entropy.Stream.fill inst m out ≠ ok x := by
  have h := fill_loop_spec inst gen hc out.val.length m out 0#usize (by simp) (by simp) hm
  simpa using h

/-- `random_u32`: four keystream bytes as a little-endian number. -/
theorem random_u32_spec (inst : entropy.Generator G) (gen : Generator) (hc : Computes inst gen)
    (m : entropy.Stream G) (hm : Inv gen m) :
    Advances gen (entropy.Stream.random_u32 inst m) m 4
      (fun v => v.val = Wire.leNat (gen.window (view m).seed (view m).pos 4)) := by
  unfold entropy.Stream.random_u32
  rw [show (4 : Nat) = 1 + (1 + (1 + (1 + 0))) from rfl]
  apply Advances.bind (next_byte_spec inst gen hc m hm)
  intro x0 m1 hx0 hm1 hv1
  simp only [uncurry_apply_pair, lift, bind_ok]
  apply Advances.bind (next_byte_spec inst gen hc m1 hm1)
  intro x1 m2 hx1 hm2 hv2
  simp only [uncurry_apply_pair]
  apply Advances.bind (next_byte_spec inst gen hc m2 hm2)
  intro x2 m3 hx2 hm3 hv3
  simp only [uncurry_apply_pair]
  apply Advances.bind (next_byte_spec inst gen hc m3 hm3)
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
theorem random_u64_spec (inst : entropy.Generator G) (gen : Generator) (hc : Computes inst gen)
    (m : entropy.Stream G) (hm : Inv gen m) :
    Advances gen (entropy.Stream.random_u64 inst m) m 8
      (fun v => v.val = Wire.leNat (gen.window (view m).seed (view m).pos 8)) := by
  unfold entropy.Stream.random_u64
  rw [show (8 : Nat) = 4 + (4 + 0) from rfl]
  apply Advances.bind (random_u32_spec inst gen hc m hm)
  intro lo m1 hlo hm1 hv1
  simp only [uncurry_apply_pair, lift, bind_ok]
  apply Advances.bind (random_u32_spec inst gen hc m1 hm1)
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
  rw [show 4 + (4 + 0) = 4 + 4 from rfl, Generator.window_add, leNat_append]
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

/-- What `random_f64` draws before `f64::from_bits`: a `random_u64` word as
the bits `unit_bits` gives. -/
def randomF64Bits (inst : entropy.Generator G) (m : entropy.Stream G) : Result (U64 × entropy.Stream G) :=
  do let (w, m') ← entropy.Stream.random_u64 inst m
     let b ← entropy.unit_bits w
     ok (b, m')

/-- The bits `random_f64` draws are the spec's `randomF64`. -/
theorem randomF64Bits_spec (inst : entropy.Generator G) (gen : Generator) (hc : Computes inst gen)
    (m : entropy.Stream G) (hm : Inv gen m) :
    Advances gen (randomF64Bits inst m) m 8
      (fun b => b.val = (EntropySpec.randomF64 gen (view m)).1) := by
  unfold randomF64Bits
  rw [show (8 : Nat) = 8 + 0 from rfl]
  apply Advances.bind (random_u64_spec inst gen hc m hm)
  intro w m' hw hm' _
  obtain ⟨b, hb, hbv⟩ := unit_bits_spec w
  simp only [uncurry_apply_pair, hb, bind_ok]
  apply Advances.zero hm'
  simp only [hbv, hw, EntropySpec.randomF64, EntropySpec.randomU64, EntropySpec.fill]

/-- `random_f64`: the bits of `randomF64Bits`, made a float by `f64::from_bits`,
the IEEE 754 bit cast. Aeneas has no model of `f64`, so `from_bits` stays an
opaque function here, and the spec's obligation is on the bits. -/
theorem random_f64_spec (F64 : Type) (inst : entropy.Generator G) (m : entropy.Stream G) :
    entropy.Stream.random_f64 (F64 := F64) inst m =
      Aeneas.Std.bind (randomF64Bits inst m)
        (uncurry fun b m' => Aeneas.Std.bind (core.f64.F64.from_bits (F64 := F64) b)
          fun f => ok (f, m')) := by
  unfold entropy.Stream.random_f64 randomF64Bits
  rw [Std.bind_assoc]
  congr 1
  funext x
  obtain ⟨w, m'⟩ := x
  simp only [uncurry_apply_pair, Std.bind_assoc, bind_ok]

/-- The rejection loop of `random_below`, when word `k` is the first word at
or above the threshold and it fits in the keystream. -/
theorem random_below_loop_found (inst : entropy.Generator G) (gen : Generator)
    (hc : Computes inst gen) (t : U64) :
    ∀ (k : Nat) (m : entropy.Stream G), Inv gen m →
      (∀ j < k, EntropySpec.wordAt gen (view m) j < t.val) →
      t.val ≤ EntropySpec.wordAt gen (view m) k →
      (view m).pos + 8 * (k + 1) ≤ keystreamLength →
      ∃ m' v, entropy.Stream.random_below_loop inst m t = ok (m', v) ∧ Inv gen m' ∧
        v.val = EntropySpec.wordAt gen (view m) k ∧ view m' = (view m).skip (8 * (k + 1)) := by
  intro k
  induction k with
  | zero =>
    intro m hm _ hacc hfit
    have hr := random_u64_spec inst gen hc m hm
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
    have hr := random_u64_spec inst gen hc m hm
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
    (hc : Computes inst gen) (t : U64) :
    ∀ (n : Nat) (m : entropy.Stream G), keystreamLength - (view m).pos = n → Inv gen m →
      (∀ j, (view m).pos + 8 * (j + 1) ≤ keystreamLength →
        EntropySpec.wordAt gen (view m) j < t.val) →
      ∀ x, entropy.Stream.random_below_loop inst m t ≠ ok x := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m hn hm hall x hx
    have hr := random_u64_spec inst gen hc m hm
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
      have hle := view_pos_le gen m1 hm1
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
theorem random_below_spec (inst : entropy.Generator G) (gen : Generator) (hc : Computes inst gen)
    (m : entropy.Stream G) (hm : Inv gen m) (bound : U64) :
    match EntropySpec.randomBelow gen (view m) bound.val with
    | some (v, s') =>
      if s'.pos ≤ keystreamLength then
        ∃ r m', entropy.Stream.random_below inst m bound = ok (r, m') ∧ r.val = v ∧
          Inv gen m' ∧ view m' = s'
      else ∀ x, entropy.Stream.random_below inst m bound ≠ ok x
    | none => ∀ x, entropy.Stream.random_below inst m bound ≠ ok x := by
  by_cases hb : bound.val = 0
  · have hz : bound = 0#u64 := UScalar.eq_of_val_eq (by simp [hb])
    have hs : EntropySpec.randomBelow gen (view m) bound.val = some (0, view m) := by
      rw [hb]; exact EntropySpec.randomBelow_zero gen (view m)
    rw [hs]
    simp only [view_pos_le gen m hm, ↓reduceIte]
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
      refine bind_ne_ok' (random_below_loop_none inst gen hc t _ m rfl hm ?_) _
      intro j _
      rw [htv']; exact hall j
    · rw [hsome]
      simp only [pos_skip]
      by_cases hfit : (view m).pos + 8 * (k + 1) ≤ keystreamLength
      · simp only [hfit, ↓reduceIte]
        obtain ⟨m', v, hl, hm', hvv, hv'⟩ := random_below_loop_found inst gen hc t k m hm
          (fun j hj => by rw [htv']; exact hbefore j hj) (by rw [htv']; exact hacc) hfit
        obtain ⟨r, hr, hrv⟩ := ok_of_spec (U64.rem_spec v (y := bound) hb)
        exact ⟨r, m', by simp [hunf, hl, hr], by rw [hrv, hvv], hm', hv'⟩
      · simp only [hfit, ↓reduceIte]
        rw [hunf]
        refine bind_ne_ok' (random_below_loop_none inst gen hc t _ m rfl hm ?_) _
        intro j hj
        by_contra hc'
        have hle : k ≤ j := by
          by_contra hkj
          have := hbefore j (by omega)
          omega
        omega

/-- `fork`: a child at position zero of the parent's next 32 bytes, and the
parent advanced by 32; no return when 32 bytes do not fit. -/
theorem fork_spec (inst : entropy.Generator G) (gen : Generator) (hc : Computes inst gen)
    (m : entropy.Stream G) (hm : Inv gen m) :
    if (view m).pos + 32 ≤ keystreamLength then
      ∃ c m', entropy.Stream.fork inst m = ok (c, m') ∧ Inv gen c ∧ Inv gen m' ∧
        view c = (EntropySpec.fork gen (view m)).1 ∧ view m' = (EntropySpec.fork gen (view m)).2
    else ∀ x, entropy.Stream.fork inst m ≠ ok x := by
  have hf := fill_spec inst gen hc m hm (Array.to_slice (Array.repeat 32#usize 0#u8))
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
    obtain ⟨c, hcw, hcm, hcv⟩ := with_generator_spec inst gen hc m1.generator
      (Array.from_slice (Array.repeat 32#usize 0#u8) out)
    refine ⟨c, m1, by simp [hl, hcw], hcm, hm1, ?_, hv1⟩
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

/-- The loop of `==`: from byte `i` on, the seeds are compared; at the end
the positions are. -/
theorem eq_loop_spec (inst : entropy.Generator G) (m n : entropy.Stream G) :
    ∀ (k : Nat) (i : Usize), 32 - i.val = k → i.val ≤ 32 →
      (∀ j < i.val, m.seed.val[j]? = n.seed.val[j]?) →
      entropy.Stream.Insts.CoreCmpPartialEqStream.eq_loop inst m n i =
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
    simp only [entropy.Stream.Insts.CoreCmpPartialEqStream.eq_loop.body, hn, ↓reduceIte, hp,
      hq, bind_ok]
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

/-- `==`: true exactly when both states stand for the same stream: the same
seed at the same position. -/
theorem eq_spec (inst : entropy.Generator G) (m n : entropy.Stream G) :
    ∃ b, entropy.Stream.Insts.CoreCmpPartialEqStream.eq inst m n = ok b ∧
      (b = true ↔ view m = view n) := by
  have h := eq_loop_spec inst m n 32 0#usize (by simp) (by simp) (fun j hj => by simp at hj)
  refine ⟨_, h, ?_⟩
  simp only [decide_eq_true_eq, view, EntropySpec.Stream.mk.injEq]
  constructor
  · rintro ⟨hs, hp⟩
    exact ⟨EntropySpec.Seed.ext hs, hp⟩
  · rintro ⟨hs, hp⟩
    exact ⟨congrArg EntropySpec.Seed.bytes hs, hp⟩

/-- `clone`: the same state. -/
theorem clone_spec (inst : entropy.Generator G) (m : entropy.Stream G) :
    entropy.Stream.Insts.CoreCloneClone.clone inst m = ok m := rfl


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
  randomF64 m := (toOption (randomF64Bits inst m)).map fun r => (r.1.val, r.2)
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
theorem Advances.inv {α : Type} {gen : Generator} {r : Result (α × entropy.Stream G)}
    {m : entropy.Stream G} {n : Nat} {P : α → Prop} (h : Advances gen r m n P) {a : α}
    {m' : entropy.Stream G} (hr : r = Result.ok (a, m')) : Inv gen m' := by
  by_cases hf : (view m).pos + n ≤ keystreamLength
  · rw [Advances.iff_of_le hf] at h
    obtain ⟨a0, m0, h0, -, hi, -⟩ := h
    rw [hr] at h0
    simp only [Result.ok.injEq, Prod.mk.injEq] at h0
    rw [h0.2]; exact hi
  · rw [Advances.iff_of_not_le hf] at h
    exact absurd hr (h _)

/-- An advancing call, read as the spec reads it. -/
theorem consumes_of_advances {α : Type} {gen : Generator} {r : Result (α × entropy.Stream G)}
    {m : entropy.Stream G} {n : Nat} (f : α → Nat) (v : Nat)
    (h : Advances gen r m n (fun a => f a = v)) :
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

theorem random_below_inv (inst : entropy.Generator G) (gen : Generator) (hc : Computes inst gen)
    (m : entropy.Stream G) (hm : Inv gen m) (bound : U64) {r : U64} {m' : entropy.Stream G}
    (h : entropy.Stream.random_below inst m bound = ok (r, m')) : Inv gen m' := by
  have hs := random_below_spec inst gen hc m hm bound
  split at hs
  · split_ifs at hs
    · obtain ⟨r0, m0, h0, -, hi, -⟩ := hs
      rw [h] at h0
      simp only [Result.ok.injEq, Prod.mk.injEq] at h0
      rw [h0.2]; exact hi
    · exact absurd h (hs _)
  · exact absurd h (hs _)

/-- Every state reachable through the API keeps `Inv`. -/
theorem reachable_inv (inst : entropy.Generator G) (gen : Generator) (hc : Computes inst gen)
    (g : G) (m : (streamImplementation inst g).Machine) (h : (streamImplementation inst g).Reachable m) :
    Inv gen m := by
  induction h with
  | new seed =>
    obtain ⟨m0, h0, hi, -⟩ := with_generator_spec inst gen hc g (seedArray seed)
    show Inv gen (match toOption (entropy.Stream.with_generator inst g (seedArray seed)) with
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
    have hspec := fill_spec inst gen hc m ih (zeros n hn)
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
    exact (random_u32_spec inst gen hc m ih).inv (eq_ok_of_toOption ho)
  | @randomU64 m m' v _ hf ih =>
    obtain ⟨⟨x, m1⟩, ho, he⟩ := Option.map_eq_some_iff.mp hf
    simp only [Prod.mk.injEq] at he
    rw [← he.2]
    exact (random_u64_spec inst gen hc m ih).inv (eq_ok_of_toOption ho)
  | @randomF64 m m' v _ hf ih =>
    obtain ⟨⟨x, m1⟩, ho, he⟩ := Option.map_eq_some_iff.mp hf
    simp only [Prod.mk.injEq] at he
    rw [← he.2]
    exact (randomF64Bits_spec inst gen hc m ih).inv (eq_ok_of_toOption ho)
  | @randomBelow m m' bound v _ hf ih =>
    simp only [streamImplementation] at hf
    split_ifs at hf with hb
    obtain ⟨⟨x, m1⟩, ho, he⟩ := Option.map_eq_some_iff.mp hf
    simp only [Prod.mk.injEq] at he
    rw [← he.2]
    exact random_below_inv inst gen hc m ih _ (eq_ok_of_toOption ho)
  | @forkChild m c m' _ hf ih =>
    have hspec := fork_spec inst gen hc m ih
    split_ifs at hspec with hfit
    · obtain ⟨c0, m0, h0, hc0, -, -⟩ := hspec
      rw [eq_ok_of_toOption hf] at h0
      simp only [Result.ok.injEq, Prod.mk.injEq] at h0
      rw [h0.1]; exact hc0
    · exact absurd (eq_ok_of_toOption hf) (hspec _)
  | @forkParent m c m' _ hf ih =>
    have hspec := fork_spec inst gen hc m ih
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
    (hc : Computes inst gen) (g : G) :
    EntropySpec.StreamObligations gen (streamImplementation inst g) where
  new_view seed := by
    obtain ⟨m0, h0, -, hv⟩ := with_generator_spec inst gen hc g (seedArray seed)
    show view (match toOption (entropy.Stream.with_generator inst g (seedArray seed)) with
      | some m => m | none => _) = _
    rw [h0, toOption_ok]
    simp only [hv, seedOf_seedArray]
  clone_view m _ := by
    show view (match toOption (entropy.Stream.Insts.CoreCloneClone.clone inst m) with
      | some m' => m' | none => m) = view m
    rw [clone_spec, toOption_ok]
  fill_spec n hn m hr := by
    have hm := reachable_inv inst gen hc g m hr
    have hspec := fill_spec inst gen hc m hm (zeros n hn)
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
    have hm := reachable_inv inst gen hc g m hr
    exact consumes_of_advances (fun a : U32 => a.val) _
      ((random_u32_spec inst gen hc m hm).mono (fun a ha => by
        simp only [ha, EntropySpec.randomU32, EntropySpec.fill]))
  randomU64_spec m hr := by
    have hm := reachable_inv inst gen hc g m hr
    exact consumes_of_advances (fun a : U64 => a.val) _
      ((random_u64_spec inst gen hc m hm).mono (fun a ha => by
        simp only [ha, EntropySpec.randomU64, EntropySpec.fill]))
  randomF64_spec m hr := by
    have hm := reachable_inv inst gen hc g m hr
    exact consumes_of_advances (fun a : U64 => a.val) _ (randomF64Bits_spec inst gen hc m hm)
  randomBelow_spec bound hb m hr := by
    have hm := reachable_inv inst gen hc g m hr
    have hs := random_below_spec inst gen hc m hm (u64Of bound)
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
    have hm := reachable_inv inst gen hc g m hr
    have hspec := fork_spec inst gen hc m hm
    show if (view m).pos + 32 ≤ keystreamLength then
      ∃ c m', toOption (entropy.Stream.fork inst m) = some (c, m') ∧ view c = _ ∧ view m' = _
      else toOption (entropy.Stream.fork inst m) = none
    split_ifs at hspec ⊢
    · obtain ⟨c, m', h0, -, -, hc', hm'⟩ := hspec
      exact ⟨c, m', by rw [h0, toOption_ok], hc', hm'⟩
    · exact toOption_eq_none hspec
  eq_sound m n _ _ he := by
    obtain ⟨b, hb, hbv⟩ := eq_spec inst m n
    have : b = true := by
      have he' : (match toOption (entropy.Stream.Insts.CoreCmpPartialEqStream.eq inst m n) with
        | some b => b | none => false) = true := he
      rw [hb, toOption_ok] at he'
      exact he'
    have hv := hbv.mp this
    intro k
    show gen.byteAt (view m).seed ((view m).pos + k) = gen.byteAt (view n).seed ((view n).pos + k)
    rw [hv]
  eq_complete m n _ _ hv := by
    obtain ⟨b, hb, hbv⟩ := eq_spec inst m n
    show (match toOption (entropy.Stream.Insts.CoreCmpPartialEqStream.eq inst m n) with
      | some b => b | none => false) = true
    rw [hb, toOption_ok]
    exact hbv.mpr hv

#print axioms stream_obligations

end EntropyProofs
