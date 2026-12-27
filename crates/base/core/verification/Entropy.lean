module

public import Entropy.ChaCha20
import all FictionetCore.Groups.entropy_ChaCha20
import all FictionetCore.Groups.entropy_ChaCha20_Insts_CoreCmpEq_assert_fields_are_eq
import all FictionetCore.Groups.entropy_ChaCha20_Insts_CoreCmpPartialEqChaCha20_eq
import all FictionetCore.Groups.entropy_ChaCha20_Insts_CoreDefaultDefault_default
import all FictionetCore.Groups.entropy_StreamChaCha20_new
import all FictionetCore.Groups.entropy_Stream_Insts_CoreCloneClone_clone

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_core
open TableProofs (ok_of_spec)
open EntropyFacts

namespace EntropyProofs

open EntropySpec (Generator Seed keystreamLength)
variable {G : Type}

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
    cases hrb : EntropySpec.randomBelow gen (view m) bound with
    | some p =>
      rcases p with ⟨v, s'⟩
      simp only [hrb] at hs ⊢
      split_ifs at hs ⊢
      · obtain ⟨r, m', h0, hrv, -, hv⟩ := hs
        exact ⟨m', by rw [h0, toOption_ok]; simp [hrv], hv⟩
      · rw [toOption_eq_none hs]; rfl
    | none =>
      simp only [hrb] at hs ⊢
      rw [toOption_eq_none hs]; rfl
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
    entropy.ChaCha20.Insts.CoreCloneClone.clone x = ok x := by rfl

theorem chacha20_default_spec : entropy.ChaCha20.Insts.CoreDefaultDefault.default = ok () := by rfl

theorem chacha20_eq_spec (x y : entropy.ChaCha20) :
    entropy.ChaCha20.Insts.CoreCmpPartialEqChaCha20.eq x y = ok true := by rfl

theorem chacha20_assert_fields_are_eq_spec (x : entropy.ChaCha20) :
    entropy.ChaCha20.Insts.CoreCmpEq.assert_fields_are_eq x = ok () := by rfl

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
