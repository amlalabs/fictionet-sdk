import FictionetProtoPrefixInt

open Aeneas Aeneas.Std Result
open fictionet_proto_prefix_int fictionet_proto_prefix_int.prefix_int

namespace PrefixInt

private theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop}
    (h : m ⦃ P ⦄) : ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

/-- RFC 7541 section 5.1: the prefix mask has one through eight low bits. -/
def IsMask (m : U8) : Prop :=
  ∃ k, 1 ≤ k ∧ k ≤ 8 ∧ m.val = 2 ^ k - 1

theorem mask_spec (p : U8) : ∃ m, mask p = ok m ∧ IsMask m := by
  apply ok_of_spec
  unfold mask IsMask
  split
  · exact (WP.spec_ok _).mpr ⟨1, by omega, by omega, by simp⟩
  · exact (WP.spec_ok _).mpr ⟨1, by omega, by omega, by simp⟩
  · split
    · split
      · step as ⟨i, hval, hbv⟩
        have hp : p.val = 2 ∨ p.val = 3 ∨ p.val = 4 ∨ p.val = 5 ∨
            p.val = 6 ∨ p.val = 7 := by scalar_tac
        have hsub := core.num.U8.wrapping_sub_val_eq i 1#u8
        refine ⟨p.val, by omega, by omega, ?_⟩
        rw [hsub, hval]
        rcases hp with hp | hp | hp | hp | hp | hp <;>
          simp [hp, U8.size, U8.numBits]
      · exact (WP.spec_ok _).mpr ⟨8, by omega, by omega, by simp⟩
    · exact (WP.spec_ok _).mpr ⟨8, by omega, by omega, by simp⟩

private def remaining (s : Integer) : Nat :=
  match s.shift with
  | none => 12
  | some k => if k.val > 63 then 1 else 11 - k.val / 7

private theorem sat_add_seven (k : U8) (hk : k.val ≤ 63) :
    (core.num.U8.saturating_add k 7#u8).val = k.val + 7 := by
  simp only [core.num.U8.saturating_add, UScalar.saturating_add, UScalar.val,
    BitVec.toNat_ofNat]
  have hm : UScalar.max .U8 = 255 := by simp [U8.max, U8.numBits]
  rw [hm]
  change min 255 (k.val + 7) % 256 = k.val + 7
  omega

private theorem take_spec (s : Integer) (byte : U8) :
    Integer.take s byte ⦃ fun x =>
      match x.1 with
      | .Ok none => x.2.given = s.given ∧ remaining x.2 < remaining s
      | .Ok (some _) => x.2.given = true
      | .Err _ => True ⦄ := by
  unfold Integer.take
  split
  · obtain ⟨m, hm, _⟩ := mask_spec s.prefix
    simp only [hm, bind_ok, lift]
    split
    · simp
    · simp_all [remaining]
  · rename_i shift hshift
    split
    · simp
    · have hs : shift.val < 64 := by scalar_tac
      simp only [lift, bind_ok]
      step as ⟨placed, _, _⟩
      step as ⟨back, _, _⟩
      split
      · simp
      · split
        · simp
        · split
          · simp_all
          · simp only [WP.spec_ok, remaining, hshift]
            have hk : shift.val ≤ 63 := by scalar_tac
            rw [sat_add_seven shift hk]
            constructor
            · trivial
            · split_ifs <;> omega

/-- Every integer byte transition returns without a Rust panic, in every state. -/
theorem take_total (s : Integer) (byte : U8) :
    ∃ r s1, Integer.take s byte = ok (r, s1) := by
  obtain ⟨⟨r, s1⟩, hr, _⟩ := ok_of_spec (take_spec s byte)
  exact ⟨r, s1, hr⟩

/-- RFC 7541 section 5.1: a shift beyond the representation is an overflow error. -/
theorem excessive_shift (s : Integer) (byte shift : U8)
    (hshift : s.shift = some shift) (hlarge : 63 < shift.val) :
    Integer.take s byte = ok (.Err .Overflow, s) := by
  have h : shift > 63#u8 := by scalar_tac
  simp [Integer.take, hshift, h]

/-- RFC 7541 section 5.1: ending during continuation digits is truncated. -/
theorem truncated (s : Integer) (h : s.given = false) (k : U8)
    (hk : s.shift = some k) :
    Integer.Insts.Fictionet_codecParseParseU64Error.end s = ok (.Err .Cut, s) := by
  simp [Integer.Insts.Fictionet_codecParseParseU64Error.end, h, hk,
    core.option.Option.is_none]

/-- Reading output consumes the retained result exactly once. -/
theorem output_once (s : Integer) :
    Integer.Insts.Fictionet_coreSourceResultFedU64Error.next s =
      ok (s.out, {s with out := none}) := by
  simp [Integer.Insts.Fictionet_coreSourceResultFedU64Error.next,
    core.option.Option.take]

private def unroll {A B : Type} (body : A → Result (ControlFlow A B)) :
    Nat → A → Result B
  | 0, _ => .div
  | n + 1, x => do
    let r ← body x
    match r with
    | .done y => ok y
    | .cont x1 => unroll body n x1

private theorem unroll_ok {A B : Type} (body : A → Result (ControlFlow A B))
    (n : Nat) (x : A) (y : B) (h : unroll body n x = ok y) :
    loop body x = ok y := by
  induction n generalizing x with
  | zero => simp [unroll] at h
  | succ n ih =>
    rw [loop]
    cases hb : body x with
    | vis e k => simp [unroll, hb] at h
    | div => simp [unroll, hb] at h
    | ret r =>
      cases r with
      | done y1 => simpa [unroll, hb] using h
      | cont x1 =>
        simp only [bind_ok]
        exact ih x1 (by simpa [unroll, hb] using h)

private theorem remaining_bound (s : Integer) : 1 ≤ remaining s ∧ remaining s ≤ 12 := by
  unfold remaining
  split
  · omega
  · split_ifs <;> omega

private theorem loop_unroll_total {I : Type} (src : fictionet_core.Source I U8)
    (hsrc : ∀ i, ∃ byte i1, src.next i = ok (byte, i1))
    (fuel : Nat) (s : Integer) (i : I) (did : Bool) (hf : remaining s ≤ fuel) :
    ∃ y, unroll (fun (i, s, did) =>
      Integer.Insts.Fictionet_coreSMU8.step_loop.body src i s did)
      fuel (i, s, did) = ok y := by
  induction fuel generalizing s i did with
  | zero => have := remaining_bound s; omega
  | succ fuel ih =>
    obtain ⟨byte, i1, hi⟩ := hsrc i
    cases byte with
    | none =>
      exact ⟨(s, i1, did), by simp [unroll, Integer.Insts.Fictionet_coreSMU8.step_loop.body, hi]⟩
    | some b =>
      obtain ⟨⟨r, s1⟩, ht, hp⟩ := ok_of_spec (take_spec s b)
      cases r with
      | Err e =>
        exact ⟨({s1 with given := true, out := some (.Err e)}, i1, true),
          by simp [unroll, Integer.Insts.Fictionet_coreSMU8.step_loop.body, hi, ht]⟩
      | Ok value =>
        cases value with
        | some v =>
          exact ⟨({s1 with out := some (.Ok (.Last v))}, i1, true),
            by simp [unroll, Integer.Insts.Fictionet_coreSMU8.step_loop.body, hi, ht]⟩
        | none =>
          obtain ⟨y, hy⟩ := ih s1 i1 true (by simp only at hp; omega)
          exact ⟨y, by simpa [unroll, Integer.Insts.Fictionet_coreSMU8.step_loop.body, hi, ht] using hy⟩

/-- At most twelve loop bodies, each with one source call and one constant-size
byte transition, suffice even for an infinite source. The source must return. -/
theorem step_bounded {I : Type} (src : fictionet_core.Source I U8)
    (hsrc : ∀ i, ∃ byte i1, src.next i = ok (byte, i1))
    (s : Integer) (now : fictionet_core.Time) (i : I) :
    ∃ wake s1 i1,
      Integer.Insts.Fictionet_coreSMU8.step src s now i = ok (wake, s1, i1) ∧
      (s.given = false → ∃ y,
        unroll (fun (i, s, did) =>
          Integer.Insts.Fictionet_coreSMU8.step_loop.body src i s did)
          12 (i, s, false) = ok y) := by
  by_cases hs : s.given = true
  · exact ⟨none, s, i, by simp [Integer.Insts.Fictionet_coreSMU8.step, hs],
      by simp [hs]⟩
  · have hs : s.given = false := by simpa using hs
    obtain ⟨⟨s1, i1, did⟩, hu⟩ := loop_unroll_total src hsrc 12 s i false (remaining_bound s).2
    have hl := unroll_ok _ _ _ _ hu
    refine ⟨if did then some now else none, s1, i1, ?_, fun _ => ⟨_, hu⟩⟩
    simp [Integer.Insts.Fictionet_coreSMU8.step, hs,
      Integer.Insts.Fictionet_coreSMU8.step_loop, hl]
    split <;> rfl

private def bytes : fictionet_core.Source (List U8) U8 := {
  ready := fictionet_core.Source.ready.default U8
  skip := fictionet_core.Source.skip.default U8
  next := fun l => match l with
    | [] => ok (none, [])
    | b :: rest => ok (some b, rest)
}

private def walk : List U8 → Integer → Result (Integer × List U8)
  | [], s => ok (s, [])
  | b :: rest, s => do
    let (r, s1) ← Integer.take s b
    match r with
    | .Ok none => walk rest s1
    | .Ok (some v) => ok ({s1 with out := some (.Ok (.Last v))}, rest)
    | .Err e => ok ({s1 with given := true, out := some (.Err e)}, rest)

private theorem loop_bytes (l : List U8) (s : Integer) (did : Bool) :
    ∃ s1 rest,
      Integer.Insts.Fictionet_coreSMU8.step_loop bytes l s did =
        ok (s1, rest, if l = [] then did else true) ∧
      walk l s = ok (s1, rest) := by
  induction l generalizing s did with
  | nil =>
    refine ⟨s, [], ?_, rfl⟩
    unfold Integer.Insts.Fictionet_coreSMU8.step_loop
    rw [loop]
    simp [Integer.Insts.Fictionet_coreSMU8.step_loop.body, bytes]
  | cons b tail ih =>
    obtain ⟨r, s1, ht⟩ := take_total s b
    rcases r with (_ | v) | e
    · obtain ⟨s2, rest, hl, hw⟩ := ih s1 true
      refine ⟨s2, rest, ?_, by simp [walk, ht, hw]⟩
      unfold Integer.Insts.Fictionet_coreSMU8.step_loop at hl ⊢
      conv_lhs => rw [loop]
      simpa [Integer.Insts.Fictionet_coreSMU8.step_loop.body, bytes, ht] using hl
    · refine ⟨{s1 with out := some (.Ok (.Last v))}, tail, ?_, by simp [walk, ht]⟩
      unfold Integer.Insts.Fictionet_coreSMU8.step_loop
      rw [loop]
      simp [Integer.Insts.Fictionet_coreSMU8.step_loop.body, bytes, ht]
    · refine ⟨{s1 with given := true, out := some (.Err e)}, tail, ?_, by simp [walk, ht]⟩
      unfold Integer.Insts.Fictionet_coreSMU8.step_loop
      rw [loop]
      simp [Integer.Insts.Fictionet_coreSMU8.step_loop.body, bytes, ht]

private def feed (s : Integer) (l : List U8) : Result (Integer × List U8) := do
  let (_, s1, rest) ← Integer.Insts.Fictionet_coreSMU8.step bytes s ⟨0#u64⟩ l
  ok (s1, rest)

private theorem feed_eq (s : Integer) (l : List U8) :
    feed s l = if s.given then ok (s, l) else walk l s := by
  unfold feed Integer.Insts.Fictionet_coreSMU8.step
  split
  · simp
  · obtain ⟨s1, rest, hl, hw⟩ := loop_bytes l s false
    rw [hl, hw]
    simp only [bind_ok]
    split <;> simp

private theorem walk_total (l : List U8) (s : Integer) :
    ∃ s1 rest, walk l s = ok (s1, rest) := by
  obtain ⟨s1, rest, _, hw⟩ := loop_bytes l s false
  exact ⟨s1, rest, hw⟩

private theorem loop_refines {I : Type} (src : fictionet_core.Source I U8)
    (held : I → List U8) (valid : I → Prop)
    (law : ∀ i, valid i → match held i with
      | [] => ∃ i1, src.next i = ok (none, i1) ∧ valid i1 ∧ held i1 = []
      | b :: tail => ∃ i1, src.next i = ok (some b, i1) ∧ valid i1 ∧ held i1 = tail)
    (s : Integer) (i : I) (hi : valid i) (did : Bool) :
    ∃ s1 i1 did1, Integer.Insts.Fictionet_coreSMU8.step_loop src i s did = ok (s1, i1, did1) ∧
      valid i1 ∧ walk (held i) s = ok (s1, held i1) := by
  generalize hk : (held i).length = k
  induction k using Nat.strong_induction_on generalizing s i did with
  | _ k ih =>
    have hl := law i hi
    cases he : held i with
    | nil =>
      rw [he] at hl
      obtain ⟨i1, hn, hv, hr⟩ := hl
      refine ⟨s, i1, did, ?_, hv, by simp [hr, walk]⟩
      unfold Integer.Insts.Fictionet_coreSMU8.step_loop
      rw [loop]
      simp [Integer.Insts.Fictionet_coreSMU8.step_loop.body, hn]
    | cons b tail =>
      rw [he] at hl
      obtain ⟨i1, hn, hv, hr⟩ := hl
      obtain ⟨r, s1, ht⟩ := take_total s b
      rcases r with (_ | v) | e
      · obtain ⟨s2, i2, did2, hloop, hv2, hwalk⟩ :=
          ih (held i1).length (by rw [he, List.length_cons] at hk; rw [hr]; omega)
            s1 i1 hv true rfl
        refine ⟨s2, i2, did2, ?_, hv2, ?_⟩
        · unfold Integer.Insts.Fictionet_coreSMU8.step_loop at hloop ⊢
          conv_lhs => rw [loop]
          simpa [Integer.Insts.Fictionet_coreSMU8.step_loop.body, hn, ht] using hloop
        · simpa [he, walk, ht, hr] using hwalk
      · refine ⟨{s1 with out := some (.Ok (.Last v))}, i1, true, ?_, hv,
          by simp [walk, ht, hr]⟩
        unfold Integer.Insts.Fictionet_coreSMU8.step_loop
        rw [loop]
        simp [Integer.Insts.Fictionet_coreSMU8.step_loop.body, hn, ht]
      · refine ⟨{s1 with given := true, out := some (.Err e)}, i1, true, ?_, hv,
          by simp [walk, ht, hr]⟩
        unfold Integer.Insts.Fictionet_coreSMU8.step_loop
        rw [loop]
        simp [Integer.Insts.Fictionet_coreSMU8.step_loop.body, hn, ht]

/-- Any implementation obeying the FIFO source law gives the same result and
suffix as the list semantics used in the cut and round-trip theorems. -/
theorem source_independent {I : Type} (src : fictionet_core.Source I U8)
    (held : I → List U8) (valid : I → Prop)
    (law : ∀ i, valid i → match held i with
      | [] => ∃ i1, src.next i = ok (none, i1) ∧ valid i1 ∧ held i1 = []
      | b :: tail => ∃ i1, src.next i = ok (some b, i1) ∧ valid i1 ∧ held i1 = tail)
    (s : Integer) (now : fictionet_core.Time) (i : I) (hi : valid i) :
    ∃ wake s1 i1, Integer.Insts.Fictionet_coreSMU8.step src s now i = ok (wake, s1, i1) ∧
      valid i1 ∧ feed s (held i) = ok (s1, held i1) := by
  rw [feed_eq]
  by_cases hg : s.given = true
  · exact ⟨none, s, i, by simp [Integer.Insts.Fictionet_coreSMU8.step, hg], hi, by simp [hg]⟩
  · have hg : s.given = false := by simpa using hg
    obtain ⟨s1, i1, did, hl, hv, hw⟩ := loop_refines src held valid law s i hi false
    refine ⟨if did then some now else none, s1, i1, ?_, hv, by simp [hg, hw]⟩
    simp [Integer.Insts.Fictionet_coreSMU8.step, hg, hl]
    split <;> rfl

private theorem walk_append (first second : List U8) (s : Integer) (hs : s.given = false) :
    walk (first ++ second) s = (do
      let (s1, rest) ← walk first s
      if s1.given then ok (s1, rest ++ second) else walk second s1) := by
  induction first generalizing s with
  | nil => simp [walk, hs]
  | cons b tail ih =>
    obtain ⟨⟨r, s1⟩, ht, hp⟩ := ok_of_spec (take_spec s b)
    rcases r with (_ | v) | e
    · have hg : s1.given = false := by simpa [hs] using hp.1
      simpa [walk, ht] using ih s1 hg
    · simp only at hp
      simp [walk, ht, hp]
    · simp [walk, ht]

/-- RFC 7541 section 5.1: any cut preserves the integer, error, final state,
and unread suffix. Repeating this equality covers any number of cuts.
`feed` invokes the translated state machine on a FIFO list source. -/
theorem split_input (s : Integer) (first second : List U8) :
    feed s (first ++ second) = (do
      let (s1, rest) ← feed s first
      if s1.given then ok (s1, rest ++ second) else feed s1 second) := by
  rw [feed_eq, feed_eq]
  by_cases hs : s.given = true
  · simp [hs]
  · have hs : s.given = false := by simpa using hs
    simp only [hs, Bool.false_eq_true, ↓reduceIte]
    rw [walk_append first second s hs]
    obtain ⟨s1, rest, hw⟩ := walk_total first s
    rw [hw]
    simp only [bind_ok]
    by_cases hg : s1.given = true
    · simp [hg]
    · simp [hg, feed_eq]

private theorem u8_eq {x y : U8} (h : x.val = y.val) : x = y := by scalar_tac
private theorem u64_eq {x y : U64} (h : x.val = y.val) : x = y := by scalar_tac

private theorem low7 (b : U8) : (b &&& 127#u8).val = b.val % 128 := by
  rw [UScalar.val_and]
  exact Nat.and_two_pow_sub_one_eq_mod b.val 7

private theorem top_clear (b : U8) : b &&& 128#u8 = 0#u8 ↔ b.val < 128 := by
  have hbits : ∀ n, n < 256 → (n &&& 128 = 0 ↔ n < 128) := by decide +kernel
  have hb : b.val < 256 := by scalar_tac
  have h128 : (128#u8).val = 128 := by simp
  have h0 : (0#u8).val = 0 := by simp
  constructor
  · intro h
    have hv := congrArg UScalar.val h
    rw [UScalar.val_and, h128, h0] at hv
    exact (hbits b.val hb).mp hv
  · intro h
    apply u8_eq
    rw [UScalar.val_and, h128, h0]
    exact (hbits b.val hb).mpr h

private theorem big_byte (r : U64) :
    (UScalar.cast .U8 (r &&& 127#u64) ||| 128#u8).val = r.val % 128 + 128 := by
  have h1 : (r &&& 127#u64).val = r.val % 128 := by
    rw [UScalar.val_and]
    exact Nat.and_two_pow_sub_one_eq_mod r.val 7
  have h2 : (UScalar.cast .U8 (r &&& 127#u64)).val = r.val % 128 := by
    rw [UScalar.cast_val_eq, h1]
    simp only [UScalarTy.numBits]
    omega
  have h3 : (128#u8).val = 2 ^ 7 := by simp
  have h4 := Nat.two_pow_add_eq_or_of_lt (by omega : r.val % 128 < 2 ^ 7) 1
  rw [Nat.mul_one] at h4
  rw [UScalar.val_or, h2, h3, Nat.or_comm, ← h4]
  omega

private theorem small_byte (r : U64) (hr : r.val < 128) :
    (UScalar.cast .U8 r).val = r.val := by
  rw [UScalar.cast_val_eq]
  simp only [UScalarTy.numBits]
  omega

private theorem first_bits (flags v m : U8) (hm : IsMask m)
    (hf : flags &&& m = 0#u8) (hv : v.val ≤ m.val) :
    (flags ||| v) &&& m = v := by
  obtain ⟨k, _, _, hk⟩ := hm
  have hfval := congrArg UScalar.val hf
  have h0 : (0#u8).val = 0 := by simp
  rw [UScalar.val_and, hk, Nat.and_two_pow_sub_one_eq_mod, h0] at hfval
  apply u8_eq
  rw [UScalar.val_and, UScalar.val_or, hk, Nat.and_two_pow_sub_one_eq_mod,
    Nat.or_mod_two_pow, hfval, Nat.zero_or]
  exact Nat.mod_eq_of_lt (by have := Nat.two_pow_pos k; omega)

private theorem take_first (s : Integer) (b m : U8) (hs : s.shift = none)
    (hm : mask s.prefix = ok m) :
    Integer.take s b = ok (
      if (b &&& m) != m
      then (.Ok (some (core.convert.num.FromU64U8.from (b &&& m))),
        {s with value := core.convert.num.FromU64U8.from (b &&& m), given := true})
      else (.Ok none,
        {s with value := core.convert.num.FromU64U8.from (b &&& m), shift := some 0#u8})) := by
  unfold Integer.take
  simp only [hs, hm, bind_ok, lift]
  split <;> rfl

private theorem take_more (s : Integer) (sh b : U8) (hs : s.shift = some sh)
    (hsh : sh.val ≤ 63) (hsum : s.value.val + b.val % 128 * 2 ^ sh.val < 2 ^ 64) :
    ∃ v : U64, v.val = s.value.val + b.val % 128 * 2 ^ sh.val ∧
      Integer.take s b = ok (
        if b.val < 128
        then (.Ok (some v), {s with value := v, given := true})
        else (.Ok none,
          {s with value := v, shift := some (core.num.U8.saturating_add sh 7#u8)})) := by
  have hnot : ¬sh > 63#u8 := by scalar_tac
  have hlow : (core.convert.num.FromU64U8.from (b &&& 127#u8)).val = b.val % 128 := by
    rw [core.convert.num.FromU64U8.from_val_eq, low7]
  generalize hlowdef : core.convert.num.FromU64U8.from (b &&& 127#u8) = low at hlow
  have hpow := Nat.two_pow_pos sh.val
  have hfit : low.val * 2 ^ sh.val < 2 ^ 64 := by rw [hlow]; omega
  obtain ⟨placed, hplaced, hpv, _⟩ := ok_of_spec (U64.ShiftLeft_spec low sh (by scalar_tac))
  have hpv' : placed.val = low.val * 2 ^ sh.val := by
    rw [hpv, Nat.shiftLeft_eq]
    apply Nat.mod_eq_of_lt
    simpa [U64.size, U64.numBits] using hfit
  obtain ⟨back, hback, hbv, _⟩ := ok_of_spec (U64.ShiftRight_spec placed sh (by scalar_tac))
  have hback' : back = low := by
    apply u64_eq
    rw [hbv, hpv', Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ hpow]
  have hadd := U64.checked_add_bv_spec s.value placed
  cases hc : U64.checked_add s.value placed with
  | none =>
    rw [hc] at hadd
    have hmax : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
    simp only at hadd
    rw [hpv', hlow] at hadd
    omega
  | some v =>
    rw [hc] at hadd
    obtain ⟨_, hv, _⟩ := hadd
    refine ⟨v, by rw [hv, hpv', hlow], ?_⟩
    unfold Integer.take
    simp only [hs, hnot, hlowdef, lift, bind_ok, hplaced, hback, hback', hc]
    by_cases hb : b.val < 128
    · simp [hb, (top_clear b).mpr hb]
    · have : ¬(b &&& 128#u8 = 0#u8) := fun h => hb ((top_clear b).mp h)
      simp [hb, this]

private inductive Wire : PutInteger → List U8 → Prop
  | done {p} : PutInteger.next p = ok (none, p) → Wire p []
  | byte {p p1 b l} : PutInteger.next p = ok (some b, p1) → Wire p1 l → Wire p (b :: l)

private theorem next_small (r : U64) (hr : r.val < 128) :
    PutInteger.next ⟨none, some r⟩ = ok (some (UScalar.cast .U8 r), ⟨none, none⟩) := by
  have hge : ¬r ≥ 128#u64 := by scalar_tac
  simp [PutInteger.next, core.option.Option.take, hge, lift]

private theorem next_big (r : U64) (hr : 128 ≤ r.val) :
    ∃ r1 : U64, r1.val = r.val / 128 ∧
      PutInteger.next ⟨none, some r⟩ = ok
        (some (UScalar.cast .U8 (r &&& 127#u64) ||| 128#u8), ⟨none, some r1⟩) := by
  have hge : r ≥ 128#u64 := by scalar_tac
  obtain ⟨r1, hshift, hval, _⟩ :=
    ok_of_spec (U64.ShiftRight_IScalar_spec r 7#i32 (by simp) (by simp))
  refine ⟨r1, ?_, ?_⟩
  · rw [hval]; simp [Nat.shiftRight_eq_div_pow]
  · simp [PutInteger.next, core.option.Option.take, hge, hshift, lift]

private theorem usize_sat_val (x y : Usize) :
    (core.num.Usize.saturating_add x y).val = min Usize.max (x.val + y.val) := by
  have hmax : UScalar.max .Usize = 2 ^ UScalarTy.Usize.numBits - 1 := by simp [UScalar.max]
  have hpos := Nat.two_pow_pos UScalarTy.Usize.numBits
  rw [← UScalar.max_USize_eq]
  simp only [core.num.Usize.saturating_add, UScalar.saturating_add, UScalar.val,
    BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  omega

private theorem size_loop_small (r : U64) (c : Usize) (hr : r.val < 128) :
    PutInteger.size_loop r c = ok c := by
  have hge : ¬ r ≥ 128#u64 := by scalar_tac
  unfold PutInteger.size_loop
  rw [loop]
  simp [PutInteger.size_loop.body, hge]

private theorem size_loop_big (r r1 : U64) (c : Usize) (hr : 128 ≤ r.val) (hshift : r >>> 7#i32 = ok r1) :
    PutInteger.size_loop r c =
      PutInteger.size_loop r1 (core.num.Usize.saturating_add c 1#usize) := by
  have hge : r ≥ 128#u64 := by scalar_tac
  unfold PutInteger.size_loop
  conv_lhs => rw [loop]
  simp [PutInteger.size_loop.body, hge, hshift, lift]

private theorem tail_round_trip (n : Nat) : ∀ (r : U64) (i : Nat), r.val = n →
    r.val * 2 ^ (7 * i) < 2 ^ 64 → (1 ≤ r.val ∨ i = 0) →
    ∃ l, Wire ⟨none, some r⟩ l ∧ l.length + i ≤ 10 ∧ 1 ≤ l.length ∧
      (∀ c : Usize, c.val + l.length ≤ Usize.max →
        ∃ c1, PutInteger.size_loop r c = ok c1 ∧ c1.val + 1 = c.val + l.length) ∧
      ∀ (s : Integer) (sh : U8) (tail : List U8), s.shift = some sh → sh.val = 7 * i →
        s.value.val + r.val * 2 ^ (7 * i) < 2 ^ 64 →
        ∃ (v : U64) (s1 : Integer), v.val = s.value.val + r.val * 2 ^ (7 * i) ∧
          walk (l ++ tail) s = ok (s1, tail) ∧ s1.out = some (.Ok (.Last v)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro r i hn hfit hpos
    have h1u : (1#usize).val = 1 := by simp
    have hmax : 4294967295 ≤ Usize.max := by scalar_tac
    have hi : i ≤ 9 := by
      rcases hpos with hpos | hpos
      · by_contra hcon
        have hp : 2 ^ 70 ≤ 2 ^ (7 * i) := Nat.pow_le_pow_right (by decide) (by omega)
        have hm : 2 ^ (7 * i) ≤ r.val * 2 ^ (7 * i) := Nat.le_mul_of_pos_left _ (by omega)
        omega
      · omega
    by_cases hr : r.val < 128
    · refine ⟨[UScalar.cast .U8 r], Wire.byte (next_small r hr)
        (Wire.done (by simp [PutInteger.next, core.option.Option.take])), by simp; omega,
        by simp, ?_, ?_⟩
      · intro c hc
        exact ⟨c, size_loop_small r c hr, by simp⟩
      intro s sh tail hs hsh hsum
      have hb := small_byte r hr
      have hmod : (UScalar.cast .U8 r).val % 128 = r.val := by rw [hb]; omega
      obtain ⟨v, hv, ht⟩ := take_more s sh (UScalar.cast .U8 r) hs (by omega)
        (by rw [hmod, hsh]; exact hsum)
      have hsmall : (UScalar.cast .U8 r).val < 128 := by rw [hb]; exact hr
      simp only [hsmall, ↓reduceIte] at ht
      exact ⟨v, {s with value := v, given := true, out := some (.Ok (.Last v))},
        by rw [hv, hmod, hsh], by simp [walk, ht], rfl⟩
    · obtain ⟨r1, hr1, hnext⟩ := next_big r (by omega)
      have hpow : 2 ^ (7 * (i + 1)) = 2 ^ (7 * i) * 128 := by
        rw [show 7 * (i + 1) = 7 * i + 7 by ring, pow_add]
        norm_num
      have hsplit : r.val % 128 * 2 ^ (7 * i) + r1.val * 2 ^ (7 * (i + 1)) =
          r.val * 2 ^ (7 * i) := by
        rw [hpow, hr1]
        have hd := Nat.div_add_mod r.val 128
        conv_rhs => rw [← hd]
        ring
      obtain ⟨l, hw, hlen, hpos1, hsize, hread⟩ := ih r1.val (by omega) r1 (i + 1) rfl
        (by omega) (Or.inl (by omega))
      refine ⟨(UScalar.cast .U8 (r &&& 127#u64) ||| 128#u8) :: l,
        Wire.byte hnext hw, by simp only [List.length_cons]; omega, by simp, ?_, ?_⟩
      · intro c hc
        simp only [List.length_cons] at hc ⊢
        have hsat := usize_sat_val c 1#usize
        obtain ⟨c1, hloop, hc1⟩ := hsize (core.num.Usize.saturating_add c 1#usize) (by omega)
        have hshift : r >>> 7#i32 = ok r1 := by
          obtain ⟨r2, hshift, hval, _⟩ :=
            ok_of_spec (U64.ShiftRight_IScalar_spec r 7#i32 (by simp) (by simp))
          have heq : r2 = r1 := by
            apply u64_eq
            rw [hval, hr1]
            simp [Nat.shiftRight_eq_div_pow]
          rw [hshift, heq]
        exact ⟨c1, by rw [size_loop_big r r1 c (by omega) hshift, hloop], by omega⟩
      intro s sh tail hs hsh hsum
      have hb := big_byte r
      have hmod : (UScalar.cast .U8 (r &&& 127#u64) ||| 128#u8).val % 128 = r.val % 128 := by
        rw [hb]; omega
      obtain ⟨v, hv, ht⟩ := take_more s sh _ hs (by omega) (by rw [hmod, hsh]; omega)
      have hlarge : ¬(UScalar.cast .U8 (r &&& 127#u64) ||| 128#u8).val < 128 := by rw [hb]; omega
      simp only [hlarge, ↓reduceIte] at ht
      obtain ⟨v2, s2, hv2, hwalk, hout⟩ := hread
        {s with value := v, shift := some (core.num.U8.saturating_add sh 7#u8)}
        (core.num.U8.saturating_add sh 7#u8) tail rfl
        (by rw [sat_add_seven sh (by omega), hsh]; omega)
        (by simp only; rw [hv, hmod, hsh]; omega)
      refine ⟨v2, s2, ?_, by simp [walk, ht, hwalk], hout⟩
      rw [hv2]
      simp only
      rw [hv, hmod, hsh]
      omega

private theorem new_spec (pfx flags : U8) (value : U64) (m : U8) (hm : mask pfx = ok m) :
    PutInteger.new pfx flags value = ok (
      if flags &&& m != 0#u8 then .Err .Flags
      else if value < UScalar.cast .U64 m
      then .Ok {first := some (flags ||| UScalar.cast .U8 value), rest := none}
      else .Ok ⟨some (flags ||| m),
        some (core.num.U64.saturating_sub value (UScalar.cast .U64 m))⟩) := by
  unfold PutInteger.new
  simp only [hm, bind_ok, lift]
  split
  · rfl
  · split <;> rfl

/-- RFC 7541 section 5.1: flags must leave the integer's prefix bits free. -/
theorem new_flags (pfx flags : U8) (value : U64) :
    ∃ m, mask pfx = ok m ∧
      ((flags &&& m ≠ 0#u8 ∧ PutInteger.new pfx flags value = ok (.Err .Flags)) ∨
       (flags &&& m = 0#u8 ∧ ∃ p, PutInteger.new pfx flags value = ok (.Ok p))) := by
  obtain ⟨m, hm, _⟩ := mask_spec pfx
  refine ⟨m, hm, ?_⟩
  rw [new_spec pfx flags value m hm]
  by_cases hf : flags &&& m = 0#u8
  · right
    refine ⟨hf, ?_⟩
    simp only [hf, bne_self_eq_false, Bool.false_eq_true, ite_false]
    split <;> exact ⟨_, rfl⟩
  · left
    exact ⟨hf, by simp [hf]⟩

private theorem sat_sub_val (x y : U64) :
    (core.num.U64.saturating_sub x y).val = x.val - y.val := by
  have hx : x.val < 2 ^ 64 := by scalar_tac
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val,
    BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  simp only [UScalarTy.numBits, UScalar.val] at hx ⊢
  omega

/-- RFC 7541 section 5.1: the real encoder's byte generator writes one through
eleven bytes, counted by its size function. The real reader recovers every
encoded value, preserving an arbitrary following suffix, for every prefix
and permitted flag combination. -/
theorem round_trip (pfx flags : U8) (value : U64) (p : PutInteger)
    (hnew : PutInteger.new pfx flags value = ok (.Ok p)) :
    ∃ l, Wire p l ∧ 1 ≤ l.length ∧ l.length ≤ 11 ∧
      (∃ n, PutInteger.size pfx value = ok n ∧ n.val = l.length) ∧
      ∀ tail : List U8, ∃ s0 s1, Integer.new pfx = ok s0 ∧
        feed s0 (l ++ tail) = ok (s1, tail) ∧ s1.out = some (.Ok (.Last value)) := by
  obtain ⟨m, hm, hmask⟩ := mask_spec pfx
  have hcast : (UScalar.cast .U64 m).val = m.val := by simp
  have hvalue : value.val < 2 ^ 64 := by scalar_tac
  rw [new_spec pfx flags value m hm] at hnew
  by_cases hf : flags &&& m = 0#u8
  swap
  · simp [hf] at hnew
  simp only [hf, bne_self_eq_false, Bool.false_eq_true, ite_false, ok.injEq] at hnew
  let start : Integer := ⟨pfx, 0#u64, none, false, none⟩
  have hstart : Integer.new pfx = ok start := rfl
  by_cases hlt : value < UScalar.cast .U64 m
  · have hv : value.val < m.val := by scalar_tac
    simp only [hlt, ite_true, core.result.Result.Ok.injEq] at hnew
    subst hnew
    have hbyte : (UScalar.cast .U8 value).val = value.val := by
      rw [UScalar.cast_val_eq]
      simp only [UScalarTy.numBits]
      have : m.val < 256 := by scalar_tac
      omega
    have hand := first_bits flags (UScalar.cast .U8 value) m hmask hf (by rw [hbyte]; omega)
    refine ⟨[flags ||| UScalar.cast .U8 value], Wire.byte (p1 := ⟨none, none⟩)
      (by simp [PutInteger.next, core.option.Option.take])
      (Wire.done (by simp [PutInteger.next, core.option.Option.take])), by simp, by simp, ?_, ?_⟩
    · refine ⟨1#usize, ?_, by simp⟩
      have hnot : ¬m.val ≤ value.val := by omega
      simp [PutInteger.size, hm, lift, hnot]
    intro tail
    have hne : ((flags ||| UScalar.cast .U8 value) &&& m != m) = true := by
      rw [hand]
      simp only [bne_iff_ne, ne_eq]
      intro heq
      rw [← heq, hbyte] at hv
      omega
    have hfrom : core.convert.num.FromU64U8.from
        ((flags ||| UScalar.cast .U8 value) &&& m) = value := by
      apply u64_eq
      rw [hand, core.convert.num.FromU64U8.from_val_eq, hbyte]
    have ht := take_first start (flags ||| UScalar.cast .U8 value) m rfl hm
    simp only [hne, ↓reduceIte, hfrom] at ht
    exact ⟨start, {start with value := value, given := true, out := some (.Ok (.Last value))},
      hstart, by simp [feed_eq, start, walk, ht], rfl⟩
  · have hv : m.val ≤ value.val := by scalar_tac
    simp only [hlt, ite_false, core.result.Result.Ok.injEq] at hnew
    subst hnew
    have hr := sat_sub_val value (UScalar.cast .U64 m)
    rw [hcast] at hr
    obtain ⟨l, hw, hlen, hpos, hsize, hread⟩ := tail_round_trip _
      (core.num.U64.saturating_sub value (UScalar.cast .U64 m)) 0 rfl
      (by rw [hr]; omega) (Or.inr rfl)
    refine ⟨(flags ||| m) :: l, Wire.byte
      (by simp [PutInteger.next, core.option.Option.take]) hw,
      by simp, by simp only [List.length_cons]; omega, ?_, ?_⟩
    · have h2u : (2#usize).val = 2 := by simp
      have hmax : 4294967295 ≤ Usize.max := by scalar_tac
      obtain ⟨c1, hloop, hc1⟩ := hsize 2#usize (by omega)
      refine ⟨c1, ?_, by simp only [List.length_cons]; omega⟩
      simp [PutInteger.size, hm, lift, hloop, hv]
    intro tail
    have hand := first_bits flags m m hmask hf (by omega)
    have ht := take_first start (flags ||| m) m rfl hm
    simp only [hand, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at ht
    have hmval : (core.convert.num.FromU64U8.from m).val = m.val := by
      rw [core.convert.num.FromU64U8.from_val_eq]
    obtain ⟨v, s1, hvv, hwalk, hout⟩ := hread
      {start with value := core.convert.num.FromU64U8.from m, shift := some 0#u8}
      0#u8 tail rfl (by simp) (by simp only; rw [hmval, hr]; omega)
    have heq : v = value := by
      apply u64_eq
      rw [hvv]
      simp only
      rw [hmval, hr]
      omega
    subst heq
    exact ⟨start, s1, hstart, by simp [feed_eq, start, walk, ht, hwalk], hout⟩

/-- RFC 7541 section 5.1: continuation octets contribute seven-bit digits,
least significant first. The receiver limits integers to sixty-four bits
and at most ten continuation octets, as permitted by that section. -/
def digits (value shift : Nat) : List U8 → Except prefix_int.Error (Nat × List U8)
  | [] => .error .Cut
  | byte :: tail =>
    let next := value + byte.val % 128 * 2 ^ shift
    if 63 < shift ∨ 2 ^ 64 ≤ next then .error .Overflow
    else if byte.val < 128 then .ok (next, tail)
    else digits next (shift + 7) tail

/-- RFC 7541 section 5.1: the low prefix bits hold the number unless all
are set, in which case the following base-128 digits extend that number.
An empty input contains no integer. Widths outside one through eight use
the constructor's nearest supported width. -/
def grammar (pfx : Nat) : List U8 → Except prefix_int.Error (Option (Nat × List U8))
  | [] => .ok none
  | byte :: tail =>
    let width := max 1 (min 8 pfx)
    let limit := 2 ^ width - 1
    let low := byte.val % (limit + 1)
    if low < limit then .ok (some (low, tail))
    else (digits limit 0 tail).map some

private theorem take_overflow (s : Integer) (sh b : U8)
    (hs : s.shift = some sh) (hsh : sh.val ≤ 63)
    (hsum : 2 ^ 64 ≤ s.value.val + b.val % 128 * 2 ^ sh.val) :
    Integer.take s b = ok (.Err .Overflow, s) := by
  have hnot : ¬sh > 63#u8 := by scalar_tac
  have hlow : (core.convert.num.FromU64U8.from (b &&& 127#u8)).val = b.val % 128 := by
    rw [core.convert.num.FromU64U8.from_val_eq, low7]
  generalize hlowdef : core.convert.num.FromU64U8.from (b &&& 127#u8) = low at hlow
  obtain ⟨placed, hp, hpv, _⟩ := ok_of_spec (U64.ShiftLeft_spec low sh (by scalar_tac))
  obtain ⟨back, hb, hbv, _⟩ := ok_of_spec (U64.ShiftRight_spec placed sh (by scalar_tac))
  have hbound : placed.val < 2 ^ 64 := by scalar_tac
  unfold Integer.take
  simp only [hs, hnot, hlowdef, lift, bind_ok, hp, hb]
  by_cases he : back = low
  · have hplaced : placed.val = low.val * 2 ^ sh.val := by
      have hfit : low.val * 2 ^ sh.val < 2 ^ 64 := by
        have hdiv := Nat.div_mul_le_self placed.val (2 ^ sh.val)
        rw [← Nat.shiftRight_eq_div_pow, ← hbv, he] at hdiv
        omega
      rw [hpv, Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt (by simpa [U64.size, U64.numBits] using hfit)
    have hc : U64.checked_add s.value placed = none := by
      have hadd := U64.checked_add_bv_spec s.value placed
      cases ha : U64.checked_add s.value placed with
      | none => rfl
      | some v =>
        rw [ha] at hadd
        obtain ⟨_, hv, _⟩ := hadd
        have hvbound : v.val < 2 ^ 64 := by
          have hvbound := v.bv.isLt
          exact hvbound
        rw [hplaced, hlow] at hv
        omega
    simp [he, hc]
  · simp [he]

private def observes (s : Integer) (rest : List U8) :
    Except prefix_int.Error (Option (Nat × List U8)) → Prop
  | .ok none => s.out = none ∧
      Integer.Insts.Fictionet_codecParseParseU64Error.end s = ok (.Ok (), s)
  | .ok (some (n, suffix)) => ∃ v, v.val = n ∧ rest = suffix ∧
      s.out = some (.Ok (.Last v)) ∧
      Integer.Insts.Fictionet_codecParseParseU64Error.end s = ok (.Ok (), s)
  | .error e => s.out = some (.Err e) ∨
      (e = .Cut ∧ s.out = none ∧
        Integer.Insts.Fictionet_codecParseParseU64Error.end s = ok (.Err .Cut, s))

private theorem digits_refines (l : List U8) (s : Integer) (sh : U8)
    (hs : s.shift = some sh) (hg : s.given = false) (ho : s.out = none) :
    ∃ s1 rest, walk l s = ok (s1, rest) ∧
      observes s1 rest ((digits s.value.val sh.val l).map some) := by
  induction l generalizing s sh with
  | nil =>
    exact ⟨s, [], rfl, Or.inr ⟨rfl, ho, truncated s hg sh hs⟩⟩
  | cons b tail ih =>
    by_cases hsh : 63 < sh.val
    · have ht := excessive_shift s b sh hs hsh
      refine ⟨{s with given := true, out := some (.Err .Overflow)}, tail, ?_, ?_⟩
      · simp [walk, ht]
      · simp only [digits, hsh, true_or, ↓reduceIte, Except.map, observes]
    · have hsh : sh.val ≤ 63 := by omega
      by_cases hsum : 2 ^ 64 ≤ s.value.val + b.val % 128 * 2 ^ sh.val
      · have ht := take_overflow s sh b hs hsh hsum
        refine ⟨{s with given := true, out := some (.Err .Overflow)}, tail, ?_, ?_⟩
        · simp [walk, ht]
        · simp only [digits,
            show 63 < sh.val ∨ 2 ^ 64 ≤ s.value.val + b.val % 128 * 2 ^ sh.val from Or.inr hsum,
            ↓reduceIte, Except.map, observes]
          exact Or.inl trivial
      · obtain ⟨v, hv, ht⟩ := take_more s sh b hs hsh (by omega)
        by_cases hb : b.val < 128
        · let s1 := {s with value := v, given := true, out := some (.Ok (.Last v))}
          refine ⟨s1, tail, ?_, ?_⟩
          · simp [walk, ht, hb, s1]
          · simp only [digits,
              show ¬(63 < sh.val ∨ 2 ^ 64 ≤ s.value.val + b.val % 128 * 2 ^ sh.val) by omega,
              ↓reduceIte, hb, Except.map, observes]
            exact ⟨v, hv, by trivial, by trivial, by simp [s1,
              Integer.Insts.Fictionet_codecParseParseU64Error.end]⟩
        · obtain ⟨s2, rest, hw, hp⟩ := ih
            {s with value := v, shift := some (core.num.U8.saturating_add sh 7#u8)}
            (core.num.U8.saturating_add sh 7#u8) rfl hg ho
          refine ⟨s2, rest, ?_, ?_⟩
          · simpa [walk, ht, hb] using hw
          · simpa only [digits, show ¬(63 < sh.val ∨
                2 ^ 64 ≤ s.value.val + b.val % 128 * 2 ^ sh.val) by omega,
              ↓reduceIte, hb, sat_add_seven sh hsh, hv] using hp

private theorem mask_width (p : U8) : ∃ m, mask p = ok m ∧
    m.val = 2 ^ (max 1 (min 8 p.val)) - 1 := by
  apply ok_of_spec
  unfold mask
  split
  · exact (WP.spec_ok _).mpr (by decide +kernel)
  · exact (WP.spec_ok _).mpr (by decide +kernel)
  · split
    · split
      · step as ⟨i, hval, _⟩
        have hp : p.val = 2 ∨ p.val = 3 ∨ p.val = 4 ∨ p.val = 5 ∨
            p.val = 6 ∨ p.val = 7 := by scalar_tac
        rw [core.num.U8.wrapping_sub_val_eq, hval]
        rcases hp with hp | hp | hp | hp | hp | hp <;>
          simp [hp, U8.size, U8.numBits]
      · have hv : 8 ≤ p.val := by scalar_tac
        simp [Nat.min_eq_left hv]
    · have hv : p.val ≤ 1 := by scalar_tac
      have hp : p = 0#u8 ∨ p = 1#u8 := by scalar_tac
      rcases hp with hp | hp <;> contradiction

/-- RFC 7541 section 5.1: the extracted parser and its EOF handler return
exactly the grammar's value, unread suffix, numerical overflow or
truncation, for every finite input. No success premise is required. -/
theorem grammar_refines (p : U8) (l : List U8) :
    ∃ s0 s1 rest, Integer.new p = ok s0 ∧ feed s0 l = ok (s1, rest) ∧
      observes s1 rest (grammar p.val l) := by
  let s : Integer := ⟨p, 0#u64, none, false, none⟩
  refine ⟨s, ?_⟩
  cases l with
  | nil =>
    exact ⟨s, [], rfl, by simp [feed_eq, s, walk],
      rfl, by simp [Integer.Insts.Fictionet_codecParseParseU64Error.end, s,
        core.option.Option.is_none]⟩
  | cons b tail =>
    obtain ⟨m, hm, hwidth⟩ := mask_width p
    have hpow := Nat.two_pow_pos (max 1 (min 8 p.val))
    have hlow : (b &&& m).val = b.val % (m.val + 1) := by
      rw [UScalar.val_and, hwidth, Nat.and_two_pow_sub_one_eq_mod]
      congr 1
      omega
    have hcast : (core.convert.num.FromU64U8.from (b &&& m)).val = b.val % (m.val + 1) := by
      rw [core.convert.num.FromU64U8.from_val_eq, hlow]
    have ht := take_first s b m rfl hm
    by_cases hb : b.val % (m.val + 1) < m.val
    · have hne : b &&& m ≠ m := by
        intro he
        have hv := congrArg UScalar.val he
        rw [hlow] at hv
        omega
      let v := core.convert.num.FromU64U8.from (b &&& m)
      let s1 := {s with value := v, given := true, out := some (.Ok (.Last v))}
      refine ⟨s1, tail, rfl, ?_, ?_⟩
      · simp [feed_eq, s, walk, ht, hne, v, s1]
      · rw [grammar]
        rw [← hwidth]
        rw [ite_eq_left hb]
        exact ⟨v, hcast, rfl, rfl, by simp [s1,
          Integer.Insts.Fictionet_codecParseParseU64Error.end]⟩
    · have he : b &&& m = m := by
        apply u8_eq
        rw [hlow]
        have := Nat.mod_lt b.val (by omega : 0 < m.val + 1)
        omega
      obtain ⟨s1, rest, hw, hp⟩ := digits_refines tail
        {s with value := core.convert.num.FromU64U8.from m, shift := some 0#u8}
        0#u8 rfl rfl rfl
      refine ⟨s1, rest, rfl, ?_, ?_⟩
      · simpa [feed_eq, s, walk, ht, he] using hw
      · rw [grammar]
        rw [← hwidth]
        rw [ite_eq_right hb]
        simpa only [core.convert.num.FromU64U8.from_val_eq, show (0#u8).val = 0 by rfl]
          using hp

private def pieces (s : Integer) : List (List U8) → Result (Integer × List U8)
  | [] => feed s []
  | first :: tail => do
    let (s1, rest) ← feed s first
    if s1.given then ok (s1, rest ++ tail.flatten) else pieces s1 tail

/-- RFC 7541 section 5.1: any finite sequence of cuts, including empty
pieces, gives the same state, output and unread suffix as concatenation. -/
theorem every_cut (s : Integer) (chunks : List (List U8)) :
    pieces s chunks = feed s chunks.flatten := by
  induction chunks generalizing s with
  | nil => rfl
  | cons first tail ih =>
    simp only [pieces, List.flatten_cons, split_input]
    obtain ⟨s1, rest, hfeed⟩ : ∃ s1 rest, feed s first = ok (s1, rest) := by
      rw [feed_eq]
      split
      · exact ⟨s, first, rfl⟩
      · exact walk_total first s
    rw [hfeed]
    simp only [bind_ok, ih]

/-- RFC 7541 section 5.1: the independent grammar describes the real
integer parser for every input and every way of dividing that input. -/
theorem refinement (p : U8) (chunks : List (List U8)) :
    ∃ s0 s1 rest, Integer.new p = ok s0 ∧ pieces s0 chunks = ok (s1, rest) ∧
      observes s1 rest (grammar p.val chunks.flatten) := by
  simpa only [every_cut] using grammar_refines p chunks.flatten

/-- RFC 7541 section 5.1: the independent grammar parses every output
of the real encoder back to the input number, leaving any suffix unread. -/
theorem encoder_refinement (pfx flags : U8) (value : U64) (p : PutInteger)
    (hnew : PutInteger.new pfx flags value = ok (.Ok p)) :
    ∃ l, Wire p l ∧ 1 ≤ l.length ∧ l.length ≤ 11 ∧
      (∃ n, PutInteger.size pfx value = ok n ∧ n.val = l.length) ∧
      ∀ tail, grammar pfx.val (l ++ tail) = .ok (some (value.val, tail)) := by
  obtain ⟨l, hw, hmin, hmax, hsize, hread⟩ := round_trip pfx flags value p hnew
  refine ⟨l, hw, hmin, hmax, hsize, ?_⟩
  intro tail
  obtain ⟨s0, s1, hs0, hf, ho⟩ := hread tail
  obtain ⟨t0, t1, rest, ht0, ht, hp⟩ := grammar_refines pfx (l ++ tail)
  have he : t0 = s0 := by rw [hs0] at ht0; simpa only [ok.injEq] using ht0.symm
  subst t0
  rw [hf] at ht
  have he : t1 = s1 ∧ rest = tail := by simpa only [ok.injEq, Prod.mk.injEq] using ht.symm
  rcases he with ⟨he1, he2⟩
  subst t1
  subst rest
  cases hg : grammar pfx.val (l ++ tail) with
  | error e =>
    simp [hg, observes, ho] at hp
  | ok found =>
    cases found with
    | none => simp [hg, observes, ho] at hp
    | some found =>
      rcases found with ⟨n, suffix⟩
      rw [hg] at hp
      obtain ⟨v, hv, htail, hout, _⟩ := hp
      have he : v = value := by simpa [ho] using hout.symm
      subst v
      simp [hv, htail]

end PrefixInt

#print axioms PrefixInt.refinement
#print axioms PrefixInt.encoder_refinement
