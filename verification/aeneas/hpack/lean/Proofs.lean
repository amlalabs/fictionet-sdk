import HpackRust.Funs
import Hpack.Int

open Aeneas Aeneas.Std Result

namespace HpackSourceProofs

open HpackRust.stdlib.protocols
open HpackRust.stdlib.protocols.prefix_int (continuation mask write_loop write_loop.body)

/-- The bytes of a slice as the existing model reads them. -/
def bytesOf (s : Slice U8) : Hpack.Bytes := s.val.map (·.val)

/-- A result of the shipping reader agrees with the model's: the same value and
byte count, or the same reason for refusing. -/
def Agrees : core.result.Result (U64 × Usize) HpackRust.stdlib.protocols.prefix_int.Error → Except Hpack.IntError (Nat × Nat) → Prop
  | .Ok (v, n), .ok (v', n') => v.val = v' ∧ n.val = n'
  | .Err .Truncated, .error .truncated => True
  | .Err .Overflow, .error .overflow => True
  | _, _ => False

private theorem byte_high (b : Nat) (hb : b < 256) : b &&& 128 = 0 ↔ b < 128 := by
  have h : ∀ n, n < 256 → (n &&& 128 = 0 ↔ n < 128) := by decide +kernel
  exact h b hb

private theorem or_low (a b p : Nat) (ha : a % 2 ^ p = 0) (hb : b < 2 ^ p) :
    a ||| b = a + b := by
  have hd := Nat.div_add_mod a (2 ^ p)
  rw [ha, Nat.add_zero] at hd
  rw [← hd, ← Nat.two_pow_add_eq_or_of_lt hb]

theorem continuation_spec (bytes : Slice U8) (i : Usize) (value : U64) (hi : i.val ≤ 10) :
    continuation bytes i value ⦃ r =>
      Agrees r (Hpack.boundedRest i.val ((bytesOf bytes).drop (i.val + 1)) value.val) ⦄ := by
  generalize hk : 10 - i.val = k
  induction k using Nat.strong_induction_on generalizing i value with
  | _ k ih =>
  rw [prefix_int.continuation.eq_1]
  simp only [prefix_int.MAX_BYTES]
  step as ⟨ last, hlast ⟩
  split
  · next heq =>
    have hten : i.val = 10 := by scalar_tac
    simp only [WP.spec_ok]
    cases h : (bytesOf bytes).drop (i.val + 1) <;> simp [Hpack.boundedRest, hten, Agrees]
  · next hne =>
    have hlt : i.val < 10 := by scalar_tac
    step as ⟨ shift, hshift ⟩
    step as ⟨ next, hnext ⟩
    simp only [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq, hnext]
    by_cases hlen : i.val + 1 < bytes.val.length
    · have hdrop : (bytesOf bytes).drop (i.val + 1) =
          (bytes.val[i.val + 1]).val :: (bytesOf bytes).drop (i.val + 1 + 1) := by
        have hlen' : i.val + 1 < (bytesOf bytes).length := by simpa [bytesOf] using hlen
        rw [List.drop_eq_getElem_cons hlen']
        simp [bytesOf]
      rw [List.getElem?_eq_getElem hlen, hdrop]
      generalize bytes.val[i.val + 1] = b
      simp only [bind_ok, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]
      have hb : b.val < 256 := by scalar_tac
      have hpow : 2 ^ (7 * i.val) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
      simp only [Hpack.boundedRest, Nat.not_le.mpr hlt, ite_false]
      step as ⟨ low7, hlow7 ⟩
      have hlow7' : low7.val = b.val % 128 := by
        rw [hlow7, UScalar.val_and]
        exact Nat.and_two_pow_sub_one_eq_mod b.val 7
      simp only [lift, bind_ok]
      generalize hlow : core.convert.num.FromU64U8.from low7 = low
      have hlow' : low.val = b.val % 128 := by
        rw [← hlow, core.convert.num.FromU64U8.from_val_eq, hlow7']
      step as ⟨ limit, hlimit, _ ⟩
      have hlimit' : limit.val = (2 ^ 64 - 1) / 2 ^ (7 * i.val) := by
        rw [hlimit, Nat.shiftRight_eq_div_pow, hshift]
        rfl
      split
      · next hover =>
        have hgt : (2 ^ 64 - 1) / 2 ^ (7 * i.val) + 1 ≤ b.val % 128 := by
          have : limit.val < low.val := hover
          omega
        have hbound : Hpack.intBound ≤ value.val + b.val % 128 * 2 ^ (7 * i.val) := by
          have hd := Nat.lt_mul_div_succ (2 ^ 64 - 1) (Nat.two_pow_pos (7 * i.val))
          have hm := Nat.mul_le_mul_left (2 ^ (7 * i.val)) hgt
          unfold Hpack.intBound
          rw [Nat.mul_comm (b.val % 128)]
          omega
        simp [Agrees, hbound]
      · next hfit =>
        step as ⟨ part, hpart, _ ⟩
        have hle : b.val % 128 ≤ (2 ^ 64 - 1) / 2 ^ (7 * i.val) := by
          have : low.val ≤ limit.val := by scalar_tac
          omega
        have hmul : b.val % 128 * 2 ^ (7 * i.val) ≤ 2 ^ 64 - 1 :=
          (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mp hle
        have hsize : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
        have hpart' : part.val = b.val % 128 * 2 ^ (7 * i.val) := by
          rw [hpart, Nat.shiftLeft_eq, hlow', hshift, hsize, Nat.mod_eq_of_lt (by omega)]
        have hsum := U64.checked_add_bv_spec value part
        have hmax : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
        cases ho : value.checked_add part with
        | none =>
          rw [ho] at hsum
          simp only at hsum
          have hbound : Hpack.intBound ≤ value.val + b.val % 128 * 2 ^ (7 * i.val) := by
            unfold Hpack.intBound
            omega
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, Agrees, hbound]
        | some sum =>
          rw [ho] at hsum
          obtain ⟨ hsumle, hsumv, _ ⟩ := hsum
          have hbound : ¬ Hpack.intBound ≤ value.val + b.val % 128 * 2 ^ (7 * i.val) := by
            unfold Hpack.intBound
            omega
          simp only [bind_ok]
          have htop : (b &&& 128#u8).val = b.val &&& 128 := UScalar.val_and b 128#u8
          split
          · next hzero =>
            have hsmall : b.val < 128 := by
              have : (b &&& 128#u8).val = 0 := by rw [hzero]; rfl
              exact (byte_high b.val hb).mp (by omega)
            step as ⟨ used, hused ⟩
            simp [Agrees, hsmall, hsumv, hpart', hused]
          · next hnonzero =>
            have hlarge : ¬ b.val < 128 := by
              intro hsmall
              apply hnonzero
              have : (b &&& 128#u8).val = 0 := by rw [htop]; exact (byte_high b.val hb).mpr hsmall
              scalar_tac
            simp only [hlarge, ite_false]
            have hnext' : next.val ≤ 10 := by omega
            have hrec := ih (10 - next.val) (by omega) next sum hnext' rfl
            rw [hnext] at hrec
            rw [hsumv, hpart'] at hrec
            exact hrec
    · have hdrop : (bytesOf bytes).drop (i.val + 1) = [] := by
        simp only [bytesOf, List.drop_eq_nil_iff, List.length_map]
        omega
      rw [List.getElem?_eq_none (by omega), hdrop]
      simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, Hpack.boundedRest, Agrees,
        Nat.not_le.mpr hlt]

theorem mask_spec (p : U8) (hp : 1 ≤ p.val ∧ p.val ≤ 8) :
    mask p ⦃ r => ∃ m : U8, r = .Ok m ∧ m.val = Hpack.mask p.val ⦄ := by
  unfold mask
  have h1 : (1#u8 ≤ p) = True := by simp; scalar_tac
  have h8 : (p ≤ 8#u8) = True := by simp; scalar_tac
  simp only [h1, h8, ite_true, bind_ok]
  have hpow : 2 ^ p.val ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hp.2
  step as ⟨ shifted, hshifted, _ ⟩
  have hshifted' : shifted.val = 2 ^ p.val := by
    have hsize : U16.size = 2 ^ 16 := by simp [U16.size, U16.numBits]
    rw [hshifted, Nat.shiftLeft_eq, hsize, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
  have hone : 1 ≤ shifted.val := by rw [hshifted']; exact Nat.one_le_two_pow
  step as ⟨ lowered, hlowered ⟩
  simp only [lift, bind_ok, WP.spec_ok]
  refine ⟨ _, rfl, ?_ ⟩
  rw [UScalar.cast_val_eq, hlowered, hshifted', Hpack.mask]
  exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)

theorem mask_refuses (p : U8) (hp : ¬ (1 ≤ p.val ∧ p.val ≤ 8)) :
    mask p = ok (.Err .Prefix) := by
  unfold mask
  by_cases h1 : 1 ≤ p.val
  · have h8 : ¬ p.val ≤ 8 := fun h => hp ⟨ h1, h ⟩
    have : (1#u8 ≤ p) = True := by simp; scalar_tac
    have : (p ≤ 8#u8) = False := by simp; scalar_tac
    simp [*]
  · have : (1#u8 ≤ p) = False := by simp; scalar_tac
    simp [*]

/-- For every prefix width from one to eight and every input, the shipping
reader returns what the existing model `Hpack.decodeInt` returns. -/
theorem read_spec (bytes : Slice U8) (p : U8) (hp : 1 ≤ p.val ∧ p.val ≤ 8) :
    prefix_int.read bytes p ⦃ r => Agrees r (Hpack.decodeInt p.val (bytesOf bytes)) ⦄ := by
  unfold prefix_int.read
  step with mask_spec p hp as ⟨ r, m, hr, hm ⟩
  subst hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift,
    core.slice.Slice.first]
  have hpow : 2 ^ p.val ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hp.2
  have hpos : 0 < 2 ^ p.val := Nat.two_pow_pos _
  cases hbytes : bytes.val with
  | nil =>
    simp [core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, Agrees, bytesOf, hbytes, Hpack.decodeInt]
  | cons b rest =>
    simp only [List.head?_cons, core.option.Option.ok_or, bind_ok]
    have hmodel : bytesOf bytes = b.val :: rest.map (·.val) := by simp [bytesOf, hbytes]
    have hvalue : (core.convert.num.FromU64U8.from b &&& core.convert.num.FromU64U8.from m).val =
        b.val % 2 ^ p.val := by
      rw [UScalar.val_and, core.convert.num.FromU64U8.from_val_eq,
        core.convert.num.FromU64U8.from_val_eq, hm, Hpack.mask,
        Nat.and_two_pow_sub_one_eq_mod]
    have hmask : (core.convert.num.FromU64U8.from m).val = 2 ^ p.val - 1 := by
      rw [core.convert.num.FromU64U8.from_val_eq, hm, Hpack.mask]
    rw [hmodel]
    simp only [Hpack.decodeInt]
    split
    · next hlt =>
      have : b.val % 2 ^ p.val < Hpack.mask p.val := by
        have : (core.convert.num.FromU64U8.from b &&& core.convert.num.FromU64U8.from m).val <
          (core.convert.num.FromU64U8.from m).val := hlt
        rw [hvalue, hmask] at this
        simpa [Hpack.mask] using this
      simp [this, Agrees, hvalue]
    · next hge =>
      have hge' : ¬ b.val % 2 ^ p.val < Hpack.mask p.val := by
        have : ¬ (core.convert.num.FromU64U8.from b &&& core.convert.num.FromU64U8.from m).val <
          (core.convert.num.FromU64U8.from m).val := hge
        rw [hvalue, hmask] at this
        simpa [Hpack.mask] using this
      have hfull : b.val % 2 ^ p.val = Hpack.mask p.val := by
        have := Nat.mod_lt b.val hpos
        simp only [Hpack.mask] at hge' ⊢
        omega
      simp only [hge', ite_false]
      have hrest := continuation_spec bytes 0#usize
        (core.convert.num.FromU64U8.from b &&& core.convert.num.FromU64U8.from m) (by simp)
      rw [hmodel, hvalue, hfull] at hrest
      simpa using hrest

/-- A width outside one through eight is refused before any byte is read. -/
theorem read_refuses_prefix (bytes : Slice U8) (p : U8) (hp : ¬ (1 ≤ p.val ∧ p.val ≤ 8)) :
    prefix_int.read bytes p = ok (.Err .Prefix) := by
  unfold prefix_int.read
  simp [mask_refuses p hp, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

/-- A sink that appends each one-byte array it is given, as `Vec<u8>` and
every other `Extend<u8>` the SDK writes into do. `toList` is what the sink
holds. -/
def Appends {T0 : Type} (inst : core.iter.traits.collect.Extend T0 U8)
    (toList : T0 → List Nat) : Prop :=
  ∀ (out : T0) (b : U8),
    inst.extend (HpackRust.Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter U8 1#usize)
      out (Array.make 1#usize [b]) ⦃ out' => toList out' = toList out ++ [b.val] ⦄

theorem write_loop_spec {T0 : Type} (inst : core.iter.traits.collect.Extend T0 U8)
    (toList : T0 → List Nat) (happ : Appends inst toList) (out : T0) (rest : U64) :
    write_loop inst out rest ⦃ r =>
      r.2.val < 128 ∧
      toList r.1 ++ Hpack.encodeRest r.2.val = toList out ++ Hpack.encodeRest rest.val ⦄ := by
  unfold Appends at happ
  unfold write_loop
  apply loop.spec_decr_nat (fun x => x.2.val)
    (fun x => toList x.1 ++ Hpack.encodeRest x.2.val = toList out ++ Hpack.encodeRest rest.val)
  · rintro ⟨ current, left ⟩ hinv
    dsimp only
    unfold write_loop.body
    split
    · next hbig =>
      step as ⟨ low, hlow ⟩
      have hlow' : low.val = left.val % 128 := by
        rw [hlow, UScalar.val_and]
        exact Nat.and_two_pow_sub_one_eq_mod left.val 7
      have hbyte : (UScalar.cast .U8 low).val = left.val % 128 := by
        rw [UScalar.cast_val_eq, hlow']
        exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
      have hmarked : (UScalar.cast .U8 low ||| 128#u8).val = left.val % 128 + 128 := by
        have h128 : (128#u8).val = 128 := rfl
        rw [UScalar.val_or, hbyte, h128, Nat.lor_comm]
        rw [or_low 128 (left.val % 128) 7 (by decide) (by omega)]
        omega
      simp only [lift, bind_ok]
      step with happ as ⟨ next, hnext ⟩
      step as ⟨ shifted, hshifted, _ ⟩
      have hshifted' : shifted.val = left.val / 128 := by
        rw [hshifted, Nat.shiftRight_eq_div_pow]
      refine ⟨ ?_, by scalar_tac ⟩
      rw [hnext, hmarked, hshifted', ← hinv]
      have hbig' : 128 ≤ left.val := by scalar_tac
      conv => rhs; rw [Hpack.encodeRest.eq_1]
      simp [Nat.not_lt.mpr hbig']
    · next hsmall =>
      simp only [WP.spec_ok]
      exact ⟨ by scalar_tac, hinv ⟩
  · rfl

/-- For every prefix width from one to eight, flags clear of the prefix and
value, the shipping writer appends exactly the existing model's encoding
`Hpack.encodeInt` to any sink that appends what it is given. -/
theorem write_spec {T0 : Type} (inst : core.iter.traits.collect.Extend T0 U8)
    (toList : T0 → List Nat) (happ : Appends inst toList) (out : T0) (p flags : U8)
    (value : U64) (hp : 1 ≤ p.val ∧ p.val ≤ 8) (hf : flags.val % 2 ^ p.val = 0) :
    prefix_int.write inst out p flags value ⦃ r =>
      r.1 = .Ok () ∧
      toList r.2 = toList out ++ Hpack.encodeInt p.val flags.val value.val ⦄ := by
  unfold Appends at happ
  unfold prefix_int.write
  step with mask_spec p hp as ⟨ r, m, hr, hm ⟩
  subst hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hpow : 2 ^ p.val ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hp.2
  have hpos : 0 < 2 ^ p.val := Nat.two_pow_pos _
  step as ⟨ overlap, hoverlap ⟩
  have hoverlap' : overlap.val = 0 := by
    rw [hoverlap, UScalar.val_and, hm, Hpack.mask, Nat.and_two_pow_sub_one_eq_mod, hf]
  have hclear : (overlap != 0#u8) = false := by
    simp only [bne_eq_false_iff_eq]
    scalar_tac
  simp only [hclear, Bool.false_eq_true, ite_false, lift, bind_ok]
  have hmax : (core.convert.num.FromU64U8.from m).val = Hpack.mask p.val := by
    rw [core.convert.num.FromU64U8.from_val_eq, hm]
  have hmask : Hpack.mask p.val < 2 ^ p.val := Hpack.mask_lt p.val
  split
  · next hlt =>
    have hlt' : value.val < Hpack.mask p.val := by
      have : value.val < (core.convert.num.FromU64U8.from m).val := hlt
      omega
    have hcast : (UScalar.cast .U8 value).val = value.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
    have hfirst : (flags ||| UScalar.cast .U8 value).val = flags.val + value.val := by
      rw [UScalar.val_or, hcast]
      exact or_low flags.val value.val p.val hf (by omega)
    step with happ as ⟨ next, hnext ⟩
    rw [hnext, hfirst, Hpack.encodeInt]
    simp [hlt']
  · next hge =>
    have hge' : ¬ value.val < Hpack.mask p.val := by
      have : ¬ value.val < (core.convert.num.FromU64U8.from m).val := hge
      omega
    have hfirst : (flags ||| m).val = flags.val + Hpack.mask p.val := by
      rw [UScalar.val_or, hm]
      exact or_low flags.val (Hpack.mask p.val) p.val hf hmask
    step with happ as ⟨ next, hnext ⟩
    step as ⟨ left, hleft ⟩
    step with write_loop_spec inst toList happ as ⟨ loopOut, last, hlast, hloop ⟩
    have hbyte : (UScalar.cast .U8 last).val = last.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
    step with happ as ⟨ final, hfinal ⟩
    have hend : Hpack.encodeRest last.val = [last.val] := by
      rw [Hpack.encodeRest.eq_1]
      simp [hlast]
    rw [hend, hnext, hfirst, hleft, hmax] at hloop
    rw [hfinal, hbyte, hloop, Hpack.encodeInt]
    simp [hge']

/-- Flags inside the prefix are refused, and the sink is left as it was. -/
theorem write_refuses_flags {T0 : Type} (inst : core.iter.traits.collect.Extend T0 U8)
    (out : T0) (p flags : U8) (value : U64) (hp : 1 ≤ p.val ∧ p.val ≤ 8)
    (hf : flags.val % 2 ^ p.val ≠ 0) :
    prefix_int.write inst out p flags value ⦃ r => r = (.Err .Flags, out) ⦄ := by
  unfold prefix_int.write
  step with mask_spec p hp as ⟨ r, m, hr, hm ⟩
  subst hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step as ⟨ overlap, hoverlap ⟩
  have hoverlap' : overlap.val ≠ 0 := by
    rw [hoverlap, UScalar.val_and, hm, Hpack.mask, Nat.and_two_pow_sub_one_eq_mod]
    exact hf
  have hset : (overlap != 0#u8) = true := by
    simp only [bne_iff_ne, ne_eq]
    intro h
    apply hoverlap'
    rw [h]
    rfl
  simp [hset]

/-- A width outside one through eight is refused, and the sink is left as it was. -/
theorem write_refuses_prefix {T0 : Type} (inst : core.iter.traits.collect.Extend T0 U8)
    (out : T0) (p flags : U8) (value : U64) (hp : ¬ (1 ≤ p.val ∧ p.val ≤ 8)) :
    prefix_int.write inst out p flags value = ok (.Err .Prefix, out) := by
  unfold prefix_int.write
  simp [mask_refuses p hp, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

/-- The round trip through the shipping coder (RFC 7541 section 5.1): what
`write` appends for any value, any prefix width from one to eight and any
flags above the prefix, `read` reads back as the same value, using exactly
the bytes written and whatever follows them. At most `MAX_BYTES` bytes are
written. -/
theorem write_then_read {T0 : Type} (inst : core.iter.traits.collect.Extend T0 U8)
    (toList : T0 → List Nat) (happ : Appends inst toList) (out : T0) (p flags : U8)
    (value : U64) (hp : 1 ≤ p.val ∧ p.val ≤ 8) (hf : flags.val % 2 ^ p.val = 0) :
    prefix_int.write inst out p flags value ⦃ r =>
      r.1 = .Ok () ∧
      ∃ written : Hpack.Bytes,
        toList r.2 = toList out ++ written ∧ written.length ≤ Hpack.maxBytes ∧
        ∀ (s : Slice U8) (rest : Hpack.Bytes), bytesOf s = written ++ rest →
          prefix_int.read s p ⦃ q => Agrees q (.ok (value.val, written.length)) ⦄ ⦄ := by
  step with write_spec inst toList happ out p flags value hp hf as ⟨ r, hok, hlist ⟩
  refine ⟨ hok, Hpack.encodeInt p.val flags.val value.val, hlist,
    Hpack.encode_length p.val flags.val value.val hp.1 (by unfold Hpack.intBound; scalar_tac), ?_ ⟩
  intro s rest hs
  have h := read_spec s p hp
  rwa [hs, Hpack.decode_encode p.val flags.val value.val rest hp hf
    (by unfold Hpack.intBound; scalar_tac)] at h

end HpackSourceProofs

#print axioms HpackSourceProofs.continuation_spec
#print axioms HpackSourceProofs.read_spec
#print axioms HpackSourceProofs.read_refuses_prefix
#print axioms HpackSourceProofs.write_spec
#print axioms HpackSourceProofs.write_refuses_flags
#print axioms HpackSourceProofs.write_refuses_prefix
#print axioms HpackSourceProofs.write_then_read
