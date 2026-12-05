module

public import FictionetProtoPrefixInt.Groups.prefix_int_Integer
public import FictionetProtoPrefixInt.Groups.prefix_int_Integer_Insts_Fictionet_codecParseParseU64Error_end
public import FictionetProtoPrefixInt.Groups.prefix_int_Integer_Insts_Fictionet_codecParseParseU64Error_reset
public import FictionetProtoPrefixInt.Groups.prefix_int_Integer_with_limits
public import FictionetProtoPrefixInt.Groups.prefix_int_PutInteger_size_loop
public import Library
public import Driver
public import PrefixInt.Facts.ProtoSpec
public import PrefixIntProofs.Lemmas.SpecFacts
public import PrefixIntProofs.Lemmas.Octets
public import PrefixIntProofs.Lemmas.PrefixSize
public import PrefixIntProofs.Lemmas.Mask
public import PrefixIntProofs.Lemmas.Reader

@[expose] public section

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_prefix_int
open CodecInputProofs
open PrefixInt
open PrefixIntFacts

namespace PrefixIntRefines

/-! ## The rest of the reader's and writer's interface -/

/-- `end`, called when the input stops: it reports `Cut` exactly when the
reader has taken octets but not decided, which is when `decode_refines`
says the decoder rule asks for more octets of a representation already
begun. Otherwise it reports success, and it never changes the reader. -/
theorem end_spec (N : PrefixSize) (p : U8) (mv : U64) (mo : Usize) (s : prefix_int.Integer)
    (done : List UInt8) (hs : Inv N p mv mo s done) :
    ∃ r, prefix_int.Integer.Insts.Fictionet_codecParseParseU64Error.end s = ok (r, s) ∧
      (r = .Ok () ∨ r = .Err .Cut) ∧
      (r = .Err .Cut ↔ (fullF s = false ∧ done ≠ [])) := by
  obtain ⟨_, _, _, hph⟩ := hs
  unfold Phased at hph
  unfold prefix_int.Integer.Insts.Fictionet_codecParseParseU64Error.end
  cases hphase : s.phase with
  | Prefix =>
    rw [hphase] at hph
    obtain ⟨rfl, _, _⟩ := hph
    exact ⟨_, rfl, Or.inl rfl, by simp⟩
  | Rest =>
    rw [hphase] at hph
    obtain ⟨_, b, cs, rfl, _⟩ := hph
    exact ⟨_, rfl, Or.inr rfl, by simp [fullF, hphase]⟩
  | Done =>
    exact ⟨_, rfl, Or.inl rfl, by simp [fullF, hphase]⟩

/-- `reset` gives a fresh reader with the same prefix size and limits: the
state `decode_refines` starts from. -/
theorem reset_spec (N : PrefixSize) (p : U8) (hp : p.val = N.n) (mv : U64) (mo : Usize)
    (s : prefix_int.Integer) (done : List UInt8) (hs : Inv N p mv mo s done) :
    prefix_int.Integer.Insts.Fictionet_codecParseParseU64Error.reset s =
        prefix_int.Integer.with_limits p mv mo ∧
      ∃ s0, prefix_int.Integer.Insts.Fictionet_codecParseParseU64Error.reset s = ok s0 ∧
        Inv N p mv mo s0 [] := by
  obtain ⟨hpre, hmv, hmo, _⟩ := hs
  have he : prefix_int.Integer.Insts.Fictionet_codecParseParseU64Error.reset s =
      prefix_int.Integer.with_limits p mv mo := by
    unfold prefix_int.Integer.Insts.Fictionet_codecParseParseU64Error.reset
    rw [hpre, hmv, hmo]
  rw [he]
  exact ⟨rfl, with_limits_spec N p hp mv mo⟩

theorem size_loop_spec : ∀ (m : Nat) (r : U64) (k : Usize), r.val < 128 ^ (m + 1) →
    k.val + m ≤ Usize.max →
    ∃ n, prefix_int.PutInteger.size_loop r k = ok n ∧
      n.val + 1 = k.val + (contEncode r.val).length
  | 0, r, k, h, _ => by
    rw [prefix_int.PutInteger.size_loop]
    have hlt : ¬ r ≥ 128#u64 := by
      intro hge
      have := (UScalar.le_equiv _ _).mp hge
      simp at this h
      omega
    simp only [hlt, ↓reduceIte]
    refine ⟨k, rfl, ?_⟩
    rw [contEncode_small (by simpa using h)]
    simp
  | m + 1, r, k, h, hk => by
    rw [prefix_int.PutInteger.size_loop]
    by_cases hr : r.val < 128
    · have hlt : ¬ r ≥ 128#u64 := by
        intro hge
        have := (UScalar.le_equiv _ _).mp hge
        simp at this
        omega
      simp only [hlt, ↓reduceIte]
      refine ⟨k, rfl, ?_⟩
      rw [contEncode_small hr]
      simp
    · have hge : r ≥ 128#u64 := by
        apply (UScalar.le_equiv _ _).mpr
        simp
        omega
      simp only [hge, ↓reduceIte]
      obtain ⟨i, hi, hiv, _⟩ := ok_of_spec (U64.ShiftRight_IScalar_spec r 7#i32
        (by decide) (by decide))
      have h7 : (7#i32).toNat = 7 := rfl
      rw [h7, Nat.shiftRight_eq_div_pow] at hiv
      obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec (Usize.add_spec (x := k) (y := 1#usize)
        (by scalar_tac))
      have h1 : (1#usize).val = 1 := rfl
      rw [h1] at hk1v
      simp only [hi, hk1, bind_ok]
      obtain ⟨n, hn, hnv⟩ := size_loop_spec m i k1 (by
          rw [hiv, show (2 : Nat) ^ 7 = 128 from rfl, Nat.div_lt_iff_lt_mul (by decide)]
          rw [Nat.pow_succ] at h
          exact h)
        (by omega)
      refine ⟨n, hn, ?_⟩
      rw [contEncode_big (by omega), hnv, hk1v, hiv]
      simp only [List.length_cons, show (2 : Nat) ^ 7 = 128 from rfl]
      omega

/-- `PutInteger::size p value` is the length of the representation `new`
writes for `value`: the length of the RFC's encoding of `value`. -/
theorem size_spec (N : PrefixSize) (p : U8) (hp : p.val = N.n) (value : U64) :
    ∃ n, prefix_int.PutInteger.size p value = ok n ∧
      n.val = (rfcEncode N 0 value.val).length := by
  obtain ⟨m, q, hm, hqp, hmval⟩ := mask_spec p
  have hqq : q = p := hqp (by have := N.one_le; omega) (by have := N.le_eight; omega)
  have hmv : m.val = 2 ^ N.n - 1 := by rw [hmval, hqq, hp]
  have hn8 : 2 ^ N.n ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) N.le_eight
  have hm64 : (UScalar.cast .U64 m).val = 2 ^ N.n - 1 := by
    rw [UScalar.cast_val_eq, hmv]
    exact Nat.mod_eq_of_lt (by
      have : (2 : Nat) ^ UScalarTy.U64.numBits = 2 ^ 64 := rfl
      rw [this]
      have : (2 : Nat) ^ 8 < 2 ^ 64 := by decide
      omega)
  have hmax : N.maxPrefix = 2 ^ N.n - 1 := rfl
  unfold prefix_int.PutInteger.size
  simp only [hm, bind_ok, lift]
  split
  · rename_i hlt
    have hlt' : value.val < 2 ^ N.n - 1 := by
      have := (UScalar.lt_equiv _ _).mp hlt; rwa [hm64] at this
    refine ⟨_, rfl, ?_⟩
    simp [rfcEncode, hmax, hlt']
  · rename_i hlt
    have hge : 2 ^ N.n - 1 ≤ value.val := by
      rw [← hm64]; exact Nat.le_of_not_lt (fun h => hlt ((UScalar.lt_equiv _ _).mpr h))
    obtain ⟨r, hr, hrv⟩ := ok_of_spec (U64.sub_spec (x := value) (y := UScalar.cast .U64 m)
      (by rw [hm64]; exact hge))
    simp only [hr, bind_ok]
    have hv := value.hmax
    obtain ⟨n, hn, hnv⟩ := size_loop_spec 9 r 2#usize (by
        have : r.val ≤ value.val := by rw [hrv.1]; omega
        have h64 : value.val < 2 ^ 64 := by scalar_tac
        have : (2 : Nat) ^ 64 < 128 ^ 10 := by decide
        omega)
      (by have : (2#usize).val = 2 := rfl; rw [this]; scalar_tac)
    refine ⟨n, hn, ?_⟩
    have hnlt : ¬ value.val < 2 ^ N.n - 1 := by omega
    simp only [rfcEncode, hmax, hnlt, ↓reduceIte, List.length_cons]
    rw [hrv.1, hm64] at hnv
    have : (2#usize).val = 2 := rfl
    rw [this] at hnv
    omega

end PrefixIntRefines
