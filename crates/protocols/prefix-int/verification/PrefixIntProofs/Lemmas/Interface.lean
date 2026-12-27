module

public import PrefixIntProofs.Effect.Constants
public import PrefixIntProofs.Effect.Integer.Init
public import PrefixIntProofs.Effect.PutInteger
public import PrefixInt.Facts.ProtoSpec
public import PrefixIntProofs.Lemmas.SpecFacts
public import PrefixIntProofs.Lemmas.Octets
public import PrefixIntProofs.Lemmas.PrefixSize
public import PrefixIntProofs.Lemmas.Mask
public import PrefixIntProofs.Lemmas.Reader
public import PrefixIntProofs.Lemmas.Writer

@[expose] public section

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_prefix_int
open PrefixInt
open PrefixIntFacts

namespace PrefixIntRefines

/-! ## The rest of the reader's and writer's interface -/

/-- `end`, called when the input stops: it reports `Cut` exactly when the
reader has taken octets but not decided. -/
theorem end_spec (N : PrefixSize) (p : U8) (mv : U64) (mo : Usize) (s : prefix_int.Integer)
    (done : List UInt8) (hs : Inv N p mv mo s done) :
    ∃ r, prefix_int.Integer.Insts.Fictionet_codecParseParseU64Error.end s = ok (r, s) ∧
      (r = .Ok () ∨ r = .Err .Cut) ∧
      (r = .Err .Cut ↔ (fullF s = false ∧ done ≠ [])) := by
  obtain ⟨_, _, _, hph⟩ := hs
  unfold Phased at hph
  rw [end_effect]
  cases hphase : s.phase with
  | Prefix =>
    rw [hphase] at hph
    obtain ⟨rfl, _, _⟩ := hph
    exact ⟨_, rfl, Or.inl rfl, by simp⟩
  | Rest =>
    rw [hphase] at hph
    obtain ⟨_, ⟨rs⟩⟩ := hph
    exact ⟨_, rfl, Or.inr rfl, by simp [fullF, hphase, rs.eq]⟩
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
    rw [reset_effect, hpre, hmv, hmo]
  rw [he]
  exact ⟨rfl, with_limits_spec N p hp mv mo⟩

/-- `PutInteger::size p value` is the length of the representation `new`
writes for `value`: the length of the RFC's encoding of `value`. -/
theorem size_spec (N : PrefixSize) (p : U8) (hp : p.val = N.n) (value : U64) :
    ∃ n, prefix_int.PutInteger.size p value = ok n ∧
      n.val = (rfcEncode N 0 value.val).length := by
  obtain ⟨m, q, hm⟩ := mask_spec p
  have hqq : q = p := hm.preserves (by have := N.one_le; omega) (by have := N.le_eight; omega)
  have hmv : m.val = 2 ^ N.n - 1 := by rw [hm.valEq, hqq, hp]
  obtain ⟨n, hn, hnv⟩ := put_size_effect hm.call value
  refine ⟨n, hn, ?_⟩
  have hmax : N.maxPrefix = 2 ^ N.n - 1 := rfl
  rw [hnv, hmv, putContBytes_eq_contEncode]
  by_cases hlt : value.val < 2 ^ N.n - 1
  · simp [rfcEncode, hmax, hlt]
  · simp [rfcEncode, hmax, hlt]; omega

end PrefixIntRefines
