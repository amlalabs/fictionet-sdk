module

public import PrefixIntProofs.Effect.Constants
public import PrefixIntProofs.Effect.PutInteger
public import PrefixInt.Facts.ProtoSpec
public import PrefixIntProofs.Lemmas.SpecFacts
public import PrefixIntProofs.Lemmas.Octets
public import PrefixIntProofs.Lemmas.PrefixSize
public import PrefixIntProofs.Lemmas.Mask

@[expose] public section

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_prefix_int
open PrefixInt
open PrefixIntFacts

namespace PrefixIntRefines

/-! ## The writer -/

theorem putContBytes_eq_contEncode : ∀ r : Nat, putContBytes r = contEncode r := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    by_cases h : r < 128
    · rw [putContBytes_small h, contEncode_small h]
    · rw [putContBytes_big (by omega), contEncode_big (by omega), ih (r / 128) (by omega)]

/-- The octets a writer still has to write. -/
def bytesOf (e : prefix_int.PutInteger) : List UInt8 :=
  (match e.first with
    | none => []
    | some x => [oct x]) ++
  (match e.rest with
    | none => []
    | some r => contEncode r.val)

theorem bytesOf_eq_putBytes (e : prefix_int.PutInteger) : bytesOf e = putBytes e := by
  unfold bytesOf putBytes
  cases e.rest <;> simp [putContBytes_eq_contEncode] <;> rfl

theorem bytesOf_nil (e : prefix_int.PutInteger) :
    bytesOf e = [] ↔ e.first = none ∧ e.rest = none := by
  rw [bytesOf_eq_putBytes]
  exact putBytes_nil e

theorem next_spec (e : prefix_int.PutInteger) :
    ∃ o e', prefix_int.PutInteger.next e = ok (o, e') ∧
      match o with
      | none => bytesOf e = [] ∧ bytesOf e' = []
      | some y => bytesOf e = oct y :: bytesOf e' := by
  obtain ⟨o, e', hcall, ho⟩ := put_next_effect e
  refine ⟨o, e', hcall, ?_⟩
  rw [bytesOf_eq_putBytes, bytesOf_eq_putBytes]
  exact ho

/-- One `emit` call: it writes `n` octets, the first `n` the writer still
had, no more than the buffer holds, and reports done exactly when none are
left. Calls in sequence therefore write the writer's octets in order. -/
theorem emit_spec (e : prefix_int.PutInteger) (out : Slice U8) :
    ∃ n done e' out', prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit e out =
        ok ((n, done), e', out') ∧ n.val ≤ out.val.length ∧
      out'.val.length = out.val.length ∧
      (out'.val.take n.val).map oct ++ bytesOf e' = bytesOf e ∧
      (done = true ↔ bytesOf e' = []) ∧ (n.val < out.val.length → done = true) := by
  obtain ⟨res, ho⟩ := put_emit_effect e out
  exists res.written, res.done, res.enc, res.out
  refine ⟨ho.call, ho.writtenLe, ho.lenEq, ?_⟩
  refine ⟨?_, ?_, ho.doneIfShort⟩
  · rw [bytesOf_eq_putBytes, bytesOf_eq_putBytes]; exact ho.bytesEq
  · rw [bytesOf_eq_putBytes]; exact ho.doneIff

theorem or_flags {f v n : Nat} (hf : f % 2 ^ n = 0) (hv : v < 2 ^ n) :
    f ||| v = f / 2 ^ n * 2 ^ n + v := by
  have h := Nat.div_add_mod f (2 ^ n)
  rw [hf, Nat.add_zero] at h
  conv_lhs => rw [← h]
  rw [← Nat.two_pow_add_eq_or_of_lt hv, Nat.mul_comm]

theorem new_spec (N : PrefixSize) (p : U8) (hp : p.val = N.n) (flags : U8) (value : U64) :
    (flags.val % 2 ^ N.n ≠ 0 →
      prefix_int.PutInteger.new p flags value = ok (.Err .Flags)) ∧
    (flags.val % 2 ^ N.n = 0 → ∃ e,
      prefix_int.PutInteger.new p flags value = ok (.Ok e) ∧
      bytesOf e = rfcEncode N (flags.val / 2 ^ N.n) value.val) := by
  obtain ⟨m, q, hm⟩ := mask_spec p
  have hqq : q = p := hm.preserves (by have := N.one_le; omega) (by have := N.le_eight; omega)
  have hmv : m.val = 2 ^ N.n - 1 := by rw [hm.valEq, hqq, hp]
  have hpos : 1 ≤ 2 ^ N.n := Nat.one_le_two_pow
  have hn8 : 2 ^ N.n ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) N.le_eight
  have hand : (flags &&& m).val = flags.val % 2 ^ N.n := by
    rw [UScalar.val_and, hmv, Nat.and_two_pow_sub_one_eq_mod]
  have hmax : N.maxPrefix = 2 ^ N.n - 1 := rfl
  cases put_new_effect hm.call flags value with
  | badFlags hne hcall =>
    rw [hand] at hne
    exact ⟨fun _ => hcall, fun h0 => absurd h0 hne⟩
  | fitsPrefix h0 hlt e hcall hbytes =>
    rw [hand] at h0
    rw [hmv] at hlt
    refine ⟨fun hne => absurd h0 hne, fun _ => ⟨e, hcall, ?_⟩⟩
    rw [bytesOf_eq_putBytes, hbytes]
    simp only [rfcEncode, hmax, hlt, ↓reduceIte]
    congr 1
    simp only [oct, UScalar.val_or, UScalar.cast_val_eq]
    have h256 : (2 : Nat) ^ UScalarTy.U8.numBits = 256 := rfl
    rw [h256, Nat.mod_eq_of_lt (by omega : value.val < 256)]
    rw [or_flags h0 (by omega : value.val < 2 ^ N.n)]
  | extended h0 hge e hcall hbytes =>
    rw [hand] at h0
    rw [hmv] at hge
    refine ⟨fun hne => absurd h0 hne, fun _ => ⟨e, hcall, ?_⟩⟩
    rw [bytesOf_eq_putBytes, hbytes, putContBytes_eq_contEncode]
    have hnlt : ¬ value.val < 2 ^ N.n - 1 := by omega
    simp only [rfcEncode, hmax, hnlt, ↓reduceIte, hmv]
    congr 1
    simp only [oct, UScalar.val_or]
    rw [hmv, or_flags h0 (by omega : 2 ^ N.n - 1 < 2 ^ N.n)]

/-! ## Main theorems: the writer -/

/-- Named outcome of `PutInteger::new` when the flag bits are clear of the prefix. -/
structure EncodeNewOutcome (N : PrefixSize) (p flags : U8) (value : U64)
    (e : prefix_int.PutInteger) : Prop where
  call : prefix_int.PutInteger.new p flags value = ok (.Ok e)
  allowed : EncoderMay N (flags.val / 2 ^ N.n) value.val (bytesOf e)
  minimal : IsMinimal (bytesOf e)
  bytesEq : bytesOf e = rfcEncode N (flags.val / 2 ^ N.n) value.val

theorem encode_refines_effect (N : PrefixSize) (p : U8) (hp : p.val = N.n) (flags : U8)
    (value : U64) :
    (flags.val % 2 ^ N.n ≠ 0 →
      prefix_int.PutInteger.new p flags value = ok (.Err .Flags)) ∧
    (flags.val % 2 ^ N.n = 0 → ∃ e, EncodeNewOutcome N p flags value e) := by
  obtain ⟨hbad, hgood⟩ := new_spec N p hp flags value
  refine ⟨hbad, fun h0 => ?_⟩
  obtain ⟨e, he, hb⟩ := hgood h0
  have hfit : FlagsFit N (flags.val / 2 ^ N.n) := by
    unfold FlagsFit
    have hf : flags.val < 2 ^ 8 := by have := flags.hmax; scalar_tac
    have h8 : 2 ^ 8 = 2 ^ N.n * 2 ^ (8 - N.n) := by
      rw [← Nat.pow_add]; congr 1; have := N.le_eight; omega
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← h8]
    exact hf
  obtain ⟨hmay, hmin⟩ := rfcEncode_allowed N (flags.val / 2 ^ N.n) value.val hfit
  rw [← hb] at hmay hmin
  exact ⟨e, { call := he, allowed := hmay, minimal := hmin, bytesEq := hb }⟩

/-- RFC 7541 Section 5.1, the encoder rule. -/
theorem encode_refines (N : PrefixSize) (p : U8) (hp : p.val = N.n) (flags : U8)
    (value : U64) :
    (flags.val % 2 ^ N.n ≠ 0 →
      prefix_int.PutInteger.new p flags value = ok (.Err .Flags)) ∧
    (flags.val % 2 ^ N.n = 0 → ∃ e,
      prefix_int.PutInteger.new p flags value = ok (.Ok e) ∧
      EncoderMay N (flags.val / 2 ^ N.n) value.val (bytesOf e) ∧ IsMinimal (bytesOf e) ∧
      bytesOf e = rfcEncode N (flags.val / 2 ^ N.n) value.val) := by
  obtain ⟨hbad, hgood⟩ := encode_refines_effect N p hp flags value
  refine ⟨hbad, fun h0 => ?_⟩
  obtain ⟨e, he⟩ := hgood h0
  exists e
  exact ⟨he.call, he.allowed, he.minimal, he.bytesEq⟩

/-- Named outcome of emitting a complete `PutInteger` into a sufficiently large buffer. -/
structure EmitWholeOutcome (e : prefix_int.PutInteger) (out : Slice U8)
    (n : Usize) (e' : prefix_int.PutInteger) (out' : Slice U8) : Prop where
  call : prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit e out = ok ((n, true), e', out')
  writtenLe : n.val ≤ out.val.length
  lenEq : out'.val.length = out.val.length
  written : (out'.val.take n.val).map oct = bytesOf e

theorem emit_whole_effect (e : prefix_int.PutInteger) (out : Slice U8)
    (hroom : (bytesOf e).length ≤ out.val.length) :
    ∃ n e' out', EmitWholeOutcome e out n e' out' := by
  obtain ⟨res, ho⟩ := put_emit_effect e out
  have hbytes := ho.bytesEq
  have hdoneIff := ho.doneIff
  rw [← bytesOf_eq_putBytes, ← bytesOf_eq_putBytes] at hbytes
  rw [← bytesOf_eq_putBytes] at hdoneIff
  have he' : bytesOf res.enc = [] := by
    by_cases hlt : res.written.val < out.val.length
    · exact hdoneIff.mp (ho.doneIfShort hlt)
    · have hl := congrArg List.length hbytes
      simp only [List.length_append, List.length_map, List.length_take] at hl
      have := ho.lenEq
      apply List.eq_nil_of_length_eq_zero
      omega
  have hdone : res.done = true := hdoneIff.mpr he'
  have hcall := ho.call
  rw [hdone] at hcall
  rw [he', List.append_nil] at hbytes
  exact ⟨res.written, res.enc, res.out, {
    call := hcall
    writtenLe := ho.writtenLe
    lenEq := ho.lenEq
    written := hbytes
  }⟩

/-- A buffer that holds the whole encoding gets all of it from one `emit`,
which reports done: what it writes is the allowed encoding of
`encode_refines`. -/
theorem emit_whole (e : prefix_int.PutInteger) (out : Slice U8)
    (hroom : (bytesOf e).length ≤ out.val.length) :
    ∃ n e' out', prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit e out =
        ok ((n, true), e', out') ∧ (out'.val.take n.val).map oct = bytesOf e := by
  obtain ⟨n, e', out', ho⟩ := emit_whole_effect e out hroom
  exists n, e', out'
  exact ⟨ho.call, ho.written⟩

end PrefixIntRefines
