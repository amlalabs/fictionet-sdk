module

public import FictionetProtoPrefixInt.Groups.prefix_int_PutInteger
public import FictionetProtoPrefixInt.Groups.prefix_int_PutInteger_Insts_Fictionet_codecEmitEmit_emit_loop
public import FictionetProtoPrefixInt.Groups.prefix_int_PutInteger_new
public import FictionetProtoPrefixInt.Groups.prefix_int_PutInteger_next
public import Library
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


/-- The octets a writer still has to write. -/
def bytesOf (e : prefix_int.PutInteger) : List UInt8 :=
  (match e.first with
    | none => []
    | some x => [oct x]) ++
  (match e.rest with
    | none => []
    | some r => contEncode r.val)

theorem bytesOf_nil (e : prefix_int.PutInteger) :
    bytesOf e = [] ↔ e.first = none ∧ e.rest = none := by
  unfold bytesOf
  cases e.first <;> cases e.rest <;> simp [contEncode_ne_nil]

theorem next_spec (e : prefix_int.PutInteger) :
    ∃ o e', prefix_int.PutInteger.next e = ok (o, e') ∧
      match o with
      | none => bytesOf e = [] ∧ bytesOf e' = []
      | some y => bytesOf e = oct y :: bytesOf e' := by
  obtain ⟨first, rest⟩ := e
  unfold prefix_int.PutInteger.next
  cases first with
  | some x =>
    refine ⟨_, _, rfl, ?_⟩
    simp [bytesOf]
  | none =>
    cases rest with
    | none =>
      refine ⟨_, _, rfl, ?_⟩
      simp [bytesOf]
    | some r =>
      simp only
      split
      · rename_i h
        have h' : r.val < 128 := (UScalar.lt_equiv _ _).mp h
        simp only [lift, bind_ok]
        refine ⟨_, _, rfl, ?_⟩
        simp only [bytesOf, List.nil_append, List.append_nil]
        rw [contEncode_small h']
        congr 1
        simp only [oct, UScalar.cast_val_eq]
        congr 1
        have : (2 : Nat) ^ UScalarTy.U8.numBits = 256 := rfl
        rw [this]; omega
      · rename_i h
        have h' : 128 ≤ r.val := Nat.le_of_not_lt (fun hl => h ((UScalar.lt_equiv _ _).mpr hl))
        obtain ⟨i, hi, hiv, _⟩ := ok_of_spec (U64.ShiftRight_IScalar_spec r 7#i32
          (by decide) (by decide))
        simp only [hi, bind_ok, lift]
        refine ⟨_, _, rfl, ?_⟩
        simp only [bytesOf, List.nil_append]
        rw [contEncode_big h']
        have h7 : (7#i32).toNat = 7 := rfl
        rw [h7, Nat.shiftRight_eq_div_pow] at hiv
        rw [hiv]
        congr 1
        simp only [oct, UScalar.val_or, UScalar.cast_val_eq, UScalar.val_and]
        congr 1
        have h127 : (127#u64).val = 2 ^ 7 - 1 := rfl
        have h128 : (128#u8).val = 2 ^ 7 := rfl
        have h256 : (2 : Nat) ^ UScalarTy.U8.numBits = 256 := rfl
        rw [h127, h128, h256, Nat.and_two_pow_sub_one_eq_mod]
        have hlt : r.val % 2 ^ 7 < 2 ^ 7 := Nat.mod_lt _ (by decide)
        rw [Nat.mod_eq_of_lt (by omega : r.val % 2 ^ 7 < 256),
          Nat.or_two_pow_eq_add_of_lt hlt]
        rfl

theorem emit_loop_spec : ∀ (k : Nat) (e : prefix_int.PutInteger)
    (out : Slice U8) (written : Usize), written.val ≤ out.val.length →
    out.val.length - written.val = k →
    ∃ e' out' n, prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit_loop e out written =
        ok (e', out', n) ∧ written.val ≤ n.val ∧ n.val ≤ out.val.length ∧
      out'.val.length = out.val.length ∧
      (∃ W, out'.val.take n.val = out.val.take written.val ++ W ∧
        W.map oct ++ bytesOf e' = bytesOf e) ∧
      (n.val < out.val.length → bytesOf e' = []) := by
  intro k
  induction k with
  | zero =>
    intro e out written hle hk
    rw [prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit_loop]
    have : ¬ written < Slice.len out := by
      intro h
      have := (UScalar.lt_equiv _ _).mp h
      simp at this
      omega
    simp only [this, ↓reduceIte]
    exact ⟨e, out, written, rfl, Nat.le_refl _, hle, rfl, ⟨[], by simp, by simp⟩,
      fun h => absurd h (by omega)⟩
  | succ k ih =>
    intro e out written hle hk
    have hlt : written.val < out.val.length := by omega
    rw [prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit_loop]
    have hlt' : written < Slice.len out := by
      apply (UScalar.lt_equiv _ _).mpr; simpa using hlt
    obtain ⟨o, e1, hn, ho⟩ := next_spec e
    simp only [hlt', ↓reduceIte, hn, bind_ok]
    cases o with
    | none =>
      obtain ⟨h1, h2⟩ := ho
      exact ⟨e1, out, written, rfl, Nat.le_refl _, hle, rfl, ⟨[], by simp, by simp [h1, h2]⟩,
        fun _ => h2⟩
    | some y =>
      obtain ⟨s, hs, hsv⟩ := ok_of_spec (Slice.update_spec out written y (by simpa using hlt))
      obtain ⟨w1, hw1, hw1v⟩ := ok_of_spec (Usize.add_spec (x := written) (y := 1#usize)
        (by have := out.property; scalar_tac))
      have h1 : (1#usize).val = 1 := rfl
      rw [h1] at hw1v
      simp only [hw1, bind_ok]
      have hslen : s.val.length = out.val.length := by rw [hsv]; simp
      obtain ⟨e', out', n, hloop, hn1, hn2, hlen, ⟨W, hW, hWb⟩, hdone⟩ :=
        ih e1 s w1 (by omega) (by omega)
      refine ⟨e', out', n, ?_, by omega, by omega, by omega, ⟨y :: W, ?_, ?_⟩, ?_⟩
      · show (do let s ← out.update written y; prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit_loop e1 s w1) = ok (e', out', n)
        rw [hs]; simp only [bind_ok]; exact hloop
      · rw [hW, hw1v, hsv, Slice.set_val_eq, take_set_succ _ _ _ hlt]
        simp
      · simp only [List.map_cons, List.cons_append, hWb]
        exact ho.symm
      · intro h; exact hdone (by omega)

/-- One `emit` call: it writes `n` octets, the first `n` the writer still
had, no more than the buffer holds, and reports done exactly when none are
left. Calls in sequence therefore write the writer's octets in order. -/
theorem emit_spec (e : prefix_int.PutInteger) (out : Slice U8) :
    ∃ n done e' out', prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit e out =
        ok ((n, done), e', out') ∧ n.val ≤ out.val.length ∧
      out'.val.length = out.val.length ∧
      (out'.val.take n.val).map oct ++ bytesOf e' = bytesOf e ∧
      (done = true ↔ bytesOf e' = []) ∧ (n.val < out.val.length → done = true) := by
  obtain ⟨e', out', n, hloop, _, hn2, hlen, ⟨W, hW, hWb⟩, hdone⟩ :=
    emit_loop_spec _ e out 0#usize (by simp) rfl
  have hd : (core.option.Option.is_none e'.first && core.option.Option.is_none e'.rest) = true ↔
      bytesOf e' = [] := by
    rw [bytesOf_nil]
    cases e'.first <;> cases e'.rest <;> simp [core.option.Option.is_none]
  refine ⟨n, _, e', out', ?_, hn2, hlen, ?_, hd, fun h => hd.mpr (hdone h)⟩
  · unfold prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit
    rw [hloop]; simp only [bind_ok]; rfl
  · rw [hW]; simpa using hWb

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
  obtain ⟨m, q, hm, hqp, hmval⟩ := mask_spec p
  have hqq : q = p := hqp (by have := N.one_le; omega) (by have := N.le_eight; omega)
  have hmv : m.val = 2 ^ N.n - 1 := by rw [hmval, hqq, hp]
  have hpos : 1 ≤ 2 ^ N.n := Nat.one_le_two_pow
  have hn8 : 2 ^ N.n ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) N.le_eight
  have hand : (flags &&& m).val = flags.val % 2 ^ N.n := by
    rw [UScalar.val_and, hmv, Nat.and_two_pow_sub_one_eq_mod]
  unfold prefix_int.PutInteger.new
  simp only [hm, bind_ok, lift]
  constructor
  · intro hne
    have : (flags &&& m) ≠ 0#u8 := by
      intro h; apply hne; rw [← hand, h]; rfl
    simp [this]
  · intro h0
    have : (flags &&& m) = 0#u8 := by
      apply UScalar.eq_imp; rw [hand, h0]; rfl
    simp only [this, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hm64 : (UScalar.cast .U64 m).val = 2 ^ N.n - 1 := by
      rw [UScalar.cast_val_eq, hmv]
      exact Nat.mod_eq_of_lt (by
        have : (2 : Nat) ^ UScalarTy.U64.numBits = 2 ^ 64 := rfl
        rw [this]
        have : (2 : Nat) ^ 8 < 2 ^ 64 := by decide
        omega)
    split
    · rename_i hlt
      have hlt' : value.val < 2 ^ N.n - 1 := by
        have := (UScalar.lt_equiv _ _).mp hlt; rwa [hm64] at this
      refine ⟨_, rfl, ?_⟩
      have hmax : N.maxPrefix = 2 ^ N.n - 1 := rfl
      simp only [bytesOf, rfcEncode, hmax, hlt', ↓reduceIte, List.append_nil]
      congr 1
      simp only [oct, UScalar.val_or, UScalar.cast_val_eq]
      have h256 : (2 : Nat) ^ UScalarTy.U8.numBits = 256 := rfl
      rw [h256, Nat.mod_eq_of_lt (by omega : value.val < 256)]
      rw [or_flags h0 (by omega : value.val < 2 ^ N.n)]
    · rename_i hlt
      have hge : 2 ^ N.n - 1 ≤ value.val := by
        rw [← hm64]; exact Nat.le_of_not_lt (fun h => hlt ((UScalar.lt_equiv _ _).mpr h))
      obtain ⟨r, hr, hrv⟩ := ok_of_spec (U64.sub_spec (x := value) (y := UScalar.cast .U64 m)
        (by rw [hm64]; exact hge))
      simp only [hr, bind_ok]
      refine ⟨_, rfl, ?_⟩
      have hmax : N.maxPrefix = 2 ^ N.n - 1 := rfl
      have hnlt : ¬ value.val < 2 ^ N.n - 1 := by omega
      simp only [bytesOf, rfcEncode, hmax, hnlt, ↓reduceIte, List.singleton_append]
      rw [hrv.1, hm64]
      congr 1
      simp only [oct, UScalar.val_or]
      rw [hmv, or_flags h0 (by omega : 2 ^ N.n - 1 < 2 ^ N.n)]

/-! ## Main theorems: the writer -/

/-- RFC 7541 Section 5.1, the encoder rule. `PutInteger::new p flags value`
for prefix size `N` (`p = N`), with the enclosing representation's bits
`flags` in place above the prefix, refuses flags that overlap the prefix.
Otherwise the octets it writes (`bytesOf`, which `emit_spec` shows any
sequence of `emit` calls writes in order) are an encoding `EncoderMay`
allows for `value` with flag bits `flags / 2^N`, in minimal form: the RFC's
own encoding. -/
theorem encode_refines (N : PrefixSize) (p : U8) (hp : p.val = N.n) (flags : U8)
    (value : U64) :
    (flags.val % 2 ^ N.n ≠ 0 →
      prefix_int.PutInteger.new p flags value = ok (.Err .Flags)) ∧
    (flags.val % 2 ^ N.n = 0 → ∃ e,
      prefix_int.PutInteger.new p flags value = ok (.Ok e) ∧
      EncoderMay N (flags.val / 2 ^ N.n) value.val (bytesOf e) ∧ IsMinimal (bytesOf e) ∧
      bytesOf e = rfcEncode N (flags.val / 2 ^ N.n) value.val) := by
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
  exact ⟨e, he, hmay, hmin, hb⟩

/-- A buffer that holds the whole encoding gets all of it from one `emit`,
which reports done: what it writes is the allowed encoding of
`encode_refines`. -/
theorem emit_whole (e : prefix_int.PutInteger) (out : Slice U8)
    (hroom : (bytesOf e).length ≤ out.val.length) :
    ∃ n e' out', prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit e out =
        ok ((n, true), e', out') ∧ (out'.val.take n.val).map oct = bytesOf e := by
  obtain ⟨n, done, e', out', h, hn, hlen, hw, hd, hdone⟩ := emit_spec e out
  have he' : bytesOf e' = [] := by
    by_cases hlt : n.val < out.val.length
    · exact hd.mp (hdone hlt)
    · have hl := congrArg List.length hw
      simp only [List.length_append, List.length_map, List.length_take] at hl
      apply List.eq_nil_of_length_eq_zero
      omega
  have : done = true := hd.mpr he'
  subst this
  refine ⟨n, e', out', h, ?_⟩
  rw [he', List.append_nil] at hw
  exact hw

end PrefixIntRefines
