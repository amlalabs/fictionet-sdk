module

public import FictionetProtoPrefixInt.Groups.prefix_int_PutInteger
public import FictionetProtoPrefixInt.Groups.prefix_int_PutInteger_Insts_Fictionet_codecEmitEmit_emit_loop
public import FictionetProtoPrefixInt.Groups.prefix_int_PutInteger_new
public import FictionetProtoPrefixInt.Groups.prefix_int_PutInteger_next
public import FictionetProtoPrefixInt.Groups.prefix_int_PutInteger_size_loop
public import Library
public import PrefixIntProofs.Effect.Constants
public import PrefixIntProofs.Lemmas.Octets
import all FictionetProtoPrefixInt.Groups.prefix_int_PutInteger_Insts_Fictionet_codecEmitEmit_emit_loop
import all FictionetProtoPrefixInt.Groups.prefix_int_PutInteger_new
import all FictionetProtoPrefixInt.Groups.prefix_int_PutInteger_next
import all FictionetProtoPrefixInt.Groups.prefix_int_PutInteger_size_loop

@[expose] public section

/-! # Pure effect lemmas for `PutInteger::{new, next, emit, size}`

States each writer function purely over base-128 continuation octets, with no
RFC spec imports. -/

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_prefix_int

namespace PrefixIntRefines

/-- Base-128 continuation octets of a natural number (least significant 7-bit
group first, high bit set on every octet except the last). -/
def putContBytes (r : Nat) : List UInt8 :=
  if r < 128 then [UInt8.ofNat r]
  else UInt8.ofNat (r % 128 + 128) :: putContBytes (r / 128)
termination_by r

theorem putContBytes_small {r : Nat} (h : r < 128) : putContBytes r = [UInt8.ofNat r] := by
  rw [putContBytes]; simp [h]

theorem putContBytes_big {r : Nat} (h : 128 ≤ r) :
    putContBytes r = UInt8.ofNat (r % 128 + 128) :: putContBytes (r / 128) := by
  rw [putContBytes]; simp [show ¬ r < 128 by omega]

theorem putContBytes_ne_nil (r : Nat) : putContBytes r ≠ [] := by
  by_cases h : r < 128
  · rw [putContBytes_small h]; simp
  · rw [putContBytes_big (by omega)]; simp

/-- The octets remaining in a `PutInteger`. -/
def putBytes (e : prefix_int.PutInteger) : List UInt8 :=
  (match e.first with
    | none => []
    | some x => [oct x]) ++
  (match e.rest with
    | none => []
    | some r => putContBytes r.val)

theorem putBytes_nil (e : prefix_int.PutInteger) :
    putBytes e = [] ↔ e.first = none ∧ e.rest = none := by
  unfold putBytes
  cases e.first <;> cases e.rest <;> simp [putContBytes_ne_nil]

theorem put_next_effect (e : prefix_int.PutInteger) :
    ∃ o e', prefix_int.PutInteger.next e = ok (o, e') ∧
      match o with
      | none => putBytes e = [] ∧ putBytes e' = []
      | some y => putBytes e = oct y :: putBytes e' := by
  obtain ⟨first, rest⟩ := e
  unfold prefix_int.PutInteger.next
  cases first with
  | some x =>
    refine ⟨_, _, rfl, ?_⟩
    simp [putBytes]
  | none =>
    cases rest with
    | none =>
      refine ⟨_, _, rfl, ?_⟩
      simp [putBytes]
    | some r =>
      simp only
      split
      · rename_i h
        have h' : r.val < 128 := (UScalar.lt_equiv _ _).mp h
        simp only [lift, bind_ok]
        refine ⟨_, _, rfl, ?_⟩
        simp only [putBytes, List.nil_append, List.append_nil]
        rw [putContBytes_small h']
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
        simp only [putBytes, List.nil_append]
        rw [putContBytes_big h']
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

private theorem drop_set_of_lt {α : Type} :
    ∀ (l : List α) (i n : Nat) (y : α), i < n → (l.set i y).drop n = l.drop n
  | [], _, _, _, _ => by simp
  | _ :: _, _, 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ + 1, _, _ => by simp
  | _ :: xs, i + 1, n + 1, y, h => by
    simp only [List.set_cons_succ, List.drop_succ_cons]
    exact drop_set_of_lt xs i n y (by omega)

/-- Outcome of `PutInteger::emit_loop`. -/
structure PutEmitLoopOutcome (e : prefix_int.PutInteger) (out : Slice U8) (written : Usize)
    (e' : prefix_int.PutInteger) (out' : Slice U8) (n : Usize) : Prop where
  call : prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit_loop e out written = ok (e', out', n)
  geWritten : written.val ≤ n.val
  leLen : n.val ≤ out.val.length
  lenEq : out'.val.length = out.val.length
  writtenBytes : ∃ W, out'.val.take n.val = out.val.take written.val ++ W ∧
    W.map oct ++ putBytes e' = putBytes e
  tailEq : out'.val.drop n.val = out.val.drop n.val
  doneIfShort : n.val < out.val.length → putBytes e' = []

theorem put_emit_loop_effect : ∀ (k : Nat) (e : prefix_int.PutInteger)
    (out : Slice U8) (written : Usize), written.val ≤ out.val.length →
    out.val.length - written.val = k →
    ∃ e' out' n, PutEmitLoopOutcome e out written e' out' n
  | 0, e, out, written, hle, hk => by
    have hge : ¬ written < Slice.len out := by
      intro h
      have := (UScalar.lt_equiv _ _).mp h
      simp at this
      omega
    exact ⟨e, out, written, {
      call := by
        rw [prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit_loop]
        simp only [hge, ↓reduceIte]
      geWritten := Nat.le_refl _
      leLen := hle
      lenEq := rfl
      writtenBytes := ⟨[], by simp, by simp⟩
      tailEq := rfl
      doneIfShort := fun h => absurd h (by omega)
    }⟩
  | k + 1, e, out, written, hle, hk => by
    have hlt : written.val < out.val.length := by omega
    have hlt' : written < Slice.len out := by
      apply (UScalar.lt_equiv _ _).mpr; simpa using hlt
    obtain ⟨o, e1, hn, ho⟩ := put_next_effect e
    cases o with
    | none =>
      exact ⟨e1, out, written, {
        call := by
          rw [prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit_loop]
          simp only [hlt', ↓reduceIte, hn, bind_ok]
          rfl
        geWritten := Nat.le_refl _
        leLen := hle
        lenEq := rfl
        writtenBytes := ⟨[], by simp, by simp [ho.1, ho.2]⟩
        tailEq := rfl
        doneIfShort := fun _ => ho.2
      }⟩
    | some y =>
      obtain ⟨s, hs, hsv⟩ := ok_of_spec (Slice.update_spec out written y (by simpa using hlt))
      obtain ⟨w1, hw1, hw1v⟩ := ok_of_spec (Usize.add_spec (x := written) (y := 1#usize)
        (by have := out.property; scalar_tac))
      have h1 : (1#usize).val = 1 := rfl
      rw [h1] at hw1v
      have hslen : s.val.length = out.val.length := by rw [hsv]; simp
      obtain ⟨e', out', n, hrec⟩ := put_emit_loop_effect k e1 s w1 (by omega) (by omega)
      obtain ⟨W, hW, hWb⟩ := hrec.writtenBytes
      refine ⟨e', out', n, {
        call := ?_
        geWritten := by have := hrec.geWritten; omega
        leLen := by have := hrec.leLen; omega
        lenEq := by have := hrec.lenEq; omega
        writtenBytes := ⟨y :: W, ?_, ?_⟩
        tailEq := by
          have hwlt : written.val < n.val := by have := hrec.geWritten; omega
          rw [hrec.tailEq, hsv, Slice.set_val_eq, drop_set_of_lt _ _ _ _ hwlt]
        doneIfShort := fun h => hrec.doneIfShort (by omega)
      }⟩
      · rw [prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit_loop]
        simp only [hlt', ↓reduceIte, hn, bind_ok, hw1]
        show (do
          let s ← out.update written y
          prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit_loop e1 s w1) = ok (e', out', n)
        rw [hs]
        simp only [bind_ok]
        exact hrec.call
      · rw [hW, hw1v, hsv, Slice.set_val_eq, take_set_succ _ _ _ hlt]
        simp
      · simp only [List.map_cons, List.cons_append, hWb]
        exact ho.symm

/-- Result tuple of `PutInteger::emit`. -/
structure PutEmitResult where
  written : Usize
  done : Bool
  enc : prefix_int.PutInteger
  out : Slice U8

/-- Outcome of `PutInteger::emit`. -/
structure PutEmitOutcome (e : prefix_int.PutInteger) (out : Slice U8) (res : PutEmitResult) : Prop where
  call : prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit e out =
    ok ((res.written, res.done), res.enc, res.out)
  writtenLe : res.written.val ≤ out.val.length
  lenEq : res.out.val.length = out.val.length
  bytesEq : (res.out.val.take res.written.val).map oct ++ putBytes res.enc = putBytes e
  tailEq : res.out.val.drop res.written.val = out.val.drop res.written.val
  doneIff : res.done = true ↔ putBytes res.enc = []
  doneIfShort : res.written.val < out.val.length → res.done = true

theorem put_emit_effect (e : prefix_int.PutInteger) (out : Slice U8) :
    ∃ res, PutEmitOutcome e out res := by
  obtain ⟨e', out', n, hrec⟩ := put_emit_loop_effect _ e out 0#usize (by simp) rfl
  obtain ⟨W, hW, hWb⟩ := hrec.writtenBytes
  have hd : (core.option.Option.is_none e'.first && core.option.Option.is_none e'.rest) = true ↔
      putBytes e' = [] := by
    rw [putBytes_nil]
    cases e'.first <;> cases e'.rest <;> simp [core.option.Option.is_none]
  refine ⟨{
    written := n
    done := core.option.Option.is_none e'.first && core.option.Option.is_none e'.rest
    enc := e'
    out := out'
  }, {
    call := by
      unfold prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit
      rw [hrec.call]; simp only [bind_ok]; rfl
    writtenLe := hrec.leLen
    lenEq := hrec.lenEq
    bytesEq := by rw [hW]; simpa using hWb
    tailEq := hrec.tailEq
    doneIff := hd
    doneIfShort := fun h => hd.mpr (hrec.doneIfShort h)
  }⟩

/-- Outcome of `PutInteger::new p flags value` given `mask p = ok m`. -/
inductive PutNewOutcome (p flags : U8) (value : U64) (m : U8) : Prop
  | badFlags (h : (flags &&& m).val ≠ 0)
      (call : prefix_int.PutInteger.new p flags value = ok (.Err .Flags))
  | fitsPrefix (h : (flags &&& m).val = 0) (hlt : value.val < m.val) (e : prefix_int.PutInteger)
      (call : prefix_int.PutInteger.new p flags value = ok (.Ok e))
      (bytesEq : putBytes e = [oct (flags ||| UScalar.cast .U8 value)])
  | extended (h : (flags &&& m).val = 0) (hge : m.val ≤ value.val) (e : prefix_int.PutInteger)
      (call : prefix_int.PutInteger.new p flags value = ok (.Ok e))
      (bytesEq : putBytes e = oct (flags ||| m) :: putContBytes (value.val - m.val))

theorem put_new_effect {p m : U8} (hm : prefix_int.mask p = ok m) (flags : U8) (value : U64) :
    PutNewOutcome p flags value m := by
  have hm64 : (UScalar.cast .U64 m).val = m.val := by
    rw [UScalar.cast_val_eq]
    have h64 : (2 : Nat) ^ UScalarTy.U64.numBits = 2 ^ 64 := rfl
    have hmb : m.val < 256 := by scalar_tac
    rw [h64]; exact Nat.mod_eq_of_lt (by omega)
  by_cases hfl : (flags &&& m) != 0#u8
  · have hne : (flags &&& m).val ≠ 0 := by
      intro hz
      have : flags &&& m = 0#u8 := UScalar.val_eq_imp _ _ hz
      simp [this] at hfl
    exact PutNewOutcome.badFlags hne (by
      unfold prefix_int.PutInteger.new
      simp only [hm, bind_ok, lift, hfl, ↓reduceIte])
  · have hze : (flags &&& m).val = 0 := by
      have : flags &&& m = 0#u8 := by
        simp only [bne_iff_ne, ne_eq, not_not] at hfl
        exact hfl
      rw [this]; rfl
    by_cases hlt : value < UScalar.cast .U64 m
    · have hltv : value.val < m.val := by
        have := (UScalar.lt_equiv _ _).mp hlt; rwa [hm64] at this
      have hcall : prefix_int.PutInteger.new p flags value =
          ok (.Ok (prefix_int.PutInteger.mk (some (flags ||| UScalar.cast .U8 value)) none)) := by
        unfold prefix_int.PutInteger.new
        simp only [hm, bind_ok, lift, hfl, Bool.false_eq_true, ↓reduceIte, hlt]
      exact PutNewOutcome.fitsPrefix hze hltv _ hcall (by simp [putBytes])
    · have hgev : m.val ≤ value.val := by
        rw [← hm64]; exact Nat.le_of_not_lt (fun h => hlt ((UScalar.lt_equiv _ _).mpr h))
      obtain ⟨r, hr, hrv⟩ := ok_of_spec (U64.sub_spec (x := value) (y := UScalar.cast .U64 m)
        (by rw [hm64]; exact hgev))
      have hcall : prefix_int.PutInteger.new p flags value =
          ok (.Ok (prefix_int.PutInteger.mk (some (flags ||| m)) (some r))) := by
        unfold prefix_int.PutInteger.new
        simp only [hm, bind_ok, lift, hfl, Bool.false_eq_true, ↓reduceIte, hlt, hr]
      exact PutNewOutcome.extended hze hgev _ hcall (by
        simp only [putBytes, List.singleton_append, hrv.1, hm64])

theorem put_size_loop_effect : ∀ (m : Nat) (r : U64) (k : Usize), r.val < 128 ^ (m + 1) →
    k.val + m ≤ Usize.max →
    ∃ n, prefix_int.PutInteger.size_loop r k = ok n ∧
      n.val + 1 = k.val + (putContBytes r.val).length
  | 0, r, k, h, _ => by
    rw [prefix_int.PutInteger.size_loop]
    have hlt : ¬ r ≥ 128#u64 := by
      intro hge
      have := (UScalar.le_equiv _ _).mp hge
      simp at this h
      omega
    simp only [hlt, ↓reduceIte]
    refine ⟨k, rfl, ?_⟩
    rw [putContBytes_small (by simpa using h)]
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
      rw [putContBytes_small hr]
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
      obtain ⟨n, hn, hnv⟩ := put_size_loop_effect m i k1 (by
          rw [hiv, show (2 : Nat) ^ 7 = 128 from rfl, Nat.div_lt_iff_lt_mul (by decide)]
          rw [Nat.pow_succ] at h
          exact h)
        (by omega)
      refine ⟨n, hn, ?_⟩
      rw [putContBytes_big (by omega), hnv, hk1v, hiv]
      simp only [List.length_cons, show (2 : Nat) ^ 7 = 128 from rfl]
      omega

theorem put_size_effect {p m : U8} (hm : prefix_int.mask p = ok m) (value : U64) :
    ∃ n, prefix_int.PutInteger.size p value = ok n ∧
      n.val = if value.val < m.val then 1 else 1 + (putContBytes (value.val - m.val)).length := by
  have hm64 : (UScalar.cast .U64 m).val = m.val := by
    rw [UScalar.cast_val_eq]
    have h64 : (2 : Nat) ^ UScalarTy.U64.numBits = 2 ^ 64 := rfl
    have hmb : m.val < 256 := by scalar_tac
    rw [h64]; exact Nat.mod_eq_of_lt (by omega)
  by_cases hlt : value < UScalar.cast .U64 m
  · have hltv : value.val < m.val := by
      have := (UScalar.lt_equiv _ _).mp hlt; rwa [hm64] at this
    refine ⟨1#usize, ?_, by simp [hltv]⟩
    unfold prefix_int.PutInteger.size
    simp only [hm, bind_ok, lift, hlt, ↓reduceIte]
  · have hgev : m.val ≤ value.val := by
      rw [← hm64]; exact Nat.le_of_not_lt (fun h => hlt ((UScalar.lt_equiv _ _).mpr h))
    obtain ⟨r, hr, hrv⟩ := ok_of_spec (U64.sub_spec (x := value) (y := UScalar.cast .U64 m)
      (by rw [hm64]; exact hgev))
    obtain ⟨n, hn, hnv⟩ := put_size_loop_effect 9 r 2#usize (by
        have : r.val ≤ value.val := by rw [hrv.1]; omega
        have h64 : value.val < 2 ^ 64 := by scalar_tac
        have : (2 : Nat) ^ 64 < 128 ^ 10 := by decide
        omega)
      (by have : (2#usize).val = 2 := rfl; rw [this]; scalar_tac)
    refine ⟨n, ?_, ?_⟩
    · unfold prefix_int.PutInteger.size
      simp only [hm, bind_ok, lift, hlt, ↓reduceIte, hr, hn]
    · have hnlt : ¬ value.val < m.val := by omega
      simp only [hnlt, ↓reduceIte]
      rw [hrv.1, hm64] at hnv
      have : (2#usize).val = 2 := rfl
      rw [this] at hnv
      omega

end PrefixIntRefines
