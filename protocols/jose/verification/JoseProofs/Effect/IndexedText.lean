module

public import FictionetProtoJose.Groups.indexed_utf8_eq_loop
public import FictionetProtoJose.Groups.indexed_utf8_width
public import JsonProofs.Lemmas.EncoderUtf8
public import JsonProofs.Lemmas.NameComparison
public import Jose.Facts.ProtoSpec
import all JsonProofs.Lemmas.EncoderUtf8
public import FictionetProtoJose.Groups.indexed_text_eq_loop
public import FictionetProtoJose.Groups.indexed_copy_utf8_loop
public import FictionetProtoJose.Groups.indexed_put_utf8
import all FictionetProtoJose.Groups.indexed_copy_utf8_loop
import all FictionetProtoJose.Groups.indexed_put_utf8
import all FictionetProtoJose.Groups.indexed_text_eq_loop
import all FictionetProtoJose.Groups.indexed_utf8_eq_loop
import all FictionetProtoJose.Groups.indexed_utf8_width
import all FictionetProtoJson.Groups.lex_byte
import all FictionetProtoJson.Groups.string_scalar

/-!
# The indexed adapter reads strings with the JSON decoder

`text_eq` and `copy_utf8` read the body of a JSON string with the JSON
crate's own character decoder (`string_scalar`, which is `lex.decode_scalar`)
up to the closing quote, the walk `protocols/json` describes with
`NameScalars`. `put_utf8` writes a character's UTF-8 encoding.

* `put_utf8_spec`: `put_utf8` writes `utf8Bytes` of the scalar at `pos`
  when the output has room, and refuses otherwise.
* `text_eq_spec`: on a string body whose characters are `chars`,
  `text_eq` is the comparison of their UTF-8 octets with the expected
  octets.
* `copy_utf8_spec`: on such a body, `copy_utf8` writes their UTF-8 octets
  when the output has room, and refuses otherwise.
* `textOctets`: those octets are the UTF-8 encoding `JoseProtoSpec.utf8`
  of the string the characters form.
-/

@[expose] public section

open Aeneas Aeneas.Std Result fictionet_proto_jose
open JsonProtoSpec.Runtime (utf8Bytes)
open JsonProtoSpec (NameScalars)

namespace JoseIndexedText

/-- The UTF-8 octets of a sequence of characters. -/
def charsOctets (chars : List Char) : List U8 := chars.flatMap fun c => utf8Bytes c.toNat

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem or_val (left right : U8) : (left ||| right).val = left.val ||| right.val := by
  change (left.bv ||| right.bv).toNat = _
  simp

private theorem and_val (left right : U32) : (left &&& right).val = left.val &&& right.val := by
  change (left.bv &&& right.bv).toNat = _
  simp

private theorem cast_val {x : U32} (small : x.val < 256) : (UScalar.cast .U8 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt small

private theorem lead_or (lead : Nat) (bits : Nat) (x : Nat) (small : x < 2 ^ bits) :
    2 ^ bits * lead ||| x = 2 ^ bits * lead + x :=
  (Nat.two_pow_add_eq_or_of_lt small lead).symm

private theorem shift_val (scalar : U32) (shift : I32) (nonneg : 0 ≤ shift.val)
    (small : shift.val < 32) :
    ∃ shifted, scalar >>> shift = ok shifted ∧ shifted.val = scalar.val / 2 ^ shift.toNat := by
  obtain ⟨shifted, run, value, _⟩ := ok_of_spec (U32.ShiftRight_IScalar_spec scalar shift nonneg small)
  exact ⟨shifted, run, by rw [value, Nat.shiftRight_eq_div_pow]⟩

private theorem low_val (x : U32) : (x &&& 63#u32).val = x.val % 64 := by
  rw [and_val]
  exact Nat.and_two_pow_sub_one_eq_mod _ 6

/-- The octet values of `utf8Bytes`. -/
theorem utf8Bytes_vals (s : Nat) :
    (utf8Bytes s).map UScalar.val =
      if s ≤ 127 then [s % 256]
      else if s ≤ 2047 then [(192 + s / 64) % 256, (128 + s % 64) % 256]
      else if s ≤ 65535 then
        [(224 + s / 4096) % 256, (128 + s / 64 % 64) % 256, (128 + s % 64) % 256]
      else [(240 + s / 262144) % 256, (128 + s / 4096 % 64) % 256,
        (128 + s / 64 % 64) % 256, (128 + s % 64) % 256] := by
  unfold utf8Bytes
  split
  · simp [JsonProtoSpec.Runtime.octet, U8.ofNatCore_val_eq]
  · split
    · simp [JsonProtoSpec.Runtime.octet, JsonProtoSpec.Runtime.continuations, JsonProtoSpec.Runtime.continuation, U8.ofNatCore_val_eq]
    · split
      · simp [JsonProtoSpec.Runtime.octet, JsonProtoSpec.Runtime.continuations, JsonProtoSpec.Runtime.continuation, U8.ofNatCore_val_eq]
      · simp [JsonProtoSpec.Runtime.octet, JsonProtoSpec.Runtime.continuations, JsonProtoSpec.Runtime.continuation, U8.ofNatCore_val_eq]

theorem utf8Bytes_length (s : Nat) :
    (utf8Bytes s).length = if s < 128 then 1 else if s < 2048 then 2 else if s < 65536 then 3 else 4 := by
  have := congrArg List.length (utf8Bytes_vals s)
  rw [List.length_map] at this
  rw [this]
  split <;> split <;> (try split) <;> (try split) <;> (try split) <;> simp_all <;> omega

private theorem map_val_inj : ∀ {a b : List U8}, a.map UScalar.val = b.map UScalar.val → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [UScalar.eq_of_val_eq h.1, map_val_inj h.2]

/-- Writing `bytes` one octet at a time from `pos`. -/
def setRun : List U8 → Nat → List U8 → List U8
  | l, _, [] => l
  | l, p, b :: bs => setRun (l.set p b) (p + 1) bs

theorem setRun_eq (l : List U8) (p : Nat) (bytes : List U8) (room : p + bytes.length ≤ l.length) :
    setRun l p bytes = l.take p ++ bytes ++ l.drop (p + bytes.length) := by
  induction bytes generalizing l p with
  | nil => simp [setRun]
  | cons b bs ih =>
    simp only [List.length_cons] at room
    simp only [setRun]
    rw [ih (l.set p b) (p + 1) (by simp; omega)]
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_append, List.getElem?_take, List.getElem?_drop, List.getElem?_set,
      List.length_append, List.length_take, List.length_set, List.length_cons]
    grind

private theorem update_ok (v : Slice U8) (i : Usize) (x : U8) (h : i.val < v.val.length) :
    ∃ w, v.update i x = ok w ∧ w.val = v.val.set i.val x := by
  refine ⟨Slice.from (v.val.set i.val x) (by have := v.property; simp [*]), ?_, Slice.from_val _ _⟩
  simp [Slice.update, List.getElem?_eq_getElem h]

/-- What `put_utf8` does: write the UTF-8 octets of `s` at `pos` when they
fit, else refuse with `Capacity` and leave the output alone. -/
def PutUtf8 (output : Slice U8) (pos : Usize) (s : Nat) :
    core.result.Result Usize fictionet_proto_jose.Error → Slice U8 → Prop
  | .Ok after, out => after.val = pos.val + (utf8Bytes s).length ∧
      pos.val + (utf8Bytes s).length ≤ output.val.length ∧
      out.val = output.val.take pos.val ++ utf8Bytes s ++
        output.val.drop (pos.val + (utf8Bytes s).length)
  | .Err e, out => e = .Capacity ∧ output.val.length < pos.val + (utf8Bytes s).length ∧ out = output

private theorem plus (x : Usize) (k : Usize) (fits : x.val + k.val ≤ Usize.max) :
    ∃ y : Usize, x + k = ok y ∧ y.val = x.val + k.val := by
  obtain ⟨y, run, value⟩ := ok_of_spec (Usize.add_spec (x := x) (y := k) (by scalar_tac))
  exact ⟨y, run, value⟩

private theorem room_of (output : Slice U8) (pos : Usize) (inside : pos.val ≤ output.val.length) :
    ∃ d : Usize, Slice.len output - pos = ok d ∧ d.val = output.val.length - pos.val := by
  obtain ⟨d, run, value, _⟩ := ok_of_spec (Usize.sub_spec (x := Slice.len output) (y := pos) (by
    rw [Slice.len_val]; exact inside))
  exact ⟨d, run, by rw [value, Slice.len_val]⟩

private theorem bytes_eq {bytes : List U8} {vals : List Nat} (s : Nat)
    (hv : (utf8Bytes s).map UScalar.val = vals) (hb : bytes.map UScalar.val = vals) :
    utf8Bytes s = bytes := map_val_inj (hv.trans hb.symm)

private theorem lead_byte (lead : U8) (x : U32) (bits k : Nat) (hlead : lead.val = 2 ^ bits * k)
    (small : x.val < 2 ^ bits) (fits : x.val < 256) :
    (lead ||| UScalar.cast .U8 x).val = lead.val + x.val := by
  rw [or_val, cast_val fits, hlead, lead_or _ _ _ small]

private theorem cont_byte (x : U32) :
    (128#u8 ||| UScalar.cast .U8 (x &&& 63#u32)).val = 128 + x.val % 64 := by
  have low := low_val x
  have small : (x &&& 63#u32).val < 2 ^ 6 := by rw [low]; omega
  rw [lead_byte 128#u8 _ 6 2 (by decide) small (by omega), low]
  rfl

private theorem shifted (scalar : U32) (shift : I32) (k : Nat) (hk : shift.toNat = k)
    (nonneg : 0 ≤ shift.val) (small : shift.val < 32) :
    ∃ a, scalar >>> shift = ok a ∧ a.val = scalar.val / 2 ^ k := by
  obtain ⟨a, run, value⟩ := shift_val scalar shift nonneg small
  exact ⟨a, run, by rw [value, hk]⟩

theorem put_utf8_spec (output : Slice U8) (pos : Usize) (scalar : U32)
    (valid : scalar.val < 1114112) (inside : pos.val ≤ output.val.length) :
    ∃ r out, indexed.put_utf8 output pos scalar = ok (r, out) ∧ PutUtf8 output pos scalar.val r out := by
  have maxLen := Slice.length_ineq output
  obtain ⟨d, dRun, dVal⟩ := room_of output pos inside
  have vals := utf8Bytes_vals scalar.val
  have lens := utf8Bytes_length scalar.val
  unfold indexed.put_utf8 indexed.utf8_width
  by_cases c1 : scalar.val < 128
  · have w1 : (scalar < 128#u32) := by scalar_tac
    rw [ite_eq_left (by omega : scalar.val < 128)] at lens
    by_cases full : d.val < 1
    · have zero : d.val = 0 := by omega
      refine ⟨.Err .Capacity, output, by simp [w1, dRun, zero], ?_⟩
      exact ⟨rfl, by omega, rfl⟩
    · have nonzero : d.val ≠ 0 := by omega
      obtain ⟨w, upd, wVal⟩ := update_ok output pos (UScalar.cast .U8 scalar) (by omega)
      obtain ⟨p1, p1Run, p1Val⟩ := plus pos 1#usize (by scalar_tac)
      refine ⟨.Ok p1, w, by simp [w1, dRun, nonzero, lift, upd, p1Run], ?_⟩
      have bytes : utf8Bytes scalar.val = [UScalar.cast .U8 scalar] := by
        refine bytes_eq scalar.val vals ?_
        simp [show scalar.val ≤ 127 by omega, cast_val (show scalar.val < 256 by omega),
          Nat.mod_eq_of_lt (show scalar.val < 256 by omega)]
      refine ⟨by rw [p1Val, lens]; rfl, by omega, ?_⟩
      rw [wVal, bytes, ← setRun_eq _ _ _ (by simp; omega)]
      simp [setRun]
  · have n1 : ¬ (scalar < 128#u32) := by scalar_tac
    by_cases c2 : scalar.val < 2048
    · have w2 : (scalar < 2048#u32) := by scalar_tac
      rw [ite_eq_right (by omega : ¬ scalar.val < 128), ite_eq_left c2] at lens
      by_cases full : d.val < 2
      · refine ⟨.Err .Capacity, output, by simp [n1, w2, dRun, show ¬ 1 < d.val by omega], ?_⟩
        exact ⟨rfl, by omega, rfl⟩
      · have notFull : ¬ d < 2#usize := by scalar_tac
        obtain ⟨a, aRun, aVal⟩ := shifted scalar 6#i32 6 (by decide) (by decide) (by decide)
        obtain ⟨w0, upd0, w0Val⟩ := update_ok output pos (192#u8 ||| UScalar.cast .U8 a) (by omega)
        obtain ⟨p1, p1Run, p1Val⟩ := plus pos 1#usize (by scalar_tac)
        obtain ⟨w1, upd1, w1Val⟩ := update_ok w0 p1
          (128#u8 ||| UScalar.cast .U8 (scalar &&& 63#u32)) (by rw [w0Val]; simp; scalar_tac)
        obtain ⟨p2, p2Run, p2Val⟩ := plus pos 2#usize (by scalar_tac)
        refine ⟨.Ok p2, w1, by simp [n1, w2, dRun, show 1 < d.val by omega, lift, aRun, upd0, p1Run, upd1, p2Run], ?_⟩
        have b0 : (192#u8 ||| UScalar.cast .U8 a).val = 192 + scalar.val / 64 := by
          rw [lead_byte 192#u8 a 6 3 (by decide) (by rw [aVal]; omega) (by rw [aVal]; omega), aVal]
          rfl
        have bytes : utf8Bytes scalar.val =
            [192#u8 ||| UScalar.cast .U8 a, 128#u8 ||| UScalar.cast .U8 (scalar &&& 63#u32)] := by
          refine bytes_eq scalar.val vals ?_
          simp only [List.map_cons, List.map_nil, b0, cont_byte]
          rw [ite_eq_right (by omega : ¬ scalar.val ≤ 127), ite_eq_left (by omega : scalar.val ≤ 2047)]
          congr 2 <;> omega
        refine ⟨by rw [p2Val, lens]; rfl, by omega, ?_⟩
        rw [w1Val, w0Val, p1Val, bytes, ← setRun_eq _ _ _ (by simp; omega)]
        simp [setRun]
    · have n2 : ¬ (scalar < 2048#u32) := by scalar_tac
      by_cases c3 : scalar.val < 65536
      · have w3 : (scalar < 65536#u32) := by scalar_tac
        rw [ite_eq_right (by omega : ¬ scalar.val < 128), ite_eq_right c2, ite_eq_left c3] at lens
        by_cases full : d.val < 3
        · refine ⟨.Err .Capacity, output, by simp [n1, n2, w3, dRun, show ¬ 3 ≤ d.val by omega], ?_⟩
          exact ⟨rfl, by omega, rfl⟩
        · obtain ⟨a, aRun, aVal⟩ := shifted scalar 12#i32 12 (by decide) (by decide) (by decide)
          obtain ⟨b, bRun, bVal⟩ := shifted scalar 6#i32 6 (by decide) (by decide) (by decide)
          obtain ⟨w0, upd0, w0Val⟩ := update_ok output pos (224#u8 ||| UScalar.cast .U8 a) (by omega)
          obtain ⟨p1, p1Run, p1Val⟩ := plus pos 1#usize (by scalar_tac)
          obtain ⟨w1, upd1, w1Val⟩ := update_ok w0 p1
            (128#u8 ||| UScalar.cast .U8 (b &&& 63#u32)) (by rw [w0Val]; simp; scalar_tac)
          obtain ⟨p2, p2Run, p2Val⟩ := plus pos 2#usize (by scalar_tac)
          obtain ⟨w2, upd2, w2Val⟩ := update_ok w1 p2
            (128#u8 ||| UScalar.cast .U8 (scalar &&& 63#u32)) (by rw [w1Val, w0Val]; simp; scalar_tac)
          obtain ⟨p3, p3Run, p3Val⟩ := plus pos 3#usize (by scalar_tac)
          refine ⟨.Ok p3, w2, by simp [n1, n2, w3, dRun, show 3 ≤ d.val by omega, lift, aRun, bRun,
            upd0, p1Run, upd1, p2Run, upd2, p3Run], ?_⟩
          have b0 : (224#u8 ||| UScalar.cast .U8 a).val = 224 + scalar.val / 4096 := by
            rw [lead_byte 224#u8 a 4 14 (by decide) (by rw [aVal]; omega) (by rw [aVal]; omega), aVal]
            rfl
          have b1 : (128#u8 ||| UScalar.cast .U8 (b &&& 63#u32)).val = 128 + scalar.val / 64 % 64 := by
            rw [cont_byte, bVal]
            rfl
          have bytes : utf8Bytes scalar.val =
              [224#u8 ||| UScalar.cast .U8 a, 128#u8 ||| UScalar.cast .U8 (b &&& 63#u32),
                128#u8 ||| UScalar.cast .U8 (scalar &&& 63#u32)] := by
            refine bytes_eq scalar.val vals ?_
            simp only [List.map_cons, List.map_nil, b0, b1, cont_byte]
            rw [ite_eq_right (by omega : ¬ scalar.val ≤ 127), ite_eq_right (by omega : ¬ scalar.val ≤ 2047),
              ite_eq_left (by omega : scalar.val ≤ 65535)]
            congr 2 <;> (try congr 1) <;> omega
          refine ⟨by rw [p3Val, lens]; rfl, by omega, ?_⟩
          rw [w2Val, w1Val, w0Val, p1Val, p2Val, bytes, ← setRun_eq _ _ _ (by simp; omega)]
          simp [setRun]
      · have n3 : ¬ (scalar < 65536#u32) := by scalar_tac
        rw [ite_eq_right (by omega : ¬ scalar.val < 128), ite_eq_right c2, ite_eq_right c3] at lens
        by_cases full : d.val < 4
        · refine ⟨.Err .Capacity, output, by simp [n1, n2, n3, dRun, show ¬ 4 ≤ d.val by omega], ?_⟩
          exact ⟨rfl, by omega, rfl⟩
        · obtain ⟨a, aRun, aVal⟩ := shifted scalar 18#i32 18 (by decide) (by decide) (by decide)
          obtain ⟨b, bRun, bVal⟩ := shifted scalar 12#i32 12 (by decide) (by decide) (by decide)
          obtain ⟨c, cRun, cVal⟩ := shifted scalar 6#i32 6 (by decide) (by decide) (by decide)
          obtain ⟨w0, upd0, w0Val⟩ := update_ok output pos (240#u8 ||| UScalar.cast .U8 a) (by omega)
          obtain ⟨p1, p1Run, p1Val⟩ := plus pos 1#usize (by scalar_tac)
          obtain ⟨w1, upd1, w1Val⟩ := update_ok w0 p1
            (128#u8 ||| UScalar.cast .U8 (b &&& 63#u32)) (by rw [w0Val]; simp; scalar_tac)
          obtain ⟨p2, p2Run, p2Val⟩ := plus pos 2#usize (by scalar_tac)
          obtain ⟨w2, upd2, w2Val⟩ := update_ok w1 p2
            (128#u8 ||| UScalar.cast .U8 (c &&& 63#u32)) (by rw [w1Val, w0Val]; simp; scalar_tac)
          obtain ⟨p3, p3Run, p3Val⟩ := plus pos 3#usize (by scalar_tac)
          obtain ⟨w3, upd3, w3Val⟩ := update_ok w2 p3
            (128#u8 ||| UScalar.cast .U8 (scalar &&& 63#u32)) (by rw [w2Val, w1Val, w0Val]; simp; scalar_tac)
          obtain ⟨p4, p4Run, p4Val⟩ := plus pos 4#usize (by scalar_tac)
          refine ⟨.Ok p4, w3, by simp [n1, n2, n3, dRun, show 4 ≤ d.val by omega, lift, aRun, bRun, cRun,
            upd0, p1Run, upd1, p2Run, upd2, p3Run, upd3, p4Run], ?_⟩
          have b0 : (240#u8 ||| UScalar.cast .U8 a).val = 240 + scalar.val / 262144 := by
            rw [lead_byte 240#u8 a 4 15 (by decide) (by rw [aVal]; omega) (by rw [aVal]; omega), aVal]
            rfl
          have b1 : (128#u8 ||| UScalar.cast .U8 (b &&& 63#u32)).val = 128 + scalar.val / 4096 % 64 := by
            rw [cont_byte, bVal]
            rfl
          have b2 : (128#u8 ||| UScalar.cast .U8 (c &&& 63#u32)).val = 128 + scalar.val / 64 % 64 := by
            rw [cont_byte, cVal]
            rfl
          have bytes : utf8Bytes scalar.val =
              [240#u8 ||| UScalar.cast .U8 a, 128#u8 ||| UScalar.cast .U8 (b &&& 63#u32),
                128#u8 ||| UScalar.cast .U8 (c &&& 63#u32),
                128#u8 ||| UScalar.cast .U8 (scalar &&& 63#u32)] := by
            refine bytes_eq scalar.val vals ?_
            simp only [List.map_cons, List.map_nil, b0, b1, b2, cont_byte]
            rw [ite_eq_right (by omega : ¬ scalar.val ≤ 127), ite_eq_right (by omega : ¬ scalar.val ≤ 2047),
              ite_eq_right (by omega : ¬ scalar.val ≤ 65535)]
            congr 2 <;> (try congr 1) <;> (try congr 1) <;> omega
          refine ⟨by rw [p4Val, lens]; rfl, by omega, ?_⟩
          rw [w3Val, w2Val, w1Val, w0Val, p1Val, p2Val, p3Val, bytes, ← setRun_eq _ _ _ (by simp; omega)]
          simp [setRun]

/-- Named result of `indexed.utf8_eq_loop`. -/
structure Utf8EqLoopOut (expected : Slice U8) (pos : Usize) (octets : Array U8 4#usize)
    (width k : Usize) where
  e : Usize
  eVal : e.val = pos.val + width.val
  res : Option Usize
  run : indexed.utf8_eq_loop expected pos octets width k = ok res
  outcome :
    (res = some e ∧ ∀ j, k.val ≤ j → j < width.val → octets.val[j]? = expected.val[pos.val + j]?) ∨
    (res = none ∧ ¬ ∀ j, k.val ≤ j → j < width.val → octets.val[j]? = expected.val[pos.val + j]?)

/-- The loop of `utf8_eq` compares the octets at `k` and after. -/
theorem utf8_eq_loop_spec (expected : Slice U8) (pos : Usize) (octets : Array U8 4#usize)
    (width k : Usize) (wk : k.val ≤ width.val) (w4 : width.val ≤ 4)
    (fits : pos.val + width.val ≤ expected.val.length) :
    Nonempty (Utf8EqLoopOut expected pos octets width k) := by
  have maxLen := Slice.length_ineq expected
  obtain ⟨e, eRun, eVal⟩ := plus pos width (by omega)
  suffices h : ∃ r, indexed.utf8_eq_loop expected pos octets width k = ok r ∧
      ((r = some e ∧ ∀ j, k.val ≤ j → j < width.val → octets.val[j]? = expected.val[pos.val + j]?) ∨
        (r = none ∧ ¬ ∀ j, k.val ≤ j → j < width.val → octets.val[j]? = expected.val[pos.val + j]?)) by
    obtain ⟨r, run, out⟩ := h
    exact ⟨{ e := e, eVal := eVal, res := r, run := run, outcome := out }⟩
  induction hd : width.val - k.val generalizing k with
  | zero =>
    have same : k.val = width.val := by omega
    refine ⟨some e, ?_, .inl ⟨rfl, fun j lo hi => by omega⟩⟩
    rw [indexed.utf8_eq_loop]
    simp [show ¬ k < width by scalar_tac, eRun]
  | succ n ih =>
    have lt : k.val < width.val := by omega
    have kIn : k.val < octets.val.length := by simp; omega
    obtain ⟨i1, i1Run, i1Val⟩ := plus pos k (by omega)
    have eIn : i1.val < expected.val.length := by omega
    have readO : Array.index_usize octets k = ok octets.val[k.val] := by
      simp [Array.index_usize, List.getElem?_eq_getElem kIn]
    have readE : Slice.index_usize expected i1 = ok expected.val[i1.val] := by
      simp [Slice.index_usize, List.getElem?_eq_getElem eIn]
    by_cases differ : octets.val[k.val] = expected.val[i1.val]
    · obtain ⟨k1, k1Run, k1Val⟩ := plus k 1#usize (by scalar_tac)
      have k1Val' : k1.val = k.val + 1 := by rw [k1Val]; rfl
      obtain ⟨r, run, cases⟩ := ih k1 (by omega) (by omega)
      refine ⟨r, ?_, ?_⟩
      · rw [indexed.utf8_eq_loop]
        simp [show k < width by scalar_tac, readO, i1Run, readE, differ, k1Run, run]
      · have step : (∀ j, k.val ≤ j → j < width.val → octets.val[j]? = expected.val[pos.val + j]?) ↔
            (∀ j, k1.val ≤ j → j < width.val → octets.val[j]? = expected.val[pos.val + j]?) := by
          constructor
          · intro all j lo hi; exact all j (by omega) hi
          · intro all j lo hi
            by_cases atK : j = k.val
            · subst atK
              rw [List.getElem?_eq_getElem kIn, ← i1Val, List.getElem?_eq_getElem eIn, differ]
            · exact all j (by omega) hi
        rcases cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact .inl ⟨h1, step.mpr h2⟩
        · exact .inr ⟨h1, fun all => h2 (step.mp all)⟩
    · refine ⟨none, ?_, .inr ⟨rfl, fun all => differ ?_⟩⟩
      · have dv : ¬ (octets.val[k.val]).val = (expected.val[i1.val]).val :=
          fun h => differ (UScalar.eq_of_val_eq h)
        rw [indexed.utf8_eq_loop]
        simp [show k < width by scalar_tac, readO, i1Run, readE, dv]
      · have := all k.val (le_refl _) lt
        rw [List.getElem?_eq_getElem kIn, ← i1Val, List.getElem?_eq_getElem eIn] at this
        exact Option.some.inj this

theorem char_lt (c : Char) : c.toNat < 1114112 := by
  have valid : c.toNat.isValidChar := c.valid
  rcases valid with h | ⟨_, h⟩ <;> omega

private theorem prefix_of (expected : List U8) (pos : Nat) (bytes : List U8)
    (_fits : pos + bytes.length ≤ expected.length)
    (same : ∀ j, j < bytes.length → bytes[j]? = expected[pos + j]?) :
    expected.drop pos = bytes ++ expected.drop (pos + bytes.length) := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_drop, List.getElem?_append]
  split
  · exact (same i (by assumption)).symm
  · rw [List.getElem?_drop]
    congr 1
    omega

/-- `utf8_eq` finds the UTF-8 octets of the scalar at `pos`, or reports that
they are not there. -/
theorem utf8_eq_spec (expected : Slice U8) (pos : Usize) (scalar : U32)
    (valid : scalar.val < 1114112) (inside : pos.val ≤ expected.val.length) :
    ∃ r, indexed.utf8_eq expected pos scalar = ok r ∧
      match r with
      | some after => after.val = pos.val + (utf8Bytes scalar.val).length ∧
          expected.val.drop pos.val = utf8Bytes scalar.val ++ expected.val.drop after.val
      | none => ∀ rest, expected.val.drop pos.val ≠ utf8Bytes scalar.val ++ rest := by
  have lens := utf8Bytes_length scalar.val
  have small : (utf8Bytes scalar.val).length ≤ 4 := by rw [lens]; split <;> (try split) <;> (try split) <;> omega
  have sliceVal : (Array.to_slice (Aeneas.Std.Array.repeat 4#usize 0#u8)).val = List.replicate 4 0#u8 := by
    simp [Array.to_slice, Array.repeat_val]
  obtain ⟨r, s1, putRun, put⟩ := put_utf8_spec (Array.to_slice (Aeneas.Std.Array.repeat 4#usize 0#u8)) 0#usize scalar valid
    (by simp)
  cases r with
  | Err e =>
    obtain ⟨_, over, _⟩ := put
    rw [sliceVal] at over
    simp at over
    omega
  | Ok width =>
  obtain ⟨widthVal, _, s1Val⟩ := put
  rw [show (0#usize).val = 0 from rfl, Nat.zero_add] at widthVal s1Val
  rw [sliceVal] at s1Val
  simp only [List.take_zero, List.nil_append] at s1Val
  have s1Len : s1.val.length = 4 := by rw [s1Val]; simp; omega
  obtain ⟨d, dRun, dVal⟩ := room_of expected pos inside
  have base : indexed.utf8_eq expected pos scalar =
      (if d < width then ok none
        else indexed.utf8_eq_loop expected pos (Array.from_slice (Aeneas.Std.Array.repeat 4#usize 0#u8) s1) width 0#usize) := by
    unfold indexed.utf8_eq
    simp [lift, Array.to_slice_mut, putRun, dRun]
  by_cases short : d.val < width.val
  · refine ⟨none, by rw [base]; simp [show d < width by scalar_tac], ?_⟩
    intro rest same
    have := congrArg List.length same
    simp at this
    omega
  · have notShort : ¬ d < width := by scalar_tac
    have arrVal : (Array.from_slice (Aeneas.Std.Array.repeat 4#usize 0#u8) s1).val = s1.val := Array.from_slice_val _ _ s1Len
    obtain ⟨ul⟩ := utf8_eq_loop_spec expected pos (Array.from_slice (Aeneas.Std.Array.repeat 4#usize 0#u8) s1) width
      0#usize (by simp) (by omega) (by omega)
    refine ⟨ul.res, by rw [base, ite_eq_right notShort]; exact ul.run, ?_⟩
    rcases ul.outcome with ⟨hres, all⟩ | ⟨hres, notAll⟩
    · rw [hres]
      refine ⟨by rw [ul.eVal, widthVal], ?_⟩
      rw [ul.eVal, widthVal]
      apply prefix_of _ _ _ (by omega)
      intro j hj
      have := all j (by simp) (by omega)
      rw [arrVal, s1Val, List.getElem?_append_left hj] at this
      exact this
    · rw [hres]
      intro rest same
      apply notAll
      intro j _ hj
      rw [arrVal, s1Val, List.getElem?_append_left (by omega), ← List.getElem?_drop, same,
        List.getElem?_append_left (by omega)]

theorem byte_read {input : Slice U8} {at' : Usize} {b : U8}
    (h : fictionet_proto_json.lex.byte input at' = ok (.Ok b)) :
    at'.val < input.val.length ∧ input.val[at'.val]? = some b := by
  unfold fictionet_proto_json.lex.byte at h
  by_cases lt : at'.val < input.val.length
  · have inside : ¬ at' ≥ Slice.len input := by scalar_tac
    refine ⟨lt, ?_⟩
    simp only [inside, ite_false, Slice.index_usize, Slice.getElem?_Usize_eq,
      List.getElem?_eq_getElem lt, bind_ok, ok.injEq, core.result.Result.Ok.injEq] at h
    rw [List.getElem?_eq_getElem lt, h]
  · have outside : at' ≥ Slice.len input := by scalar_tac
    simp [outside] at h

theorem charsOctets_cons (c : Char) (chars : List Char) :
    charsOctets (c :: chars) = utf8Bytes c.toNat ++ charsOctets chars := by
  simp [charsOctets]

/-- `text_eq`'s loop on a string body whose characters are `chars`
compares their UTF-8 octets with the rest of `expected`. -/
theorem text_eq_loop_spec {source : Slice U8} {start : Usize} {chars : List Char}
    (scalars : NameScalars source start chars) (expected : Slice U8) (pos : Usize)
    (inside : pos.val ≤ expected.val.length) :
    indexed.text_eq_loop source expected start pos =
      ok (decide (expected.val.drop pos.val = charsOctets chars)) := by
  induction scalars generalizing pos with
  | @close position quote =>
    obtain ⟨lt, rd⟩ := byte_read quote
    rw [indexed.text_eq_loop]
    have here : source.index_usize position = ok 34#u8 := by simp [Slice.index_usize, rd]
    have lt' : position < Slice.len source := by scalar_tac
    simp only [lt', ite_true, here, bind_ok, ite_true]
    congr 1
    apply decide_eq_decide.mpr
    simp only [charsOctets, List.flatMap_nil, List.drop_eq_nil_iff]
    constructor
    · intro same; subst same; scalar_tac
    · intro le; apply UScalar.eq_of_val_eq; scalar_tac
  | @more position byte next scalar rest c current unquoted decoded code tail ih =>
    obtain ⟨lt, rd⟩ := byte_read current
    have valid : scalar.val < 1114112 := by rw [code]; exact char_lt c
    obtain ⟨r, eqRun, found⟩ := utf8_eq_spec expected pos scalar valid inside
    rw [indexed.text_eq_loop]
    have here : source.index_usize position = ok byte := by simp [Slice.index_usize, rd]
    have scalarRun : fictionet_proto_json.string_scalar source position = ok (.Ok (next, scalar)) := by
      simp [fictionet_proto_json.string_scalar, decoded]
    rw [charsOctets_cons, ← code]
    cases r with
    | none =>
      simp [show position < Slice.len source by scalar_tac, here, unquoted, scalarRun, eqRun]
      exact found _
    | some after =>
      obtain ⟨afterVal, split⟩ := found
      have afterFits : after.val ≤ expected.val.length := by
        have := congrArg List.length split
        simp at this
        omega
      simp [show position < Slice.len source by scalar_tac, here, unquoted, scalarRun, eqRun,
        ih after afterFits, split]

/-- `text_eq` on a string body whose characters are `chars` is the
comparison of their UTF-8 octets with `expected`. -/
theorem text_eq_spec {source : Slice U8} {start : Usize} {chars : List Char}
    (scalars : NameScalars source start chars) (expected : Slice U8) :
    indexed.text_eq source start expected = ok (decide (expected.val = charsOctets chars)) := by
  simpa [indexed.text_eq] using text_eq_loop_spec scalars expected 0#usize (by simp)

/-- Named result of `indexed.copy_utf8_loop`. -/
structure CopyUtf8LoopOut (source output : Slice U8) (start pos : Usize) (chars : List Char) where
  res : core.result.Result Usize fictionet_proto_jose.Error
  final : Slice U8
  run : indexed.copy_utf8_loop source output start pos = ok (res, final)
  finalLen : final.val.length = output.val.length
  written : ∀ n : Usize, res = .Ok n → n.val = pos.val + (charsOctets chars).length ∧
    final.val.take n.val = output.val.take pos.val ++ charsOctets chars

theorem copy_utf8_loop_spec {source : Slice U8} {start : Usize} {chars : List Char}
    (scalars : NameScalars source start chars) (output : Slice U8) (pos : Usize)
    (inside : pos.val ≤ output.val.length) :
    Nonempty (CopyUtf8LoopOut source output start pos chars) := by
  induction scalars generalizing output pos with
  | @close position quote =>
    obtain ⟨lt, rd⟩ := byte_read quote
    have here : source.index_usize position = ok 34#u8 := by simp [Slice.index_usize, rd]
    have lt' : position < Slice.len source := by scalar_tac
    exact ⟨{
      res := .Ok pos, final := output
      run := by
        rw [indexed.copy_utf8_loop]
        simp only [lt', ite_true, here, bind_ok, ite_true]
      finalLen := rfl
      written := fun n same => by
        simp only [core.result.Result.Ok.injEq] at same
        subst same
        simp [charsOctets]
    }⟩
  | @more position byte next scalar rest c current unquoted decoded code tail ih =>
    obtain ⟨lt, rd⟩ := byte_read current
    have here : source.index_usize position = ok byte := by simp [Slice.index_usize, rd]
    have lt' : position < Slice.len source := by scalar_tac
    have valid : scalar.val < 1114112 := by rw [code]; exact char_lt c
    have scalarRun : fictionet_proto_json.string_scalar source position = ok (.Ok (next, scalar)) := by
      simp [fictionet_proto_json.string_scalar, decoded]
    obtain ⟨r, out, putRun, put⟩ := put_utf8_spec output pos scalar valid inside
    cases r with
    | Err e =>
      obtain ⟨rfl, _, same⟩ := put
      rw [same] at putRun
      exact ⟨{
        res := .Err .Capacity, final := output
        run := by
          rw [indexed.copy_utf8_loop]
          simp [lt', here, unquoted, scalarRun, putRun, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        finalLen := rfl
        written := fun n wrong => by cases wrong
      }⟩
    | Ok after =>
      obtain ⟨afterVal, room, outVal⟩ := put
      have outLen : out.val.length = output.val.length := by
        rw [outVal]; simp; omega
      obtain ⟨lo⟩ := ih out after (by omega)
      exact ⟨{
        res := lo.res, final := lo.final
        run := by
          rw [indexed.copy_utf8_loop]
          simp [lt', here, unquoted, scalarRun, putRun, core.result.Result.Insts.CoreOpsTry.branch, lo.run]
        finalLen := lo.finalLen.trans outLen
        written := fun n same => by
          obtain ⟨nVal, taken⟩ := lo.written n same
          rw [charsOctets_cons, ← code]
          refine ⟨by rw [nVal, afterVal]; simp; omega, ?_⟩
          rw [taken, outVal, afterVal]
          have key : (output.val.take pos.val ++ utf8Bytes scalar.val ++
              output.val.drop (pos.val + (utf8Bytes scalar.val).length)).take
                (pos.val + (utf8Bytes scalar.val).length) =
              output.val.take pos.val ++ utf8Bytes scalar.val := by
            rw [List.take_append_of_le_length (by simp; omega),
              List.take_of_length_le (by simp)]
          rw [key, List.append_assoc]
      }⟩

/-- With room for the UTF-8 octets of the characters, `copy_utf8`'s loop
succeeds. -/
theorem copy_utf8_loop_ok {source : Slice U8} {start : Usize} {chars : List Char}
    (scalars : NameScalars source start chars) (output : Slice U8) (pos : Usize)
    (room : pos.val + (charsOctets chars).length ≤ output.val.length) :
    ∃ n final, indexed.copy_utf8_loop source output start pos = ok (.Ok n, final) := by
  induction scalars generalizing output pos with
  | @close position quote =>
    obtain ⟨lt, rd⟩ := byte_read quote
    have here : source.index_usize position = ok 34#u8 := by simp [Slice.index_usize, rd]
    have lt' : position < Slice.len source := by scalar_tac
    refine ⟨pos, output, ?_⟩
    rw [indexed.copy_utf8_loop]
    simp only [lt', ite_true, here, bind_ok, ite_true]
  | @more position byte next scalar rest c current unquoted decoded code tail ih =>
    obtain ⟨lt, rd⟩ := byte_read current
    have here : source.index_usize position = ok byte := by simp [Slice.index_usize, rd]
    have lt' : position < Slice.len source := by scalar_tac
    have valid : scalar.val < 1114112 := by rw [code]; exact char_lt c
    have scalarRun : fictionet_proto_json.string_scalar source position = ok (.Ok (next, scalar)) := by
      simp [fictionet_proto_json.string_scalar, decoded]
    rw [charsOctets_cons, ← code, List.length_append] at room
    obtain ⟨r, out, putRun, put⟩ := put_utf8_spec output pos scalar valid (by omega)
    cases r with
    | Err e =>
      obtain ⟨_, over, _⟩ := put
      omega
    | Ok after =>
      obtain ⟨afterVal, _, outVal⟩ := put
      have outLen : out.val.length = output.val.length := by
        rw [outVal]; simp; omega
      obtain ⟨n, final, run⟩ := ih out after (by omega)
      refine ⟨n, final, ?_⟩
      rw [indexed.copy_utf8_loop]
      simp [lt', here, unquoted, scalarRun, putRun, core.result.Result.Insts.CoreOpsTry.branch, run]

/-- Named result of `indexed.copy_utf8`. -/
structure CopyUtf8Out (source output : Slice U8) (start : Usize) (chars : List Char) where
  res : core.result.Result Usize fictionet_proto_jose.Error
  final : Slice U8
  run : indexed.copy_utf8 source start output = ok (res, final)
  finalLen : final.val.length = output.val.length
  written : ∀ n : Usize, res = .Ok n → n.val = (charsOctets chars).length ∧
    final.val.take n.val = charsOctets chars

/-- `copy_utf8` on a string body whose characters are `chars`: on success
the output starts with their UTF-8 octets, and its length never changes. -/
theorem copy_utf8_spec {source : Slice U8} {start : Usize} {chars : List Char}
    (scalars : NameScalars source start chars) (output : Slice U8) :
    Nonempty (CopyUtf8Out source output start chars) := by
  obtain ⟨lo⟩ := copy_utf8_loop_spec scalars output 0#usize (by simp)
  exact ⟨{
    res := lo.res, final := lo.final
    run := by simpa [indexed.copy_utf8] using lo.run
    finalLen := lo.finalLen
    written := fun n same => by
      obtain ⟨nVal, taken⟩ := lo.written n same
      exact ⟨by simpa using nVal, by simpa using taken⟩
  }⟩

/-- With room for the UTF-8 octets of the characters, `copy_utf8` succeeds. -/
theorem copy_utf8_ok {source : Slice U8} {start : Usize} {chars : List Char}
    (scalars : NameScalars source start chars) (output : Slice U8)
    (room : (charsOctets chars).length ≤ output.val.length) :
    ∃ n final, indexed.copy_utf8 source start output = ok (.Ok n, final) := by
  obtain ⟨n, final, run⟩ := copy_utf8_loop_ok scalars output 0#usize (by simpa using room)
  exact ⟨n, final, by simpa [indexed.copy_utf8] using run⟩

private theorem byte_of_u8 (x : U8) : Wire.byte (UInt8.ofNat x.val).toNat = x := by
  apply UScalar.eq_of_val_eq
  have small := x.hBounds
  change (Wire.byte _).val = x.val
  have lt : x.val < UInt8.size := by simpa using small
  rw [Wire.byte_val, UInt8.toNat_ofNat_of_lt' lt]
  exact Nat.mod_eq_of_lt lt

/-- The octets `text_eq` and `copy_utf8` compare and write are the UTF-8
encoding `JoseProtoSpec.utf8` of the string the characters form. -/
theorem textOctets (chars : List Char) : charsOctets chars = JoseProtoSpec.utf8 (String.ofList chars) := by
  unfold JoseProtoSpec.utf8
  rw [String.toUTF8_eq_toByteArray, String.toByteArray_ofList]
  unfold List.utf8Encode
  rw [List.toList_data_toByteArray]
  induction chars with
  | nil => rfl
  | cons c chars ih =>
    rw [charsOctets_cons, ih, List.flatMap_cons, List.map_append, ← JsonProtoSpec.Runtime.utf8Bytes_agrees c,
      List.map_map]
    congr 1
    conv => lhs; rw [← List.map_id (utf8Bytes c.toNat)]
    apply List.map_congr_left
    intro x _
    exact (byte_of_u8 x).symm

end JoseIndexedText
