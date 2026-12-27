import FictionetProtoHttp1
import Http1BridgeClass
import Library
import Http1Reference

/-! # Bridge: `encoder.rs`, the octets

One theorem per translated helper of `crates/protocols/http1/src/http1/encoder.rs`
that writes or classifies octets: the function returns `ok` on every input,
and its result is the spec's rendering of the same thing (`Http1Spec`,
and the decision functions of `Http1Spec.Ref`).

* `write` copies a slice into the room when it fits and leaves the room as
  it was otherwise (`overwrite`, the same as `class::keep`).
* `version_octets` is `Version.render`.
* `sendable` is the reference's test for a version a sender writes
  (`requestHeadB`, `responseHeadB`: HTTP/1.1 or HTTP/1.0).
* `hex_digit` is `hexDigit`, and `chunk_size_line` writes `renderChunkSize`
  followed by CRLF, the line `encContent` puts before each chunk.
* `same_kind` is equality of body kinds. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1ChunkLine (specByte specBytes if_t if_f)
open Http1Spec Http1Spec.Ref

namespace Http1Bridge.Encoder

open Http1Bridge (overwrite put_spec tail_spec wsub_val)

/-! ## Octet arithmetic -/

theorem ofNat_mod (n : Nat) : UInt8.ofNat (n % 256) = UInt8.ofNat n := by
  apply UInt8.toNat_inj.mp
  simp

theorem ofNat_eq (a b : Nat) (h : a % 256 = b % 256) : UInt8.ofNat a = UInt8.ofNat b := by
  rw [← ofNat_mod a, h, ofNat_mod]

theorem u8_size : UScalar.size .U8 = 256 := by
  rw [UScalar.size_UScalarTyU8, U8.size_def, U8.numBits_def]
  rfl

theorem specByte_wrapping_add (a b : U8) :
    specByte (core.num.U8.wrapping_add a b) = UInt8.ofNat (a.val + b.val) := by
  unfold specByte
  rw [core.num.U8.wrapping_add_val_eq, u8_size]
  exact ofNat_mod _

theorem lift_to_slice_mut {α : Type} {n : Usize} (a : Array α n) :
    lift (Array.to_slice_mut a) = ok (Array.to_slice a, Array.from_slice a) := rfl

theorem array_length {α : Type} {n : Usize} (a : Array α n) : a.val.length = n.val :=
  a.property

theorem to_slice_val {α : Type} {n : Usize} (a : Array α n) : (Array.to_slice a).val = a.val := by
  simp [Array.to_slice]

/-! ## `write` -/

/-- `write`: the octets copied into the room at a position, with where they
end, when they fit; nothing written and no end otherwise. -/
theorem write_spec (out : Slice U8) (at_ : Usize) (bytes : Slice U8) :
    ∃ r, http1.encoder.write out at_ bytes = ok r ∧
      r.2.val = overwrite out.val at_.val bytes.val ∧
      r.1.map (·.val) =
        (if at_.val + bytes.val.length ≤ out.val.length then
          some (at_.val + bytes.val.length) else none) := by
  unfold http1.encoder.write
  have hlen : (Slice.len bytes).val = bytes.val.length := by simp [Slice.len]
  have hca := Usize.checked_add_bv_spec at_ (Slice.len bytes)
  have homax : out.val.length ≤ Usize.max := by scalar_tac
  simp only [lift, bind_ok]
  cases ho : Usize.checked_add at_ (Slice.len bytes) with
  | none =>
    rw [ho] at hca
    simp only at hca
    have hnf : ¬ (at_.val + bytes.val.length ≤ out.val.length) := by omega
    refine ⟨_, rfl, ?_, ?_⟩
    · simp only [overwrite, if_f hnf]
    · simp only [if_f hnf, Option.map_none]
  | some e =>
    rw [ho] at hca
    obtain ⟨-, hev, -⟩ := hca
    rw [hlen] at hev
    simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeUsizeSlice.get_mut]
    by_cases hfit : at_.val + bytes.val.length ≤ out.val.length
    · have hc : at_ ≤ e ∧ e ≤ out.length := by
        constructor
        · change at_.val ≤ e.val
          omega
        · change e.val ≤ out.val.length
          omega
      rw [if_t hc]
      simp only [bind_ok]
      have hsl : (out.val.slice at_.val e.val).length = bytes.val.length := by
        simp only [List.slice, List.length_take, List.length_drop]
        omega
      have hcopy : ∀ (s : Slice U8), s.val.length = bytes.val.length →
          core.slice.Slice.copy_from_slice core.marker.CopyU8 s bytes = ok bytes := by
        intro s hs
        have : s.len = bytes.len := by
          apply UScalar.eq_of_val_eq
          simpa [Slice.len] using hs
        simp [core.slice.Slice.copy_from_slice, this]
      change ∃ r, (do
          let space1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8
            (Slice.from (out.val.slice at_.val e.val) _) bytes
          ok (some e, if h : space1.length = e.val - at_.val then
            Slice.from (out.val.setSlice! at_.val space1.val) (by simp) else out)) = ok r ∧ _
      rw [hcopy _ (by simpa using hsl)]
      simp only [bind_ok]
      have hl2 : bytes.length = e.val - at_.val := by
        change bytes.val.length = _
        omega
      rw [dite_eq_left_of_eq_true (eq_true hl2)]
      refine ⟨_, rfl, ?_, ?_⟩
      · simp only [Slice.from_val, overwrite, List.setSlice!]
        rw [if_t hfit]
        have hmin : min bytes.val.length (out.val.length - at_.val) = bytes.val.length := by
          omega
        rw [hmin, List.take_length]
      · simp only [if_t hfit, Option.map_some, hev]
    · have hc : ¬ (at_ ≤ e ∧ e ≤ out.length) := by
        intro ⟨_, hb⟩
        have hb' : e.val ≤ out.val.length := hb
        omega
      rw [if_f hc]
      simp only [bind_ok]
      refine ⟨_, rfl, ?_, ?_⟩
      · simp only [overwrite, if_f hfit]
      · simp only [if_f hfit, Option.map_none]

/-! ## Start-line pieces -/

/-- The reference version of a translated one. -/
def versionOf (v : http1.start.Version) : Version := ⟨v.major.val, v.minor.val⟩

/-- `version_octets`: `HTTP-version` as the reference renders it. -/
theorem version_octets_spec (v : http1.start.Version) :
    ∃ a, http1.encoder.version_octets v = ok a ∧
      specBytes a.val = (versionOf v).render := by
  unfold http1.encoder.version_octets
  simp only [lift, bind_ok]
  refine ⟨_, rfl, ?_⟩
  change List.map specByte [72#u8, 84#u8, 84#u8, 80#u8, 47#u8,
    core.num.U8.wrapping_add 48#u8 v.major, 46#u8, core.num.U8.wrapping_add 48#u8 v.minor] = _
  simp only [List.map_cons, List.map_nil, specByte_wrapping_add, Version.render, versionOf]
  rfl

/-- `sendable`: the versions a sender writes, HTTP/1.1 and HTTP/1.0. -/
theorem sendable_spec (v : http1.start.Version) :
    http1.encoder.sendable v = ok (versionOf v == http11 || versionOf v == http10) := by
  unfold http1.encoder.sendable
  congr 1
  have hM : (v.major = 1#u8) ↔ v.major.val = 1 := by
    constructor
    · intro h
      simp [h]
    · intro h
      scalar_tac
  have hm : (v.minor ≤ 1#u8) ↔ v.minor.val ≤ 1 := by
    constructor <;> intro h <;> scalar_tac
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, versionOf,
    http11, http10, Version.mk.injEq, hM, hm]
  omega

/-! ## Chunk-size lines -/

/-- `hex_digit`: the lower-case hex digit of a value (`hexDigit`). -/
theorem hex_digit_spec (v : U8) :
    ∃ r, http1.encoder.hex_digit v = ok r ∧ specByte r = hexDigit v.val := by
  unfold http1.encoder.hex_digit
  by_cases h : v < 10#u8
  · have hv : v.val < 10 := by scalar_tac
    simp only [h, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    rw [specByte_wrapping_add]
    simp [hexDigit, hv]
  · have hv : ¬ v.val < 10 := by scalar_tac
    simp only [h, ↓reduceIte, lift, bind_ok]
    refine ⟨_, rfl, ?_⟩
    rw [specByte_wrapping_add, core.num.U8.wrapping_sub_val_eq, u8_size]
    simp only [hexDigit, hv, ↓reduceIte]
    have hlt : v.val < 256 := by scalar_tac
    have h97 : (97#u8 : U8).val = 97 := rfl
    have h10 : (10#u8 : U8).val = 10 := rfl
    rw [h97, h10]
    apply ofNat_eq
    omega

/-- The reference's digit list does not depend on the fuel once the fuel is
above the value. -/
theorem hexDigitsAux_fuel :
    ∀ (f g n : Nat) (acc : Bytes), n < f → n < g →
      hexDigitsAux f n acc = hexDigitsAux g n acc
  | 0, _, _, _, h, _ => absurd h (by omega)
  | _ + 1, 0, _, _, _, h => absurd h (by omega)
  | f + 1, g + 1, n, acc, hf, hg => by
    simp only [hexDigitsAux]
    split
    · rfl
    · rename_i hn
      exact hexDigitsAux_fuel f g (n / 16) _ (by omega) (by omega)

theorem drop_set_self {α : Type} :
    ∀ (l : List α) (i : Nat) (x : α), i < l.length → (l.set i x).drop i = x :: l.drop (i + 1)
  | [], _, _, h => absurd h (by simp)
  | _ :: _, 0, _, _ => by simp
  | _ :: t, i + 1, x, h => by
    simp only [List.set_cons_succ, List.drop_succ_cons]
    exact drop_set_self t i x (by simpa using h)

theorem drop_set_lt {α : Type} :
    ∀ (l : List α) (i k : Nat) (x : α), i < k → (l.set i x).drop k = l.drop k
  | [], _, _, _, _ => by simp
  | _ :: _, _, 0, _, h => absurd h (by omega)
  | _ :: _, 0, _ + 1, _, _ => by simp
  | _ :: t, i + 1, k + 1, x, h => by
    simp only [List.set_cons_succ, List.drop_succ_cons]
    exact drop_set_lt t i k x (by omega)

/-- One turn of the digit loop, with the array borrowed and given back. -/
theorem chunk_loop_true (digits : Array U8 18#usize) (start : Usize) (left : U64) :
    http1.encoder.chunk_size_line_loop digits start left true = (do
      let start1 ← lift (core.num.Usize.wrapping_sub start 1#usize)
      let i1 ← lift (UScalar.cast .U8 (left &&& 15#u64))
      let i2 ← http1.encoder.hex_digit i1
      let s1 ← http1.class.put (Array.to_slice digits) start1 i2
      let left1 ← left >>> 4#i32
      http1.encoder.chunk_size_line_loop (Array.from_slice digits s1) start1 left1
        ((left1 != 0#u64) && (start1 != 0#usize))) := by
  rw [http1.encoder.chunk_size_line_loop]
  simp only [↓reduceIte, lift, bind_ok, Array.to_slice_mut]
  rfl

theorem chunk_loop_false (digits : Array U8 18#usize) (start : Usize) (left : U64) :
    http1.encoder.chunk_size_line_loop digits start left false = ok (digits, start) := by
  rw [http1.encoder.chunk_size_line_loop]
  rfl

/-- The digits a list holds in front of position 16, from a position on. -/
def digitsFrom (l : List U8) (s : Nat) : List U8 := (l.take 16).drop s

/-- The digit loop of `chunk_size_line`: from `start`, it writes the hex digits
of `left` in front of the digits already there, most significant first,
leaving positions 16 and on alone. -/
theorem chunk_loop_spec :
    ∀ (n : Nat) (digits : Array U8 18#usize) (start : Usize) (left : U64),
      start.val = n → 1 ≤ n → n ≤ 16 → left.val < 16 ^ n →
      ∃ d s, http1.encoder.chunk_size_line_loop digits start left true = ok (d, s) ∧
        s.val < n ∧
        specBytes (digitsFrom d.val s.val) =
          hexDigitsAux (left.val + 1) left.val (specBytes (digitsFrom digits.val n)) ∧
        d.val.drop 16 = digits.val.drop 16
  | 0, _, _, _, _, h, _, _ => absurd h (by omega)
  | n + 1, digits, start, left, hs, _, hn, hl => by
    rw [chunk_loop_true]
    simp only [lift, bind_ok]
    have hdl : digits.val.length = 18 := array_length digits
    -- the position written
    have hsv : (core.num.Usize.wrapping_sub start 1#usize).val = n := by
      rw [wsub_val start 1#usize (by
        have : (1#usize : Usize).val = 1 := rfl
        omega)]
      have : (1#usize : Usize).val = 1 := rfl
      omega
    generalize core.num.Usize.wrapping_sub start 1#usize = s1 at hsv ⊢
    -- the digit
    have hand : (left &&& 15#u64).val = left.val % 16 := by
      rw [UScalar.val_and]
      exact Nat.and_two_pow_sub_one_eq_mod left.val 4
    have hcast : (UScalar.cast .U8 (left &&& 15#u64)).val = left.val % 16 := by
      rw [UScalar.cast_val_eq, hand]
      exact Nat.mod_eq_of_lt (by simp; omega)
    obtain ⟨hd, hrun, hhd⟩ := hex_digit_spec (UScalar.cast .U8 (left &&& 15#u64))
    rw [hrun, hcast] at *
    simp only [bind_ok]
    obtain ⟨s2, hput, hs2⟩ := put_spec (Array.to_slice digits) s1 hd
    simp only [hput, bind_ok]
    obtain ⟨left1, hshr, hl1, -⟩ := Library.ok_of_spec
      (U64.ShiftRight_IScalar_spec left 4#i32 (by decide) (by decide))
    simp only [hshr, bind_ok]
    have hl1v : left1.val = left.val / 16 := by
      rw [hl1]
      simp [Nat.shiftRight_eq_div_pow]
    have hs2l : s2.val.length = 18 := by
      rw [hs2]
      simp [Array.to_slice]
    have hdv : (Array.from_slice digits s2).val = digits.val.set n hd := by
      rw [Array.from_slice_val digits s2 (by rw [hs2l]; rfl), hs2, hsv, to_slice_val]
    have hkeep : (Array.from_slice digits s2).val.drop 16 = digits.val.drop 16 := by
      rw [hdv]
      exact drop_set_lt _ _ _ _ (by omega)
    have hhere : digitsFrom (Array.from_slice digits s2).val n =
        hd :: digitsFrom digits.val (n + 1) := by
      rw [hdv]
      unfold digitsFrom
      rw [List.take_set]
      exact drop_set_self _ _ _ (by simp [hdl]; omega)
    by_cases hz : left.val < 16
    · -- the last digit: the loop stops
      have hl0 : left1 = 0#u64 := by
        apply UScalar.eq_of_val_eq
        rw [hl1v]
        simp
        omega
      simp only [hl0, bne_self_eq_false, Bool.false_and]
      rw [chunk_loop_false]
      refine ⟨_, _, rfl, by omega, ?_, hkeep⟩
      rw [hsv, hhere]
      simp only [specBytes, List.map_cons, hexDigitsAux, hz, ↓reduceIte, hhd]
      congr 2
      omega
    · -- more digits: the loop goes on one position lower
      have hn1 : 1 ≤ n := by
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · subst h0
          simp at hl
          omega
        · omega
      have hne : (left1 != 0#u64) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro h
        rw [h] at hl1v
        simp at hl1v
        omega
      have hse : (s1 != 0#usize) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro h
        rw [h] at hsv
        simp at hsv
        omega
      simp only [hne, hse, Bool.and_self]
      have hl' : left1.val < 16 ^ n := by
        rw [hl1v, Nat.div_lt_iff_lt_mul (by omega)]
        rw [pow_succ] at hl
        exact hl
      obtain ⟨d, s, hrun2, hslt, hdig, hdrop⟩ :=
        chunk_loop_spec n (Array.from_slice digits s2) s1 left1 hsv hn1 (by omega) hl'
      refine ⟨d, s, hrun2, by omega, ?_, by rw [hdrop, hkeep]⟩
      rw [hdig, hhere, hl1v]
      conv => rhs; unfold hexDigitsAux
      simp only [hz, ↓reduceIte, specBytes, List.map_cons, hhd]
      exact hexDigitsAux_fuel _ _ _ _ (by omega) (by omega)

/-- `chunk_size_line` after its digit loop: CR and LF at positions 16 and 17,
then the octets from the first digit on are written at the start of the room. -/
theorem chunk_size_line_eq (out : Slice U8) (size : U64) (d : Array U8 18#usize) (s : Usize)
    (hloop : http1.encoder.chunk_size_line_loop (Array.repeat 18#usize 48#u8) 16#usize size true =
      ok (d, s)) :
    http1.encoder.chunk_size_line out size = (do
      let s1 ← http1.class.put (Array.to_slice d) 16#usize 13#u8
      let s3 ← http1.class.put (Array.to_slice (Array.from_slice d s1)) 17#usize 10#u8
      let s5 ← http1.class.tail
        (Array.to_slice (Array.from_slice (Array.from_slice d s1) s3)) s
      http1.encoder.write out 0#usize s5) := by
  unfold http1.encoder.chunk_size_line
  dsimp only
  rw [hloop]
  simp only [lift, bind_ok, Array.to_slice_mut]
  rfl

/-- `chunk_size_line`: `chunk-size CRLF` as a sender writes it
(`renderChunkSize`, then CRLF) at the start of the room, when it fits. -/
theorem chunk_size_line_spec (out : Slice U8) (size : U64) :
    ∃ line r, http1.encoder.chunk_size_line out size = ok r ∧
      specBytes line = renderChunkSize size.val ++ CRLF ∧
      r.2.val = overwrite out.val 0 line ∧
      r.1.map (·.val) = (if line.length ≤ out.val.length then some line.length else none) := by
  have hsz : size.val < 16 ^ 16 := by
    have : size.val < 2 ^ 64 := by scalar_tac
    simpa using this
  obtain ⟨d, s, hloop, hslt, hdig, hdrop⟩ :=
    chunk_loop_spec 16 (Array.repeat 18#usize 48#u8) 16#usize size rfl (by omega) (by omega) hsz
  rw [chunk_size_line_eq out size d s hloop]
  have hdl : d.val.length = 18 := array_length d
  obtain ⟨p1, hp1, hp1v⟩ := put_spec (Array.to_slice d) 16#usize 13#u8
  simp only [hp1, bind_ok]
  have hp1l : p1.val.length = 18 := by
    rw [hp1v]
    simp [Array.to_slice]
  obtain ⟨p2, hp2, hp2v⟩ := put_spec (Array.to_slice (Array.from_slice d p1)) 17#usize 10#u8
  simp only [hp2, bind_ok]
  have hp2l : p2.val.length = 18 := by
    rw [hp2v]
    rw [to_slice_val, Array.from_slice_val d p1 (by rw [hp1l]; rfl), List.length_set, hp1l]
  obtain ⟨t, ht, htv⟩ := tail_spec (Array.to_slice (Array.from_slice (Array.from_slice d p1) p2)) s
  simp only [ht, bind_ok]
  -- the octets the tail holds
  have hfull : (Array.from_slice (Array.from_slice d p1) p2).val =
      d.val.take 16 ++ [13#u8, 10#u8] := by
    rw [Array.from_slice_val (Array.from_slice d p1) p2 (by rw [hp2l]; rfl), hp2v]
    rw [to_slice_val]
    rw [Array.from_slice_val d p1 (by rw [hp1l]; rfl), hp1v]
    rw [to_slice_val]
    apply List.ext_getElem
    · simp [hdl]
    · intro i h1 h2
      simp only [List.length_set, hdl] at h1
      simp only [List.getElem_set, List.getElem_append, List.getElem_take]
      by_cases h17 : i = 17
      · subst h17
        simp
      · by_cases h16 : i = 16
        · subst h16
          simp
        · have hi : i < 16 := by omega
          simp [hi, Ne.symm h17, Ne.symm h16]
  have htv' : t.val = digitsFrom d.val s.val ++ [13#u8, 10#u8] := by
    rw [htv]
    rw [to_slice_val]
    rw [hfull, List.drop_append_of_le_length (by simp [hdl]; omega)]
    rfl
  obtain ⟨r, hw, hwv, hwe⟩ := write_spec out 0#usize t
  refine ⟨t.val, r, ?_, ?_, ?_, ?_⟩
  · simpa [Array.to_slice] using hw
  · rw [htv']
    simp only [specBytes, List.map_append] at hdig ⊢
    rw [hdig]
    simp only [digitsFrom, Array.repeat_val]
    simp [renderChunkSize, CRLF, bCR, bLF, specByte]
  · simpa using hwv
  · simpa using hwe

/-! ## Body kinds -/

/-- `same_kind`: whether two body kinds are the same. -/
theorem same_kind_spec (a b : http1.head.BodyKind) :
    ∃ r, http1.encoder.same_kind a b = ok r ∧ (r = true ↔ a = b) := by
  cases a <;> cases b <;> simp [http1.encoder.same_kind]

theorem same_kind_true (a b : http1.head.BodyKind) (h : http1.encoder.same_kind a b = ok true) :
    a = b := by
  obtain ⟨r, hr, hiff⟩ := same_kind_spec a b
  rw [hr, ok.injEq] at h
  exact hiff.mp h

theorem same_kind_refl (a : http1.head.BodyKind) : http1.encoder.same_kind a a = ok true := by
  obtain ⟨r, hr, hiff⟩ := same_kind_spec a a
  rw [hr, hiff.mpr rfl]

theorem refuse_eq {K : Type} {LINES : Usize} (inst : http1.send.Knowledge K)
    (self : http1.encoder.Encoder K LINES) (why : http1.encoder.Refused) :
    http1.encoder.Encoder.refuse inst self why = ok (why, self) := rfl

#print axioms write_spec
#print axioms version_octets_spec
#print axioms sendable_spec
#print axioms hex_digit_spec
#print axioms chunk_loop_spec
#print axioms chunk_size_line_spec
#print axioms same_kind_spec

end Http1Bridge.Encoder
