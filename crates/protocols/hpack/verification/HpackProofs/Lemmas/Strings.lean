module

public import HpackProofs.Effect.Fields
public import HuffmanProofs.Lemmas.DecodeCodec
public import HpackProofs.Lemmas.ParserWork
public import HpackProofs.Lemmas.Static

@[expose] public section

set_option autoImplicit false

/-! # String literals: pure definitions and Huffman prefix lemmas

Pure definitions (`coded`, `HuffResult`, `StrResult`, `IdxResult`) and
pure prefix/bit-flag lemmas for HPACK string literals (RFC 7541 section 5.2).
Effect lemmas for `drain`, `put_huffman`, `read_string`, and `put_static`
live in `HpackProofs.Effect.Strings`. -/

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_hpack
open fictionet_proto_huffman
open Fictionet.Spec.Huffman Fictionet.Spec.Huffman.Facts
open PrefixIntRefines (oct)
open HuffmanRefines (Ready pend feed drain feed_spec)

namespace HpackRefines

theorem ready_holds {data out : List UInt8} {d : huffman.Decode} (h : Ready data out d) :
    Holds data out d.state.val :=
  h.holds

theorem ready_mk {data out : List UInt8} {d : huffman.Decode}
    (h1 : d.count = 0#u8) (h2 : d.error = false) (h3 : d.failed = false) (h4 : d.ended = false)
    (h5 : Holds data out d.state.val) : Ready data out d :=
  Ready.ofFields (by rw [h1]; rfl) h2 h3 h4 h5

/-! ## The decoded symbols so far are a prefix of the decoding -/

theorem drain_prefix : ∀ (k : Nat) (d d' : huffman.Decode) (acc o : List UInt8),
    drain k d acc = .ok (o, d') → acc <+: o
  | 0, d, d', acc, o, h => by
    simp only [drain, Except.ok.injEq, Prod.mk.injEq] at h
    rw [h.1]
  | k + 1, d, d', acc, o, h => by
    simp only [drain] at h
    split at h
    · exact (List.prefix_append acc _).trans (drain_prefix k _ d' _ o h)
    · cases h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rw [h.1]
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rw [h.1]

theorem feed_prefix : ∀ (bs : List UInt8) (d d' : huffman.Decode) (acc o : List UInt8),
    feed bs d acc = .ok (o, d') → acc <+: o
  | [], d, d', acc, o, h => by
    simp only [feed, Except.ok.injEq, Prod.mk.injEq] at h
    rw [h.1]
  | b :: bs, d, d', acc, o, h => by
    simp only [feed] at h
    split at h
    · split at h
      · rename_i acc' d'' hd
        exact (drain_prefix 3 _ _ _ _ hd).trans (feed_prefix bs _ d' _ o h)
      · cases h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rw [h.1]

/-- The symbols a ready decoder holds after some data are a prefix of what
the data and anything after it decode to. -/
theorem ready_prefix {data out : List UInt8} {d : huffman.Decode} (hd : Ready data out d)
    (rest s : List UInt8) (hs : HuffmanDecodesTo (data ++ rest) s) : out <+: s := by
  rcases feed_spec rest data out d hd with ⟨o, e, hf, hr⟩ | hbad
  · have := holds_decodes (ready_holds hr) hs
    rw [← this.1]
    exact feed_prefix rest d e out o hf
  · repeat (first | casesm* _ ∧ _ | casesm* ∃ _, _)
    rename_i r m hb
    exact absurd hs (eos_not_decodes r m hb)

/-- The block's octets `[start, pos)`. -/
def coded (block : Slice U8) (start pos : Nat) : List UInt8 :=
  octs ((block.val.drop start).take (pos - start))

theorem coded_split (block : Slice U8) (start p e : Nat) (h1 : start ≤ p) (h2 : p ≤ e) :
    coded block start e = coded block start p ++ coded block p e := by
  simp only [coded, octs, ← List.map_append]
  congr 1
  have : e - start = (p - start) + (e - p) := by omega
  rw [this, List.take_add, List.drop_drop]
  congr 3
  omega

theorem coded_succ (block : Slice U8) (start pos : Nat) (h1 : start ≤ pos)
    (h2 : pos < block.val.length) :
    coded block start (pos + 1) = coded block start pos ++ [oct block.val[pos]] := by
  rw [coded_split block start pos (pos + 1) h1 (by omega)]
  congr 1
  simp only [coded, octs, Nat.add_sub_cancel_left, List.take_one, List.drop_eq_getElem_cons h2,
    List.head?_cons, Option.toList_some, List.map_cons, List.map_nil]

/-- What decoding Huffman-coded `data` into the arena may end with: the
decoding, written after `cur`; the decoding error, when the data does not
decode; or a full arena, when the data does not decode or its decoding does
not fit. -/
def HuffResult (data : List UInt8) (budget used : Nat) (cur : List UInt8) (done : List Hpack.Decoded)
    (out' : decoder.Fields) : core.result.Result Unit decoder.DecodeError → Prop
  | .Ok () => ∃ s, huffmanDecode data = some s ∧ Arena out' done (cur ++ s)
  | .Err .Compression => huffmanDecode data = none
  | .Err .TooLarge => huffmanDecode data = none ∨
      ∃ s, huffmanDecode data = some s ∧ budget < used + cur.length + s.length

theorem none_of_eos {data out rest : List UInt8} (r more : Bits)
    (h : octetsBits data = huffBits out ++ (symBits eos ++ r) ++ more) :
    huffmanDecode (data ++ rest) = none := by
  cases hd : huffmanDecode (data ++ rest) with
  | none => rfl
  | some s =>
    have := (huffmanDecode_iff _ _).mp hd
    refine absurd this (eos_not_decodes (out := out) r (more ++ octetsBits rest) ?_)
    rw [octetsBits_append, h]; simp [List.append_assoc]

theorem cast_u64_usize (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  apply UScalar.cast_val_mod_pow_greater_numBits_eq
  simp only [UScalarTy.numBits]
  cases System.Platform.numBits_eq <;> simp_all

/-- The flag bits of a representation's first octet. -/
theorem bits_high : ∀ n, n < 256 → ((n &&& 128 ≠ 0 ↔ 128 ≤ n) ∧
    (n < 128 → (n &&& 64 ≠ 0 ↔ 64 ≤ n)) ∧ (n < 64 → (n &&& 32 ≠ 0 ↔ 32 ≤ n)) ∧
    (n < 32 → (n &&& 16 ≠ 0 ↔ 16 ≤ n))) := by decide +kernel

theorem and_flag (x m : U8) : (x &&& m != 0#u8) = decide (x.val &&& m.val ≠ 0) := by
  have : (x &&& m).val = x.val &&& m.val := UScalar.val_and x m
  by_cases h : x.val &&& m.val = 0
  · have e : x &&& m = 0#u8 := by
      apply UScalar.val_eq_imp; rw [this, h]; rfl
    simp [e, h]
  · have e : x &&& m ≠ 0#u8 := by
      intro e; apply h; rw [← this, e]; rfl
    simp [e, h]

theorem u8_lt (x : U8) : x.val < 256 := by have := x.hmax; simp at this; omega

theorem coded_flag (x : U8) : (x &&& 128#u8 != 0#u8) = decide (128 ≤ x.val) := by
  rw [and_flag]
  have := (bits_high x.val (u8_lt x)).1
  show decide (x.val &&& 128 ≠ 0) = _
  exact decide_eq_decide.mpr this

/-- Named success witness for `StrResult`. -/
structure StrOk (L : Hpack.Limits) (here : List UInt8) (block : Slice U8) (start : Nat)
    (cur : List UInt8) (done : List Hpack.Decoded) (out' : decoder.Fields) (e : Usize) where
  str : List UInt8
  read_eq : Hpack.Reference.readStr L here = some (str, octs (block.val.drop e.val))
  arena : Arena out' done (cur ++ str)
  start_lt : start < e.val
  e_le : e.val ≤ block.length

/-- What reading a string literal into the arena may end with: the string,
written after `cur`, and the position after it; the decoding error, when no
string literal is there; or a full arena, when none is there or it does not
fit. -/
def StrResult (L : Hpack.Limits) (here : List UInt8) (block : Slice U8) (start : Nat) (budget used : Nat)
    (cur : List UInt8) (done : List Hpack.Decoded) (out' : decoder.Fields) :
    core.result.Result Usize decoder.DecodeError → Prop
  | .Ok e => Nonempty (StrOk L here block start cur done out' e)
  | .Err .Compression => Hpack.Reference.readStr L here = none
  | .Err .TooLarge => Hpack.Reference.readStr L here = none ∨
      ∃ s r', Hpack.Reference.readStr L here = some (s, r') ∧ budget < used + cur.length + s.length

theorem octs_drop_cons (block : Slice U8) (pos : Nat) (h : pos < block.val.length) :
    octs (block.val.drop pos) = oct block.val[pos] :: octs (block.val.drop (pos + 1)) := by
  rw [List.drop_eq_getElem_cons h]; rfl

/-- What writing the entry an index names may end with: its name, and its
value too when `whole`, written after `cur`, with the name's length; the
decoding error, when the index names nothing; or a full arena, when the
entry does not fit. -/
def IdxResult (look : Option Hpack.Field) (whole : Bool) (budget used : Nat) (cur : List UInt8)
    (done : List Hpack.Decoded) (out' : decoder.Fields) :
    core.result.Result Usize decoder.DecodeError → Prop
  | .Ok n => ∃ e, look = some e ∧ n.val = e.name.length ∧
      Arena out' done (cur ++ e.name ++ (if whole then e.value else []))
  | .Err .Compression => look = none
  | .Err .TooLarge => ∃ e, look = some e ∧
      budget < used + cur.length + e.name.length + (if whole then e.value.length else 0)

end HpackRefines
