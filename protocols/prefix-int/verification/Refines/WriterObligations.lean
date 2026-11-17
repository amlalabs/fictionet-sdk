module

public import Refines.Writer
public import Refines.Interface

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_prefix_int PrefixInt PrefixIntFacts PrefixIntRefines

namespace PrefixIntObligations

/-- Conversion of the specification's prefix size to the native argument. -/
def nativePrefix (N : PrefixSize) : U8 :=
  U8.ofNatCore N.n (by have := N.le_eight; change N.n < 256; omega)

def nativeByte (b : UInt8) : U8 := U8.ofNatCore b.toNat b.toNat_lt

def nativeValue (v : Nat) : U64 :=
  U64.ofNatCore (v % 2 ^ 64) (Nat.mod_lt _ (by decide))

theorem nativePrefix_val (N : PrefixSize) : (nativePrefix N).val = N.n := rfl

theorem nativeByte_val (b : UInt8) : (nativeByte b).val = b.toNat := rfl

theorem nativeValue_val (v : Nat) (h : v ≤ 2 ^ 64 - 1) : (nativeValue v).val = v := by
  simp only [nativeValue, U64.ofNatCore, UScalar.ofNatCore_val_eq]
  exact Nat.mod_eq_of_lt (by omega)

/-- The caller's output buffer, with the size the translated writer gave. -/
def room (n : Usize) : Slice U8 :=
  Slice.from (List.replicate n.val 0#u8) (by simp only [List.length_replicate]; scalar_tac)

theorem room_length (n : Usize) : (room n).val.length = n.val := by simp [room]

/-- Run the translated constructor, size query and emitter. This driver
    only converts their arguments and results; it contains no encoding rule. -/
noncomputable def writeBytes (N : PrefixSize) (flags : UInt8) (v : Nat) : Option (List UInt8) :=
  if v ≤ 2 ^ 64 - 1 then
    match (prefix_int.PutInteger.new (nativePrefix N) (nativeByte flags) (nativeValue v)).match with
    | .ok (.Ok e) =>
      match (prefix_int.PutInteger.size (nativePrefix N) (nativeValue v)).match with
      | .ok n =>
        match (prefix_int.PutInteger.Insts.Fictionet_codecEmitEmit.emit e (room n)).match with
        | .ok ((used, true), _, out) => some ((out.val.take used.val).map oct)
        | _ => none
      | _ => none
    | _ => none
  else none

noncomputable def writeSize (N : PrefixSize) (v : Nat) : Nat :=
  match (prefix_int.PutInteger.size (nativePrefix N) (nativeValue v)).match with
  | .ok n => n.val
  | _ => 0

noncomputable def writer : Interface.Writer := ⟨writeBytes, writeSize⟩

theorem write_eq (N : PrefixSize) (flags : UInt8) (v : Nat) (hv : v ≤ 2 ^ 64 - 1) :
    writeBytes N flags v = Interface.rfcWriter.encode N flags v := by
  by_cases hf : flags.toNat % 2 ^ N.n = 0
  · obtain ⟨e, he, _, _, hb⟩ :=
      (encode_refines N (nativePrefix N) (nativePrefix_val N) (nativeByte flags) (nativeValue v)).2
        (by simpa only [nativeByte_val] using hf)
    obtain ⟨n, hn, hlen⟩ := size_spec N (nativePrefix N) (nativePrefix_val N) (nativeValue v)
    simp only [nativeByte_val, nativeValue_val v hv] at hb hlen
    have hflags := (Interface.rfcWriter_obligations (2 ^ 64 - 1)).size N flags v
      (rfcEncode N (flags.toNat / 2 ^ N.n) v) (by simp [Interface.rfcWriter, hf])
    change (rfcEncode N (flags.toNat / 2 ^ N.n) v).length = (rfcEncode N 0 v).length at hflags
    have hroom : (bytesOf e).length ≤ (room n).val.length := by
      rw [hb, room_length, hflags, ← hlen]
    obtain ⟨used, e', out, hem, hout⟩ := emit_whole e (room n) hroom
    simp only [writeBytes, hv, ↓reduceIte, he, hn, hem, Result.match.ok, hout, hb,
      Interface.rfcWriter, hf]
  · have he := (encode_refines N (nativePrefix N) (nativePrefix_val N)
      (nativeByte flags) (nativeValue v)).1 (by simpa only [nativeByte_val] using hf)
    simp only [writeBytes, hv, ↓reduceIte, he, Result.match.ok, Interface.rfcWriter, hf]

theorem size_eq (N : PrefixSize) (v : Nat) (hv : v ≤ 2 ^ 64 - 1) :
    writeSize N v = Interface.rfcWriter.size N v := by
  obtain ⟨n, hn, hlen⟩ := size_spec N (nativePrefix N) (nativePrefix_val N) (nativeValue v)
  simp only [nativeValue_val v hv] at hlen
  simpa only [writeSize, hn, Result.match.ok, Interface.rfcWriter] using hlen

/-- All writer fields, over the actual translated functions, for every
    prefix, flag octet and value in the native value range. -/
theorem writer_obligations : Interface.WriterObligations writer (2 ^ 64 - 1) where
  flags N flags v hf := by
    by_cases hv : v ≤ 2 ^ 64 - 1
    · change writeBytes N flags v = none
      rw [write_eq N flags v hv]
      exact (Interface.rfcWriter_obligations (2 ^ 64 - 1)).flags N flags v hf
    · simp only [writer, writeBytes, hv, ↓reduceIte]
  encode N flags v hf hv := by
    obtain ⟨out, he, allowed⟩ :=
      (Interface.rfcWriter_obligations (2 ^ 64 - 1)).encode N flags v hf hv
    refine ⟨out, ?_, allowed⟩
    change writeBytes N flags v = some out
    rw [write_eq N flags v hv]
    exact he
  size N flags v out he := by
    have hv : v ≤ 2 ^ 64 - 1 := by
      by_contra hn
      simp only [writer, writeBytes, hn, ↓reduceIte, reduceCtorEq] at he
    change writeBytes N flags v = some out at he
    rw [write_eq N flags v hv] at he
    change out.length = writeSize N v
    rw [size_eq N v hv]
    exact (Interface.rfcWriter_obligations (2 ^ 64 - 1)).size N flags v out he

#print axioms writer_obligations

end PrefixIntObligations
