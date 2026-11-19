module

public import MptcpRustProofs.Witness
public import FictionetProtoMptcp.Groups.mptcp_Encoder
import all Aeneas.Data.List.List
import all Aeneas.Std.Array.Core
import all Aeneas.Std.Array.ArraySlice
import all Aeneas.Std.Scalar.CheckedOps.Add
import all Aeneas.Std.Scalar.Core
import all Aeneas.Std.Slice

public section

open Aeneas Aeneas.Std Result
open fictionet_engine_mptcp fictionet_proto_mptcp

namespace MptcpRustProofs.DataFinCodec

open Witness

attribute [local cbv_eval] bind_ok Result.match.ok
attribute [local cbv_opaque] Result.ok Aeneas.Std.bind Result.match

@[local cbv_eval]
private theorem kind_byte : mptcp.KIND = 30#u8 := by rw [mptcp.KIND]

private theorem fits_usize {n : Nat} (h : n < 2 ^ 32) : n < 2 ^ UScalarTy.Usize.numBits := by
  simp only [UScalarTy.Usize_numBits_eq]
  rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> omega

@[local cbv_eval]
private theorem usize_from_byte (byte : U8) :
    core.convert.num.FromUsizeU8.from byte =
      UScalar.ofNatCore byte.val (fits_usize (by scalar_tac)) := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.ofNatCore_val_eq]
  change (byte.bv.setWidth UScalarTy.Usize.numBits).toNat = byte.val
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (fits_usize (by scalar_tac))]
  rfl

private def addChecked (a b : Usize) := Usize.checked_add a b

attribute [local cbv_opaque] addChecked

@[local cbv_eval]
private theorem usize_checked_add (a b : Usize) :
    Usize.checked_add a b = if h : a.val + b.val < 2 ^ 32 then
      some (UScalar.ofNatCore (a.val + b.val) (fits_usize h)) else addChecked a b := by
  split
  · rename_i small
    have sumFits := fits_usize small
    have law := Usize.checked_add_bv_spec a b
    cases added : Usize.checked_add a b with
    | none =>
      rw [added] at law
      simp only [Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq] at law sumFits
      omega
    | some n =>
      rw [added] at law
      exact congrArg some (UScalar.eq_of_val_eq (law.2.1.trans (UScalar.ofNatCore_val_eq _).symm))
  · rfl

@[local cbv_eval]
private theorem byte_cast (n : Usize) :
    UScalar.cast .U8 n = ⟨BitVec.ofNat 8 n.val⟩ :=
  UScalar.eq_of_val_eq (UScalar.cast_val_eq .U8 n)

def noBacking : Slice U8 := Slice.from [] (by simp)

/-- The encoding guard decides exactly the DATA_FIN value restriction. -/
theorem fin_guard (d : mptcp.Dss) :
    d.valid_fin ⦃ allowed => allowed = true ↔
      (d.data_fin = true → ∃ m, d.mapping = some m ∧ m.data_level_length ≠ 0#u16) ⦄ := by
  cases flag : d.data_fin <;> cases mapping : d.mapping <;>
    simp [mptcp.Dss.valid_fin, flag, mapping]

noncomputable def encode (option : mptcp.MptcpOption) : Result (Option (List U8)) := do
  let result ← option.emitter noBacking
  match result with
  | .Ok writer => ok (some (writer.bytes.val.take writer.length.val))
  | .Err _ => ok none

noncomputable def encodeStandalone : Result (Option (List U8)) := do
  let fin ← dss.standalone_fin 1#u64 none .Negotiated
  encode (.Dss fin)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1500000 in
/-- The translated encoder emits the exact standalone DATA_FIN option. -/
theorem encode_standalone_fin :
    encodeStandalone = ok (some (standaloneWire 0#u8 0xff#u8 0xfd#u8)) := by
  rw [encodeStandalone, standalone_fin_wire.1, bind_ok]
  cbv

/-- The translated sender, encoder, parser and fit check agree on a
checksum-bearing standalone FIN. -/
theorem standalone_fin_roundtrip :
    (do
      let result ← encodeStandalone
      match result with
      | some bytes => receiveStandalone bytes
      | none => ok none) = ok (some true) := by
  rw [encode_standalone_fin, bind_ok]
  exact standalone_fin_wire.2.2

def invalidInfiniteFin : mptcp.MptcpOption :=
  .Dss ⟨none, some ⟨.Long 1#u64, 1#u32, 0#u16, none⟩, true⟩

set_option maxRecDepth 16384 in
/-- The codec refuses to send DATA_FIN with the reserved infinite length. -/
theorem emit_rejects_infinite_fin :
    invalidInfiniteFin.emitter noBacking = ok (.Err .Value) := by
  cbv

#print axioms standalone_fin_roundtrip
#print axioms emit_rejects_infinite_fin
#print axioms fin_guard

end MptcpRustProofs.DataFinCodec
