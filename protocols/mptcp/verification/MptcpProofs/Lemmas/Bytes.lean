import MptcpProofs.Effect.Bytes
import Mptcp.Facts.Core

/-! # The MPTCP option buffer and its readers

Bridges the pure buffer effects in `MptcpProofs.Effect.Bytes` to the RFC
spec's `MptcpSpec.beNat` over `wire`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_mptcp
open MptcpProofs.Effect

namespace MptcpOptionBytes

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem returns {α : Type} {result : Result α} {post : α → Prop} (h : result ⦃ post ⦄) :
    ∃ value, result = .ok value ∧ post value :=
  MptcpProofs.Effect.returns h

/-- Translated octets as the spec reads them. -/
abbrev wire (l : List U8) : List UInt8 := l.map (fun x => UInt8.ofBitVec x.bv)

@[simp] theorem wire_length (l : List U8) : (wire l).length = l.length := by simp [wire]

theorem unwire (l : List U8) : (wire l).map (fun b : UInt8 => (⟨b.toBitVec⟩ : U8)) = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [wire, List.map_cons, List.map_map] at ih ⊢
    rw [ih]

/-- The spec's big-endian value of translated octets is the prelude's. -/
theorem beNat_wire (l : List U8) : MptcpSpec.beNat (wire l) = Wire.beNat l := by
  simp only [MptcpSpec.beNat]
  rw [unwire]

theorem arr_index {n : Usize} (a : Std.Array U8 n) (i : Usize) (h : i.val < n.val) :
    Std.Array.index_usize a i = ok a.val[i.val]! :=
  MptcpProofs.Effect.arr_index a i h

theorem octet_eq (buf : Std.Array U8 40#usize) (i : Usize) :
    mptcp.octet buf i = ok (buf.val.getD i.val 0#u8) :=
  octet_effect buf i

theorem be_val (buf : Std.Array U8 40#usize) (start width : Usize) (hw : width.val ≤ 8)
    (hs : start.val + width.val ≤ 40) :
    ∃ x, mptcp.be buf start width = ok x ∧
      x.val = Wire.beNat ((buf.val.drop start.val).take width.val) :=
  be_val_effect buf start width hw hs

theorem octets_val (N : Usize) (buf : Std.Array U8 40#usize) (start : Usize)
    (hs : start.val + N.val ≤ 40) :
    ∃ y, mptcp.octets N buf start = ok y ∧ y.val = (buf.val.drop start.val).take N.val :=
  octets_val_effect N buf start hs

end MptcpOptionBytes
