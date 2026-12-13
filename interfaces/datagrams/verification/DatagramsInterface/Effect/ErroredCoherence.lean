import DatagramsInterface.Effect.ErroredBytes
import DatagramsInterface.Effect.ErroredOriginalHeader
import DatagramsInterface.Effect.ErroredMessage
import DatagramsInterface.Lemmas.Read

/-! # Carrier invariants for typed ICMP errors -/

open Aeneas Aeneas.Std Result fictionet_interface_datagrams

set_option autoImplicit false

namespace DatagramsEffect

/-- A carrier quote contains the recorded endpoints at the IP header offsets. -/
inductive CoherentQuote (v4 : Bool) (header : Slice U8) :
    DatagramEndpoints → Prop
  | v4 {source destination : U32} (family : v4 = true) (minimum : 20 ≤ header.length)
      (source_bytes : (core.num.U32.to_be_bytes source).val = (header.val.drop 12).take 4)
      (destination_bytes : (core.num.U32.to_be_bytes destination).val = (header.val.drop 16).take 4) :
      CoherentQuote v4 header (.V4 source destination)
  | v6 {source destination : U128} (family : v4 = false) (minimum : 40 ≤ header.length)
      (source_bytes : (core.num.U128.to_be_bytes source).val = (header.val.drop 8).take 16)
      (destination_bytes : (core.num.U128.to_be_bytes destination).val = (header.val.drop 24).take 16) :
      CoherentQuote v4 header (.V6 source destination)

/-- Trimming a validated quote after the fixed header preserves its endpoint octets. -/
theorem CoherentQuote.prefix {v4 : Bool} {packet header : Slice U8} {n : Nat}
    {endpoints : DatagramEndpoints} (coherent : CoherentQuote v4 packet endpoints)
    (minimum : (if v4 then 20 else 40) ≤ n)
    (trimmed : header.val = packet.val.take n) : CoherentQuote v4 header endpoints := by
  cases coherent with
  | v4 family length source destination =>
    have needed : 20 ≤ n := by simpa [family] using minimum
    refine .v4 family ?_ ?_ ?_
    · show 20 ≤ header.val.length
      rw [trimmed, List.length_take]
      exact Nat.le_min.mpr ⟨needed, length⟩
    · rw [source, trimmed, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    · rw [destination, trimmed, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  | v6 family length source destination =>
    have needed : 40 ≤ n := by simpa [family] using minimum
    refine .v6 family ?_ ?_ ?_
    · show 40 ≤ header.val.length
      rw [trimmed, List.length_take]
      exact Nat.le_min.mpr ⟨needed, length⟩
    · rw [source, trimmed, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    · rw [destination, trimmed, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

/-- The carrier's typed quote and message kind agree with the validated wire slices. -/
structure CoherentError (e : Errored (Slice U8)) : Prop where
  quote : ∀ original, ErroredSharedASliceU8.original_header e = ok original →
    CoherentQuote (match e.control_endpoints with | .V4 _ _ => true | .V6 _ _ => false)
      original e.quoted_endpoints
  kind : ∀ bytes, ErroredSharedASliceU8.bytes e = ok bytes → e.icmp.kind = bytes.val.headD 0#u8

/-- A recorded wire kind agrees with the start of a nonempty ICMP body. -/
theorem errored_kind_readback (e : Errored (Slice U8))
    (kind : e.icmp.kind = e.packet.val.getD e.start.val 0#u8)
    (nonempty : e.start.val < e.end.val) (bounded : e.end.val ≤ e.packet.length)
    (bytes : Slice U8) (read : ErroredSharedASliceU8.bytes e = ok bytes) :
    e.icmp.kind = bytes.val.headD 0#u8 := by
  rw [errored_bytes_eq, Result.ok.injEq] at read
  subst bytes
  rw [DatagramsInterface.withinSlice_val, U32.cast_Usize_val_eq, U32.cast_Usize_val_eq]
  simp only [Nat.le_of_lt nonempty, bounded, and_self, ↓reduceIte]
  rw [kind, show ∀ l : List U8, l.headD 0#u8 = l.getD 0 0#u8 from by intro l; cases l <;> rfl]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_slice _ _ _ _ ⟨bounded, by omega⟩]
  simp only [Nat.add_zero]

/-- The original header is the validated prefix of the carrier's quoted packet. -/
theorem errored_original_prefix (e : Errored (Slice U8)) (quote original : Slice U8)
    (quoted : quote.val = e.packet.val.slice (e.start.val + 8) e.end.val)
    (start : e.start.val + 8 ≤ e.upper.val) (stop : e.upper.val ≤ e.end.val)
    (bounded : e.end.val ≤ e.packet.length)
    (read : ErroredSharedASliceU8.original_header e = ok original) :
    original.val = quote.val.take (e.upper.val - (e.start.val + 8)) := by
  rw [errored_original_header_eq, Result.ok.injEq] at read
  subst original
  rw [DatagramsInterface.withinSlice_val, core.num.Usize.saturating_add_val_eq,
    U32.cast_Usize_val_eq, U32.cast_Usize_val_eq]
  change (if min (UScalar.max .Usize) (e.start.val + 8) ≤ e.upper.val ∧
    e.upper.val ≤ e.packet.length then _ else _) = _
  simp only [show (8#usize).val = 8 from rfl]
  have limit : e.start.val + 8 ≤ UScalar.max .Usize := by
    have := e.upper.hBounds
    scalar_tac
  rw [Nat.min_eq_right limit, ite_eq_left (And.intro start (stop.trans bounded)), quoted]
  simp only [List.slice, List.take_take, Nat.min_eq_left (Nat.sub_le_sub_right stop _)]

/-- Publish matching ICMP metadata after validating the packet and quote on the caller frame. -/
theorem coherent_error_from_frame (e : Errored (Slice U8)) (frame quote : Slice U8)
    (packet : e.packet.val = frame.val.slice 0 e.end.val)
    (quoted : quote.val = frame.val.slice (e.start.val + 8) e.end.val)
    (validated : CoherentQuote (match e.control_endpoints with | .V4 _ _ => true | .V6 _ _ => false)
      quote e.quoted_endpoints)
    (minimum : (match e.control_endpoints with | .V4 _ _ => 20 | .V6 _ _ => 40) ≤
      e.upper.val - (e.start.val + 8))
    (start : e.start.val + 8 ≤ e.upper.val) (stop : e.upper.val ≤ e.end.val)
    (bounded : e.end.val ≤ e.packet.length)
    (kind : e.icmp.kind = frame.val.getD e.start.val 0#u8) : CoherentError e := by
  have onPacket : quote.val = e.packet.val.slice (e.start.val + 8) e.end.val := by
    rw [quoted, packet]
    simp only [List.slice, List.drop_zero, Nat.sub_zero, List.drop_take, List.take_take, Nat.min_self]
  have readable : e.icmp.kind = e.packet.val.getD e.start.val 0#u8 := by
    rw [kind, packet]
    simp only [List.slice, List.drop_zero, Nat.sub_zero, List.getD_eq_getElem?_getD]
    rw [List.getElem?_take_of_lt (by omega)]
  refine ⟨fun original read => ?_, errored_kind_readback e readable (by omega) bounded⟩
  apply validated.prefix ?_ (errored_original_prefix e quote original onPacket start stop bounded read)
  cases family : e.control_endpoints <;> simpa [family] using minimum

end DatagramsEffect
