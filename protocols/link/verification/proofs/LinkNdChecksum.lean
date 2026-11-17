import FictionetProtoLink
import CodecMeaning.Checksum
import LinkNdChecksumFacts

open Aeneas Aeneas.Std Result
open fictionet_proto_link fictionet_codec Wire CodecMeaning

namespace LinkNdChecksum

def destination (e : ndp.Envelope) : U128 :=
  if e.extension_length = 0#usize then e.destination
  else e.checksum_destination.getD e.destination

def pseudoStart (e : ndp.Envelope) : Bytes :=
  (core.num.U128.to_be_bytes e.source).val ++
    (core.num.U128.to_be_bytes (destination e)).val ++ [0#u8, 58#u8]

theorem checksum_spec (e : ndp.Envelope) :
    ∃ sum, ndp.checksum e = ok sum ∧ Holds sum (pseudoStart e) := by
  let initial : checksum.Internet := ⟨0#u16, none⟩
  let source := core.num.U128.to_be_bytes e.source
  let dest := core.num.U128.to_be_bytes (destination e)
  let protocol := Array.make 2#usize [0#u8, 58#u8]
  obtain ⟨p, tick, rest, hp, hs⟩ := step_buffer (fun a : Array U8 16#usize => a.to_slice)
    (Array.Insts.CoreConvertAsRefSlice U8 16#usize) array_as_ref initial 0#u64 source
  let first := source.val.foldl ibyte initial
  obtain ⟨p1, tick1, rest1, hp1, hs1⟩ := step_buffer (fun a : Array U8 16#usize => a.to_slice)
    (Array.Insts.CoreConvertAsRefSlice U8 16#usize) array_as_ref first 0#u64 dest
  let second := dest.val.foldl ibyte first
  obtain ⟨p2, tick2, rest2, hp2, hs2⟩ := step_buffer (fun a : Array U8 2#usize => a.to_slice)
    (Array.Insts.CoreConvertAsRefSlice U8 2#usize) array_as_ref second 0#u64 protocol
  simp only [Array.val_to_slice] at hs hs1 hs2
  refine ⟨protocol.val.foldl ibyte second, ?_, ?_⟩
  · unfold ndp.checksum
    simp only [new_spec, lift, bind_ok]
    rw [hp, bind_ok, hs, bind_ok]
    simp only [uncurry_apply_pair]
    have select :
        (if e.extension_length = 0#usize then ok (first, e.destination)
         else do
           let d ← match e.checksum_destination with
             | none => ok e.destination
             | some d => ok d
           ok (first, d)) = ok (first, destination e) := by
      unfold destination
      split <;> cases e.checksum_destination <;> simp
    erw [select, bind_ok]
    simp only [uncurry_apply_pair]
    erw [hp1, bind_ok, hs1, bind_ok]
    simp only [uncurry_apply_pair]
    erw [hp2, bind_ok, hs2, bind_ok]
    simp only [uncurry_apply_pair]
  · have h1 := holds_foldl source.val initial [] holds_new
    have h2 := holds_foldl dest.val first source.val (by simpa [first] using h1)
    have h3 := holds_foldl protocol.val second (source.val ++ dest.val) h2
    simpa [pseudoStart, source, dest, protocol] using h3

#print axioms checksum_spec

def suffix (length : Usize) : Bytes :=
  (if length.val % 2 = 0 then [] else [0#u8]) ++
    (core.num.U32.to_be_bytes (UScalar.cast .U32 length)).val

theorem checksum_value_spec (sum : checksum.Internet) (length : Usize) :
    ∃ value, ndp.checksum_value sum length = ok (.Ok value) ∧
      ∀ bytes, Holds sum bytes → value.val = internetChecksum (bytes ++ suffix length) := by
  let padding := Array.make 1#usize [0#u8]
  let word := core.num.U32.to_be_bytes (UScalar.cast .U32 length)
  let padded := if length.val % 2 = 0 then sum else padding.val.foldl ibyte sum
  obtain ⟨p, tick, rest, hp, hs⟩ := step_buffer (fun a : Array U8 1#usize => a.to_slice)
    (Array.Insts.CoreConvertAsRefSlice U8 1#usize) array_as_ref sum 0#u64 padding
  obtain ⟨p1, tick1, rest1, hp1, hs1⟩ := step_buffer (fun a : Array U8 4#usize => a.to_slice)
    (Array.Insts.CoreConvertAsRefSlice U8 4#usize) array_as_ref padded 0#u64 word
  simp only [Array.val_to_slice] at hs hs1
  obtain ⟨remainder, hr, hrval⟩ := Library.ok_of_spec
    (Usize.rem_spec length (y := 2#usize) (by decide))
  change remainder.val = length.val % 2 at hrval
  have hz : remainder = 0#usize ↔ length.val % 2 = 0 := by
    constructor
    · intro h
      have hzero : remainder.val = 0 := congrArg UScalar.val h
      omega
    · intro h
      apply UScalar.eq_of_val_eq
      change remainder.val = 0
      omega
  obtain ⟨value, hv, _⟩ := Library.ok_of_spec (value_spec (word.val.foldl ibyte padded))
  refine ⟨value, ?_, ?_⟩
  · unfold ndp.checksum_value
    simp only [lift, bind_ok]
    rw [hr, bind_ok]
    have pad_step :
        (if remainder != 0#usize then do
          let p ← fictionet_core.piece.Piece.new (Array.Insts.CoreConvertAsRefSlice U8 1#usize) padding
          let (_, next, _) ← checksum.Internet.Insts.Fictionet_coreSMU8.step
            (fictionet_core.piece.Piece.Insts.Fictionet_coreSourceU8
              (Array.Insts.CoreConvertAsRefSlice U8 1#usize)) sum 0#u64 p
          ok next
         else ok sum) = ok padded := by
      by_cases he : length.val % 2 = 0
      · have zero := hz.mpr he
        simp [zero, padded, he]
      · have nonzero : remainder ≠ 0#usize := fun h => he (hz.mp h)
        simp only [bne_iff_ne.mpr nonzero, ↓reduceIte, hp, bind_ok, hs, uncurry_apply_pair]
        simp only [padded, he, ↓reduceIte]
    erw [pad_step, bind_ok]
    erw [hp1, bind_ok, hs1, bind_ok]
    simp only [uncurry_apply_pair]
    rw [hv, bind_ok]
  · intro bytes hbytes
    have hpad : Holds padded (bytes ++ (if length.val % 2 = 0 then [] else [0#u8])) := by
      by_cases he : length.val % 2 = 0
      · simpa [padded, he] using hbytes
      · simpa [padded, he, padding] using holds_foldl padding.val sum bytes hbytes
    have hfinished := holds_foldl word.val padded _ hpad
    have hm := value_holds (word.val.foldl ibyte padded) _ hfinished
    simpa only [hv, WP.spec_ok, suffix, word, List.append_assoc] using hm

#print axioms checksum_value_spec

theorem checksum_value_refines (e : ndp.Envelope) (ip : Link.Nd.IpFields)
    (sum : checksum.Internet) (length : Usize) (data : Bytes)
    (hsource : beBytes 16 e.source.val = ip.src.toList.map Link.toWire)
    (hdestination : beBytes 16 (destination e).val = ip.pseudoDestination.toList.map Link.toWire)
    (hstate : Holds sum (pseudoStart e ++ data)) (hlength : length.val = data.length) :
    ∃ value, ndp.checksum_value sum length = ok (.Ok value) ∧
      value.val = 65535 - Link.Nd.onesSum
        (Link.Nd.pseudoHeader ip.src ip.pseudoDestination data.length ++ data.map Link.ofWire) := by
  obtain ⟨value, hcall, hvalue⟩ := checksum_value_spec sum length
  refine ⟨value, hcall, ?_⟩
  rw [hvalue _ hstate]
  have hword : (core.num.U32.to_be_bytes (UScalar.cast .U32 length)).val =
      beBytes 4 data.length := by
    rw [u32_to_be_bytes, UScalar.cast_val_eq]
    change beBytes 4 (length.val % 4294967296) = _
    rw [hlength]
    exact beBytes_beNat.beBytes_mod 4 data.length
  simpa only [pseudoStart, suffix, u128_to_be_bytes, hsource, hdestination,
    hword, hlength, List.append_assoc] using
    LinkNdChecksumFacts.checksum_accumulated ip.src ip.pseudoDestination data

theorem checksum_valid_refines (e : ndp.Envelope) (ip : Link.Nd.IpFields)
    (sum : checksum.Internet) (length : Usize) (data : Bytes)
    (hsource : beBytes 16 e.source.val = ip.src.toList.map Link.toWire)
    (hdestination : beBytes 16 (destination e).val = ip.pseudoDestination.toList.map Link.toWire)
    (hstate : Holds sum (pseudoStart e ++ data)) (hlength : length.val = data.length) :
    ∃ value, ndp.checksum_value sum length = ok (.Ok value) ∧
      (value = 0#u16 ↔ Link.Nd.checksumValid ip (data.map Link.ofWire) = true) := by
  obtain ⟨value, hcall, hvalue⟩ :=
    checksum_value_refines e ip sum length data hsource hdestination hstate hlength
  have bound := foldCarries_lt
    (words16 ((Link.Nd.pseudoHeader ip.src ip.pseudoDestination data.length ++
      data.map Link.ofWire).map Link.toWire)).sum
  change Link.Nd.onesSum (Link.Nd.pseudoHeader ip.src ip.pseudoDestination data.length ++
    data.map Link.ofWire) < 65536 at bound
  refine ⟨value, hcall, ?_⟩
  have zero : value = 0#u16 ↔ value.val = 0 :=
    ⟨fun h => congrArg UScalar.val h, fun h => UScalar.eq_of_val_eq h⟩
  rw [zero]
  simp only [Link.Nd.checksumValid, List.length_map, beq_iff_eq]
  omega

#print axioms checksum_value_refines
#print axioms checksum_valid_refines

theorem checksum_for_refines (e : ndp.Envelope) (ip : Link.Nd.IpFields)
    (sum : checksum.Internet) (length : Usize) (data : Bytes)
    (hsource : beBytes 16 e.source.val = ip.src.toList.map Link.toWire)
    (hdestination : beBytes 16 (destination e).val = ip.pseudoDestination.toList.map Link.toWire)
    (hstate : Holds sum (pseudoStart e ++ LinkNdChecksumFacts.zeroChecksum data))
    (hlength : length.val = data.length) (hminimum : 4 ≤ data.length) :
    ∃ value, ndp.checksum_value sum length = ok (.Ok value) ∧
      value.val = Link.Nd.checksumFor ip (data.map Link.ofWire) := by
  have hzero := LinkNdChecksumFacts.zeroChecksum_length data hminimum
  obtain ⟨value, hcall, hvalue⟩ := checksum_value_refines e ip sum length
    (LinkNdChecksumFacts.zeroChecksum data) hsource hdestination hstate (hlength.trans hzero.symm)
  refine ⟨value, hcall, ?_⟩
  rw [LinkNdChecksumFacts.checksumFor_wire, ← hzero]
  exact hvalue

#print axioms checksum_for_refines

end LinkNdChecksum
