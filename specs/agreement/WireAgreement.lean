import WirePrelude
import DnsProtoSpec
import QuicProtoSpec
import KeysProtoSpec
import Asn1ProtoSpec

/-! The codec prelude and its consumers share the same octets and unsigned
wire values. These conversions preserve byte identity, not just length. -/

namespace WireAgreement

def toWire (bytes : List UInt8) : Wire.Bytes := bytes.map (fun b => ⟨b.toBitVec⟩)
def fromWire (bytes : Wire.Bytes) : List UInt8 := bytes.map (fun b => UInt8.ofBitVec b.bv)

theorem from_to (bytes : List UInt8) : fromWire (toWire bytes) = bytes := by
  simp only [toWire, fromWire, List.map_map]
  exact List.map_id bytes

theorem to_from (bytes : Wire.Bytes) : toWire (fromWire bytes) = bytes := by
  simp only [toWire, fromWire, List.map_map]
  exact List.map_id bytes

theorem be_fold (bytes : List UInt8) (acc : Nat) :
    (toWire bytes).foldl (fun a b => a * 256 + b.val) acc =
      bytes.foldl (fun a b => a * 256 + b.toNat) acc := by
  induction bytes generalizing acc with
  | nil => rfl
  | cons b bytes ih => exact ih _

theorem dns_value (bytes : List UInt8) : Wire.beNat (toWire bytes) = Dns.beNat bytes :=
  be_fold bytes 0

theorem keys_value (bytes : List UInt8) : Wire.beNat (toWire bytes) = Keys.beValue bytes :=
  be_fold bytes 0

theorem asn1_value (bytes : List UInt8) : Wire.beNat (toWire bytes) = Asn1Spec.bigEndian bytes :=
  be_fold bytes 0

theorem quic_value (bytes : List UInt8) : Wire.beNat (toWire bytes) = QuicSpec.beNat bytes := rfl

/-- Every fixed-width codec output has the same value at all of these
consumer boundaries, including truncation to the low octets. -/
theorem unsigned_roundtrip (width value : Nat) :
    Dns.beNat (fromWire (Wire.beBytes width value)) = value % 256 ^ width ∧
    Keys.beValue (fromWire (Wire.beBytes width value)) = value % 256 ^ width ∧
    Asn1Spec.bigEndian (fromWire (Wire.beBytes width value)) = value % 256 ^ width ∧
    QuicSpec.beNat (fromWire (Wire.beBytes width value)) = value % 256 ^ width := by
  have encoded := Wire.beNat_beBytes width value
  constructor
  · rw [← dns_value, to_from]; exact encoded
  constructor
  · rw [← keys_value, to_from]; exact encoded
  constructor
  · rw [← asn1_value, to_from]; exact encoded
  · rw [← quic_value, to_from]; exact encoded

#print axioms from_to
#print axioms to_from
#print axioms unsigned_roundtrip

end WireAgreement
