import FictionetProtoTcp
import CodecMeaning.Checksum
import TcpProtoSpec.WireRoundTrip

/-! # The codec's values read as `rfc/tcp`'s

Each Rust value is read field for field as the `rfc/tcp` value it stands
for: an octet as `UInt8`, a slice as its octets, a number as the same
number, the network as `TcpProtoSpec.Network`, an error as
`TcpProtoSpec.DecodeError`. The option summary is read as `View`: what a
connection reads of an option list (`digest`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_tcp

namespace TcpSegment

/-- An octet as `rfc/tcp` has it. -/
def byteOf (x : U8) : UInt8 := UInt8.ofBitVec x.bv

@[simp] theorem byteOf_toNat (x : U8) : (byteOf x).toNat = x.val := rfl

theorem byteOf_inj {x y : U8} (h : byteOf x = byteOf y) : x = y := by
  apply UScalar.eq_of_val_eq
  rw [← byteOf_toNat, ← byteOf_toNat, h]

theorem byteOf_eq_iff (x : U8) (n : Nat) (hn : n < 256) :
    byteOf x = UInt8.ofNat n ↔ x.val = n := by
  constructor
  · intro h
    have := congrArg UInt8.toNat h
    rw [byteOf_toNat, UInt8.toNat_ofNat_of_lt' hn] at this
    exact this
  · intro h
    apply UInt8.toNat_inj.mp
    rw [byteOf_toNat, UInt8.toNat_ofNat_of_lt' hn, h]

/-- A slice's octets as `rfc/tcp` has them. -/
def octets (s : Slice U8) : TcpProtoSpec.Bytes := s.val.map byteOf

@[simp] theorem octets_length (s : Slice U8) : (octets s).length = s.val.length := by
  simp [octets]

/-- A 16-bit number as `rfc/tcp` has it. -/
def u16Of (x : U16) : UInt16 := UInt16.ofBitVec x.bv

/-- A 32-bit number as `rfc/tcp` has it. -/
def u32Of (x : U32) : UInt32 := UInt32.ofBitVec x.bv

@[simp] theorem u16Of_toNat (x : U16) : (u16Of x).toNat = x.val := rfl

@[simp] theorem u32Of_toNat (x : U32) : (u32Of x).toNat = x.val := rfl

/-- The network (`TcpProtoSpec.Network`). -/
def netOf : segment.Network → TcpProtoSpec.Network
  | .V4 s d => .ipv4 s.bv d.bv
  | .V6 s d => .ipv6 s.bv d.bv

/-- An error (`TcpProtoSpec.DecodeError`). -/
def errOf : segment.DecodeError → TcpProtoSpec.DecodeError
  | .TooShort => .tooShort
  | .TooLong => .tooLong
  | .DataOffsetTooSmall => .dataOffsetTooSmall
  | .DataOffsetBeyondSegment => .dataOffsetBeyondSegment
  | .BadChecksum => .badChecksum
  | .IllegalOptionLength k => .illegalOptionLength (byteOf k)
  | .NonZeroPadding => .nonZeroPadding

/-- The error a `rfc/tcp` error is read from. -/
def errFrom : TcpProtoSpec.DecodeError → segment.DecodeError
  | .tooShort => .TooShort
  | .tooLong => .TooLong
  | .dataOffsetTooSmall => .DataOffsetTooSmall
  | .dataOffsetBeyondSegment => .DataOffsetBeyondSegment
  | .badChecksum => .BadChecksum
  | .illegalOptionLength k => .IllegalOptionLength ⟨k.toBitVec⟩
  | .nonZeroPadding => .NonZeroPadding

/-- Errors are read one to one, and every `rfc/tcp` error is one. -/
theorem errOf_errFrom (e : TcpProtoSpec.DecodeError) : errOf (errFrom e) = e := by
  cases e <;> rfl

theorem errFrom_errOf (e : segment.DecodeError) : errFrom (errOf e) = e := by
  cases e <;> rfl

/-- The fixed header (`TcpProtoSpec.Header`). -/
def headerOf (f : segment.Fields) : TcpProtoSpec.Header where
  srcPort := u16Of f.source_port
  dstPort := u16Of f.destination_port
  seq := u32Of f.sequence
  ack := u32Of f.acknowledgment
  dataOffset := f.data_offset.val
  reserved := f.reserved.val
  flags := TcpProtoSpec.Flags.ofNat f.flags.val
  window := u16Of f.window
  checksum := u16Of f.checksum
  urgent := u16Of f.urgent

/-! ## What a connection reads of the options -/

/-- The first MSS, Window Scale and Timestamps options, whether
SACK-Permitted came, and the SACK blocks in order, at most four. -/
structure View where
  mss : Option UInt16
  windowScale : Option UInt8
  timestamps : Option (UInt32 × UInt32)
  sackPermitted : Bool
  sack : List TcpProtoSpec.SackBlock
deriving DecidableEq

def View.absent : View := ⟨none, none, none, false, []⟩

/-- The first of two. -/
def first {α : Type} : Option α → α → Option α
  | some a, _ => some a
  | none, b => some b

/-- One more option read. -/
def View.note (v : View) : TcpProtoSpec.TcpOption → View
  | .mss x => { v with mss := first v.mss x }
  | .windowScale c => { v with windowScale := first v.windowScale c }
  | .timestamps a b => { v with timestamps := first v.timestamps (a, b) }
  | .sackPermitted => { v with sackPermitted := true }
  | .sack bs => { v with sack := (v.sack ++ bs).take 4 }
  | .unknown .. => v

/-- What a connection reads of an option list. -/
def digest (os : List TcpProtoSpec.TcpOption) : View := os.foldl View.note View.absent

/-- A SACK block (`TcpProtoSpec.SackBlock`). -/
def blockOf (b : segment.SackBlock) : TcpProtoSpec.SackBlock := ⟨u32Of b.left, u32Of b.right⟩

/-- The summary read as what it says of the options. -/
def view (s : segment.Summary) : View where
  mss := s.mss.map u16Of
  windowScale := s.window_scale.map byteOf
  timestamps := s.timestamps.map fun t => (u32Of t.value, u32Of t.echo)
  sackPermitted := decide (s.sack_permitted = .Yes)
  sack := (s.sack.val.take s.sack_len.val).map blockOf

end TcpSegment
