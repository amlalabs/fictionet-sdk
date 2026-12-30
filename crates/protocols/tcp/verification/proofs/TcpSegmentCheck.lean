import TcpSegment

/-! # Inputs for the TCP segment acceptance file

Concrete octets and a segment to send, which the acceptance file feeds to
broken stand-ins of the translated decoder and encoders: twenty zero
octets (a fixed header whose Data Offset is zero, RFC 9293 section 3.1),
a SYN with no options, and a header with no options and no payload. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_tcp

namespace TcpSegmentCheck

/-- A slice of the given octets. -/
def sl (l : List U8) (h : l.length ≤ 4294967295 := by decide) : Slice U8 :=
  Slice.from l (by have := h; scalar_tac)

@[simp] theorem sl_val (l : List U8) (h : l.length ≤ 4294967295) : (sl l h).val = l :=
  Slice.from_val _ _

/-- No options. -/
def noOptions : segment.Summary :=
  { mss := none, window_scale := none, timestamps := none, sack_permitted := .No,
    sack := Std.Array.repeat 4#usize { left := 0#u32, right := 0#u32 }, sack_len := 0#u8 }

/-- A header with every field zero and no options. -/
def bare : segment.Outgoing :=
  { source_port := 0#u16, destination_port := 0#u16, sequence := 0#u32, acknowledgment := 0#u32,
    flags := 0#u8, window := 0#u16, urgent := 0#u16, options := noOptions }

/-- IPv4 between 0.0.0.0 and 0.0.0.0. -/
def v4 : segment.Network := .V4 0#u32 0#u32

/-- A SYN from 192.0.2.1 to 192.0.2.2 with no options or data. -/
def synNet : segment.Network := .V4 0xc0000201#u32 0xc0000202#u32

def synBytes : Slice U8 :=
  sl [0xc0#u8, 0#u8, 0#u8, 80#u8, 0#u8, 0#u8, 0#u8, 1#u8,
      0#u8, 0#u8, 0#u8, 0#u8, 0x50#u8, 2#u8, 0x10#u8, 0#u8,
      0x5b#u8, 0x8d#u8, 0#u8, 0#u8]

def synFields : segment.Fields :=
  { source_port := 49152#u16, destination_port := 80#u16, sequence := 1#u32,
    acknowledgment := 0#u32, data_offset := 5#u8, reserved := 0#u8, flags := 2#u8,
    window := 4096#u16, checksum := 0x5b8d#u16, urgent := 0#u16 }

/-- Strict decoding checks the checksum and gives exactly the header the
second reader reports. Only its option summary is wrong. -/
theorem syn_decodes :
    TcpProtoSpec.decode (TcpSegmentRfc.netOf synNet) (TcpSegmentRfc.tb synBytes.val) =
      .ok ⟨TcpSegmentRfc.hdrOf synFields, [], []⟩ := by decide +kernel

inductive WrongReader where
  | tooShort
  | inventsMss

def WrongReader.read (reader : WrongReader) (_ : segment.Network) (_ : Slice U8) :
    Result (core.result.Result segment.Decoded segment.DecodeError) :=
  match reader with
  | .tooShort => ok (.Err .TooShort)
  | .inventsMss => ok (.Ok ⟨synFields, { noOptions with mss := some 1460#u16 }⟩)

end TcpSegmentCheck
