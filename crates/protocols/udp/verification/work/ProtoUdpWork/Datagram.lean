import FictionetProtoUdpCounted.datagram_transmitted
import FictionetProtoUdpCounted.datagram_verify
import CodecWork.Bytewise
import FictionetProtoUdpCounted.datagram_seal
import FictionetProtoUdpCounted.datagram_write_header

/-! # The work of sealing, writing and verifying a UDP datagram

`seal` writes the eight-octet header: 13 steps at most. `write_header` sums the data once more. `verify` sums the
octets once: `internet`'s work over them, and a few steps. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_udp.Counted

/-- One step, the checksum field (three), the header copied (nine). -/
def datagram.seal.cost : Nat := 13

theorem datagram.seal.bounded (source destination length : U16) (checksum : datagram.Checksum)
    (sum : fictionet_codec.checksum.Internet) (out : Slice U8) :
    Bounded (datagram.seal source destination length checksum sum out) datagram.seal.cost := by
  have hH : fictionet_proto_udp.udp.HEADER_LEN.val = 8 := by
    unfold fictionet_proto_udp.udp.HEADER_LEN
    simp
  unfold datagram.seal datagram.seal.cost
  bound_done

/-- The header is written and the data summed once. -/
theorem datagram.write_header.work (addresses : datagram.Addresses) (source destination : U16) (checksum : datagram.Checksum)
    (header data : Slice U8) :
    Bounded (datagram.write_header addresses source destination checksum header data) (data.length + 150) := by
  unfold datagram.write_header
  bound_done_split

end fictionet_proto_udp.Counted

counted_work fictionet_proto_udp.Counted.datagram.verify
