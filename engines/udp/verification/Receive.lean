import ChecksumSpec
import UdpHeader

/-! # Receiving

`header_spec`: what the engine's `header` gives for every datagram. It is
the UDP header's `parse` (`UdpHeader.parse_ok`, over the `fictionet-pz`
translation): fewer than 8 octets are `Short`, a Length below 8 is
`BadLength` (RFC 768 Fields), and otherwise the header is the four
big-endian fields of the first 8 octets. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_udp UdpRefines UdpEngine Wire
open fictionet_core.net.header fictionet_core.endpoints

namespace UdpReceive

/-- The engine's header reading, on every datagram. -/
theorem header_spec (sl : Slice U8) :
    header sl = ok (if sl.val.length < 8 then .Err .Short
      else if beNat ((sl.val.drop 4).take 2) < 8 then .Err .BadLength
      else .Ok (UdpHeader.headerValue sl.val)) := by
  unfold header
  rw [UdpHeader.parse_ok]
  by_cases h8 : sl.val.length < 8
  · simp [h8]
  · rw [UdpHeader.field16_val sl.val 4 (by omega)]
    by_cases hl : beNat ((sl.val.drop 4).take 2) < 8 <;> simp [h8, hl]

#print axioms header_spec

end UdpReceive
