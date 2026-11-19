import IpTrace.Traces.Internet.Head

/-! Mutations of a captured connection that the IP checker must reject:
packet 0 is the host's SYN, packet 1 the server's SYN-ACK. -/

namespace IpTrace.Negative
open FictionetSpec.Ip IpTrace.Traces.Internet

set_option maxRecDepth 100000

/-- Change one packet's header with `f`, then give it the checksum a sender
would compute, so only the intended rule breaks. -/
def edit (c : Capture) (i : Nat) (f : Bytes → Bytes) : Capture :=
  { c with packets := c.packets.modify i fun p =>
      let b := f p.bytes
      { p with bytes := withChecksum (b.take 20) 10 ++ b.drop 20 } }

def badChecksum : Capture :=
  { headExampleCom with packets := headExampleCom.packets.modify 0 fun p =>
      { p with bytes := p.bytes.set 11 (p.bytes.getD 11 0 ^^^ 1) } }

theorem bad_checksum : problems badChecksum = [(0, .violates)] := by decide +kernel
theorem bad_checksum_clause : failures badChecksum = [(0, [.badChecksum, .checksumField])] := by
  decide +kernel
theorem bad_checksum_rejected : ¬ Conforms badChecksum :=
  not_conforms_of_problems (j := 0) (by decide +kernel)

/-- A sent datagram with TTL zero (RFC 1122 3.2.1.7). -/
def ttlZero : Capture := edit headExampleCom 0 (·.set 8 0)

theorem ttl_zero : failures ttlZero = [(0, [.hostMayNotSend])] := by decide +kernel

/-- A sent datagram with an octet beyond Total Length. -/
def trailing : Capture :=
  { headExampleCom with packets := headExampleCom.packets.modify 0 fun p =>
      { p with bytes := p.bytes ++ [0] } }

theorem trailing_octet : failures trailing = [(0, [.trailingOctets])] := by decide +kernel

/-- A received datagram with the reserved flag set (RFC 791 3.1). -/
def reserved : Capture := edit headExampleCom 1 fun b => b.set 6 (b.getD 6 0 ||| 0x80)

theorem reserved_flag : failures reserved = [(1, [.reservedFlag])] := by decide +kernel

/-- A received datagram from a loopback source (RFC 1122 3.2.1.3 (g)). -/
def loopbackSource : Capture :=
  edit headExampleCom 1 fun b => ((b.set 12 127).set 13 0).set 14 0 |>.set 15 1

theorem loopback_source : failures loopbackSource = [(1, [.hostMustDiscard])] := by
  decide +kernel

/-- A received datagram for another host. -/
def otherDestination : Capture := edit headExampleCom 1 fun b => b.set 19 9

theorem other_destination : failures otherDestination = [(1, [.hostMustDiscard])] := by
  decide +kernel

/-- An IPv4 header with options is reported, not decided. -/
def withOption : Capture :=
  edit headExampleCom 1 fun b =>
    let header := (b.take 20).set 0 0x46
    let total := b.length + 4
    ((header.set 2 (UInt8.ofNat (total / 256))).set 3 (UInt8.ofNat total)) ++ [1, 1, 1, 0] ++
      b.drop 20

theorem with_option : problems withOption = [(1, .unchecked)] := by decide +kernel

end IpTrace.Negative
