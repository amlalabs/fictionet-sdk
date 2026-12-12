import TcpProtoSpec
import TcpProtoSpec.Decide
import TcpProtoSpec.TcpAuditR3Witnesses

/-! # Witnesses for the send MSS floor (`minSendMss`)

The segments of the native runs in `layers/tcp/tests/suite/min_send_mss.rs`,
read against the spec's MSS rules (rfc/tcp/DEVIATIONS.md, "Send MSS floor of
48"):

* a <SYN,ACK> with an MSS option of 1 sets SendMSS 48, not 1
  (`syn_ack_mss_below_48_is_taken_as_48`), and an option of 48 or more is
  taken as it is;
* a data segment of 48 octets after it fits the effective send MSS
  (`peer_mss_one_sends_segments_of_48_octets`); one of 49 does not, nor one
  past a peer's MSS of 100;
* with Timestamps (a 32-octet header) the 12 octets come out of the 48: 36
  octets of data fit, 37 do not;
* a Fragmentation Needed at the smallest IPv4 MTU, 68 (MMS_S 48), is
  recorded as a reduction to 532 (`flooredLimit`: IP keeps the path at 552,
  Linux's `net.ipv4.route.min_pmtu`), which leaves room for 512 octets,
  not 28 (`fragmentation_needed_below_mtu_552_leaves_send_mss_512`); one at
  MTU 600 is recorded as it is, 580: 560 octets fit, 561 do not. -/

namespace TcpProtoSpec.MinSendMssWitnesses

open TcpProtoSpec

private def lp : UInt16 := 10000
private def rp : UInt16 := 80

private def fSyn : Nat := 0x02
private def fAck : Nat := 0x10

private def mkSeg (sp dp : UInt16) (seq ack : UInt32) (flags : Nat) (offset : Nat := 5)
    (opts : List TcpOption := []) (data : List UInt8 := []) : Segment :=
  { header :=
      { srcPort := sp, dstPort := dp, seq := seq, ack := ack,
        dataOffset := offset, reserved := 0, flags := Flags.ofNat flags,
        window := 65535, checksum := 0, urgent := 0 },
    options := opts, data := data }

/-- The peer's <SYN,ACK> with MSS option `m`. -/
private def synAck (m : UInt16) : Segment := mkSeg rp lp 5000 1001 (fSyn + fAck) (opts := [.mss m])

/-- A data segment of `n` octets with the fixed header (`offset` 5) or the
Timestamps option (`offset` 8). -/
private def text (n : Nat) (offset : Nat := 5) : Segment :=
  mkSeg lp rp 1001 5001 fAck (offset := offset) (data := List.replicate n 0x55)

/-- MMS_S at open of the runs: 1480 (an IPv4 MTU of 1500). -/
private def cfg : LocalConfig := { exWireConfig with initialPathLimit := 1480 }

/-- A peer's MSS option below 48 sets SendMSS 48; 48 and above are kept. -/
theorem peer_mss_floor :
    SendMss .v4 (synAck 1) 48 ∧ ¬ SendMss .v4 (synAck 1) 1 ∧
    SendMss .v4 (synAck 0) 48 ∧ SendMss .v4 (synAck 47) 48 ∧
    SendMss .v4 (synAck 48) 48 ∧ SendMss .v4 (synAck 100) 100 ∧ ¬ SendMss .v4 (synAck 100) 48 := by
  decide +kernel

/-- After a peer MSS of 1: 48 octets of data fit, 49 do not. -/
theorem peer_mss_one_segments :
    SegmentSizeOk 48 (pathLimit cfg []) 0 (text 48) ∧
    ¬ SegmentSizeOk 48 (pathLimit cfg []) 0 (text 49) := by
  decide +kernel

/-- Above the floor the peer's MSS bounds the data, as RFC 9293 §3.7.1 says. -/
theorem peer_mss_above_floor :
    SegmentSizeOk 100 (pathLimit cfg []) 0 (text 100) ∧
    ¬ SegmentSizeOk 100 (pathLimit cfg []) 0 (text 101) := by
  decide +kernel

/-- With Timestamps the twelve octets come out of the 48: 36 fit, 37 do not. -/
theorem peer_mss_one_with_timestamps :
    SegmentSizeOk 48 (pathLimit cfg []) 0 (text 36 8) ∧
    ¬ SegmentSizeOk 48 (pathLimit cfg []) 0 (text 37 8) := by
  decide +kernel

/-- A connection with 100 octets in flight from 1001 (the handshake of
`TcpAuditR3Witnesses`). -/
private def flight : List (Entry Unit) :=
  let send := TcpProtoSpec.TcpAuditR3Witnesses.sMore
  [.sent TcpProtoSpec.TcpAuditR3Witnesses.openSyn send,
    .received TcpProtoSpec.TcpAuditR3Witnesses.peerSynAck TcpProtoSpec.TcpAuditR3Witnesses.rMore,
    .sent TcpProtoSpec.TcpAuditR3Witnesses.synAckAck send,
    .sent (TcpProtoSpec.TcpAuditR3Witnesses.mkTx 20 1001 5001 TcpProtoSpec.TcpAuditR3Witnesses.fAck
      (data := List.replicate 100 1)) send]

/-- A Fragmentation Needed quoting 1001, with Next-Hop MTU `mtu`. -/
private def notice (mtu : Nat) : IcmpError Unit :=
  let n := TcpProtoSpec.TcpAuditR3Witnesses.mkIcmp false 3 4 (some 1001)
  { n with control := { n.control with
      bytes := [3, 4, 0, 0, 0, 0, UInt8.ofNat (mtu / 256), UInt8.ofNat mtu] } }

/-- The agreement of `flight`. -/
private def agreed : Agreed := TcpProtoSpec.TcpAuditR3Witnesses.agreed

/-- The reduction a Fragmentation Needed at MTU 68 asks for is to 532, not
48; one at MTU 600 asks for 580. -/
theorem path_feedback_floor :
    (notice 68).pathMtuFeedback agreed (proj flight)
      (pathLimit exWireConfig (proj flight)) = some (.explicit 532) ∧
    (notice 600).pathMtuFeedback agreed (proj flight)
      (pathLimit exWireConfig (proj flight)) = some (.explicit 580) := by
  decide +kernel

/-- After the reduction to 532, 512 octets of data fit and 513 do not;
after the one to 580, 560 fit and 561 do not. -/
theorem path_floor :
    SegmentSizeOk 1460 (pathLimit cfg [.pathMtuReduced 3 532]) 0 (text 512) ∧
    ¬ SegmentSizeOk 1460 (pathLimit cfg [.pathMtuReduced 3 532]) 0 (text 513) ∧
    SegmentSizeOk 1460 (pathLimit cfg [.pathMtuReduced 3 580]) 0 (text 560) ∧
    ¬ SegmentSizeOk 1460 (pathLimit cfg [.pathMtuReduced 3 580]) 0 (text 561) := by
  decide +kernel

end TcpProtoSpec.MinSendMssWitnesses
