import TcpTrace.Traces.Linux

namespace TcpTrace.Negative
open TcpProtoSpec TcpTrace.Traces.Linux

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def badChecksum : Capture :=
  { ipv4Empty with packets := ipv4Empty.packets.modify 0 fun p =>
      let bytes := p.segmentBytes ipv4Empty.net
      ⟨bytes.set 17 ((bytes.getD 17 0) ^^^ 1), false⟩ }

theorem bad_checksum : ¬ Conforms badChecksum := by decide +kernel
theorem bad_checksum_clause : failures badChecksum = [(0, .decode .badChecksum)] := by
  decide +kernel

def badSynAck : Capture :=
  { ipv4Empty with packets := ipv4Empty.packets.modify 1 fun p =>
      { p with bytes := p.bytes.set 11 (p.bytes.getD 11 0 + 1) } }

theorem bad_syn_ack : ¬ Conforms badSynAck := by decide +kernel
theorem bad_syn_ack_clause : (1, .acknowledgment) ∈ failures badSynAck := by decide +kernel

def lostFinAck : Capture := { ipv4Empty with packets := ipv4Empty.packets.dropLast }

theorem lost_fin_ack : ¬ Conforms lostFinAck := by decide +kernel
theorem lost_fin_ack_clause : failures lostFinAck = [(5, .unfinished)] := by decide +kernel

end TcpTrace.Negative
