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

/-! ## Edited segments

Each edit works on a segment's octets; the packet is then marked
`checksumPartial`, so the projection writes the correct checksum and only
the edit is judged. Offsets: sequence number 4-7, flags 13, data offset 12
(header length in words, high nibble), options from 20. -/

def segmentOf (c : Capture) (i : Nat) : Bytes := ((c.packets.getD i ⟨[], false⟩).segmentBytes c.net)

def packetOf (b : Bytes) : Packet := ⟨b, true⟩

/-- The 20-octet header of a segment, without options or data, with these flags. -/
def bare (b : Bytes) (flags : UInt8) : Bytes := ((b.take 20).set 12 0x50).set 13 flags

/-- The segment with its sequence number moved forward by `n`. -/
def shiftSeq (b : Bytes) (n : Nat) : Bytes :=
  b.take 4 ++ beBytes 4 ((be32At b 4 + n) % 4294967296) ++ b.drop 8

def flagRst : UInt8 := 0x04
def flagRstAck : UInt8 := 0x14

/-- The packets `order` of `c`, in that order. -/
def arrange (c : Capture) (order : List Nat) : List Packet := order.map fun i => c.packets.getD i ⟨[], false⟩

/-! ### RFC 7323 §3.2: "the TSopt MUST be sent in every non-<RST> segment" -/

/-- The client aborts after the handshake with a bare `<SEQ=SND.NXT><CTL=RST>`
(RFC 9293 §3.10.5), no Timestamps option, on a connection whose SYNs both
carried Timestamps. -/
def abortBare : Capture :=
  { ipv4Empty with packets := arrange ipv4Empty [0, 1, 2] ++
      [packetOf (bare (segmentOf ipv4Empty 2) flagRst)] }

theorem abort_bare : Conforms abortBare := by decide +kernel

/-- The client's handshake ACK without its Timestamps option. -/
def ackWithoutTs : Capture :=
  { ipv4Empty with packets := (ipv4Empty.packets.set 2
      (packetOf (bare (segmentOf ipv4Empty 2) 0x10))) }

theorem ack_without_ts : ¬ Conforms ackWithoutTs := by decide +kernel
theorem ack_without_ts_clause : failures ackWithoutTs = [(2, .options)] := by decide +kernel

/-! ### Resets (RFC 9293 §3.5.2, §3.10.5) -/

/-- Linux's ABORT form, `<SEQ=SND.NXT><CTL=RST,ACK>`: §3.10.5 sends
`<CTL=RST>`, so the ACK bit is not the spec's abort form. -/
def abortWithAck : Capture :=
  { ipv4Empty with packets := arrange ipv4Empty [0, 1, 2] ++
      [packetOf (bare (segmentOf ipv4Empty 2) flagRstAck)] }

theorem abort_with_ack : ¬ Conforms abortWithAck := by decide +kernel
theorem abort_with_ack_clause : failures abortWithAck = [(3, .reset)] := by decide +kernel

/-- An abort not at SND.NXT. -/
def abortPastNxt : Capture :=
  { ipv4Empty with packets := arrange ipv4Empty [0, 1, 2] ++
      [packetOf (bare (shiftSeq (segmentOf ipv4Empty 2) 100) flagRst)] }

theorem abort_past_nxt : ¬ Conforms abortPastNxt := by decide +kernel
theorem abort_past_nxt_clause : failures abortPastNxt = [(3, .reset)] := by decide +kernel

/-- An end on the tapped host keeps sending after its own reset. -/
def sendAfterAbort : Capture :=
  { abortBare with packets := abortBare.packets ++ [ipv4Empty.packets.getD 3 ⟨[], false⟩] }

theorem send_after_abort : ¬ Conforms sendAfterAbort := by decide +kernel
theorem send_after_abort_clause : failures sendAfterAbort = [(4, .afterReset)] := by
  decide +kernel

/-- The same capture as seen from a client host, the server remote. -/
def remote (c : Capture) : Capture := { c with tap := .client }

/-- A remote server aborts at its SND.NXT, the octet after its SYN. -/
def peerAbort : Capture :=
  { remote ipv4Empty with packets := arrange ipv4Empty [0, 1, 2] ++
      [packetOf (bare (shiftSeq (segmentOf ipv4Empty 1) 1) flagRst)] }

theorem peer_abort : Conforms peerAbort := by decide +kernel

/-- A remote server's <RST> that is neither its abort nor the reply of
§3.5.2 to any segment of the client. -/
def peerStrayReset : Capture :=
  { remote ipv4Empty with packets := arrange ipv4Empty [0, 1, 2] ++
      [packetOf (bare (shiftSeq (segmentOf ipv4Empty 1) 100) flagRst)] }

theorem peer_stray_reset : ¬ Conforms peerStrayReset := by decide +kernel
theorem peer_stray_reset_clause : failures peerStrayReset = [(3, .reset)] := by decide +kernel

/-- A second remote <RST> after the one that ended the run is discarded by
the closed host; a client segment after it is not. -/
def peerResetTwice : Capture :=
  { peerAbort with packets := peerAbort.packets ++ [peerAbort.packets.getD 3 ⟨[], false⟩] }

theorem peer_reset_twice : Conforms peerResetTwice := by decide +kernel

def clientAfterPeerReset : Capture :=
  { peerAbort with packets := peerAbort.packets ++ [ipv4Empty.packets.getD 3 ⟨[], false⟩] }

theorem client_after_peer_reset : ¬ Conforms clientAfterPeerReset := by decide +kernel
theorem client_after_peer_reset_clause : failures clientAfterPeerReset = [(4, .afterReset)] := by
  decide +kernel

/-! ### Retransmissions of the tapped host (RFC 9293 §3.8.1, RFC 6298 §5) -/

/-- The client's initial SYN sent twice. -/
def synTwice : Capture := { ipv4Empty with packets := arrange ipv4Empty [0, 0, 1, 2, 3, 4, 5] }

theorem syn_twice : Conforms synTwice := by decide +kernel

/-- A second initial SYN with another ISS. -/
def synOtherIss : Capture :=
  { ipv4Empty with packets := arrange ipv4Empty [0] ++
      [packetOf (shiftSeq (segmentOf ipv4Empty 0) 1)] ++ arrange ipv4Empty [1, 2, 3, 4, 5] }

theorem syn_other_iss : ¬ Conforms synOtherIss := by decide +kernel
theorem syn_other_iss_clause : (1, .sequence) ∈ failures synOtherIss := by decide +kernel

/-- The client's data segment sent twice. -/
def dataTwice : Capture := { ipv4Echo with packets := arrange ipv4Echo [0, 1, 2, 3, 3, 4, 5, 6, 7, 8, 9] }

theorem data_twice : Conforms dataTwice := by decide +kernel

/-- A retransmission whose last data octet differs from the first copy. -/
def dataChanged : Capture :=
  { ipv4Echo with packets := (arrange ipv4Echo [0, 1, 2, 3] ++
      [packetOf (let b := segmentOf ipv4Echo 3; b.set (b.length - 1) (b.getD (b.length - 1) 0 + 1))] ++
      arrange ipv4Echo [4, 5, 6, 7, 8, 9]) }

theorem data_changed : ¬ Conforms dataChanged := by decide +kernel
theorem data_changed_clause : failures dataChanged = [(4, .sequence)] := by decide +kernel

/-- An acknowledgment of the client sent past its SND.NXT. -/
def ackPastNxt : Capture :=
  { ipv4Empty with packets := ipv4Empty.packets.set 2 (packetOf (shiftSeq (segmentOf ipv4Empty 2) 5)) }

theorem ack_past_nxt : ¬ Conforms ackPastNxt := by decide +kernel
theorem ack_past_nxt_clause : (2, .sequence) ∈ failures ackPastNxt := by decide +kernel

/-! ### A remote end's segments as arrivals (RFC 9293 §3.8, §3.10.7.4) -/

/-- The server's FIN arrives before the data it sent first. -/
def finFirst : List Nat := [0, 1, 2, 3, 4, 5, 8, 6, 7, 9]

theorem peer_fin_first : Conforms (remote { ipv4Echo with packets := arrange ipv4Echo finFirst }) := by
  decide +kernel

/-- An end on the tapped host is still held to its send order. -/
theorem host_fin_first : ¬ Conforms { ipv4Echo with packets := arrange ipv4Echo finFirst } := by
  decide +kernel

/-- A remote retransmission whose last data octet differs from the first copy. -/
def peerDataChanged : Capture :=
  remote { ipv4Echo with packets := (arrange ipv4Echo [0, 1, 2, 3, 4, 5, 6] ++
    [packetOf (let b := segmentOf ipv4Echo 6; b.set (b.length - 1) (b.getD (b.length - 1) 0 + 1))] ++
    arrange ipv4Echo [7, 8, 9]) }

theorem peer_data_changed : ¬ Conforms peerDataChanged := by decide +kernel
theorem peer_data_changed_clause : failures peerDataChanged = [(7, .sequence)] := by decide +kernel

/-- Remote data at and after the remote FIN's position. -/
def peerDataAfterFin : Capture :=
  remote { ipv4Echo with packets := (arrange ipv4Echo [0, 1, 2, 3, 4, 5, 8] ++
    [packetOf (shiftSeq (segmentOf ipv4Echo 6) 5)] ++ arrange ipv4Echo [7, 9]) }

theorem peer_data_after_fin : ¬ Conforms peerDataAfterFin := by decide +kernel
theorem peer_data_after_fin_clause : (7, .sequence) ∈ failures peerDataAfterFin := by
  decide +kernel

end TcpTrace.Negative
