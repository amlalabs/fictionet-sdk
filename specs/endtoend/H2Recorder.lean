import H2Witness

/-! # The control's persisted log, in order

The log holds every raw frame the agent offered, as captured before
admission, and the three request heads the server application read. -/

namespace EndToEnd.Http2.Control

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

/-- Summarize a log entry: a request with its connection and stream, or an
agent frame by its TCP kind, source port and payload length. -/
def recordSummary : Entry → String × Nat × Nat
  | .request _ id stream _ => ("request", id, stream)
  | .attempt _ frame =>
    match Link.Eth.decode frame with
    | .ok ⟨_, _, _, .typed 2048 bytes⟩ =>
      let d := Http.delivery .server bytes
      match TcpProtoSpec.decode (Http.network d) d.payload with
      | .ok seg => (if seg.header.flags.syn then "SYN" else if seg.data.isEmpty then "ACK" else "data",
          seg.header.srcPort.toNat, seg.data.length)
      | _ => ("TCP error", 0, 0)
    | _ => ("link error", frame.length, 0)

/-- The 21 log entries in order. On port 50000: the handshake; the 57-octet
preface; an ACK of the server's SETTINGS flight; the 69-octet SETTINGS
acknowledgment with the GET on stream 1, then its request record; an ACK of
the response; the 59-octet GET on stream 3, then its record; an ACK of that
response; the 16-octet malformed frame; ACKs of the GOAWAY and of the FIN.
On port 50001: the same opening, GET and record, and an ACK of the response.
Last, the empty offer. -/
def expectedLog : List (String × Nat × Nat) :=
    [("SYN", 50000, 0), ("ACK", 50000, 0), ("data", 50000, 57), ("ACK", 50000, 0),
     ("data", 50000, 69), ("request", 0, 1), ("ACK", 50000, 0), ("data", 50000, 59),
     ("request", 0, 3), ("ACK", 50000, 0), ("data", 50000, 16), ("ACK", 50000, 0),
     ("ACK", 50000, 0), ("SYN", 50001, 0), ("ACK", 50001, 0), ("data", 50001, 57),
     ("ACK", 50001, 0), ("data", 50001, 69), ("request", 1, 1), ("ACK", 50001, 0),
     ("link error", 0, 0)]

theorem recorder_order : records.map recordSummary = expectedLog := by
  decide +kernel

end EndToEnd.Http2.Control
