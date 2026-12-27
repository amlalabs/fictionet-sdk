import TcpLayer.Top.Join.PureAckArrives

/-! # TCP's readings of a connection, for its top statements

Each names what RFC 9293, 6298 or 1122 calls it, read from the record. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp fictionet_interface_datagrams
open TcpLayerTopInv TcpLayerPureAck
open TcpLayerTopHandshakeSpecs (MatchesPeerConn)

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- RCV.WND: how much the connection offers to receive past RCV.NXT. -/
def receiveWindow (row : conn.Conn Bf Rn) : Nat := row.recv.edge.val - row.recv.next.val

/-- How many octets the receive buffer can still hold. -/
noncomputable def receiveRoom (laws : TcpStorageLaws mem) (row : conn.Conn Bf Rn) : Nat :=
  ((bufLaw laws).view row.recv_buffer.storage).length - (toRead laws row).length

/-- When TCP next sends an ACK on this connection: now, at a delayed-ACK time, or none
(RFC 9293 3.8.6.3, RFC 1122 4.2.3.2). -/
def ackAt (row : conn.Conn Bf Rn) (clock : U64) : Option U64 :=
  if row.ack_owed then some clock else if row.timers.ack = seq.FAR then none else some row.timers.ack

/-- Segments with text taken since TCP last sent an ACK (RFC 1122 4.2.3.2: an ACK at least
for every second full-sized segment). -/
def segmentsUnacked (row : conn.Conn Bf Rn) : Nat := row.recv.unacknowledged.val

/-- This segment's ACK is due at once rather than delayed: no delay is set, it is the second
segment since the last ACK, an ACK is owed already, or the clock is at its end. -/
def AckAtOnce (b : conn.Conn Bf Rn) (t : U64) : Prop :=
  b.settings.ack_delay_ms = 0#u64 ∨ 0 < segmentsUnacked b ∨ b.ack_owed = true ∨ seq.FAR.val - 1 ≤ t.val

/-- The user is told the connection has text to read. -/
def toldReadable (row : conn.Conn Bf Rn) : Prop := row.changed = true

/-- The user has released the connection (CLOSE given and the name handed back), RFC 9293 3.10.4. -/
def Released (row : conn.Conn Bf Rn) : Prop := row.orphaned = true

/-- When TCP next probes a zero window (RFC 9293 3.8.6.1); none while off. -/
def persistAt (row : conn.Conn Bf Rn) : Option U64 :=
  if row.timers.persist = seq.FAR then none else some row.timers.persist

/-- When the connection's idle timer fires; none while off. -/
def idleAt (row : conn.Conn Bf Rn) : Option U64 :=
  if row.timers.idle = seq.FAR then none else some row.timers.idle

end TcpLayerTopJoin
