import H2Trace.Traces.Local01
import H2Trace.Complete

/-!
# Corrupted HTTP/2 captures are rejected

Each theorem takes `local01` (curl fetching /small from the local Go
server), which the checker accepts, and corrupts it the way a broken
endpoint would. The kernel proves the relation now fails (`rejects`), and
`firstFailure` names the observation and the spec rule that fails.

`local01`, in curl's order: 0 sent SETTINGS, 1 sent WINDOW_UPDATE, 2 sent
HEADERS (stream 1), 3 and 4 sent WINDOW_UPDATE (stream 1), 5 received
SETTINGS, 6 received SETTINGS ACK, 7 received WINDOW_UPDATE, 8 sent
SETTINGS ACK, 9 received HEADERS (stream 1), 10 received DATA with
END_STREAM (stream 1), 11 sent GOAWAY.
-/

namespace H2Trace.Negative
open Http2 H2Trace H2Trace.Traces.Local01

/-- The octets of observation `i`. -/
def octetsAt (obs : List Obs) (i : Nat) : Bytes :=
  match obs[i]? with
  | some (.sent bs) | some (.received bs) => bs
  | none => []

/-- Replace the octet at `j` of received observation `i`. -/
def pokeReceived (obs : List Obs) (i j : Nat) (v : UInt8) : List Obs :=
  obs.set i (.received ((octetsAt obs i).set j v))

theorem original : ClientConforms local01 := check_sound _ _ (by decide +kernel)

/-- Reordered: the client's HEADERS goes out before its SETTINGS (§3.4: the
preface SETTINGS comes first). -/
def reordered : List Obs := (local01.set 0 (local01.getD 2 (.sent []))).set 2 (local01.getD 0 (.sent []))

theorem reordered_rejected : ¬ ClientConforms reordered :=
  rejects (by decide +kernel) (by decide +kernel)

theorem reordered_failure :
    firstFailure (Conn.init .client) reordered 0 = some (0, .sendRules [.prefaceFirst]) := by
  decide +kernel

/-- The client never acknowledges the server's SETTINGS, and sends GOAWAY
while it owes the acknowledgement (§6.5.3: "immediately"). -/
def noAck : List Obs := local01.eraseIdx 8

theorem noAck_rejected : ¬ ClientConforms noAck :=
  rejects (by decide +kernel) (by decide +kernel)

theorem noAck_failure :
    firstFailure (Conn.init .client) noAck 0 =
      some (10, .sendRules [.settingsAckNotImmediate]) := by decide +kernel

/-- Bad stream ID: the server's response HEADERS arrives on stream 3, which
the client never opened (§5.1: HEADERS on a client stream that is idle). -/
def badId : List Obs := pokeReceived local01 9 8 3

theorem badId_rejected : ¬ ClientConforms badId :=
  rejects (by decide +kernel) (by decide +kernel)

/-- Wrong length: the server's SETTINGS loses its last octet and its length
field says 35 (§6.5: a length not a multiple of six is a FRAME_SIZE_ERROR). -/
def badLength : List Obs :=
  local01.set 5 (.received (((octetsAt local01 5).set 2 35).dropLast))

theorem badLength_rejected : ¬ ClientConforms badLength :=
  rejects (by decide +kernel) (by decide +kernel)

/-- DATA after END_STREAM: the server's last DATA frame arrives twice, the
second time on a stream it has closed (§5.1, §6.1: STREAM_CLOSED). -/
def dataAfterEnd : List Obs := local01.insertIdx 11 (local01.getD 10 (.sent []))

theorem dataAfterEnd_rejected : ¬ ClientConforms dataAfterEnd :=
  rejects (by decide +kernel) (by decide +kernel)

/-- A PING ACK the server never asked for (§6.7: an ACK answers a PING). -/
def strayPingAck : List Obs :=
  local01.insertIdx 11 (.sent [0, 0, 8, 6, 1, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8])

theorem strayPingAck_rejected : ¬ ClientConforms strayPingAck :=
  rejects (by decide +kernel) (by decide +kernel)

theorem strayPingAck_failure :
    firstFailure (Conn.init .client) strayPingAck 0 = some (11, .sendRules [.pingAck]) := by
  decide +kernel

end H2Trace.Negative
