import StackProofs.Top.Accept.StandsAt
import StackProofs.Top.Accept.RecordsOfRun
import StackProofs.Top.Accept.MadeAsAsked

/-! # What stands at a fresh network

`Replay.nil` (start row 3 of the whole-stack statement) has no record and a ledger with only the receive limit and
the clock.
That this stands at a fresh network (`StandsAt`) is NOT PROVED here. The private lemma below takes what
is missing as hypotheses and is no proved clause:

* `program`, `ready`: the native state holds what the first ledger says (`ProgramOf`), and its TCP
  table is ready (`TcpTableReady`).

The records are those of the start model (`RecordsOf.start`): TCP's log and UDP's ordinary run are empty
by the start theorem, and Link's record is read from after the events the constructor made. That Link's
rules may be read from there is not shown here (L2, Link). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {state : p.State}

/-- Not a proved clause: it waits for `program` and `ready`. -/
private theorem standsAt_start (o : Offsets) (start : PublicNetStart p state) {m : PublicModel p}
    (initial : p.InitialModel start m) (reached : PublicReached p state m)
    (tcpPlaces udpPlaces : Nat)
    (program : ProgramOf o (startSettings start m tcpPlaces udpPlaces) state
      { limit := (startSettings start m tcpPlaces udpPlaces).receiveLimit, now := (startSettings start m tcpPlaces udpPlaces).started } {})
    (ready : TcpTableReady p.tcp state.sockets.tcp) :
    StandsAt o (startSettings start m tcpPlaces udpPlaces) m.linkLog.length state
      { limit := (startSettings start m tcpPlaces udpPlaces).receiveLimit, now := (startSettings start m tcpPlaces udpPlaces).started } {} :=
  ⟨m, reached, RecordsOf.start initial initial.tcpLog initial.udpOrdinary, program, ready⟩

end StackAccept
