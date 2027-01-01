import CoreProofs.Lemmas.Counted
import DnsEngine.Top.Loaded.Refused

/-! # How long an answer takes

Whoever can send a query chooses its name and its TYPE, and may choose the ones that cost the most. While a server works on one answer it gives
no other. So a server says how much work one answer can be, from what the program loaded and how long the query and the reply are (`AnswersInTime`).

Work is counted on a copy of the server's code that returns what the code returns and the number of its steps. A step is a call of a function, a
turn of a loop, a look into a table, or an octet copied. Not counted is the making of a value of fixed size: for each query the reader makes a
table of 16,384 octets.

The bound is a sum with a part for each thing that the time grows with:

* names. The server looks once through all that it holds for the name in the query, for each alias that it follows, and over UDP for each TYPE
  that it tries for a query of TYPE `*` (`nameSteps`).
* hosts. For each host that the records of the answer name, it looks once through what it holds for the addresses of the host, for the cut above it,
  and whether it is one of the servers of a delegation (`hostSteps`).
* a query of TYPE DS. The origin of a zone is looked for as a cut in every other zone (`cutSteps`).
* octets, of the data that is copied, of the query, and of the reply (`octetSteps`).

For one name and one host the time grows with the records, and not with their square. Two servers break the statement (`WrongInTime.lean`). One looks
through all NS records for each pair of a host and an address, on a zone of 6,000 records. The other looks for the cut above the owner of each NS
record, on a zone of 8,001 records.

Not said, and so open: how long the other calls take. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsLoaded

/-! ## What the time depends on

Each is counted from the calls of the program. A record that is loaded twice takes room once, so none is more than the `limits` that the program
chose. -/

/-- The records that the program loaded, with the SOA record and the two NS records that a zone may take. -/
def rowsOf (limits : responder.Limits) (loads : Loads) : Nat :=
  min (3 * loads.zones.length + (loads.records.map fun r => recordRows r.2).sum) limits.records.val

def zonesOf (limits : responder.Limits) (loads : Loads) : Nat := min loads.zones.length limits.zones.val

def blockedOf (limits : responder.Limits) (loads : Loads) : Nat := min loads.blocked.length limits.blocked.val

/-- The octets of the names and the data of the records. -/
def octetsOf (limits : responder.Limits) (loads : Loads) : Nat :=
  min ((loads.zones.map fun z => zoneOctets z.2).sum + (loads.records.map fun r => recordOctets r.2).sum) limits.octets.val

/-- The TYPEs of the records: NS (2) and SOA (6), which every zone has, and those that the program loaded. -/
def Loads.types (loads : Loads) : List U16 := (2#u16 :: 6#u16 :: loads.records.map fun r => typeOf r.2.data).dedup

/-- The records that a reply has places for, with one for the OPT record. -/
def places (limits : responder.Limits) : Nat := limits.reply_records.val + 1

/-- The names that one answer looks for: the name in the query, and one more for each record of the reply if there are aliases to follow, which are
CNAME (5) and DNAME (39) records. A query of TYPE `*` over UDP follows none and tries one TYPE after another. -/
def lookups (limits : responder.Limits) (loads : Loads) : Nat :=
  (if 5#u16 ∈ loads.types ∨ 39#u16 ∈ loads.types then places limits + 1 else 1) + min loads.types.length limits.records.val

/-- The octets of the reply that a call gave, or would have given if the buffer had room. -/
def replyOctets : responder.Outcome → Nat
  | .Reply length => length.val
  | .NoRoom length => length.val
  | _ => 0

/-! ## The bound -/

/-- The steps for one name. Most are for a name that does not exist: each of its ancestors, of which there are up to 127, is compared with the
owner of every record. To compare two names of 255 octets takes up to 1,800 steps. -/
def nameSteps (places zones rows blocked : Nat) : Nat := 250_000 * rows + 2_000 * zones + 1_800 * blocked + 4_000 * places + 30_000

/-- The steps for the addresses of the hosts that the records of one TYPE name, in a reply with `places` records.
* Each such record is compared with those before it, so that a host is looked for once.
* Each host is looked for among the zones and among the records.
* Each record that is an address of a host is compared with the records of the reply. It is the address of one host only. -/
def hostSteps (places zones rows : Nat) : Nat :=
  3_200 * places * places + 2_000 * places * zones + 9_500 * places * rows + 2_000 * places + 500 * rows

/-- The steps to look for the origin of a zone as a cut in every zone. -/
def cutSteps (zones rows : Nat) : Nat := 4_000 * zones * (rows + 1)

/-- The steps for octets. The data of a record is copied into the reply: once for the record's own TYPE, once more if that is the first TYPE of its
name, and once for each of the seven times that hosts are looked for. The query is read once. The reply is checked and written once. -/
def octetSteps (held query reply : Nat) : Nat := 10 * held + 1_000 * (query + 2) + 200 * reply + 10_000

/-- The steps for one answer, to a query of `query` octets with a reply of `reply` octets. Records of six TYPEs name hosts (NS, MD, MF, MB, MX and
SRV), and a query of TYPE `*` over UDP may look for the hosts of one of them twice. -/
def answerSteps (limits : responder.Limits) (loads : Loads) (query reply : Nat) : Nat :=
  lookups limits loads * nameSteps (places limits) (zonesOf limits loads) (rowsOf limits loads) (blockedOf limits loads) +
    7 * hostSteps (places limits) (zonesOf limits loads) (rowsOf limits loads) + cutSteps (zonesOf limits loads) (rowsOf limits loads) +
    octetSteps (octetsOf limits loads) query reply

/-- The most that `answerSteps` can be for the `limits` that the program chose, whatever it loads. With 1 zone, 1,000 records, 60,000 octets and
replies of 100 records these are 3 · 10¹¹ steps, and 3 · 10¹³ with ten times as much of each: most of them are for the names, when each record is an
alias or has a TYPE of its own. -/
def mostSteps (limits : responder.Limits) (query reply : Nat) : Nat :=
  (places limits + 1 + limits.records.val) * nameSteps (places limits) limits.zones.val limits.records.val limits.blocked.val +
    7 * hostSteps (places limits) limits.zones.val limits.records.val + cutSteps limits.zones.val limits.records.val +
    octetSteps limits.octets.val query reply

theorem answerSteps_le (limits : responder.Limits) (loads : Loads) (query reply : Nat) :
    answerSteps limits loads query reply ≤ mostSteps limits query reply := by
  have names : lookups limits loads ≤ places limits + 1 + limits.records.val := by
    rw [lookups]; split <;> omega
  have zones : zonesOf limits loads ≤ limits.zones.val := Nat.min_le_right ..
  have rows : rowsOf limits loads ≤ limits.records.val := Nat.min_le_right ..
  have blocked : blockedOf limits loads ≤ limits.blocked.val := Nat.min_le_right ..
  have held : octetsOf limits loads ≤ limits.octets.val := Nat.min_le_right ..
  unfold answerSteps mostSteps nameSteps hostSteps cutSteps octetSteps
  gcongr

/-! ## The statement -/

/-- `counted` is the call `answer` of `server` with its steps counted, and no answer takes more than `answerSteps`. -/
structure AnswersInTime {S : Type} (server : Calls S)
    (counted : S → responder.Transport → Slice U8 → Slice U8 → responder.Ask → Counted.C (responder.Outcome × S × Slice U8)) : Prop where
  counts (s : S) (on : responder.Transport) (query out : Slice U8) (ask : responder.Ask) :
    Counted.Erases (server.answer s on query out ask) (counted s on query out ask)
  inTime {limits : responder.Limits} {udp : Nat} {loads : Loads} {s : S} (before : Given server limits udp loads s) (on : responder.Transport)
    {query out : Slice U8} (ask : responder.Ask) (isQuery : RustSlice query) (isOut : RustSlice out) :
    ∃ outcome s' out' steps, (counted s on query out ask).run = ok ((outcome, s', out'), steps) ∧
      steps ≤ answerSteps limits loads query.length (replyOctets outcome)

end DnsLoaded
