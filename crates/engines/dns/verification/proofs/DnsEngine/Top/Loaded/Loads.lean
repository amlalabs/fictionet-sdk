import DnsEngine.Top.Loaded.Returns

/-! # A DNS server returns from every call that loads it

A program gives the server zones, records and names to block. The octets of a record's data may be anything (`Data::Other`): names whose
pointers go round, lengths that go past the end, data of another type. The call must return all the same, and say what it refuses
(`ReturnsFromEveryLoad`).

Not said, and so open:
* that `answer_truncated`, the rate limit and the way through the sockets return;
* that `Builder::build` returns, which asks an allocator for the tables;
* how long a call takes. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

set_option autoImplicit false

namespace DnsLoaded

/-- Whatever a program did with the server before, each call that loads something returns. The names that own a zone or a record, and those that
are blocked, are ones that a `Name` can hold. Nothing is asked of a record's data or of the names in it. -/
structure ReturnsFromEveryLoad {S : Type} (server : Calls S) : Prop where
  zone {s : S} (reached : Reached server s) {zone : responder.store.Zone} (origin : NameOk zone.origin) :
    ∃ returned, server.addZone s zone = ok returned
  record {s : S} (reached : Reached server s) (handle : responder.ZoneId) {record : records.Record} (owner : NameOk record.owner) :
    ∃ returned, server.addRecord s handle record = ok returned
  block {s : S} (reached : Reached server s) {blocked : names.Name} (isName : NameOk blocked) :
    ∃ returned, server.block s blocked = ok returned

/-- The server that runs, made with a table of records that Rust can hold. A slice has no more than `isize::MAX` octets, and a row of the table
takes more than two. -/
def engineInRust {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X) : Calls (responder.Server M Z R B O S X) :=
  { engine MI with
    New := fun most s => (engine MI).New most s ∧
      ∀ rows, MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst.as_ref s.arenas.records = ok rows → 2 * (rows.length : Int) ≤ Isize.max }

end DnsLoaded
