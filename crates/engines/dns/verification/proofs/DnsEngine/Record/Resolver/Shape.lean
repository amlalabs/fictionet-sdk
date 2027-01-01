import DnsEngine.Lemmas.Resolver.QueryMessage
import DnsEngine.Record.Resolver.Memory
import DnsEngine.Top.Resolver.Choice

/-! # The shape of a resolver's tables

`Shape r t`: the tables have the lengths that the settings ask for, and each row
fits in its own places. It holds of a new resolver, every call keeps it, and with it
every call returns. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type}

/-- The settings that a builder can give. -/
structure SettingsFit (set : resolver.Settings) : Prop where
  servers : 0 < set.servers.val
  work : 0 < set.work.val
  sends : 0 < set.sends_per_server.val
  retry : 0 < set.retry_least_ms.val ∧ set.retry_least_ms.val ≤ 300000
  first : 0 < set.first_round_trip_ms.val ∧ set.first_round_trip_ms.val ≤ 10000
  tcpWait : 0 < set.tcp_wait_ms.val ∧ set.tcp_wait_ms.val ≤ 2 ^ 61

/-- The row `row` with its `servers` and its queries in flight, `attempts`, at the time
`now`: they fit in its places, the queries and the work left together are no more than the
work of the settings, and every place that the row names is one of its own. A free row still
counts the queries of its last lookup, and `closed` goes over them. Any other row asks for a
name, as all that `Name::from_text` and `Name::from_wire` give are. -/
structure RowFits (set : resolver.Settings) (now : U64) (row : lookup.LookupRow)
    (servers : List lookup.ServerRow) (attempts : List lookup.Attempt) : Prop where
  apart : (endpoints servers).Nodup
  servers : row.servers.val ≤ set.servers.val
  asks : row.state ≠ .Free → 0 < row.servers.val
  work : row.attempts.val + row.remaining.val ≤ set.work.val
  preferred : ∀ place, row.preferred = some place → place.val < row.servers.val
  attempts : ∀ a ∈ attempts, a.server.val < row.servers.val ∧ a.sent.val ≤ now.val
  named : row.state ≠ .Free →
    ∃ n : Dns.Name, n.Valid ∧ DnsQueryWire.nameOf row.question = Dns.Name.flat n

/-- The tables `t` of the resolver `r`. It counts whole milliseconds, and the clock still
counts the microseconds of its last reading. -/
structure Shape (r : resolver.Resolver M L S T C R D P) (t : Tables) : Prop where
  settings : SettingsFit r.settings
  now : r.now.val ≤ 2 ^ 61 ∧ r.opened.val + r.now.val ≤ U64.max / 1000
  servers : t.servers.val.length = t.lookups.val.length * r.settings.servers.val
  attempts : t.attempts.val.length = t.lookups.val.length * r.settings.work.val
  oldest : r.oldest.val < t.roundTrips.val.length
  means : ∀ pair ∈ t.roundTrips.val, pair.mean.val ≤ 2 ^ 61
  rows : ∀ (slot : Usize) row, t.lookups.val[slot.val]? = some row →
    RowFits r.settings r.now row (t.serversOf r.settings slot row)
      (t.attemptsOf r.settings slot row)

/-- The resolver `r` has tables, and they have their shape. -/
def Shaped (mem : resolver.Memory M L S T C R D P) (r : resolver.Resolver M L S T C R D P) :
    Prop :=
  ∃ t, TablesOf mem r t ∧ Shape r t

end DnsResolver
