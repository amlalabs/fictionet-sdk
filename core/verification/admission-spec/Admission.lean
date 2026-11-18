module

public import Admission.Charge
public import Admission.Cooldown
public import Admission.Erase
public import Admission.Fifo
public import Admission.Gate
public import Admission.Ids
public import Admission.Keyed
public import Admission.Run

@[expose] public section

/-!
# Admission and drain

The algebra several engine specifications share for their memory bounds and
no-deadlock arguments: what retained items are charged (`Admission.charge`),
trimming a charged queue to a budget oldest first (`Admission.keepNewest`,
`Admission.trimOldest`), reserving a successor's charge before a step commits
(`Admission.reserved`),
admission that keeps a refused input's state (`Admission.admit`), erasing
retired records from maps and row lists (`Admission.clearAt`,
`Admission.eraseKey`, `Admission.eraseWhere`, `Admission.Enumerates`), the
identifiers a protocol hands out, either under a monotone mark
(`Admission.Unused`, `Admission.advance`) or as a free one among current
reservations (`Admission.firstFree`), keyed rows replaced by key, bounded
recent suffixes and rows kept until a deadline (`Admission.replaceKey`,
`Admission.keepRecent`, `Admission.keepLive`), per-key send cooldowns
(`Admission.Cooldown`, not token buckets), and finite
runs with invariant lifting and draining (`Admission.Run`,
`Admission.Steps`).

Each protocol keeps its own refusal rule, reserve shape and fallback, for
example HTTP/3's separate mandatory budget, link's complete-tick reserve,
DHCP's persist completion, Modbus's reply place and IP's `tickFull`.
-/
