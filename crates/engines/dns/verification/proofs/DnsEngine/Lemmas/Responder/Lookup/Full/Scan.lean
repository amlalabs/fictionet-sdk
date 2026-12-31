import DnsEngine.Lemmas.Responder.Lookup.Full.Spent

/-! # The records that a scan of the zone's rows has put in the answer

`node` and `wildcard` go through the rows of a zone once and put the RRs of one name in the answer: `node` as they are, `wildcard` with the name
that was asked for as their owner. The zone has no RR twice, so no RR goes in twice. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupFrame DnsResponderLookupBuilt

set_option autoImplicit false

namespace DnsResponderFull

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X} {z : Usize}

/-- Row `j` is of the zone `z` and holds the RR `y`. -/
def ZoneRow (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (z : Usize) (j : Nat) (y : Dns.RR) : Prop :=
  ∃ inUse : j < (recordRows MI s).length, (recordRows MI s)[j].zone = z ∧ rrOf (octetsOf MI s) (recordRows MI s)[j] = some y

theorem ZoneRow.held {j : Nat} {y : Dns.RR} (row : ZoneRow MI s z j y) : y ∈ zoneRRs MI s z.val :=
  (mem_zoneRRs MI s _ y).mpr ⟨j, row.1, congrArg UScalar.val row.2.1, row.2.2⟩

/-- The scan has seen the rows before `i`. It put an RR `y` that is `taken` in the answer as `put y`, `added` of them. The records in the answer
from before the scan are `old`. -/
structure Scan (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (z : Usize) (taken : Dns.RR → Prop)
    (put : Dns.RR → Dns.RR) (old : Dns.RR → Prop) (answer : List Dns.RR) (i : Nat) (added : I32) : Prop where
  source : ∀ x ∈ answer, old x ∨ ∃ j < i, ∃ y, ZoneRow MI s z j y ∧ taken y ∧ x = put y
  none_ : added.val = 0 → ∀ j < i, ∀ y, ZoneRow MI s z j y → ¬ taken y
  count : 0 ≤ added.val

variable {taken : Dns.RR → Prop} {put : Dns.RR → Dns.RR} {old : Dns.RR → Prop} {answer : List Dns.RR} {i i' : Usize} {added added' : I32}

theorem Scan.start (olds : ∀ x ∈ answer, old x) : Scan MI s z taken put old answer (0#usize).val 0#i32 :=
  ⟨fun x mem => .inl (olds x mem), fun _ _ lt => absurd lt (Nat.not_lt_zero _), le_rfl⟩

theorem Scan.keeps {s' : responder.Server M Z R B O S X} {k : Nat} (keeps : Keeps MI k s s')
    (scan : Scan MI s z taken put old answer i.val added) : Scan MI s' z taken put old answer i.val added := by
  obtain ⟨rows, octets, -⟩ := DnsResponderLookupExact.keeps_rows MI keeps
  have same : ZoneRow MI s' z = ZoneRow MI s z := by unfold ZoneRow; rw [rows, octets]
  exact ⟨same ▸ scan.source, same ▸ scan.none_, scan.count⟩

/-- A row that the scan leaves out. -/
theorem Scan.pass (scan : Scan MI s z taken put old answer i.val added) (step : i'.val = i.val + 1)
    (out : ∀ y, ZoneRow MI s z i.val y → ¬ taken y) : Scan MI s z taken put old answer i'.val added where
  source x mem := (scan.source x mem).imp_right fun ⟨j, lt, is⟩ => ⟨j, by omega, is⟩
  none_ zero j lt y row := by
    by_cases here : j = i.val
    · exact out y (here ▸ row)
    · exact scan.none_ zero j (by omega) y row
  count := scan.count

/-- A row that the scan takes. Its record goes to the end of the answer, or was there. -/
theorem Scan.take (scan : Scan MI s z taken put old answer i.val added) (step : i'.val = i.val + 1) (counts : added'.val = added.val + 1)
    {y : Dns.RR} (row : ZoneRow MI s z i.val y) (isTaken : taken y) {answer' : List Dns.RR} (grows : ∀ x ∈ answer', x ∈ answer ∨ x = put y) :
    Scan MI s z taken put old answer' i'.val added' where
  source x mem := by
    rcases grows x mem with mem | rfl
    · exact (scan.source x mem).imp_right fun ⟨j, lt, is⟩ => ⟨j, by omega, is⟩
    · exact .inr ⟨i.val, by omega, y, row, isTaken, rfl⟩
  none_ zero := absurd zero (by have := scan.count; omega)
  count := by have := scan.count; omega

/-- The record of the row that the scan comes to is not in the answer. -/
theorem Scan.new {config : responder.Config} (good : StoreGood MI config s) (scan : Scan MI s z taken put old answer i.val added)
    (puts : ∀ a b, taken a → taken b → Dns.SameRR (put a) (put b) → Dns.SameRR a b) {y : Dns.RR} (row : ZoneRow MI s z i.val y)
    (isTaken : taken y) (olds : ∀ x, old x → ¬ Dns.SameRR x (put y)) : ∀ x ∈ answer, ¬ Dns.SameRR x (put y) := fun x mem same => by
  rcases scan.source x mem with isOld | ⟨j, lt, x, ⟨inUse, zone, rr⟩, isTaken', rfl⟩
  · exact olds x isOld same
  · exact DnsResponderLookupNoDup.nodup_rows MI good lt row.1 (zone.trans row.2.1.symm) rr row.2.2 (puts x y isTaken' isTaken same)

/-- When the scan took no row, the zone has no RR for it. -/
theorem Scan.nothing {config : responder.Config} (good : StoreGood MI config s) (scan : Scan MI s z taken put old answer i.val 0#i32)
    (past : s.records_len.val ≤ i.val) : ∀ y ∈ zoneRRs MI s z.val, ¬ taken y := fun y mem => by
  obtain ⟨j, inUse, zone, rr⟩ := (mem_zoneRRs MI s _ y).mp mem
  have := recordRows_length MI (good.toW MI none)
  exact scan.none_ rfl j (by omega) y ⟨inUse, UScalar.eq_of_val_eq zone, rr⟩

end DnsResponderFull
