import DnsEngine.Lemmas.Responder.Store.Inv

/-! # What a load leaves of the tables

No load makes a table longer or shorter (`SameSizes`), and only `block` changes the names to block (`SameRoom`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

namespace DnsResponderStore

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- The tables of `s'` are as long as those of `s`. -/
structure SameSizes (s s' : responder.Server M Z R B O S X) : Prop where
  zones : (listOf MI.coreconvertAsRefSelf_ZonesSliceZoneRowInst s'.arenas.zones).length =
    (listOf MI.coreconvertAsRefSelf_ZonesSliceZoneRowInst s.arenas.zones).length
  records : (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s'.arenas.records).length =
    (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length
  blocked : (listOf MI.coreconvertAsRefSelf_BlockedSliceBlockedRowInst s'.arenas.blocked).length =
    (listOf MI.coreconvertAsRefSelf_BlockedSliceBlockedRowInst s.arenas.blocked).length
  octets : (octetsOf MI s').length = (octetsOf MI s).length

/-- The tables of `s'` are as long as those of `s`, with the same names to block. -/
structure SameRoom (s s' : responder.Server M Z R B O S X) : Prop where
  zones : (listOf MI.coreconvertAsRefSelf_ZonesSliceZoneRowInst s'.arenas.zones).length =
    (listOf MI.coreconvertAsRefSelf_ZonesSliceZoneRowInst s.arenas.zones).length
  records : (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s'.arenas.records).length =
    (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length
  octets : (octetsOf MI s').length = (octetsOf MI s).length
  blocked : s'.arenas.blocked = s.arenas.blocked
  blocked_len : s'.blocked_len = s.blocked_len

theorem SameRoom.refl (s : responder.Server M Z R B O S X) : SameRoom MI s s := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem SameRoom.trans {s s1 s2 : responder.Server M Z R B O S X} (h1 : SameRoom MI s s1) (h2 : SameRoom MI s1 s2) : SameRoom MI s s2 :=
  ⟨h2.zones.trans h1.zones, h2.records.trans h1.records, h2.octets.trans h1.octets, h2.blocked.trans h1.blocked, h2.blocked_len.trans h1.blocked_len⟩

theorem SameRoom.sizes {s s' : responder.Server M Z R B O S X} (same : SameRoom MI s s') : SameSizes MI s s' :=
  ⟨same.zones, same.records, by rw [same.blocked], same.octets⟩

/-- The names to block. -/
noncomputable def blockedNames (s : responder.Server M Z R B O S X) : List Dns.Name :=
  (blockedRows MI s).map fun row => (nameAt (octetsOf MI s) row.name.val row.len.val).getD []

theorem mem_blockedNames {w : Option Nat} {config : responder.Config} {s : responder.Server M Z R B O S X} (good : StoreGoodW MI w config s)
    {n : Dns.Name} : n ∈ blockedNames MI s ↔ ∃ row ∈ blockedRows MI s, NameAt (octetsOf MI s) s.octets_len.val row.name.val row.len.val n := by
  refine List.mem_map.trans (exists_congr fun row => and_congr_right fun mem => ?_)
  obtain ⟨m, named, -⟩ := good.blocked row mem
  rw [nameAt_of named, Option.getD_some]
  exact ⟨fun same => same ▸ named, fun named' => Option.some.inj ((nameAt_of named).symm.trans (nameAt_of named'))⟩

/-- No RR that is held is at or below a name to block. -/
theorem not_blocked {w : Option Nat} {config : responder.Config} {s : responder.Server M Z R B O S X} (good : StoreGoodW MI w config s) {n : Dns.Name}
    (mem : n ∈ blockedNames MI s) {r : Dns.RR} (held : r ∈ (dataOf MI s).held) : ¬ Dns.Name.AtOrBelow r.name n := by
  obtain ⟨row, isRow, named⟩ := (mem_blockedNames MI good).mp mem
  obtain ⟨_, named', clear⟩ := good.blocked row isRow
  obtain rfl := Option.some.inj ((nameAt_of named').symm.trans (nameAt_of named))
  exact clear r held

theorem blockedNames_frame {w : Option Nat} {config : responder.Config} {s s' : responder.Server M Z R B O S X} (good : StoreGoodW MI w config s)
    (rows : blockedRows MI s' = blockedRows MI s) (frame : Frame (octetsOf MI s) (octetsOf MI s') s.octets_len.val) :
    blockedNames MI s' = blockedNames MI s := by
  simp only [blockedNames, rows]
  refine List.map_congr_left fun row mem => ?_
  obtain ⟨_, named, -⟩ := good.blocked row mem
  rw [nameAt_of named, nameAt_of (nameAt_frame named frame le_rfl)]

theorem SameRoom.names {w : Option Nat} {config : responder.Config} {s s' : responder.Server M Z R B O S X} (same : SameRoom MI s s')
    (good : StoreGoodW MI w config s) (frame : Frame (octetsOf MI s) (octetsOf MI s') s.octets_len.val) : blockedNames MI s' = blockedNames MI s :=
  blockedNames_frame MI good (by simp only [blockedRows, same.blocked, same.blocked_len]) frame

end DnsResponderStore
