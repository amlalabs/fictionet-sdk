import DnsEngine.Lemmas.Responder.Store.Accepted
import DnsEngine.Top.Loaded.Refused

/-! # The rows that the loads pay for

`Fits` counts three rows for a zone, one for a record and one more for an NS record. `slots` lists them: each RR of a load has a row, and each NS
record a second one for the other side of a cut. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderStore
open DnsResponderRun (fin16 fin32 wireOf)
open DnsEffect.Responder.Store (soaOctets dataOctets)

set_option autoImplicit false

namespace DnsLoaded

instance : Nonempty Dns.RR := ⟨⟨[], 0, 0, 0, .txt []⟩⟩

/-- The RR of a record, if it is one. -/
noncomputable def loadedRR (cls : Fin (2 ^ 16)) (n : Dns.Name) (kind : U16) (ttl : U32) (data : Dns.Bytes) : Dns.RR :=
  Classical.epsilon (RecordRR cls n kind ttl data)

theorem loadedRR_eq {cls : Fin (2 ^ 16)} {n : Dns.Name} {kind : U16} {ttl : U32} {data : Dns.Bytes} {r : Dns.RR}
    (is : RecordRR cls n kind ttl data r) :
    loadedRR cls n kind ttl data = r := (Classical.epsilon_spec ⟨r, is⟩).unique is

/-- The rows of a zone: its SOA record, and its NS record on both sides of the cut. -/
noncomputable def zoneSlots (zone : responder.store.Zone) : List (Dns.RR × Bool) :=
  let ns := loadedRR (fin16 zone.class) (nameOf zone.origin) 2#u16 zone.name_server_ttl_s (wireOf (dataOctets (.Ns zone.name_server)))
  [(loadedRR (fin16 zone.class) (nameOf zone.origin) 6#u16 zone.soa_ttl_s (wireOf (soaOctets zone.soa)), false), (ns, false), (ns, true)]

noncomputable def recordSlots (zone : responder.store.Zone) (record : records.Record) : List (Dns.RR × Bool) :=
  let rr := loadedRR (fin16 zone.class) (nameOf record.owner) (typeOf record.data) record.ttl_s (wireOf (dataOctets record.data))
  (rr, false) :: if typeOf record.data = 2#u16 then [(rr, true)] else []

noncomputable def slots (loads : Loads) : List (Dns.RR × Bool) :=
  loads.zones.flatMap (fun zone => zoneSlots zone.2) ++ loads.records.flatMap fun record => recordSlots record.1 record.2

theorem slots_length (loads : Loads) :
    (slots loads).length = 3 * (loads.zones.map Prod.snd).length + ((loads.records.map Prod.snd).map recordRows).sum := by
  have record (load : responder.store.Zone × records.Record) : (recordSlots load.1 load.2).length = recordRows load.2 := by
    unfold recordSlots recordRows; split <;> rfl
  simp [slots, zoneSlots, List.length_flatMap, record, Function.comp_def, Nat.mul_comm]

/-- An RR of the loads has a row, and an NS record has two. -/
theorem gives_slot {loads : Loads} {r : Dns.RR} (gives : loads.Gives r) {second : Bool} (isNs : second = true → r.type.val = Dns.RRType.ns) :
    (r, second) ∈ slots loads := by
  rw [slots, List.mem_append, List.mem_flatMap, List.mem_flatMap]
  cases gives with
  | soa mem is =>
    have : second = false := Bool.eq_false_iff.mpr fun is' => by have := isNs is'; rw [is.type] at this; cases this
    exact .inl ⟨_, mem, by simp [zoneSlots, loadedRR_eq is, this]⟩
  | nameServer mem is => exact .inl ⟨_, mem, by cases second <;> simp [zoneSlots, loadedRR_eq is]⟩
  | @record _ record mem is =>
    refine .inr ⟨_, mem, ?_⟩
    cases second with
    | false => simp [recordSlots, loadedRR_eq is]
    | true =>
      have : typeOf record.data = 2#u16 := UScalar.eq_of_val_eq (by have := isNs rfl; rwa [is.type, fin16_val] at this)
      simp [recordSlots, ← loadedRR_eq is, this]

end DnsLoaded
