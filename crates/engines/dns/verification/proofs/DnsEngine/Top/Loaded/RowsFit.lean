import DnsEngine.Top.Loaded.OnePlace
import DnsEngine.Top.Loaded.ZoneRefused
import DnsEngine.Top.Loaded.Slots
import DnsEngine.Top.Loaded.Tables

/-! # The rows in use are no more than the loads pay for -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore

set_option autoImplicit false

namespace DnsLoaded

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {udp : Nat} {loads : Loads} {s : responder.Server M Z R B O S X}

/-- The row `j` of `s` is in the zone `k` and holds the RR `r`. -/
structure RowAt (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (j k : Nat) (r : Dns.RR) : Prop where
  zoneInUse : k < (zoneRows MI s).length
  mem : r ∈ zoneRRs MI s k
  row : ∃ inUse : j < (DnsResponderRun.recordRows MI s).length,
    (DnsResponderRun.recordRows MI s)[j].zone.val = k ∧ DnsResponderRun.rrOf (octetsOf MI s) (DnsResponderRun.recordRows MI s)[j] = some r

theorem row_at {config : responder.Config} {w : Option Nat} (good : StoreGoodW MI w config s) {j : Nat}
    (inUse : j < (DnsResponderRun.recordRows MI s).length) : ∃ k r, RowAt MI s j k r := by
  obtain ⟨r, row⟩ := good.rows _ (List.getElem_mem inUse)
  exact ⟨_, r, (zone_of_row MI good inUse).1, (mem_zoneRRs MI s _ r).mpr ⟨j, inUse, rfl, row.rr⟩, inUse, rfl, row.rr⟩

/-- A zone has an RR in one row. -/
theorem RowAt.unique (cuts : Cuts MI s) {i j k : Nat} {r : Dns.RR} (atI : RowAt MI s i k r) (atJ : RowAt MI s j k r) : i = j := by
  obtain ⟨hi, zoneI, rrI⟩ := atI.row
  obtain ⟨hj, zoneJ, rrJ⟩ := atJ.row
  have once := cuts.nodup k atI.zoneInUse
  simp only [zoneRRs, List.pairwise_filterMap, List.pairwise_filter] at once
  have once := List.pairwise_iff_getElem.mp once
  rcases Nat.lt_trichotomy i j with lt | eq | lt
  · exact (once i j hi hj lt (by simpa using zoneI) (by simpa using zoneJ) r rrI r rrJ (sameRR_refl r)).elim
  · exact eq
  · exact (once j i hj hi lt (by simpa using zoneJ) (by simpa using zoneI) r rrJ r rrI (sameRR_refl r)).elim

/-- Each row in use and each copy in `extra`, whose place at a cut is free, has a row of its own among those that the loads pay for. -/
theorem copies_fit (tables : Tables MI udp loads s) (extra : List Nat) (once : extra.Nodup)
    (free : ∀ j ∈ extra, ∃ k r, RowAt MI s j k r ∧ r.type.val = Dns.RRType.ns ∧
      ∀ i < (zoneRows MI s).length, r ∈ zoneRRs MI s i → ¬ AtCut (zoneRows MI s).length (orgOf MI s) (clOf MI s) i r) :
    s.records_len.val + extra.length ≤ 3 * (loads.zones.map Prod.snd).length + ((loads.records.map Prod.snd).map recordRows).sum := by
  classical
  obtain ⟨_, good, _⟩ := tables.good
  have goodW := good.toW MI none
  have cuts := Cuts.of_good MI good
  have base := base_of MI goodW
  choose! zone rr at_ using fun j (inUse : j < (DnsResponderRun.recordRows MI s).length) => row_at goodW inUse
  have gives {j : Nat} (inUse : j < (DnsResponderRun.recordRows MI s).length) : loads.Gives (rr j) :=
    tables.given _ (mem_held MI (at_ j inUse).mem)
  -- a row is known by its RR and by which of the two places it is in
  have same {i j : Nat} (hi : i < (DnsResponderRun.recordRows MI s).length) (hj : j < (DnsResponderRun.recordRows MI s).length) (rrs : rr i = rr j)
      (place : AtCut (zoneRows MI s).length (orgOf MI s) (clOf MI s) (zone i) (rr i) ↔
        AtCut (zoneRows MI s).length (orgOf MI s) (clOf MI s) (zone j) (rr j)) : i = j := by
    have atI := at_ i hi
    have atJ := at_ j hj
    rw [← rrs] at atJ place
    exact atI.unique cuts (one_place base cuts.share.owned atI.zoneInUse atJ.zoneInUse atI.mem atJ.mem place ▸ atJ)
  have copy {j : Nat} (mem : j ∈ extra) : j < (DnsResponderRun.recordRows MI s).length ∧ (rr j).type.val = Dns.RRType.ns ∧
      ∀ i < (zoneRows MI s).length, rr j ∈ zoneRRs MI s i → ¬ AtCut (zoneRows MI s).length (orgOf MI s) (clOf MI s) i (rr j) := by
    obtain ⟨k, r, row, isNs, free⟩ := free j mem
    obtain ⟨inUse, _, reads⟩ := row.row
    obtain ⟨_, _, reads'⟩ := (at_ j inUse).row
    obtain rfl := Option.some.inj (reads.symm.trans reads')
    exact ⟨inUse, isNs, free⟩
  let own (j : Nat) : Dns.RR × Bool := (rr j, decide (AtCut (zoneRows MI s).length (orgOf MI s) (clOf MI s) (zone j) (rr j)))
  have distinct : ((List.range (DnsResponderRun.recordRows MI s).length).map own ++ extra.map fun j => (rr j, true)).Nodup := by
    refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
    · refine List.Nodup.map_on (fun i hi j hj eq => ?_) List.nodup_range
      obtain ⟨rrs, place⟩ := Prod.mk.inj eq
      exact same (List.mem_range.mp hi) (List.mem_range.mp hj) rrs (decide_eq_decide.mp place)
    · refine List.Nodup.map_on (fun i hi j hj eq => ?_) once
      obtain ⟨inUseI, -, freeI⟩ := copy hi
      obtain ⟨inUseJ, -, freeJ⟩ := copy hj
      exact same inUseI inUseJ (Prod.mk.inj eq).1
        (iff_of_false (freeI _ (at_ i inUseI).zoneInUse (at_ i inUseI).mem) (freeJ _ (at_ j inUseJ).zoneInUse (at_ j inUseJ).mem))
    · rintro _ memI _ memJ rfl
      obtain ⟨i, hi, eq⟩ := List.mem_map.mp memI
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp memJ
      obtain ⟨rrs, place⟩ := Prod.mk.inj eq
      have atI := at_ i (List.mem_range.mp hi)
      exact (copy hj).2.2 _ atI.zoneInUse (rrs ▸ atI.mem) (rrs ▸ of_decide_eq_true place)
  have paid : (List.range (DnsResponderRun.recordRows MI s).length).map own ++ extra.map (fun j => (rr j, true)) ⊆ slots loads := by
    refine List.append_subset.mpr ⟨fun _ mem => ?_, fun _ mem => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp mem
      exact gives_slot (gives (List.mem_range.mp hj)) fun atCut => (of_decide_eq_true atCut).1
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp mem
      exact gives_slot (gives (copy hj).1) fun _ => (copy hj).2.1
  have le := (distinct.subperm paid).length_le
  rwa [List.length_append, List.length_map, List.length_map, List.length_range, recordRows_length MI goodW, slots_length] at le

theorem rows_fit (tables : Tables MI udp loads s) :
    s.records_len.val ≤ 3 * (loads.zones.map Prod.snd).length + ((loads.records.map Prod.snd).map recordRows).sum :=
  copies_fit tables [] .nil nofun

/-- The copies that a new zone takes have rows too. -/
theorem cuts_fit (tables : Tables MI udp loads s) {on : Dns.Name} {cls : U16} {ttl : U32} {outer : Option Usize}
    (placed : PlacedZone MI s on cls ttl outer) : s.records_len.val + (cutsTo MI s cls outer on s.records_len.val).length ≤
      3 * (loads.zones.map Prod.snd).length + ((loads.records.map Prod.snd).map recordRows).sum := by
  obtain ⟨_, good, _⟩ := tables.good
  have goodW := good.toW MI none
  refine copies_fit tables _ (List.nodup_range.filter _) fun j mem => ?_
  obtain ⟨r, inUse, reads, isNs, isClass, shares⟩ := ((mem_cutsTo MI).mp mem).2
  obtain ⟨type, rclass, -⟩ := rrOf_fields reads
  exact ⟨_, r, ⟨(zone_of_row MI goodW inUse).1, (mem_zoneRRs MI s _ r).mpr ⟨j, inUse, rfl, reads⟩, inUse, rfl, reads⟩,
    by rw [type, isNs, fin16_val, NS_val]; rfl,
    fun i hi mem => copy_place (base_of MI goodW) (Cuts.of_good MI good).share.owned placed.place hi mem
      (rclass.trans (congrArg fin16 isClass)) shares⟩

end DnsLoaded
