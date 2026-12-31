import DnsEngine.Lemmas.Responder.Lookup.Full.Push
import DnsEngine.Top.Loaded.RowsFit

/-! # The room that the loads leave

The tables are as long as the program chose, and the octets in use are no more than the loads take.
With `rows_fit`, a server that has no room for a load has been given more than `Fits` counts. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore
open DnsEffect.Responder.Store (soaOctets dataOctets)

set_option autoImplicit false

namespace DnsLoaded

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {limits : responder.Limits} {udp : Nat} {loads : Loads}
  {s s' : responder.Server M Z R B O S X}

/-- The octets that the loads take. -/
def octetsTaken (loads : Loads) : Nat :=
  ((loads.zones.map Prod.snd).map zoneOctets).sum + ((loads.records.map Prod.snd).map recordOctets).sum +
    (loads.blocked.map fun n => n.len.val).sum

structure Room (MI : responder.Memory M Z R B O S X) (limits : responder.Limits) (loads : Loads) (s : responder.Server M Z R B O S X) : Prop where
  zones : (listOf MI.coreconvertAsRefSelf_ZonesSliceZoneRowInst s.arenas.zones).length = limits.zones.val
  records : (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length = limits.records.val
  blocked : (listOf MI.coreconvertAsRefSelf_BlockedSliceBlockedRowInst s.arenas.blocked).length = limits.blocked.val
  octets : (octetsOf MI s).length = limits.octets.val
  /-- The sections have a row for each record of a reply, and one for OPT. -/
  seats : DnsResponderFull.Seats MI s limits.reply_records.val
  taken : s.octets_len.val ≤ octetsTaken loads

/-- A load leaves the tables as long as they were. -/
theorem Room.next {loads' : Loads} (room : Room MI limits loads s) (sizes : SameSizes MI s s')
    (taken : s'.octets_len.val ≤ octetsTaken loads') : Room MI limits loads' s' :=
  ⟨sizes.zones.trans room.zones, sizes.records.trans room.records, sizes.blocked.trans room.blocked, sizes.octets.trans room.octets,
    by rw [DnsResponderFull.Seats, sizes.sections]; exact room.seats, taken⟩

theorem Room.frame (hlaw : DnsResponderArena.MemoryLawful MI) (room : Room MI limits loads s) (tables : Tables MI udp loads s)
    (frame : DnsResponderLookupFrame.RowsShort MI s → DnsResponderBare.Frame MI s s') : Room MI limits loads s' := by
  obtain ⟨_, good, _⟩ := tables.good
  obtain ⟨_, _, _, frame⟩ := frame (DnsResponderLookup.storeGood_rowsShort MI hlaw good)
  obtain ⟨_, view, isLength⟩ := room.seats
  obtain ⟨rows, view, same⟩ := frame.sections _ view
  rw [frame.eq]
  exact { room with seats := ⟨rows, view, same.trans isLength⟩ }

theorem name_length {nm : names.Name} {n : Dns.Name} (named : IsName nm n) : n.flat.length = nm.len.val := by
  rw [← DnsEffect.Names.nameBytes_length, ← named.2]; simp [wireOf]

theorem room_left (hlaw : DnsResponderArena.MemoryLawful MI) (given : Given (engine MI) limits udp loads s) : Room MI limits loads s := by
  induction given with
  | made made =>
    obtain ⟨_, builder, arenas, run, rfl, -⟩ := made
    obtain ⟨-, laid, octets, -, viewSections, octetsLength, -, sectionsLength, zones, records, blocked, fields⟩ :=
      DnsEffect.Responder.built MI builder arenas _ run
    obtain ⟨_, viewZones, zones⟩ := zones
    obtain ⟨_, viewRecords, records⟩ := records
    obtain ⟨_, viewBlocked, blocked⟩ := blocked
    rw [← fields.arenas] at octets viewSections viewZones viewRecords viewBlocked
    exact {
      zones := by rw [listOf_ok _ _ _ viewZones]; exact zones
      records := by rw [listOf_ok _ _ _ viewRecords]; exact records
      blocked := by rw [listOf_ok _ _ _ viewBlocked]; exact blocked
      octets := by simp only [octetsOf, wireOf, listOf_ok _ _ _ octets, List.length_map]; exact octetsLength.trans (congrArg UScalar.val laid.octets)
      seats := ⟨_, viewSections, sectionsLength.trans laid.sections⟩
      taken := by simp [fields.octets_len] }
  | zone given origin call room =>
    obtain ⟨_, good, _⟩ := (tables hlaw given).good
    obtain ⟨on, named⟩ := origin
    have out := add_zone_out MI hlaw good named call
    obtain ⟨rfl, added⟩ := out.added _ rfl
    have taken := room.taken
    have octets_len := added.octets_len
    rw [name_length named] at octets_len
    refine room.next out.room.sizes ?_
    simp [octetsTaken, zoneOctets] at taken octets_len ⊢
    omega
  | @record _ _ _ _ handle record given isZone owner call room =>
    obtain ⟨_, good, _⟩ := (tables hlaw given).good
    obtain ⟨n, named⟩ := owner
    obtain ⟨-, out, -⟩ := add_record_goodW MI hlaw (good.toW MI none) good.marked handle record named (kind_typeOf _) _ call
    have taken := room.taken
    have octets_len := out.octets_len
    rw [name_length named] at octets_len
    refine room.next out.grows.room.sizes ?_
    simp [octetsTaken, recordOctets, wireOf] at taken octets_len ⊢
    omega
  | zoneRefused given origin call room =>
    obtain ⟨_, good, _⟩ := (tables hlaw given).good
    have out := add_zone_out MI hlaw good origin.choose_spec call
    exact room.next out.room.sizes (out.octets_len _ rfl ▸ room.taken)
  | @recordRefused _ _ _ handle record _ given owner call room =>
    obtain ⟨_, good, _⟩ := (tables hlaw given).good
    obtain ⟨-, out, -⟩ := add_record_goodW MI hlaw (good.toW MI none) good.marked handle record owner.choose_spec (kind_typeOf _) _ call
    have kept := out.kept _ rfl
    exact room.next kept.room.sizes (kept.octets_len ▸ room.taken)
  | blocked given isName call room =>
    obtain ⟨_, good, _⟩ := (tables hlaw given).good
    obtain ⟨n, named⟩ := isName
    have out := block_out MI hlaw (good.toW MI none) named call
    have octets_len := (out.taken rfl).2
    have taken := room.taken
    rw [name_length named] at octets_len
    refine room.next out.sizes ?_
    simp [octetsTaken] at taken ⊢
    omega
  | blockRefused given isName call room =>
    obtain ⟨_, good, _⟩ := (tables hlaw given).good
    have out := block_out MI hlaw (good.toW MI none) isName.choose_spec call
    exact room.next out.sizes ((out.refused _ rfl).2 ▸ room.taken)
  | answered given call room => exact room.frame hlaw (tables hlaw given) fun short => (DnsResponderWrites.answer_writes hlaw short call).frame
  | truncated given call room => exact room.frame hlaw (tables hlaw given) fun short => (DnsResponderWrites.truncated_writes hlaw short call).frame
  | served given call room => exact room.frame hlaw (tables hlaw given) fun short => DnsResponderWrites.serve_frame hlaw short call

end DnsLoaded
