import DnsEngine.Lemmas.Responder.Store.Returns.Names
import DnsEngine.Record.Responder.Arena

/-! # The tables while a call writes them

A call that loads the server writes a few rows and octets, one after another. Between two writes the tables are not in order yet, but each of
them can be read and has the length it was made with (`Loadable`). That is all a write needs to return. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsStoreReturns

/-- The table `table` can be read and has `length` rows. -/
def Holds {A T : Type} (read : core.convert.AsRef A (Slice T)) (table : A) (length : Nat) : Prop :=
  ∃ rows, read.as_ref table = ok rows ∧ rows.length = length

theorem read_returns {A T : Type} (read : core.convert.AsRef A (Slice T)) (table : A) {length : Nat} (holds : Holds read table length) :
    read.as_ref table ⦃ fun rows => rows.length = length ⦄ := by
  obtain ⟨_, view, same⟩ := holds
  simp [view, same]

/-- What is handed out for writing is as long as the table, and so is the table after it was given back. -/
theorem write_returns {A T : Type} {read : core.convert.AsRef A (Slice T)} {write : core.convert.AsMut A (Slice T)}
    (lawful : DnsResponderArena.Lawful read write) (table : A) {length : Nat} (holds : Holds read table length) :
    write.as_mut table ⦃ rows back => rows.length = length ∧
      ∀ written : Slice T, written.length = length → Holds read (back written) length ⦄ := by
  obtain ⟨rows, back, view⟩ := lawful table
  obtain ⟨_, isRows, same⟩ := holds
  obtain rfl : rows = _ := by simpa [view.as_ref] using isRows
  simp only [view.as_mut, WP.spec_ok]
  exact ⟨same, fun written keeps => ⟨written, view.write_back written (keeps.trans same.symm), keeps⟩⟩

/-- How many rows and octets the tables of a server have room for. -/
structure Capacity where
  zones : Nat
  records : Nat
  blocked : Nat
  octets : Nat
  stage : Nat

variable {M Z R B O S X : Type}

/-- The data of the first `used` records is inside the first `octets` octets. -/
def DataInside (rows : Slice responder.RecordRow) (used octets : Nat) : Prop :=
  ∀ i row, i < used → rows.val[i]? = some row → row.data.val + row.data_len.val ≤ octets

/-- One more record, with its data inside. -/
theorem DataInside.more {rows : Slice responder.RecordRow} {used : Usize} {octets : Nat} (inside : DataInside rows used.val octets)
    (row : responder.RecordRow) (data : row.data.val + row.data_len.val ≤ octets) :
    DataInside (rows.set used row) (used.val + 1) octets := by
  grind [DataInside]

/-- Each table can be read and has its length, Rust can count past its end, and no more of it is in use than there is. -/
structure Loadable (MI : responder.Memory M Z R B O S X) (capacity : Capacity) (s : responder.Server M Z R B O S X) : Prop where
  zones : Holds MI.coreconvertAsRefSelf_ZonesSliceZoneRowInst s.arenas.zones capacity.zones
  records : Holds MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records capacity.records
  blocked : Holds MI.coreconvertAsRefSelf_BlockedSliceBlockedRowInst s.arenas.blocked capacity.blocked
  octets : Holds MI.coreconvertAsRefSelf_OctetsSliceU8Inst s.arenas.octets capacity.octets
  stage : Holds MI.coreconvertAsRefSelf_StageSliceU8Inst s.arenas.stage capacity.stage
  recordsInUse : s.records_len.val ≤ capacity.records
  dataInside : ∀ rows, MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst.as_ref s.arenas.records = ok rows →
    DataInside rows s.records_len.val capacity.octets
  octetsInUse : s.octets_len.val ≤ capacity.octets
  recordsCounted : 2 * capacity.records + 3 ≤ Usize.max
  octetsCounted : capacity.octets + 256 ≤ Usize.max
  stageCounted : capacity.stage + 65600 ≤ Usize.max

variable {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X} {capacity : Capacity}

@[step]
theorem read_zones (loadable : Loadable MI capacity s) :
    MI.coreconvertAsRefSelf_ZonesSliceZoneRowInst.as_ref s.arenas.zones ⦃ fun rows => rows.length = capacity.zones ⦄ :=
  read_returns _ _ loadable.zones

@[step]
theorem write_zones (lawful : DnsResponderArena.MemoryLawful MI) (loadable : Loadable MI capacity s) :
    MI.coreconvertAsMutSelf_ZonesSliceZoneRowInst.as_mut s.arenas.zones ⦃ rows back => rows.length = capacity.zones ∧
      ∀ written : Slice _, written.length = capacity.zones →
        Holds MI.coreconvertAsRefSelf_ZonesSliceZoneRowInst (back written) capacity.zones ⦄ :=
  write_returns lawful.zones _ loadable.zones

@[step]
theorem read_records (loadable : Loadable MI capacity s) :
    MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst.as_ref s.arenas.records ⦃ fun rows => rows.length = capacity.records ⦄ :=
  read_returns _ _ loadable.records

/-- The records handed out are the ones that are read, and those given back are read from then on. -/
@[step]
theorem write_records (lawful : DnsResponderArena.MemoryLawful MI) (loadable : Loadable MI capacity s) :
    MI.coreconvertAsMutSelf_RecordsSliceRecordRowInst.as_mut s.arenas.records ⦃ rows back =>
      rows.length = capacity.records ∧ DataInside rows s.records_len.val capacity.octets ∧
        ∀ written : Slice _, written.length = capacity.records →
          MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst.as_ref (back written) = ok written ⦄ := by
  obtain ⟨rows, back, view⟩ := lawful.records s.arenas.records
  obtain ⟨_, isRows, same⟩ := loadable.records
  obtain rfl : rows = _ := by simpa [view.as_ref] using isRows
  simp only [view.as_mut, WP.spec_ok]
  exact ⟨same, loadable.dataInside rows view.as_ref, fun written keeps => view.write_back written (keeps.trans same.symm)⟩

@[step]
theorem read_blocked (loadable : Loadable MI capacity s) :
    MI.coreconvertAsRefSelf_BlockedSliceBlockedRowInst.as_ref s.arenas.blocked ⦃ fun rows => rows.length = capacity.blocked ⦄ :=
  read_returns _ _ loadable.blocked

@[step]
theorem write_blocked (lawful : DnsResponderArena.MemoryLawful MI) (loadable : Loadable MI capacity s) :
    MI.coreconvertAsMutSelf_BlockedSliceBlockedRowInst.as_mut s.arenas.blocked ⦃ rows back => rows.length = capacity.blocked ∧
      ∀ written : Slice _, written.length = capacity.blocked →
        Holds MI.coreconvertAsRefSelf_BlockedSliceBlockedRowInst (back written) capacity.blocked ⦄ :=
  write_returns lawful.blocked _ loadable.blocked

@[step]
theorem read_octets (loadable : Loadable MI capacity s) :
    MI.coreconvertAsRefSelf_OctetsSliceU8Inst.as_ref s.arenas.octets ⦃ fun octets => octets.length = capacity.octets ⦄ :=
  read_returns _ _ loadable.octets

@[step]
theorem write_octets (lawful : DnsResponderArena.MemoryLawful MI) (loadable : Loadable MI capacity s) :
    MI.coreconvertAsMutSelf_OctetsSliceU8Inst.as_mut s.arenas.octets ⦃ octets back => octets.length = capacity.octets ∧
      ∀ written : Slice _, written.length = capacity.octets →
        Holds MI.coreconvertAsRefSelf_OctetsSliceU8Inst (back written) capacity.octets ⦄ :=
  write_returns lawful.octets _ loadable.octets

@[step]
theorem read_stage (loadable : Loadable MI capacity s) :
    MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage ⦃ fun octets => octets.length = capacity.stage ⦄ :=
  read_returns _ _ loadable.stage

@[step]
theorem write_stage (lawful : DnsResponderArena.MemoryLawful MI) (loadable : Loadable MI capacity s) :
    MI.coreconvertAsMutSelf_StageSliceU8Inst.as_mut s.arenas.stage ⦃ octets back => octets.length = capacity.stage ∧
      ∀ written : Slice _, written.length = capacity.stage →
        Holds MI.coreconvertAsRefSelf_StageSliceU8Inst (back written) capacity.stage ⦄ :=
  write_returns lawful.stage _ loadable.stage

end DnsStoreReturns
