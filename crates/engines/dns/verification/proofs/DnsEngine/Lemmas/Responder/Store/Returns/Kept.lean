import DnsEngine.Lemmas.Lib.InRust
import DnsEngine.Lemmas.Responder.Store.Good
import DnsEngine.Lemmas.Responder.Store.Returns.Tables
import DnsEngine.Record.Responder.Frame

/-! # Tables that can be loaded, from the builder on

A server that was just made can be loaded (`built_loadable`), and it still can be after it answered a query (`Loadable.framed`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsStoreReturns

variable {A M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {s s' : responder.Server M Z R B O S X} {capacity : Capacity}

theorem holds {T U : Type} {read : core.convert.AsRef T (Slice U)} {write : core.convert.AsMut T (Slice U)}
    (lawful : DnsResponderArena.Lawful read write) (table : T) : ∃ length, Holds read table length :=
  let ⟨rows, _, view⟩ := lawful table
  ⟨rows.length, rows, view.as_ref, rfl⟩

theorem built_loadable (lawful : DnsResponderArena.MemoryLawful MI) {builder : responder.builder.Builder A} {arenas : responder.Arenas M Z R B O S X}
    (run : responder.builder.Builder.build_in MI builder arenas = ok (.Ok s))
    (inRust : ∀ rows, MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst.as_ref s.arenas.records = ok rows → 2 * (rows.length : Int) ≤ Isize.max) :
    ∃ capacity, Loadable MI capacity s := by
  obtain @⟨need, _, _, _, -, laid, octets, stage, -, octetsLength, stageLength, -, -, -, -, made⟩ := DnsEffect.Responder.built MI builder arenas s run
  obtain ⟨_, zones⟩ := holds lawful.zones s.arenas.zones
  obtain ⟨_, records, viewRecords, rfl⟩ := holds lawful.records s.arenas.records
  obtain ⟨_, blocked⟩ := holds lawful.blocked s.arenas.blocked
  have few := Library.room_after_isize (octets := 2 * records.length) (by exact_mod_cast inRust _ viewRecords)
  have := laid.headroom
  have := laid.stage
  have := congrArg UScalar.val laid.octets
  rw [← made.arenas] at octets stage
  refine ⟨⟨_, records.length, _, need.octets.val, need.stage.val⟩, {
    zones, blocked
    records := ⟨_, viewRecords, rfl⟩
    octets := ⟨_, octets, octetsLength⟩
    stage := ⟨_, stage, stageLength⟩
    recordsInUse := by simp [made.records_len]
    dataInside := fun _ _ _ _ inUse => by simp [made.records_len] at inUse
    octetsInUse := by simp [made.octets_len]
    recordsCounted := by simp only; omega
    octetsCounted := by simp only; omega
    stageCounted := laid.headroom }⟩

theorem Loadable.framed (loadable : Loadable MI capacity s) (frame : DnsResponderBare.Frame MI s s') : Loadable MI capacity s' := by
  obtain ⟨_, _, _, frame⟩ := frame
  obtain ⟨_, view, length⟩ := loadable.stage
  obtain ⟨_, view', same⟩ := frame.stage _ view
  obtain rfl := frame.eq
  exact { loadable with stage := ⟨_, view', same.trans length⟩ }

end DnsStoreReturns
