import FictionetEngineDns

/-! # The responder's arenas

The responder reaches each arena through the `AsRef` and `AsMut` of its
`Memory` type. `Lawful` is what those do for arrays, `Vec` and slices: the
slice `as_mut` hands out is the one `as_ref` reads, and writing back a slice of
the same length stores exactly that slice. The responder's theorems hold for
every `Memory` whose arenas are lawful. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResponderArena

variable {M Z R B O S X : Type}

/-- `as_mut` hands out what `as_ref` reads, and its write-back stores the slice
written, for every value of the arena. -/
def Lawful {A T : Type} (r : core.convert.AsRef A (Slice T)) (m : core.convert.AsMut A (Slice T)) :
    Prop :=
  ∀ x, ∃ s back, m.as_mut x = ok (s, back) ∧ r.as_ref x = ok s ∧
    ∀ s' : Slice T, s'.length = s.length → r.as_ref (back s') = ok s'

/-- Every arena of `MI` is lawful. -/
structure MemoryLawful (MI : responder.Memory M Z R B O S X) : Prop where
  zones : Lawful MI.coreconvertAsRefSelf_ZonesSliceZoneRowInst
    MI.coreconvertAsMutSelf_ZonesSliceZoneRowInst
  records : Lawful MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst
    MI.coreconvertAsMutSelf_RecordsSliceRecordRowInst
  blocked : Lawful MI.coreconvertAsRefSelf_BlockedSliceBlockedRowInst
    MI.coreconvertAsMutSelf_BlockedSliceBlockedRowInst
  octets : Lawful MI.coreconvertAsRefSelf_OctetsSliceU8Inst
    MI.coreconvertAsMutSelf_OctetsSliceU8Inst
  stage : Lawful MI.coreconvertAsRefSelf_StageSliceU8Inst
    MI.coreconvertAsMutSelf_StageSliceU8Inst
  sections : Lawful MI.coreconvertAsRefSelf_SectionsSliceRecordInst
    MI.coreconvertAsMutSelf_SectionsSliceRecordInst

/-- Slices as their own arena: `as_ref` and `as_mut` are the identity. -/
def sliceRef {T : Type} : core.convert.AsRef (Slice T) (Slice T) := ⟨fun x => ok x⟩

/-- Slices as their own arena, mutably. -/
def sliceMut {T : Type} : core.convert.AsMut (Slice T) (Slice T) := ⟨fun x => ok (x, fun y => y)⟩

theorem slice_lawful {T : Type} : Lawful (sliceRef (T := T)) sliceMut := by
  intro x
  exact ⟨x, fun y => y, rfl, ⟨rfl, fun _ _ => rfl⟩⟩

/-- Every arena a slice: the memory the witnesses use. -/
def sliceMemory : responder.Memory Unit (Slice responder.ZoneRow) (Slice responder.RecordRow)
    (Slice responder.BlockedRow) (Slice Std.U8) (Slice Std.U8)
    (Slice fictionet_proto_dns.dns_message.Record) :=
  {
    coreconvertAsRefSelf_ZonesSliceZoneRowInst := sliceRef,
    coreconvertAsMutSelf_ZonesSliceZoneRowInst := sliceMut,
    coreconvertAsRefSelf_RecordsSliceRecordRowInst := sliceRef,
    coreconvertAsMutSelf_RecordsSliceRecordRowInst := sliceMut,
    coreconvertAsRefSelf_BlockedSliceBlockedRowInst := sliceRef,
    coreconvertAsMutSelf_BlockedSliceBlockedRowInst := sliceMut,
    coreconvertAsRefSelf_OctetsSliceU8Inst := sliceRef,
    coreconvertAsMutSelf_OctetsSliceU8Inst := sliceMut,
    coreconvertAsRefSelf_StageSliceU8Inst := sliceRef,
    coreconvertAsMutSelf_StageSliceU8Inst := sliceMut,
    coreconvertAsRefSelf_SectionsSliceRecordInst := sliceRef,
    coreconvertAsMutSelf_SectionsSliceRecordInst := sliceMut }

theorem sliceMemory_lawful : MemoryLawful sliceMemory :=
  {
    zones := slice_lawful,
    records := slice_lawful,
    blocked := slice_lawful,
    octets := slice_lawful,
    stage := slice_lawful,
    sections := slice_lawful }

end DnsResponderArena
