import FictionetEngineDns
import DnsEngine.Record.Build

/-! # The responder's arenas

The responder reaches each arena through the `AsRef` and `AsMut` of its
`Memory` type. `Lawful` is what those do for arrays, `Vec` and slices: the
slice `as_mut` hands out is the one `as_ref` reads, and writing back a slice of
the same length stores exactly that slice. The responder's theorems hold for
every `Memory` whose arenas are lawful. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResponderArena

variable {M Z R B O S X : Type}

/-- What a lawful arena does for one value `x`: `as_mut` hands out the slice
`s` that `as_ref` reads, and its write-back `back` stores any slice of that
length. -/
structure LawfulAt {A T : Type} (r : core.convert.AsRef A (Slice T)) (m : core.convert.AsMut A (Slice T))
    (x : A) (s : Slice T) (back : Slice T → A) : Prop where
  as_mut : m.as_mut x = ok (s, back)
  as_ref : r.as_ref x = ok s
  write_back : ∀ s' : Slice T, s'.length = s.length → r.as_ref (back s') = ok s'

/-- `as_mut` hands out what `as_ref` reads, and its write-back stores the slice
written, for every value of the arena. -/
def Lawful {A T : Type} (r : core.convert.AsRef A (Slice T)) (m : core.convert.AsMut A (Slice T)) :
    Prop :=
  ∀ x, ∃ s back, LawfulAt r m x s back

/-- `Lawful` is its three facts spelled out as a conjunction. -/
theorem lawful_iff_spelled {A T : Type} {r : core.convert.AsRef A (Slice T)} {m : core.convert.AsMut A (Slice T)} :
    Lawful r m ↔ ∀ x, ∃ s back, m.as_mut x = ok (s, back) ∧ r.as_ref x = ok s ∧
      ∀ s' : Slice T, s'.length = s.length → r.as_ref (back s') = ok s' :=
  ⟨fun h x => (h x).imp fun _ => Exists.imp fun _ hx => ⟨hx.as_mut, hx.as_ref, hx.write_back⟩,
    fun h x => (h x).imp fun _ => Exists.imp fun _ hx =>
      { as_mut := hx.1, as_ref := hx.2.1, write_back := hx.2.2 }⟩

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

theorem slice_lawful {T : Type} : Lawful (DnsBuild.sliceRef (T := T)) DnsBuild.sliceMut := by
  intro x
  exact ⟨x, fun y => y, { as_mut := rfl, as_ref := rfl, write_back := fun _ _ => rfl }⟩

/-- Every arena of the slice memory is lawful. -/
theorem sliceMemory_lawful : MemoryLawful DnsBuild.sliceMemory :=
  {
    zones := slice_lawful,
    records := slice_lawful,
    blocked := slice_lawful,
    octets := slice_lawful,
    stage := slice_lawful,
    sections := slice_lawful }

end DnsResponderArena
