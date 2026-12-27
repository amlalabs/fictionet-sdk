import DnsEngine.Effect.Responder.Store.Scan

/-! # `Server::record`, the one place proofs read it

`record` reads row `i` of the records arena, or `RecordRow::EMPTY` past the
arena's end (`rowAt`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- Row `i` of the arena `rows`, or `EMPTY` past its end. -/
def rowAt (rows : Slice responder.RecordRow) (i : Usize) : responder.RecordRow :=
  if h : i.val < rows.val.length then rows.val[i.val] else responder.RecordRow.EMPTY

private theorem index_ok {α : Type} (rows : Slice α) (i : Usize) (h : i.val < rows.val.length) :
    Slice.index_usize rows i = ok (rows.val[i.val]'h) := by
  simp [Slice.index_usize, List.getElem?_eq_getElem h]

/-- The effect of `Server::record` on the arena's view `rows`. -/
theorem record_eq (s : responder.Server M Z R B O S X) {rows : Slice responder.RecordRow}
    (view : MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst.as_ref s.arenas.records = ok rows)
    (i : Usize) : responder.store.Server.record MI s i = ok (rowAt rows i) := by
  unfold responder.store.Server.record rowAt
  by_cases h : i.val < rows.val.length
  · have hlt : i < Slice.len rows := by simpa using h
    simp only [view, bind_ok, hlt, ↓reduceIte, index_ok rows i h, h, ↓reduceDIte]
  · have hlt : ¬ i < Slice.len rows := by simpa using h
    simp only [view, bind_ok, hlt, ↓reduceIte, h, ↓reduceDIte]

/-- A row `record` answered is `rowAt` of the arena's view. -/
theorem record_effect (s : responder.Server M Z R B O S X) (i : Usize) (row : responder.RecordRow) :
    responder.store.Server.record MI s i = ok row ↔
      ∃ rows, MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst.as_ref s.arenas.records = ok rows ∧
        row = rowAt rows i := by
  constructor
  · intro h
    have h' := h
    unfold responder.store.Server.record at h'
    obtain ⟨rows, hv, -⟩ := bind_ok_iff.mp h'
    exact ⟨rows, hv, DnsEffect.Lib.ok_inj (h.symm.trans (record_eq MI s hv i))⟩
  · rintro ⟨rows, hv, rfl⟩
    exact record_eq MI s hv i

/-- `record` reads only the records arena. -/
theorem record_same {s s' : responder.Server M Z R B O S X}
    (h : s'.arenas.records = s.arenas.records) (i : Usize) :
    responder.store.Server.record MI s' i = responder.store.Server.record MI s i := by
  unfold responder.store.Server.record; rw [h]

/-- Within the arena, `record` reads the row there. -/
theorem rowAt_of_lt (rows : Slice responder.RecordRow) (i : Usize) (h : i.val < rows.val.length) :
    rowAt rows i = rows.val[i.val] := by
  unfold rowAt; simp only [h, ↓reduceDIte]

end DnsEffect.Responder.Store
