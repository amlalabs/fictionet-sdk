import DnsEngine.Effect.Responder.Store.Scan

/-! # `Server::zone`, the one place proofs read it

`zone` reads row `i` of the zones arena, or `ZoneRow::EMPTY` past the
arena's end (`zoneAt`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- Row `i` of the arena `rows`, or `EMPTY` past its end. -/
def zoneAt (rows : Slice responder.ZoneRow) (i : Usize) : responder.ZoneRow :=
  if h : i.val < rows.val.length then rows.val[i.val] else responder.ZoneRow.EMPTY

private theorem index_ok {α : Type} (rows : Slice α) (i : Usize) (h : i.val < rows.val.length) :
    Slice.index_usize rows i = ok (rows.val[i.val]'h) := by
  simp [Slice.index_usize, List.getElem?_eq_getElem h]

/-- The effect of `Server::zone` on the arena's view `rows`. -/
theorem zone_eq (s : responder.Server M Z R B O S X) {rows : Slice responder.ZoneRow}
    (view : MI.coreconvertAsRefSelf_ZonesSliceZoneRowInst.as_ref s.arenas.zones = ok rows)
    (i : Usize) : responder.store.Server.zone MI s i = ok (zoneAt rows i) := by
  unfold responder.store.Server.zone zoneAt
  by_cases h : i.val < rows.val.length
  · have hlt : i < Slice.len rows := by simpa using h
    simp only [view, bind_ok, hlt, ↓reduceIte, index_ok rows i h, h, ↓reduceDIte]
  · have hlt : ¬ i < Slice.len rows := by simpa using h
    simp only [view, bind_ok, hlt, ↓reduceIte, h, ↓reduceDIte]

/-- A row `zone` answered is `zoneAt` of the arena's view. -/
theorem zone_effect (s : responder.Server M Z R B O S X) (i : Usize) (row : responder.ZoneRow) :
    responder.store.Server.zone MI s i = ok row ↔
      ∃ rows, MI.coreconvertAsRefSelf_ZonesSliceZoneRowInst.as_ref s.arenas.zones = ok rows ∧
        row = zoneAt rows i := by
  constructor
  · intro h
    have h' := h
    unfold responder.store.Server.zone at h'
    obtain ⟨rows, hv, -⟩ := bind_ok_iff.mp h'
    exact ⟨rows, hv, DnsEffect.Lib.ok_inj (h.symm.trans (zone_eq MI s hv i))⟩
  · rintro ⟨rows, hv, rfl⟩
    exact zone_eq MI s hv i

/-- Within the arena, `zone` reads the row there. -/
theorem zoneAt_of_lt (rows : Slice responder.ZoneRow) (i : Usize) (h : i.val < rows.val.length) :
    zoneAt rows i = rows.val[i.val] := by
  unfold zoneAt; simp only [h, ↓reduceDIte]

end DnsEffect.Responder.Store
