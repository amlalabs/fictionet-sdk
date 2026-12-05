import DnsEngine.Effect.Responder.Store.Scan

/-! # `Server::push_row`, the one place proofs read it

`push_row` writes `row` at `records_len` in the records arena and counts it
when the arena has room; else it leaves the arena as its view gave it back.
Every other part is kept. `push_row_effect` states it as `PushRow.Run`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- The server `push_row` leaves. -/
inductive PushRow.Run (s : responder.Server M Z R B O S X) (row : responder.RecordRow) :
    responder.Server M Z R B O S X → Prop
  | pushed {rows rows' : Slice responder.RecordRow} {back : Slice responder.RecordRow → R} {n : Usize}
      (open_ : MI.coreconvertAsMutSelf_RecordsSliceRecordRowInst.as_mut s.arenas.records =
        ok (rows, back))
      (room : s.records_len < Slice.len rows)
      (write : Slice.update rows s.records_len row = ok rows')
      (count : s.records_len + 1#usize = ok n) :
      PushRow.Run s row { s with records_len := n, arenas := { s.arenas with records := back rows' } }
  | full {rows : Slice responder.RecordRow} {back : Slice responder.RecordRow → R}
      (open_ : MI.coreconvertAsMutSelf_RecordsSliceRecordRowInst.as_mut s.arenas.records =
        ok (rows, back))
      (noRoom : ¬ s.records_len < Slice.len rows) :
      PushRow.Run s row { s with arenas := { s.arenas with records := back rows } }

/-- The effect of `Server::push_row`. -/
theorem push_row_effect (s : responder.Server M Z R B O S X) (row : responder.RecordRow)
    (s' : responder.Server M Z R B O S X) :
    responder.store.Server.push_row MI s row = ok s' ↔ PushRow.Run MI s row s' := by
  unfold responder.store.Server.push_row
  constructor
  · intro h
    obtain ⟨m, hm, h⟩ := bind_ok_iff.mp h
    obtain ⟨rows, back⟩ := m
    by_cases hr : s.records_len < Slice.len rows
    · have h' : (if s.records_len < Slice.len rows then _ else _) = ok s' := h
      rw [ite_yes hr] at h'
      obtain ⟨rows', hw, h'⟩ := bind_ok_iff.mp h'
      obtain ⟨n, hn, h'⟩ := bind_ok_iff.mp h'
      rw [← DnsEffect.Lib.ok_inj h']
      exact PushRow.Run.pushed hm hr hw hn
    · have h' : (if s.records_len < Slice.len rows then _ else _) = ok s' := h
      rw [ite_no hr] at h'
      rw [← DnsEffect.Lib.ok_inj h']
      exact PushRow.Run.full hm hr
  · intro hr
    cases hr with
    | pushed hm hr hw hn => simp only [hm, bind_ok, uncurry_apply_pair, ite_yes hr, hw, hn]
    | full hm hr => simp only [hm, bind_ok, uncurry_apply_pair, ite_no hr]

end DnsEffect.Responder.Store
