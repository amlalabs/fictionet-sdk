import DnsEngine.Effect.Responder.Store.Scan

/-! # `Server::set_row`, the one place proofs read it

`set_row` writes `row` at `i` in the records arena and keeps every other part.
`set_row_effect` states it as `SetRow.Run`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- The server `set_row` leaves. -/
inductive SetRow.Run (s : responder.Server M Z R B O S X) (i : Usize) (row : responder.RecordRow) :
    responder.Server M Z R B O S X → Prop
  | mk {rows rows' : Slice responder.RecordRow} {back : Slice responder.RecordRow → R}
      (open_ : MI.coreconvertAsMutSelf_RecordsSliceRecordRowInst.as_mut s.arenas.records =
        ok (rows, back))
      (write : Slice.update rows i row = ok rows') :
      SetRow.Run s i row { s with arenas := { s.arenas with records := back rows' } }

/-- The effect of `Server::set_row`. -/
theorem set_row_effect (s : responder.Server M Z R B O S X) (i : Usize) (row : responder.RecordRow)
    (s' : responder.Server M Z R B O S X) :
    responder.store.Server.set_row MI s i row = ok s' ↔ SetRow.Run MI s i row s' := by
  unfold responder.store.Server.set_row
  constructor
  · intro h
    obtain ⟨⟨rows, back⟩, hm, h⟩ := bind_ok_iff.mp h
    obtain ⟨rows', hw, h⟩ := bind_ok_iff.mp h
    rw [← DnsEffect.Lib.ok_inj h]
    exact .mk hm hw
  · intro hr
    cases hr with
    | mk hm hw => simp only [hm, bind_ok, uncurry_apply_pair, hw]

end DnsEffect.Responder.Store
