import FictionetEngineDhcp.Groups.server_places_note
import Library

/-! # `places::note`, the one place proofs read it

`note places pools a m`: looks up `a` in `pools`; if found, applies `m` with
`bump` without touching list links.

Form: two outcomes (`absent` / `bumped`). `note_effect` states a run as
`NoteRun` and is the only proof that unfolds `server.places.note`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerPlaces

/-- A run of `places::note`. -/
inductive NoteRun (pl : Slice server.places.Place) (pools : Slice server.config.PoolRow)
    (a : U32) (m : server.places.Mark) : Slice server.places.Place → Prop
  | absent (found : server.places.find pools a = ok none) :
      NoteRun pl pools a m pl
  | bumped {f : server.places.Found} {pl' : Slice server.places.Place}
      (found : server.places.find pools a = ok (some f))
      (bumped : server.places.bump pl f.row m = ok pl') :
      NoteRun pl pools a m pl'

theorem NoteRun.det {pl : Slice server.places.Place} {pools : Slice server.config.PoolRow}
    {a : U32} {m : server.places.Mark} {r1 r2 : Slice server.places.Place}
    (h1 : NoteRun pl pools a m r1) (h2 : NoteRun pl pools a m r2) : r1 = r2 := by
  match h1, h2 with
  | .absent .., .absent .. => rfl
  | .absent (found := f1) .., .bumped (found := f2) .. =>
    cases Library.ok_inj (f1.symm.trans f2)
  | .bumped (found := f1) .., .absent (found := f2) .. =>
    cases Library.ok_inj (f1.symm.trans f2)
  | .bumped (found := f1) (bumped := b1) .., .bumped (found := f2) (bumped := b2) .. =>
    cases Option.some.inj (Library.ok_inj (f1.symm.trans f2))
    exact Library.ok_inj (b1.symm.trans b2)

/-- The effect lemma of `places::note`. -/
theorem note_effect (pl : Slice server.places.Place) (pools : Slice server.config.PoolRow)
    (a : U32) (m : server.places.Mark) (r : Slice server.places.Place) :
    server.places.note pl pools a m = ok r ↔ NoteRun pl pools a m r := by
  unfold server.places.note
  constructor
  · intro h
    obtain ⟨o, ho, h⟩ := Library.bind_eq_ok.1 h
    cases o with
    | none =>
      cases Library.ok_inj h
      exact .absent ho
    | some f =>
      exact .bumped ho h
  · intro hr
    match hr with
    | .absent (found := hf) .. => rw [hf, bind_ok]
    | .bumped (found := hf) (bumped := hb) .. => rw [hf, bind_ok]; exact hb

end DhcpServerPlaces
