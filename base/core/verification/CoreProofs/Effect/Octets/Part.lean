module

public import FictionetCore.Groups.piece_Piece
public import Library

@[expose] public section

/-! # `Octets::part`, the one place proofs read it

`Octets::part` cuts a range by cloning its piece, skipping `start`, and
truncating to `stop - start` (to `0` when `start` is not below `stop`); it
hands a short value to `Short::part`.

`part_effect` states a run as `PartRun`. It is the only proof that unfolds
`byte_stream.octets.Octets.part`. -/

open Aeneas Aeneas.Std Result
open fictionet_core byte_stream.octets

set_option autoImplicit false

namespace CoreEffect.Octets

variable {B : Type}

/-- A run of `Octets::part`: one constructor per variant and order of the bounds. -/
inductive PartRun (inst : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) :
    Octets B → Usize → Usize → Octets B → Prop
  | range {whole range range1 range2 : piece.Piece B} {start stop len : Usize}
      (clone : piece.Piece.Insts.CoreCloneClone.clone cl whole = ok range)
      (skip : piece.Piece.skip inst range start = ok range1)
      (ordered : start < stop)
      (sub : stop - start = ok len)
      (truncate : piece.Piece.truncate inst range1 len = ok range2) :
      PartRun inst cl (.Range whole) start stop (.Range range2)
  | range_empty {whole range range1 range2 : piece.Piece B} {start stop : Usize}
      (clone : piece.Piece.Insts.CoreCloneClone.clone cl whole = ok range)
      (skip : piece.Piece.skip inst range start = ok range1)
      (unordered : ¬ start < stop)
      (truncate : piece.Piece.truncate inst range1 0#usize = ok range2) :
      PartRun inst cl (.Range whole) start stop (.Range range2)
  | short {s s' : Short} {start stop : Usize}
      (part : Short.part s start stop = ok s') :
      PartRun inst cl (.Short s) start stop (.Short s')

theorem part_to_run {inst : core.convert.AsRef B (Slice U8)} {cl : core.clone.Clone B}
    {o : Octets B} {start stop : Usize} {r : Octets B}
    (h : Octets.part inst cl o start stop = ok r) : PartRun inst cl o start stop r := by
  unfold Octets.part at h
  cases o with
  | Range whole =>
    obtain ⟨range, hcl, h⟩ := Library.bind_ok_inv h
    obtain ⟨range1, hsk, h⟩ := Library.bind_ok_inv h
    by_cases hlt : start < stop
    · simp only [hlt, ↓reduceIte] at h
      obtain ⟨len, hsub, h⟩ := Library.bind_ok_inv h
      obtain ⟨range2, htr, h⟩ := Library.bind_ok_inv h
      cases Library.ok_inj h
      exact .range hcl hsk hlt hsub htr
    · simp only [hlt, ↓reduceIte, bind_ok] at h
      obtain ⟨range2, htr, h⟩ := Library.bind_ok_inv h
      cases Library.ok_inj h
      exact .range_empty hcl hsk hlt htr
  | Short s =>
    obtain ⟨s', hs, h⟩ := Library.bind_ok_inv h
    cases Library.ok_inj h
    exact .short hs

theorem part_of_run {inst : core.convert.AsRef B (Slice U8)} {cl : core.clone.Clone B}
    {o : Octets B} {start stop : Usize} {r : Octets B}
    (run : PartRun inst cl o start stop r) : Octets.part inst cl o start stop = ok r := by
  cases run with
  | range clone skip ordered sub truncate =>
    unfold Octets.part
    simp only [clone, skip, ordered, ↓reduceIte, sub, truncate, bind_ok]
  | range_empty clone skip unordered truncate =>
    unfold Octets.part
    simp only [clone, skip, unordered, ↓reduceIte, truncate, bind_ok]
  | short part =>
    unfold Octets.part
    simp only [part, bind_ok]

theorem part_effect (inst : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
    (o : Octets B) (start stop : Usize) (r : Octets B) :
    Octets.part inst cl o start stop = ok r ↔ PartRun inst cl o start stop r :=
  ⟨part_to_run, part_of_run⟩

end CoreEffect.Octets
