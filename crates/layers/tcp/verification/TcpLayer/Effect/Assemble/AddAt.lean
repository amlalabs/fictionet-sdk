module

public import FictionetLayerTcp.Groups.assemble_insert_loop
import Library
public import FictionetLayerTcp.Groups.assemble_Runs_add_at
public import FictionetLayerTcp.Groups.assemble_add_at
import all FictionetLayerTcp.Groups.assemble_add_at

@[expose] public section

/-! # `assemble::add_at`, the one place proofs read it

`add_at` inserts or merges `[start, end)` into `rows[0..len]`: an empty
interval (`start ≥ end`) returns `((none, len), rows)`; otherwise it finds the
first run reaching `start` (`first_from`) and either inserts at the end,
inserts before a disjoint run, extends the hit run left and merges forward, or
merges forward without lowering `start`.

`add_at_effect` states a run as `AddAtRun`. This is the only file that unfolds
`assemble.add_at`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- What a run of `assemble::add_at` answers. -/
inductive AddAtRun (rows : Slice assemble.Run) (len : Usize) (start stop : U64) :
    ((Option Usize × Usize) × Slice assemble.Run) → Prop
  | empty (ge : start ≥ stop) :
      AddAtRun rows len start stop ((none, len), rows)
  | append {i : Usize} {out : (Option Usize × Usize) × Slice assemble.Run}
      (nonEmpty : ¬ (start ≥ stop))
      (first : assemble.first_from rows len start = ok i)
      (atEnd : i = len)
      (inserted : assemble.insert rows len i start stop = ok out) :
      AddAtRun rows len start stop out
  | before {i : Usize} {r : assemble.Run} {out : (Option Usize × Usize) × Slice assemble.Run}
      (nonEmpty : ¬ (start ≥ stop))
      (first : assemble.first_from rows len start = ok i)
      (beforeEnd : i ≠ len)
      (read : Slice.index_usize rows i = ok r)
      (disjoint : stop < r.start)
      (inserted : assemble.insert rows len i start stop = ok out) :
      AddAtRun rows len start stop out
  | extendLeft {i left : Usize} {r r1 r2 : assemble.Run} {hi : U64}
      {back1 back2 : assemble.Run → Slice assemble.Run}
      {rows2 : Slice assemble.Run}
      (nonEmpty : ¬ (start ≥ stop))
      (first : assemble.first_from rows len start = ok i)
      (beforeEnd : i ≠ len)
      (read : Slice.index_usize rows i = ok r)
      (overlap : ¬ (stop < r.start))
      (leftShift : start < r.start)
      (mutLeft : Slice.index_mut_usize rows i = ok (r1, back1))
      (merged : assemble.merge_from (back1 { r1 with start }) len i stop = ok ((hi, left), rows2))
      (mutEnd : Slice.index_mut_usize rows2 i = ok (r2, back2)) :
      AddAtRun rows len start stop ((some i, left), back2 { r2 with «end» := hi })
  | merge {i left : Usize} {r r1 : assemble.Run} {hi : U64}
      {back1 : assemble.Run → Slice assemble.Run}
      {rows1 : Slice assemble.Run}
      (nonEmpty : ¬ (start ≥ stop))
      (first : assemble.first_from rows len start = ok i)
      (beforeEnd : i ≠ len)
      (read : Slice.index_usize rows i = ok r)
      (overlap : ¬ (stop < r.start))
      (notLeft : ¬ (start < r.start))
      (merged : assemble.merge_from rows len i stop = ok ((hi, left), rows1))
      (mutEnd : Slice.index_mut_usize rows1 i = ok (r1, back1)) :
      AddAtRun rows len start stop ((some i, left), back1 { r1 with «end» := hi })

/-- `assemble::add_at` answers `out` exactly when `AddAtRun` says so. -/
theorem add_at_effect (rows : Slice assemble.Run) (len : Usize) (start stop : U64)
    (out : (Option Usize × Usize) × Slice assemble.Run) :
    assemble.add_at rows len start stop = ok out ↔ AddAtRun rows len start stop out := by
  unfold assemble.add_at
  constructor
  · intro h
    by_cases hempty : start ≥ stop
    · simp only [hempty, ↓reduceIte] at h
      cases Library.ok_inj h
      exact .empty hempty
    · simp only [hempty, ↓reduceIte] at h
      obtain ⟨i, hfirst, h1⟩ := Library.bind_ok_inv h
      by_cases hend : i = len
      · simp only [hend, ↓reduceIte] at h1
        exact .append hempty hfirst hend (by simpa [hend] using h1)
      · simp only [hend, ↓reduceIte] at h1
        obtain ⟨r, hread, h2⟩ := Library.bind_ok_inv h1
        by_cases hdisj : stop < r.start
        · simp only [hdisj, ↓reduceIte] at h2
          exact .before hempty hfirst hend hread hdisj h2
        · simp only [hdisj, ↓reduceIte] at h2
          by_cases hleft : start < r.start
          · simp only [hleft, ↓reduceIte] at h2
            obtain ⟨⟨r1, back1⟩, hmut1, h3⟩ := Library.bind_ok_inv h2
            simp only [uncurry_apply_pair] at h3
            obtain ⟨mres, hmerge, h4⟩ := Library.bind_ok_inv h3
            rcases mres with ⟨⟨hi, left⟩, rows2⟩
            simp only [uncurry_apply_pair] at h4
            obtain ⟨⟨r2, back2⟩, hmut2, hok⟩ := Library.bind_ok_inv h4
            simp only [uncurry_apply_pair] at hok
            cases Library.ok_inj hok
            exact .extendLeft hempty hfirst hend hread hdisj hleft hmut1 hmerge hmut2
          · simp only [hleft, ↓reduceIte] at h2
            obtain ⟨mres, hmerge, h3⟩ := Library.bind_ok_inv h2
            rcases mres with ⟨⟨hi, left⟩, rows1⟩
            simp only [uncurry_apply_pair] at h3
            obtain ⟨⟨r1, back1⟩, hmut1, hok⟩ := Library.bind_ok_inv h3
            simp only [uncurry_apply_pair] at hok
            cases Library.ok_inj hok
            exact .merge hempty hfirst hend hread hdisj hleft hmerge hmut1
  · intro run
    match run with
    | .empty (ge := hge) =>
      simp only [hge, ↓reduceIte]
    | .append (nonEmpty := hne) (first := hfirst) (atEnd := hend) (inserted := hins) =>
      simp only [hne, ↓reduceIte]
      rw [hfirst, bind_ok]
      simp only [hend, ↓reduceIte]
      simpa [hend] using hins
    | .before (nonEmpty := hne) (first := hfirst) (beforeEnd := hbe) (read := hread)
        (disjoint := hdisj) (inserted := hins) =>
      simp only [hne, ↓reduceIte]
      rw [hfirst, bind_ok]
      simp only [hbe, ↓reduceIte]
      rw [hread, bind_ok]
      simp only [hdisj, ↓reduceIte]
      exact hins
    | .extendLeft (nonEmpty := hne) (first := hfirst) (beforeEnd := hbe) (read := hread)
        (overlap := hov) (leftShift := hleft) (mutLeft := hmut1) (merged := hmerge)
        (mutEnd := hmut2) =>
      simp only [hne, ↓reduceIte]
      rw [hfirst, bind_ok]
      simp only [hbe, ↓reduceIte]
      rw [hread, bind_ok]
      simp only [hov, ↓reduceIte, hleft]
      rw [hmut1, bind_ok]
      simp only [uncurry_apply_pair]
      rw [hmerge, bind_ok]
      simp only [uncurry_apply_pair]
      rw [hmut2, bind_ok]
      simp only [uncurry_apply_pair]
    | .merge (nonEmpty := hne) (first := hfirst) (beforeEnd := hbe) (read := hread)
        (overlap := hov) (notLeft := hnl) (merged := hmerge) (mutEnd := hmut1) =>
      simp only [hne, ↓reduceIte]
      rw [hfirst, bind_ok]
      simp only [hbe, ↓reduceIte]
      rw [hread, bind_ok]
      simp only [hov, ↓reduceIte, hnl]
      rw [hmerge, bind_ok]
      simp only [uncurry_apply_pair]
      rw [hmut1, bind_ok]
      simp only [uncurry_apply_pair]

end TcpEffect
