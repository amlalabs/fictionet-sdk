module

public import FictionetLayerTcp.Groups.assemble_prune_below_loop
public import CoreProofs.Lemmas.Loop.While
import CoreProofs.Lemmas.Loop.Admissible
import Library
public import FictionetLayerTcp.Groups.assemble_Runs_prune_below
import all FictionetLayerTcp.Groups.assemble_prune_below_loop

@[expose] public section

/-! # `assemble::prune_below`, the one place proofs read it

`prune_below` walks `rows[0..len]` from `0` while each run starts at or below
`ack`, recording `r.end` as `cut` whenever a dropped run straddles `ack`, and
then removes those `drop` runs from the front of the table.

`prune_below_effect` states a run as `PruneBelowRun`, with its scan loop
stated as `PruneBelowLoopRun` (`Loop.LoopWhile`). This is the only file that
unfolds `assemble.prune_below` or names `assemble.prune_below_loop`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- One drop round of `assemble::prune_below`'s scan loop. -/
inductive PruneBelowStep (rows : Slice assemble.Run) (len : Usize) (ack : U64) :
    (Usize × U64) → (Usize × U64) → Prop
  | mk {drop drop1 : Usize} {cut : U64} {r : assemble.Run}
      (below : drop < len)
      (read : Slice.index_usize rows drop = ok r)
      (covered : r.start ≤ ack)
      (inc : drop + 1#usize = ok drop1) :
      PruneBelowStep rows len ack (drop, cut) (drop1, if r.end > ack then r.end else cut)

/-- Termination of `assemble::prune_below`'s scan loop: past `len` or above `ack`. -/
inductive PruneBelowDone (rows : Slice assemble.Run) (len : Usize) (ack : U64) :
    (Usize × U64) → (Usize × U64) → Prop
  | past {drop : Usize} {cut : U64}
      (atEnd : ¬ (drop < len)) :
      PruneBelowDone rows len ack (drop, cut) (drop, cut)
  | above {drop : Usize} {cut : U64} {r : assemble.Run}
      (below : drop < len)
      (read : Slice.index_usize rows drop = ok r)
      (aboveAck : ¬ (r.start ≤ ack)) :
      PruneBelowDone rows len ack (drop, cut) (drop, cut)

/-- A run of `assemble::prune_below`'s scan loop from `(drop, cut)` to `out`. -/
abbrev PruneBelowLoopRun (rows : Slice assemble.Run) (len : Usize) (ack : U64)
    (state out : Usize × U64) : Prop :=
  Loop.LoopWhile (PruneBelowStep rows len ack) (PruneBelowDone rows len ack) state out

private theorem prune_below_loop_iff (rows : Slice assemble.Run) (len : Usize) (ack : U64)
    (drop : Usize) (cut : U64) (out : Usize × U64) :
    assemble.prune_below_loop rows len ack drop cut = ok out ↔
      PruneBelowLoopRun rows len ack (drop, cut) out := by
  constructor
  · revert drop cut out
    apply assemble.prune_below_loop.fixpoint_induct rows len ack
      (motive := fun f => ∀ drop cut out, f drop cut = ok out →
        PruneBelowLoopRun rows len ack (drop, cut) out)
    · exact Loop.answers_admissible2
        (fun drop cut out => PruneBelowLoopRun rows len ack (drop, cut) out)
    · intro f ih drop cut out h
      dsimp only at h
      by_cases hlt : drop < len
      · simp only [hlt, ↓reduceIte] at h
        obtain ⟨r, hread, h1⟩ := Library.bind_ok_inv h
        by_cases hcov : r.start ≤ ack
        · simp only [hcov, ↓reduceIte] at h1
          have hcut1 : (if r.end > ack then ok r.end else ok cut) =
              ok (if r.end > ack then r.end else cut) := by
            split <;> rfl
          rw [hcut1, bind_ok] at h1
          obtain ⟨drop1, hinc, hrest⟩ := Library.bind_ok_inv h1
          exact .step (.mk hlt hread hcov hinc) (ih drop1 _ out hrest)
        · simp only [hcov, ↓reduceIte] at h1
          cases Library.ok_inj h1
          exact .done (.above hlt hread hcov)
      · simp only [hlt, ↓reduceIte] at h
        cases Library.ok_inj h
        exact .done (.past hlt)
  · intro run
    have hloop : ∀ (p out : Usize × U64),
        PruneBelowLoopRun rows len ack p out →
        assemble.prune_below_loop rows len ack p.1 p.2 = ok out := by
      intro p out hrun
      induction hrun with
      | done stop =>
        match stop with
        | .past (atEnd := hge) =>
          rw [assemble.prune_below_loop]
          simp only [hge, ↓reduceIte]
        | .above (below := hlt) (read := hread) (aboveAck := hab) =>
          rw [assemble.prune_below_loop]
          simp only [hlt, ↓reduceIte, hread, bind_ok, hab]
      | step next _ ih =>
        match next with
        | .mk (cut := cut) (r := r) (below := hlt) (read := hread) (covered := hcov)
            (inc := hinc) =>
          rw [assemble.prune_below_loop]
          simp only [hlt, ↓reduceIte, hread, bind_ok, hcov]
          have hcut1 : (if r.end > ack then ok r.end else ok cut) =
              ok (if r.end > ack then r.end else cut) := by
            split <;> rfl
          rw [hcut1, bind_ok, hinc, bind_ok]
          exact ih
    exact hloop (drop, cut) out run

/-- What a run of `assemble::prune_below` answers. -/
inductive PruneBelowRun (rows : Slice assemble.Run) (len : Usize) (ack : U64) :
    ((Usize × U64) × Slice assemble.Run) → Prop
  | mk {drop left : Usize} {cut : U64} {rows1 : Slice assemble.Run}
      (loop : PruneBelowLoopRun rows len ack (0#usize, 0#u64) (drop, cut))
      (removed : assemble.remove rows len 0#usize drop = ok (left, rows1)) :
      PruneBelowRun rows len ack ((left, cut), rows1)

/-- `assemble::prune_below` answers `out` exactly when `PruneBelowRun` says so. -/
theorem prune_below_effect (rows : Slice assemble.Run) (len : Usize) (ack : U64)
    (out : (Usize × U64) × Slice assemble.Run) :
    assemble.prune_below rows len ack = ok out ↔ PruneBelowRun rows len ack out := by
  unfold assemble.prune_below
  constructor
  · intro h
    obtain ⟨⟨drop, cut⟩, hloop, h1⟩ := Library.bind_ok_inv h
    simp only [uncurry_apply_pair] at h1
    obtain ⟨⟨left, rows1⟩, hrem, hok⟩ := Library.bind_ok_inv h1
    simp only [uncurry_apply_pair] at hok
    cases Library.ok_inj hok
    exact .mk ((prune_below_loop_iff rows len ack 0#usize 0#u64 (drop, cut)).mp hloop) hrem
  · intro run
    match run with
    | .mk (loop := hloop) (removed := hrem) =>
      rw [(prune_below_loop_iff rows len ack 0#usize 0#u64 _).mpr hloop, bind_ok]
      simp only [uncurry_apply_pair]
      rw [hrem, bind_ok]
      simp only [uncurry_apply_pair]

end TcpEffect
