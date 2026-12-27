module

public import FictionetLayerTcp.Groups.assemble_prune_below_loop
import Library
public import FictionetLayerTcp.Groups.assemble_Runs_prune_below
import all FictionetLayerTcp.Groups.assemble_Runs_prune_below

@[expose] public section

/-! # `assemble::Runs::prune_below`, the one place proofs read it

`Runs::prune_below` delegates to `assemble::prune_below` on `self.rows` and
raises `self.dropped` to `cut` when `cut > self.dropped`.

`runs_prune_below_effect` states a run as `RunsPruneBelowRun`. This is the
only file that unfolds `assemble.Runs.prune_below`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- What a run of `assemble::Runs::prune_below` answers. -/
inductive RunsPruneBelowRun {E : Type _}
    (asMutInst : core.convert.AsMut E (Slice assemble.Run))
    (self : assemble.Runs E) (ack : U64) :
    assemble.Runs E → Prop
  | raised {s s1 : Slice assemble.Run} {back : Slice assemble.Run → E}
      {len : Usize} {cut : U64}
      (asMut : asMutInst.as_mut self.rows = ok (s, back))
      (pruned : assemble.prune_below s self.len ack = ok ((len, cut), s1))
      (above : cut > self.dropped) :
      RunsPruneBelowRun asMutInst self ack { rows := back s1, len, dropped := cut }
  | kept {s s1 : Slice assemble.Run} {back : Slice assemble.Run → E}
      {len : Usize} {cut : U64}
      (asMut : asMutInst.as_mut self.rows = ok (s, back))
      (pruned : assemble.prune_below s self.len ack = ok ((len, cut), s1))
      (notAbove : ¬ (cut > self.dropped)) :
      RunsPruneBelowRun asMutInst self ack { self with rows := back s1, len }

/-- `assemble::Runs::prune_below` answers `out` exactly when `RunsPruneBelowRun` says so. -/
theorem runs_prune_below_effect {E : Type _}
    (asRefInst : core.convert.AsRef E (Slice assemble.Run))
    (asMutInst : core.convert.AsMut E (Slice assemble.Run))
    (self : assemble.Runs E) (ack : U64)
    (out : assemble.Runs E) :
    assemble.Runs.prune_below asRefInst asMutInst self ack = ok out ↔
      RunsPruneBelowRun asMutInst self ack out := by
  unfold assemble.Runs.prune_below
  constructor
  · intro h
    obtain ⟨⟨s, back⟩, hmut, h1⟩ := Library.bind_ok_inv h
    simp only [uncurry_apply_pair] at h1
    obtain ⟨pres, hprune, h2⟩ := Library.bind_ok_inv h1
    rcases pres with ⟨⟨len, cut⟩, s1⟩
    simp only [uncurry_apply_pair] at h2
    by_cases hgt : cut > self.dropped
    · simp only [hgt, ↓reduceIte] at h2
      cases Library.ok_inj h2
      exact .raised hmut hprune hgt
    · simp only [hgt, ↓reduceIte] at h2
      cases Library.ok_inj h2
      exact .kept hmut hprune hgt
  · intro run
    match run with
    | .raised (asMut := hmut) (pruned := hprune) (above := hgt) =>
      rw [hmut, bind_ok]
      simp only [uncurry_apply_pair]
      rw [hprune, bind_ok]
      simp only [uncurry_apply_pair, hgt, ↓reduceIte]
    | .kept (asMut := hmut) (pruned := hprune) (notAbove := hle) =>
      rw [hmut, bind_ok]
      simp only [uncurry_apply_pair]
      rw [hprune, bind_ok]
      simp only [uncurry_apply_pair, hle, ↓reduceIte]

end TcpEffect
