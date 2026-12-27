import IpLayer.Lemmas.Id4.DrawsRun
import IpLayer.Lemmas.Reassemble.Drain

/-! # The host comes to rest under the rule of the counters

The events that bring the host to rest (`Drains`) keep `DrawsRun`: a frame that leaves holds the counters, and a frame
that becomes owed draws no Identification. -/

open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerHost IpLayerId4
set_option autoImplicit false

namespace IpLayerTop

/-- The run of `DrawsRun` whose counters were last touched at `at_` or before. -/
def DrawsRunBy (H : Whole.Hosts) (ct : Whole.State → Prop) (counter : BitVec 32 → BitVec 32 → Nat → Nat) (at_ : Nat)
    (l : List Whole.Ev) (q : Whole.State) : Prop :=
  ∃ i, DrawsRun H ct counter i l q ∧ i.now ≤ at_

/-- The events that bring the host to rest keep the run. -/
theorem drawsRunBy_drainKeeps {H : Whole.Hosts} {ct : Whole.State → Prop} {counter : BitVec 32 → BitVec 32 → Nat → Nat}
    {cfg : HostConfig} (alive : 0 < cfg.mdl) {P : StackBoundary.Frame → Prop}
    (atomic : ∀ f, P f → ∀ d, Whole.owedDatagram4 ipChoices f = some d → Ipv4Atomic d) (at_ : Nat) :
    IpLayerReassemble.DrainKeeps H cfg ipChoices at_ P (DrawsRunBy H ct counter at_) := by
  rintro l q e q' ⟨i, run, early⟩ now drains step owes
  have quiet := fun f m => atomic f (owes f m)
  cases e with
  | out t f =>
    obtain rfl : t = at_ := drains
    exact ⟨⟨i.counters, max i.left (t + (H.now q).mdl), t⟩,
      run.snoc step (.out (step.now id) (now ▸ alive) early rfl (Nat.le_max_left _ _)
        ((Nat.min_le_left _ _).trans (Nat.le_max_right _ _))), le_rfl⟩
  | outTooBig t f => exact ⟨i, run.snoc step ⟨le_rfl, rfl, .inl ⟨rfl, quiet⟩⟩, early⟩
  | expireReasm4 t k owe => exact ⟨i, run.snoc step ⟨le_rfl, rfl, .inl ⟨rfl, quiet⟩⟩, early⟩
  | expireReasm6 t k owe => exact ⟨i, run.snoc step ⟨le_rfl, rfl, .inl ⟨rfl, quiet⟩⟩, early⟩
  | _ => exact drains.elim

end IpLayerTop
