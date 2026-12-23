import LinkLayer.Effect.SweepOwed

/-! # `discovery.Link.drop_owed_na`: the advertisements owed for one address go -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

open LinkMarkFree (bind_congr' ite_congr')

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- `drop_owed_na` drops a Neighbor Advertisement for `address`. -/
def advertises (address : U128) : Owed → Bool
  | .Nd { header := .NeighborAdvertisement _ _ _ target, .. } => decide (target = address)
  | _ => false

private theorem drop_round (size : Usize) (address : U128) (s : Link M A N O N6 R6 D6 Ow OU) (k : Usize) :
    discovery.Link.drop_owed_na_loop mem s address size k =
      sweepRound mem (fun _ item => ok (advertises address item)) size (fun s k => discovery.Link.drop_owed_na_loop mem s address size k) s k := by
  rw [discovery.Link.drop_owed_na_loop.eq_1]
  refine ite_congr' (fun _ => ?_) (fun _ => rfl)
  refine bind_congr' fun _ => bind_congr' fun _ => bind_congr' fun item => ?_
  cases item with
  | Arp _ => rfl
  | Nd out =>
    obtain ⟨header⟩ := out
    cases header <;> rfl

theorem drop_owed_na_effect (s : Link M A N O N6 R6 D6 Ow OU) (address : U128) (s' : Link M A N O N6 R6 D6 Ow OU) :
    discovery.Link.drop_owed_na mem s address = ok s' ↔
      ∃ ring, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok ring ∧
        SweepOwed mem (fun _ item => ok (advertises address item)) ring.len s 0#usize s' := by
  unfold discovery.Link.drop_owed_na
  constructor
  · intro run
    obtain ⟨ring, read, run⟩ := Library.bind_ok_inv run
    obtain ⟨row, loop, run⟩ := Library.bind_ok_inv run
    obtain rfl := Library.ok_inj run
    exact ⟨ring, read, (sweep_effect (drop_round mem ring.len address) _ _ _).mp loop⟩
  · rintro ⟨ring, read, sweep⟩
    have loop := (sweep_effect (drop_round mem ring.len address) _ _ _).mpr sweep
    simp only [read, Std.bind_ok, loop]
    rfl

theorem drop_owed_na_keeps_parts {s s' : Link M A N O N6 R6 D6 Ow OU} {address : U128}
    (run : discovery.Link.drop_owed_na mem s address = ok s') :
    LinkRecord.Keeps [.owed, .owedStart, .owedLen] s s' := by
  obtain ⟨_, _, sweep⟩ := (drop_owed_na_effect mem s address s').mp run
  exact sweep_keeps_parts sweep

end LinkEffect
