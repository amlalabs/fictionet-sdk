import LinkLayer.Effect.SweepOwed

/-! # `discovery.Link.drop_owed_na_to`: the frames owed to one address go -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

open LinkMarkFree (bind_congr' ite_congr')

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- `drop_owed_na_to` drops an ND frame to `destination`, unless that is every node. -/
def sentTo (destination : U128) : Owed → Bool
  | .Arp _ => false
  | .Nd out => decide (out.destination = destination) && (out.destination != nd.ALL_NODES)

private theorem drop_to_round (size : Usize) (destination : U128) (s : Link M A N O N6 R6 D6 Ow OU) (k : Usize) :
    discovery.Link.drop_owed_na_to_loop mem s destination size k =
      sweepRound mem (fun _ item => ok (sentTo destination item)) size (fun s k => discovery.Link.drop_owed_na_to_loop mem s destination size k) s k := by
  rw [discovery.Link.drop_owed_na_to_loop.eq_1]
  refine ite_congr' (fun _ => ?_) (fun _ => rfl)
  refine bind_congr' fun _ => bind_congr' fun _ => bind_congr' fun item => ?_
  cases item <;> rfl

theorem drop_owed_na_to_effect (s : Link M A N O N6 R6 D6 Ow OU) (destination : U128) (s' : Link M A N O N6 R6 D6 Ow OU) :
    discovery.Link.drop_owed_na_to mem s destination = ok s' ↔
      ∃ ring, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok ring ∧
        SweepOwed mem (fun _ item => ok (sentTo destination item)) ring.len s 0#usize s' := by
  unfold discovery.Link.drop_owed_na_to
  constructor
  · intro run
    obtain ⟨ring, read, run⟩ := Library.bind_ok_inv run
    obtain ⟨row, loop, run⟩ := Library.bind_ok_inv run
    obtain rfl := Library.ok_inj run
    exact ⟨ring, read, (sweep_effect (drop_to_round mem ring.len destination) _ _ _).mp loop⟩
  · rintro ⟨ring, read, sweep⟩
    have loop := (sweep_effect (drop_to_round mem ring.len destination) _ _ _).mpr sweep
    simp only [read, Std.bind_ok, loop]
    rfl

theorem drop_owed_na_to_keeps_parts {s s' : Link M A N O N6 R6 D6 Ow OU} {destination : U128}
    (run : discovery.Link.drop_owed_na_to mem s destination = ok s') :
    LinkRecord.Keeps [.owed, .owedStart, .owedLen] s s' := by
  obtain ⟨_, _, sweep⟩ := (drop_owed_na_to_effect mem s destination s').mp run
  exact sweep_keeps_parts sweep

/-- It reads the ring of frames owed alone: a link with the same ones is changed in the same way. -/
theorem drop_owed_na_to_ring (s t : Link M A N O N6 R6 D6 Ow OU) (destination : U128)
    (owed : t.owed = s.owed) (start : t.owed_start = s.owed_start) (len : t.owed_len = s.owed_len) :
    discovery.Link.drop_owed_na_to mem t destination =
      discovery.Link.drop_owed_na_to mem s destination >>= fun r => ok (withRing t r) := by
  have same : t = withRing t s := by cases t; simp only at owed start len; subst owed start len; rfl
  unfold discovery.Link.drop_owed_na_to
  simp only [bind_tc_eq, Std.bind_assoc, owed]
  refine bind_congr' fun ring => ?_
  refine (congrArg (Std.bind · _) ((congrArg (discovery.Link.drop_owed_na_to_loop mem · destination ring.len 0#usize) same).trans
    (sweep_ring (drop_to_round mem ring.len destination) t s (fun _ _ => rfl) _ s 0#usize
      (le_refl _)))).trans ?_
  simp only [bind_tc_eq, Std.bind_assoc, Std.bind_ok]
  refine bind_congr' fun row => ?_
  simp only [LinkMarkFree.uncurry_eta, Std.bind_ok]
  rfl

end LinkEffect

namespace LinkMarkFree

/-- `discovery.Link.drop_owed_na_to` with the deferral mark cleared on what it returns. -/
def dropOwedNaToN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (destination : U128) : Result (Link M A N O N6 R6 D6 Ow OU) :=
  discovery.Link.drop_owed_na_to mem self destination >>= fun r => ok (withMark .Never r)

/-- `discovery.Link.drop_owed_na_to` is mark-free. -/
theorem dropOwedNaTo_mark {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f1 : Usize) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f26 : When) (f27 : When) (d : When) (destination : U128) :
    discovery.Link.drop_owed_na_to mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 d f26 f27) destination = (dropOwedNaToN mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 .Never f26 f27) destination >>= fun r => ok (withMark d r)) := by
  have onMark := fun d => LinkEffect.drop_owed_na_to_ring mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
    resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 .Never f26 f27) (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
    f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 d f26 f27) destination rfl rfl rfl
  unfold dropOwedNaToN
  rw [onMark d, onMark .Never]
  simp only [bind_tc_eq, Std.bind_assoc, Std.bind_ok]
  rfl

end LinkMarkFree
