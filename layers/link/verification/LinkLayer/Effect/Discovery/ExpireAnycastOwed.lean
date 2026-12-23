import LinkLayer.Effect.DeferredBefore
import LinkLayer.Effect.SweepOwed

/-! # `discovery.Link.expire_anycast_owed`: the anycast advertisements that waited too long go -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

open LinkMarkFree (bind_congr' ite_congr')

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- `expire_anycast_owed` drops a frame whose anycast delay is over, unless frames were deferred just before `now`. -/
def anycastOver (now : U64) (s : Link M A N O N6 R6 D6 Ow OU) : Owed → Result Bool
  | .Arp _ => ok false
  | .Nd out => match out.anycast_at with
    | .Never => ok false
    | .At t => do
      let wait ← nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64
      let over ← elapsed now t wait
      if over then do
        let held ← Link.deferred_before mem s now
        ok (¬ held)
      else ok false

private theorem expire_round (size : Usize) (now : U64) (s : Link M A N O N6 R6 D6 Ow OU) (k : Usize) :
    discovery.Link.expire_anycast_owed_loop mem s now size k =
      sweepRound mem (anycastOver mem now) size (fun s k => discovery.Link.expire_anycast_owed_loop mem s now size k) s k := by
  rw [discovery.Link.expire_anycast_owed_loop.eq_1]
  refine ite_congr' (fun _ => ?_) (fun _ => rfl)
  refine bind_congr' fun _ => bind_congr' fun _ => bind_congr' fun item => ?_
  cases item <;> rfl

theorem expire_anycast_owed_effect (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (s' : Link M A N O N6 R6 D6 Ow OU) :
    discovery.Link.expire_anycast_owed mem s now = ok s' ↔
      ∃ ring, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok ring ∧
        SweepOwed mem (anycastOver mem now) ring.len s 0#usize s' := by
  unfold discovery.Link.expire_anycast_owed
  constructor
  · intro run
    obtain ⟨ring, read, run⟩ := Library.bind_ok_inv run
    obtain ⟨row, loop, run⟩ := Library.bind_ok_inv run
    obtain rfl := Library.ok_inj run
    exact ⟨ring, read, (sweep_effect (expire_round mem ring.len now) _ _ _).mp loop⟩
  · rintro ⟨ring, read, sweep⟩
    have loop := (sweep_effect (expire_round mem ring.len now) _ _ _).mpr sweep
    simp only [read, Std.bind_ok, loop]
    rfl

theorem expire_anycast_owed_keeps_parts {s s' : Link M A N O N6 R6 D6 Ow OU} {now : U64}
    (run : discovery.Link.expire_anycast_owed mem s now = ok s') :
    LinkRecord.Keeps [.owed, .owedStart, .owedLen] s s' := by
  obtain ⟨_, _, sweep⟩ := (expire_anycast_owed_effect mem s now s').mp run
  exact sweep_keeps_parts sweep

/-- It reads the ring of frames owed and the last two deferrals alone: a link with the same ones is changed in the same way. -/
theorem expire_anycast_owed_ring (s t : Link M A N O N6 R6 D6 Ow OU) (now : U64)
    (owed : t.owed = s.owed) (start : t.owed_start = s.owed_start) (len : t.owed_len = s.owed_len)
    (last : t.last_deferral = s.last_deferral) (prior : t.prior_deferral = s.prior_deferral) :
    discovery.Link.expire_anycast_owed mem t now =
      discovery.Link.expire_anycast_owed mem s now >>= fun r => ok (withRing t r) := by
  have same : t = withRing t s := by cases t; simp only at owed start len; subst owed start len; rfl
  unfold discovery.Link.expire_anycast_owed
  simp only [bind_tc_eq, Std.bind_assoc, owed]
  refine bind_congr' fun ring => ?_
  refine (congrArg (Std.bind · _) ((congrArg (discovery.Link.expire_anycast_owed_loop mem · now ring.len 0#usize) same).trans
    (sweep_ring (expire_round mem ring.len now) t s (fun r item => by
      cases item with
      | Arp _ => rfl
      | Nd out => simp only [anycastOver, deferred_before_eq, deferredBefore, last, prior]) _ s 0#usize
      (le_refl _)))).trans ?_
  simp only [bind_tc_eq, Std.bind_assoc, Std.bind_ok]
  refine bind_congr' fun row => ?_
  simp only [LinkMarkFree.uncurry_eta, Std.bind_ok]
  rfl

end LinkEffect

namespace LinkMarkFree

/-- `discovery.Link.expire_anycast_owed` with the deferral mark cleared on what it returns. -/
def expireAnycastOwedN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (now : U64) : Result (Link M A N O N6 R6 D6 Ow OU) :=
  discovery.Link.expire_anycast_owed mem self now >>= fun r => ok (withMark .Never r)

/-- `discovery.Link.expire_anycast_owed` is mark-free. -/
theorem expireAnycastOwed_mark {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f1 : Usize) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f26 : When) (f27 : When) (d : When) (now : U64) :
    discovery.Link.expire_anycast_owed mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 d f26 f27) now = (expireAnycastOwedN mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 .Never f26 f27) now >>= fun r => ok (withMark d r)) := by
  have onMark := fun d => LinkEffect.expire_anycast_owed_ring mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
    resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 .Never f26 f27) (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
    f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 d f26 f27) now rfl rfl rfl rfl rfl
  unfold expireAnycastOwedN
  rw [onMark d, onMark .Never]
  simp only [bind_tc_eq, Std.bind_assoc, Std.bind_ok]
  rfl

end LinkMarkFree
