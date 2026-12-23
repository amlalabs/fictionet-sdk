import LinkLayer.Effect.MarkFree.Base
import LinkLayer.Effect.MarkFree.TimersLoop0
import LinkLayer.Effect.MarkFree.TimersLoop1
import LinkLayer.Effect.MarkFree.NextDue
import LinkLayer.Effect.Discovery.RemoveRouter

/-! # `discovery.Link.timers` reads no deferral mark

See `MarkFree/Base.lean`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkMarkFree

private theorem routers_changed_restore_mark {M A N O N6 R6 D6 Ow OU : Type}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU)
    (d : When) (count : U64) :
    discovery.Link.routers_changed mem (withMark d self) count =
      (discovery.Link.routers_changed mem self count >>= fun r => ok (withMark d r)) := by
  have restore : withMark self.deferred self = self := by cases self; rfl
  conv_rhs => rw [← restore]
  rw [routers_changed_mark mem self d count, routers_changed_mark mem self self.deferred count]
  simp only [bind_tc_eq, Std.bind_assoc, Std.bind_ok]
  exact bind_congr' (fun _ => rfl)

private theorem timersLoop2_mark {M A N O N6 R6 D6 Ow OU : Type}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (now : U64)
    (self : Link M A N O N6 R6 D6 Ow OU) (d : When) (place : Usize) :
    discovery.Link.timers_loop2 mem (withMark d self) now place =
      (discovery.Link.timers_loop2 mem self now place >>=
        fun row => ok (markRow d row)) := by
  suffices measured : ∀ (n : Nat) (place : Usize) (self : Link M A N O N6 R6 D6 Ow OU),
      Usize.max - place.val ≤ n →
      discovery.Link.timers_loop2 mem (withMark d self) now place =
        (discovery.Link.timers_loop2 mem self now place >>=
          fun row => ok (markRow d row)) from measured _ place self (le_refl _)
  intro n
  induction n with
  | zero =>
    intro place self bound
    conv_lhs => rw [discovery.Link.timers_loop2]
    conv_rhs => rw [discovery.Link.timers_loop2]
    have hno : ∀ i : Usize, ¬ (place < i) := fun i hi => by scalar_tac
    mark_free [hno]
  | succ n ih =>
    intro place self bound
    conv_lhs => rw [discovery.Link.timers_loop2]
    conv_rhs => rw [discovery.Link.timers_loop2]
    simp only [bind_tc_eq, Std.bind_assoc]
    refine bind_congr' fun count => ?_
    by_cases inTable : place < count
    · simp only [inTable, ↓reduceIte, Std.bind_assoc]
      have room : place.val < Usize.max := by scalar_tac
      obtain ⟨next, step, nextVal⟩ :=
        Library.ok_of_spec (Usize.add_spec (x := place) (y := 1#usize) (by scalar_tac))
      have smaller : Usize.max - next.val ≤ n := by scalar_tac
      refine bind_congr' fun _ => ?_
      refine bind_congr' fun router => ?_
      refine bind_congr' fun expired => ?_
      by_cases remove : ((router.address != 0#u128) && expired) = true
      · simp only [remove, ↓reduceIte, Std.bind_assoc]
        refine bind_congr' (fun ⟨_, _⟩ => ?_)
        simp only [Std.uncurry_apply_pair, Std.bind_assoc]
        refine bind_congr' fun _ => ?_
        refine bind_congr' fun nd => ?_
        have changed := routers_changed_restore_mark mem {self with nd} d 1#u64
        rw [show discovery.Link.routers_changed mem {withMark d self with nd} 1#u64 =
          (discovery.Link.routers_changed mem {self with nd} 1#u64 >>= fun result =>
            ok (withMark d result)) from changed]
        simp only [bind_tc_eq, Std.bind_assoc, Std.bind_ok, step]
        refine bind_congr' fun updated => ?_
        exact ih next updated smaller
      · simp only [remove, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, step]
        exact ih next self smaller
    · simp only [inTable, ↓reduceIte, Std.bind_ok]
      rfl

/-- `discovery.Link.timers` with the deferral mark cleared on what it returns. -/
def timersN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (now : U64) : Result (Link M A N O N6 R6 D6 Ow OU) :=
  discovery.Link.timers mem self now >>= fun r => ok (withMark .Never r)

/-- `discovery.Link.timers` is mark-free. -/
theorem timers_mark {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f1 : Usize) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f26 : When) (f27 : When) (d : When) (now : U64) :
    discovery.Link.timers mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 d f26 f27) now = (timersN mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 .Never f26 f27) now >>= fun r => ok (withMark d r)) := by
  unfold timersN
  simp only [discovery.Link.timers, timersLoop0_mark, bind_tc_eq, Std.bind_assoc, Std.bind_ok]
  refine bind_congr' (fun t => ?_)
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y21, y22, y23, y24, y25, y26, y27, y28, y29, y30, y31, y32, y33, y34, y35, y36, y37, y38, y39, y40, y41, y42, y43, y44, y45, y46, y47, y48, y49, y50, y51⟩ := t
  simp only [timersLoop1_mark, markRow49, markRow, withMark, Std.uncurry_apply_pair, bind_tc_eq, Std.bind_assoc, Std.bind_ok]
  refine bind_congr' (fun t => ?_)
  obtain ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20, z21, z22, z23, z24, z25, z26, z27, z28⟩ := t
  have loop := timersLoop2_mark mem now
    (Link.mk z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z24 z25 .Never z27 z28)
    d 0#usize
  simp only [withMark] at loop
  dsimp only
  rw [loop]
  simp only [markRow, Std.uncurry_apply_pair, bind_tc_eq, Std.bind_assoc, Std.bind_ok]
  refine bind_congr' (fun row => ?_)
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28⟩ := row
  mark_free [nextDue_mark]

end LinkMarkFree
