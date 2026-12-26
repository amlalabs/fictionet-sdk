import StackProofs.Top.Glue.PollUdpSentLinkHintFreeBase
import LinkLayer.Effect.Prepare
import StackProofs.Top.Glue.PollTcpSentLinkSending6Fields

/-! `Link.prepare` is completely independent of `neighbour_hint` (the cached ARP
slot hint). Consequently, any successful `Link.send_to` — which mutates only
`neighbour_hint` — unconditionally preserves `linkTakes.LayerInst.prepare = ok (none, ·)`
on every link state without ND-future or empty-owed premises. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkMarkFree (Row Row49 ite_bind ite_congr' ite_bind_congr uncurry_eta bind_congr')
open StackDriven.Prepare (linkTakes)
open StackEffect.Tx (linkMem)
open StackGlue.Poll.LinkHintFree

set_option autoImplicit false

namespace StackGlue.Poll

section LinkPrepareHintFree

variable {M A N O N6 R6 D6 Ow OU : Type}

private def timersLoop0H (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (a : Usize) : Result (Row49 M A N O N6 R6 D6 Ow OU) :=
  discovery.Link.timers_loop0 mem s now a >>= fun r => ok (hintRow49 EHint r)
private def timersLoop1H (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (p : Usize) : Result (Row M A N O N6 R6 D6 Ow OU) :=
  discovery.Link.timers_loop1 mem s now p >>= fun r => ok (hintRow EHint r)
private def timersH (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) : Result (Link M A N O N6 R6 D6 Ow OU) :=
  discovery.Link.timers mem s now >>= fun r => ok (withHint EHint r)
private def pruneOwedH (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) : Result (Link M A N O N6 R6 D6 Ow OU) :=
  discovery.Link.prune_owed mem s now >>= fun r => ok (withHint EHint r)
private def readyNsLoopH (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (x0 : Medium) (x1 : Usize) (x2 : U32) (x3 : Array U8 6#usize) (x4 : A) (x5 : Usize) (x6 : A) (x7 : Usize) (x8 : Usize) (x9 : N) (x10 : Usize) (x12 : U64) (x13 : U64) (x14 : U64) (x15 : O) (x16 : Usize) (x17 : N6) (x18 : R6) (x19 : U64) (x20 : U64) (x21 : U64) (x22 : U8) (x23 : U32) (x24 : U8) (x25 : U8) (x26 : U64) (x27 : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20) (x28 : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20) (x29 : U64) (x30 : U128) (x31 : Usize) (x32 : D6) (x33 : nd.Enabled) (x34 : U64) (x35 : U64) (x36 : When) (x37 : unheld.Unheld) (x38 : Usize) (x39 : Ow) (x40 : Usize) (x41 : Usize) (x42 : OU) (x43 : Usize) (x44 : Usize) (x45 : Usize) (x46 : U64) (x47 : U64) (x48 : U64) (x49 : When) (x50 : When) (x51 : When) (now : U64) (cnt : Usize) (cache : Slice nd.Neighbour6) (place : Usize) : Result Usize :=
  discovery.Link.ready_ns_loop mem x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 EHint x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 now cnt cache place
private def nextArpLoopH (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (x0 : Medium) (x1 : Usize) (x2 : U32) (x3 : Array U8 6#usize) (x4 : A) (x5 : Usize) (x6 : A) (x7 : Usize) (x8 : Usize) (x9 : N) (x10 : Usize) (x12 : U64) (x13 : U64) (x14 : U64) (x15 : nd.Nd M A N O N6 R6 D6 Ow OU) (x16 : Ow) (x17 : Usize) (x18 : Usize) (x19 : OU) (x20 : Usize) (x21 : Usize) (x22 : Usize) (x23 : U64) (x24 : U64) (x25 : U64) (x26 : When) (x27 : When) (x28 : When) (cnt : Usize) (due : U64) (a : Usize) : Result U64 :=
  Link.next_arp_loop mem x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 EHint x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 cnt due a
private def failDueArpLoopH (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (a : Usize) : Result (Link M A N O N6 R6 D6 Ow OU) :=
  Link.fail_due_arp_loop mem s now a >>= fun r => ok (withHint EHint r)

private theorem timersLoop0_hint_meas (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (now : U64) :
    ∀ (n : Nat) (a : Usize) f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28,
      Usize.max - a.val ≤ n →
      discovery.Link.timers_loop0 mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now a =
      (timersLoop0H mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 EHint f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now a >>= fun r => ok (hintRow49 h r)) := by
  intro n; induction n with
  | zero =>
    intro a f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 hm
    conv_lhs => rw [discovery.Link.timers_loop0]
    conv_rhs => rw [timersLoop0H, discovery.Link.timers_loop0]
    have hno : ∀ i : Usize, ¬ (a < i) := fun i hi => by scalar_tac
    hint_free [dadTimer_hint, hno]
  | succ n ih =>
    intro a f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 hm
    conv_lhs => rw [discovery.Link.timers_loop0]
    conv_rhs => rw [timersLoop0H, discovery.Link.timers_loop0]
    by_cases hlt : a.val < Usize.max
    · obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.add_spec (x := a) (y := 1#usize) (by scalar_tac))
      have ih1 : ∀ f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28,
          discovery.Link.timers_loop0 mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now i1 =
          (timersLoop0H mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 EHint f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now i1 >>= fun r => ok (hintRow49 h r)) :=
        fun f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 =>
          ih i1 f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 (by scalar_tac)
      hint_free [dadTimer_hint, hi1, ih1]
    · have hno : ∀ i : Usize, ¬ (a < i) := fun i hi => hlt (by scalar_tac)
      hint_free [dadTimer_hint, hno]

private theorem timersLoop0_hint (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 now a :
    discovery.Link.timers_loop0 mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now a =
    (timersLoop0H mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 EHint f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now a >>= fun r => ok (hintRow49 h r)) :=
  timersLoop0_hint_meas mem now _ a f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 (le_refl _)

private theorem timersLoop1_hint_meas (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (now : U64) :
    ∀ (n : Nat) (p : Usize) f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28,
      Usize.max - p.val ≤ n →
      discovery.Link.timers_loop1 mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now p =
      (timersLoop1H mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 EHint f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now p >>= fun r => ok (hintRow h r)) := by
  intro n; induction n with
  | zero =>
    intro p f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 hm
    conv_lhs => rw [discovery.Link.timers_loop1]
    conv_rhs => rw [timersLoop1H, discovery.Link.timers_loop1]
    have hno : ∀ i : Usize, ¬ (p < i) := fun i hi => by scalar_tac
    hint_free [neighbourTimer_hint, hno]
  | succ n ih =>
    intro p f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 hm
    conv_lhs => rw [discovery.Link.timers_loop1]
    conv_rhs => rw [timersLoop1H, discovery.Link.timers_loop1]
    by_cases hlt : p.val < Usize.max
    · obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.add_spec (x := p) (y := 1#usize) (by scalar_tac))
      have ih1 : ∀ f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28,
          discovery.Link.timers_loop1 mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now i1 =
          (timersLoop1H mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 EHint f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now i1 >>= fun r => ok (hintRow h r)) :=
        fun f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 =>
          ih i1 f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 (by scalar_tac)
      hint_free [neighbourTimer_hint, hi1, ih1]
    · have hno : ∀ i : Usize, ¬ (p < i) := fun i hi => hlt (by scalar_tac)
      hint_free [neighbourTimer_hint, hno]

private theorem timersLoop1_hint (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 now p :
    discovery.Link.timers_loop1 mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now p =
    (timersLoop1H mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 EHint f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now p >>= fun r => ok (hintRow h r)) :=
  timersLoop1_hint_meas mem now _ p f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 (le_refl _)

private theorem routersChanged_restore_hint (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (self : Link M A N O N6 R6 D6 Ow OU) (h : NeighbourHint) (count : U64) :
    discovery.Link.routers_changed mem (withHint h self) count =
    (discovery.Link.routers_changed mem self count >>= fun r => ok (withHint h r)) := by
  have restore : withHint self.neighbour_hint self = self := by cases self; rfl
  conv_rhs => rw [← restore]
  rw [routersChanged_hint mem self h count, routersChanged_hint mem self self.neighbour_hint count]
  simp only [bind_tc_eq, Std.bind_assoc, Std.bind_ok]
  exact bind_congr' (fun _ => rfl)

private theorem timersLoop2_hint (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (now : U64)
    (self : Link M A N O N6 R6 D6 Ow OU) (h : NeighbourHint) (place : Usize) :
    discovery.Link.timers_loop2 mem (withHint h self) now place =
    (discovery.Link.timers_loop2 mem self now place >>= fun row => ok (hintRow h row)) := by
  suffices measured : ∀ (n : Nat) (place : Usize) (self : Link M A N O N6 R6 D6 Ow OU),
      Usize.max - place.val ≤ n →
      discovery.Link.timers_loop2 mem (withHint h self) now place =
      (discovery.Link.timers_loop2 mem self now place >>= fun row => ok (hintRow h row)) from
    measured _ place self (le_refl _)
  intro n; induction n with
  | zero =>
    intro place self bound
    conv_lhs => rw [discovery.Link.timers_loop2]
    conv_rhs => rw [discovery.Link.timers_loop2]
    have hno : ∀ i : Usize, ¬ (place < i) := fun i hi => by scalar_tac
    hint_free [hno]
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
      refine bind_congr' fun _ => bind_congr' fun router => bind_congr' fun expired => ?_
      by_cases remove : ((router.address != 0#u128) && expired) = true
      · simp only [remove, ↓reduceIte, Std.bind_assoc]
        refine bind_congr' (fun ⟨_, _⟩ => ?_)
        simp only [Std.uncurry_apply_pair, Std.bind_assoc]
        refine bind_congr' fun _ => bind_congr' fun nd => ?_
        have changed := routersChanged_restore_hint mem { self with nd } h 1#u64
        rw [show discovery.Link.routers_changed mem { withHint h self with nd } 1#u64 =
          (discovery.Link.routers_changed mem { self with nd } 1#u64 >>= fun r => ok (withHint h r))
          from changed]
        simp only [bind_tc_eq, Std.bind_assoc, Std.bind_ok, step]
        refine bind_congr' fun updated => ih next updated smaller
      · simp only [remove, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, step]
        exact ih next self smaller
    · simp only [inTable, ↓reduceIte, Std.bind_ok]; rfl

private theorem timers_hint (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 now :
    discovery.Link.timers mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now =
    (timersH mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 EHint f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now >>= fun r => ok (withHint h r)) := by
  unfold timersH
  simp only [discovery.Link.timers, timersLoop0_hint, bind_tc_eq, Std.bind_assoc, Std.bind_ok]
  refine bind_congr' (fun t => ?_)
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y21, y22, y23, y24, y25, y26, y27, y28, y29, y30, y31, y32, y33, y34, y35, y36, y37, y38, y39, y40, y41, y42, y43, y44, y45, y46, y47, y48, y49, y50, y51⟩ := t
  simp only [timersLoop1_hint, hintRow49, hintRow, withHint, Std.uncurry_apply_pair, bind_tc_eq, Std.bind_assoc, Std.bind_ok]
  refine bind_congr' (fun t => ?_)
  obtain ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20, z21, z22, z23, z24, z25, z26, z27, z28⟩ := t
  have loop := timersLoop2_hint mem now
    (Link.mk z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 EHint z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z24 z25 z26 z27 z28)
    h 0#usize
  simp only [withHint] at loop
  dsimp only
  rw [loop]
  simp only [hintRow, Std.uncurry_apply_pair, bind_tc_eq, Std.bind_assoc, Std.bind_ok]
  refine bind_congr' (fun row => ?_)
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28⟩ := row
  hint_free [nextDue_hint]

private theorem pruneOwed_hint (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 now :
    discovery.Link.prune_owed mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now =
    (pruneOwedH mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 EHint f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now >>= fun r => ok (withHint h r)) := by
  unfold pruneOwedH; hint_free [timers_hint, expireAnycastOwed_hint, discovery.Link.prune_owed]

private theorem readyNsLoop_hint_meas (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (now : U64) (cnt : Usize) (cache : Slice nd.Neighbour6) :
    ∀ (n : Nat) (place : Usize) x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 h x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51,
      Usize.max - place.val ≤ n →
      discovery.Link.ready_ns_loop mem x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 h x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 now cnt cache place =
      readyNsLoopH mem x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 now cnt cache place := by
  intro n; induction n with
  | zero =>
    intro place x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 h x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 hm
    conv_lhs => rw [discovery.Link.ready_ns_loop]
    conv_rhs => rw [readyNsLoopH, discovery.Link.ready_ns_loop]
    have hno : ¬ (place < cnt) := fun hi => by scalar_tac
    hint_free [nsReady_hint, hno]
  | succ n ih =>
    intro place x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 h x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 hm
    conv_lhs => rw [discovery.Link.ready_ns_loop]
    conv_rhs => rw [readyNsLoopH, discovery.Link.ready_ns_loop]
    by_cases hlt : place.val < Usize.max
    · obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.add_spec (x := place) (y := 1#usize) (by scalar_tac))
      have ih1 : ∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 h x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51,
          discovery.Link.ready_ns_loop mem x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 h x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 now cnt cache i1 =
          readyNsLoopH mem x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 now cnt cache i1 :=
        fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 h x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 =>
          ih i1 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 h x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 (by scalar_tac)
      hint_free [nsReady_hint, hi1, ih1]
    · have hno : ¬ (place < cnt) := fun hi => hlt (by scalar_tac)
      hint_free [nsReady_hint, hno]

private theorem ndReadyLen_hint (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (self : Link M A N O N6 R6 D6 Ow OU) (h : NeighbourHint) (now : U64) :
    discovery.Link.nd_ready_len mem (withHint h self) now =
    discovery.Link.nd_ready_len mem (withHint EHint self) now := by
  have hns : ∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 h x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 cnt cache place,
      discovery.Link.ready_ns_loop mem x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 h x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 now cnt cache place =
      readyNsLoopH mem x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 now cnt cache place :=
    fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 h x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 cnt cache place =>
      readyNsLoop_hint_meas mem now cnt cache _ place x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 h x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 (le_refl _)
  cases self
  hint_free [discovery.Link.nd_ready_len, discovery.Link.ready_dad, discovery.Link.ready_ns,
    discovery.Link.ready_rs, hns]

private theorem nextArpLoop_hint_meas (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (cnt : Usize) :
    ∀ (n : Nat) (a : Usize) x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 h x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 due,
      Usize.max - a.val ≤ n →
      Link.next_arp_loop mem x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 h x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 cnt due a =
      nextArpLoopH mem x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 cnt due a := by
  intro n; induction n with
  | zero =>
    intro a x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 h x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 due hm
    conv_lhs => rw [Link.next_arp_loop]
    conv_rhs => rw [nextArpLoopH, Link.next_arp_loop]
    have hno : ¬ (a < cnt) := fun hi => by scalar_tac
    hint_free [readyAt_hint, hno]
  | succ n ih =>
    intro a x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 h x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 due hm
    conv_lhs => rw [Link.next_arp_loop]
    conv_rhs => rw [nextArpLoopH, Link.next_arp_loop]
    by_cases hlt : a.val < Usize.max
    · obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.add_spec (x := a) (y := 1#usize) (by scalar_tac))
      have ih1 : ∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 h x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 due,
          Link.next_arp_loop mem x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 h x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 cnt due i1 =
          nextArpLoopH mem x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 cnt due i1 :=
        fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 h x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 due =>
          ih i1 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 h x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 due (by scalar_tac)
      hint_free [readyAt_hint, hi1, ih1]
    · have hno : ¬ (a < cnt) := fun hi => hlt (by scalar_tac)
      hint_free [readyAt_hint, hno]

private theorem failDueArpLoop_hint_meas (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (now : U64) :
    ∀ (n : Nat) (a : Usize) f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28,
      Usize.max - a.val ≤ n →
      Link.fail_due_arp_loop mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now a =
      (failDueArpLoopH mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 EHint f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now a >>= fun r => ok (withHint h r)) := by
  intro n; induction n with
  | zero =>
    intro a f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 hm
    conv_lhs => rw [Link.fail_due_arp_loop]
    conv_rhs => rw [failDueArpLoopH, Link.fail_due_arp_loop]
    have hno : ∀ i : Usize, ¬ (a < i) := fun i hi => by scalar_tac
    hint_free [neighboursLen_hint, hno]
  | succ n ih =>
    intro a f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 hm
    conv_lhs => rw [Link.fail_due_arp_loop]
    conv_rhs => rw [failDueArpLoopH, Link.fail_due_arp_loop]
    by_cases hlt : a.val < Usize.max
    · obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.add_spec (x := a) (y := 1#usize) (by scalar_tac))
      have ih1 : ∀ f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28,
          Link.fail_due_arp_loop mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now i1 =
          (failDueArpLoopH mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 EHint f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28) now i1 >>= fun r => ok (withHint h r)) :=
        fun f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 =>
          ih i1 f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 (by scalar_tac)
      hint_free_lite [neighboursLen_hint, upCapacity_hint, queueUp_hint, hi1, ih1]
    · have hno : ∀ i : Usize, ¬ (a < i) := fun i hi => hlt (by scalar_tac)
      hint_free [neighboursLen_hint, hno]

private theorem firstFreeLoop_hint (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (self : Link M A N O N6 R6 D6 Ow OU) (h : NeighbourHint) (now : U64) (cnt a : Usize) :
    Link.first_free_loop mem (withHint h self) now cnt a =
    Link.first_free_loop mem (withHint EHint self) now cnt a := by
  suffices measured : ∀ (n : Nat) (a : Usize), Usize.max - a.val ≤ n →
      Link.first_free_loop mem (withHint h self) now cnt a =
      Link.first_free_loop mem (withHint EHint self) now cnt a from measured _ a (le_refl _)
  have hfree : ∀ i, Link.free mem (withHint h self) i now = Link.free mem (withHint EHint self) i now := by
    intro i; cases self; hint_free [Link.free, Link.held]
  intro n; induction n with
  | zero =>
    intro a hm
    conv_lhs => rw [Link.first_free_loop]
    conv_rhs => rw [Link.first_free_loop]
    have hno : ¬ (a < cnt) := fun hi => by scalar_tac
    simp [hno]
  | succ n ih =>
    intro a hm
    conv_lhs => rw [Link.first_free_loop]
    conv_rhs => rw [Link.first_free_loop]
    by_cases hlt : a < cnt
    · simp only [hlt, ↓reduceIte, hfree]
      refine bind_congr' fun b => ?_
      cases b
      · obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.add_spec (x := a) (y := 1#usize) (by scalar_tac))
        simp only [Bool.false_eq_true, ↓reduceIte, hi1, Std.bind_ok]
        exact ih i1 (by scalar_tac)
      · rfl
    · simp [hlt]

private theorem requestHeader_hint (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (self : Link M A N O N6 R6 D6 Ow OU) (h : NeighbourHint) :
    Link.request_header mem (withHint h self) =
    (Link.request_header mem (withHint EHint self) >>= fun p => ok (hintSnd h p)) := by
  have hfail : ∀ s : Link M A N O N6 R6 D6 Ow OU,
      Link.fail_due_arp mem (withHint h s) s.now =
      (Link.fail_due_arp mem (withHint EHint s) s.now >>= fun r => ok (withHint h r)) := by
    intro s; cases s with
    | mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h0 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 =>
      unfold Link.fail_due_arp withHint
      rw [failDueArpLoop_hint_meas mem f23 _ 0#usize f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 (le_refl _)]
      unfold failDueArpLoopH
      simp only [bind_tc_eq, Std.bind_assoc, Std.bind_ok]
      exact bind_congr' (fun r => by cases r; rfl)
  have hwanted : ∀ (s : Link M A N O N6 R6 D6 Ow OU) (now : U64),
      Link.wanted mem (withHint h s) now = Link.wanted mem s now := by
    intro s now; cases s; unfold Link.wanted Link.neighbours_len withHint; rfl
  have hlen : ∀ s : Link M A N O N6 R6 D6 Ow OU,
      Link.neighbours_len mem (withHint h s) = Link.neighbours_len mem s := by
    intro s; cases s; unfold Link.neighbours_len withHint; rfl
  have hnextArp : ∀ s : Link M A N O N6 R6 D6 Ow OU,
      Link.next_arp mem (withHint h s) = Link.next_arp mem s := by
    intro s; cases s with
    | mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h0 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 =>
      unfold Link.next_arp withHint Link.neighbours_len
      dsimp only
      refine ite_congr' (fun _ => rfl) (fun _ => bind_congr' fun cnt => ?_)
      rw [nextArpLoop_hint_meas mem cnt _ 0#usize f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 core.num.U64.MAX (le_refl _),
        nextArpLoop_hint_meas mem cnt _ 0#usize f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 h0 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 core.num.U64.MAX (le_refl _)]
  have hfreePlace : ∀ (s : Link M A N O N6 R6 D6 Ow OU) (now : U64),
      Link.free_place mem (withHint h s) now = Link.free_place mem s now := by
    intro s now
    unfold Link.free_place Link.first_empty Link.first_free
    rw [hlen]
    have h1 : (withHint h s).neighbours = s.neighbours := rfl
    rw [h1]
    refine bind_congr' fun _ => bind_congr' fun _ => ite_congr' (fun _ => rfl) (fun _ => bind_congr' fun cnt => ?_)
    have hrestore : withHint s.neighbour_hint s = s := by cases s; rfl
    conv_rhs => rw [← hrestore]
    rw [firstFreeLoop_hint mem s h now cnt 0#usize, firstFreeLoop_hint mem s s.neighbour_hint now cnt 0#usize]
  unfold Link.request_header
  have hnow : (withHint h self).now = self.now := rfl
  have hnowE : (withHint EHint self).now = self.now := rfl
  have harp : (withHint h self).arp_due = self.arp_due := rfl
  have harpE : (withHint EHint self).arp_due = self.arp_due := rfl
  rw [hnow, hnowE, harp, harpE]
  simp only [bind_tc_eq, ite_bind]
  refine ite_congr' (fun _ => by simp only [Std.bind_ok, hintSnd, withHint]) (fun _ => ?_)
  rw [hfail self]
  simp only [bind_tc_eq, Std.bind_assoc, Std.bind_ok]
  refine bind_congr' fun s1 => ?_
  rw [hwanted s1 self.now, hlen s1, hnextArp s1, hfreePlace s1 self.now]
  refine bind_congr' fun i => bind_congr' fun i1 => ?_
  simp only [ite_bind]
  refine ite_congr' (fun _ => ?_) (fun _ => by simp only [Std.bind_ok, hintSnd, withHint])
  simp only [Std.bind_assoc]
  refine bind_congr' fun due => bind_congr' fun i2 => bind_congr' fun i3 => ?_
  simp only [ite_bind]
  refine ite_congr' (fun _ => by simp only [Std.bind_ok, hintSnd, withHint])
    (fun _ => by simp only [Std.bind_ok, hintSnd, withHint])

/-- `Link.prepare` is completely independent of `neighbour_hint`: replacing
`neighbour_hint` before calling `prepare` produces the exact same header and
replaces `neighbour_hint` on the resulting link state. -/
theorem link_prepare_withHint {l : StackDriven.LinkState} (h : NeighbourHint) (tick : U64) :
    linkTakes.LayerInst.prepare { l with neighbour_hint := h } tick =
    (linkTakes.LayerInst.prepare l tick >>= fun (hd, l') => ok (hd, { l' with neighbour_hint := h })) := by
  have hadv : Link.advance linkMem (withHint h l) tick =
      (Link.advance linkMem l tick >>= fun r => ok (withHint h r)) := by
    unfold Link.advance; simp only [bind_tc_eq, Std.bind_assoc]
    refine bind_congr' fun now1 => ?_
    simp only [ite_bind]
    refine ite_congr' (fun _ => by simp only [Std.bind_ok, withHint])
      (fun _ => by simp only [Std.bind_ok, withHint])
  have htim : ∀ (t : StackDriven.LinkState) (now : U64),
      discovery.Link.timers linkMem (withHint h t) now =
      (discovery.Link.timers linkMem t now >>= fun r => ok (withHint h r)) := by
    intro t now
    have hrestore : withHint t.neighbour_hint t = t := by cases t; rfl
    have hcanon : ∀ h', discovery.Link.timers linkMem (withHint h' t) now =
        (discovery.Link.timers linkMem (withHint EHint t) now >>= fun r => ok (withHint h' r)) := by
      intro h'; cases t; unfold withHint; rw [timers_hint]; unfold timersH
      simp only [bind_tc_eq, Std.bind_assoc, Std.bind_ok]; exact bind_congr' (fun r => by cases r; rfl)
    rw [hcanon h]; conv_rhs => rw [← hrestore, hcanon t.neighbour_hint]
    simp only [bind_tc_eq, Std.bind_assoc, Std.bind_ok]; exact bind_congr' (fun r => by cases r; rfl)
  have hpr : ∀ (t : StackDriven.LinkState) (now : U64),
      discovery.Link.prune_owed linkMem (withHint h t) now =
      (discovery.Link.prune_owed linkMem t now >>= fun r => ok (withHint h r)) := by
    intro t now
    have hrestore : withHint t.neighbour_hint t = t := by cases t; rfl
    have hcanon : ∀ h', discovery.Link.prune_owed linkMem (withHint h' t) now =
        (discovery.Link.prune_owed linkMem (withHint EHint t) now >>= fun r => ok (withHint h' r)) := by
      intro h'; cases t; unfold withHint; rw [pruneOwed_hint]; unfold pruneOwedH
      simp only [bind_tc_eq, Std.bind_assoc, Std.bind_ok]; exact bind_congr' (fun r => by cases r; rfl)
    rw [hcanon h]; conv_rhs => rw [← hrestore, hcanon t.neighbour_hint]
    simp only [bind_tc_eq, Std.bind_assoc, Std.bind_ok]; exact bind_congr' (fun r => by cases r; rfl)
  have hnd : ∀ (t : StackDriven.LinkState) (now : U64),
      discovery.Link.nd_ready_len linkMem (withHint h t) now =
      discovery.Link.nd_ready_len linkMem t now := by
    intro t now
    have hrestore : withHint t.neighbour_hint t = t := by cases t; rfl
    conv_rhs => rw [← hrestore]
    rw [ndReadyLen_hint linkMem t h now, ndReadyLen_hint linkMem t t.neighbour_hint now]
  have hnext : ∀ t : StackDriven.LinkState,
      discovery.Link.next_due linkMem (withHint h t) =
      discovery.Link.next_due linkMem t := by
    intro t; cases t; unfold withHint; rw [nextDue_hint, nextDue_hint]
  have hdef : ∀ t : StackDriven.LinkState,
      Link.deferred_now linkMem (withHint h t) = Link.deferred_now linkMem t := by
    intro t; unfold Link.deferred_now withHint; rfl
  have hreq : ∀ t : StackDriven.LinkState,
      Link.request_header linkMem (withHint h t) =
      (Link.request_header linkMem t >>= fun p => ok (hintSnd h p)) := by
    intro t
    have hrestore : withHint t.neighbour_hint t = t := by cases t; rfl
    rw [requestHeader_hint linkMem t h]
    conv_rhs => rw [← hrestore, requestHeader_hint linkMem t t.neighbour_hint]
    simp only [bind_tc_eq, Std.bind_assoc, Std.bind_ok]
    exact bind_congr' (fun p => by cases p with | mk hd l' => cases l'; rfl)
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare linkMem (withHint h l) tick =
    (Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare linkMem l tick >>=
      fun p => ok (hintSnd h p))
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
  rw [hadv]
  simp only [bind_tc_eq, Std.bind_assoc, Std.bind_ok]
  refine bind_congr' fun s1 => ?_
  have htimBranch :
      (if (withHint h s1).now >= (withHint h s1).due
        then discovery.Link.timers linkMem (withHint h s1) (withHint h s1).now
        else ok (withHint h s1)) =
      ((if s1.now >= s1.due
        then discovery.Link.timers linkMem s1 s1.now
        else ok s1) >>= fun r => ok (withHint h r)) := by
    simp only [bind_tc_eq, ite_bind]
    refine ite_congr' (fun _ => htim s1 s1.now) (fun _ => by simp only [Std.bind_ok, withHint])
  rw [htimBranch]
  simp only [bind_tc_eq, Std.bind_assoc, Std.bind_ok]
  refine bind_congr' fun s2 => ?_
  have hprBranch :
      (if (withHint h s2).owed_len > 0#usize
        then discovery.Link.prune_owed linkMem (withHint h s2) (withHint h s1).now
        else ok (withHint h s2)) =
      ((if s2.owed_len > 0#usize
        then discovery.Link.prune_owed linkMem s2 s1.now
        else ok s2) >>= fun r => ok (withHint h r)) := by
    simp only [bind_tc_eq, ite_bind]
    refine ite_congr' (fun _ => hpr s2 s1.now) (fun _ => by simp only [Std.bind_ok, withHint])
  rw [hprBranch]
  simp only [bind_tc_eq, Std.bind_assoc, Std.bind_ok]
  refine bind_congr' fun s3 => ?_
  have ho : (withHint h s3).owed_len = s3.owed_len := rfl
  have hn1 : (withHint h s1).now = s1.now := rfl
  have hd3 : (withHint h s3).due = s3.due := rfl
  have ha3 : (withHint h s3).arp_due = s3.arp_due := rfl
  rw [ho, hn1, hd3, ha3]
  simp only [ite_bind]
  refine ite_congr' (fun _ => ?_) (fun _ => ?_)
  · refine ite_congr' (fun _ => ?_) (fun _ => ?_)
    · rw [hnd s3 s1.now]; simp only [Std.bind_assoc]
      refine bind_congr' fun len => ?_
      simp only [ite_bind]
      refine ite_congr' (fun _ => ?_) (fun _ => ?_)
      · rw [hdef s3]; simp only [Std.bind_assoc]
        refine bind_congr' fun b => ?_
        simp only [ite_bind]
        refine ite_congr' (fun _ => by simp only [Std.bind_ok, hintSnd, withHint])
          (fun _ => by simp only [Std.bind_ok, hintSnd, withHint])
      · rw [hnext s3]; simp only [Std.bind_assoc]
        refine bind_congr' fun i => ?_
        simp only [ite_bind]
        refine ite_congr' (fun _ => by simp only [Std.bind_ok, hintSnd, withHint]) (fun _ => ?_)
        rw [show Link.deferred_now linkMem _ = Link.deferred_now linkMem { s3 with due := i } from rfl]
        simp only [Std.bind_assoc]
        refine bind_congr' fun b => ?_
        simp only [ite_bind]
        refine ite_congr' (fun _ => by simp only [Std.bind_ok, hintSnd, withHint])
          (fun _ => hreq { s3 with due := i })
    · refine ite_congr' (fun _ => by simp only [Std.bind_ok, hintSnd, withHint]) (fun _ => ?_)
      rw [hdef s3]; simp only [Std.bind_assoc]
      refine bind_congr' fun b => ?_
      simp only [ite_bind]
      refine ite_congr' (fun _ => by simp only [Std.bind_ok, hintSnd, withHint]) (fun _ => hreq s3)
  · rw [hdef s3]; simp only [Std.bind_assoc]
    refine bind_congr' fun b => ?_
    simp only [ite_bind]
    refine ite_congr' (fun _ => by simp only [Std.bind_ok, hintSnd, withHint])
      (fun _ => by
        have howed : (withHint h s3).owed = s3.owed := rfl
        have hst : (withHint h s3).owed_start = s3.owed_start := rfl
        rw [howed, hst]; simp only [Std.bind_assoc]
        refine bind_congr' fun _ => bind_congr' fun _ => bind_congr' fun _ => ?_
        simp only [Std.bind_ok, hintSnd, withHint])

/-- Any fixed point `prepare l tick = ok (none, l)` is unconditionally preserved
when only `neighbour_hint` changes. -/
theorem link_prepare_ignores_neighbour_hint {l : StackDriven.LinkState}
    {h : NeighbourHint} {tick : U64}
    (hprep : linkTakes.LayerInst.prepare l tick = ok (none, l)) :
    linkTakes.LayerInst.prepare { l with neighbour_hint := h } tick =
      ok (none, { l with neighbour_hint := h }) := by
  rw [link_prepare_withHint h tick, hprep]
  simp only [bind_tc_eq, Std.bind_ok]

/-- Concrete unconditional `linkSendToFixed` hook: any successful `Link.send_to`
preserves a same-tick `Link.prepare = ok (none, ·)` fixed point on every link
state (zero ND-future, empty-owed, or clock-ceiling assumptions). -/
theorem link_send_to_keeps_prepare_none {l l' : StackDriven.LinkState}
    {req : fictionet_interface_packets.Frame U32} {mac : Std.Array U8 6#usize} {tick : U64}
    (hprep : linkTakes.LayerInst.prepare l tick = ok (none, l))
    (hsend : Link.send_to linkMem l req = ok (.Now mac, l')) :
    linkTakes.LayerInst.prepare l' tick = ok (none, l') := by
  have hEq := link_send_to_only_neighbour_hint hsend
  rw [hEq]
  exact link_prepare_ignores_neighbour_hint hprep

end LinkPrepareHintFree

#print axioms link_prepare_withHint
#print axioms link_prepare_ignores_neighbour_hint
#print axioms link_send_to_keeps_prepare_none

end StackGlue.Poll
