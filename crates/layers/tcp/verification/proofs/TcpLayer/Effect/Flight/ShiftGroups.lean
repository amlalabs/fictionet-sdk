import FictionetLayerTcp.Groups.flight_shift_groups_loop0
import CoreProofs.Lemmas.Loop.For
import CoreProofs.Lemmas.Loop.While
import CoreProofs.Lemmas.Loop.Admissible
import Library

/-! # `flight::shift_groups`, the one place proofs read it

Shifts the tail `[after..len)` of a circular flight slice left when
`count < removed`, right when `count > removed`, or leaves `groups` unchanged
when `count = removed`.

`flight_shift_groups_effect` states a run as `ShiftGroupsRun`. This is the
only file that unfolds `flight.shift_groups`, `flight.shift_groups_loop0`, and
`flight.shift_groups_loop1`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- One left-shift step of `shift_groups_loop0` at index `at_`. -/
inductive ShiftLeftStep (head capacity shift : Usize) :
    Usize → Slice assemble.Run → Slice assemble.Run → Prop
  | mk {at_ src dst_off dst : Usize} {groups groups' : Slice assemble.Run} {r : flight.PacketRun}
      (src_ok : flight.index head capacity at_ = ok src)
      (load_ok : flight.load groups src = ok r)
      (sub_ok : at_ - shift = ok dst_off)
      (dst_ok : flight.index head capacity dst_off = ok dst)
      (store_ok : flight.store groups dst r = ok groups') :
      ShiftLeftStep head capacity shift at_ groups groups'

/-- One right-shift step of `shift_groups_loop1` from `(groups, at_)` to `(groups', at1)`. -/
inductive ShiftRightStep (head capacity after_ shift : Usize) :
    (Slice assemble.Run × Usize) → (Slice assemble.Run × Usize) → Prop
  | mk {at_ at1 src dst_off dst : Usize} {groups groups' : Slice assemble.Run} {r : flight.PacketRun}
      (gt : at_ > after_)
      (dec_ok : at_ - 1#usize = ok at1)
      (src_ok : flight.index head capacity at1 = ok src)
      (load_ok : flight.load groups src = ok r)
      (add_ok : at1 + shift = ok dst_off)
      (dst_ok : flight.index head capacity dst_off = ok dst)
      (store_ok : flight.store groups dst r = ok groups') :
      ShiftRightStep head capacity after_ shift (groups, at_) (groups', at1)

/-- Termination of `shift_groups_loop1` when `¬ at_ > after_`. -/
inductive ShiftRightDone (after_ : Usize) : (Slice assemble.Run × Usize) → Slice assemble.Run → Prop
  | mk {groups : Slice assemble.Run} {at_ : Usize} (le : ¬ at_ > after_) :
      ShiftRightDone after_ (groups, at_) groups

/-- What a run of `flight::shift_groups` answers. -/
inductive ShiftGroupsRun (groups : Slice assemble.Run)
    (head capacity len after_ count removed : Usize) : Slice assemble.Run → Prop
  /-- `count < removed`: shifts `[after_..len)` left by `removed - count`. -/
  | left {shift : Usize} {out : Slice assemble.Run}
      (lt : count < removed)
      (sub_ok : removed - count = ok shift)
      (loop_run : Loop.LoopFold len (ShiftLeftStep head capacity shift) after_ groups out) :
      ShiftGroupsRun groups head capacity len after_ count removed out
  /-- `count > removed`: shifts `[after_..len)` right by `count - removed`. -/
  | right {shift : Usize} {out : Slice assemble.Run}
      (not_lt : ¬ count < removed)
      (gt : count > removed)
      (sub_ok : count - removed = ok shift)
      (loop_run : Loop.LoopWhile (ShiftRightStep head capacity after_ shift)
        (ShiftRightDone after_) (groups, len) out) :
      ShiftGroupsRun groups head capacity len after_ count removed out
  /-- `count = removed`: returns `groups` unchanged. -/
  | same
      (not_lt : ¬ count < removed)
      (not_gt : ¬ count > removed) :
      ShiftGroupsRun groups head capacity len after_ count removed groups

private theorem shift_loop0_iff (head capacity len shift : Usize) :
    ∀ at_ groups out,
      flight.shift_groups_loop0 groups head capacity len shift at_ = ok out ↔
        Loop.LoopFold len (ShiftLeftStep head capacity shift) at_ groups out := by
  apply Loop.loopFold_iff (fun g a => flight.shift_groups_loop0 g head capacity len shift a)
    len (ShiftLeftStep head capacity shift)
  · intro g a out hge
    have hlt : ¬ a < len := hge
    conv_lhs => unfold flight.shift_groups_loop0
    simp only [hlt, ↓reduceIte]
    exact ⟨fun h => (Library.ok_inj h).symm, fun h => by rw [h]⟩
  · intro g a a1 out hlt ha1
    have ha : a < len := hlt
    constructor
    · intro h
      conv_lhs at h => unfold flight.shift_groups_loop0
      simp only [ha, ↓reduceIte] at h
      obtain ⟨src, hsrc, h⟩ := Library.bind_ok_inv h
      obtain ⟨r, hread, h⟩ := Library.bind_ok_inv h
      obtain ⟨doff, hsub, h⟩ := Library.bind_ok_inv h
      obtain ⟨dst, hdst, h⟩ := Library.bind_ok_inv h
      obtain ⟨g1, hupd, h⟩ := Library.bind_ok_inv h
      obtain ⟨a1', ha1', hk⟩ := Library.bind_ok_inv h
      rw [ha1, Result.ok.injEq] at ha1'; subst ha1'
      exact ⟨g1, .mk hsrc hread hsub hdst hupd, hk⟩
    · rintro ⟨g1, hst, hk⟩
      conv_lhs => unfold flight.shift_groups_loop0
      simp only [ha, ↓reduceIte]
      match hst with
      | .mk (src_ok := hsrc) (load_ok := hread) (sub_ok := hsub)
          (dst_ok := hdst) (store_ok := hupd) =>
        simp only [hsrc, bind_ok, hread, hsub, hdst, hupd, ha1, hk]

private theorem shift_loop1_to_run (head capacity after_ shift : Usize) :
    ∀ groups at_ out,
      flight.shift_groups_loop1 groups head capacity after_ shift at_ = ok out →
      Loop.LoopWhile (ShiftRightStep head capacity after_ shift)
        (ShiftRightDone after_) (groups, at_) out := by
  intro groups at_ out h
  have hind : ∀ groups at_ out,
      flight.shift_groups_loop1 groups head capacity after_ shift at_ = ok out →
      Loop.LoopWhile (ShiftRightStep head capacity after_ shift)
        (ShiftRightDone after_) (groups, at_) out := by
    apply flight.shift_groups_loop1.fixpoint_induct
      (motive := fun loop => ∀ groups at_ out, loop groups at_ = ok out →
        Loop.LoopWhile (ShiftRightStep head capacity after_ shift)
          (ShiftRightDone after_) (groups, at_) out)
    · exact Loop.answers_admissible2 _
    · intro loop ih groups at_ out h
      by_cases hgt : at_ > after_
      · simp only [hgt, ↓reduceIte] at h
        obtain ⟨at1, hdec, h⟩ := Library.bind_ok_inv h
        obtain ⟨src, hsrc, h⟩ := Library.bind_ok_inv h
        obtain ⟨r, hread, h⟩ := Library.bind_ok_inv h
        obtain ⟨doff, hadd, h⟩ := Library.bind_ok_inv h
        obtain ⟨dst, hdst, h⟩ := Library.bind_ok_inv h
        obtain ⟨g1, hupd, hrest⟩ := Library.bind_ok_inv h
        exact .step (.mk hgt hdec hsrc hread hadd hdst hupd) (ih g1 at1 out hrest)
      · simp only [hgt, ↓reduceIte] at h
        cases Library.ok_inj h
        exact .done (.mk hgt)
  exact hind groups at_ out h

private theorem shift_loop1_of_run (head capacity after_ shift : Usize)
    {groups : Slice assemble.Run} {at_ : Usize} {out : Slice assemble.Run}
    (run : Loop.LoopWhile (ShiftRightStep head capacity after_ shift)
      (ShiftRightDone after_) (groups, at_) out) :
    flight.shift_groups_loop1 groups head capacity after_ shift at_ = ok out := by
  generalize hp : (groups, at_) = p at run
  induction run generalizing groups at_ with
  | done d =>
    subst hp
    unfold flight.shift_groups_loop1
    match d with
    | .mk (le := hle) => simp only [hle, ↓reduceIte]
  | step st _ ih =>
    subst hp
    unfold flight.shift_groups_loop1
    match st with
    | .mk (gt := hgt) (dec_ok := hdec) (src_ok := hsrc) (load_ok := hread)
        (add_ok := hadd) (dst_ok := hdst) (store_ok := hupd) =>
      simp only [hgt, ↓reduceIte, hdec, bind_ok, hsrc, hread, hadd, hdst, hupd]
      exact ih rfl

/-- The effect lemma of `flight::shift_groups`, the only proof that unfolds it. -/
theorem flight_shift_groups_effect (groups : Slice assemble.Run)
    (head capacity len after_ count removed : Usize) (out : Slice assemble.Run) :
    flight.shift_groups groups head capacity len after_ count removed = ok out ↔
      ShiftGroupsRun groups head capacity len after_ count removed out := by
  constructor
  · intro h
    unfold flight.shift_groups at h
    by_cases hlt : count < removed
    · simp only [hlt, ↓reduceIte] at h
      obtain ⟨sh, hsub, hloop⟩ := Library.bind_ok_inv h
      exact .left hlt hsub ((shift_loop0_iff head capacity len sh after_ groups out).mp hloop)
    · simp only [hlt, ↓reduceIte] at h
      by_cases hgt : count > removed
      · simp only [hgt, ↓reduceIte] at h
        obtain ⟨sh, hsub, hloop⟩ := Library.bind_ok_inv h
        exact .right hlt hgt hsub (shift_loop1_to_run head capacity after_ sh groups len out hloop)
      · simp only [hgt, ↓reduceIte] at h
        cases Library.ok_inj h
        exact .same hlt hgt
  · intro run
    unfold flight.shift_groups
    match run with
    | .left (lt := hlt) (sub_ok := hsub) (loop_run := hloop) =>
      simp only [hlt, ↓reduceIte, hsub, bind_ok]
      exact (shift_loop0_iff head capacity len _ after_ groups out).mpr hloop
    | .right (not_lt := hlt) (gt := hgt) (sub_ok := hsub) (loop_run := hloop) =>
      simp only [hlt, ↓reduceIte, hgt, hsub, bind_ok]
      exact shift_loop1_of_run head capacity after_ _ hloop
    | .same (not_lt := hlt) (not_gt := hgt) =>
      simp only [hlt, hgt, ↓reduceIte]

end TcpEffect
