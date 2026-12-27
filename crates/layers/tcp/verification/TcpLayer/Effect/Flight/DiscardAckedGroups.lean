import FictionetLayerTcp.Groups.flight_PacketRun_unpack
import CoreProofs.Lemmas.Loop.While
import CoreProofs.Lemmas.Loop.Admissible
import Library
import TcpLayer.Effect.Flight.ClearGroups
import FictionetLayerTcp.Groups.flight_Flight_discard_acked_groups_loop

/-! # `Flight::discard_acked_groups`, the one place proofs read it

Drops acknowledged groups at or below `una`: clears all groups when
`tail.end ≤ una`, otherwise advances `head` and decrements `len` while
`len > 1` and the head group ends at or below `una`.

`flight_discard_acked_groups_effect` states a run as `DiscardAckedGroupsRun`
using `Loop.LoopWhile`. This is the only file that unfolds
`flight.Flight.discard_acked_groups` and `flight.Flight.discard_acked_groups_loop`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- One step of `discard_acked_groups_loop` advancing `(head, len)`. -/
inductive DiscardAckedStep (capacity : Usize) (una : U64) (groups : Slice assemble.Run) :
    (Usize × Usize) → (Usize × Usize) → Prop
  | pop {head len head1 len1 : Usize} {slot : assemble.Run} {pr : flight.PacketRun}
      (gt_one : len > 1#usize)
      (read_ok : Slice.index_usize groups head = ok slot)
      (unpack_ok : flight.PacketRun.unpack slot = ok pr)
      (acked : pr.end ≤ una)
      (next_head_ok : flight.index head capacity 1#usize = ok head1)
      (next_len_ok : len - 1#usize = ok len1) :
      DiscardAckedStep capacity una groups (head, len) (head1, len1)

/-- Termination of `discard_acked_groups_loop`. -/
inductive DiscardAckedDone (una : U64) (groups : Slice assemble.Run) :
    (Usize × Usize) → (Usize × Usize) → Prop
  /-- At most one group left (`¬ len > 1`). -/
  | le_one {head len : Usize} (le_one : ¬ len > 1#usize) :
      DiscardAckedDone una groups (head, len) (head, len)
  /-- Head group extends past `una`. -/
  | unacked {head len : Usize} {slot : assemble.Run} {pr : flight.PacketRun}
      (gt_one : len > 1#usize)
      (read_ok : Slice.index_usize groups head = ok slot)
      (unpack_ok : flight.PacketRun.unpack slot = ok pr)
      (unacked : ¬ pr.end ≤ una) :
      DiscardAckedDone una groups (head, len) (head, len)

/-- What a run of `Flight::discard_acked_groups` answers. -/
inductive DiscardAckedGroupsRun {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (self : flight.Flight E) (una : U64) : flight.Flight E → Prop
  /-- `tail.end ≤ una`: clears all groups. -/
  | clear {out : flight.Flight E}
      (tail_acked : self.tail.end ≤ una)
      (clear_ok : flight.Flight.clear_groups self = ok out) :
      DiscardAckedGroupsRun eR self una out
  /-- `¬ tail.end ≤ una` and no arena: returns `self` unchanged. -/
  | no_arena
      (tail_live : ¬ self.tail.end ≤ una)
      (is_none : self.arena = none) :
      DiscardAckedGroupsRun eR self una self
  /-- `¬ tail.end ≤ una` with arena: pops acked head groups via loop. -/
  | trim {arena : E} {groups : Slice assemble.Run} {head' len' : Usize}
      (tail_live : ¬ self.tail.end ≤ una)
      (is_some : self.arena = some arena)
      (as_ref_ok : eR.as_ref arena = ok groups)
      (loop_run : Loop.LoopWhile (DiscardAckedStep self.capacity una groups)
        (DiscardAckedDone una groups) (self.head, self.len) (head', len')) :
      DiscardAckedGroupsRun eR self una { self with head := head', len := len' }

private theorem discard_loop_to_run (capacity : Usize) (una : U64) (groups : Slice assemble.Run) :
    ∀ head len out,
      flight.Flight.discard_acked_groups_loop capacity head len una groups = ok out →
      Loop.LoopWhile (DiscardAckedStep capacity una groups) (DiscardAckedDone una groups)
        (head, len) out := by
  intro head len out h
  have hind : ∀ head len out,
      flight.Flight.discard_acked_groups_loop capacity head len una groups = ok out →
      Loop.LoopWhile (DiscardAckedStep capacity una groups) (DiscardAckedDone una groups)
        (head, len) out := by
    apply flight.Flight.discard_acked_groups_loop.fixpoint_induct
      (motive := fun loop => ∀ head len out, loop head len = ok out →
        Loop.LoopWhile (DiscardAckedStep capacity una groups) (DiscardAckedDone una groups)
          (head, len) out)
    · exact Loop.answers_admissible2 _
    · intro loop ih head len out h
      by_cases hgt : len > 1#usize
      · simp only [hgt, ↓reduceIte] at h
        obtain ⟨slot, hread, h⟩ := Library.bind_ok_inv h
        obtain ⟨pr, hunpack, h⟩ := Library.bind_ok_inv h
        by_cases hack : pr.end ≤ una
        · simp only [hack, ↓reduceIte] at h
          obtain ⟨h1, hidx, h⟩ := Library.bind_ok_inv h
          obtain ⟨l1, hsub, hrest⟩ := Library.bind_ok_inv h
          exact .step (.pop hgt hread hunpack hack hidx hsub) (ih h1 l1 out hrest)
        · simp only [hack, ↓reduceIte] at h
          cases Library.ok_inj h
          exact .done (.unacked hgt hread hunpack hack)
      · simp only [hgt, ↓reduceIte] at h
        cases Library.ok_inj h
        exact .done (.le_one hgt)
  exact hind head len out h

private theorem discard_loop_of_run (capacity : Usize) (una : U64) (groups : Slice assemble.Run)
    {head len : Usize} {out : Usize × Usize}
    (run : Loop.LoopWhile (DiscardAckedStep capacity una groups) (DiscardAckedDone una groups)
      (head, len) out) :
    flight.Flight.discard_acked_groups_loop capacity head len una groups = ok out := by
  generalize hp : (head, len) = p at run
  induction run generalizing head len with
  | done d =>
    subst hp
    unfold flight.Flight.discard_acked_groups_loop
    match d with
    | .le_one (le_one := hle) => simp only [hle, ↓reduceIte]
    | .unacked (gt_one := hgt) (read_ok := hread) (unpack_ok := hunpack) (unacked := hun) =>
      simp only [hgt, ↓reduceIte, hread, bind_ok, hunpack, hun]
  | step st _ ih =>
    subst hp
    unfold flight.Flight.discard_acked_groups_loop
    match st with
    | .pop (gt_one := hgt) (read_ok := hread) (unpack_ok := hunpack) (acked := hack)
        (next_head_ok := hidx) (next_len_ok := hsub) =>
      simp only [hgt, ↓reduceIte, hread, bind_ok, hunpack, hack, hidx, hsub]
      exact ih rfl

/-- The effect lemma of `Flight::discard_acked_groups`, the only proof that unfolds it. -/
theorem flight_discard_acked_groups_effect {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (una : U64) (out : flight.Flight E) :
    flight.Flight.discard_acked_groups eR eM self una = ok out ↔
      DiscardAckedGroupsRun eR self una out := by
  constructor
  · intro h
    unfold flight.Flight.discard_acked_groups at h
    by_cases htail : self.tail.end ≤ una
    · simp only [htail, ↓reduceIte] at h
      exact .clear htail h
    · simp only [htail, ↓reduceIte] at h
      cases ha : self.arena with
      | none =>
        simp only [ha] at h
        cases Library.ok_inj h
        exact .no_arena htail ha
      | some arena =>
        simp only [ha] at h
        obtain ⟨groups, href, h⟩ := Library.bind_ok_inv h
        obtain ⟨⟨h', l'⟩, hloop, h⟩ := Library.bind_ok_inv h
        cases Library.ok_inj h
        simpa [ha] using DiscardAckedGroupsRun.trim htail ha href
          (discard_loop_to_run self.capacity una groups self.head self.len _ hloop)
  · intro run
    unfold flight.Flight.discard_acked_groups
    match run with
    | .clear (tail_acked := htail) (clear_ok := hcl) =>
      simp only [htail, ↓reduceIte]
      exact hcl
    | .no_arena (tail_live := htail) (is_none := ha) =>
      simp only [htail, ↓reduceIte, ha]
    | .trim (tail_live := htail) (is_some := ha) (as_ref_ok := href) (loop_run := hloop) =>
      simp only [htail, ↓reduceIte, ha, href, bind_ok,
        discard_loop_of_run self.capacity una _ hloop, uncurry_apply_pair]

/-- Discarding acknowledged payload retains the separately stored FIN length. -/
theorem flight_discard_acked_groups_fin_length {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {before after : flight.Flight E} {una : U64}
    (run : flight.Flight.discard_acked_groups eR eM before una = ok after) :
    after.fin_packet_len = before.fin_packet_len := by
  cases (flight_discard_acked_groups_effect eR eM before una after).mp run with
  | clear _ cleared =>
    rw [flight_clear_groups_eq] at cleared
    obtain rfl := Library.ok_inj cleared
    rfl
  | no_arena => rfl
  | trim => rfl

end TcpEffect
