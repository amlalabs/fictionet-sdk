import StackProofs.Top.Glue.PollBareIpArpTableCalls

/-! # The notices and the broadcast list of a bare IP Link, whatever its ARP table -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerTop LinkLayerBareIp

set_option autoImplicit false

open LinkLayerForm

namespace StackGlue.Poll.BareTwins

variable {ahead : Prop} {a b : ArrayLink}

/-- Neither timer pass of a pull does anything on bare IP. -/
private theorem passes {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : BareIpInv (ahead := ahead) c s q) (now : U64) :
    (if (advancedLink s now).now ≥ (advancedLink s now).due then
        discovery.Link.timers Mem (advancedLink s now) (advancedLink s now).now
      else ok (advancedLink s now)) = ok (advancedLink s now) ∧
    (if (advancedLink s now).now ≥ (advancedLink s now).arp_due then
        Link.fail_due_arp Mem (advancedLink s now) (advancedLink s now).now
      else ok (advancedLink s now)) = ok (advancedLink s now) := by
  obtain ⟨_, _, _, ticked⟩ := bare_log_tick inv now
  constructor
  · split
    · exact bare_timers_noop ticked
    · rfl
  · split
    · exact fail_due_arp_idle _ _ fun n member => (ticked.nb_idle n member).1
    · rfl

theorem pull {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State} {a' : ArrayLink} {now : U64} {answer}
    (twins : BareTwins a b) (inv : BareIpInv (ahead := ahead) c a q)
    (ran : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem a now = ok (answer, a')) :
    ∃ b', Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem b now = ok (answer, b') ∧ BareTwins a' b' := by
  have passesA := passes inv now
  have passesB := passes (twins.inv inv) now
  unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull at ran ⊢
  have quiet : (((b.owed_up_len = 0#usize) && (now < b.due)) && (now < b.arp_due)) =
      (((a.owed_up_len = 0#usize) && (now < a.due)) && (now < a.arp_due)) := by rw [twins.table]; rfl
  rw [quiet]
  split at ran <;> rename_i still <;> simp only [still, ↓reduceIte, Bool.false_eq_true]
  · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    exact ⟨b, rfl, twins⟩
  · unfold Link.pull_owed at ran ⊢
    obtain ⟨b1, moved, next⟩ := twins.advance (advance_eq Mem a now)
    rw [advance_eq] at moved
    have moved := Library.ok_inj moved
    rw [advance_eq, Std.bind_ok, passesA.1, Std.bind_ok, passesA.2, Std.bind_ok] at ran
    rw [advance_eq, Std.bind_ok, passesB.1, Std.bind_ok, passesB.2, Std.bind_ok, moved]
    generalize advancedLink a now = s at ran next
    have bare := next.bare
    have again : ∀ {x : ArrayLink}, x.medium = .Ip → x.neighbours = s.neighbours →
        BareTwins x (ArpTable.withTable b1.neighbours b1.neighbours_used b1.neighbour_hint x) := fun medium rows =>
      { bare := medium, same := rfl, idleA := by unfold RowsIdle; rw [rows]; exact next.idleA, idleB := next.idleB }
    rw [next.table]
    generalize b1.neighbours = rows at again
    generalize b1.neighbours_used = used at again
    generalize b1.neighbour_hint = hint at again
    cases s with
    | mk medium =>
      simp only at bare
      subst bare
      simp only [ArpTable.withTable, bne_iff_ne, ne_eq] at ran ⊢
      split at ran <;> rename_i empty
      · rw [ite_eq_left empty]
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
        exact ⟨_, rfl, again rfl rfl⟩
      · rw [ite_eq_right empty]
        obtain ⟨_, ring, ran⟩ := Library.bind_ok_inv ran
        rw [ring, Std.bind_ok]
        obtain ⟨item, read, ran⟩ := Library.bind_ok_inv ran
        rw [read, Std.bind_ok]
        obtain ⟨_, room, ran⟩ := Library.bind_ok_inv ran
        unfold Link.up_capacity at room ⊢
        rw [room, Std.bind_ok]
        obtain ⟨start, following, ran⟩ := Library.bind_ok_inv ran
        rw [following, Std.bind_ok]
        obtain ⟨left, less, ran⟩ := Library.bind_ok_inv ran
        rw [less, Std.bind_ok]
        simp only [Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, ite_self] at ran ⊢
        cases item with
        | Address _ | Parameters _ =>
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
          exact ⟨_, rfl, again rfl rfl⟩
        | Unreachable _ _ | Unreachable4 _ =>
          obtain ⟨_, octets, ran⟩ := Library.bind_ok_inv ran
          obtain ⟨_, packet, ran⟩ := Library.bind_ok_inv ran
          dsimp only
          rw [octets, Std.bind_ok, packet, Std.bind_ok]
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
          exact ⟨_, rfl, again rfl rfl⟩

/-- The broadcast list is taken alike. Rows of a broadcast address go, from either table. -/
theorem set_ipv4_broadcasts {a' : ArrayLink} {addresses : Slice U32} (twins : BareTwins a b)
    (used : b.neighbours_used.val ≤ 8) (ranA : Link.set_ipv4_broadcasts Mem a addresses = ok a') :
    ∃ b', Link.set_ipv4_broadcasts Mem b addresses = ok b' ∧ BareTwins a' b' := by
  obtain ⟨b', ranB⟩ := LinkLayerTop.set_ipv4_broadcasts_returns b addresses used
  refine ⟨b', ranB, ?_⟩
  obtain ⟨wA, runA⟩ := (set_ipv4_broadcasts_effect Mem _ _ _).mp ranA
  obtain ⟨wB, runB⟩ := (set_ipv4_broadcasts_effect Mem _ _ _).mp ranB
  have list : b.ipv4_broadcasts = a.ipv4_broadcasts := by rw [twins.table]; rfl
  have room : b.broadcasts_capacity = a.broadcasts_capacity := by rw [twins.table]; rfl
  have taken := runB.bcastMut
  rw [list, runA.bcastMut, ok.injEq, Prod.mk.injEq] at taken
  have copied := runB.copyRun
  rw [room, ← taken.1, runA.copyRun, ok.injEq, Prod.mk.injEq] at copied
  obtain ⟨idleA, sameA⟩ := broadcasts_rows_idle twins.idleA runA
  obtain ⟨idleB, sameB⟩ := broadcasts_rows_idle twins.idleB runB
  rw [← taken.2, ← copied.1, ← copied.2] at sameB
  refine ⟨?_, ?_, idleA, idleB⟩
  · unfold SameButNeighbours at sameA
    rw [sameA]
    exact twins.bare
  · unfold SameButNeighbours at sameA sameB ⊢
    rw [twins.table] at sameB
    rw [sameA]
    exact sameB

#print axioms pull
#print axioms set_ipv4_broadcasts

end StackGlue.Poll.BareTwins
