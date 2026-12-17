import LinkLayer.Effect.SetIpv4Broadcasts
import LinkLayer.Lemmas.Arp.Cache
import LinkLayer.Lemmas.ResCap.Helpers
import Library

/-! # A table with no open lookup, and the new broadcast list

On bare IP the ARP table can hold what the user taught, and no row of it is an open lookup. The new list
clears the rows of its addresses, so that stays so, and no ARP request is due. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_link
open LinkEffect LinkLayerState

set_option autoImplicit false

namespace StackGlue.Poll

/-- `b` is `a` but for the ARP table, its used count and its hint. -/
def SameButNeighbours (a b : ArrayLink) : Prop :=
  b = { a with
    neighbours := b.neighbours
    neighbours_used := b.neighbours_used
    neighbour_hint := b.neighbour_hint }

/-- No row is an open lookup, wanted or asked for. -/
def RowsIdle (link : ArrayLink) : Prop :=
  ∀ n ∈ link.neighbours.val, n.kept ≠ .Unresolved ∧ n.want = .No ∧ n.asked = .Never

/-- With no open lookup, no ARP request is ever due. -/
theorem next_arp_idle {s : ArrayLink} (idle : RowsIdle s) : Link.next_arp Mem s = ok core.num.U64.MAX := by
  obtain ⟨res, read, none_, some_⟩ := LinkLayerArp.next_arp_spec s
  have most : res.val = U64.max := by
    by_cases zero : s.addresses_len.val = 0
    · exact none_ zero
    · rcases (some_ (by omega)).2 with most | ⟨n, member, open_, -, -⟩
      · exact most
      · exact absurd open_ (idle n member).1
  rw [read, show res = core.num.U64.MAX from UScalar.eq_of_val_eq (most.trans u64_max_val.symm)]

private theorem cleared {s final : ArrayLink} {at_ : Usize} (run : SetIpv4BroadcastsLoopRun Mem s at_ final)
    (idle : RowsIdle s) : RowsIdle final ∧ SameButNeighbours s final := by
  induction run with
  | done => exact ⟨idle, rfl⟩
  | @clear cur mid final _ _ rows rowsMut updated back _ _ _ _ _ forget asMut write _ _ ih =>
    rw [forget_neighbour_hint_eq, ok.injEq] at forget
    subst forget
    rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    have put := (LinkLayerResCap.slice_update_ok_bounds _ _ _ _ write).2
    obtain ⟨idle, same⟩ := ih fun n member => by
      have member : n ∈ (arrayMutBack (forgottenHintLink cur _).neighbours updated).val := member
      rw [put] at member
      rcases List.mem_or_eq_of_mem_set member with old | rfl
      · exact idle n old
      · simp [NO_NEIGHBOUR]
    refine ⟨idle, ?_⟩
    unfold SameButNeighbours at same ⊢
    exact same
  | keep _ _ _ _ _ _ ih => exact ih idle

private theorem trimmed {s s' : ArrayLink} (run : Link.trim_neighbours Mem s = ok s') :
    s'.neighbours = s.neighbours ∧ SameButNeighbours s s' := by
  unfold Link.trim_neighbours at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  rw [← Library.ok_inj run]
  exact ⟨rfl, rfl⟩

/-- What the call leaves: the list it copied, no ARP request due, and a table with no open lookup. -/
theorem broadcasts_rows_idle {s s' : ArrayLink} {addresses : Slice U32} (idle : RowsIdle s)
    {w : SetIpv4BroadcastsWitness} (run : SetIpv4BroadcastsRun Mem s addresses s' w) :
    RowsIdle s' ∧ SameButNeighbours { s with
      ipv4_broadcasts := w.placesBack w.places1, broadcasts_len := w.broadcastsLen, arp_due := core.num.U64.MAX } s' := by
  obtain ⟨idleLoop, loop⟩ := cleared run.loopRun idle
  obtain ⟨rows, trim⟩ := trimmed run.trimCall
  have idleTrim : RowsIdle w.afterTrim := by unfold RowsIdle; rw [rows]; exact idleLoop
  have due : w.arpDue = core.num.U64.MAX := Library.ok_inj (run.nextArpCall.symm.trans (next_arp_idle idleTrim))
  have out := run.outEq
  rw [due] at out
  refine ⟨by rw [out]; exact idleTrim, ?_⟩
  unfold SameButNeighbours at loop trim ⊢
  rw [loop] at trim
  rw [out]
  conv_lhs => rw [trim]

end StackGlue.Poll
