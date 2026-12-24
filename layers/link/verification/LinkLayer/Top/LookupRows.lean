import LinkLayer.Lemmas.Arp.Cache
import LinkLayer.Lemmas.Arp.Words
import LinkLayer.Effect.FailDueArp
import LinkLayer.Effect.ForgetNeighbourHint
import LinkLayer.Effect.Resolve4

/-! # What a lookup leaves of the ARP table, and what the end of the failed ones leaves, for the stack

RFC 1122 section 2.3.2.1, verbatim: "The recommended maximum rate is 1 per second per destination." So a
lookup takes a place of another address only when that place is free, or a second after its last request
(`LinkLearn.Spaced`), and a lookup of the same address keeps the time of its last request. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkEffect LinkLayerArp LinkLayerState LinkLearn

set_option autoImplicit false

namespace LinkLayerTop

variable {s s_ : ArrayLink} {t : U64}

/-- A lookup writes one row at most, and that row then waits for its answer. It keeps the time of the last
request there, or the row it replaces was free or its last request a second old. Beside the table only the time
of the next ARP work moves. -/
theorem resolve4_table {address : U32} (ran : Link.resolve4 Mem s t address = ok s_) :
    s_ = { s with
      neighbours := s_.neighbours, neighbours_used := s_.neighbours_used
      neighbour_hint := s_.neighbour_hint, arp_due := s_.arp_due } ∧
    (rows s_ = rows s ∨ ∃ i n new, (rows s)[i]? = some n ∧ rows s_ = (rows s).set i new ∧ Waiting new ∧
      (new.asked = n.asked ∨ Free n t ∨ Spaced n t)) := by
  cases (resolve4_effect Mem s t address s_).mp ran with
  | group _ | failed _ _ | unaddressed _ _ _ | held _ _ _ _ _ _ _ => exact ⟨rfl, .inl rfl⟩
  | full _ _ _ _ _ _ _ _ _ ask =>
    obtain ⟨_, asked⟩ := ask_at_spec _ _
    obtain rfl := Library.ok_inj (asked.run.symm.trans ask)
    rw [asked.frame]
    exact ⟨rfl, .inl rfl⟩
  | @taken _ at_ p _ _ _ _ len _ spot tail =>
    obtain rfl := Library.ok_inj (len.symm.trans (neighbours_len_eq s))
    cases tail with
    | noCredit _ _ _ _ => exact ⟨rfl, .inl rfl⟩
    | @write _ _ before n _ put _ _ _ _ asRef read _ _ forget asMut write _ ask =>
      rw [mem_nb_ref, ok.injEq] at asRef
      subst asRef
      rw [forget_neighbour_hint_eq, ok.injEq] at forget
      subst forget
      change Mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut s.neighbours = _ at asMut
      rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
      obtain ⟨rfl, rfl⟩ := asMut
      obtain ⟨_, here, written⟩ := LinkLayerResCap.slice_index_mut_ok_bounds s.neighbours p n put write
      obtain rfl : before = n :=
        Option.some.inj ((LinkLayerResCap.slice_index_ok_bounds s.neighbours p before read).2.symm.trans here)
      obtain ⟨_, asked⟩ := ask_at_spec _ _
      obtain rfl := Library.ok_inj (asked.run.symm.trans ask)
      rw [asked.frame]
      refine ⟨rfl, .inr ⟨p.val, before, _, here, written _, waiting_iff.mp (lookupRow_pending ..), ?_⟩⟩
      change (roundRow _ (startRow _ _ _ _)).asked = _ ∨ _
      rw [roundRow_asked]
      cases spot with
      | own has _ => exact .inl (by rw [startRow, ite_eq_right has])
      | fresh _ offered _ =>
        obtain ⟨_, place⟩ := place_for_spec s t .Ours
        obtain rfl := Library.ok_inj (place.run.symm.trans offered)
        obtain ⟨m, there, gives⟩ := place.found (by have := (List.getElem?_eq_some_iff.mp here).1; rwa [nb_len_8] at this)
        obtain rfl := Option.some.inj (here.symm.trans there)
        rcases gives with free | gives | ⟨_, gives⟩
        · exact .inr (.inl (free_iff.mp free))
        all_goals exact .inr (.inr (spaced_iff.mp (givesWay_true gives).spaced))

private theorem forall₂_set {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (all : List.Forall₂ R xs ys) :
    ∀ {i : Nat} {y z : β}, ys[i]? = some y → (∀ x, R x y → R x z) → List.Forall₂ R xs (ys.set i z) := by
  induction all with
  | nil => intro _ _ _ here; cases here
  | cons first _ ih =>
    intro i y z here step
    cases i with
    | zero => cases here; exact .cons (step _ first) ‹_›
    | succ i => exact .cons first (ih here step)

/-- Ending the lookups that got no answer: every row stays as it was, but for some that waited and whose last
request is a second old. Those are failed now and keep that time. Beside the table only the notices owed up
move. -/
theorem fail_due_arp_table (ran : Link.fail_due_arp Mem s t = ok s_) :
    s_ = { s with neighbours := s_.neighbours, owed_up := s_.owed_up, owed_up_len := s_.owed_up_len } ∧
    List.Forall₂ (fun n new => new = n ∨ Waiting n ∧ Spaced n t ∧
      new = { n with kept := .Empty, want := .No, «until» := new.until }) (rows s) (rows s_) := by
  refine fail_due_arp_preserves (P := fun a =>
    a = { s with neighbours := a.neighbours, owed_up := a.owed_up, owed_up_len := a.owed_up_len } ∧
      List.Forall₂ _ (rows s) (rows a)) (fun {a b _ _ _ _} sofar queued => ?_)
    (fun {a at_ n put _ late} sofar here waits write => ?_) ⟨rfl, List.forall₂_same.mpr fun _ _ => .inl rfl⟩ ran
  · rw [queue_up_frame Mem queued]
    exact ⟨by rw [sofar.1], sofar.2⟩
  · refine ⟨by rw [sofar.1], ?_⟩
    unfold rows
    rw [(LinkLayerResCap.slice_index_mut_ok_bounds a.neighbours at_ n put write).2.2]
    refine forall₂_set sofar.2 here fun old related => .inr ?_
    rcases related with rfl | ⟨_, _, ended⟩
    · exact ⟨waiting_iff.mp waits, spaced_iff.mp late, rfl⟩
    · rw [ended] at waits
      cases waits

/-- With 32 notices owed up no lookup is ended: there is no room to tell of it. -/
theorem fail_due_arp_full (full : 32 ≤ s.owed_up_len.val) : Link.fail_due_arp Mem s t = ok s :=
  fail_due_arp_stalled s t (.inl full)

#print axioms resolve4_table
#print axioms fail_due_arp_table
#print axioms fail_due_arp_full

end LinkLayerTop
