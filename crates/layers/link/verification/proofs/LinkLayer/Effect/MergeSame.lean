import LinkLayer.Effect.Merge
import LinkLayer.Effect.PlaceToAdd
import LinkLayer.Effect.PlaceToTeach
import LinkLayer.Lemmas.Arp.NextArp

/-! # What `Link::merge` reads

Two links with the same ARP table and next ARP work, the same time a pair is kept, the same group addresses and the
same addresses learn alike (`merge_same`), whatever else differs: the MTU, the receive limit, the clock. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link LinkLayerState

set_option autoImplicit false

namespace LinkEffect

variable {lm : _root_.Link.Calls.LinkMemory}

private theorem forget_failure_same {s t s₁ : lm.State} {address : U32} (rows : t.neighbours = s.neighbours)
    (count : t.addresses_len = s.addresses_len) (due : t.arp_due = s.arp_due)
    (ran : Link.forget_failure lm.mem s address = ok s₁) :
    Link.forget_failure lm.mem t address = ok { t with neighbours := s₁.neighbours, arp_due := s₁.arp_due } := by
  cases (forget_failure_effect lm.mem s s₁ address).mp ran with
  | ran asMut forgets next =>
    refine (forget_failure_effect lm.mem t _ address).mpr ?_
    dsimp only
    rw [← due]
    exact .ran (by rw [rows]; exact asMut) forgets (by rw [← next]; exact LinkLayerArp.next_arp_same rfl count)

/-- `merge` reads the ARP cache, its usage and hint, how long a pair is kept and a failure held, which addresses are a
group's, the link's own addresses, and when its next ARP work is due: where these are the same it does the
same. -/
theorem merge_same {s t s' : lm.State} {address : U32} {link : Std.Array U8 6#usize}
    {now : U64} {insert : Insert} {heard : Heard} {merged : Bool}
    (rows : t.neighbours = s.neighbours) (used : t.neighbours_used = s.neighbours_used)
    (hint : t.neighbour_hint = s.neighbour_hint) (keep : t.keep_ms = s.keep_ms)
    (hold : t.unreachable_ms = s.unreachable_ms)
    (table : t.addresses = s.addresses) (count : t.addresses_len = s.addresses_len) (due : t.arp_due = s.arp_due)
    (group : Link.arp_group4 lm.mem t address = Link.arp_group4 lm.mem s address)
    (ran : Link.merge lm.mem s address link now insert heard = ok (merged, s')) :
    Link.merge lm.mem t address link now insert heard = ok (merged, { t with
      neighbours := s'.neighbours
      neighbours_used := s'.neighbours_used
      neighbour_hint := s'.neighbour_hint
      arp_due := s'.arp_due }) := by
  have len : Link.neighbours_len lm.mem t = Link.neighbours_len lm.mem s := neighbours_len_same lm.mem rows
  have place : Link.place_of lm.mem t address = Link.place_of lm.mem s address := by
    unfold Link.place_of; rw [rows, used, hint]
  have held : ∀ i, Link.held lm.mem t i now = Link.held lm.mem s i now := fun i => by
    unfold Link.held; rw [rows]
  have before {s t : lm.State} {i count : Usize} {late : Bool} {b : When × Origin} (rows : t.neighbours = s.neighbours)
      (h : MergeBefore lm.mem s i count late b) : MergeBefore lm.mem t i count late b := by
    cases h with
    | own inside asRef read => exact .own inside (by rw [rows]; exact asRef) read
    | none outside => exact .none outside
  have takes {s t : lm.State} {i count p : Usize} (rows : t.neighbours = s.neighbours)
      (table : t.addresses = s.addresses) (len : t.addresses_len = s.addresses_len)
      (h : MergePlace lm.mem s address now insert i count p) :
      MergePlace lm.mem t address now insert i count p := by
    cases h with
    | own has => exact .own has
    | peer lacks untaught offered =>
      exact .peer lacks untaught (by rw [place_to_add_same lm.mem rows table len]; exact offered)
    | taught lacks yes offered => exact .taught lacks yes (by rw [place_to_teach_same lm.mem rows]; exact offered)
  have remembers {a b x : lm.State} {i : Usize} (same : b.neighbours = a.neighbours)
      (h : Link.remember_neighbour lm.mem a i = ok x) :
      x.neighbours = a.neighbours ∧ x.neighbours_used = a.neighbours_used ∧ x.arp_due = a.arp_due ∧
        Link.remember_neighbour lm.mem b i = ok { b with neighbour_hint := x.neighbour_hint } := by
    cases (remember_neighbour_effect lm.mem a x i).mp h with
    | ok asRef read =>
      exact ⟨rfl, rfl, rfl, (remember_neighbour_effect lm.mem b _ i).mpr (.ok (by rw [same]; exact asRef) read)⟩
  have late : answersLate lm.mem t address now insert = answersLate lm.mem s address now insert := by
    cases insert <;> simp only [answersLate, Link.just_failed, Link.failed4, rows, hold]
  refine (merge_effect lm.mem t address link now insert heard merged _).mpr ?_
  cases (merge_effect lm.mem s address link now insert heard merged s').mp ran with
  | group isGroup => rw [← rows, ← used, ← hint, ← due]; exact .group (group.trans isGroup)
  | refused ordinary count at_ none refuse =>
    rw [← rows, ← used, ← hint, ← due]
    exact .refused (group.trans ordinary) (len.trans count) (place.trans at_) ((held _).trans none) refuse
  | full ordinary count' at_ none add answers forget kept noPlace =>
    have frame := ((forget_failure_effect lm.mem s s' address).mp forget).frame
    rw [show s'.neighbours_used = t.neighbours_used by rw [frame, used],
      show s'.neighbour_hint = t.neighbour_hint by rw [frame, hint]]
    exact .full (group.trans ordinary) (len.trans count') (place.trans at_) ((held _).trans none) add (late.trans answers)
      (forget_failure_same rows count due forget) (before (by rfl) kept) (takes (by rfl) (by rw [frame]; exact table) (by rw [frame]; exact count) noPlace)
  | locked ordinary count at_ live asRef look lock =>
    rw [← rows, ← used, ← hint, ← due]
    exact .locked (group.trans ordinary) (len.trans count) (place.trans at_) ((held _).trans live)
      (by rw [rows]; exact asRef) look lock
  | @merged _ _ _ _ back _ n put _ ordinary count at_ live asRef look unlocked asMut write remember =>
    obtain ⟨sameRows, sameUsed, sameDue, ran⟩ := remembers (b := { t with
      neighbours := back (put (heldRow n link (mergeUntil now t.keep_ms) now heard)) })
      (by dsimp only; rw [keep]) remember
    rw [sameRows, sameUsed, sameDue]
    dsimp only
    rw [← used, ← keep, ← due]
    exact .merged (group.trans ordinary) (len.trans count) (place.trans at_) ((held _).trans live)
      (by rw [rows]; exact asRef) look unlocked (by rw [rows]; exact asMut) write ran
  | @added _ _ at1 used1 _ pair _ back n put s₁ _ ordinary count' at_ none add answers forget kept taken room nextUsed asMut write
      remember =>
    have frame := ((forget_failure_effect lm.mem s s₁ address).mp forget).frame
    obtain ⟨sameRows, sameUsed, sameDue, ran⟩ := remembers (b := { t with
      neighbours := back (put (mergedRow n address link (mergeUntil now t.keep_ms) now heard pair.1 pair.2))
      neighbours_used := grownUsed t.neighbours_used used1
      arp_due := s₁.arp_due }) (by dsimp only; rw [keep]) remember
    rw [sameRows, sameUsed, sameDue]
    dsimp only
    rw [show s₁.neighbours_used = t.neighbours_used by rw [frame, used], ← keep]
    exact .added (group.trans ordinary) (len.trans count') (place.trans at_) ((held _).trans none) add (late.trans answers)
      (forget_failure_same rows count due forget) (before (by rfl) kept) (takes (by rfl) (by rw [frame]; exact table) (by rw [frame]; exact count) taken) room nextUsed asMut
      write ran

end LinkEffect
