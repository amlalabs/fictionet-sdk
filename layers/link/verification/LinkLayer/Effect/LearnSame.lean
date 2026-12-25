import LinkLayer.Effect.Learn
import LinkLayer.Effect.PlaceToTeach

/-! # What `Link::learn` reads

Two links with the same ARP table, the same time a pair is kept and the same group addresses learn alike
(`learn_same`), whatever else differs: the MTU, the receive limit, the clock. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- `learn` reads the ARP cache, its usage and hint, how long a pair is kept and which addresses are a
group's: where these are the same it does the same. -/
theorem learn_same {s t s' : Link M A N O N6 R6 D6 Ow OU} {address : U32} {link : Std.Array U8 6#usize}
    {now : U64} {insert : Insert} {announced : Announced} {merged : Bool}
    (rows : t.neighbours = s.neighbours) (used : t.neighbours_used = s.neighbours_used)
    (hint : t.neighbour_hint = s.neighbour_hint) (keep : t.keep_ms = s.keep_ms)
    (group : Link.arp_group4 mem t address = Link.arp_group4 mem s address)
    (ran : Link.learn mem s address link now insert announced = ok (merged, s')) :
    Link.learn mem t address link now insert announced = ok (merged, { t with
      neighbours := s'.neighbours
      neighbours_used := s'.neighbours_used
      neighbour_hint := s'.neighbour_hint }) := by
  have len : Link.neighbours_len mem t = Link.neighbours_len mem s := neighbours_len_same mem rows
  have place : Link.place_of mem t address = Link.place_of mem s address := by
    unfold Link.place_of; rw [rows, used, hint]
  have held : ∀ i, Link.held mem t i now = Link.held mem s i now := fun i => by
    unfold Link.held; rw [rows]
  have preferred {i count home : Usize} (read : preferredPlace mem s now address i count = ok home) :
      preferredPlace mem t now address i count = ok home := by
    unfold preferredPlace at *
    split <;> rename_i index
    · rw [ite_eq_left index] at read
      simpa only [Link.failed4_place, rows] using read
    · simpa only [ite_eq_right index] using read
  have before {i count : Usize} {b : When × Origin} (h : LearnBefore mem s i count b) :
      LearnBefore mem t i count b := by
    cases h with
    | own inside asRef read => exact .own inside (by rw [rows]; exact asRef) read
    | none outside => exact .none outside
  have takes {i count p : Usize} (h : LearnPlace mem s now insert i count p) :
      LearnPlace mem t now insert i count p := by
    cases h with
    | own has => exact .own has
    | peer lacks untaught offered =>
      exact .peer lacks untaught (by rw [place_for_same mem rows]; exact offered)
    | taught lacks yes offered => exact .taught lacks yes (by rw [place_to_teach_same mem rows]; exact offered)
  have remembers {a b x : Link M A N O N6 R6 D6 Ow OU} {i : Usize} (same : b.neighbours = a.neighbours)
      (h : Link.remember_neighbour mem a i = ok x) :
      x.neighbours = a.neighbours ∧ x.neighbours_used = a.neighbours_used ∧
        Link.remember_neighbour mem b i = ok { b with neighbour_hint := x.neighbour_hint } := by
    cases (remember_neighbour_effect mem a x i).mp h with
    | ok asRef read =>
      exact ⟨rfl, rfl, (remember_neighbour_effect mem b _ i).mpr (.ok (by rw [same]; exact asRef) read)⟩
  refine (learn_effect mem t address link now insert announced merged _).mpr ?_
  cases (learn_effect mem s address link now insert announced merged s').mp ran with
  | group isGroup => rw [← rows, ← used, ← hint]; exact .group (group.trans isGroup)
  | refused ordinary count at_ none refuse =>
    rw [← rows, ← used, ← hint]
    exact .refused (group.trans ordinary) (len.trans count) (place.trans at_) ((held _).trans none) refuse
  | full ordinary count at_ none add selected kept noPlace =>
    rw [← rows, ← used, ← hint]
    exact .full (group.trans ordinary) (len.trans count) (place.trans at_) ((held _).trans none) add
      (preferred selected) (before kept) (takes noPlace)
  | locked ordinary count at_ live asMut write lock =>
    dsimp only
    rw [← used, ← hint]
    exact .locked (group.trans ordinary) (len.trans count) (place.trans at_) ((held _).trans live)
      (by rw [rows]; exact asMut) write lock
  | @merged _ _ _ back n put _ ordinary count at_ live asMut write unlocked remember =>
    obtain ⟨sameRows, sameUsed, ran⟩ := remembers (b := { t with
      neighbours := back (put { n with link := link, «until» := learnUntil now t.keep_ms, updated := now }) })
      (by dsimp only; rw [keep]) remember
    rw [sameRows, sameUsed]
    dsimp only
    rw [← used, ← keep]
    exact .merged (group.trans ordinary) (len.trans count) (place.trans at_) ((held _).trans live)
      (by rw [rows]; exact asMut) write unlocked ran
  | @added _ _ _ at1 used1 pair _ rows' back _ ordinary count at_ none add selected kept taken room nextUsed asMut write remember =>
    obtain ⟨sameRows, sameUsed, ran⟩ := remembers (b := { t with
      neighbours := back rows', neighbours_used := grownUsed t.neighbours_used used1 }) (by rfl) remember
    rw [sameRows, sameUsed]
    dsimp only
    rw [← used]
    exact .added (group.trans ordinary) (len.trans count) (place.trans at_) ((held _).trans none) add
      (preferred selected) (before kept) (takes taken) room nextUsed (by rw [rows]; exact asMut)
      (by rw [keep]; exact write) ran

end LinkEffect
