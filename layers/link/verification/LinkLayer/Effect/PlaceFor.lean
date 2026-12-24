import FictionetLayerLink
import Library
import LinkLayer.Effect.FreePlace
import LinkLayer.Effect.OldestOf

/-! # `Link::place_for`, the one place proofs read it

`place_for` answers the place a new address made by `origin` takes at `now`
(call 6, rfc/link DEVIATIONS.md, Adds a limit): an empty or free one
(`Link::free_place`); else a peer's, the least recently updated first
(`Link::oldest_of … Peer`); and, for a lookup of this host's, one of its own
the same way. A peer's packet never takes this host's place. It answers the
number of places for none.

`place_for_effect` states it; this is the only file that unfolds it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- The effect relation of `Link::place_for`, one constructor per outcome. -/
inductive PlaceForRun (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (origin : Origin) : Usize → Prop
  /-- An empty or free place. -/
  | free {count p : Usize}
      (len : Link.neighbours_len mem s = ok count)
      (free : Link.free_place mem s now = ok p)
      (inside : p < count) :
      PlaceForRun s now origin p
  /-- None free: a peer's, the least recently updated (or none, for a peer). -/
  | peer {count p peer : Usize}
      (len : Link.neighbours_len mem s = ok count)
      (free : Link.free_place mem s now = ok p)
      (full : ¬ p < count)
      (oldest : Link.oldest_of mem s now .Peer = ok peer)
      (taken : peer < count ∨ origin = .Peer) :
      PlaceForRun s now origin peer
  /-- None free and no peer's: one of this host's own, for a lookup of its. -/
  | ours {count p peer own : Usize}
      (len : Link.neighbours_len mem s = ok count)
      (free : Link.free_place mem s now = ok p)
      (full : ¬ p < count)
      (oldest : Link.oldest_of mem s now .Peer = ok peer)
      (noPeer : ¬ peer < count)
      (lookup : origin = .Ours)
      (owned : Link.oldest_of mem s now .Ours = ok own) :
      PlaceForRun s now origin own

theorem place_for_effect (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (origin : Origin) (r : Usize) :
    Link.place_for mem s now origin = ok r ↔ PlaceForRun mem s now origin r := by
  constructor
  · intro h
    unfold Link.place_for at h
    obtain ⟨count, len, h⟩ := Library.bind_ok_inv h
    obtain ⟨p, free, h⟩ := Library.bind_ok_inv h
    by_cases inside : p < count
    · rw [ite_eq_left inside] at h
      cases Result.ok_injective h
      exact .free len free inside
    · rw [ite_eq_right inside] at h
      obtain ⟨peer, oldest, h⟩ := Library.bind_ok_inv h
      cases origin
      all_goals
        simp only [Std.bind_ok] at h
        split at h
        · rename_i c
          cases Result.ok_injective h
          exact .peer len free inside oldest (by revert c; simp)
      · rename_i c
        exact .ours len free inside oldest (by revert c; simp) rfl h
      · rename_i c
        simp at c
  · intro run
    unfold Link.place_for
    cases run with
    | free len free inside => rw [len, Std.bind_ok, free, Std.bind_ok, ite_eq_left inside]
    | peer len free full oldest taken =>
      rw [len, Std.bind_ok, free, Std.bind_ok, ite_eq_right full, oldest, Std.bind_ok]
      cases origin
      all_goals
        simp only [Std.bind_ok]
        split
        · rfl
        · rename_i c
          exfalso
          apply c
          revert taken
          simp
    | ours len free full oldest noPeer lookup owned =>
      subst lookup
      rw [len, Std.bind_ok, free, Std.bind_ok, ite_eq_right full, oldest, Std.bind_ok]
      simp only [Std.bind_ok]
      split
      · rename_i c
        exfalso
        exact noPeer (by revert c; simp)
      · exact owned

/-- It reads the ARP table alone. -/
theorem place_for_same {s t : Link M A N O N6 R6 D6 Ow OU} (rows : t.neighbours = s.neighbours)
    (now : U64) (origin : Origin) : Link.place_for mem t now origin = Link.place_for mem s now origin := by
  unfold Link.place_for
  rw [neighbours_len_same mem rows, free_place_same mem rows, oldest_of_same mem rows, oldest_of_same mem rows]

end LinkEffect
