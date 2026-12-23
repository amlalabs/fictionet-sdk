import LinkLayer.Effect.Learn
import LinkLayer.Lemmas.Arp.Place

/-! # `Link.learn` does not read the link's clock

It works at the clock it is given, which can be later than the link's own. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_link
open LinkEffect LinkLayerState

set_option autoImplicit false

namespace LinkLayerArp

private theorem remember_at_clock {link out : ArrayLink} {i : Usize} (clock : U64)
    (ran : Link.remember_neighbour Mem link i = ok out) :
    Link.remember_neighbour Mem { link with now := clock } i = ok { out with now := clock } := by
  unfold Link.remember_neighbour at ran ⊢
  obtain ⟨_, read, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, row, ran⟩ := Library.bind_ok_inv ran
  rw [show ({ link with now := clock } : ArrayLink).neighbours = link.neighbours from rfl, read, Std.bind_ok,
    row, Std.bind_ok]
  cases Library.ok_inj ran
  rfl

/-! The place a new row takes. Follows `LinkLayer/Step/DisabledV6Eth/Mtu.lean`. -/

private theorem first_free_loop_at_clock (clock : U64) (s : ArrayLink) (now : U64) (count : Usize) :
    ∀ (m : Nat) (k : Usize), k.val ≤ count.val → count.val - k.val = m →
      Link.first_free_loop Mem ({ s with now := clock } : ArrayLink) now count k = Link.first_free_loop Mem s now count k := by
  intro m; induction m with
  | zero =>
    intro k hk hm
    have hge : ¬ (k < count) := fun h => by have : k.val < count.val := h; omega
    rw [Link.first_free_loop.eq_1, Link.first_free_loop.eq_1, ite_eq_right hge, ite_eq_right hge]
  | succ m ih =>
    intro k hk hm
    have hklt : k.val < count.val := by omega
    have hlt : k < count := hklt
    rw [Link.first_free_loop.eq_1, Link.first_free_loop.eq_1, ite_eq_left hlt, ite_eq_left hlt]
    have hfree : Link.free Mem ({ s with now := clock } : ArrayLink) k now = Link.free Mem s k now := rfl
    rw [hfree]
    congr 1; funext b
    cases b with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := k) (y := 1#usize) (by have := count.hBounds; scalar_tac))
      simp only [hk1, Std.bind_ok]
      exact ih k1 (by scalar_tac) (by scalar_tac)

private theorem free_place_at_clock (clock : U64) (s : ArrayLink) (now : U64) :
    Link.free_place Mem ({ s with now := clock } : ArrayLink) now = Link.free_place Mem s now := by
  unfold Link.free_place Link.first_empty Link.first_free Link.neighbours_len
  congr 1; funext empty; congr 1; funext i
  split_ifs
  · rfl
  · congr 1; funext count
    exact first_free_loop_at_clock clock s now count count.val 0#usize (Nat.zero_le _) (by simp)

private theorem place_for_at_clock (clock : U64) (s : ArrayLink) (now : U64) (orig : Origin) :
    Link.place_for Mem ({ s with now := clock } : ArrayLink) now orig = Link.place_for Mem s now orig := by
  unfold Link.place_for Link.oldest_of
  rw [free_place_at_clock]
  rfl

/-- `learn` does not read the Link's clock, and keeps it. -/
theorem learn_at_clock {link out : ArrayLink} {address : U32} {mac : Std.Array U8 6#usize} {now : U64}
    {insert : Insert} {announced : Announced} {merged : Bool} (clock : U64)
    (ran : Link.learn Mem link address mac now insert announced = ok (merged, out)) :
    Link.learn Mem { link with now := clock } address mac now insert announced =
      ok (merged, { out with now := clock }) := by
  refine (learn_effect Mem _ address mac now insert announced merged _).mpr ?_
  cases (learn_effect Mem link address mac now insert announced merged out).mp ran with
  | group a => exact .group a
  | merged a b c d e f g h => exact .merged a b c d e f g (remember_at_clock clock h)
  | locked a b c d e f g => exact .locked a b c d e f g
  | refused a b c d e => exact .refused a b c d e
  | @full _ _ before a b c d e kept none_ =>
    refine .full (before := before) a b c d e ?_ ?_
    · cases kept with
      | none past => exact .none past
      | own low asRef read => exact .own low asRef read
    · cases none_ with
      | own has => exact .own has
      | other lacks place => exact .other lacks ((place_for_at_clock clock link now .Peer).trans place)
  | @added _ _ _ _ before _ _ _ _ a b c d e kept taken f g h i j =>
    refine .added (before := before) a b c d e ?_ ?_ f g h i (remember_at_clock clock j)
    · cases kept with
      | none past => exact .none past
      | own low asRef read => exact .own low asRef read
    · cases taken with
      | own has => exact .own has
      | other lacks place => exact .other lacks ((place_for_at_clock clock link now .Peer).trans place)

end LinkLayerArp
