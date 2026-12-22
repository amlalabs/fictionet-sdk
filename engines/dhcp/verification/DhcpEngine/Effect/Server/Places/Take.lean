import FictionetEngineDhcp.Groups.server_places_first_of
import Library
import FictionetEngineDhcp.Groups.server_places_take

/-! # `places::take`, the one place proofs read it

`take places heads pool`: the first fresh address of `pool`, else the first
reused address of `pool`, else `none`.

Form: two outcomes (`fresh` / `reused`). `take_effect` states a run as
`TakeRun` and is the only proof that unfolds `server.places.take`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerPlaces

/-- A run of `places::take`. -/
inductive TakeRun (pl : Slice server.places.Place) (heads pool : Usize) : Option U32 → Prop
  | fresh {head : Usize} {a : U32}
      (head_idx : server.places.fresh_head heads pool = ok head)
      (first : server.places.first_of pl head = ok (some a)) :
      TakeRun pl heads pool (some a)
  | reused {head head1 : Usize} {r : Option U32}
      (head_idx : server.places.fresh_head heads pool = ok head)
      (no_fresh : server.places.first_of pl head = ok none)
      (next_head : head + 1#usize = ok head1)
      (second : server.places.first_of pl head1 = ok r) :
      TakeRun pl heads pool r

theorem TakeRun.det {pl : Slice server.places.Place} {heads pool : Usize} {a b : Option U32}
    (ha : TakeRun pl heads pool a) (hb : TakeRun pl heads pool b) : a = b := by
  match ha, hb with
  | .fresh (head_idx := h1) (first := f1) .., .fresh (head_idx := h2) (first := f2) .. =>
    cases Library.ok_inj (h1.symm.trans h2)
    exact Library.ok_inj (f1.symm.trans f2)
  | .fresh (head_idx := h1) (first := f1) .., .reused (head_idx := h2) (no_fresh := f2) .. =>
    cases Library.ok_inj (h1.symm.trans h2)
    cases Library.ok_inj (f1.symm.trans f2)
  | .reused (head_idx := h1) (no_fresh := f1) .., .fresh (head_idx := h2) (first := f2) .. =>
    cases Library.ok_inj (h1.symm.trans h2)
    cases Library.ok_inj (f1.symm.trans f2)
  | .reused (head_idx := h1) (next_head := n1) (second := s1) ..,
    .reused (head_idx := h2) (next_head := n2) (second := s2) .. =>
    cases Library.ok_inj (h1.symm.trans h2)
    cases Library.ok_inj (n1.symm.trans n2)
    exact Library.ok_inj (s1.symm.trans s2)

/-- The effect lemma of `places::take`. -/
theorem take_effect (pl : Slice server.places.Place) (heads pool : Usize) (r : Option U32) :
    server.places.take pl heads pool = ok r ↔ TakeRun pl heads pool r := by
  unfold server.places.take
  constructor
  · intro h
    obtain ⟨head, hfh, h⟩ := Library.bind_eq_ok.1 h
    obtain ⟨o, hf1, h⟩ := Library.bind_eq_ok.1 h
    cases o with
    | none =>
      obtain ⟨h1, hh1, h⟩ := Library.bind_eq_ok.1 h
      exact .reused hfh hf1 hh1 h
    | some a =>
      cases Library.ok_inj h
      exact .fresh hfh hf1
  · intro hr
    match hr with
    | .fresh (head_idx := hfh) (first := hf1) .. => rw [hfh, bind_ok, hf1, bind_ok]
    | .reused (head_idx := hfh) (no_fresh := hf1) (next_head := hh1) (second := hf2) .. =>
      rw [hfh, bind_ok, hf1, bind_ok, hh1, bind_ok, hf2]

end DhcpServerPlaces
