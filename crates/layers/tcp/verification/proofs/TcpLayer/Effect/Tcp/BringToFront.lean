import FictionetLayerTcp.Groups.bring_to_front_loop
import CoreProofs.Lemmas.Loop.Admissible
import TcpLayer.Effect.SliceUpdate
import TcpLayer.Effect.Tcp.PlaceAfter
import TcpLayer.Inv.TopInv.OwedRing

/-! # `bring_to_front`, the one place proofs read it

Brings one reply of a ring to its first place. Each reply before it moves one
place on. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv (ringAt)

set_option autoImplicit false

namespace TcpEffect

private theorem ring_place_inj {start size i j : Nat} (hi : i < size) (hj : j < size)
    (same : (start + i) % size = (start + j) % size) : i = j := by
  have := Nat.ModEq.add_left_cancel' start (show start + i ≡ start + j [MOD size] from same)
  exact this.eq_of_lt_of_lt hi hj

/-- A swap of two ring places exchanges their replies and keeps the others. -/
private theorem swap_ring {places : Slice Owed} {start i j : Nat} {a b : Usize}
    (hi : i < places.length) (hj : j < places.length)
    (ha : a.val = (start + i) % places.length) (hb : b.val = (start + j) % places.length) :
    ∃ swapped, core.slice.Slice.swap places a b = ok swapped ∧ swapped.length = places.length ∧
      ∀ k < places.length, ringAt swapped start k =
        ringAt places start (if k = i then j else if k = j then i else k) := by
  have some_ : 0 < places.length := by omega
  have aIn : a.val < places.length := ha ▸ Nat.mod_lt _ some_
  have bIn : b.val < places.length := hb ▸ Nat.mod_lt _ some_
  obtain ⟨av, readA, hav⟩ := Library.ok_of_spec (Slice.index_usize_spec places a aIn)
  obtain ⟨bv, readB, hbv⟩ := Library.ok_of_spec (Slice.index_usize_spec places b bIn)
  obtain ⟨one, wroteA, hone⟩ := Library.ok_of_spec (Slice.update_spec places a bv aIn)
  obtain ⟨two, wroteB, htwo⟩ := Library.ok_of_spec
    (Slice.update_spec one b av (by rw [hone, Slice.set_length]; exact bIn))
  have length_ : two.length = places.length := by rw [htwo, hone]; simp
  refine ⟨two, by
      simp only [core.slice.Slice.swap, readA, readB, wroteA, wroteB, bind_tc_ok],
    length_, fun k hk => ?_⟩
  have atA : ∀ m < places.length, (start + m) % places.length = a.val ↔ m = i := fun m hm =>
    ⟨fun e => ring_place_inj hm hi (e.trans ha), fun e => e ▸ ha.symm⟩
  have atB : ∀ m < places.length, (start + m) % places.length = b.val ↔ m = j := fun m hm =>
    ⟨fun e => ring_place_inj hm hj (e.trans hb), fun e => e ▸ hb.symm⟩
  have atK := Nat.mod_lt (start + k) some_
  unfold ringAt
  rw [length_, htwo, hone, Slice.set_val_eq, Slice.set_val_eq, List.getElem?_set, List.getElem?_set]
  simp only [List.length_set, Slice.length] at *
  grind

private theorem bring_loop_spec {start size : Usize} (n : Nat) : ∀ {places : Slice Owed} {left : Usize},
    left.val = n → places.length = size.val →
      start.val < size.val → left.val < size.val →
      ∃ brought, bring_to_front_loop places start size left = ok brought ∧
        brought.length = places.length ∧ ∀ k < places.length, ringAt brought start k =
          ringAt places start (if k = 0 then n else if k ≤ n then k - 1 else k) := by
  induction n with
  | zero =>
    intro places left none_ _ _ _
    refine ⟨places, ?_, rfl, fun k _ => by congr 1; split <;> [assumption; split <;> omega]⟩
    rw [bring_to_front_loop, ite_eq_right (by scalar_tac)]
  | succ n ih =>
    intro places left count whole inside below
    obtain ⟨place, placed, placeVal⟩ := place_after_spec inside (Nat.le_of_lt below)
    obtain ⟨fewer, less, fewerVal⟩ :=
      Library.ok_of_spec (UScalar.sub_spec (x := left) (y := 1#usize) (by scalar_tac))
    have fewer_ : fewer.val = n := by scalar_tac
    obtain ⟨before, placed', beforeVal⟩ :=
      place_after_spec inside (nth := fewer) (by omega)
    obtain ⟨swapped, swap, sameLength, reads⟩ := swap_ring (i := left.val) (j := fewer.val)
      (by omega) (by omega) (whole ▸ placeVal) (whole ▸ beforeVal)
    obtain ⟨brought, run, length_, rest⟩ :=
      ih fewer_ (sameLength.trans whole) inside (by omega)
    refine ⟨brought, ?_, length_.trans sameLength, fun k hk => ?_⟩
    · rw [bring_to_front_loop, ite_eq_left (by scalar_tac), placed, bind_ok, less, bind_ok,
        placed', bind_ok, swap, bind_ok, run]
    · rw [rest k (by omega), reads _ (by split_ifs <;> omega), count, fewer_]
      congr 1
      split_ifs <;> omega

/-- The reply `nth` comes to the first place and those before it move one
place on; the replies after it stay. -/
theorem bring_to_front_spec {places : Slice Owed} {start nth : Usize}
    (inside : start.val < places.length)
    (below : nth.val < places.length) :
    ∃ brought, bring_to_front places start nth = ok brought ∧ brought.length = places.length ∧
      ∀ k < places.length, ringAt brought start k =
        ringAt places start (if k = 0 then nth.val else if k ≤ nth.val then k - 1 else k) := by
  have size : (Slice.len places).val = places.length := Slice.len_val _
  exact bring_loop_spec nth.val rfl size.symm (by rwa [size]) (by rwa [size])

/-- It only moves replies. -/
theorem bring_to_front_length {start nth : Usize} {places brought : Slice Owed}
    (run : bring_to_front places start nth = ok brought) : brought.length = places.length := by
  suffices loop : ∀ size (places : Slice Owed) (left : Usize) brought,
      bring_to_front_loop places start size left = ok brought → brought.length = places.length from
    loop _ _ _ _ run
  intro size
  apply bring_to_front_loop.fixpoint_induct start size
    (motive := fun f => ∀ places left brought, f places left = ok brought →
      brought.length = places.length)
  · exact Loop.answers_admissible2 _
  · intro f ih places left brought run
    dsimp only at run
    split at run
    · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨swapped, swap, run⟩ := Library.bind_ok_inv run
      rw [ih _ _ _ run]
      unfold core.slice.Slice.swap at swap
      obtain ⟨_, -, swap⟩ := Library.bind_ok_inv swap
      obtain ⟨_, -, swap⟩ := Library.bind_ok_inv swap
      obtain ⟨_, first, second⟩ := Library.bind_ok_inv swap
      exact (TcpLayerQueue.update_len second).trans (TcpLayerQueue.update_len first)
    · rw [Library.ok_inj run]

end TcpEffect
