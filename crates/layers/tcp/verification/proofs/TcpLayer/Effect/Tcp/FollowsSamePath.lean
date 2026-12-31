import CoreProofs.Lemmas.Loop.Admissible
import FictionetLayerTcp.Groups.Tcp_follows_same_path_loop
import TcpLayer.Effect.Tcp.OwedAt
import TcpLayer.Effect.Tcp.SameEnds

/-! # `Tcp::follows_same_path`, the one place proofs read it

Whether one of the owed replies before the `nth` takes its path: its two
addresses and its type of service. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv (OwedRing owedAt pathOf)

set_option autoImplicit false

namespace TcpEffect

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
    mem.coreconvertAsMutSelf_OwedSliceOwedInst} {s : Tcp M Bf Rn Rw Ow}

private theorem loop_spec (ring : OwedRing lw s) {nth : Usize}
    (below : nth.val < s.owed_len.val) (owed : Owed) (n : Nat) :
    ∀ from_ : Usize, nth.val - from_.val = n →
      ∃ found, Tcp.follows_same_path_loop mem s nth owed from_ = ok found ∧
        (found = true ↔ ∃ k, from_.val ≤ k ∧ k < nth.val ∧ ∃ other, owedAt lw s k = some other ∧
          pathOf other = pathOf owed) := by
  induction n with
  | zero =>
    intro from_ past
    refine ⟨false, ?_, by simp only [Bool.false_eq_true, false_iff]; rintro ⟨k, _, _, -⟩; omega⟩
    rw [Tcp.follows_same_path_loop, ite_eq_right (by scalar_tac)]
  | succ n ih =>
    intro from_ left
    have before : from_.val < nth.val := by omega
    obtain ⟨other, read, here⟩ := Tcp.owed_at_spec (nth := from_) ring (by omega)
    obtain ⟨next, plus, nextVal⟩ :=
      Library.ok_of_spec (UScalar.add_spec (x := from_) (y := 1#usize) (by scalar_tac))
    have nextVal : next.val = from_.val + 1 := by simpa using nextVal
    obtain ⟨addresses, compare, is⟩ := same_addresses_spec other.ends.network owed.ends.network
    rw [Tcp.follows_same_path_loop, ite_eq_left (show from_ < nth from before), read, bind_ok, compare, bind_ok]
    have both : (addresses = true ∧ other.tos = owed.tos) ↔ pathOf other = pathOf owed := by
      rw [is]; simp only [pathOf, Prod.mk.injEq]
    simp only [← ite_and, plus, bind_ok]
    by_cases same : pathOf other = pathOf owed
    · exact ⟨true, ite_eq_left (both.mpr same), by simpa using ⟨from_.val, le_rfl, before, other, here, same⟩⟩
    · obtain ⟨found, run, means⟩ := ih next (by omega)
      refine ⟨found, (ite_eq_right (mt both.mp same)).trans run, means.trans ⟨fun ⟨k, _, rest⟩ => ⟨k, by omega, rest⟩, ?_⟩⟩
      rintro ⟨k, le, lt, found, at_, eq⟩
      refine ⟨k, ?_, lt, found, at_, eq⟩
      rcases Nat.eq_or_lt_of_le le with rfl | lt
      · rw [here] at at_
        exact absurd (Option.some.inj at_ ▸ eq) same
      · omega

private theorem loop_same {a b : Tcp M Bf Rn Rw Ow} (queue : b.owed = a.owed)
    (start : b.owed_start = a.owed_start) (nth : Usize) (owed : Owed) :
    ∀ from_ found, Tcp.follows_same_path_loop mem a nth owed from_ = ok found →
      Tcp.follows_same_path_loop mem b nth owed from_ = ok found := by
  apply Tcp.follows_same_path_loop.fixpoint_induct mem a nth owed
    (motive := fun f => ∀ from_ found, f from_ = ok found →
      Tcp.follows_same_path_loop mem b nth owed from_ = ok found)
  · exact Loop.answers_admissible1 _
  · intro f ih from_ found run
    rw [Tcp.follows_same_path_loop, Tcp.owed_at_congr mem queue start]
    dsimp only at run
    split at run
    · rename_i before
      rw [ite_eq_left before]
      obtain ⟨other, read, run⟩ := Library.bind_ok_inv run
      obtain ⟨same, asked, run⟩ := Library.bind_ok_inv run
      rw [read, bind_ok, asked, bind_ok]
      have step {r} (run : (do let next ← from_ + 1#usize; f next) = ok r) :
          (do let next ← from_ + 1#usize; Tcp.follows_same_path_loop mem b nth owed next) = ok r := by
        obtain ⟨next, plus, run⟩ := Library.bind_ok_inv run
        rw [plus, bind_ok]
        exact ih _ _ run
      split at run
      · rename_i yes
        rw [ite_eq_left yes]
        split at run
        · rename_i tos; rw [ite_eq_left tos]; exact run
        · rename_i tos; rw [ite_eq_right tos]; exact step run
      · rename_i no; rw [ite_eq_right no]; exact step run
    · rename_i past; rw [ite_eq_right past]; exact run

/-- It reads the queue's storage and first place alone. -/
theorem Tcp.follows_same_path_same {a b : Tcp M Bf Rn Rw Ow} (queue : b.owed = a.owed)
    (start : b.owed_start = a.owed_start) {nth : Usize} {found : Bool}
    (run : fictionet_layer_tcp.Tcp.follows_same_path mem a nth = ok found) :
    fictionet_layer_tcp.Tcp.follows_same_path mem b nth = ok found := by
  obtain ⟨reply, read, run⟩ := Library.bind_ok_inv run
  rw [fictionet_layer_tcp.Tcp.follows_same_path, Tcp.owed_at_congr mem queue start, read, bind_ok]
  exact loop_same queue start nth reply _ _ run

theorem Tcp.follows_same_path_spec (ring : OwedRing lw s) {nth : Usize}
    (below : nth.val < s.owed_len.val) {reply : Owed} (read : owedAt lw s nth.val = some reply) :
    ∃ found, fictionet_layer_tcp.Tcp.follows_same_path mem s nth = ok found ∧
      (found = true ↔ ∃ k < nth.val, ∃ other, owedAt lw s k = some other ∧
        pathOf other = pathOf reply) := by
  obtain ⟨first, run, here⟩ := Tcp.owed_at_spec ring below
  obtain rfl := Option.some.inj (read.symm.trans here)
  obtain ⟨found, loop, means⟩ := loop_spec ring below reply _ 0#usize rfl
  exact ⟨found, by rw [fictionet_layer_tcp.Tcp.follows_same_path, run, bind_ok, loop],
    by simpa using means⟩

/-- The first reply follows none. -/
theorem Tcp.follows_same_path_first (ring : OwedRing lw s) (some_ : 0 < s.owed_len.val) :
    fictionet_layer_tcp.Tcp.follows_same_path mem s 0#usize = ok false := by
  obtain ⟨_, -, read⟩ := Tcp.owed_at_spec (nth := 0#usize) ring some_
  obtain ⟨found, run, means⟩ := Tcp.follows_same_path_spec (nth := 0#usize) ring some_ read
  cases found with
  | false => exact run
  | true => obtain ⟨_, none_, -⟩ := means.mp rfl; exact absurd none_ (by simp)

end TcpEffect
