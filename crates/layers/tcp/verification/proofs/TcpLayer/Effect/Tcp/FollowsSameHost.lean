import CoreProofs.Lemmas.Loop.Admissible
import FictionetLayerTcp.Groups.Tcp_follows_same_host_loop
import TcpLayer.Effect.Tcp.OwedAt
import TcpLayer.Effect.Tcp.SameRemoteAddress

/-! # `Tcp::follows_same_host`, the one place proofs read it

Whether one of the owed replies before the `nth` goes to its remote address. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv (OwedRing owedAt)
open TcpLayerTop (remoteAddrOf)

set_option autoImplicit false

namespace TcpEffect

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
    mem.coreconvertAsMutSelf_OwedSliceOwedInst} {s : Tcp M Bf Rn Rw Ow}

private theorem loop_spec (ring : OwedRing lw s) {nth : Usize}
    (below : nth.val < s.owed_len.val) (ends : conn.Ends) (n : Nat) :
    ∀ from_ : Usize, nth.val - from_.val = n →
      ∃ found, Tcp.follows_same_host_loop mem s nth ends from_ = ok found ∧
        (found = true ↔ ∃ k, from_.val ≤ k ∧ k < nth.val ∧ ∃ other, owedAt lw s k = some other ∧
          remoteAddrOf other.ends.network = remoteAddrOf ends.network) := by
  induction n with
  | zero =>
    intro from_ past
    refine ⟨false, ?_, by simp only [Bool.false_eq_true, false_iff]; rintro ⟨k, _, _, -⟩; omega⟩
    rw [Tcp.follows_same_host_loop, ite_eq_right (by scalar_tac)]
  | succ n ih =>
    intro from_ left
    have before : from_.val < nth.val := by omega
    obtain ⟨other, read, here⟩ := Tcp.owed_at_spec (nth := from_) ring (by omega)
    obtain ⟨next, plus, nextVal⟩ :=
      Library.ok_of_spec (UScalar.add_spec (x := from_) (y := 1#usize) (by scalar_tac))
    have nextVal : next.val = from_.val + 1 := by simpa using nextVal
    rw [Tcp.follows_same_host_loop, ite_eq_left (show from_ < nth from before), read, bind_ok,
      same_remote_address_eq, bind_ok]
    by_cases same : remoteAddrOf other.ends.network = remoteAddrOf ends.network
    · exact ⟨true, by simp only [same, decide_true, ↓reduceIte],
        by simpa using ⟨from_.val, le_rfl, before, other, here, same⟩⟩
    · obtain ⟨found, run, means⟩ := ih next (by omega)
      refine ⟨found, by simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte, plus,
        bind_ok, run], means.trans ⟨fun ⟨k, _, rest⟩ => ⟨k, by omega, rest⟩, ?_⟩⟩
      rintro ⟨k, le, lt, found, at_, eq⟩
      refine ⟨k, ?_, lt, found, at_, eq⟩
      rcases Nat.eq_or_lt_of_le le with rfl | lt
      · rw [here] at at_
        exact absurd (Option.some.inj at_ ▸ eq) same
      · omega

private theorem loop_same {a b : Tcp M Bf Rn Rw Ow} (owed : b.owed = a.owed)
    (start : b.owed_start = a.owed_start) (nth : Usize) (ends : conn.Ends) :
    ∀ from_ found, Tcp.follows_same_host_loop mem a nth ends from_ = ok found →
      Tcp.follows_same_host_loop mem b nth ends from_ = ok found := by
  apply Tcp.follows_same_host_loop.fixpoint_induct mem a nth ends
    (motive := fun f => ∀ from_ found, f from_ = ok found →
      Tcp.follows_same_host_loop mem b nth ends from_ = ok found)
  · exact Loop.answers_admissible1 _
  · intro f ih from_ found run
    rw [Tcp.follows_same_host_loop, Tcp.owed_at_congr mem owed start]
    dsimp only at run
    split at run
    · rename_i before
      rw [ite_eq_left before]
      obtain ⟨other, read, run⟩ := Library.bind_ok_inv run
      obtain ⟨same, asked, run⟩ := Library.bind_ok_inv run
      rw [read, bind_ok, asked, bind_ok]
      split at run
      · rename_i yes; rw [ite_eq_left yes]; exact run
      · rename_i no
        obtain ⟨next, plus, run⟩ := Library.bind_ok_inv run
        rw [ite_eq_right no, plus, bind_ok]
        exact ih _ _ run
    · rename_i past; rw [ite_eq_right past]; exact run

/-- It reads the queue's storage and first place alone. -/
theorem Tcp.follows_same_host_same {a b : Tcp M Bf Rn Rw Ow} (owed : b.owed = a.owed)
    (start : b.owed_start = a.owed_start) {nth : Usize} {found : Bool}
    (run : fictionet_layer_tcp.Tcp.follows_same_host mem a nth = ok found) :
    fictionet_layer_tcp.Tcp.follows_same_host mem b nth = ok found := by
  obtain ⟨reply, read, run⟩ := Library.bind_ok_inv run
  rw [fictionet_layer_tcp.Tcp.follows_same_host, Tcp.owed_at_congr mem owed start, read, bind_ok]
  exact loop_same owed start nth reply.ends _ _ run

theorem Tcp.follows_same_host_spec (ring : OwedRing lw s) {nth : Usize}
    (below : nth.val < s.owed_len.val) {reply : Owed} (read : owedAt lw s nth.val = some reply) :
    ∃ found, fictionet_layer_tcp.Tcp.follows_same_host mem s nth = ok found ∧
      (found = true ↔ ∃ k < nth.val, ∃ other, owedAt lw s k = some other ∧
        remoteAddrOf other.ends.network = remoteAddrOf reply.ends.network) := by
  obtain ⟨first, run, here⟩ := Tcp.owed_at_spec ring below
  obtain rfl := Option.some.inj (read.symm.trans here)
  obtain ⟨found, loop, means⟩ := loop_spec ring below reply.ends _ 0#usize rfl
  exact ⟨found, by rw [fictionet_layer_tcp.Tcp.follows_same_host, run, bind_ok, loop],
    by simpa using means⟩

/-- The first reply follows none. -/
theorem Tcp.follows_same_host_first (ring : OwedRing lw s) (some_ : 0 < s.owed_len.val) :
    fictionet_layer_tcp.Tcp.follows_same_host mem s 0#usize = ok false := by
  obtain ⟨_, -, read⟩ := Tcp.owed_at_spec (nth := 0#usize) ring some_
  obtain ⟨found, run, means⟩ := Tcp.follows_same_host_spec (nth := 0#usize) ring some_ read
  cases found with
  | false => exact run
  | true => obtain ⟨_, none_, -⟩ := means.mp rfl; exact absurd none_ (by simp)

end TcpEffect
