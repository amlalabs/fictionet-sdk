import FictionetLayerTcp.Groups.Tcp_take_owed
import TcpLayer.Effect.Tcp.After
import TcpLayer.Effect.Tcp.BringToFront

/-! # `Tcp::take_owed`, the one place proofs read it

The control reply `chosen_owed` names, taken off the queue.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv (OwedRing owedAt ringAt)

set_option autoImplicit false

namespace TcpEffect

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- Taking a reply writes only the queue. -/
theorem Tcp.take_owed_shape {s s' : Tcp M Bf Rn Rw Ow} {reply : Owed}
    (run : fictionet_layer_tcp.Tcp.take_owed mem s = ok (reply, s')) :
    ∃ owed start len, s.owed_len - 1#usize = ok len ∧
      s' = { s with owed := owed, owed_start := start, owed_len := len } := by
  unfold fictionet_layer_tcp.Tcp.take_owed at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨len, less, run⟩ := Library.bind_ok_inv run
  exact ⟨_, _, len, less, (Library.ok_pair_inj run).2.symm⟩

/-- It neither reads nor writes the rows. -/
theorem Tcp.take_owed_rows {s s' : Tcp M Bf Rn Rw Ow} {reply : Owed} (table : Rw)
    (run : fictionet_layer_tcp.Tcp.take_owed mem s = ok (reply, s')) :
    fictionet_layer_tcp.Tcp.take_owed mem { s with rows := table } =
      ok (reply, { s' with rows := table }) := by
  unfold fictionet_layer_tcp.Tcp.take_owed at run ⊢
  obtain ⟨_, chosen, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, lent, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, bring, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, read, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, next, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, less, run⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  have same : fictionet_layer_tcp.Tcp.chosen_owed mem { s with rows := table } = ok _ := chosen
  simp only [same, lent, bring, read, next, less, bind_ok, uncurry_apply_pair]

/-- The queue's storage keeps its places. -/
theorem Tcp.take_owed_places {s s' : Tcp M Bf Rn Rw Ow} {reply : Owed}
    (run : fictionet_layer_tcp.Tcp.take_owed mem s = ok (reply, s')) :
    ∃ places back brought,
      mem.coreconvertAsMutSelf_OwedSliceOwedInst.as_mut s.owed = ok (places, back) ∧
      brought.length = places.length ∧ s'.owed = back brought := by
  unfold fictionet_layer_tcp.Tcp.take_owed at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, lent, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, bring, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
  exact ⟨_, _, _, lent, bring_to_front_length bring, rfl⟩

/-- `after` stays in the ring. -/
private theorem after_spec {place size : Usize} (inside : place.val < size.val) :
    ∃ next, after place size = ok next ∧ next.val = (place.val + 1) % size.val := by
  obtain ⟨sum, added, sumVal⟩ :=
    Library.ok_of_spec (UScalar.add_spec (x := place) (y := 1#usize) (by scalar_tac))
  have sumVal : sum.val = place.val + 1 := by simpa using sumVal
  rw [after_eq, added, bind_ok]
  split
  · rename_i below
    exact ⟨sum, rfl, by rw [sumVal, Nat.mod_eq_of_lt (by scalar_tac)]⟩
  · rename_i past
    have : place.val + 1 = size.val := by scalar_tac
    exact ⟨0#usize, rfl, by rw [this, Nat.mod_self]; rfl⟩

/-- The queue `owed`, `start`, `len` is that of `s` without the chosen reply; the
others keep their order. -/
structure OwedTaken (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
    mem.coreconvertAsMutSelf_OwedSliceOwedInst) (s : Tcp M Bf Rn Rw Ow) (owed : Ow)
    (start len : Usize) : Prop where
  size : (lw.view owed).length = (lw.view s.owed).length
  start_lt : start.val < (lw.view owed).length
  fewer : len.val + 1 = s.owed_len.val
  others : ∀ k < len.val, ringAt (lw.view owed) start.val k =
    owedAt lw s (if k < (chosenOwed s).val then k else k + 1)

/-- It takes the chosen reply. -/
theorem Tcp.take_owed_spec {lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
    mem.coreconvertAsMutSelf_OwedSliceOwedInst} {s : Tcp M Bf Rn Rw Ow} (ring : OwedRing lw s)
    (below : (chosenOwed s).val < s.owed_len.val) {reply : Owed}
    (chosen : owedAt lw s (chosenOwed s).val = some reply) :
    ∃ owed start len,
      fictionet_layer_tcp.Tcp.take_owed mem s =
        ok (reply, { s with owed := owed, owed_start := start, owed_len := len }) ∧
      OwedTaken lw s owed start len := by
  obtain ⟨back, lent, wrote⟩ := lw.as_mut s.owed
  obtain ⟨brought, bring, sameLength, reads⟩ := bring_to_front_spec ring.start_lt
    (Nat.lt_of_lt_of_le below ring.len_le)
  obtain ⟨front, read, frontVal⟩ := Library.ok_of_spec
    (Slice.index_usize_spec brought s.owed_start (ring.start_lt.trans_eq sameLength.symm))
  obtain ⟨start, next, startVal⟩ := after_spec (place := s.owed_start)
    (size := Slice.len (lw.view s.owed)) (by rw [Slice.len_val]; exact ring.start_lt)
  rw [Slice.len_val] at startVal
  obtain ⟨len, less, lenVal, -⟩ :=
    Library.ok_of_spec (UScalar.sub_spec (x := s.owed_len) (y := 1#usize) (by scalar_tac))
  have fewer : len.val + 1 = s.owed_len.val := by have : (1#usize).val = 1 := rfl; omega
  have stored : lw.view (back brought) = brought := wrote brought sameLength
  have some_ := Nat.zero_lt_of_lt ring.start_lt
  obtain rfl : reply = front := by
    have first := reads 0 some_
    rw [ite_eq_left rfl, ringAt, sameLength, Nat.add_zero, Nat.mod_eq_of_lt ring.start_lt,
      List.getElem?_eq_getElem (ring.start_lt.trans_eq sameLength.symm), ← frontVal] at first
    exact Option.some.inj (chosen.symm.trans first.symm)
  refine ⟨back brought, start, len, ?_, by rw [stored, sameLength],
    by rw [stored, sameLength, startVal]; exact Nat.mod_lt _ some_, fewer, fun k lt => ?_⟩
  · unfold fictionet_layer_tcp.Tcp.take_owed
    simp only [Tcp.chosen_owed_eq, lent, bring, read, next, less, bind_ok, uncurry_apply_pair]
  · have len_le := ring.len_le
    have shifted : ringAt brought start.val k = ringAt brought s.owed_start.val (k + 1) := by
      rw [ringAt, ringAt, sameLength, startVal, Nat.mod_add_mod, Nat.add_right_comm, Nat.add_assoc]
    rw [stored, shifted, reads (k + 1) (by omega), owedAt]
    congr 1

/-- The queue it leaves lies in its storage. -/
theorem OwedTaken.ring {lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
    mem.coreconvertAsMutSelf_OwedSliceOwedInst} {s : Tcp M Bf Rn Rw Ow} {owed : Ow}
    {start len : Usize} (taken : OwedTaken lw s owed start len) (ring : OwedRing lw s) :
    OwedRing lw { s with owed := owed, owed_start := start, owed_len := len } :=
  ⟨taken.start_lt, by have := taken.size; have := taken.fewer; have := ring.len_le; dsimp only; omega⟩

end TcpEffect
