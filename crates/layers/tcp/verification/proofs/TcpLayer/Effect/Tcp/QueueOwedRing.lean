import TcpLayer.Effect.SliceUpdate
import TcpLayer.Effect.Tcp.QueueOwed
import TcpLayer.Inv.TopInv.OwedRing
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult

/-! # `Tcp::queue_owed` puts a reply behind the others

The replies owed keep their places. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv (OwedRing owedAt ringAt ring_place_inj)

set_option autoImplicit false

namespace TcpEffect

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- `next` owes what `s` owes, each reply in its place, and `owed` behind them if there was `room`. -/
structure OwedQueued (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
    mem.coreconvertAsMutSelf_OwedSliceOwedInst) (s next : Tcp M Bf Rn Rw Ow) (owed : Owed) (room : Bool) : Prop where
  ring : OwedRing lw next
  size : (lw.view next.owed).length = (lw.view s.owed).length
  len : next.owed_len.val = s.owed_len.val + room.toNat
  places : ∀ nth < s.owed_len.val, owedAt lw next nth = owedAt lw s nth
  last : room = true → owedAt lw next s.owed_len.val = some owed

/-- It puts the reply behind the others. -/
theorem Tcp.queue_owed_spec {lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
    mem.coreconvertAsMutSelf_OwedSliceOwedInst} {s next : Tcp M Bf Rn Rw Ow} {owed : Owed} {room : Bool}
    (ring : OwedRing lw s) (run : fictionet_layer_tcp.Tcp.queue_owed mem s owed = ok (room, next)) :
    OwedQueued lw s next owed room := by
  obtain ⟨start_lt, len_le⟩ := ring
  obtain ⟨back, lent, wrote⟩ := lw.as_mut s.owed
  cases (queue_owed_effect mem s owed _).mp run with
  | full asMut _ =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (lent.symm.trans asMut)
    have stored := wrote _ rfl
    exact {
      ring := ⟨by rwa [stored], by rwa [stored]⟩, size := by rw [stored], len := rfl
      places := fun _ _ => by unfold owedAt; rw [stored], last := nofun }
  | @queued _ written _ tail slot len asMut below sum wrap write grow =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (lent.symm.trans asMut)
    have stored := wrote written (TcpLayerQueue.update_len write)
    have room : s.owed_len.val < (lw.view s.owed).length := by simpa [Slice.len] using below
    have tailVal : tail.val = s.owed_start.val + s.owed_len.val := by
      have := TcpLayerArrive.add_ok _ _ _ sum; scalar_tac
    have longer : len.val = s.owed_len.val + 1 := by have := TcpLayerArrive.add_ok _ _ _ grow; scalar_tac
    have slotVal : slot.val = (s.owed_start.val + s.owed_len.val) % (lw.view s.owed).length := by
      rw [← tailVal]
      unfold wrapAt at wrap
      split at wrap
      · have := TcpLayerArrive.sub_ok _ _ _ wrap
        rw [Nat.mod_eq_sub_mod (by scalar_tac), Nat.mod_eq_of_lt] <;> scalar_tac
      · obtain rfl := Library.ok_inj wrap
        exact (Nat.mod_eq_of_lt (by scalar_tac)).symm
    have inside : slot.val < (lw.view s.owed).length := slotVal ▸ Nat.mod_lt _ (Nat.zero_lt_of_lt room)
    obtain ⟨_, again, rfl⟩ := Library.ok_of_spec (Slice.update_spec _ slot owed inside)
    obtain rfl := Library.ok_inj (again.symm.trans write)
    have size : (Slice.set (lw.view s.owed) slot owed).length = (lw.view s.owed).length := Slice.set_length ..
    have reads (nth : Nat) : ringAt (Slice.set (lw.view s.owed) slot owed) s.owed_start.val nth =
        if (s.owed_start.val + s.owed_len.val) % (lw.view s.owed).length =
          (s.owed_start.val + nth) % (lw.view s.owed).length then some owed else owedAt lw s nth := by
      rw [ringAt, size, Slice.set_val_eq, List.getElem?_set, slotVal,
        ite_eq_left (show _ < (lw.view s.owed).val.length from Nat.mod_lt _ (Nat.zero_lt_of_lt room))]
      rfl
    refine {
      ring := ⟨by rwa [stored, size], by rw [stored, size, longer]; exact room⟩
      size := by rw [stored, size], len := longer
      places := fun nth lt => ?_, last := fun _ => ?_ }
    · rw [owedAt, stored, reads, ite_eq_right fun same => ?_]
      exact absurd (ring_place_inj room (lt.trans room) same) (Nat.ne_of_gt lt)
    · rw [owedAt, stored, reads, ite_eq_left rfl]

end TcpEffect
