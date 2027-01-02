import TcpLayer.Effect.Tcp.QueueOwedRing
import TcpLayer.Effect.Tcp.RowWaits
import TcpLayer.Lemmas.Queue.OwedKeeps

/-! # No reply is marked when it is queued

What moves replies to the queue keeps `NoneMarked`: only the opening of a connection marks one. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpEffect (NoneMarked)

set_option autoImplicit false

namespace TcpLayerQueue

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst mem.coreconvertAsMutSelf_OwedSliceOwedInst}
  {E E' : conn.Ends → Prop} {n : Nat} {s : Tcp M Bf Rn Rw Ow}

theorem _root_.TcpEffect.NoneMarked.imp (none_ : NoneMarked lw E n s) (fewer : ∀ ends, E' ends → E ends) : NoneMarked lw E' n s :=
  ⟨none_.ring, fun _ _ late inside at_ its => none_.unmarked late inside at_ (fewer _ its)⟩

theorem noneMarked_owed_only : OwedOnly mem (NoneMarked lw E n) where
  frame := fun a b none_ owed start len _ =>
    ⟨⟨by rw [owed, start]; exact none_.ring.start_lt, by rw [owed, len]; exact none_.ring.len_le⟩, fun _ _ late inside at_ =>
      none_.unmarked late (len ▸ inside) (by unfold TcpLayerTopInv.owedAt at at_ ⊢; rwa [owed, start] at at_)⟩
  owe := fun {a b _ _ _ _ _ _ _} run none_ => by
    have queued {owed r} (unmarked : owed.goes_first = false) (q : TcpEffect.QueueOwedRun mem a owed r) :
        NoneMarked lw E n r.2 := by
      have put := TcpEffect.Tcp.queue_owed_spec none_.ring ((TcpEffect.queue_owed_effect mem _ _ _).mpr q)
      refine ⟨put.ring, fun k item late inside at_ its => ?_⟩
      by_cases early : k < a.owed_len.val
      · exact none_.unmarked late early ((put.places k early).symm.trans at_) its
      · have len := put.len
        cases room : r.1 <;> simp only [room, Bool.toNat_false, Bool.toNat_true] at len
        · omega
        · obtain rfl : k = a.owed_len.val := by omega
          cases (put.last room).symm.trans at_
          exact unmarked
    rcases (TcpEffect.owe_with_ts_effect mem a _ _ _ _ _ _ _ b).mp run with _ | _ | ⟨_, q⟩ | ⟨_, q⟩
    · exact none_
    · exact ⟨⟨none_.ring.start_lt, none_.ring.len_le⟩, none_.unmarked⟩
    all_goals exact queued rfl q

end TcpLayerQueue
