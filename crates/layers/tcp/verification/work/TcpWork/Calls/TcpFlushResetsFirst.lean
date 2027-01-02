import FictionetLayerTcpCounted.Tcp_flush_resets_first_loop
import TcpLayer.Lemmas.NoHangs.Fixed.Owe
import TcpWork.Calls.TcpOwedGoFirst
import TcpWork.Loops.TcpFlushResetsFirstLoop

/-! # The work of `Tcp.flush_resets_first`

The row count read, one scan of the `n` rows, the reset of each looked at and moved to the queue, and one scan of the
queue, a ring of `O` places. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

theorem Tcp.flush_resets_first.work (laws : TcpLayerTopInv.TcpStorageLaws mem) (self : Tcp M Bf Rn Rw Ow)
    («at» : Std.Usize) (ends : conn.Ends) (opens : Bool) {n : Std.Usize} {O : Nat}
    (hc : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count self.rows = ok n)
    (hO : ∀ p, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref self.owed = ok p → p.length ≤ O) :
    Bounded (Tcp.flush_resets_first mem self «at» ends opens) (4 + 11 * n.val + 8 * O) := by
  have within : ∀ moved c, (Tcp.flush_resets_first_loop mem self «at» ends n 0#usize).run = ok (moved, c) →
      ∀ places back, mem.coreconvertAsMutSelf_OwedSliceOwedInst.as_mut moved.owed = ok (places, back) →
        places.length ≤ O := by
    intro moved c run places back lent
    have native : _root_.fictionet_layer_tcp.Tcp.flush_resets_first mem self «at» ends false = ok moved := by
      simp only [_root_.fictionet_layer_tcp.Tcp.flush_resets_first, hc, bind_ok,
        (Tcp.flush_resets_first_loop.erase mem self «at» ends n 0#usize _).mpr ⟨_, run⟩, Bool.false_eq_true, ↓reduceIte]
    have kept := (TcpLayerNoHangs.flush_resets_first_kept (scope := .any) laws native (.refl self)).owed
    obtain ⟨view, _, read, borrow, -⟩ := laws.owed moved.owed
    obtain ⟨rfl, -⟩ := Library.ok_pair_inj (borrow.symm.trans lent)
    obtain ⟨before, _, was, -⟩ := laws.owed self.owed
    rw [TcpLayerNoHangs.owedPlaces_of_eq mem read, TcpLayerNoHangs.owedPlaces_of_eq mem was] at kept
    exact kept ▸ hO _ was
  have rounds := Tcp.flush_resets_first_loop_rounds_le mem self «at» ends n 0#usize
  rw [show 2 + Tcp.reset_first.cost + Tcp.flush_row_reset.cost = 11 from rfl] at rounds
  unfold Tcp.flush_resets_first
  bound_done

end fictionet_layer_tcp.Counted
