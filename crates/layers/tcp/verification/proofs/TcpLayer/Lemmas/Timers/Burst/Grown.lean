import TcpLayer.Lemmas.Flight.Rehoused
import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt

/-! # `Tcp::grow_sent` leaves the work of the timer loop

A sum over the rows that does not read where the sent packets are is the same after
(`grow_sent_sumRows`), and so is `retryBurst`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect TcpLayerTopInv TcpLayerTopTimersBurst

set_option autoImplicit false

namespace TcpLayerFlight

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s after : Tcp M Bf Rn Rw Ow}
  {chosen : Prepared}

theorem grow_sent_rowsCount (laws : TcpStorageLaws mem) (run : Tcp.grow_sent mem s chosen = ok after) :
    rowsCount mem after.rows = rowsCount mem s.rows := by
  unfold rowsCount
  rw [(grow_sent_grown laws run).count]

theorem grow_sent_rowVal (laws : TcpStorageLaws mem) (run : Tcp.grow_sent mem s chosen = ok after)
    (f : conn.Conn Bf Rn → Nat) (k : Nat)
    (same : ∀ ⦃old row⦄, Rehoused old row → f row = f old := by rintro _ _ ⟨_, _, _, rfl⟩; rfl) :
    rowVal mem after.rows f k = rowVal mem s.rows f k := by
  by_cases moved : ∃ u : Usize, u.val = k ∧ ∃ old row,
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows u = ok (some old) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows u = ok (some row) ∧
      Rehoused old row
  · obtain ⟨u, rfl, old, row, before, now, other⟩ := moved
    rw [rowVal_of_eq mem _ f u row now, rowVal_of_eq mem _ f u old before, same other]
  · exact rowVal_congr_at mem _ _ f k fun u here =>
      (grow_sent_reads laws run u).resolve_right fun there => moved ⟨u, here, there⟩

theorem grow_sent_sumRows (laws : TcpStorageLaws mem) (run : Tcp.grow_sent mem s chosen = ok after)
    (f : conn.Conn Bf Rn → Nat)
    (same : ∀ ⦃old row⦄, Rehoused old row → f row = f old := by rintro _ _ ⟨_, _, _, rfl⟩; rfl) :
    sumRows mem after.rows f = sumRows mem s.rows f := by
  unfold sumRows
  rw [grow_sent_rowsCount laws run]
  exact list_range_sum_congr _ _ _ fun k _ => grow_sent_rowVal laws run f k same

theorem grow_sent_retryBurst (laws : TcpStorageLaws mem) (run : Tcp.grow_sent mem s chosen = ok after) :
    retryBurst mem after = retryBurst mem s := by
  rw [Tcp.grow_sent_rest mem run]
  unfold retryBurst burst L1 L2 L3 L4 mssBudget repairBudget
  dsimp only
  rw [grow_sent_sumRows laws run rowSendProgress, grow_sent_sumRows laws run resetBit,
    grow_sent_sumRows laws run (tickingCount s.clock), grow_sent_sumRows laws run probeAnsBit,
    grow_sent_sumRows laws run rowMssBudget, grow_sent_sumRows laws run fun row => flightRetryWork row.flight]
  rfl

end TcpLayerFlight
