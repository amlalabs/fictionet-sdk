import TcpWork.Calls.TcpTakeGeneralLookedParts
import TcpWork.Calls.SettleTakenSyn
import TcpWork.Hosts.HeldSteps

/-! # The work of `Tcp.take_general_looked`'s row step

`rowTail`: the row the segment is for read from the table the TIME-WAIT
hand-off left, the row step on it (`K`, the row satisfying `P` since every
row of that table does), the taken SYN settled (`settle_taken_syn`), the reset's TOS and
timestamp read, the row written back and the reply owed. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false
set_option linter.unusedTactic false

namespace fictionet_layer_tcp.Counted

/-- The work of `rowTail` past the row step's `K`. -/
noncomputable abbrev Tcp.take_general_looked.rowTailWork (K : Nat) : Nat :=
  K + 1 + settle_taken_syn.cost + conn.Conn.tx_tos.cost + conn.Conn.reset_tsval.cost +
    ends_of.cost + Tcp.owe_with_ts.cost

theorem Tcp.take_general_looked.rowTail.work {M Bf Rn Rw Ow : Type}
    (memoryMemoryInst : memory.Memory M Bf Rn Rw Ow)
    (laws : Machines.Storage.RowsLawful
      memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {P : conn.Conn Bf Rn → Prop} {n : Std.Usize} {F K L : Nat}
    (rw : ArriveRowWork memoryMemoryInst P F K L)
    {bytes : Slice Std.U8} {network traffic now mtu decoded seg o seg_ts_present seg_ts_ecr self2 tw_offers at1 x}
    (hh : RowsHeld memoryMemoryInst P n (Prod.fst x))
    (hL : bytes.length ≤ L) :
    Bounded (Tcp.take_general_looked.rowTail (memoryMemoryInst := memoryMemoryInst)
      (network := network) (bytes := bytes) (traffic_class := traffic) (now := now) (mtu := mtu)
      (decoded := decoded) (seg := seg) (o := o) (seg_ts_present := seg_ts_present)
      (seg_ts_ecr := seg_ts_ecr) (self2 := self2) (tw_offers := tw_offers) (at1 := at1) x)
      (Tcp.take_general_looked.rowTailWork K) := by
  have row := rw.row
  have rowMtu := rw.row_mtu
  have r_row := @rule_row _ _ _ _ _ memoryMemoryInst P n laws
  obtain ⟨t, b, pm⟩ := x
  dsimp only at hh
  rw [Tcp.take_general_looked.rowTail.eq]
  unfold Tcp.take_general_looked.rowTailWork
  bound_walk
  all_goals (try held_forward [r_row])
  all_goals (try held_close rw)
  bound_prep
  all_goals scalar_tac

end fictionet_layer_tcp.Counted
