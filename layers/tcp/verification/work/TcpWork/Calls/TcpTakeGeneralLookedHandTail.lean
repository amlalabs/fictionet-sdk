import TcpWork.Calls.TcpTakeGeneralLookedRowTail

/-! # The work of `Tcp.take_general_looked` after the TIME-WAIT hand-off

`handTail`: the owed ring's room checked, the reset checks on the row the
segment is for (the listener a SYN was handed off to, or its own row), the
TIME-WAIT row ended and written back when a SYN was handed off, and
`rowTail`. Every row of the table `rowTail` reads satisfies `P`: the host's
rows do, and the ended TIME-WAIT row keeps it (`ArriveRowWork.end_keeps`). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false
set_option linter.unusedTactic false

namespace fictionet_layer_tcp.Counted

/-- The work of `handTail` past the row step's `K`. -/
noncomputable abbrev Tcp.take_general_looked.handTailWork (K : Nat) : Nat :=
  Tcp.take_general_looked.rowTailWork K + 3 + Tcp.row_would_owe_reset.cost +
    Tcp.listen_syn_would_owe_reset.cost + Tcp.listen_syn_would_owe_reset_with_mtu.cost +
    conn.Conn.end_time_wait.cost

theorem Tcp.take_general_looked.handTail.work {M Bf Rn Rw Ow : Type}
    (memoryMemoryInst : memory.Memory M Bf Rn Rw Ow)
    (laws : Machines.Storage.RowsLawful
      memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {P : conn.Conn Bf Rn → Prop} {n : Std.Usize} {F K L : Nat}
    (rw : ArriveRowWork memoryMemoryInst P F K L)
    {bytes : Slice Std.U8} {network ce now mtu decoded seg o seg_ts_present seg_ts_ecr at2 x}
    {self2 : Tcp M Bf Rn Rw Ow} (hh : RowsHeld memoryMemoryInst P n self2.rows)
    (hL : bytes.length ≤ L) :
    Bounded (Tcp.take_general_looked.handTail (memoryMemoryInst := memoryMemoryInst)
      (network := network) (bytes := bytes) (ce := ce) (now := now) (mtu := mtu)
      (decoded := decoded) (seg := seg) (o := o) (seg_ts_present := seg_ts_present)
      (seg_ts_ecr := seg_ts_ecr) (at2 := at2) (self2 := self2) x)
      (Tcp.take_general_looked.handTailWork K) := by
  have r_vac := @rule_vacant _ _ _ _ _ memoryMemoryInst P n laws
  have r_wend := @rule_write_end _ _ _ _ _ memoryMemoryInst P n F K L laws rw
  obtain ⟨tw_offers, handed⟩ := x
  rw [Tcp.take_general_looked.handTail.eq]
  unfold Tcp.take_general_looked.handTailWork
  bound_walk_some
  all_goals (try held_forward [r_vac, r_wend])
  all_goals (try held_close rw)
  all_goals (try unfold Tcp.take_general_looked.rowTailWork at *)
  bound_prep
  all_goals scalar_tac

end fictionet_layer_tcp.Counted
