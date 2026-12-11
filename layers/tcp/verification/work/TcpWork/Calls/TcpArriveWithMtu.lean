import TcpWork.Calls.TcpArriveSlow
import TcpWork.Calls.TcpTake

/-! # The work of `Tcp.arrive_with_mtu`

A unicast IPv4 segment unmarked: taken at once (`take`, or `take_with_mtu`
for a device MTU); anything else by `arrive_slow`. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false
set_option linter.unusedTactic false

namespace fictionet_layer_tcp.Counted

theorem Tcp.arrive_with_mtu.work {M Bf Rn Rw Ow : Type}
    (memoryMemoryInst : memory.Memory M Bf Rn Rw Ow) (self : Tcp M Bf Rn Rw Ow) (now : Std.U64)
    (below : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice Std.U8))
      (fictionet_interface_datagrams.Errored (Slice Std.U8))) (mtu : Std.U32)
    (laws : Machines.Storage.RowsLawful
      memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {P : conn.Conn Bf Rn → Prop} {n : Std.Usize} {F K L : Nat}
    (rw : ArriveRowWork memoryMemoryInst P F K L) (hh : RowsHeld memoryMemoryInst P n self.rows)
    (hL : belowLen below ≤ L) :
    Bounded (Tcp.arrive_with_mtu memoryMemoryInst self now below mtu)
      (11 * belowLen below + 20 * n.val + 4 * K + 18 * F + 3600) := by
  have dlen := DatagramsWork.datagram_run_len
  cases below with
  | Upward u =>
    cases u with
    | Transport x d =>
      simp only [belowLen]
      unfold Tcp.arrive_with_mtu
      bound_walk
      all_goals (try simp only [belowLen] at *)
      all_goals (try assumption)
      bound_prep
      all_goals scalar_tac
    | Error x e =>
      simp only [belowLen]
      unfold Tcp.arrive_with_mtu
      bound_walk
      all_goals (try simp only [belowLen] at *)
      all_goals (try assumption)
      bound_prep
      all_goals scalar_tac
  | ProbeDue x y =>
    simp only [belowLen]
    unfold Tcp.arrive_with_mtu
    bound_walk
    all_goals (try simp only [belowLen] at *)
    all_goals (try assumption)
    bound_prep
    all_goals scalar_tac

end fictionet_layer_tcp.Counted
