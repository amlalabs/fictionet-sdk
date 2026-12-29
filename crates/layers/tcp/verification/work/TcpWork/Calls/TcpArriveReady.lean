import FictionetLayerTcpCounted.Tcp_arrive_ready
import TcpWork.Calls.TcpArriveSlow
import TcpWork.Calls.TcpTakeWithMtu

/-! # The work of `Tcp.arrive_ready`

A unicast IPv4 segment unmarked: taken at once (`take_with_mtu`, at the
device MTU); anything else by `arrive_slow`. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false
set_option linter.unusedTactic false

namespace fictionet_layer_tcp.Counted

theorem Tcp.arrive_ready.work
    {M Bf Rn Rw Ow : Type}
    (memoryMemoryInst : memory.Memory M Bf Rn Rw Ow) (self : Tcp M Bf Rn Rw Ow) (now : Std.U64)
    (below : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice Std.U8))
      (fictionet_interface_datagrams.Errored (Slice Std.U8)))
    (laws : Machines.Storage.RowsLawful
      memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {P : conn.Conn Bf Rn → Prop} {n : Std.Usize} {F K L : Nat}
    (rw : ArriveRowWork memoryMemoryInst P F K L) (hh : RowsHeld memoryMemoryInst P n self.rows)
    (hL : belowLen below ≤ L) :
    Bounded (Tcp.arrive_ready
      memoryMemoryInst self now below)
      (11 * belowLen below + 20 * n.val + 4 * K + 18 * F + 4900) := by
  have dlen := DatagramsWork.datagram_run_len
  cases below with
  | Upward u =>
    cases u with
    | Transport x d =>
      simp only [belowLen]
      unfold Tcp.arrive_ready
      bound_walk
      all_goals (try simp only [belowLen] at *)
      all_goals (try assumption)
      bound_prep
      all_goals scalar_tac
    | Error x e =>
      simp only [belowLen]
      unfold Tcp.arrive_ready
      bound_walk
      all_goals (try simp only [belowLen] at *)
      all_goals (try assumption)
      bound_prep
      all_goals scalar_tac
  | ProbeDue x y =>
    simp only [belowLen]
    unfold Tcp.arrive_ready
    bound_walk
    all_goals (try simp only [belowLen] at *)
    all_goals (try assumption)
    bound_prep
    all_goals scalar_tac

end fictionet_layer_tcp.Counted
