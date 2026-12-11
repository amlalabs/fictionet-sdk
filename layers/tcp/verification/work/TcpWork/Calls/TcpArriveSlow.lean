import FictionetLayerTcpCounted.Tcp_arrive_slow
import TcpWork.Calls.TcpTakeWithMtu
import TcpWork.Calls.TcpReport
import DatagramsWork.Lengths

/-! # The work of `Tcp.arrive_slow`

IPv6, a Congestion Experienced mark, a group address, an ICMP error or a
probe: the segment taken (`take_with_mtu`), the error reported (`report`),
or the clock stepped. `belowLen` is the length of the packet a segment
arrives in (0 for an ICMP error or a probe). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false
set_option linter.unusedTactic false

namespace fictionet_layer_tcp.Counted

/-- The length of the packet a segment arrives in; 0 for an ICMP error or a probe. -/
def belowLen :
    fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)) → Nat
  | .Upward (.Transport _ d) => d.packet.length
  | _ => 0

theorem Tcp.arrive_slow.work {M Bf Rn Rw Ow : Type}
    (memoryMemoryInst : memory.Memory M Bf Rn Rw Ow) (self : Tcp M Bf Rn Rw Ow) (now : Std.U64)
    (below : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice Std.U8))
      (fictionet_interface_datagrams.Errored (Slice Std.U8))) (mtu : Std.U32)
    (laws : Machines.Storage.RowsLawful
      memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {P : conn.Conn Bf Rn → Prop} {n : Std.Usize} {F K L : Nat}
    (rw : ArriveRowWork memoryMemoryInst P F K L) (hh : RowsHeld memoryMemoryInst P n self.rows)
    (hL : belowLen below ≤ L) :
    Bounded (Tcp.arrive_slow memoryMemoryInst self now below mtu)
      (11 * belowLen below + 20 * n.val + 4 * K + 18 * F + 4700) := by
  have dlen := DatagramsWork.datagram_run_len
  have r_clock := @rule_clock _ _ _ _ _ memoryMemoryInst P n
  cases below with
  | Upward u =>
    cases u with
    | Transport x d =>
      simp only [belowLen] at hL ⊢
      unfold Tcp.arrive_slow
      bound_walk
      all_goals (try held_forward [r_clock])
      all_goals (try (exact held_flight laws rw (by assumption)))
      all_goals (try held_close rw)
      bound_prep
      all_goals scalar_tac
    | Error x e =>
      simp only [belowLen] at hL ⊢
      unfold Tcp.arrive_slow
      bound_walk
      all_goals (try held_forward [r_clock])
      all_goals (try (exact held_flight laws rw (by assumption)))
      all_goals (try held_close rw)
      bound_prep
      all_goals scalar_tac
  | ProbeDue x y =>
    simp only [belowLen] at hL ⊢
    unfold Tcp.arrive_slow
    bound_walk
    all_goals (try held_forward [r_clock])
    all_goals (try (exact held_flight laws rw (by assumption)))
    all_goals (try held_close rw)
    bound_prep
    all_goals scalar_tac

end fictionet_layer_tcp.Counted
