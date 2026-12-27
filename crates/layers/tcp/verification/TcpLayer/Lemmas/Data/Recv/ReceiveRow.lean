import TcpLayer.Inv.TopInv.TcpTopRel

/-! # What a RECEIVE asks of a row

The receive buffer is well formed, the window is at most 2^30, and on a row that is open to
receive the window scale and the next number are in their bounds. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopDataRecv

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}

theorem receive_row (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) {i : Usize}
    {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row) :
    RingWf (bufLaw laws) row.recv_buffer ∧ row.recv.edge.val - row.recv.next.val ≤ 1073741824 ∧
      (row.state = .Established ∨ row.state = .FinWait1 ∨ row.state = .FinWait2 →
        row.agreed.receive_shift.val ≤ 14 ∧ row.recv.next.val ≤ seq.LIMIT.val - 2) := by
  refine ⟨(rows.slot_wf i row slot).recv_ring, ?_, fun synchronized => ?_⟩
  · cases state : row.state with
    | Closed => exact (rows.pre_sync_clean i row slot).1 state
    | Listen => exact ((rows.pre_sync_clean i row slot).2.1 state).2.2.2
    | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
      exact ((rows.slot_wf i row slot).connected (by simp [HasFourTuple, state])).window_limit
  · have four : HasFourTuple row.state := by
      rcases synchronized with state | state | state <;> simp [HasFourTuple, state]
    have facts := (rows.slot_wf i row slot).connected four
    have := facts.next_le_edge
    have := facts.edge_lt_limit
    exact ⟨facts.receive_shift_le, by omega⟩

#print axioms receive_row

end TcpLayerTopDataRecv
