import TcpLayer.Effect.Tcp.ArriveAnswer
import TcpLayer.Effect.Tcp.ArriveRowWaiter
import TcpLayer.Effect.Arrive.OpenWithWaiter
import TcpLayer.Top.Join.ResolutionTakeGeneral
import TcpLayer.Top.Join.ResolutionTakePredicted
import TcpLayer.Top.Join.ResolutionReport
import TcpLayer.Top.Join.SegmentRoute
import TcpLayer.Effect.Tcp.TakesArrive

/-! Keep the row waiters through TCP's typed arrival entry, including header
prediction, general segment handling and ICMP. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {origin : Tcp M Bf Rn Rw Ow}

include laws in
private theorem RowsKept.of_take_with_mtu (takeRow : ArriveRowKeepsWaiter mem)
    {before after : Tcp M Bf Rn Rw Ow} {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {syns : Syns} {ce : Bool} {now : U64} {mtu : U32} {out : Arrived} (held : RowsKept mem origin before)
    (run : Tcp.take_with_mtu mem before network bytes syns ce now mtu = ok (out, after)) :
    RowsKept mem origin after := by
  cases segmentRoute_of_take laws run with
  | general start _ run rows =>
    exact ((held.trans (.of_reads start.1 fun i => .inl (start.2 i))).of_take_general_looked
      (laws := laws) takeRow run).of_same_rows rows.symm
  | predicted start _ _ run rows =>
    exact ((held.trans (.of_reads start.1 fun i => .inl (start.2 i))).of_take_predicted
      (laws := laws) run).of_same_rows rows.symm

include laws in
theorem RowsKept.of_arrive_with_row_frame (takeRow : ArriveRowKeepsWaiter mem)
    {before after : Tcp M Bf Rn Rw Ow} {now : U64} {b answer}
    (held : RowsKept mem origin before)
    (run : (tcpTakes mem).arrive before now b = ok (answer, after)) :
    RowsKept mem origin after := by
  have done := TcpEffect.takes_arrive_answer_done mem run
  subst answer
  change Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
    mem before now b = ok (.Done, after) at run
  rw [TcpEffect.Tcp.takes_arrive_mtu_eq] at run
  cases b with
  | ProbeDue _ _ =>
    obtain ⟨⟨_, _⟩, step, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    exact held.of_step_clock step
  | Upward b =>
    cases b with
    | Error _ error =>
      obtain ⟨⟨_, _⟩, step, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨_, report, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      exact (held.of_step_clock step).of_report (laws := laws) report
    | Transport protocol datagram =>
      dsimp only at run
      cases delivery : datagram.delivery with
      | Broadcast | Multicast =>
        rw [delivery] at run
        obtain ⟨⟨_, _⟩, step, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
        exact held.of_step_clock step
      | Unicast =>
        rw [delivery] at run
        obtain ⟨group, _, run⟩ := Library.bind_ok_inv run
        cases group
        · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨⟨_, _⟩, take, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
          exact held.of_take_with_mtu (laws := laws) takeRow take
        · obtain ⟨⟨_, _⟩, step, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
          exact held.of_step_clock step

/-- The code of a row keeps the row waiters. -/
theorem arriveRowKeepsWaiter : ArriveRowKeepsWaiter mem := fun rowRun =>
  TcpEffect.arrive_row_with_mtu_waiter_of_states
    (TcpEffect.arrive_syn_sent_waiter_of_text TcpEffect.arrive_text_waiter)
    TcpEffect.arrive_open_with_waiter rowRun

include laws in
theorem RowsKept.of_arrive
    {before after : Tcp M Bf Rn Rw Ow} {now : U64} {b answer}
    (held : RowsKept mem origin before)
    (run : (tcpTakes mem).arrive before now b = ok (answer, after)) :
    RowsKept mem origin after :=
  held.of_arrive_with_row_frame (laws := laws) arriveRowKeepsWaiter run

#print axioms RowsKept.of_arrive

end TcpLayerTopJoin
