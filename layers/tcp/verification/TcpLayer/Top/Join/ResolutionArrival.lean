import TcpLayer.Effect.Tcp.ArriveAnswer
import TcpLayer.Effect.Tcp.ArriveRowWaiter
import TcpLayer.Effect.Arrive.OpenWithWaiter
import TcpLayer.Top.Join.ResolutionTakeGeneral
import TcpLayer.Top.Join.ResolutionTakePredicted
import TcpLayer.Top.Join.ResolutionReport
import TcpLayer.Effect.Tcp.File
import TcpLayer.Effect.Tcp.Take
import TcpLayer.Effect.Tcp.TakeUnfiled
import TcpLayer.Effect.Tcp.TakeWithCe
import TcpLayer.Effect.Tcp.TakesArrive

/-! Keep the row waiters through TCP's typed arrival entry, including header
prediction, general segment handling and ICMP. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {waits : Nat → Option Nat}

section segment

variable {before after : Tcp M Bf Rn Rw Ow} {network : fictionet_proto_tcp.segment.Network}
  {bytes : Slice U8} {syns : Syns} {now : U64} {out : Arrived}

-- Both prediction callers read the same five header words, perform three
-- shifts and compute the header length before choosing a connection slot.
set_option hygiene false in
local macro "read_prediction_header" : tactic => `(tactic| (
  simp only [lift, bind_ok] at run
  iterate 9 (obtain ⟨_, _, run⟩ := Library.bind_ok_inv run)))

include laws in
private theorem WaitersAccounted.of_take_unfiled (takeRow : ArriveRowKeepsWaiter mem)
    (accounted : WaitersAccounted (mem := mem) before waits)
    (run : Tcp.take_unfiled mem before network bytes syns now = ok (out, after)) :
    WaitersAccounted (mem := mem) after waits := by
  rw [TcpEffect.Tcp.take_unfiled_eq] at run
  read_prediction_header
  obtain ⟨slot, _, run⟩ := Library.bind_ok_inv run
  cases slot with
  | none => exact accounted.of_take_general_looked (laws := laws) takeRow run
  | some i =>
    obtain ⟨⟨predicted, next⟩, read, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    have kept := accounted.of_take_predicted (laws := laws) read
    cases predicted with
    | none => exact kept.of_take_general_looked (laws := laws) takeRow run
    | some out =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, file, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
        rw [TcpEffect.file_flows_of_run _ _ _ _ file]
        exact kept.of_same_rows rfl
      · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
        exact kept

include laws in
private theorem WaitersAccounted.of_take (takeRow : ArriveRowKeepsWaiter mem)
    (accounted : WaitersAccounted (mem := mem) before waits)
    (run : Tcp.take mem before network bytes syns now = ok (out, after)) :
    WaitersAccounted (mem := mem) after waits := by
  rw [TcpEffect.Tcp.take_eq] at run
  obtain ⟨⟨_, clocked⟩, clock, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  have clockedWaiters := accounted.of_step_clock clock
  split at run
  · read_prediction_header
    split at run
    · obtain ⟨slot, _, run⟩ := Library.bind_ok_inv run
      cases slot with
      | none => exact clockedWaiters.of_take_unfiled (laws := laws) takeRow run
      | some i =>
        obtain ⟨⟨predicted, next⟩, read, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        have kept := clockedWaiters.of_take_predicted (laws := laws) read
        cases predicted with
        | none => exact kept.of_take_general_looked (laws := laws) takeRow run
        | some out =>
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
          exact kept
    · exact clockedWaiters.of_take_general_looked (laws := laws) takeRow run
  · exact clockedWaiters.of_take_general_looked (laws := laws) takeRow run

include laws in
private theorem WaitersAccounted.of_take_with_ce (takeRow : ArriveRowKeepsWaiter mem) {ce : Bool}
    (accounted : WaitersAccounted (mem := mem) before waits)
    (run : Tcp.take_with_ce mem before network bytes syns ce now = ok (out, after)) :
    WaitersAccounted (mem := mem) after waits := by
  rw [TcpLayerTakeWithCe.take_with_ce_eq] at run
  split at run
  · exact accounted.of_take_general_with_mtu (laws := laws) takeRow run
  · exact accounted.of_take (laws := laws) takeRow run

include laws in
private theorem WaitersAccounted.of_take_cookie_ack (takeRow : ArriveRowKeepsWaiter mem)
    {ce : Bool} {mtu : U32} (accounted : WaitersAccounted (mem := mem) before waits)
    (run : Tcp.take_cookie_ack mem before network bytes syns ce now mtu = ok (out, after)) :
    WaitersAccounted (mem := mem) after waits := by
  rw [TcpEffect.Tcp.take_cookie_ack_eq] at run
  split at run
  · exact accounted.of_take_with_ce (laws := laws) takeRow run
  · simp only [lift, bind_ok] at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · exact accounted.of_take_with_ce (laws := laws) takeRow run
    · split at run
      · exact accounted.of_take_general_with_mtu (laws := laws) takeRow run
      · obtain ⟨⟨_, next⟩, take, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
        have clocked : WaitersAccounted (mem := mem) {before with cookie_ack_mtu := mtu} waits :=
          accounted.of_same_rows rfl
        have kept := clocked.of_take (laws := laws) takeRow take
        exact kept.of_same_rows rfl

include laws in
private theorem WaitersAccounted.of_take_with_mtu (takeRow : ArriveRowKeepsWaiter mem)
    {ce : Bool} {mtu : U32} (accounted : WaitersAccounted (mem := mem) before waits)
    (run : Tcp.take_with_mtu mem before network bytes syns ce now mtu = ok (out, after)) :
    WaitersAccounted (mem := mem) after waits := by
  rw [TcpEffect.Tcp.take_with_mtu_eq] at run
  split at run
  · exact accounted.of_take_with_ce (laws := laws) takeRow run
  · dsimp only at run
    split at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      simp only [lift, bind_ok] at run
      split at run
      · split at run
        · exact accounted.of_take_with_ce (laws := laws) takeRow run
        · exact accounted.of_take_cookie_ack (laws := laws) takeRow run
      · exact accounted.of_take_general_with_mtu (laws := laws) takeRow run
    · exact accounted.of_take_general_with_mtu (laws := laws) takeRow run

end segment

include laws in
theorem WaitersAccounted.of_arrive_with_row_frame (takeRow : ArriveRowKeepsWaiter mem)
    {before after : Tcp M Bf Rn Rw Ow} {now : U64} {b answer}
    (accounted : WaitersAccounted (mem := mem) before waits)
    (run : (tcpTakes mem).arrive before now b = ok (answer, after)) :
    WaitersAccounted (mem := mem) after waits := by
  have done := TcpEffect.takes_arrive_answer_done mem run
  subst answer
  change Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
    mem before now b = ok (.Done, after) at run
  rw [TcpEffect.Tcp.takes_arrive_mtu_eq] at run
  cases b with
  | ProbeDue _ _ =>
    obtain ⟨⟨_, _⟩, step, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    exact accounted.of_step_clock step
  | Upward b =>
    cases b with
    | Error _ error =>
      obtain ⟨⟨_, _⟩, step, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨_, report, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      exact (accounted.of_step_clock step).of_report (laws := laws) report
    | Transport protocol datagram =>
      dsimp only at run
      cases delivery : datagram.delivery with
      | Broadcast | Multicast =>
        rw [delivery] at run
        obtain ⟨⟨_, _⟩, step, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
        exact accounted.of_step_clock step
      | Unicast =>
        rw [delivery] at run
        obtain ⟨group, _, run⟩ := Library.bind_ok_inv run
        cases group
        · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨⟨_, _⟩, take, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
          exact accounted.of_take_with_mtu (laws := laws) takeRow take
        · obtain ⟨⟨_, _⟩, step, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
          exact accounted.of_step_clock step

include laws in
theorem WaitersAccounted.of_arrive
    {before after : Tcp M Bf Rn Rw Ow} {now : U64} {b answer}
    (accounted : WaitersAccounted (mem := mem) before waits)
    (run : (tcpTakes mem).arrive before now b = ok (answer, after)) :
    WaitersAccounted (mem := mem) after waits := by
  apply accounted.of_arrive_with_row_frame (laws := laws) _ run
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ rowRun
  exact TcpEffect.arrive_row_with_mtu_waiter_of_states
    (TcpEffect.arrive_syn_sent_waiter_of_text TcpEffect.arrive_text_waiter)
    TcpEffect.arrive_open_with_waiter rowRun

#print axioms WaitersAccounted.of_arrive

end TcpLayerTopJoin
