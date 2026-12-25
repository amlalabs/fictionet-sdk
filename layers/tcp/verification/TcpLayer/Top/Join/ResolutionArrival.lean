import TcpLayer.Effect.Tcp.ArriveAnswer
import TcpLayer.Effect.Tcp.File
import TcpLayer.Effect.Tcp.Take
import TcpLayer.Effect.Tcp.TakeUnfiled
import TcpLayer.Effect.Tcp.TakeWithCe
import TcpLayer.Effect.Tcp.TakesArrive
import TcpLayer.Top.Join.ResolutionReport
import TcpLayer.Top.Join.ResolutionTakeGeneral
import TcpLayer.Top.Join.ResolutionTakePredicted

/-! # The rows over `arrive`

`arrive` takes a segment by header prediction or by the general path, or it takes an ICMP error. `ArriveSteps.arrive`
puts the three together, and `RowsKept.of_arrive` says that each row is held as it was. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {origin : Tcp M Bf Rn Rw Ow}

namespace ArriveSteps

variable {Ready Taken : conn.Conn Bf Rn → conn.Conn Bf Rn → Prop}

/-- Header prediction declines the segment and leaves the rows. -/
private theorem declined (steps : ArriveSteps mem Ready Taken) (laws : TcpStorageLaws mem) {before after : Tcp M Bf Rn Rw Ow}
    {i bytes seq ack w3 w4 offset header flags window now} (held : RowsRel mem (fun _ => Ready) origin before)
    (run : Tcp.take_predicted mem before i bytes seq ack w3 w4 offset header flags window now = ok (none, after)) :
    RowsRel mem (fun _ => Ready) origin after := by
  obtain ⟨_, count, reads⟩ := TcpLayerTakePredictedDeclined.take_predicted_declined_rows
    mem laws.rows before i bytes seq ack w3 w4 offset header flags window now after run
  exact steps.then_ held (.of_reads (fun _ => steps.refl) count fun i => .inl (reads i))

/-- A row takes the segment by header prediction. -/
private theorem answered (steps : ArriveSteps mem Ready Taken) (laws : TcpStorageLaws mem) {before after : Tcp M Bf Rn Rw Ow}
    {i bytes seq ack w3 w4 offset header flags window now} {out : Arrived}
    (held : RowsRel mem (fun _ => Ready) origin before)
    (run : Tcp.take_predicted mem before i bytes seq ack w3 w4 offset header flags window now = ok (some out, after)) :
    RowsRel mem (fun _ => Taken) origin after :=
  steps.then_taken held (steps.predicted ((RowsKept.refl before).of_take_predicted (laws := laws) run) run)

section segment

variable {before after : Tcp M Bf Rn Rw Ow} {network : fictionet_proto_tcp.segment.Network}
  {bytes : Slice U8} {syns : Syns} {now : U64} {out : Arrived}

-- Both prediction callers read the same five header words, perform three
-- shifts and compute the header length before choosing a connection slot.
set_option hygiene false in
local macro "read_prediction_header" : tactic => `(tactic| (
  simp only [lift, bind_ok] at run
  iterate 9 (obtain ⟨_, _, run⟩ := Library.bind_ok_inv run)))

private theorem take_unfiled (steps : ArriveSteps mem Ready Taken) (laws : TcpStorageLaws mem)
    (held : RowsRel mem (fun _ => Ready) origin before)
    (run : Tcp.take_unfiled mem before network bytes syns now = ok (out, after)) :
    RowsRel mem (fun _ => Taken) origin after := by
  rw [TcpEffect.Tcp.take_unfiled_eq] at run
  read_prediction_header
  obtain ⟨slot, _, run⟩ := Library.bind_ok_inv run
  cases slot with
  | none => exact steps.take_general_looked laws held run
  | some i =>
    obtain ⟨⟨predicted, next⟩, read, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    cases predicted with
    | none => exact steps.take_general_looked laws (steps.declined laws held read) run
    | some out =>
      have taken := steps.answered laws held read
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, file, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
        rw [TcpEffect.file_flows_of_run _ _ _ _ file]
        exact taken_rows taken rfl
      · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
        exact taken

private theorem take (steps : ArriveSteps mem Ready Taken) (laws : TcpStorageLaws mem)
    (held : RowsRel mem (fun _ => Ready) origin before)
    (run : Tcp.take mem before network bytes syns now = ok (out, after)) :
    RowsRel mem (fun _ => Taken) origin after := by
  rw [TcpEffect.Tcp.take_eq] at run
  obtain ⟨⟨_, clocked⟩, clock, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  have clocked := steps.rows held (rows_of_step_clock clock)
  split at run
  · read_prediction_header
    split at run
    · obtain ⟨slot, _, run⟩ := Library.bind_ok_inv run
      cases slot with
      | none => exact steps.take_unfiled laws clocked run
      | some i =>
        obtain ⟨⟨predicted, next⟩, read, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        cases predicted with
        | none => exact steps.take_general_looked laws (steps.declined laws clocked read) run
        | some out =>
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
          exact steps.answered laws clocked read
    · exact steps.take_general_looked laws clocked run
  · exact steps.take_general_looked laws clocked run

private theorem take_with_ce (steps : ArriveSteps mem Ready Taken) (laws : TcpStorageLaws mem) {ce : Bool}
    (held : RowsRel mem (fun _ => Ready) origin before)
    (run : Tcp.take_with_ce mem before network bytes syns ce now = ok (out, after)) :
    RowsRel mem (fun _ => Taken) origin after := by
  rw [TcpLayerTakeWithCe.take_with_ce_eq] at run
  split at run
  · exact steps.take_general_with_mtu laws held run
  · exact steps.take laws held run

private theorem take_cookie_ack (steps : ArriveSteps mem Ready Taken) (laws : TcpStorageLaws mem)
    {ce : Bool} {mtu : U32} (held : RowsRel mem (fun _ => Ready) origin before)
    (run : Tcp.take_cookie_ack mem before network bytes syns ce now mtu = ok (out, after)) :
    RowsRel mem (fun _ => Taken) origin after := by
  rw [TcpEffect.Tcp.take_cookie_ack_eq] at run
  split at run
  · exact steps.take_with_ce laws held run
  · simp only [lift, bind_ok] at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · exact steps.take_with_ce laws held run
    · split at run
      · exact steps.take_general_with_mtu laws held run
      · obtain ⟨⟨_, next⟩, take, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
        have marked : RowsRel mem (fun _ => Ready) origin { before with cookie_ack_mtu := mtu } := steps.rows held rfl
        exact taken_rows (steps.take laws marked take) rfl

private theorem take_with_mtu (steps : ArriveSteps mem Ready Taken) (laws : TcpStorageLaws mem)
    {ce : Bool} {mtu : U32} (held : RowsRel mem (fun _ => Ready) origin before)
    (run : Tcp.take_with_mtu mem before network bytes syns ce now mtu = ok (out, after)) :
    RowsRel mem (fun _ => Taken) origin after := by
  rw [TcpEffect.Tcp.take_with_mtu_eq] at run
  split at run
  · exact steps.take_with_ce laws held run
  · dsimp only at run
    split at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      simp only [lift, bind_ok] at run
      split at run
      · split at run
        · exact steps.take_with_ce laws held run
        · exact steps.take_cookie_ack laws held run
      · exact steps.take_general_with_mtu laws held run
    · exact steps.take_general_with_mtu laws held run

end segment

theorem arrive (steps : ArriveSteps mem Ready Taken) (laws : TcpStorageLaws mem)
    {before after : Tcp M Bf Rn Rw Ow} {now : U64} {b answer}
    (held : RowsRel mem (fun _ => Ready) origin before)
    (run : (tcpTakes mem).arrive before now b = ok (answer, after)) :
    RowsRel mem (fun _ => Taken) origin after := by
  have done := TcpEffect.takes_arrive_answer_done mem run
  subst answer
  change Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
    mem before now b = ok (.Done, after) at run
  rw [TcpEffect.Tcp.takes_arrive_mtu_eq] at run
  cases b with
  | ProbeDue _ _ =>
    obtain ⟨⟨_, _⟩, step, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    exact taken_rows (steps.none_taken held) (rows_of_step_clock step)
  | Upward b =>
    cases b with
    | Error _ error =>
      obtain ⟨⟨_, _⟩, step, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨_, report, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      exact steps.report laws (steps.rows held (rows_of_step_clock step)) report
    | Transport protocol datagram =>
      dsimp only at run
      cases delivery : datagram.delivery with
      | Broadcast | Multicast =>
        rw [delivery] at run
        obtain ⟨⟨_, _⟩, step, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
        exact taken_rows (steps.none_taken held) (rows_of_step_clock step)
      | Unicast =>
        rw [delivery] at run
        obtain ⟨group, _, run⟩ := Library.bind_ok_inv run
        cases group
        · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨⟨_, _⟩, take, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
          exact steps.take_with_mtu laws held take
        · obtain ⟨⟨_, _⟩, step, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
          exact taken_rows (steps.none_taken held) (rows_of_step_clock step)

end ArriveSteps

theorem ArriveSteps.holders : ArriveSteps mem SameHolder SameHolder where
  toRowSteps := .holder
  weaken := id
  after := .trans
  clocked _ := .of_waiter (by keeps_row)
  ticked run := .of_waiter (TcpEffect.tick_waiter run)
  seated same _ := same
  ended same _ := same
  segment same _ _ := same
  predicted kept _ := kept
  reported same _ _ := same

include laws in
theorem RowsKept.of_arrive {before after : Tcp M Bf Rn Rw Ow} {now : U64} {b answer} (held : RowsKept mem origin before)
    (run : (tcpTakes mem).arrive before now b = ok (answer, after)) : RowsKept mem origin after :=
  ArriveSteps.holders.arrive laws held run

#print axioms RowsKept.of_arrive

end TcpLayerTopJoin
