import TcpLayer.Effect.Tcp.ArriveAnswer
import TcpLayer.Effect.Tcp.ArriveReady
import TcpLayer.Effect.Tcp.ResetsBeforeAnswer
import TcpLayer.Effect.Tcp.TakesArrive
import TcpLayer.Top.Join.FlushedRows
import TcpLayer.Top.Join.ResolutionReport
import TcpLayer.Top.Join.ResolutionTakeGeneral
import TcpLayer.Top.Join.ResolutionTakePredicted
import TcpLayer.Top.Join.SegmentRoute

/-! # The rows over `arrive`

`arrive` takes a segment by header prediction or by the general path, or it takes an ICMP error. `ArriveSteps.arrive`
puts the three together, and `RowsKept.of_arrive` says that each row is held as it was. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {origin : Tcp M Bf Rn Rw Ow}

namespace TransportSteps

variable {Ready Taken : conn.Conn Bf Rn → conn.Conn Bf Rn → Prop}

/-- A row takes the segment by header prediction. -/
private theorem answered (steps : TransportSteps mem Ready Taken) (laws : TcpStorageLaws mem) {before after : Tcp M Bf Rn Rw Ow}
    {i bytes seq ack w3 w4 offset header flags window now} {out : Arrived}
    (held : RowsRel mem (fun _ => Ready) origin before)
    (run : Tcp.take_predicted mem before i bytes seq ack w3 w4 offset header flags window now = ok (some out, after)) :
    RowsRel mem (fun _ => Taken) origin after :=
  steps.then_taken held (steps.predicted ((RowsKept.refl before).of_take_predicted (laws := laws) run) run)

private theorem take_with_mtu (steps : TransportSteps mem Ready Taken) (laws : TcpStorageLaws mem)
    {before after : Tcp M Bf Rn Rw Ow} {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns}
    {ce : Bool} {now : U64} {mtu : U32} {out : Arrived} (held : RowsRel mem (fun _ => Ready) origin before)
    (run : Tcp.take_with_mtu mem before network bytes syns ce now mtu = ok (out, after)) :
    RowsRel mem (fun _ => Taken) origin after := by
  have moved {host : Tcp M Bf Rn Rw Ow} (start : ReadsAs mem before.rows host.rows) :
      RowsRel mem (fun _ => Ready) origin host :=
    steps.then_ held (.of_reads (fun _ => steps.refl) start.1 fun i => .inl (start.2 i))
  cases segmentRoute_of_take laws run with
  | general start _ run rows => exact taken_rows (steps.take_general_looked laws (moved start) run) rows.symm
  | predicted start _ _ run rows => exact taken_rows (steps.answered laws (moved start) run) rows.symm

private theorem arrive_transport_ready (steps : TransportSteps mem Ready Taken)
    (laws : TcpStorageLaws mem) {before after : Tcp M Bf Rn Rw Ow} {now : U64} {protocol datagram answer}
    (held : RowsRel mem (fun _ => Ready) origin before)
    (run : Tcp.arrive_ready mem before now (.Upward (.Transport protocol datagram)) = ok (answer, after)) :
    RowsRel mem (fun _ => Taken) origin after := by
  have done := TcpEffect.arrive_ready_answer_done mem run
  subst answer
  rw [TcpEffect.Tcp.arrive_ready_mtu_eq] at run
  dsimp only at run
  cases delivery : datagram.delivery with
  | Broadcast | Multicast =>
    rw [delivery] at run
    obtain ⟨⟨_, _⟩, step, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    exact TransportSteps.taken_rows (steps.none_taken held) (rows_of_step_clock step)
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
      exact TransportSteps.taken_rows (steps.none_taken held) (rows_of_step_clock step)

private def PendingSyn (old row : conn.Conn Bf Rn) : Prop :=
  SameHolder old row ∧ (old.incarnation.state = .SynSent → row.incarnation.state ≠ .Closed →
    row.incarnation.state = .SynSent ∧ row.incarnation.wait_v6 = old.incarnation.wait_v6)

private def ArrivedSyn (old row : conn.Conn Bf Rn) : Prop :=
  SameHolder old row ∧ (old.incarnation.state = .SynSent → row.incarnation.state ≠ .Closed →
    row.incarnation.wait_v6 = old.incarnation.wait_v6)

/-- Until a segment is taken, a surviving SYN-SENT row keeps its state and marker. -/
private theorem synSent (laws : TcpStorageLaws mem) : TransportSteps mem PendingSyn ArrivedSyn where
  refl row := ⟨.refl row, fun opened _ => ⟨opened, rfl⟩⟩
  trans early late := ⟨early.1.trans late.1, fun opened live => by
    obtain ⟨state, marker⟩ := early.2 opened (fun gone => live (late.1.closed gone))
    obtain ⟨still, same⟩ := late.2 state live
    exact ⟨still, same.trans marker⟩⟩
  weaken held := ⟨held.1, fun opened live => (held.2 opened live).2⟩
  after early late := ⟨early.1.trans late.1, fun opened live => by
    obtain ⟨state, marker⟩ := early.2 opened (fun gone => live (late.1.closed gone))
    exact (late.2 state live).trans marker⟩
  clocked _ := ⟨.of_waiter (by keeps_row), fun opened _ => ⟨opened, rfl⟩⟩
  ticked run := ⟨.of_waiter (TcpEffect.tick_waiter run), fun opened live =>
    (TcpEffect.tick_syn_sent_marker run opened).resolve_left live⟩
  seated held listens _ := ⟨held, fun opened _ => by cases listens.symm.trans opened⟩
  flushed _ := ⟨.of_waiter (by keeps_row), fun opened _ => ⟨opened, rfl⟩⟩
  ended held closed := ⟨held, fun _ live => (live closed).elim⟩
  segment held run settle := ⟨held, fun opened live =>
    have written := TcpEffect.settle_taken_syn_marker settle
    written.2.trans (TcpEffect.arrive_row_with_mtu_syn_sent_marker TcpEffect.arrive_text_waiter run opened
      (fun closed => live (written.1.trans closed)))⟩
  predicted kept run := (kept.and (take_predicted_syn_sent_marker laws run)).mono
    fun _ _ _ kept => ⟨kept.1, fun opened _ => kept.2 opened⟩

/-- The step before the answer to a SYN: the timers of a row run, and rows give their resets to the host. -/
theorem resets_before_answer (steps : TransportSteps mem Ready Taken) (laws : TcpStorageLaws mem)
    {before after : Tcp M Bf Rn Rw Ow} {now : U64} {ends bytes ready} (held : RowsRel mem (fun _ => Ready) origin before)
    (run : Tcp.resets_before_answer mem before now ends bytes = ok (ready, after)) :
    RowsRel mem (fun _ => Ready) origin after :=
  TcpEffect.resets_before_answer_keeps held (fun held step => steps.rows held (rows_of_step_clock step))
    (steps.tick_row laws) (fun held flush => steps.then_ held
      ((RowsRel.of_resetsTaken (TcpLayerTier1.resetsTaken_of_flush_first laws flush)).mono fun _ old _ same =>
        same.elim (· ▸ steps.refl _) (· ▸ steps.flushed old))) run

end TransportSteps

namespace ArriveSteps

variable {Ready Taken : conn.Conn Bf Rn → conn.Conn Bf Rn → Prop}

private theorem arrive_ready (steps : ArriveSteps mem Ready Taken) (laws : TcpStorageLaws mem)
    {before after : Tcp M Bf Rn Rw Ow} {now : U64} {b answer}
    (held : RowsRel mem (fun _ => Ready) origin before)
    (run : Tcp.arrive_ready mem before now b = ok (answer, after)) :
    RowsRel mem (fun _ => Taken) origin after := by
  have done := TcpEffect.arrive_ready_answer_done mem run
  subst answer
  rw [TcpEffect.Tcp.arrive_ready_mtu_eq] at run
  cases b with
  | ProbeDue _ _ =>
    obtain ⟨⟨_, _⟩, step, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    exact TransportSteps.taken_rows (steps.toTransportSteps.none_taken held) (rows_of_step_clock step)
  | Upward b =>
    cases b with
    | Error _ error =>
      obtain ⟨⟨_, _⟩, step, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨_, report, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      exact steps.report laws (steps.rows held (rows_of_step_clock step)) report
    | Transport protocol datagram =>
      exact steps.toTransportSteps.arrive_transport_ready laws held
        ((TcpEffect.Tcp.arrive_ready_mtu_eq mem before now (.Upward (.Transport protocol datagram))).trans run)

theorem arrive (steps : ArriveSteps mem Ready Taken) (laws : TcpStorageLaws mem)
    {before after : Tcp M Bf Rn Rw Ow} {now : U64} {b answer} (held : RowsRel mem (fun _ => Ready) origin before)
    (run : (tcpTakes mem).arrive before now b = ok (answer, after)) : RowsRel mem (fun _ => Taken) origin after := by
  cases TcpEffect.arrives_of_takes run with
  | plain run => exact steps.arrive_ready laws held run
  | after _ first run => exact steps.arrive_ready laws (steps.toTransportSteps.resets_before_answer laws held first) run
  | left _ first => exact steps.toTransportSteps.none_taken (steps.toTransportSteps.resets_before_answer laws held first)

end ArriveSteps

include laws in
theorem RowsRel.of_arrive_syn_sent {before after : Tcp M Bf Rn Rw Ow} {now : U64} {protocol datagram answer}
    (run : Tcp.arrive_ready mem before now (.Upward (.Transport protocol datagram)) = ok (answer, after)) :
    RowsRel mem (fun _ old row => old.incarnation.state = .SynSent → row.incarnation.state ≠ .Closed →
      row.incarnation.wait_v6 = old.incarnation.wait_v6) before after := by
  let steps := TransportSteps.synSent laws
  exact (steps.arrive_transport_ready laws (.of_rows (fun _ row => steps.refl row) rfl) run).mono
    fun _ _ _ held => held.2

include laws in
theorem RowsKept.of_arrive_ready {before after : Tcp M Bf Rn Rw Ow} {now : U64} {b answer}
    (held : RowsKept mem origin before)
    (run : Tcp.arrive_ready mem before now b = ok (answer, after)) : RowsKept mem origin after :=
  ArriveSteps.holders.arrive_ready laws held run

include laws in
theorem RowsKept.of_arrive {before after : Tcp M Bf Rn Rw Ow} {now : U64} {b answer} (held : RowsKept mem origin before)
    (run : (tcpTakes mem).arrive before now b = ok (answer, after)) : RowsKept mem origin after :=
  ArriveSteps.holders.arrive laws held run

#print axioms RowsKept.of_arrive

end TcpLayerTopJoin
