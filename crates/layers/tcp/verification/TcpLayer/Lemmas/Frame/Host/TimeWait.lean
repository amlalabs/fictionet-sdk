import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.NothingLeft.RowAcked

/-! # `DueInv` at a row in TIME-WAIT

All it sent is acknowledged, the FIN too, so with no text left the row owes only its replies and its ACK. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerNothingLeft

set_option autoImplicit false

namespace TcpLayerTopFrameHostDue

variable {deviceMtu : U32} {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {at_ : Usize} {row : conn.Conn Bf Rn}
  {inc : Inc Msg} {matched : Prop}

/-- The clauses of `DueInv` at a row in TIME-WAIT with no text left. -/
theorem changedDue_of_timeWait (over : row.state = .TimeWait) (wf : ConnectedRowWfWith laws matched row)
    (empty : row.send_buffer.len = 0#usize) (settled : earliestOutstanding inc.agreed inc.proto = none)
    (come : row.send_cold.ts_bytes_at.val ≤ row.now.val) (reset : row.reset = .None)
    (replies : owedReplies inc.agreed inc.proto ≠ [] → RowReadyOrDeferred row)
    (acks : ∀ idx rx, inc.proto[idx]? = some (.received rx) → needsAck inc.agreed (inc.proto.take idx) rx = true →
      (∀ k tx, idx < k → inc.proto[k]? = some (.sent tx) → acksRx inc.agreed (inc.proto.take idx) rx tx = false) →
      (row.ack_owed = true ∧ row.owes = true) ∨
        (row.ack_owed = true ∧ (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∧
          (AckDeferredBelow l (slotRecordId at_ row) rx ∨ rx.t + ackDelayMs ≤ s.clock.val)) ∨
        (row.timers.ack ≠ seq.FAR ∧ row.timers.ack.val < rx.t + ackDelayMs)) :
    ChangedDue deviceMtu mem laws s cs l at_ row inc := by
  have four : HasFourTuple row.state := by rw [over]; trivial
  have noText (text : 0 < row.send_buffer.len.val) : False := by rw [empty] at text; cases text
  have noFin (active : ActiveRowInc deviceMtu mem laws s cs l at_ row inc) (fin : row.send.fin = .Queued) : False :=
    not_timeWait active.2.2.2 four ((active.2.2.2.fin_sent_iff four).2 (.inr fin)) over
  exact
    { owed_conn_replies := fun _ owed => .inl (replies owed)
      active_open_syn_due := fun _ opening => nomatch over.symm.trans opening
      ack_deadline_armed := fun idx rx _ arrived needs unanswered =>
        ⟨by rw [over]; nofun, by rw [over]; nofun, by rw [over]; nofun, acks idx rx arrived needs unanswered⟩
      unacked_rto_armed := fun _ _ out => nomatch settled.symm.trans out
      unacked_retransmit_armed := fun active out =>
        absurd (congrArg UScalar.val (active.2.2.2.tw_una_max over)) out.ne
      zwp_armed := fun _ _ _ text => (noText text).elim
      window_waits := fun active => .of_timeWait active.2.2.2 four wf over empty
      fin_queued_progress := fun active fin => (noFin active fin).elim
      fin_queued_ready := fun active fin => (noFin active fin).elim
      text_kept := fun _ => .of_empty (congrArg UScalar.val empty)
      resend_kept := fun active =>
        .of_idle (active.2.2.2.tw_una_max over) (TcpLayerLetGo.answered_of_idle settled) fun _ => come
      unsent_progress := fun _ _ _ text => (noText text).elim
      pending_reset_tracked := fun pending => absurd reset pending }

end TcpLayerTopFrameHostDue
