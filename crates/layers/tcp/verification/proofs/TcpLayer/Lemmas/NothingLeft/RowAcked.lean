import TcpLayer.Inv.TopInv.RowDefs.SlotWf
import TcpLayer.Inv.TopInv.RowDefs.WindowWaitsOpening
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Timers.Waits

/-! # What waits in the log waits in the row

The log says that all sent is acknowledged. Then so does the row, and what the log has queued is what the row's
buffer holds (`row_acked`). After CLOSE, a FIN not sent is queued (`row_fin_queued`). So a row with something in
flight, or with neither text nor a FIN to go, has nothing that waits for the window (`not_dataWaits`), and keeps `WindowWaits` (`WindowWaits.unwaited`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerNothingLeft

variable {deviceMtu : U32} {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {matched : Prop} {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}

theorem row_acked (same : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (four : HasFourTuple row.state) (wf : ConnectedRowWfWith laws matched row)
    (acked : (sndState inc.agreed inc.proto).synAcked = true)
    (idle : (sndState inc.agreed inc.proto).una = (sndState inc.agreed inc.proto).nxt) :
    row.send.iss.val < row.send.una.val ∧ row.send.una = row.send.max ∧
      queued inc.agreed (entries inc.log) = row.send_buffer.len.val := by
  have := wf.iss_le_una; have := wf.una_le_next; have := wf.next_le_max
  have sent : row.send.iss.val < row.send.max.val := by
    by_contra unsent
    have none_ := (same.unsent_syn_no_syns four (by omega)).1
    rw [sndState_synAcked_false_of_ourSyns_nil inc.agreed inc.proto none_] at acked
    cases acked
  obtain ⟨-, una, nxt, past, -⟩ := same.snd_sync four sent
  rw [acked] at past
  have past := of_decide_eq_true past.symm
  have all : row.send.una = row.send.max := by
    have bound := wf.send_room.1
    rw [una, nxt, TcpLayerArrive.ofNat32_eq] at idle
    exact UScalar.eq_of_val_eq (by omega)
  refine ⟨past, all, ?_⟩
  have split_ := same.written_eq four
  have start : textStart row = row.send.max.val := by unfold textStart; rw [all] at past ⊢; omega
  unfold queued
  rw [start, max_self] at split_
  omega

theorem row_fin_queued (same : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (four : HasFourTuple row.state) (asked : (entries inc.log).any Entry.closeCall = true)
    (noFin : ourFinSeq inc.proto = none) : row.send.fin = .Queued := by
  cases state : row.send.fin with
  | None => exact absurd state ((same.fin_called_iff four).mpr asked)
  | Queued => rfl
  | Sent at_ => rw [(same.fin_sent_iff four).1 at_ state] at noFin; cases noFin

/-- The row has nothing that could wait for the window: it has neither text nor a FIN to go, or something is in
flight, or the connection does not stand yet. -/
def Stopped (row : conn.Conn Bf Rn) : Prop :=
  ¬ TcpLayerTopTimersWaits.Waits row ∨ row.send.max ≠ row.send.una ∨ row.state = .SynSent ∨ row.state = .SynReceived

theorem not_dataWaits (same : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (four : HasFourTuple row.state) (wf : ConnectedRowWfWith laws matched row) (stopped : Stopped row) :
    ¬ DataWaits inc.agreed (entries inc.log) := fun ⟨stands, idle, what⟩ => by
  obtain ⟨-, all, held⟩ := row_acked same four wf (Bool.and_eq_true_iff.mp stands).2 idle
  rcases stopped with nothing | flight | opening
  · refine nothing (what.elim (fun text => .of_text ?_) fun fin => .of_queued (row_fin_queued same four fin.1 fin.2))
    have := wf.una_le_next; have := wf.next_le_max; have := congrArg UScalar.val all
    rw [held] at text
    simp only [conn.Conn.send] at *
    omega
  · exact flight all.symm
  · exact not_established_of_opening same (.inr opening) stands

/-- What waits on the row at rest waits in the log. A FIN that went lies below SND.MAX. -/
theorem dataWaits_of_waits (same : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (four : HasFourTuple row.state) (wf : ConnectedRowWfWith laws matched row) (rested : Rested inc.agreed (entries inc.log))
    (went : ∀ at_ : U64, row.send.fin = .Sent at_ → at_.val < row.send.max.val) (waits : TcpLayerTopTimersWaits.Waits row) :
    DataWaits inc.agreed (entries inc.log) := by
  obtain ⟨-, all, held⟩ := row_acked same four wf (Bool.and_eq_true_iff.mp rested.1).2 rested.2
  refine ⟨rested.1, rested.2, waits.imp (fun text => ?_) fun fin => ?_⟩
  · rw [held]
    exact Nat.lt_of_lt_of_le text (Nat.sub_le _ _)
  · unfold TcpEffect.finUnsent at fin
    cases state : row.incarnation.send.fin with
    | None => rw [state] at fin; cases fin
    | Queued => exact ⟨(same.fin_called_iff four).mp (by simp [state]), (same.fin_sent_iff four).2 (.inr state)⟩
    | Sent at_ =>
      rw [state] at fin
      have next := of_decide_eq_true fin
      exact absurd (((went at_ state).trans_eq (congrArg UScalar.val all).symm).trans_le (wf.una_le_next.trans next)) (Nat.lt_irrefl _)

theorem not_timeWait (same : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (four : HasFourTuple row.state) (noFin : ourFinSeq inc.proto = none) : row.state ≠ .TimeWait := fun waits => by
  have over := (same.state_sync four).2.2.2
  rw [waits] at over
  unfold ourFinAcked at over
  rw [noFin] at over
  cases over

/-- In TIME-WAIT with no text left nothing waits: the FIN is acknowledged. -/
theorem not_dataWaits_timeWait (same : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (four : HasFourTuple row.state) (wf : ConnectedRowWfWith laws matched row) (over : row.state = .TimeWait)
    (empty : row.send_buffer.len = 0#usize) : ¬ DataWaits inc.agreed (entries inc.log) := fun ⟨stands, idle, what⟩ => by
  have held := (row_acked same four wf (Bool.and_eq_true_iff.mp stands).2 idle).2.2
  rw [empty] at held
  exact what.elim (fun text => absurd held text.ne') fun fin => not_timeWait same four fin.2 over

/-- With something in flight nothing waits for the window, whatever a step makes of the row. -/
theorem _root_.TcpLayerTopInv.WindowWaits.of_flight
    (same : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc) (four : HasFourTuple row.state)
    (wf : ConnectedRowWfWith laws matched row) (flight : row.send.una.val < row.send.max.val) {after : conn.Conn Bf Rn}
    (opening : after.state = .SynSent → after.timers.persist = seq.FAR) :
    WindowWaits after inc.agreed (entries inc.log) :=
  .of_idle (fun rested => Nat.ne_of_lt flight
    (congrArg UScalar.val (row_acked same four wf (Bool.and_eq_true_iff.mp rested.1).2 rested.2).2.1)) opening

/-- In TIME-WAIT with no text left the clause says nothing. -/
theorem _root_.TcpLayerTopInv.WindowWaits.of_timeWait
    (same : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc) (four : HasFourTuple row.state)
    (wf : ConnectedRowWfWith laws matched row) (over : row.state = .TimeWait) (empty : row.send_buffer.len = 0#usize) :
    WindowWaits row inc.agreed (entries inc.log) :=
  have none_ := not_dataWaits_timeWait same four wf over empty
  { since := fun live => absurd over live
    counted := fun live => absurd over live
    closed := fun live => absurd over live
    asked := fun live => absurd over live
    calm := fun live => absurd over live
    text := fun _ _ _ stood _ => absurd stood.now.1 none_
    retried := fun live => absurd over live
    put_off := fun live => absurd over live
    timed := fun live => absurd over live
    opening := fun opens => nomatch over.symm.trans opens }

/-- With nothing that waits the row keeps the clause, if it keeps its persist timer or stops it. -/
theorem _root_.TcpLayerTopInv.WindowWaits.unwaited {before after : conn.Conn Bf Rn} {a : Agreed} {log : List (Entry Msg)}
    (kept : WindowWaits before a log) (none_ : ¬ DataWaits a log)
    (una_since : after.retrans.una_since = before.retrans.una_since := by rfl)
    (counted : after.send_cold.ts_bytes_at = before.send_cold.ts_bytes_at := by rfl)
    (now : before.now.val ≤ after.now.val := by exact le_rfl)
    (first : after.retrans.first_handoff = before.retrans.first_handoff := by rfl)
    (retry : after.retrans.retry_since = before.retrans.retry_since := by rfl)
    (over : before.state = .TimeWait → after.state = .TimeWait := by exact id)
    (persist : after.timers.persist = seq.FAR ∨ (after.timers.persist = before.timers.persist ∧
      after.ecn.timer_hold = before.ecn.timer_hold ∧ before.timers.retransmit.val ≤ after.timers.retransmit.val) := by
        exact .inr ⟨rfl, rfl, le_rfl⟩)
    (ms : after.retrans.probe_ms = before.retrans.probe_ms := by rfl)
    (owed : after.retrans.probe_owed = before.retrans.probe_owed := by rfl)
    (opening : after.state = .SynSent → before.state = .SynSent := by exact id)
    (uncounted : RestedWith true a log → CountsPutOff after → CountsPutOff before := by exact fun _ => id) :
    WindowWaits after a log where
  since live shut k e stood at_ := una_since ▸ kept.since (live ∘ over) shut k e stood at_
  counted live rested := by rw [counted, una_since]; exact kept.counted (live ∘ over) rested
  closed _ waits := absurd waits.1 none_
  asked live := by unfold EarlierProbes; rw [una_since]; exact kept.asked (live ∘ over)
  calm live rested _ :=
    have was := kept.calm (live ∘ over) rested none_
    ⟨persist.elim id (·.1.trans was.persist), owed.trans was.owed, ms.trans was.ms, was.uncounted ∘ uncounted rested⟩
  text _ _ _ stood _ := absurd stood.now.1 none_
  retried live rested put := by rw [retry]; exact (kept.retried (live ∘ over) rested (first.symm.trans put)).trans now
  put_off _ waits := absurd waits.1 none_
  timed live rested new := by
    rcases persist with far | ⟨same, hold, retransmit⟩
    · exact .inl ⟨far, fun waits => absurd waits.1 none_⟩
    refine (kept.timed (live ∘ over) rested (first.symm.trans new)).of_frame (fun _ waits => absurd waits.1 none_)
      (fun waits => ?_) same
    rcases waits with due | held | put_off
    · exact .inl (same ▸ due.trans (max_le_max now (Nat.add_le_add_right now _)))
    · exact .inr (.inl (held.of_frame (fun on => ⟨hold.trans on, retransmit⟩) same.le))
    · exact nomatch (first.symm.trans new).symm.trans put_off.1
  opening opens := persist.elim id (·.1.trans (kept.opening (opening opens)))

end TcpLayerNothingLeft
