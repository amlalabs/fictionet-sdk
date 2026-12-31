import TcpLayer.Lemmas.Late.RowReading
import TcpLayer.Lemmas.Late.RowWake
import TcpLayer.Lemmas.LetGo.RowOfOpen
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Timers.Tick.Ecn.Rfc.EcnHoldReleasedOk
import TcpLayer.Top.Wake.PutOff

/-! # The wake comes no later than the retransmission timer

Under every reading of the log that takes the host's Window Scale. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerLetGo TcpLayerRtoWhole TcpLayerTimerStart TcpLayerTopRowRecovery

set_option autoImplicit false

namespace TcpLayerLate

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {own cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {h : List LayerEv} {w : U64}

/-- The segment that waits for the timer is the first of the row, sent or put off, and an entry of the log started
the row's timer for it. -/
theorem row_timer (rows : TcpLayerTopRowsInvPlus.RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    {at_ : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg} (active : ActiveRowInc deviceMtu mem laws s cs l at_ row inc)
    (four : HasFourTuple row.state) {y : UInt32}
    (waits : earliestRtoPosition inc.agreed (entries inc.log) = some y) :
    TimerFrom inc (startsTimer inc.agreed · y ·) row.timers.retransmit.val := by
  have recovery := rows.recovery active.1 active.2.2.1
  have reads := rows.reads active.1 active.2.2.1
  have wf := (rows.rows.slot_wf at_ row active.1).connected four
  have order : row.send.una.val ≤ row.send.max.val := le_trans wf.una_le_next wf.next_le_max
  have sent : row.send.una.val < row.send.max.val ∨ row.retrans.first_handoff = .Deferred := by
    by_contra none_
    obtain ⟨idle, handoff⟩ := not_or.mp none_
    have same : row.send.una = row.send.max := UScalar.eq_of_val_eq (by omega)
    have off : row.retrans.first_handoff = .None := by
      cases is : row.retrans.first_handoff with
      | None => rfl
      | Deferred => exact absurd is handoff
    have empty := TcpLayerTopTimersTickEcnRfc.earliestOutstanding_none active.2.2.2 four wf.iss_le_una same
    unfold earliestRtoPosition at waits
    rw [show earliestOutstanding inc.agreed (proj (entries inc.log)) = none from empty,
      (recovery.handoff_sync four same).2 off] at waits
    cases waits
  have first : y = UInt32.ofNat row.send.una.val := by
    by_cases out : row.send.una.val < row.send.max.val
    · exact Option.some.inj (waits.symm.trans (recovery.retrans_origin_sync four out).1)
    · obtain ⟨_, -, -, -, position, -⟩ :=
        (recovery.handoff_sync four (UScalar.eq_of_val_eq (by omega))).1 (sent.resolve_left out)
      exact Option.some.inj (waits.symm.trans position)
  have timed : row.state ≠ .TimeWait := fun over => by
    rcases sent with out | off
    · rw [active.2.2.2.tw_una_max over] at out; exact absurd out (lt_irrefl _)
    · rw [reads.tw_no_handoff over] at off; cases off
  rw [first]
  exact recovery.timer_start.waits ⟨four, timed⟩ sent

/-- A connection with a segment that waits for the timer holds a TCB, in every reading. -/
theorem holds_of_waits (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads₀ : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) own (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s own l)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog l)) {inc : Inc Msg} (member : inc ∈ cs nm)
    (live : ended inc.proto = false) {y : UInt32}
    (waits : earliestRtoPosition inc.agreed (entries inc.log) = some y) : Uniq.tcbsOf inc ≠ [] := by
  by_cases none_ : inc.proto = []
  · -- Only the layer below can have put a segment off, and then the connection was dialled.
    refine TcpLayerNothingLeft.holds_tcb live (.inr ?_)
    obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp member
    obtain ⟨e, there, off⟩ : ∃ e ∈ entries inc.log, Uniq.ofTimer (.entry e) = true := by
      by_contra quiet
      have front : Uniq.Front (entries inc.log) :=
        ⟨fun e there => Bool.eq_false_iff.mpr fun off => quiet ⟨e, there, off⟩, .inl none_⟩
      obtain ⟨_, _, _, trace⟩ := (reads.1 nm named).2.2.2.2.2.2.2.2 inc member
      obtain ⟨-, -, -, -, -, -, -, -, samples, -⟩ := id trace
      rw [← List.append_nil (entries inc.log)] at samples
      have view : SameView inc.agreed inc.agreed (entries inc.log) [] :=
        front_view samples (by rw [List.append_nil]; exact trace.loss_detected)
          (by rw [List.append_nil]; exact trace.congestion_records) front
      unfold earliestRtoPosition at waits
      rw [show proj (entries inc.log) = [] from none_, (Unsent.outstanding (.inl rfl)), view.origin] at waits
      cases waits
    exact Uniq.dialled_of_timer (reads.1 nm named) (Uniq.listenClean_every_reading (reads₀.1 nm named) (reads.1 nm named)
        (rows.reopen_no_syn_data nm named) (rows.listen_start_clean nm named))
      (rel.opened.first nm) (Uniq.passiveFirst_of_hostRules reads.2 nm)
      (Uniq.activeNoPassiveIcmp_of_hostReads reads named (rel.opened.first nm)) (rel.opened.timer nm) at_ none_ there off
  · obtain ⟨i, row, inc₀, active, rfl, member₀, same⟩ := TcpLayerLetGo.row_of_open reads₀ rows reads named member live none_
    have last := TcpLayerTopTimersFinished.getLast?_of_not_ended (reads.1 _ named).2.1 member live
    have tcb₀ : Uniq.tcbsOf inc₀ ≠ [] := by
      rcases TcpLayerTopHandshakeIcmpNoMatch.canonical_last reads₀ rows named active.2.2.1 with over | ⟨empty, -⟩ | tcb
      · rw [Uniq.ended_protoRel same, live] at over; cases over
      · have size := same.length
        rw [empty] at size
        exact absurd (List.length_eq_zero_iff.mp size.symm) none_
      · rw [tcb]; exact List.cons_ne_nil _ _
    rw [← Uniq.recordAt_tcbs (reads.1 _ named) last, recordAt_same_reading rel reads₀ rows reads named,
      Uniq.recordAt_tcbs (reads₀.1 _ named) active.2.2.1]
    exact tcb₀

/-- The row of a connection with a segment that waits for the timer, whose retransmission timer an entry of the log
started. Under every reading of the log that takes the Window Scale value the host takes. -/
theorem resend_row (inv : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog l)) {inc : Inc Msg} (member : inc ∈ cs nm)
    (live : ended inc.proto = false) {y : UInt32}
    (waits : earliestRtoPosition inc.agreed (entries inc.log) = some y)
    {option : List Nat → Nat} (first : ∀ v vs, option (v :: vs) = v)
    (took : TookScale option inc.agreed inc.proto) :
    ∃ at_ row, SlotSome mem s at_ row ∧ slotRecordId at_ row = nm ∧ row.state ≠ .Closed ∧
      StartedBy tcpEndpointConfig.rto inc.agreed (entries inc.log) (startsTimer inc.agreed · y ·)
        (row.timers.retransmit.val : Rat) := by
  have rel := inv.toRel
  obtain ⟨own, reads₀, rows, -⟩ := inv.witness
  have tcb := holds_of_waits rel reads₀ rows.rows reads named member live waits
  obtain ⟨at_, row, inc₀, active, rfl, four, -, front₁, front₂, tail, log₁, log₂, one, -, along⟩ :=
    row_log_alike rel reads₀ rows.rows reads named member live tcb first took
  have waits₀ : earliestRtoPosition inc₀.agreed (entries inc₀.log) = some y := by
    have whole := along tail.length
    rw [List.take_length, ← log₁, ← log₂] at whole
    exact (whole.2.position whole.1).trans waits
  have started := row_timer rows active four waits₀
  refine ⟨at_, row, active.1, rfl, active.2.1, ?_⟩
  unfold TimerFrom at started
  rw [log₁] at started
  rw [log₂]
  exact started_alike one along started

/-- The wake is not later than the timeout after an entry that started the timer of the segment that waits: its last
transmission, the last ACK of new data, or one of the others `startsTimer` lists. Under every reading of the log
that takes the Window Scale value the host takes. -/
theorem wake_before_resend (inv : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.wake s = ok w)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog l)) {inc : Inc Msg} (member : inc ∈ cs nm)
    (live : ended inc.proto = false) {y : UInt32}
    (waits : earliestRtoPosition inc.agreed (entries inc.log) = some y)
    {option : List Nat → Nat} (first : ∀ v vs, option (v :: vs) = v)
    (took : TookScale option inc.agreed inc.proto) :
    StartedBy tcpEndpointConfig.rto inc.agreed (entries inc.log) (startsTimer inc.agreed · y ·) (w.val : Rat) ∨
      TcpTop.PutOff mem s nm := by
  obtain ⟨at_, row, slot, same, open_, started⟩ := resend_row inv reads named member live waits first took
  obtain ⟨_, -, rows, notBefore, -⟩ := inv.witness
  by_cases putOff : RowPutOff s row
  · exact .inr ⟨putOff.2, at_, row, slot, same, open_, putOff.1⟩
  obtain ⟨timers, -⟩ := (wake_row rows.rows inv.host_queue slot open_ run).1 putOff
  have wakes := notBefore.timers_wake_eq at_ row slot
  exact .inl (started.mono (by exact_mod_cast (by omega : w.val ≤ row.timers.retransmit.val)) fun _ _ => id)

end TcpLayerLate
