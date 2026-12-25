import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Row
import TcpLayer.Lemmas.Handshake.SynSent.Owed
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpProtoSpec.HandshakeDebt
import TcpLayer.Inv.TopInv.SynAckHeldReads
import TcpLayer.Lemmas.Timers.OfferRow.BuiltLengthTotal
import TcpLayer.Lemmas.Timers.OfferRow.SlotInvHeld
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerStepClock (effNow stepped effNow_val stepped_clock)
open TcpLayerTopTimersTickSlot (SlotInv ActiveAt slotInv_of_invs)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersOfferRow

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- `seat_syn_iss` + `now := eff` preserves `SlotInv`. -/
theorem slotInv_seat_syn_iss {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row seated : conn.Conn Bf Rn}
    {start eff : U64}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (h : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row)
    (hOwes : row.owes = true)
    (hState : row.state = .SynSent ∨ row.state = .SynReceived)
    (hMaxIss : row.send.max = row.send.iss)
    (hStartLo : seq.CYCLE.val ≤ start.val) (hStartHi : start.val < seq.LIMIT.val - 1)
    (hDue : row.incarnation.isn = conn.Isn.Due) (hStartCy : start.val < seq.CYCLE.val + seq.CYCLE.val)
    (hClk : clk.val ≤ eff.val)
    (hRed : row.ecn.reduced_until.val < seq.CYCLE.val)
    (hNoRed : ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
      lastReductionOffset inc.agreed (entries inc.log) = none)
    (hUrg : ∀ (_inc : Inc Msg), row.send_buffer.len.val ≤ U64.max - seq.LIMIT.val)
    (hReopen : row.reopen.from_tw = true →
      lt32 (UInt32.ofNat ((row.reopen.prev_max.val - 1) % 4294967296))
        (UInt32.ofNat start.val) = true)
    (hPassive : row.state = .SynReceived →
      row.opened = conn.Opened.Passive)
    (hEq : seated = { row with
      now := eff,
      incarnation.send := { row.incarnation.send with
        iss := start, una := start, next := start, max := start, wl2 := start },
      incarnation.congestion := { row.incarnation.congestion with recover := start },
      incarnation.isn := conn.Isn.Seated,
      incarnation.isn_chosen_at := eff,
      incarnation.send_cold :=
        if row.incarnation.send_cold.urgent_active then
          { row.incarnation.send_cold with
            urgent := core.num.U64.saturating_add
              (core.num.U64.saturating_add start 1#u64)
              (core.num.U64.saturating_sub row.incarnation.send_cold.urgent
                (core.num.U64.saturating_add row.incarnation.send.iss 1#u64)) }
        else row.incarnation.send_cold })
    (hFresh : row.reopen.from_tw = false → FreshIssSelected key seated) :
    SlotInv laws config key cookieKey deviceMtu cs l eff ro ao i seated := by
  have four : HasFourTuple row.state := by
    rcases hState with hs | hs <;> rw [hs] <;> trivial
  have hUnaIss : row.send.una = row.send.iss := (h.syn_una_iss_sync four).1 hState
  have hNow : row.now.val ≤ eff.val := h.row_now_le.trans hClk
  have hback : ∀ inc, ActiveAt deviceMtu laws cs l i seated inc → ActiveAt deviceMtu laws cs l i row inc := fun inc ha =>
    TcpLayerTopTimersTickCalmIdle.activeAt_back' h ha (by rw [hEq]) (by rw [hEq])
  have hframe : ∀ inc, ActiveAt deviceMtu laws cs l i row inc →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i seated) seated inc := by
    intro inc ha
    have hmem : inc ∈ cs (slotRecordId i row) := List.mem_of_getLast? ha.2.1
    obtain ⟨_, _, _, trace⟩ := (reads.1 _ ha.2.2.in_names).2.2.2.2.2.2.2.2 inc hmem
    rw [show slotRecordId i seated = slotRecordId i row by simp [slotRecordId, hEq]]
    exact rmi_seat_syn_iss ha.2.2 trace.1 trace.events_ok
      hState hUnaIss hMaxIss hStartLo hStartHi hNow hRed (hNoRed inc ha.2.1) (hUrg inc) hPassive hEq
  have rd : RowReadyOrDeferred seated := Or.inl (by rw [hEq]; exact hOwes)
  have hSack : TcpLayerSackInv.SackBoardInv (runsLaw laws) seated := by
    have hS := h.slot_wf.sack_board
    have bounds := h.slot_wf.connected
    obtain ⟨hLenLe, hApart, hWithin⟩ := hS
    have hBoardNil : TcpLayerSackInv.boardOf ((runsLaw laws).view row.sacked.rows) row.sacked.len = [] := by
      cases hbd : TcpLayerSackInv.boardOf ((runsLaw laws).view row.sacked.rows) row.sacked.len with
      | nil => rfl
      | cons x xs =>
        exfalso
        have hlt : x.1 < x.2 := by
          rw [hbd] at hApart
          cases xs with
          | nil => exact hApart
          | cons _ _ => exact hApart.1
        have hmem : x ∈ TcpLayerSackInv.boardOf ((runsLaw laws).view row.sacked.rows) row.sacked.len := by
          rw [hbd]; exact List.mem_cons_self ..
        have ⟨hlo, hhi⟩ := hWithin x hmem
        have : row.send.una.val = row.send.max.val := by rw [hUnaIss, hMaxIss]
        change row.send.una.val + 1 ≤ x.1 at hlo
        change x.2 ≤ row.send.max.val at hhi
        omega
    refine ⟨by rw [hEq]; exact hLenLe, ?_, ?_⟩
    · rw [hEq]; exact hApart
    · intro x hx
      rw [hEq] at hx
      change x ∈ TcpLayerSackInv.boardOf ((runsLaw laws).view row.sacked.rows) row.sacked.len at hx
      rw [hBoardNil] at hx; cases hx
  have hCold : ColdMaskSound seated := by
    have hc := h.cold_mask_sound
    unfold ColdMaskSound at hc ⊢
    rcases hc with ⟨c1, c2⟩
    refine ⟨?_, ?_⟩
    · intro htx
      rw [hEq]; apply c1
      unfold coldTx at htx ⊢
      rw [hEq] at htx
      dsimp only [conn.Conn.send_cold] at htx
      cases hua : row.incarnation.send_cold.urgent_active
      · simp only [hua, Bool.false_eq_true, ↓reduceIte] at htx; exact htx
      · simp [hua]
    · intro hrx
      rw [hEq]; apply c2
      unfold coldRx at hrx ⊢
      rw [hEq] at hrx
      dsimp only [conn.Conn.send_cold] at hrx
      cases hua : row.incarnation.send_cold.urgent_active
      · simp only [hua, Bool.false_eq_true, ↓reduceIte] at hrx; exact hrx
      · simp [hua]
  subst hEq
  refine
    { row_now_le := Nat.le_refl _
      row_ecn_hold_clock := h.row_ecn_hold_clock.of_frame rfl id rfl hClk (now := hNow)
      row_fresh_isn := fun f _ _ => ⟨hFresh f, Nat.le_refl _⟩
      reports_owed_sound := h.reports_owed_sound
      advice_owed_sound := h.advice_owed_sound
      cold_mask_sound := hCold
      live_no_reset := h.live_no_reset
      live_no_close_report := h.live_no_close_report
      est_fin_none := h.est_fin_none
      est_recv_fin := h.est_recv_fin
      closed_fin_none := h.closed_fin_none
      iss_lt := by show start.val < _; omega
      rx_shift_eq := h.rx_shift_eq
      retrans_limits_wf := h.retrans_limits_wf
      next_rtt_default := h.next_rtt_default
      syn_una_iss_sync := fun _ => ⟨fun _ => rfl, fun _ => hState.imp id Or.inl⟩
      ts_offset_sync := fun hft => by
        dsimp only [conn.Conn.send_cold]
        cases row.incarnation.send_cold.urgent_active <;> exact h.ts_offset_sync hft
      receive_shift_sync := h.receive_shift_sync
      pre_sync_clean := ?_
      send_max_le_buf := ?_
      slot_wf := ?_
      reopen_saved_sync := ?_
      rto_floor := ?_
      persist_floor := ?_
      persist_at_una := fun _ _ _ => Or.inl rfl
      time_wait_exact := fun _ _ htw => by rcases hState with hs | hs <;> rw [hs] at htw <;> cases htw
      time_wait_only := h.time_wait_only
      user_timeout_valid := fun hne => by
        obtain ⟨u1, u2, u3⟩ := h.user_timeout_valid hne
        refine ⟨u1, u2, ?_⟩
        rcases u3 with hlt | hka
        · have : row.send.una.val = row.send.max.val := by rw [hUnaIss, hMaxIss]
          omega
        · exact Or.inr hka
      idle_positive_and_eligible := ?_
      idle_deadlines_exact := ?_
      rtt_min_floor := h.rtt_min_floor
      timers_wake_eq := h.timers_wake_eq
      owed_conn_replies := fun _ _ _ => Or.inl rd
      active_open_syn_due := fun _ _ _ _ => Or.inl rd
      ack_deadline_armed := ?_
      unacked_rto_armed := fun inc t0 active hout => by
        have hlt := (h.unacked_rto_armed inc t0 (hback inc active) hout).1
        have : row.send.una.val = row.send.max.val := by rw [hUnaIss, hMaxIss]
        omega
      unacked_retransmit_armed := fun _ _ hlt => (Nat.lt_irrefl start.val hlt).elim
      zwp_armed := fun _ _ _ _ _ => ⟨fun _ => Or.inl rd, fun _ => Or.inl rd⟩
      fin_queued_progress := fun _ _ _ => Or.inl rd
      fin_queued_ready := fun _ _ _ _ _ _ => .inl rd
      text_kept := fun _ _ => .of_ready rd
      resend_kept := fun inc ha => .of_idle rfl
        ((h.resend_kept inc (hback inc ha)).answered (hUnaIss.trans hMaxIss.symm)) fun _ => by
          dsimp only [conn.Conn.send_cold]
          cases row.incarnation.send_cold.urgent_active <;>
            exact ((h.resend_kept inc (hback inc ha)).stamps.come four).trans hNow
      unsent_progress := fun _ _ _ _ _ _ => Or.inl rd
      pending_reset_tracked := fun _ => hOwes
      pending_report_pullable := fun inc ha => h.pending_report_pullable inc (hback inc ha) }
  · refine ⟨h.pre_sync_clean.1, h.pre_sync_clean.2.1, fun hss => ?_⟩
    obtain ⟨p1, p2, _, p4, p5⟩ := h.pre_sync_clean.2.2 hss
    exact ⟨p1, p2, Nat.le_succ _, p4, p5⟩
  · intro _
    unfold textStart; dsimp only; omega
  · have bounds := h.slot_wf.connected
    refine { h.slot_wf with
        sack_board := hSack
        flight := h.slot_wf.flight.of_unsent hMaxIss _ _ _ _
        initial_none := fun _ => by
          have none_ := h.slot_wf.initial_none (by rw [hMaxIss]; exact Nat.le_succ _)
          dsimp only [conn.Conn.send_cold] at none_ ⊢
          cases row.incarnation.send_cold.urgent_active <;> exact none_
        deferred_first := fun _ => rfl
        closed := fun hc => (TcpLayerTopTimersTickCalmIdle.ne_closed_of_ft four hc).elim
        listener := fun hl => (TcpLayerTopTimersTickCalmIdle.ne_listen_of_ft four hl).elim
        connected := ?_ }
    intro ft
    obtain ⟨b1, _, _, _, _, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
      a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, _, a28, a29,
      inc, last, matched, generation⟩ := bounds ft
    have hact : ActiveAt deviceMtu laws cs l i row inc :=
      ⟨TcpLayerTopTimersTickCalmIdle.ne_closed_of_ft four, last, matched⟩
    have hmem : inc ∈ cs (slotRecordId i row) := List.mem_of_getLast? last
    obtain ⟨_, _, _, trace⟩ := (reads.1 _ matched.in_names).2.2.2.2.2.2.2.2 inc hmem
    have hfinNotSent := fin_not_sent_of_pre_sync matched trace.events_ok hState hMaxIss
    refine ⟨hStartLo, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
      by dsimp only [conn.Conn.send]; omega,
      ⟨room_span_le _ (by dsimp only [conn.Conn.send]; omega),
        sendCeil_seat a6.2 hDue b1 hUnaIss hStartCy rfl rfl rfl rfl rfl hfinNotSent⟩,
      a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
      a21.trans hNow, a22.trans hNow, a23.trans hNow, a24.trans hNow, a25,
      (by
        unfold TcpLayerTopInv.CongestionWf at a26 ⊢
        exact ⟨a26.1, hStartLo, Nat.lt_of_lt_of_le hStartHi (Nat.sub_le _ _)⟩),
      fun at' hfs => (hfinNotSent at' hfs).elim, a28, a29.imp_right (fun old => old.trans hNow),
      inc, last, hframe inc hact, generation⟩
  · intro inc active reopened
    obtain ⟨state, passive, _⟩ := h.reopen_saved_sync inc (hback inc active) reopened
    exact ⟨state, passive, Or.inr (hReopen reopened)⟩
  · intro inc active finite
    obtain ⟨at_, before, floor⟩ := h.rto_floor inc (hback inc active) finite
    exact ⟨at_, before.trans hNow, floor⟩
  · intro inc active finite
    obtain ⟨at_, before, floor⟩ := h.persist_floor inc (hback inc active) finite
    exact ⟨at_, before.trans hNow, floor⟩
  · intro finite
    obtain ⟨helig, at_, before, bound⟩ := h.idle_positive_and_eligible finite
    refine ⟨?_, at_, before.trans hNow, bound⟩
    obtain ⟨hon, hka | hut⟩ := helig
    · exact ⟨hon, Or.inl ⟨hka.1, hka.2.1, hka.2.2.1, hka.2.2.2.1, rfl⟩⟩
    · refine ⟨hon, Or.inr ⟨hut.1, hut.2.1, hut.2.2.1, ?_, ?_⟩⟩
      · rintro ⟨_, _, hne⟩; exact hne rfl
      · rcases hut.2.2.2.2 with hlt | hka
        · have : row.send.una.val = row.send.max.val := by rw [hUnaIss, hMaxIss]
          omega
        · exact Or.inr hka
  · obtain ⟨i1, i2, i3, i4, i5⟩ := h.idle_deadlines_exact
    refine ⟨i1, i2, i3, fun hon => ?_,
      KaOwedDue.frame_send i5 rfl (fun _ => by rw [hMaxIss, hUnaIss]) rfl rfl rfl rfl hNow
        (ready := fun _ _ => rd)⟩
    obtain ⟨ika, iut⟩ := i4 hon
    refine ⟨?_, ?_⟩
    · rw [ika]; unfold keepAliveDeadline
      rcases hState with hs | hs <;> simp [hs]
    · rw [iut]; unfold userTimeoutDeadline
      rcases hState with hs | hs <;> simp [hs, hUnaIss, hMaxIss, Nat.lt_irrefl]
  · intro inc idx rx active received needed unanswered
    obtain ⟨closed, listen, syn, armed⟩ :=
      h.ack_deadline_armed inc idx rx (hback inc active) received needed unanswered
    refine ⟨closed, listen, syn, ?_⟩
    rcases armed with ⟨ack, _⟩ | ⟨ack, _, _⟩ | timer
    · exact Or.inl ⟨ack, hOwes⟩
    · exact Or.inl ⟨ack, hOwes⟩
    · exact Or.inr (Or.inr timer)

/-! ## 5. Retransmission-denied no-ACK fallback (`slotInv_denied_no_ack`) -/

/-- Clearing `owes` and any reached `persist` deadline after a denied
retransmission with no owed ACK preserves `SlotInv`. Outside SYN-SENT a reply the
log still owes is the <SYN,ACK> of a repeated passive SYN, alone in the queue
(`TcpProtoSpec.Replies.owedSynAck_count_le_one`): the first one after a crossing
SYN is exempt from the limit or goes with an ACK (`firstSynAckOwed`,
`TcpLayerTopRowReads.SynAckAckOwed`), and no <SYN,ACK> is owed after our FIN
(`beforeFin`). The row then holds the retry: `SynAckHeld`, the second alternative
of `owed_conn_replies` (ruling O).
`active_open_syn_due` and `zwp_armed` need no premise: the retransmit timer that
stays armed over the flight discharges them. -/
theorem slotInv_denied_no_ack (mem : memory.Memory M Bf Rn Rw Ow)
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row : conn.Conn Bf Rn} {wake : U64}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (h : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row)
    (noReset : row.reset = .None)
    (four : HasFourTuple row.state)
    (unaLtMax : row.send.una.val < row.send.max.val)
    (noAck : row.state ≠ .Closed → row.state ≠ .Listen → row.state ≠ .SynSent → row.ack_owed = false)
    (whenReached : row.timers.persist.val ≤ clk.val ∧ row.timers.persist.val < seq.FAR.val →
      wake.val = min row.timers.retransmit.val
        (min row.timers.ack.val (min row.timers.time_wait.val (min seq.FAR.val row.timers.idle.val))))
    (whenNotReached : ¬ (row.timers.persist.val ≤ clk.val ∧ row.timers.persist.val < seq.FAR.val) →
      wake = row.timers.wake)
    (rmiKeep : ∀ inc, RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row)
        { row with
          owes := false,
          incarnation.timers := { row.timers with
            persist := if row.timers.persist.val ≤ clk.val ∧ row.timers.persist.val < seq.FAR.val
              then seq.FAR else row.timers.persist,
            wake := wake } } inc)
    (rto : HasFourTuple row.state → row.ecn.timer_hold = false → row.send.una.val < row.send.max.val →
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∨
      row.timers.retransmit ≠ seq.FAR ∨ seq.FAR.val ≤ clk.val + max 1000 row.rtt.rto.val)
    (synUnheld : ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
      row.state = .SynSent → row.ecn.timer_hold = false)
    (firstSynAckOwed : ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
      (row.state = .SynReceived ∨ row.state = .FinWait1 ∨ row.state = .Closing) →
      row.send.una = row.send.iss → Reply.synAck ∈ owedReplies inc.agreed inc.proto →
      row.send_cold.first_syn_ack = conn.FirstSynAck.Owed →
      row.send.max = row.send.iss ∨ row.ack_owed = true)
    (beforeFin : ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
      row.state ≠ .TimeWait → Reply.synAck ∈ owedReplies inc.agreed inc.proto →
      ourFinSeq inc.proto = none)
    (blocked : TcpLayerTopStreamResendGate.R2Blocked row clk) :
    let reached : Prop := row.timers.persist.val ≤ clk.val ∧ row.timers.persist.val < seq.FAR.val
    SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i
      { row with
        owes := false,
        incarnation.timers := { row.timers with
          persist := if reached then seq.FAR else row.timers.persist,
          wake := wake } } := by
  dsimp only
  let reached : Prop := row.timers.persist.val ≤ clk.val ∧ row.timers.persist.val < seq.FAR.val
  let after : conn.Conn Bf Rn :=
    { row with
      owes := false,
      incarnation.timers := { row.timers with
        persist := if reached then seq.FAR else row.timers.persist,
        wake := wake } }
  have notClosed := TcpLayerTopTimersTickCalmIdle.ne_closed_of_ft four
  have notListen := TcpLayerTopTimersTickCalmIdle.ne_listen_of_ft four
  have hback : ∀ inc, ActiveAt deviceMtu laws cs l i after inc → ActiveAt deviceMtu laws cs l i row inc := fun inc ha =>
    TcpLayerTopTimersTickCalmIdle.activeAt_back' h ha rfl rfl
  have persistKept : after.timers.persist ≠ seq.FAR → after.timers.persist = row.timers.persist := by
    intro finite
    dsimp only [after] at finite ⊢
    by_cases hit : reached
    · simp only [ite_eq_left hit] at finite; exact (finite rfl).elim
    · simp only [ite_eq_right hit]
  have settled : after.timers.wake.val = min after.timers.retransmit.val
      (min after.timers.ack.val (min after.timers.time_wait.val
        (min after.timers.persist.val after.timers.idle.val))) := by
    dsimp only [after]
    by_cases hit : reached
    · simpa [hit] using whenReached hit
    · simpa only [hit, ↓reduceIte, whenNotReached hit] using h.timers_wake_eq
  have retransmitProgress {inc : Inc Msg} (live : ActiveAt deviceMtu laws cs l i row inc) :
      RowReadyOrDeferred after ∨ row.timers.retransmit ≠ seq.FAR ∨
        RtoProgressClock after clk := by
    cases hhold : row.ecn.timer_hold
    · exact (rto four hhold unaLtMax).imp Or.inr (fun armed => armed.imp id Or.inl)
    · by_cases far : row.timers.retransmit = seq.FAR
      · have notTw : row.state ≠ .TimeWait := fun tw =>
          (Nat.ne_of_lt unaLtMax) (congrArg UScalar.val (live.2.2.tw_una_max tw))
        exact Or.inr (Or.inr (h.row_ecn_hold_clock.rto_progress four notTw hhold far))
      · exact Or.inr (Or.inl far)
  refine
    { row_now_le := h.row_now_le
      row_ecn_hold_clock := h.row_ecn_hold_clock
      row_fresh_isn := h.row_fresh_isn
      reports_owed_sound := h.reports_owed_sound
      advice_owed_sound := h.advice_owed_sound
      cold_mask_sound := h.cold_mask_sound
      live_no_reset := h.live_no_reset
      live_no_close_report := h.live_no_close_report
      est_fin_none := h.est_fin_none
      est_recv_fin := h.est_recv_fin
      closed_fin_none := h.closed_fin_none
      iss_lt := h.iss_lt
      rx_shift_eq := h.rx_shift_eq
      retrans_limits_wf := h.retrans_limits_wf
      next_rtt_default := h.next_rtt_default
      syn_una_iss_sync := h.syn_una_iss_sync
      ts_offset_sync := h.ts_offset_sync
      receive_shift_sync := h.receive_shift_sync
      pre_sync_clean := h.pre_sync_clean
      send_max_le_buf := h.send_max_le_buf
      slot_wf := ?_
      reopen_saved_sync := fun inc ha => h.reopen_saved_sync inc (hback inc ha)
      rto_floor := fun inc ha => h.rto_floor inc (hback inc ha)
      persist_floor := fun inc ha finite => by
        have kept := persistKept finite
        obtain ⟨at_, before, fl⟩ := h.persist_floor inc (hback inc ha) (by rw [← kept]; exact finite)
        exact ⟨at_, before, by rw [kept]; exact fl⟩
      persist_at_una := fun inc ha finite => by
        have kept := persistKept finite
        exact (h.persist_at_una inc (hback inc ha) (by rw [← kept]; exact finite)).imp_right
          fun ⟨st, bd⟩ => ⟨st, by rw [kept]; exact bd⟩
      time_wait_exact := fun inc ha => h.time_wait_exact inc (hback inc ha)
      time_wait_only := h.time_wait_only
      user_timeout_valid := h.user_timeout_valid
      idle_positive_and_eligible := h.idle_positive_and_eligible
      idle_deadlines_exact := by
        obtain ⟨i1, i2, i3, i4, _⟩ := h.idle_deadlines_exact
        exact ⟨i1, i2, i3, i4, fun _ none =>
          (Nat.ne_of_lt unaLtMax (congrArg UScalar.val none).symm).elim⟩
      rtt_min_floor := h.rtt_min_floor
      timers_wake_eq := settled
      owed_conn_replies := fun inc ha owed => by
        have live := hback inc ha
        rcases retransmitProgress live with ready | timerOrClock
        · exact Or.inl ready
        by_cases hss : row.state = .SynSent
        · exfalso
          have noPeer := TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent hss live.2.2
          have member := List.mem_of_getLast? live.2.1
          obtain ⟨net, _, _, trace⟩ :=
            (reads.1 (slotRecordId i row) live.2.2.in_names).2.2.2.2.2.2.2.2 inc member
          obtain ⟨_, _, _, _, _, _, _, _, _, _, events⟩ := trace.2.2.2.2.1
          cases replies : owedReplies inc.agreed inc.proto with
          | nil => exact owed replies
          | cons reply rest =>
            have inReplies : reply ∈ owedReplies inc.agreed inc.proto := by rw [replies]; simp
            obtain ⟨reset, rfl⟩ := TcpLayerTopHandshakeSynSentOwed.owedReplies_rst_of_peerSyn_none
              net (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed inc.proto events noPeer reply inReplies
            exact live.2.2.no_owed_rst reset inReplies
        · -- The denied SYN,ACK with no ACK owed: the row holds the retry (`SynAckHeld`).
          right
          have hnoAck := noAck notClosed notListen hss
          have onlySynAck : ∀ q ∈ owedReplies inc.agreed inc.proto,
              q = Reply.synAck ∧ row.send.next = row.send.iss := by
            intro q member
            rcases live.2.2.owed_sync four q member with ⟨_, _, ack, _⟩ | ⟨_, ack, -⟩ | ⟨isSynAck, init⟩
            · rw [hnoAck] at ack; cases ack
            · rw [hnoAck] at ack; cases ack
            · exact ⟨isSynAck, init⟩
          have single : owedReplies inc.agreed inc.proto = [Reply.synAck] := by
            have memberInc := List.mem_of_getLast? live.2.1
            obtain ⟨net, _, _, trace⟩ :=
              (reads.1 (slotRecordId i row) live.2.2.in_names).2.2.2.2.2.2.2.2 inc memberInc
            obtain ⟨_, _, _, _, _, _, _, _, _, _, events⟩ := trace.2.2.2.2.1
            exact TcpLayerTopInv.eq_synAck_of_count (fun q member => (onlySynAck q member).1) owed
              (TcpProtoSpec.Replies.owedSynAck_count_le_one inc.proto events)
          have member : Reply.synAck ∈ owedReplies inc.agreed inc.proto := by
            rw [single]; exact List.mem_cons_self
          have init : row.send.next = row.send.iss := (onlySynAck _ member).2
          have bounds := h.slot_wf.connected
          obtain ⟨_, issUna, unaNext, _⟩ := bounds four
          have hui : row.send.una = row.send.iss := UScalar.eq_of_val_eq (by
            have hv := congrArg UScalar.val init
            omega)
          have hst : row.state = .SynReceived ∨ row.state = .FinWait1 ∨
              row.state = .Closing := by
            rcases (h.syn_una_iss_sync four).2 hui with st | st
            · exact absurd st hss
            · exact st
          have notTw : row.state ≠ .TimeWait := by
            intro tw
            rcases hst with st | st | st <;> (rw [tw] at st; cases st)
          -- In FIN-WAIT-1 and CLOSING the FIN has gone, and no SYN,ACK is owed after it.
          have received : row.state = .SynReceived := by
            rcases hst with st | later
            · exact st
            · exfalso
              have notQueued := live.2.2.syn_unacked_fin_sent four hui later
              have notNone := live.2.2.fin_in_closing (by
                rcases later with st | st
                · exact Or.inl st
                · exact Or.inr (Or.inr (Or.inl st)))
              have finNone := beforeFin inc live.2.1 notTw member
              cases fin : row.send.fin with
              | None => exact notNone fin
              | Queued => exact notQueued fin
              | Sent at' =>
                have sentSeq := (live.2.2.fin_sent_iff four).1 at' fin
                rw [finNone] at sentSeq
                cases sentSeq
          have gone : row.send_cold.first_syn_ack = conn.FirstSynAck.Gone := by
            cases mark : row.send_cold.first_syn_ack with
            | Gone => rfl
            | Owed =>
              exfalso
              rcases firstSynAckOwed inc live.2.1 hst hui member mark with sent | ack
              · have hv := congrArg UScalar.val sent
                omega
              · rw [hnoAck] at ack; cases ack
          exact ⟨single, received, hui, init, hui ▸ unaLtMax, gone, hnoAck,
            blocked.frame rfl rfl rfl rfl, timerOrClock⟩
      active_open_syn_due := fun inc ha syn _ =>
        (rto four (synUnheld inc (hback inc ha).2.1 syn) unaLtMax).imp
          (fun deferred => Or.inr deferred) (fun armed => ⟨unaLtMax, armed⟩)
      ack_deadline_armed := fun inc idx rx ha hrx hn hno => by
        obtain ⟨closed, listen, syn, armed⟩ := h.ack_deadline_armed inc idx rx (hback inc ha) hrx hn hno
        have hnoAck := noAck closed listen syn
        refine ⟨closed, listen, syn, ?_⟩
        rcases armed with ⟨ack, _⟩ | ⟨ack, _, _⟩ | timer
        · rw [hnoAck] at ack; cases ack
        · rw [hnoAck] at ack; cases ack
        · exact Or.inr (Or.inr timer)
      unacked_rto_armed := fun inc t0 ha _ => ⟨unaLtMax, retransmitProgress (hback inc ha)⟩
      unacked_retransmit_armed := fun inc ha hlt => by
        rcases h.unacked_retransmit_armed inc (hback inc ha) hlt with a | b | d
        · exact Or.inl a
        · exact Or.inr (Or.inl b)
        · exact Or.inr (Or.inr d)
      zwp_armed := fun inc _ ha _ buffered => by
        exact ⟨fun _ => (retransmitProgress (hback inc ha)).imp id
            (fun armed => Or.inr (armed.imp (fun r => ⟨unaLtMax, r⟩) id)),
          fun _ => retransmitProgress (hback inc ha)⟩
      fin_queued_progress := fun _ _ _ => Or.inr (Or.inl unaLtMax)
      fin_queued_ready := fun _ _ _ hsame _ _ => (Nat.ne_of_lt unaLtMax (congrArg UScalar.val hsame)).elim
      text_kept := fun _ _ => .of_flight (fun hsame => (Nat.ne_of_lt unaLtMax (congrArg UScalar.val hsame)).elim)
      resend_kept := fun inc ha =>
        have held := Or.inr (blocked.frame rfl rfl rfl rfl)
        have kept := h.resend_kept inc (hback inc ha)
        .of_owed ⟨fun _ _ _ _ => held, fun _ _ => held⟩
          (kept.back.imp_right fun back => ⟨back.next, back.out, back.rxt, back.stamps, back.probe⟩)
          ⟨kept.stamps.come, kept.stamps.over⟩
      unsent_progress := fun _ _ _ _ _ hsame => (Nat.ne_of_lt unaLtMax (congrArg UScalar.val hsame)).elim
      pending_reset_tracked := fun reset => (reset noReset).elim
      pending_report_pullable := fun inc ha => h.pending_report_pullable inc (hback inc ha) }
  have h1 := h.slot_wf.recv_ring
  have h2 := h.slot_wf.send_ring
  have bounds := h.slot_wf.connected
  refine { h.slot_wf with
      closed := fun hc => (notClosed hc).elim
      listener := fun hl => (notListen hl).elim
      connected := ?_ }
  intro ft
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
    a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
    inc, last, matched, generation⟩ := bounds ft
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
    a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
    inc, last, rmiKeep inc matched, generation⟩

#print axioms slotInv_seat_syn_iss
#print axioms slotInv_denied_no_ack
end TcpLayerTopTimersOfferRow
