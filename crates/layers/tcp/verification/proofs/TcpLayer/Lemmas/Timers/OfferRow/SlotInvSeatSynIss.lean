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
import TcpLayer.Lemmas.NothingLeft.RowAcked
import TcpLayer.Inv.TopInv.RowDefs.WindowWaitsOpening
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
import TcpLayer.Lemmas.Timers.UserTimeoutSeat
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

/-- `seat_syn_iss` + `now := eff` keeps `SlotInv`, given what it keeps of the row and its slot (`clauses`, `slot`). -/
theorem slotInv_seat_syn_iss {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : RowPlaces} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row seated : conn.Conn Bf Rn}
    {start eff micros : U64}
    (h : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row)
    (hOwes : row.owes = true)
    (hState : row.state = .SynSent ∨ row.state = .SynReceived)
    (hMaxIss : row.send.max = row.send.iss)
    (hClk : clk.val ≤ eff.val)
    (hReopen : row.reopen.from_tw = true →
      lt32 (UInt32.ofNat ((row.reopen.prev_max.val - 1) % 4294967296))
        (UInt32.ofNat start.val) = true)
    (finUnsent : ∀ at', row.send.fin ≠ .Sent at')
    (hEq : seated = { row with
      now := eff,
      incarnation.send := { row.incarnation.send with
        iss := start, una := start, next := start, max := start, wl2 := start },
      incarnation.congestion := { row.incarnation.congestion with recover := start },
      incarnation.isn := conn.Isn.Seated,
      incarnation.isn_chosen_at := TcpEffect.isnTime eff micros,
      incarnation.send_cold :=
        if row.incarnation.send_cold.urgent_active then
          { row.incarnation.send_cold with
            urgent := core.num.U64.saturating_add
              (core.num.U64.saturating_add start 1#u64)
              (core.num.U64.saturating_sub row.incarnation.send_cold.urgent
                (core.num.U64.saturating_add row.incarnation.send.iss 1#u64)) }
        else row.incarnation.send_cold })
    (clauses : RowClauses laws config key seated)
    (slot : RowSlotWf deviceMtu laws config (cs (slotRecordId i row)).getLast? l (slotRecordId i row) seated)
    (hFresh : row.reopen.from_tw = false → FreshIssSelected key seated) :
    SlotInv laws config key cookieKey deviceMtu cs l eff ro ao i seated := by
  have four : HasFourTuple row.state := by
    rcases hState with hs | hs <;> rw [hs] <;> trivial
  have hUnaIss : row.send.una = row.send.iss := (h.syn_una_iss_sync four).1 hState
  have hNow : row.now.val ≤ eff.val := h.row_now_le.trans hClk
  have hback : ∀ inc, ActiveAt deviceMtu laws cs l i seated inc → ActiveAt deviceMtu laws cs l i row inc := fun inc ha =>
    TcpLayerTopTimersTickCalmIdle.activeAt_back' h ha (by rw [hEq]) (by rw [hEq])
  have rd : RowReadyOrDeferred seated := Or.inl (by rw [hEq]; exact hOwes)
  subst hEq
  refine
    { h with
      toRowClauses := clauses
      slot_wf := slot
      row_now_le := Nat.le_refl _
      row_ecn_hold_clock := h.row_ecn_hold_clock.of_frame rfl id rfl hClk (now := hNow)
      row_fresh_isn := fun f _ _ => ⟨hFresh f, TcpEffect.isnTime_ms ..⟩
      reopen_saved_sync := ?_
      rto_floor := ?_
      persist_floor := ?_
      persist_at_una := fun inc ha finite => (h.persist_at_una inc (hback inc ha) finite).imp
        (fun rest => ⟨rfl, rest.2.mono le_rfl (Nat.sub_self start.val ▸ Nat.zero_le _) rfl fun at_ sent =>
          (finUnsent at_ sent).elim⟩) (·.trans (Nat.add_le_add_right hClk 1))
      time_wait_exact := fun _ _ htw => by rcases hState with hs | hs <;> rw [hs] at htw <;> cases htw
      user_timeout_valid := fun hne => by
        obtain ⟨u1, u2, u3⟩ := h.user_timeout_valid hne
        refine ⟨u1, u2, ?_⟩
        exact u3.imp_left ((undelivered_seatedAt hUnaIss hMaxIss start).trans ·)
      idle_positive_and_eligible := ?_
      idle_deadlines_exact := ?_
      owed_conn_replies := fun _ _ _ => Or.inl rd
      active_open_syn_due := fun _ _ _ _ => Or.inl rd
      ack_deadline_armed := ?_
      unacked_rto_armed := fun inc t0 active hout => by
        have hlt := (h.unacked_rto_armed inc t0 (hback inc active) hout).1
        have : row.send.una.val = row.send.max.val := by rw [hUnaIss, hMaxIss]
        omega
      unacked_retransmit_armed := fun _ _ hlt => (Nat.lt_irrefl start.val hlt).elim
      window_waits := fun inc active => .of_opening active.2.2 (.inr hState) (h.window_waits inc (hback inc active)).opening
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
      · exact hut.2.2.2.2.imp_left ((undelivered_seatedAt hUnaIss hMaxIss start).trans ·)
  · obtain ⟨i1, i2, i3, i4, i5⟩ := h.idle_deadlines_exact
    refine ⟨i1, i2, i3, fun hon => ?_,
      KaOwedDue.frame_send i5 rfl (fun _ => by rw [hMaxIss, hUnaIss]) rfl rfl rfl rfl hNow
        (ready := fun _ _ => rd)⟩
    obtain ⟨ika, iut⟩ := i4 hon
    refine ⟨?_, ?_⟩
    · rw [ika]; unfold keepAliveDeadline
      rcases hState with hs | hs <;> simp [hs]
    · have wf := h.slot_wf.connected four
      have hNextIss : row.send.next = row.send.iss := UScalar.eq_of_val_eq (Nat.le_antisymm
        (wf.next_le_max.trans_eq (congrArg UScalar.val hMaxIss)) (wf.iss_le_una.trans wf.una_le_next))
      exact iut.trans (userTimeoutDeadline_seatedAt hUnaIss hNextIss hMaxIss start).symm
  · intro inc idx rx active received needed unanswered
    obtain ⟨closed, listen, syn, armed⟩ :=
      h.ack_deadline_armed inc idx rx (hback inc active) received needed unanswered
    refine ⟨closed, listen, syn, ?_⟩
    rcases armed with ⟨ack, _⟩ | ⟨ack, _, _⟩ | timer
    · exact Or.inl ⟨ack, hOwes⟩
    · exact Or.inl ⟨ack, hOwes⟩
    · exact Or.inr (Or.inr timer)

/-! ## 5. Retransmission-denied no-ACK fallback (`slotInv_denied_no_ack`) -/

/-- A denied send that stops a persist timer which has run out leaves the wake time at the earliest timer. -/
theorem settled_of_denied {row : conn.Conn Bf Rn} {clk wake : U64}
    (settled : row.timers.wake.val = min row.timers.retransmit.val (min row.timers.ack.val
      (min row.timers.time_wait.val (min row.timers.persist.val row.timers.idle.val))))
    (whenReached : row.timers.persist.val ≤ clk.val ∧ row.timers.persist.val < seq.FAR.val →
      wake.val = min row.timers.retransmit.val
        (min row.timers.ack.val (min row.timers.time_wait.val (min seq.FAR.val row.timers.idle.val))))
    (whenNotReached : ¬ (row.timers.persist.val ≤ clk.val ∧ row.timers.persist.val < seq.FAR.val) →
      wake = row.timers.wake) :
    wake.val = min row.timers.retransmit.val (min row.timers.ack.val (min row.timers.time_wait.val
      (min (if row.timers.persist.val ≤ clk.val ∧ row.timers.persist.val < seq.FAR.val then seq.FAR
        else row.timers.persist).val row.timers.idle.val))) := by
  by_cases hit : row.timers.persist.val ≤ clk.val ∧ row.timers.persist.val < seq.FAR.val
  · simpa [hit] using whenReached hit
  · simpa only [hit, ↓reduceIte, whenNotReached hit] using settled

/-- What R2 keeps from going again waits, though the row owes nothing. -/
theorem resendKept_denied {row : conn.Conn Bf Rn} {inc : Inc Msg} {clk persist wake : U64} (kept : ResendKept row inc clk)
    (blocked : TcpLayerTopStreamResendGate.R2Blocked row clk) :
    ResendKept { row with owes := false, incarnation.timers := { row.timers with persist := persist, wake := wake } } inc clk :=
  have held := Or.inr (blocked.frame rfl rfl rfl rfl)
  .of_owed ⟨fun _ _ _ _ => held, fun _ _ => held⟩
    (kept.back.imp_right fun back => ⟨back.next, back.out, back.rxt, back.stamps, back.probe⟩)
    ⟨kept.stamps.come, kept.stamps.over⟩

/-- Clearing `owes` and any reached `persist` deadline after a denied
retransmission with no owed ACK preserves `SlotInv`. Outside SYN-SENT a reply the
log still owes is the <SYN,ACK> of a repeated passive SYN, alone in the queue
(`TcpProtoSpec.Replies.owedSynAck_count_le_one`): the first one after a crossing
SYN is exempt from the limit or goes with an ACK (`firstSynAckOwed`,
`TcpLayerTopRowReads.SynAckAckOwed`), and no <SYN,ACK> is owed after our FIN
(`beforeFin`). The row then holds the retry: `SynAckHeld`, the second alternative
of `owed_conn_replies` (ruling O).
`active_open_syn_due` needs no premise: the retransmit timer that
stays armed over the flight discharges it. -/
theorem slotInv_denied_no_ack (mem : memory.Memory M Bf Rn Rw Ow)
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row : conn.Conn Bf Rn} {wake : U64}
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (h : SlotInv laws (config.places (slotRecordId i row)) key cookieKey deviceMtu cs l clk ro ao i row)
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
    SlotInv laws (config.places (slotRecordId i row)) key cookieKey deviceMtu cs l clk ro ao i
      { row with
        owes := false,
        incarnation.timers := { row.timers with
          persist := if reached then seq.FAR else row.timers.persist,
          wake := wake } } := by
  dsimp only
  have settled := settled_of_denied h.timers_wake_eq whenReached whenNotReached
  have timer : (if row.timers.persist.val ≤ clk.val ∧ row.timers.persist.val < seq.FAR.val then seq.FAR
      else row.timers.persist) = row.timers.persist ∨
      (if row.timers.persist.val ≤ clk.val ∧ row.timers.persist.val < seq.FAR.val then seq.FAR
        else row.timers.persist) = seq.FAR := by
    split
    · exact .inr rfl
    · exact .inl rfl
  generalize (if row.timers.persist.val ≤ clk.val ∧ row.timers.persist.val < seq.FAR.val then seq.FAR
    else row.timers.persist) = persist at rmiKeep settled timer ⊢
  let after : conn.Conn Bf Rn :=
    { row with owes := false, incarnation.timers := { row.timers with persist := persist, wake := wake } }
  have notClosed := TcpLayerTopTimersTickCalmIdle.ne_closed_of_ft four
  have notListen := TcpLayerTopTimersTickCalmIdle.ne_listen_of_ft four
  have hback : ∀ inc, ActiveAt deviceMtu laws cs l i after inc → ActiveAt deviceMtu laws cs l i row inc := fun inc ha =>
    TcpLayerTopTimersTickCalmIdle.activeAt_back' h ha rfl rfl
  have persistKept : after.timers.persist ≠ seq.FAR → after.timers.persist = row.timers.persist := timer.resolve_right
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
  exact
    { h with
      slot_wf := slotWf_held mem h.slot_wf notClosed notListen rmiKeep
      reopen_saved_sync := fun inc ha => h.reopen_saved_sync inc (hback inc ha)
      rto_floor := fun inc ha => h.rto_floor inc (hback inc ha)
      persist_floor := fun inc ha finite => by
        have kept := persistKept finite
        obtain ⟨at_, before, fl⟩ := h.persist_floor inc (hback inc ha) (by rw [← kept]; exact finite)
        exact ⟨at_, before, by rw [kept]; exact fl⟩
      persist_at_una := fun inc ha finite => by
        have kept := persistKept finite
        exact (h.persist_at_una inc (hback inc ha) (by rw [← kept]; exact finite)).imp_right fun soon => by
          rw [kept]; exact soon
      time_wait_exact := fun inc ha => h.time_wait_exact inc (hback inc ha)
      idle_deadlines_exact := by
        obtain ⟨i1, i2, i3, i4, _⟩ := h.idle_deadlines_exact
        exact ⟨i1, i2, i3, i4, fun _ none =>
          (Nat.ne_of_lt unaLtMax (congrArg UScalar.val none).symm).elim⟩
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
              net (tcpLocalConfigOf (config.receive_bytes (slotRecordId i row)) deviceMtu key) inc.agreed inc.proto events noPeer reply inReplies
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
      window_waits := fun inc ha =>
        .of_flight (hback inc ha).2.2 four (h.slot_wf.connected four) unaLtMax
          fun opens => timer.elim (·.trans ((h.window_waits inc (hback inc ha)).opening opens)) id
      fin_queued_progress := fun _ _ _ => Or.inr (Or.inl unaLtMax)
      fin_queued_ready := fun _ _ _ hsame _ _ => (Nat.ne_of_lt unaLtMax (congrArg UScalar.val hsame)).elim
      text_kept := fun _ _ => .of_flight (fun hsame => (Nat.ne_of_lt unaLtMax (congrArg UScalar.val hsame)).elim)
      resend_kept := fun inc ha =>
        resendKept_denied (h.resend_kept inc (hback inc ha)) blocked
      unsent_progress := fun _ _ _ _ _ hsame => (Nat.ne_of_lt unaLtMax (congrArg UScalar.val hsame)).elim
      pending_reset_tracked := fun reset => (reset noReset).elim
      pending_report_pullable := fun inc ha => h.pending_report_pullable inc (hback inc ha) }

#print axioms slotInv_seat_syn_iss
#print axioms slotInv_denied_no_ack
end TcpLayerTopTimersOfferRow
