import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.RestoreSlot
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Resumed
import TcpLayer.Lemmas.Handshake.SynRecv.Resumed
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitRtoWaiting
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutBackoffEstimate
import TcpLayer.Lemmas.Timers.Tick.Return.Rows
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Inv.TopInv.RowClauses.Frame

/-! # Phase 4 (`TcpLayerTopTimersTickReturnTwSlot`): the slot facts of the restored TIME-WAIT row

An R2 return of a SYN-RECEIVED row reopened from TIME-WAIT leaves in the slot
`restoredRow X saved mask` (`TcpLayerTopHandshakeSynRecvEndNextResumed.restoredRow`): the row
`restore_time_wait` makes from the row `X` with the R1 marks, `X` being the row `idle_due`
kept (`rI`) with R1 advised, negative advice owed and the R1 reports (`twOf`).

* `restored_match`: the restored row matches the resumed TIME-WAIT log (`RowMatchesInc`),
  from `rI`'s match (`restoredRow_match`, then `rmi_r1` for the R1 marks).
* `slotInv_restored`: its slot facts (`SlotInv`), from `rI`'s and the saved TIME-WAIT state
  (`SavedTw`), through `TcpLayerTopHandshakeSynRecvEndNextRestoreSlot`'s per-field lemmas.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopHandshakeSynRecvEndNextDefs (SlotWf)
open TcpLayerTopTimersTickReturnRows (r1Reports)
open TcpLayerTopTimersTickReturnRun (R1Hit R1Marked)
open TcpLayerTopHandshakeSynRecvResumed (resumedNext)
open TcpLayerTopHandshakeSynRecvEndNextResumed (SavedTw restoredRow restoredRow_match)
open TcpLayerTopHandshakeSynRecvEndNextRestoreSlot (restoredRow_slotWf restoredRow_timers
  restoredRow_due restoredRow_rows restoredRow_receive_shift)

set_option autoImplicit false

namespace TcpLayerTopTimersTickReturnTwSlot

section

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- The row an R2 return leaves in TIME-WAIT, with the live R1 reports. -/
abbrev twOf (rI : conn.Conn Bf Rn) (saved : conn.Incarnation) (mask : U8) :
    conn.Conn Bf Rn :=
  { restoredRow rI saved mask with
    incarnation.retrans.r1_advised := true,
    incarnation.retrans.negative_advice_owed := true,
    reports := r1Reports rI }

/-- The native restored row carries the reports and advice from the R1 mark. -/
theorem twOf_of_marked {rI rowR1 : conn.Conn Bf Rn} {now : U64}
    (saved : conn.Incarnation) (mask : U8) (marked : R1Marked rI rowR1 now)
    (hit : R1Hit rI now) :
    restoredRow rowR1 saved mask = twOf rI saved mask := by
  rw [marked.1 hit]
  rfl

private theorem saved_una_eq_max {row : conn.Conn Bf Rn} {inc prev : Inc Msg}
    {saved : conn.Incarnation} (hsv : SavedTw laws config key row inc prev saved) :
    saved.send.una = saved.send.max := by
  unfold SavedTw ReopenBody at hsv
  dsimp only at hsv
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    una, _⟩ := hsv
  exact una

/-- The restored row matches the resumed TIME-WAIT log. -/
theorem restored_match {l l' : List (CallsEv Msg)} {nm : Nat} {rI : conn.Conn Bf Rn}
    {inc prev : Inc Msg} (saved : conn.Incarnation) (mask : U8)
    (hsv : SavedTw laws config key rI inc prev saved)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm rI inc)
    (hst : rI.state = .SynReceived)
    (y : Rx) (my : RecvMore) (hlast : prev.log.getLast? = some (.entry (.received y my)))
    (hcarry : ∃ z mz, inc.carried = reopenCarried prev.log z mz)
    (hpending : NoPendingEndpointObligations tcpEndpointConfig (resumedNext prev inc).agreed
      (entries (resumedNext prev inc).log) (resumedNext prev inc).start.isReopened)
    (hnames : nm ∈ names (toHostLog l'))
    (hpath : ∀ e ∈ prev.proto.dropLast, ∀ t n,
      (e = .pathMtuReduced t n ∨ e = .pathMtuConfirmed t n) → TcpProtoSpec.fixedHeaderLen + 12 ≤ n)
    (hrx_t : ∀ r ∈ rxs prev.proto.dropLast, r.t ≤ rI.now.val)
    (hka_t : ∀ t0, lastKeepAliveTime prev.agreed prev.proto.dropLast = some t0 → t0 ≤ rI.now.val) :
    RowMatchesInc (bufLaw laws) (runsLaw laws) l' nm (twOf rI saved mask)
      (resumedNext prev inc) := by
  have h0 := restoredRow_match (l' := l') saved mask hsv hm hst y my hlast
    hcarry hpending hnames hpath hrx_t hka_t
  refine TcpLayerTopTimersTickReturnRows.rmi_r1 h0 (fun _ h => ?_) true true (r1Reports rI) mask
  change saved.send.una.val < saved.send.max.val at h
  rw [saved_una_eq_max hsv] at h
  exact (Nat.lt_irrefl _) h

/-- **The slot facts of the restored TIME-WAIT row.** -/
theorem slotInv_restored {s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l l' : List (CallsEv Msg)} {clk : U64} {ro ao ro' ao' : Bool} {i : Usize}
    {rI : conn.Conn Bf Rn} {inc prev : Inc Msg} {saved : conn.Incarnation} {mask : U8}
    (hI : SlotInv laws config key cs l clk ro ao i rI)
    (hst : rI.state = .SynReceived)
    (hsv : SavedTw laws config key rI inc prev saved)
    (y : Rx) (my : RecvMore) (hlast : prev.log.getLast? = some (.entry (.received y my)))
    (hnoProbe : saved.keep_alive_owed = .No)
    (hmask : (mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 → (rI.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0)
    (hcold : ColdMaskSound (twOf rI saved mask))
    (hnow : rI.now.val ≤ s'.clock.val)
    (hro : ro' = false → (twOf rI saved mask).reports.pending = false)
    (hao : ao' = false → (twOf rI saved mask).retrans.negative_advice_owed = false)
    (hlastN : (cs' (slotRecordId i rI)).getLast? = some (resumedNext prev inc))
    (hm' : RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId i rI)
      (twOf rI saved mask) (resumedNext prev inc)) :
    SlotInv laws config key cs' l' s'.clock ro' ao' i (twOf rI saved mask) := by
  set X := twOf rI saved mask with hX_def
  have hid : slotRecordId i X = slotRecordId i rI := rfl
  have hft : HasFourTuple rI.state := by rw [hst]; trivial
  have hsv' := hsv
  unfold SavedTw at hsv'
  obtain ⟨_, _, _, _, _, _, howedR, _, _, _, _, _, _, _, s15, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, s83, s84, _, _, hnoack, _, _, hsh1, hsh2, hka, hut, _, _, _,
    _, _, _, _, _, _, _, _, savedEnds, savedWf, _⟩ := hsv'
  obtain ⟨at', hfin, _, _⟩ := s15
  obtain ⟨hrt, hpe, hid0, hutR, htwe, hidle, hwake⟩ :=
    restoredRow_timers saved mask hsv y my hlast hnoProbe
  obtain ⟨dOwed, dAck, dRto, dFin⟩ := restoredRow_due (s' := s') (l := l') (nm := slotRecordId i rI)
    saved mask hsv y my hlast howedR hnoack
  obtain ⟨rNC, rNS, rNL, rTW, _, rSyn, rPre, rSmb, rLen⟩ := restoredRow_rows saved mask hsv hmask
  have hmBase : RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId i rI)
      (restoredRow rI saved mask) (resumedNext prev inc) := by
    refine TcpLayerTopTimersTickReturnRows.rmi_r1 (r := X) hm' (fun _ h => ?_)
      rI.retrans.r1_advised rI.retrans.negative_advice_owed rI.reports mask
    change saved.send.una.val < saved.send.max.val at h
    rw [saved_una_eq_max hsv] at h
    exact (Nat.lt_irrefl _) h
  have hwf := restoredRow_slotWf (last := (cs (slotRecordId i rI)).getLast?) (l := l) (l' := l')
    (nm := slotRecordId i rI) saved mask hsv hst hI.slot_wf hmBase ⟨hsh1, hsh2⟩ hka hut
    hI.rtt_min_floor.2 (TcpLayerSackInv.runs_clear_inv (runsLaw laws) rI.sacked _ _ _ rfl)
  have hact : ∀ inc', ActiveAt laws cs' l' i X inc' → inc' = resumedNext prev inc := by
    intro inc' ha
    have h2 := ha.2.1
    rw [hid, hlastN] at h2
    exact (Option.some.inj h2).symm
  have hreset : X.reset = conn.Reset.None :=
    hI.live_no_reset (by rw [hst]; exact fun h0 => by cases h0)
  refine
    { row_now_le := hnow
      row_ecn_hold_clock := EcnHoldClock.of_time_wait rfl
      row_fresh_isn := FreshIsnClock.of_time_wait rfl
      reports_owed_sound := hro
      advice_owed_sound := hao
      toRowClauses := hI.toRowClauses.frame [.coldMask, .coldTx, .coldRx, .state, .reset,
          .closeReport, .sendFin, .sendUna, .sendIss, .sendMax, .sendLen, .recvFin, .recvNext,
          .recvEdge, .recvLen, .r2Syn, .tsOffset, .receiveShift, .scaling, .earlyLen,
          .offerTimestamps, .activeTsOffer, .stamps]
        (by row_same <;> first | (exact savedEnds) | (rfl))
        (by
          row_rest
          case coldMaskSound =>
            exact hcold
          case liveNoReset =>
            exact fun _ => hreset
          case liveNoCloseReport =>
            exact fun _ => by
              show (r1Reports rI).close = conn.CloseReport.None
              rw [TcpLayerTopTimersTickReturnRows.r1Reports_close]
              exact hI.live_no_close_report (by rw [hst]; exact fun h0 => by cases h0)
          case estFinNone =>
            exact fun established => by cases established
          case estRecvFin =>
            exact fun established => by cases established
          case retransLimitsWf =>
            exact savedWf.r2_syn_ms
          case synUnaIssSync =>
            exact fun _ => rSyn
          case tsOffsetSync =>
            exact fun _ hmay => by
              change saved.send_cold.ts_offset.val = _
              rw [show X.ends = rI.ends from savedEnds]
              exact s83 (hmay.stamps rNS)
          case receiveShiftSync =>
            exact fun _ => restoredRow_receive_shift (row := rI) saved mask s84
          case preSyncClean =>
            exact rPre
          case sendMaxLeBuf =>
            exact fun _ => rSmb)
      slot_wf := ?_
      reopen_saved_sync := fun _ _ h => by cases h
      rto_floor := fun _ _ h => absurd hrt h
      persist_floor := fun _ _ h => absurd hpe h
      persist_at_una := fun _ _ h => absurd hpe h
      time_wait_exact := fun inc' ha _ => by
        obtain rfl := hact inc' ha
        exact htwe
      time_wait_only := fun h => (rTW h.1).elim
      user_timeout_valid := fun h => absurd hutR h
      idle_positive_and_eligible := fun h => absurd hid0 h
      idle_deadlines_exact := hidle
      rtt_min_floor := by
        change 1000 ≤ saved.rtt_config.minimum.val ∧ _
        exact ⟨by rw [savedWf.rtt_config]; decide, savedWf.rtt_config⟩
      timers_wake_eq := hwake
      owed_conn_replies := fun inc' ha h => by
        obtain rfl := hact inc' ha
        exact dOwed h
      active_open_syn_due := fun _ _ h => absurd h rNS
      ack_deadline_armed := fun inc' idx rx ha => by
        obtain rfl := hact inc' ha
        exact dAck idx rx
      unacked_rto_armed := fun inc' t0 ha => by
        obtain rfl := hact inc' ha
        exact fun h => let ⟨a, b⟩ := dRto t0 h; ⟨a, b.imp id (fun c => c.imp id Or.inl)⟩
      unacked_retransmit_armed := fun _ _ h => by
        change saved.send.una.val < saved.send.max.val at h
        rw [saved_una_eq_max hsv] at h
        exact absurd h (Nat.lt_irrefl _)
      zwp_armed := fun _ _ _ _ h => absurd h rLen
      fin_queued_progress := fun inc' ha => by
        obtain rfl := hact inc' ha
        exact dFin
      fin_queued_ready := fun _ _ h => by
        have h' : saved.send.fin = conn.Fin.Queued := h
        rw [hfin] at h'
        cases h'
      unsent_progress := fun _ _ _ _ h => absurd h rLen
      pending_reset_tracked := fun h => absurd hreset h
      pending_report_pullable := fun inc' ha h => by
        obtain rfl := hact inc' ha
        exact absurd hm'.no_pending_obl h }
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, _, _, hF⟩ := hwf
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, fun h => absurd h rNC,
    fun h => absurd h rNL, fun hft' => ?_⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, _, _, _, hg⟩ := hF hft'
  exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, resumedNext prev inc, hlastN, hm', hg⟩

end

end TcpLayerTopTimersTickReturnTwSlot
