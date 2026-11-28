import TcpLayerTopCloseArriveClosingDue
import TcpLayerTopCloseArriveClosingDueClose
import TcpLayerTopCloseArriveClosingDueSurvive
import TcpLayerTopCloseArriveClosingTick
import TcpLayerTopCloseArriveOpenDueClose
import TcpLayerTopCloseArrivePeerFinDue
import TcpLayerTopCloseArrivePeerFinInputs
import TcpLayerTopDataCloseDueCompose
import TcpLayerTopHandshakeSynSentDuePlus
import TcpLayerTopRowsInvPlusClose
import TcpLayerTopTimersTickResidual
import TcpLayerTopTimersTickHeldFuture
import TcpLayerTopTimersTickEcnRel
import TcpLayerTopTimersTickRtoOk

/-! # Due Phase-3 close and peer-`<FIN>` arrivals over `TcpTopInvPlus` (`TcpLayerTopCloseArriveDuePlus`)

Carries `TcpTopInvPlus` (`RowsInvPlus` = `RowsInv` + `RecordsInv`: `RowRecovery`,
`RowReads`, `RowPathCong`, `RowSackCong`, and `SavedEst`) across every reachable
branch of a due timer tick (`Tcp.tick_row_for_take`) on open-data and closing
rows (`Established`, `FinWait1`, `FinWait2`, `CloseWait`, `Closing`, `LastAck`),
and wires the resulting post-tick `TcpTopInvPlus` state directly into the Phase-3
due `CLOSING`, `LAST-ACK`, and peer-`<FIN>` arrival handlers:

1. **Section 1 — Shared state class & `RowRecords` preservation (`IsCloseOrOpenState`):**
   * `rowRecords_close_open_calm_tick` / `lastRecords_close_open_calm_tick`: calm due ticks.
   * `rowRecords_close_open_ecn_release` / `lastRecords_close_open_ecn_release`: legacy ECN
     timer-hold release (`first_handoff = .None`) logging `.timerExpired now`.
   * `rowRecovery_backoff_not_synSent`, `rowRecords_close_open_rto_backoff` /
     `lastRecords_close_open_rto_backoff`: ordinary RTO backoff (both open-window timeout
     and zero-window-probe timeout, with no `recovery ≠ .Fast` guard).

2. **Section 2 — Unified 7-branch due-tick `TcpTopInvPlus` producers:**
   * `TickDeferredPlusReceipt` (narrowed to `unheld` and `heldExpiry`, since `heldFuture` is
     discharged directly via `TcpLayerTopTimersTickHeldFuture.tick_deferred_heldFuture_with_records`).
   * `close_open_due_tick_plus` & `close_open_arrival_due_tick_plus`: preserves `RowsInvPlus`
     and `TcpTopInvPlus` across all seven branches of `Tcp.tick_row_for_take` on any
     `IsCloseOrOpenState` row.

3. **Section 3 — Due `CLOSING` and `LAST-ACK` arrival producers over `TcpTopInvPlus`:**
   * `closing_due_tick_plus` & `lastAck_due_tick_plus` (`lastAck_una_lt_max` rules out all
     deferred-RTO and ECN-hold branches on `LAST-ACK`).
   * `closing_due_kept_plus`, `closing_due_arrive_plus`, and `lastAck_due_arrive_plus`:
     discharges due `CLOSING` / `LAST-ACK` arrivals without `challengeCountOk`,
     `unaIssCrossingOffers`, `lastAckFinAckedLog`, `timerTickRecordInputs`, or
     `timerTickDeferredReceipt` (and for `LAST-ACK`, without `TickDeferredPlusReceipt`,
     or `deferredControl`).

4. **Section 4 — Due peer-`<FIN>` arrival producers over `TcpTopInvPlus`:**
   * `peerFin_due_tick_plus`, `PeerFinKeptPlusArm`, `peerFinKeptPlus_of_inputsResidual`,
     `peerFin_due_arrive_plus`, and `peerFin_arrival_plus_of_residuals`: drop-in composition
     with `TcpLayerTopCloseArrivePeerFinInputs.peerFin_arrival_plus` eliminating `peerFinDue`,
     `challengeCountOk`, and `unaIssCrossingOffers`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopTimersChosen (effNow effNow_val stepped stepped_clock step_clock_eq)
open TcpLayerTopTimersTickTake TcpLayerTopTimersTickSlot TcpLayerTopTimersTickRelOut
open TcpLayerTopTimersTickCloseLog (closeEv)
open TcpLayerTopTimersTickRtoCond
open TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersTickRtoRmiQuiet
open TcpLayerTopTimersTickRtoShape
open TcpLayerTopTimersTickRtoOk
open TcpLayerTopTimersTickResidual (TickRecordSoundResidual tickRecordInputs_of_sound_residual)
open TcpLayerTopTimersTickHeldFuture (tick_row_out_held_future_with_last)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowsInvPlusSteps
open TcpLayerTopRowsInvPlusTimers
open TcpLayerTopFrame
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpTopRel_of_rowsEquiv)
open TcpLayerTopHandshakeSynSentDuePlus (recordsInv_of_rowsEquiv rowsInvPlus_of_rowsEquiv)
open TcpLayerTopCloseArriveCommon TcpLayerTopHandshakeArriveBase
open TcpLayerTopCloseArriveUntaken hiding netSwap
open TcpLayerTopCloseArrivalRoute TcpLayerTopCloseArrivalInputs
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock DecodedArrival sackUsed)
open TcpLayerTopCloseArriveClosingGo (CloseGoStep close_state_closing close_state_ne
  takeSeg_facts runSack runSackLen below_of_dgArrival)
open TcpLayerTopCloseArriveClosingDueClose (ClosingDeferredDue ClosingTickCloses
  closing_public_take_general lastAck_una_lt_max idle_close_control_guard
  closing_due_controlOnly closing_tick_closes_iff finish_closing_after_closing_tick)
open TcpLayerTopCloseArrivePeerFin (open_data_has_four_tuple open_data_state_ne
  open_data_sync_state open_data_open_with_state open_data_state6 open_data_rowPhase
  open_data_ack_always_go fin_bit_u8_of_nat flags_fin_of_u8)
open TcpLayerTopCloseArrivePeerFinDue (PeerFinDeferredControl peerFin_public_take_general
  take_general_open_after_kept_tick_row take_general_open_after_kept_tick_closed)
open TcpLayerTopCloseArrivePeerFinInputs (PeerFinGoInputsResidual PeerFinGoPlusStep
  peerFinGoPlusStep_of_inputsResidual peerFin_arrival_plus)
open TcpLayerTopDataGeneralDefs (TcpObsEq tcpTopRel_of_obsEq)
open TcpLayerTopDataGeneralProcEvs (procEv)
open TcpLayerTopRecoverable (extendLast)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveDuePlus

/-! ## Section 1: Shared state class & `RowRecords` preservation across due ticks -/

/-- The six synchronized non-TIME-WAIT states handled by Phase-3 close and peer-`<FIN>`
arrivals: the four open-data states plus `CLOSING` and `LAST-ACK`. -/
def IsCloseOrOpenState (st : conn.State) : Prop :=
  IsOpenDataState st ∨ st = .Closing ∨ st = .LastAck

theorem IsCloseOrOpenState.of_open {st : conn.State} (h : IsOpenDataState st) :
    IsCloseOrOpenState st := Or.inl h

theorem IsCloseOrOpenState.of_closing {st : conn.State} (h : st = .Closing ∨ st = .LastAck) :
    IsCloseOrOpenState st := Or.inr h

theorem IsCloseOrOpenState.four {st : conn.State} (h : IsCloseOrOpenState st) :
    HasFourTuple st := by
  rcases h with ho | hcl | hla
  · exact open_data_has_four_tuple ho
  · rw [hcl]; trivial
  · rw [hla]; trivial

theorem IsCloseOrOpenState.ne_closed {st : conn.State} (h : IsCloseOrOpenState st) :
    st ≠ .Closed := by
  rcases h with ho | hcl | hla
  · exact (open_data_state_ne ho).1
  · rw [hcl]; exact conn.State.noConfusion
  · rw [hla]; exact conn.State.noConfusion

theorem IsCloseOrOpenState.ne_listen {st : conn.State} (h : IsCloseOrOpenState st) :
    st ≠ .Listen := by
  rcases h with ho | hcl | hla
  · exact (open_data_state_ne ho).2.2.1
  · rw [hcl]; exact conn.State.noConfusion
  · rw [hla]; exact conn.State.noConfusion

theorem IsCloseOrOpenState.ne_synSent {st : conn.State} (h : IsCloseOrOpenState st) :
    st ≠ .SynSent := by
  rcases h with ho | hcl | hla
  · exact (open_data_state_ne ho).2.2.2.2
  · rw [hcl]; exact conn.State.noConfusion
  · rw [hla]; exact conn.State.noConfusion

theorem IsCloseOrOpenState.ne_synReceived {st : conn.State} (h : IsCloseOrOpenState st) :
    st ≠ .SynReceived := by
  rcases h with ho | hcl | hla
  · exact (open_data_state_ne ho).2.2.2.1
  · rw [hcl]; exact conn.State.noConfusion
  · rw [hla]; exact conn.State.noConfusion

theorem IsCloseOrOpenState.ne_timeWait {st : conn.State} (h : IsCloseOrOpenState st) :
    st ≠ .TimeWait := by
  rcases h with ho | hcl | hla
  · exact (open_data_state_ne ho).2.1
  · rw [hcl]; exact conn.State.noConfusion
  · rw [hla]; exact conn.State.noConfusion

theorem IsCloseOrOpenState.backToListen_false {st : conn.State} (h : IsCloseOrOpenState st)
    (st' : conn.State) : backToListen st st' = false := by
  rcases h with ho | rfl | rfl
  · cases st <;> first | rfl | exact False.elim ho
  · rfl
  · rfl

theorem IsCloseOrOpenState.not_twDue {Bf Rn : Type} {r : conn.Conn Bf Rn} {now : U64}
    (h : IsCloseOrOpenState r.state) : ¬ TcpLayerTopTimersTickReturnRun.TwDue r now :=
  fun htw => h.ne_timeWait htw.1

private theorem slot_row_eq {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow}
    {i : Usize} {a b : conn.Conn Bf Rn}
    (first : SlotSome mem s i a) (second : SlotSome mem s i b) : a = b := by
  obtain ⟨_, _, _, readA⟩ := first
  obtain ⟨_, _, _, readB⟩ := second
  rw [readA] at readB
  exact Option.some.inj (Result.ok_injective readB)

private theorem runPre_of_slotInv {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {slot : Usize} {row : conn.Conn Bf Rn}
    (hinv : SlotInv laws config key cs l clk ro ao slot row)
    (hft : HasFourTuple row.state) :
    TcpLayerTopTimersTickReturnRun.RunPre row := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfr⟩ := hinv.slot_wf
  obtain ⟨_, a2, a3, a4, _, a6, _, _, _, _, _, _, _, _, _, _, a17, a18, a19, a20, _, _, _, _,
    _, a26, _⟩ := hfr hft
  obtain ⟨e1, _, e3, e4⟩ := hinv.idle_deadlines_exact
  exact
    { iss := fun _ => a2
      una := Nat.le_trans a3 a4
      diff := a6
      mss := a26.1
      cfg := hinv.rtt_min_floor.2
      valid := a17
      bounded := a18
      rto_lo := a19
      rto_hi := a20
      idle_exact := ⟨e1, fun hoff => ⟨(e3 hoff).1, (e3 hoff).2.1⟩, e4⟩ }

private theorem finAckOwed_of_tick_ack {Bf Rn : Type} {row row1 : conn.Conn Bf Rn}
    {now at' : U64} {a' : Bool} {origAck : U64} {origOwed : Bool}
    (old : TcpLayerTopRowReads.FinAckOwed row)
    (hstate : row1.state = row.state)
    (hfin : row1.recv.fin = row.recv.fin)
    (horigAck : origAck = row.timers.ack)
    (horigOwed : origOwed = row.ack_owed)
    (hack_s : if origAck.val ≤ now.val ∧ origAck.val < seq.FAR.val
      then a' = true ∧ at' = seq.FAR
      else a' = origOwed ∧ at' = origAck)
    (hrow1_ack : row1.timers.ack = at')
    (hrow1_owed : row1.ack_owed = a') :
    TcpLayerTopRowReads.FinAckOwed row1 := by
  by_cases hdue : origAck.val ≤ now.val ∧ origAck.val < seq.FAR.val
  · rw [ite_eq_left hdue] at hack_s
    exact TcpLayerTopRowReads.finAckOwed_of_far (hrow1_ack.trans hack_s.2)
  · rw [ite_eq_right hdue] at hack_s
    exact TcpLayerTopRowReads.finAckOwed_of_same old hstate hfin
      (hrow1_ack.trans (hack_s.2.trans horigAck))
      (fun h => hrow1_owed.trans (hack_s.1.trans (horigOwed.trans h)))

private theorem quiet_of_restKind {t : Nat} {e : Entry Msg}
    (h : RestKind t e) : TcpLayerTopRowRecovery.Quiet e := by
  rcases h with ⟨c, rfl⟩ | rfl | rfl | rfl
  · exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
  · exact ⟨Or.inr ⟨t, rfl⟩, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
  · exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
  · exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩

private theorem synAckHeadLog_cw (cr : Bool) (t : Nat) (a : Agreed) (p : List Event)
    (old : TcpLayerTopRowSynUnacked.SynAckHeadLog a p) :
    TcpLayerTopRowSynUnacked.SynAckHeadLog a (cwOpt cr t p) := by
  cases cr with
  | false => exact old
  | true =>
    show TcpLayerTopRowSynUnacked.SynAckHeadLog a (p ++ [Event.cwndReduced t])
    exact TcpLayerTopRowSynUnacked.head_snoc_quiet rfl rfl (fun _ _ => nofun) old

private theorem synAck_mem_cw {cr : Bool} {t : Nat} {a : Agreed} {p : List Event}
    (h : Reply.synAck ∈ owedReplies a (cwOpt cr t p)) : Reply.synAck ∈ owedReplies a p := by
  cases cr with
  | false => exact h
  | true => exact TcpLayerTopRowSynUnacked.mem_snoc_noRx (e := Event.cwndReduced t) rfl h

private theorem effProbeAny_cw (a : Agreed) (cr : Bool) (t : Nat) (p : List Event) :
    TcpLayerTopRowReads.effProbeAny a (cwOpt cr t p) = TcpLayerTopRowReads.effProbeAny a p := by
  cases cr with
  | false => rfl
  | true =>
    unfold TcpLayerTopRowReads.effProbeAny cwOpt
    rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.any_append]
    simp

private theorem pathLimit_cw (cfg : LocalConfig) (cr : Bool) (t : Nat) (p : List Event) :
    pathLimit cfg (cwOpt cr t p) = pathLimit cfg p := by
  cases cr with
  | false => rfl
  | true =>
    unfold cwOpt
    exact TcpLayerTopRowPath.pathLimit_append_quiet cfg p [.cwndReduced t] (by simp)

private theorem lastTextSendAt_of_txs_eq {tr1 tr2 : List (Entry Msg)}
    (h : txs (proj tr1) = txs (proj tr2)) :
    TcpLayerTopRowRecovery.lastTextSendAt tr1 = TcpLayerTopRowRecovery.lastTextSendAt tr2 := by
  unfold TcpLayerTopRowRecovery.lastTextSendAt
  rw [h]

private theorem sacked_len_zero_of_una_eq_max {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row : conn.Conn Bf Rn}
    (hruns : TcpLayerSackInv.RunsInv lwE row.sacked row.send.una.val row.send.max.val)
    (huna : row.send.una = row.send.max) :
    row.sacked.len.val = 0 := by
  by_contra hne
  have hpos : 0 < row.sacked.len.val := Nat.pos_of_ne_zero hne
  have hlen : (TcpLayerSackInv.boardOf (lwE.view row.sacked.rows) row.sacked.len).length =
      row.sacked.len.val := by
    simp only [TcpLayerSackInv.boardOf, List.length_map, List.length_take]
    exact Nat.min_eq_left hruns.len_le
  cases hbd : TcpLayerSackInv.boardOf (lwE.view row.sacked.rows) row.sacked.len with
  | nil => rw [hbd] at hlen; simp at hlen; omega
  | cons hd tl =>
    have hw := hruns.within hd (by rw [hbd]; exact List.mem_cons_self)
    have hap := hruns.apart
    rw [hbd] at hap
    have hlt : hd.1 < hd.2 := by
      cases tl with
      | nil => exact hap
      | cons _ _ => exact hap.1
    have heq : row.send.una.val = row.send.max.val := congrArg UScalar.val huna
    omega

/-- **`RowRecords` across the calm-tick branch of `Conn::tick` on any `IsCloseOrOpenState` row.** -/
theorem rowRecords_close_open_calm_tick {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row rowI row1 : conn.Conn Bf Rn} {inc : Inc Msg}
    {now : U64} {a' : Bool} {at' pt' wt' : U64}
    (old : RowRecords lwE row inc)
    (hco : IsCloseOrOpenState row.state)
    (hle_now : row.now.val ≤ now.val)
    (hk : TcpLayerTopTimersTickCalmIdle.IdleKept
      ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
      rowI now)
    (hack_s : if rowI.timers.ack.val ≤ now.val ∧ rowI.timers.ack.val < seq.FAR.val
      then a' = true ∧ at' = seq.FAR
      else a' = rowI.ack_owed ∧ at' = rowI.timers.ack)
    (hrow1 : row1 = { rowI with
      incarnation.ack_owed := a',
      incarnation.timers := { rowI.timers with ack := at', persist := pt', wake := wt' } }) :
    RowRecords lwE row1 inc := by
  obtain ⟨f1, _, f3, _, _, _, f7, _, _, f10, f11, f12, f13, _, _, f16, _, _, f19, _, _⟩ :=
    TcpLayerTopTimersTickCalmIdle.idleKept_fields hk
  have hfinAck : TcpLayerTopRowReads.FinAckOwed row → TcpLayerTopRowReads.FinAckOwed row1 :=
    fun hfa => finAckOwed_of_tick_ack hfa (by rw [hrow1]; exact f1)
      (by rw [hrow1]; exact congrArg (·.fin) f11) f16 f13 hack_s (by rw [hrow1]) (by rw [hrow1])
  have hackm : row.ack_owed = true → row1.ack_owed = true :=
    TcpLayerTopRowReads.tickAck_mono f13 hack_s (by rw [hrow1])
  subst hrow1
  rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
  · exact rowRecords_of_append_finAckOwed (inc' := inc) (es := []) old rfl rfl rfl rfl (SendColdKept.of_eq rfl)
      rfl rfl rfl rfl rfl hle_now rfl
      (fun hss => absurd hss hco.ne_synSent)
      rfl rfl rfl id id id id id rfl rfl rfl (by simp) (by simp) (by simp) id
      rfl rfl rfl rfl hfinAck rfl rfl rfl rfl id
      (fun o => o.append_quiet (es := []) rfl rfl rfl rfl rfl rfl rfl (by simp) (by simp)) (fun u => u.of_same id rfl rfl rfl rfl rfl)
      (fun o => TcpLayerTopRowReads.synAckAck_of_step o rfl id rfl rfl hackm rfl)
      (fun o => TcpLayerTopRowReads.seatReads_of_same o rfl rfl rfl rfl rfl rfl)
      (fun o => TcpLayerTopRowReads.rtoArmed_of_same o rfl rfl rfl rfl rfl rfl hle_now) rfl
  · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;>
      exact rowRecords_of_append_finAckOwed (inc' := inc) (es := []) old rfl rfl rfl rfl (SendColdKept.of_eq rfl)
        rfl rfl rfl rfl rfl hle_now rfl
        (fun hss => absurd hss hco.ne_synSent)
        rfl rfl rfl id id id id id rfl rfl rfl (by simp) (by simp) (by simp) id
        rfl rfl rfl rfl hfinAck rfl rfl rfl rfl id
        (fun o => o.append_quiet (es := []) rfl rfl rfl rfl rfl rfl rfl (by simp) (by simp)) (fun u => u.of_same id rfl rfl rfl rfl rfl)
        (fun o => TcpLayerTopRowReads.synAckAck_of_step o rfl id rfl rfl hackm rfl)
        (fun o => TcpLayerTopRowReads.seatReads_of_same o rfl rfl rfl rfl rfl rfl)
        (fun o => TcpLayerTopRowReads.rtoArmed_of_same o rfl rfl rfl rfl rfl rfl hle_now) rfl

/-- **`LastRecords` across the calm-tick branch of `Conn::tick` on any `IsCloseOrOpenState` row.** -/
theorem lastRecords_close_open_calm_tick {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row rowI row1 : conn.Conn Bf Rn} {L : List (Inc Msg)}
    {now : U64} {a' : Bool} {at' pt' wt' : U64}
    (old : LastRecords lwE row L)
    (hco : IsCloseOrOpenState row.state)
    (hst1 : row1.state = row.state)
    (hle_now : row.now.val ≤ now.val)
    (hk : TcpLayerTopTimersTickCalmIdle.IdleKept
      ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
      rowI now)
    (hack_s : if rowI.timers.ack.val ≤ now.val ∧ rowI.timers.ack.val < seq.FAR.val
      then a' = true ∧ at' = seq.FAR
      else a' = rowI.ack_owed ∧ at' = rowI.timers.ack)
    (hrow1 : row1 = { rowI with
      incarnation.ack_owed := a',
      incarnation.timers := { rowI.timers with ack := at', persist := pt', wake := wt' } }) :
    LastRecords lwE row1 L :=
  ⟨fun inc hlast => rowRecords_close_open_calm_tick (old.last inc hlast) hco hle_now hk hack_s hrow1,
    SavedEst.of_not_synReceived (by rw [hst1]; exact hco.ne_synReceived)⟩

/-- **`RowRecords` across a legacy ECN timer-hold release (`first_handoff = .None`,
`SND.UNA = SND.MAX`, logging `.timerExpired now`) on any `IsCloseOrOpenState` row.** -/
theorem rowRecords_close_open_ecn_release {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat}
    {row rowI r2 row1 : conn.Conn Bf Rn} {inc : Inc Msg}
    {now : U64} {a' : Bool} {at' pt' wt' : U64} {mask : U8}
    (matched : RowMatchesInc lwB lwE l nm row inc)
    (old : RowRecords lwE row inc)
    (hco : IsCloseOrOpenState row.state)
    (hiss : row.send.iss.val ≤ row.send.una.val)
    (huna : row.send.una = row.send.max)
    (hnoHandoff : row.retrans.first_handoff = .None)
    (hsackInv : TcpLayerSackInv.RunsInv lwE row.sacked row.send.una.val row.send.max.val)
    (hle_now : row.now.val ≤ now.val)
    (hk : TcpLayerTopTimersTickCalmIdle.IdleKept
      ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
      rowI now)
    (hr2 : r2 = { rowI with
      incarnation.cold_mask := mask,
      incarnation.timers := { rowI.timers with retransmit := seq.FAR },
      incarnation.ecn := { rowI.ecn with timer_hold := false } })
    (hack_s : if r2.timers.ack.val ≤ now.val ∧ r2.timers.ack.val < seq.FAR.val
      then a' = true ∧ at' = seq.FAR
      else a' = r2.ack_owed ∧ at' = r2.timers.ack)
    (hrow1 : row1 = { r2 with
      incarnation.ack_owed := a',
      incarnation.timers := { r2.timers with ack := at', persist := pt', wake := wt' } }) :
    RowRecords lwE row1 (extendLast inc (.entry (.timerExpired now.val))) := by
  let afterInc := extendLast inc (.entry (.timerExpired now.val))
  have hentries : entries afterInc.log = entries inc.log ++ [.timerExpired now.val] :=
    TcpLayerTopTimersTickEcnRfc.entries_extendLast inc (.timerExpired now.val)
  have hproto : afterInc.proto = inc.proto :=
    TcpLayerTopTimersTickEcnRfc.proto_extendLast_timer inc now.val
  have hagreed : afterInc.agreed = inc.agreed := rfl
  have heo : earliestOutstanding inc.agreed (proj (entries inc.log)) = none :=
    TcpLayerTopTimersTickEcnRfc.earliestOutstanding_none matched hco.four hiss huna
  obtain ⟨f1, _, f3, _, _, _, f7, _, _, f10, f11, f12, f13, _, _, f16, _, _, f19, f20, _⟩ :=
    TcpLayerTopTimersTickCalmIdle.idleKept_fields hk
  have hI_extra :
      rowI.agreed = row.agreed ∧ rowI.keep_alive_ms = row.keep_alive_ms ∧
      rowI.probes_unanswered = row.probes_unanswered ∧ rowI.challenge = row.challenge ∧
      rowI.probe_answered = row.probe_answered ∧ rowI.send_cold = row.send_cold ∧
      rowI.incarnation.last_send = row.incarnation.last_send ∧ rowI.sacked = row.sacked ∧
      rowI.now = now := by
    rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;>
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hstate : row1.state = row.state := by rw [hrow1, hr2]; exact f1
  have hsend : row1.send = row.send := by rw [hrow1, hr2]; exact f10
  have hcong : row1.congestion = row.congestion := by rw [hrow1, hr2]; exact f19
  have hretrans : row1.retrans = row.retrans := by rw [hrow1, hr2]; exact f7
  have hrtt : row1.rtt = row.rtt := by rw [hrow1, hr2]; exact f20
  have hrecv : row1.recv = row.recv := by rw [hrow1, hr2]; exact f11
  have hends : row1.ends = row.ends := by rw [hrow1, hr2]; exact f3
  have hag : row1.agreed = row.agreed := by rw [hrow1, hr2]; exact hI_extra.1
  have hka : row1.keep_alive_ms = row.keep_alive_ms := by rw [hrow1, hr2]; exact hI_extra.2.1
  have hprobes : row1.probes_unanswered = row.probes_unanswered := by
    rw [hrow1, hr2]; exact hI_extra.2.2.1
  have hchal : row1.challenge = row.challenge := by rw [hrow1, hr2]; exact hI_extra.2.2.2.1
  have hpa : row1.probe_answered = row.probe_answered := by rw [hrow1, hr2]; exact hI_extra.2.2.2.2.1
  have hsc : row1.send_cold = row.send_cold := by rw [hrow1, hr2]; exact hI_extra.2.2.2.2.2.1
  have hls : row1.incarnation.last_send = row.incarnation.last_send := by
    rw [hrow1, hr2]; exact hI_extra.2.2.2.2.2.2.1
  have hsacked : row1.sacked = row.sacked := by rw [hrow1, hr2]; exact hI_extra.2.2.2.2.2.2.2.1
  have hnow1 : row1.now = now := by rw [hrow1, hr2]; exact hI_extra.2.2.2.2.2.2.2.2
  have hnow_le : row.now.val ≤ row1.now.val := by rw [hnow1]; exact hle_now
  have hece : row1.ecn.ece_owed = row.ecn.ece_owed := by
    rw [hrow1, hr2]; exact congrArg (·.ece_owed) f12
  have hRec1 : RowRecovery row1 afterInc := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      TcpLayerTopRowRecovery.flightCover_of_idle (Nat.le_of_eq (by rw [hsend, huna]))⟩
    · intro hf hsyn
      rw [hagreed, hentries, TcpLayerTopRowRecovery.newRenoRecoveryEnd_snoc_timer, heo]
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      rw [hsend, hcong]
      rw [hsend] at hsyn
      exact old.1.newreno_sync (hstate ▸ hf) hsyn
    · intro _ _ _ _
      rw [hagreed, hentries, TcpLayerTopRowRecovery.limitedSent_snoc_timer]
      exact Nat.zero_le _
    · intro _ hflt
      rw [hsend, huna] at hflt
      exact absurd hflt (Nat.lt_irrefl _)
    · intro hf hsyn rp hrp
      rw [hagreed, hentries, TcpLayerTopRowRecovery.rtoRecoveryPoint_snoc_timer, heo] at hrp
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hrp
      rw [hsend, hcong]
      rw [hsend] at hsyn
      exact old.1.rto_sync (hstate ▸ hf) hsyn rp hrp
    · intro hf hidle
      rw [hagreed, hentries, deferredRtoOrigin_snoc_timer, hretrans]
      exact ⟨fun hdef => (by rw [hnoHandoff] at hdef; cases hdef),
        fun hnone => (old.1.handoff_sync (hstate ▸ hf) (hsend ▸ hidle)).2 hnone⟩
    · intro hss
      exact absurd (hstate.symm.trans hss) hco.ne_synSent
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ y hlo hhi
      rw [hsend, huna] at hlo
      rw [hsend] at hhi
      omega
    · intro hf
      rw [hagreed, hentries, hrtt, TcpLayerTopRowsInvPlusClose.rtoAfter_estimate_snoc _ _ _ _
        (fun _ _ h => by cases h) (fun _ h => by cases h)]
      exact old.1.rto_est_sync (hstate ▸ hf)
    · intro hf t0 ht0
      rw [hls]
      have ht0' : TcpLayerTopRowRecovery.lastTextSendAt (entries inc.log) = some t0 := by
        rwa [lastTextSendAt_of_txs_eq (tr1 := entries afterInc.log) (tr2 := entries inc.log)
          (by change txs afterInc.proto = txs inc.proto; rw [hproto])] at ht0
      exact old.1.last_send_sync (hstate ▸ hf) t0 ht0'
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ y hlo hhi
      rw [hsend, huna] at hlo
      rw [hsend] at hhi
      omega
    · exact fun _ => TcpLayerTopRowRecovery.DeferredOriginRowInv.of_none
        (by rw [hretrans]; exact hnoHandoff)
        (by rw [hrow1, hr2])
        (by
          rw [hagreed, hentries]
          exact TcpLayerTopRowRecovery.syn_prefix_sync_snoc_timer inc.agreed _ now.val
            (old.1.deferred_origin hco.four).syn_prefix_sync)
    · exact TcpLayerTopRowRecovery.UnaSinceFar.of_disarmed (by rw [hrow1, hr2])
  have hReads1 : RowReads row1 afterInc :=
    { ka_off_probes := TcpLayerTopRowReads.kaOffProbes_of_same old.2.1.ka_off_probes
        hstate hka hprobes
      tw_probes_zero := TcpLayerTopRowReads.twProbesZero_of_not_tw
        (by rw [hstate]; exact hco.ne_timeWait)
      ecn_off_quiet := TcpLayerTopRowReads.ecnOffQuiet_of_same old.2.1.ecn_off_quiet
        hstate (congrArg (·.ecn) hag) hece
      ecn_may_mark := TcpLayerTopRowReads.ecnMayMark_of_mono old.2.1.ecn_may_mark
        hstate (congrArg (·.ecn) hag)
        (TcpLayerTopRowReads.ecnMayMarkReady_of_same hstate (congrArg (·.iss) hsend) (congrArg (·.max) hsend))
        (fun hm => by rw [hproto]; exact hm)
      tw_no_handoff := TcpLayerTopRowReads.twNoHandoff_of_not_tw
        (by rw [hstate]; exact hco.ne_timeWait)
      challenge_sync := by
        rw [hagreed, hentries]
        exact TcpLayerTopRowReads.challengeSync_of_append old.2.1.challenge_sync
          hstate hnow_le hchal
      syn_sent := fun hss => absurd (hstate.symm.trans hss) hco.ne_synSent
      probe_sync := TcpLayerTopRowReads.probeSync_of_same old.2.1.probe_sync hstate
        (congrArg (·.probe_seen) hretrans) hpa
        (by unfold TcpLayerTopRowReads.effProbeAny; rw [hagreed, hproto])
      crossing_taken := TcpLayerTopRowReads.crossingTaken_of_not_synRecv
        (by rw [hstate]; exact hco.ne_synReceived)
      crossing_awaited := TcpLayerTopRowReads.crossingAwaited_of_not_synRecv
        (by rw [hstate]; exact hco.ne_synReceived)
      unsent_wnd := (TcpLayerTopRowReads.unsent_of_not
        (Or.inl (by rw [hstate]; exact hco.ne_synReceived))).1
      unsent_crossing := (TcpLayerTopRowReads.unsent_of_not
        (Or.inl (by rw [hstate]; exact hco.ne_synReceived))).2
      awaited_syns := TcpLayerTopRowReads.awaitedSyns_of_not_synRecv
        (by rw [hstate]; exact hco.ne_synReceived)
      reopened_settled := TcpLayerTopRowReads.reopenedSettled_of_not_synRecv
        (by rw [hstate]; exact hco.ne_synReceived)
      fin_ack_owed := finAckOwed_of_tick_ack old.2.1.fin_ack_owed hstate
        (congrArg (·.fin) hrecv) (by rw [hr2]; exact f16) (by rw [hr2]; exact f13)
        hack_s (by rw [hrow1]) (by rw [hrow1])
      awaited_fresh := TcpLayerTopRowReads.awaitedFresh_of_not_synRecv
        (by rw [hstate]; exact hco.ne_synReceived)
      synrecv_max := TcpLayerTopRowReads.synRecvMaxLe_of_not_synRecv
        (by rw [hstate]; exact hco.ne_synReceived)
      awaited_open := TcpLayerTopRowReads.awaitedOpen_of_not_synRecv
        (by rw [hstate]; exact hco.ne_synReceived)
      awaited_quiet := TcpLayerTopRowReads.awaitedQuiet_of_not_synRecv
        (by rw [hstate]; exact hco.ne_synReceived)
      syn_unseen := TcpLayerTopRowReads.synUnseen_of_same old.2.1.syn_unseen hstate
        (congrArg (·.iss) hsend) (congrArg (·.una) hsend) (congrArg (·.probe_seen) hretrans)
      synack_head := TcpLayerTopRowReads.synackHead_of_log old.2.1.synack_head hstate hagreed
        hproto
      shift_off := TcpLayerTopRowReads.shiftOff_of_agreed old.2.1.shift_off hstate hag
      closing_no_text := TcpLayerTopRowReads.closingNoText_of_same old.2.1.closing_no_text
        hstate (by rw [hsend]) (by rw [hsend]) (by
          rw [hrow1, hr2]
          rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
          · rfl
          · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl)
      synack_ack := TcpLayerTopRowReads.synAckAck_of_step old.2.1.synack_ack hstate
        (fun h => by rw [hagreed, hproto] at h; exact h)
        (congrArg (·.max) hsend) (congrArg (·.iss) hsend)
        (TcpLayerTopRowReads.tickAck_mono (by rw [hr2]; exact f13) hack_s (by rw [hrow1]))
        (congrArg (·.una) hsend)
      seat_reads := TcpLayerTopRowReads.seatReads_of_state
        ⟨by rw [hstate]; exact hco.ne_synSent, by rw [hstate]; exact hco.ne_synReceived⟩
      syn_recv_fresh := TcpLayerTopRowReads.synRecvFresh_of_not_synRecv
        (by rw [hstate]; exact hco.ne_synReceived)
      syn_recv_lost := TcpLayerTopRowReads.synRecvLost_of_not_synRecv
        (by rw [hstate]; exact hco.ne_synReceived)
      fw1_syn_cong := TcpLayerTopRowReads.fw1SynCong_of_kept old.2.1.fw1_syn_cong hstate hcong
        (congrArg (·.send_mss) hag) (congrArg (·.prev_loss_end) hsc) (congrArg (·.una) hsend)
        (congrArg (·.iss) hsend) (congrArg (·.next) hsend) (by rw [hproto]) (by rw [hproto])
      rto_armed := TcpLayerTopRowReads.rtoArmed_of_una_eq_max (by rw [hsend]; exact huna) }
  have hPath1 : RowPathCong row1 afterInc :=
    old.2.2.1.of_same (RowPathCong.same_state hstate)
      (congrArg (·.network) hends) (congrArg (·.path_mss) hsc) (congrArg (·.mss) hcong)
      (congrArg (·.stamps) hag) (fun _ => by rw [hproto])
  have hSack1 : RowSackCong lwE row1 afterInc :=
    RowSackCong.of_empty (by rw [hsacked]; exact sacked_len_zero_of_una_eq_max hsackInv huna)
  exact ⟨hRec1, hReads1, hPath1, hSack1⟩

/-- **`LastRecords` across a legacy ECN timer-hold release on any `IsCloseOrOpenState` row.** -/
theorem lastRecords_close_open_ecn_release {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat}
    {row rowI r2 row1 : conn.Conn Bf Rn} {pre : List (Inc Msg)} {inc : Inc Msg}
    {now : U64} {a' : Bool} {at' pt' wt' : U64} {mask : U8}
    (matched : RowMatchesInc lwB lwE l nm row inc)
    (old : RowRecords lwE row inc)
    (hco : IsCloseOrOpenState row.state)
    (hst1 : row1.state = row.state)
    (hiss : row.send.iss.val ≤ row.send.una.val)
    (huna : row.send.una = row.send.max)
    (hnoHandoff : row.retrans.first_handoff = .None)
    (hsackInv : TcpLayerSackInv.RunsInv lwE row.sacked row.send.una.val row.send.max.val)
    (hle_now : row.now.val ≤ now.val)
    (hk : TcpLayerTopTimersTickCalmIdle.IdleKept
      ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
      rowI now)
    (hr2 : r2 = { rowI with
      incarnation.cold_mask := mask,
      incarnation.timers := { rowI.timers with retransmit := seq.FAR },
      incarnation.ecn := { rowI.ecn with timer_hold := false } })
    (hack_s : if r2.timers.ack.val ≤ now.val ∧ r2.timers.ack.val < seq.FAR.val
      then a' = true ∧ at' = seq.FAR
      else a' = r2.ack_owed ∧ at' = r2.timers.ack)
    (hrow1 : row1 = { r2 with
      incarnation.ack_owed := a',
      incarnation.timers := { r2.timers with ack := at', persist := pt', wake := wt' } }) :
    LastRecords lwE row1 (pre ++ [extendLast inc (.entry (.timerExpired now.val))]) :=
  LastRecords.snoc
    (rowRecords_close_open_ecn_release matched old hco hiss huna hnoHandoff hsackInv
      hle_now hk hr2 hack_s hrow1)
    (SavedEst.of_not_synReceived (by rw [hst1]; exact hco.ne_synReceived))

/-- **`RowRecovery` across an RTO backoff on any non-`SYN-SENT` row** (covers both
open-window timeout where `recovery = .Timeout` and zero-window-probe timeout where
`recovery = .None`). -/
theorem rowRecovery_backoff_not_synSent {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    {inc inc' : Inc Msg} {t : Nat} {es : List (Entry Msg)}
    (h : RowRecovery row inc)
    (hne_ss : row'.state ≠ .SynSent)
    (four' : HasFourTuple row'.state → HasFourTuple row.state)
    (hout : earliestOutstanding inc.agreed inc.proto = some (UInt32.ofNat row.send.una.val))
    (hnxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat row.send.max.val)
    (iss : row'.send.iss = row.send.iss)
    (una : row'.send.una = row.send.una) (smax : row'.send.max = row.send.max)
    (flightLe : row.send.max.val - row.send.una.val ≤ 1073741826)
    (recover : row'.congestion.recover.val + 1 = row.send.max.val)
    (since : row'.retrans.una_since = row.retrans.una_since)
    (count : row'.retrans.retransmissions.val =
      min (retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired t])
        (UInt32.ofNat row.send.una.val)) U8.max)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ .timerExpired t :: es)
    (quiet : ∀ e ∈ es, TcpLayerTopRowRecovery.Quiet e)
    (flight : row.send.una.val < row.send.max.val)
    (karnBefore : TcpLayerTopRowRecovery.KarnBefore row inc →
      TcpLayerTopRowRecovery.KarnBefore row' inc')
    (rtoEst : TcpLayerTopRowRecovery.RtoEst row inc → TcpLayerTopRowRecovery.RtoEst row' inc')
    (lastSend : TcpLayerTopRowRecovery.LastSendLe row inc →
      TcpLayerTopRowRecovery.LastSendLe row' inc')
    (karnAfter : TcpLayerTopRowRecovery.KarnAfter row inc →
      TcpLayerTopRowRecovery.KarnAfter row' inc')
    (origin : TcpLayerTopRowRecovery.DeferredOriginRowInv row inc →
      TcpLayerTopRowRecovery.DeferredOriginRowInv row' inc')
    (sinceFar : TcpLayerTopRowRecovery.UnaSinceFar row → TcpLayerTopRowRecovery.UnaSinceFar row')
    (flightCover : TcpLayerTopRowRecovery.FlightCover row inc →
      TcpLayerTopRowRecovery.FlightCover row' inc') :
    RowRecovery row' inc' := by
  let rowT : conn.Conn Bf Rn := { row' with incarnation.congestion.recovery := .Timeout }
  have hrecT : RowRecovery rowT inc' :=
    h.backoff (row' := rowT) four' hout hnxt iss una smax flightLe recover since count
      agreed log quiet flight rfl
      (fun old => karnBefore old) (fun old => rtoEst old) (fun old => lastSend old) (fun old => karnAfter old)
      (fun o => (origin o).append_quiet (es := []) rfl rfl rfl rfl rfl rfl rfl
        (by simp) (fun _ h => by cases h))
      (fun u => (sinceFar u).of_same id rfl rfl rfl rfl rfl)
      (fun old => flightCover old)
  exact
    { newreno_sync := hrecT.newreno_sync
      limited_sync := hrecT.limited_sync
      retrans_origin_sync := hrecT.retrans_origin_sync
      rto_sync := hrecT.rto_sync
      handoff_sync := hrecT.handoff_sync
      syn_resent_timeout := fun hss => absurd hss hne_ss
      karn_before := hrecT.karn_before
      rto_est_sync := hrecT.rto_est_sync
      last_send_sync := hrecT.last_send_sync
      karn_after := hrecT.karn_after
      deferred_origin := fun f => origin (h.deferred_origin (four' f))
      una_since_far := sinceFar h.una_since_far
      flight_cover := hrecT.flight_cover }

private theorem rto_backoff_extra_fields {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {slot : Usize}
    {row rowI r2 row1 : conn.Conn Bf Rn} {a' : Bool} {at' pt' wt' : U64}
    (hinv : SlotInv laws config key cs l clk ro ao slot row)
    (hbr : TickRtoBackoff row clk)
    (hk : TcpLayerTopTimersTickCalmIdle.IdleKept
      ({ ({ row with now := clk } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
      rowI clk)
    (hstep : output.Conn.retransmit_timeout mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst rowI clk = ok r2)
    (hrow1 : row1 = { r2 with
      incarnation.ack_owed := a',
      incarnation.timers := { r2.timers with ack := at', persist := pt', wake := wt' } }) :
    row1.send_cold.path_mss = row.send_cold.path_mss ∧
      row1.retrans.probe_seen = row.retrans.probe_seen ∧
      row1.incarnation.last_send = row.incarnation.last_send ∧
      r2.timers.ack = row.timers.ack ∧
      r2.ack_owed = row.ack_owed ∧
      row1.retrans.first_handoff = row.retrans.first_handoff ∧
      row1.send_cold.largest_flight_segment = row.send_cold.largest_flight_segment := by
  have ⟨_, hwk, _, _, hlt, noR2⟩ := hbr
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hcl, hli, hfr⟩ := hinv.slot_wf
  have hft : HasFourTuple row.state := by
    have hwf : row.timers.wake ≠ seq.FAR := fun he => by
      have hlt_far := hwk.2
      rw [he] at hlt_far
      exact Nat.lt_irrefl _ hlt_far
    cases hs : row.state with
    | Closed => exact absurd (hcl hs).2.1 hwf
    | Listen => exact absurd (hli hs).1 hwf
    | _ => trivial
  obtain ⟨_, _, _, _, _, a6, _, _, _, _, _, _, _, _, _, _, a17, a18, a19, a20, _, _, _, _,
    _, a26, _⟩ := hfr hft
  obtain ⟨_, _, _, _, _, _, f7, _, _, f10, _, _, f13, _, _, f16, _, _, f19, f20, f21⟩ :=
    TcpLayerTopTimersTickCalmIdle.idleKept_fields hk
  have hI_eqs : rowI.send_cold = row.send_cold ∧
      rowI.incarnation.last_send = row.incarnation.last_send := by
    rcases hk with rfl | ⟨_, r1, ka, ut, it, wt, hr1, rfl, _⟩
    · exact ⟨rfl, rfl⟩
    · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> exact ⟨rfl, rfl⟩
  have hltI : rowI.send.una.val < rowI.send.max.val := by rw [f10]; exact hlt
  have flight : rowI.send.max ≠ rowI.send.una := fun same => by
    rw [same] at hltI; exact Nat.lt_irrefl _ hltI
  have noR2AfterIdle : ¬ RtoR2Hit rowI clk := fun reached =>
    noR2 ((rtoR2Hit_idleKept hk).mp reached)
  obtain ⟨rtoRow, rtoRun, _, backoff⟩ := TcpLayerTopTimersTickRto.retransmit_timeout_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    rowI clk (Nat.le_of_lt hltI) (by rw [f10]; exact a6)
    (by rw [f19]; exact a26.1) (by rw [f21]; exact hinv.rtt_min_floor.2)
    (by rw [f21]; exact a17) (by rw [f20]; exact a18)
    (by rw [f20]; exact a19) (by rw [f20]; exact a20)
  have rtoEq : r2 = rtoRow := ok_inj (hstep.symm.trans rtoRun)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, afterRto, _⟩ :=
    ((backoff noR2AfterIdle).resolve_left (fun waiting => flight waiting.1)).2
  dsimp only at afterRto
  rw [hrow1, rtoEq]
  by_cases advice : RtoR1Due rowI clk <;>
    unfold RtoR1Due at advice <;>
    dsimp only at advice <;>
    simp only [advice, ↓reduceIte] at afterRto <;>
    rw [afterRto] <;>
    exact ⟨congrArg (·.path_mss) hI_eqs.1, congrArg (·.probe_seen) f7, hI_eqs.2, f16, f13,
      congrArg (·.first_handoff) f7,
      congrArg (·.largest_flight_segment) hI_eqs.1⟩

/-- **`RowRecords` across an ordinary RTO backoff on any `IsCloseOrOpenState` row.**
Covers both open-window timeout and zero-window-probe timeout with no `recovery ≠ .Fast` guard. -/
theorem rowRecords_close_open_rto_backoff {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {slot : Usize}
    {row row1 : conn.Conn Bf Rn} {inc : Inc Msg}
    (hinv : SlotInv laws config key cs l clk ro ao slot row)
    (matched : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId slot row) row inc)
    (old : RowRecords (runsLaw laws) row inc)
    (hco : IsCloseOrOpenState row.state)
    (hbr : TickRtoBackoff row clk)
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row clk = ok row1)
    (retry : BackoffRetry (tcpLocalConfigOf config.receive_bytes key) inc row clk)
    (containsAfter :
      let es := rtoEntries inc row row1.congestion clk
      let after := Inc.appendOwn inc (es.map Ev.entry)
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp row.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate →
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp row1.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto after.agreed (entries after.log)).estimate) :
    let es := rtoEntries inc row row1.congestion clk
    RowRecords (runsLaw laws) row1 (Inc.appendOwn inc (es.map Ev.entry)) := by
  dsimp only at containsAfter ⊢
  set es := rtoEntries inc row row1.congestion clk
  set afterInc := Inc.appendOwn inc (es.map Ev.entry)
  have hft : HasFourTuple row.state := hco.four
  have hpre : TcpLayerTopTimersTickReturnRun.RunPre row := runPre_of_slotInv hinv hft
  obtain ⟨_, rowI, r2, a', at', pt', wt', ⟨hk, _⟩, hstep, hack_s, _, _, hrow1,
    hkarn_false, hdeadline, _, _, huna_since, _, _, _, _, _, _, _,
    hecn, hcong, hlossWin, fields, _, _, keptParts⟩ :=
    tick_rto_shape
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      hinv rfl hbr hrun
  obtain ⟨hpath_mss, hprobe_seen, hlast_send, hr2_ack, hr2_owed, hfirst_handoff, hlfs⟩ :=
    rto_backoff_extra_fields hinv hbr hk hstep hrow1
  have hstate : row1.state = row.state := keptParts .state (by decide)
  have hiss : row1.send.iss = row.send.iss := keptParts .sendIss (by decide)
  have huna : row1.send.una = row.send.una := keptParts .sendUna (by decide)
  have hsmax : row1.send.max = row.send.max := keptParts .sendMax (by decide)
  have houtstanding : row.send.una.val < row.send.max.val := hbr.2.2.2.2.1
  have hsent : row.send.iss.val < row.send.max.val :=
    Nat.lt_of_le_of_lt (hpre.iss hft) houtstanding
  have hnow_le : row.now.val ≤ row1.now.val := by
    rw [fields.clock_eq]; exact hinv.row_now_le
  have hentries : entries afterInc.log = entries inc.log ++ es := by
    rw [appendOwn_entries, entries_map_entry]
  have hagreed : afterInc.agreed = inc.agreed := appendOwn_agreed _ _
  have hlogEq : afterInc.proto = cwOpt (!rtoZwp row && ectEver inc.proto) clk.val inc.proto := by
    change proj (entries afterInc.log) = _
    rw [hentries]
    unfold es rtoEntries
    rw [proj_backoff]
    rfl
  -- 1. `RowRecovery row1 afterInc`
  have hRec1 : RowRecovery row1 afterInc := by
    have heo : earliestOutstanding inc.agreed inc.proto = some (UInt32.ofNat row.send.una.val) := by
      rw [TcpLayerTopTimersTickRow.earliestOutstanding_of_row matched hft (hpre.iss hft)
        hpre.una hpre.diff, ite_eq_left houtstanding]
    have hnxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat row.send.max.val :=
      (matched.snd_sync hft hsent).2.2.1
    have hrec_max : row1.congestion.recover.val + 1 = row.send.max.val := by
      have h0 := hcong.2.2.1
      omega
    have hcnt : row1.retrans.retransmissions.val =
        min (retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired clk.val])
          (UInt32.ofNat row.send.una.val)) U8.max := by
      rw [fields.counted_expiry]; exact retry.1
    let esRest : List (Entry Msg) := backoffRest clk.val (rtoCong inc row row1.congestion)
      (!rtoZwp row && ectEver inc.proto) (rtoR1Hit row clk) (rtoR1Report row clk)
    have hlog_cons : entries afterInc.log = entries inc.log ++ .timerExpired clk.val :: esRest := by
      rw [hentries]
      exact congrArg (entries inc.log ++ ·) (rtoBackoffEntries_eq _ _ _ _ _)
    have hquiet : ∀ e ∈ esRest, TcpLayerTopRowRecovery.Quiet e :=
      fun _ he => quiet_of_restKind (restKind_of_mem he)
    have hlastText : TcpLayerTopRowRecovery.lastTextSendAt (entries afterInc.log) =
        TcpLayerTopRowRecovery.lastTextSendAt (entries inc.log) :=
      lastTextSendAt_of_txs_eq (by change txs afterInc.proto = txs inc.proto; rw [hlogEq, txs_cw])
    exact rowRecovery_backoff_not_synSent old.1 (by rw [hstate]; exact hco.ne_synSent)
      (fun _ => hft) heo hnxt hiss huna hsmax hpre.diff hrec_max
      huna_since hcnt hagreed hlog_cons hquiet houtstanding
      (fun _ => TcpLayerTopRowRecovery.karnBefore_of_inactive hkarn_false)
      (fun oldEst _ => containsAfter (oldEst hft))
      (fun oldLs => TcpLayerTopRowRecovery.lastSendLe_of_same oldLs (fun _ => hft)
        hlast_send hlastText)
      (fun _ => TcpLayerTopRowRecovery.karnAfter_of_inactive hkarn_false)
      (fun o => TcpLayerTopRowRecovery.DeferredOriginRowInv.of_flight
        (by rw [huna, hsmax]; exact houtstanding)
        (by rw [hfirst_handoff]; exact o.flight_no_handoff houtstanding)
        (by
          rw [hagreed, hlog_cons, show entries inc.log ++ .timerExpired clk.val :: esRest =
            (entries inc.log ++ [.timerExpired clk.val]) ++ esRest by simp]
          exact TcpLayerTopRowRecovery.syn_prefix_sync_append_quiet inc.agreed _ _ hquiet
            (TcpLayerTopRowRecovery.syn_prefix_sync_snoc_timer inc.agreed _ clk.val o.syn_prefix_sync)))
      (fun u => u.of_armed hft (Or.inl houtstanding)
        (fun h0 => by have hlt := hbr.2.2.2.1.2; rw [h0] at hlt; exact Nat.lt_irrefl _ hlt)
        huna_since)
      (fun fc => TcpLayerTopRowRecovery.flightCover_of fc (fun _ => hft) hiss
        (Nat.le_of_eq (by rw [huna])) (Nat.le_of_eq (by rw [hsmax])) (fun p hp => by
          rw [show row1.send.fin = row.send.fin from keptParts .sendFin (by decide)]; exact hp)
        (Nat.le_of_eq (by rw [hlfs])) hagreed ⟨es, hentries⟩)
  -- 2. `RowReads row1 afterInc`
  have hReads1 : RowReads row1 afterInc := by
    have hag : row1.agreed = row.agreed := keptParts .agreed (by decide)
    have hecn_eq : row1.agreed.ecn = row.agreed.ecn := congrArg (·.ecn) hag
    have hfin_eq : row1.recv.fin = row.recv.fin := keptParts .recvFin (by decide)
    exact
      { ka_off_probes := TcpLayerTopRowReads.kaOffProbes_of_same old.2.1.ka_off_probes hstate
          (keptParts .keepAliveMs (by decide)) (keptParts .probesUnanswered (by decide))
        tw_probes_zero := TcpLayerTopRowReads.twProbesZero_of_not_tw
          (by rw [hstate]; exact hco.ne_timeWait)
        ecn_off_quiet := TcpLayerTopRowReads.ecnOffQuiet_of_same old.2.1.ecn_off_quiet
          hstate hecn_eq hecn.1
        ecn_may_mark := TcpLayerTopRowReads.ecnMayMark_of_mono old.2.1.ecn_may_mark
          hstate hecn_eq (TcpLayerTopRowReads.ecnMayMarkReady_of_same hstate hiss hsmax)
          (fun hm => by rw [hlogEq, ecnMayMark_cw]; exact hm)
        tw_no_handoff := TcpLayerTopRowReads.twNoHandoff_of_not_tw
          (by rw [hstate]; exact hco.ne_timeWait)
        challenge_sync := by
          rw [hagreed, hentries]
          exact TcpLayerTopRowReads.challengeSync_of_append old.2.1.challenge_sync hstate
            hnow_le fields.challenge_eq
        syn_sent := fun hss => absurd (hstate.symm.trans hss) hco.ne_synSent
        probe_sync := TcpLayerTopRowReads.probeSync_of_same old.2.1.probe_sync hstate
          hprobe_seen (keptParts .probeAnswered (by decide))
          (by rw [hagreed, hlogEq, effProbeAny_cw])
        crossing_taken := TcpLayerTopRowReads.crossingTaken_of_not_synRecv
          (by rw [hstate]; exact hco.ne_synReceived)
        crossing_awaited := TcpLayerTopRowReads.crossingAwaited_of_not_synRecv
          (by rw [hstate]; exact hco.ne_synReceived)
        unsent_wnd := (TcpLayerTopRowReads.unsent_of_not
          (Or.inl (by rw [hstate]; exact hco.ne_synReceived))).1
        unsent_crossing := (TcpLayerTopRowReads.unsent_of_not
          (Or.inl (by rw [hstate]; exact hco.ne_synReceived))).2
        awaited_syns := TcpLayerTopRowReads.awaitedSyns_of_not_synRecv
          (by rw [hstate]; exact hco.ne_synReceived)
        reopened_settled := TcpLayerTopRowReads.reopenedSettled_of_not_synRecv
          (by rw [hstate]; exact hco.ne_synReceived)
        fin_ack_owed := finAckOwed_of_tick_ack old.2.1.fin_ack_owed hstate hfin_eq
          hr2_ack hr2_owed hack_s (by rw [hrow1]) (by rw [hrow1])
        awaited_fresh := TcpLayerTopRowReads.awaitedFresh_of_not_synRecv
          (by rw [hstate]; exact hco.ne_synReceived)
        synrecv_max := TcpLayerTopRowReads.synRecvMaxLe_of_not_synRecv
          (by rw [hstate]; exact hco.ne_synReceived)
        awaited_open := TcpLayerTopRowReads.awaitedOpen_of_not_synRecv
          (by rw [hstate]; exact hco.ne_synReceived)
        awaited_quiet := TcpLayerTopRowReads.awaitedQuiet_of_not_synRecv
          (by rw [hstate]; exact hco.ne_synReceived)
        syn_unseen := TcpLayerTopRowReads.synUnseen_of_same old.2.1.syn_unseen hstate hiss huna
          hprobe_seen
        synack_head := fun four ntw => by
          unfold TcpLayerTopRowSynUnacked.SynAckOwedHead
          rw [hagreed, hlogEq]
          exact synAckHeadLog_cw _ _ _ _ (old.2.1.synack_head (hstate ▸ four) (hstate ▸ ntw))
        shift_off := TcpLayerTopRowReads.shiftOff_of_agreed old.2.1.shift_off hstate hag
        closing_no_text := TcpLayerTopRowReads.closingNoText_of_same old.2.1.closing_no_text
          hstate huna hiss (congrArg (·.len) (keptParts .sendBuffer (by decide)))
        synack_ack := TcpLayerTopRowReads.synAckAck_of_step old.2.1.synack_ack hstate
          (fun h => by rw [hagreed, hlogEq] at h; exact synAck_mem_cw h) hsmax hiss
          (TcpLayerTopRowReads.tickAck_mono hr2_owed hack_s (by rw [hrow1])) huna
        seat_reads := TcpLayerTopRowReads.seatReads_of_state
          ⟨by rw [hstate]; exact hco.ne_synSent, by rw [hstate]; exact hco.ne_synReceived⟩
        syn_recv_fresh := TcpLayerTopRowReads.synRecvFresh_of_not_synRecv
          (by rw [hstate]; exact hco.ne_synReceived)
        syn_recv_lost := TcpLayerTopRowReads.synRecvLost_of_not_synRecv
          (by rw [hstate]; exact hco.ne_synReceived)
        -- RFC 6298 section 5.5, RFC 5681 section 3.1: the RTO at SND.UNA = ISS sets one SMSS
        fw1_syn_cong := fun hfw hu => by
          have hu0 : row.send.una = row.send.iss := by rw [← huna, ← hiss]; exact hu
          obtain ⟨h0, -⟩ := old.2.1.fw1_syn_cong (hstate.symm.trans hfw) hu0
          have hle := TcpLayerTopTimersTickRtoShape.CongestionBackoff.cwnd_le_mss hcong hu0
          exact ⟨⟨hcong.1.trans (h0.mss_eq.trans (congrArg (·.send_mss) hag).symm),
            TcpLayerTopTimersTickRtoShape.CongestionBackoff.not_fast hcong,
            (hlossWin.2.2 h0.not_fast).2.trans h0.prev_loss_zero,
            Nat.le_trans hle (TcpLayerTopRowReads.le_initialWindow _)⟩, fun _ => hle⟩
        rto_armed := TcpLayerTopRowReads.rtoArmed_of_deadline_val (by rw [fields.clock_eq]; exact hdeadline) }
  -- 3. `RowPathCong row1 afterInc`
  have hPath1 : RowPathCong row1 afterInc :=
    old.2.2.1.of_same (RowPathCong.same_state hstate)
      (congrArg (·.network) (keptParts .ends (by decide)))
      hpath_mss hcong.1 (congrArg (·.stamps) (keptParts .agreed (by decide)))
      (fun cfg => by rw [hlogEq, pathLimit_cw])
  -- 4. `RowSackCong (runsLaw laws) row1 afterInc`
  have hSack1 : RowSackCong (runsLaw laws) row1 afterInc :=
    RowSackCong.of_empty (by rw [fields.sacked_eq]; rfl)
  exact ⟨hRec1, hReads1, hPath1, hSack1⟩

/-- **`LastRecords` across an ordinary RTO backoff on any `IsCloseOrOpenState` row.** -/
theorem lastRecords_close_open_rto_backoff {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {slot : Usize}
    {row row1 : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    (hinv : SlotInv laws config key cs l clk ro ao slot row)
    (matched : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId slot row) row inc)
    (old : RowRecords (runsLaw laws) row inc)
    (hco : IsCloseOrOpenState row.state)
    (hst1 : row1.state = row.state)
    (hbr : TickRtoBackoff row clk)
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row clk = ok row1)
    (retry : BackoffRetry (tcpLocalConfigOf config.receive_bytes key) inc row clk)
    (containsAfter :
      let es := rtoEntries inc row row1.congestion clk
      let after := Inc.appendOwn inc (es.map Ev.entry)
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp row.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate →
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp row1.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto after.agreed (entries after.log)).estimate) :
    let es := rtoEntries inc row row1.congestion clk
    LastRecords (runsLaw laws) row1 (init ++ [Inc.appendOwn inc (es.map Ev.entry)]) :=
  LastRecords.snoc
    (rowRecords_close_open_rto_backoff hinv matched old hco hbr hrun retry containsAfter)
    (SavedEst.of_not_synReceived (by rw [hst1]; exact hco.ne_synReceived))

/-! ## Section 2: Unified 7-branch due-tick `TcpTopInvPlus` producers -/

section UnifiedDueTick

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- A selected native deferred-RTO timer branch that updates its slot and carries `RowsInvPlus`. -/
def SelectedTickPlusReceipt (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) (guard : conn.Conn Bf Rn → U64 → Prop) : Prop :=
  ∀ (s s' : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg))
    (h : List LayerEv) (i : Usize) (r : conn.Conn Bf Rn) (closed : Bool),
    TcpTopRel mem laws config key s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    RowsInvPlus mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
    SlotSome mem s i r → guard r s.clock →
    Tcp.tick_row_for_take mem s i s.clock = ok (closed, s') →
    TickRowOut mem laws config key s l h i r s.clock closed s' ∧
    ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At s.clock.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
      ∃ cs',
        HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
          (toHostLog (l ++ es)) cs' ∧
        RowsInvPlus mem laws config key s' cs' (l ++ es) ∧
        NotBeforeInv mem laws s' cs' (l ++ es) ∧ DueInv mem laws s' cs' (l ++ es) ∧
        (∀ n, n ≠ slotRecordId i r → cs' n = cs n) ∧
        OnTime (tcpHostForm config.receive_bytes key) l es s.clock.val s.clock.val

/-- Deferred-RTO `RowsInvPlus` receipt for the two branches that enter `retransmit_timeout`
with `SND.UNA = SND.MAX` (`unheld` and `heldExpiry`); the `heldFuture` branch is discharged
directly inside `close_open_due_tick_plus` via `TcpLayerTopTimersTickHeldFuture`. -/
structure TickDeferredPlusReceipt (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) : Prop where
  unheld : SelectedTickPlusReceipt laws config key TickDeferredDue
  heldExpiry : SelectedTickPlusReceipt laws config key
    (fun row now => TickHeldDeferred row now ∧ DeferredDeadlineDue row now)

/-- Lift a plain `SelectedTickReceipt` (with `events := none`) into `SelectedTickPlusReceipt`,
discharging `closed = true` automatically via `recordsInv_out_gone` and asking for `RecordsInv`
preservation only when `closed = false`. -/
theorem selectedTickPlusReceipt_of_plain {laws : TcpStorageLaws mem} {config : memory.Config}
    {key : Std.Array U8 32#usize} {guard : conn.Conn Bf Rn → U64 → Prop}
    (plain : SelectedTickReceipt laws config key guard)
    (keepRecords : ∀ (s s' : Tcp M Bf Rn Rw Ow) (cs cs' : Nat → List (Inc Msg))
      (l es : List (CallsEv Msg)) (h : List LayerEv) (i : Usize) (r : conn.Conn Bf Rn),
      TcpTopRel mem laws config key s l h →
      RowsInvPlus mem laws config key s cs l →
      SlotSome mem s i r → guard r s.clock →
      Tcp.tick_row_for_take mem s i s.clock = ok (false, s') →
      TickRowOut mem laws config key s l h i r s.clock false s' →
      TcpTopRel mem laws config key s' (l ++ es) h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs' →
      RowsInv mem laws config key s' cs' (l ++ es) →
      (∀ n, n ≠ slotRecordId i r → cs' n = cs n) →
      RecordsInv laws s' cs') :
    SelectedTickPlusReceipt laws config key guard := by
  intro s s' cs l h i r closed rel reads rowsPlus nb due present hg htick
  obtain ⟨out, es, kept, atNow, own, cs', reads', rows', nb', due', off, onTime'⟩ :=
    plain s s' cs l h i r closed rel reads rowsPlus.1 nb due present hg htick
  have hrec' : RecordsInv laws s' cs' := by
    cases closed with
    | true =>
      obtain ⟨_, _, _, _, _, _, cur, curSlot, closedIff, _⟩ := id out
      have hcl : cur.state = .Closed := closedIff.mp rfl
      exact recordsInv_out_gone rowsPlus.2 present out
        (fun r' hr' => by rw [slot_row_eq hr' curSlot, hcl]; exact id) off
    | false =>
      exact keepRecords s s' cs cs' l es h i r rel rowsPlus present hg htick out kept
        reads' rows' off
  exact ⟨out, es, kept, atNow, own, cs', reads', ⟨rows', hrec'⟩, nb', due', off, onTime'⟩

/-- Lift a plain `TickDeferredReceipt` into `TickDeferredPlusReceipt` by supplying `RecordsInv`
preservation only on non-closing (`closed = false`) deferred-RTO backoff steps. -/
theorem tickDeferredPlusReceipt_of_plain {laws : TcpStorageLaws mem} {config : memory.Config}
    {key : Std.Array U8 32#usize}
    (plain : TickDeferredReceipt laws config key)
    (keepUnheld : ∀ (s s' : Tcp M Bf Rn Rw Ow) (cs cs' : Nat → List (Inc Msg))
      (l es : List (CallsEv Msg)) (h : List LayerEv) (i : Usize) (r : conn.Conn Bf Rn),
      TcpTopRel mem laws config key s l h →
      RowsInvPlus mem laws config key s cs l →
      SlotSome mem s i r → TickDeferredDue r s.clock →
      Tcp.tick_row_for_take mem s i s.clock = ok (false, s') →
      TickRowOut mem laws config key s l h i r s.clock false s' →
      TcpTopRel mem laws config key s' (l ++ es) h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs' →
      RowsInv mem laws config key s' cs' (l ++ es) →
      (∀ n, n ≠ slotRecordId i r → cs' n = cs n) →
      RecordsInv laws s' cs')
    (keepHeldExpiry : ∀ (s s' : Tcp M Bf Rn Rw Ow) (cs cs' : Nat → List (Inc Msg))
      (l es : List (CallsEv Msg)) (h : List LayerEv) (i : Usize) (r : conn.Conn Bf Rn),
      TcpTopRel mem laws config key s l h →
      RowsInvPlus mem laws config key s cs l →
      SlotSome mem s i r → TickHeldDeferred r s.clock ∧ DeferredDeadlineDue r s.clock →
      Tcp.tick_row_for_take mem s i s.clock = ok (false, s') →
      TickRowOut mem laws config key s l h i r s.clock false s' →
      TcpTopRel mem laws config key s' (l ++ es) h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs' →
      RowsInv mem laws config key s' cs' (l ++ es) →
      (∀ n, n ≠ slotRecordId i r → cs' n = cs n) →
      RecordsInv laws s' cs') :
    TickDeferredPlusReceipt laws config key where
  unheld := selectedTickPlusReceipt_of_plain plain.unheld keepUnheld
  heldExpiry := selectedTickPlusReceipt_of_plain plain.heldExpiry keepHeldExpiry

/-- **Unified 7-branch due-tick producer over `RowsInvPlus` and `TcpTopInvPlus`.**
Dispatches every reachable branch of `Tcp.tick_row_for_take` on a clock-stepped host `s0`
holding any `IsCloseOrOpenState` row (`Established`, `FinWait1`, `FinWait2`, `CloseWait`,
`Closing`, `LastAck`) with a due wake timer at `eff = s0.clock`:
1. idle / user-timeout close (`closed = true`),
2. outstanding R2 abort (`closed = true`),
3. ordinary RTO backoff (open-window or zero-window probe, `closed = false`),
4. legacy ECN timer-hold release with `first_handoff = .None` (`closed = false`),
5. held-deferred future ECN release (`TcpLayerTopTimersTickHeldFuture`, `closed = false`),
6. deferred-RTO expiry (`unheld` or `heldExpiry`, via `TickDeferredPlusReceipt`),
7. calm tick (`closed = false`). -/
theorem close_open_due_tick_plus {laws : TcpStorageLaws mem} {config : memory.Config}
    {key : Std.Array U8 32#usize}
    {s0 : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {slot : Usize} {row : conn.Conn Bf Rn} {eff : U64}
    (hRel : TcpTopRel mem laws config key s0 l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRowsPlus : RowsInvPlus mem laws config key s0 cs l)
    (hNB : NotBeforeInv mem laws s0 cs l)
    (hDue : DueInv mem laws s0 cs l)
    (hclk : s0.clock = eff)
    (hslot : SlotSome mem s0 slot row)
    (hco : IsCloseOrOpenState row.state)
    (hwake : row.timers.wake.val ≤ eff.val ∧ row.timers.wake.val < seq.FAR.val)
    (hinputs : TcpLayerTopTimersTickRtoOk.TickRecordInputsCs laws config key cs slot row eff)
    (hdeferred : ¬ row.send.una.val < row.send.max.val →
      TickDeferredPlusReceipt laws config key) :
    ∃ closed after current events cs',
      Tcp.tick_row_for_take mem s0 slot eff = ok (closed, after) ∧
      TickRowOut mem laws config key s0 l h slot row eff closed after ∧
      TickFrame mem s0 after slot ∧
      SlotSome mem after slot current ∧
      (closed = true ↔ current.state = .Closed) ∧
      (current.state = row.state ∨ current.state = .Closed) ∧
      TcpTopInvPlus mem laws config key after (l ++ events) h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ events)) cs' ∧
      RowsInvPlus mem laws config key after cs' (l ++ events) ∧
      NotBeforeInv mem laws after cs' (l ++ events) ∧
      DueInv mem laws after cs' (l ++ events) ∧
      (∀ n, n ≠ slotRecordId slot row → cs' n = cs n) ∧
      (∀ e ∈ events, (tcpHostForm config.receive_bytes key).Own e) ∧
      (tcpHostForm config.receive_bytes key).At eff.val events ∧
      OnTime (tcpHostForm config.receive_bytes key) l events eff.val eff.val := by
  subst hclk
  have hRows := hRowsPlus.1
  have hRec := hRowsPlus.2
  have hdue : TcpLayerTopTimersTickEarly.TickDue row s0.clock := Or.inl hwake
  have hinv := slotInv_of_invs hRel.clock_inv hRel.host_queue hRows hNB hDue hslot
  have hft : HasFourTuple row.state := hco.four
  have hnotTw : ¬ TcpLayerTopTimersTickReturnRun.TwDue row s0.clock := hco.not_twDue
  have hlive : row.state ≠ .Closed := hco.ne_closed
  have hpre : TcpLayerTopTimersTickReturnRun.RunPre row := runPre_of_slotInv hinv hft
  obtain ⟨row1, back, closed, after, hrun0, hmut, htick, hdirect⟩ :=
    TcpLayerTopTimersTickRelCalm.tick_row_for_take_due_exists s0 s0.clock hinv hslot hdue
  have hrun_bumped : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if s0.clock > row.now then s0.clock else row.now } s0.clock = ok row1 :=
    (TcpLayerTopTimersTickHost.output_tick_bumped _ _ _ _ row s0.clock).trans hrun0
  have hle_now : row.now.val ≤ s0.clock.val := hinv.row_now_le
  have mkPlus (s' : Tcp M Bf Rn Rw Ow) (es : List (CallsEv Msg)) (cs' : Nat → List (Inc Msg))
      (kept : TcpTopRel mem laws config key s' (l ++ es) h)
      (reads' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs')
      (rowsPlus' : RowsInvPlus mem laws config key s' cs' (l ++ es))
      (nb' : NotBeforeInv mem laws s' cs' (l ++ es))
      (due' : DueInv mem laws s' cs' (l ++ es)) :
      TcpTopInvPlus mem laws config key s' (l ++ es) h :=
    ⟨kept.kept, kept.clock_inv, kept.host_queue,
      ⟨cs', reads', rowsPlus', nb', due'⟩, kept.no_wire_close, kept.open_first⟩
  have stateOrOf (cur : conn.Conn Bf Rn)
      (hs : cur.state = row.state ∨ cur.state = .Closed ∨
        (row.state = .SynReceived ∧ (cur.state = .Listen ∨ cur.state = .TimeWait))) :
      cur.state = row.state ∨ cur.state = .Closed := by
    rcases hs with h0 | h0 | ⟨hsr, _⟩
    · exact Or.inl h0
    · exact Or.inr h0
    · exact absurd hsr hco.ne_synReceived
  by_cases hidle : (row.user_timeout_at.val ≤ s0.clock.val ∧ row.user_timeout_at.val < seq.FAR.val) ∨
      TcpLayerTopTimersTickRow.idleUtAtFar row s0.clock
  · -- Branch 1: idle / user-timeout close (`closed = true`).
    obtain ⟨out, events, kept, atNow, own, cs', reads', rows', nb', due', off, onTime'⟩ :=
      TcpLayerTopTimersTickCloseIdle.tick_row_out_close_with_timing
        hR hRows hNB hDue hRel rfl hslot (Or.inr ⟨hwake, hnotTw, hidle⟩) htick
    obtain ⟨_, _, _, _, frame, _, cur, currentSlot, closedIff, stateOf⟩ := id out
    obtain ⟨_, _, _, _, _, _, hrow1Cl, _, _⟩ :=
      TcpLayerTopTimersTickCloseIdle.tick_row_idle_rel_with_timing
        hRel hR hRows hNB hDue rfl hslot hmut hrun_bumped hwake hnotTw hidle
    have hcl_true : closed = true := by
      rw [(hdirect (hco.backToListen_false row1.state)).1, hrow1Cl]; rfl
    have hstClosed : cur.state = .Closed := closedIff.mp hcl_true
    have hrec' : RecordsInv laws after cs' :=
      recordsInv_out_gone hRec hslot out
        (fun r hr => by rw [slot_row_eq hr currentSlot, hstClosed]; exact id) off
    exact ⟨closed, after, cur, events, cs', htick, out, frame, currentSlot, closedIff,
      stateOrOf cur stateOf, mkPlus after events cs' kept reads' ⟨rows', hrec'⟩ nb' due',
      reads', ⟨rows', hrec'⟩, nb', due', off, own, atNow, onTime'⟩
  · have hnoIdle : TcpLayerTopTimersTickCalmIdle.IdleNoClose row s0.clock :=
      ⟨fun x => hidle (Or.inl x), fun x => hidle (Or.inr x)⟩
    by_cases hret : row.timers.retransmit.val ≤ s0.clock.val ∧
        row.timers.retransmit.val < seq.FAR.val
    · by_cases houtstanding : row.send.una.val < row.send.max.val
      · by_cases hr2 : RtoR2Hit row s0.clock
        · -- Branch 2: outstanding R2 abort (`closed = true`).
          have hnsr : ¬ (row.state = .SynReceived ∧
              ((row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true) ∨
                row.opened = conn.Opened.Passive)) :=
            fun hsr => hco.ne_synReceived hsr.1
          obtain ⟨out, events, kept, atNow, own, cs', reads', rows', nb', due', off, onTime'⟩ :=
            TcpLayerTopTimersTickCloseR2.tick_row_out_r2_with_timing_cs
              hR hRows hNB hDue hRel rfl hslot hwake hnoIdle hret houtstanding hr2
              (hinputs.2.1 hft houtstanding hr2).2 hnsr htick
          obtain ⟨_, _, _, _, frame, _, cur, currentSlot, closedIff, stateOf⟩ := id out
          obtain ⟨_, _, _, _, _, _, hrow1Cl, _, _⟩ :=
            TcpLayerTopTimersTickCloseR2.tick_row_r2_rel_with_timing_cs
              hRel hR hRows hNB hDue rfl hslot hmut hrun_bumped hwake hnoIdle
              hret houtstanding hr2 (hinputs.2.1 hft houtstanding hr2).2 hnsr
          have hcl_true : closed = true := by
            rw [(hdirect (hco.backToListen_false row1.state)).1, hrow1Cl]; rfl
          have hstCl : cur.state = .Closed := closedIff.mp hcl_true
          have hrec' : RecordsInv laws after cs' :=
            recordsInv_out_gone hRec hslot out
              (fun r hr => by rw [slot_row_eq hr currentSlot, hstCl]; exact id) off
          exact ⟨closed, after, cur, events, cs', htick, out, frame, currentSlot, closedIff,
            stateOrOf cur stateOf, mkPlus after events cs' kept reads' ⟨rows', hrec'⟩ nb' due',
            reads', ⟨rows', hrec'⟩, nb', due', off, own, atNow, onTime'⟩
        · -- Branch 3: ordinary RTO backoff (`closed = false`).
          have hbranch : TickRtoBackoff row s0.clock :=
            ⟨hnotTw, hwake, hnoIdle, hret, houtstanding, hr2⟩
          obtain ⟨inc, hlast, matched, _⟩ :=
            TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc hRows hslot hft
          obtain ⟨init, hcs_last⟩ := List.getLast?_eq_some_iff.mp hlast
          have hrange : TimerResentRange row inc := (hinputs.1 hbranch init inc hcs_last).1
          have hretry : BackoffRetry (tcpLocalConfigOf config.receive_bytes key) inc row s0.clock :=
            (hinputs.1 hbranch init inc hcs_last).2
          let nm := slotRecordId slot row
          let es := rtoEntries inc row row1.congestion s0.clock
          let evs := es.map (closeEv nm inc.pair)
          let tags := es.map (TcpLayerTopTimersTickReads.tickTag inc.pair)
          let afterInc := Inc.appendOwn inc (es.map Ev.entry)
          let records := TcpLayerTopTimersTickReads.csAppend cs nm init inc (es.map Ev.entry)
          let installed : Tcp M Bf Rn Rw Ow :=
            raiseFlags row1 { s0 with rows := back (some row1) }
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
            congestion, _, fields, _, _, keptParts⟩ :=
            tick_rto_shape
              mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
              hinv rfl hbranch hrun0
          have hstate : row1.state = row.state := keptParts .state (by decide)
          have hnamed : nm ∈ names (toHostLog l) := matched.in_names
          have hmember : inc ∈ cs nm := by rw [hcs_last]; simp
          have hvalid : inc.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig :=
            (hR.1 nm hnamed).2.2.2.2.2.2.2.2 inc hmember
          have hsamples : RttSamplesOk inc.agreed (entries inc.log) := by
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, sampleRule, _⟩ := hvalid
            exact sampleRule
          have holdTimes := hRel.clock_inv.host_time_le
          have htimed := TcpLayerTopTimersTickShared.ev_time_le_of_recReads (hR.1 nm hnamed)
            (fun ev found ta eq => holdTimes _ (TcpLayerTopRecoverable.mem_subLog found) ta eq)
            inc hmember
          have hresent := resent_by_timer_of_range matched hft (hpre.iss hft) houtstanding
            hpre.diff hrange
          have episodeSpan : established inc.agreed inc.proto = true →
              row.congestion.recovery = .Fast →
              row.send.max.val + max row.send_cold.loss_flight.val 1 -
                (row.congestion.recover.val + 1) < 2147483648 := by
            intro opened fast
            exact TcpLayerTopDataCong.episode_span_of_saved_flight matched hft opened hpre.diff
              (saved_flight_from_log matched hvalid hft opened fast) fast
          have historyAfter : established inc.agreed inc.proto = true →
              rowAvoidanceHistory row1 afterInc := by
            intro opened
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, prior⟩ := matched.cong_sync hft opened
            exact rowAvoidanceHistory_backoff row row1 inc s0.clock.val
              (rtoCong inc row row1.congestion) (!rtoZwp row && ectEver inc.proto)
              (rtoR1Hit row s0.clock) (rtoR1Report row s0.clock)
              prior.2.1 (keptParts .sendUna (by decide)) (keptParts .sendMax (by decide))
              congestion.2.2.2.2.1
          obtain ⟨validAfter, _, matchAfter, containsAfter⟩ :=
            row_matches_backoff hinv matched hbranch hrun0 hsamples hvalid htimed hresent hretry
              episodeSpan historyAfter
          have hhostRead : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
              (toHostLog (l ++ evs)) records :=
            host_reads_backoff hR hnamed hcs_last holdTimes matched.not_ended validAfter
          have hactual : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst row s0.clock row1 := by
            simp only [TickRun, show (row.timers.wake.val ≤ s0.clock.val ∧
              row.timers.wake.val < seq.FAR.val) ∨ (s0.clock = seq.FAR ∧ row.incarnation.tw_at_far = true)
              from Or.inl hwake, ↓reduceIte]
            exact hrun_bumped
          have hliveResult : stateClosed row.state = false := by
            cases answer : stateClosed row.state
            · rfl
            · exact (hlive ((stateClosed_iff _).mp answer)).elim
          have hselectedTick : Tcp.tick_row_for_take mem s0 slot s0.clock = ok (false, installed) := by
            rw [tick_row_for_take_spec mem s0 slot s0.clock row row1 back hmut hactual,
              hstate, backToListen_same]
            simp only [Bool.false_eq_true, ↓reduceIte, hliveResult, installed]
          obtain ⟨hcl_eq, hinsta_eq⟩ := Prod.mk.inj (ok_inj (htick.symm.trans hselectedTick))
          subst hcl_eq; subst hinsta_eq
          obtain ⟨_, hframe, currentSlot, reportFlags, adviceFlags, step⟩ :=
            slot_step_backoff hinv hslot hmut hcs_last hbranch hrun0 hselectedTick
          have update := TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := row1) hmut
          have goodSlot := slot_inv_backoff hinv hbranch hrun0 reportFlags adviceFlags step matchAfter
          have logEq : afterInc.proto = cwOpt (!rtoZwp row && ectEver inc.proto) s0.clock.val inc.proto := by
            change proj (entries (Inc.appendOwn inc ((rtoEntries inc row row1.congestion s0.clock).map Ev.entry)).log) = _
            rw [appendOwn_entries, entries_map_entry, rtoEntries, proj_backoff]
            rfl
          obtain ⟨_, _, _, pending, _⟩ := hRel.host_queue.pending_reports_match
          obtain ⟨pendingAfter, reportsAfter⟩ := backoff_reports fields (pending slot row hslot)
          have facts : ∀ e ∈ es,
              let x := closeEv nm inc.pair e
              let tag := TcpLayerTopTimersTickReads.tickTag inc.pair e
              x.below = [] ∧ x.above = [] ∧ x.up = [] ∧ x.down = [] ∧ x.time = some s0.clock.val ∧
              tag.ev.isOpen = false ∧ tag.ev.time = some s0.clock.val ∧
              ∀ owed, owedStep owed x = some owed := by
            intro e found
            change e ∈ rtoEntries inc row row1.congestion s0.clock at found
            rcases mem_backoff found with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;>
              exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
          have quiet : ∀ x ∈ evs,
              x.below = [] ∧ x.above = [] ∧ x.up = [] ∧ x.down = [] ∧ x.time = some s0.clock.val ∧
              ∀ owed, owedStep owed x = some owed := by
            intro x found
            obtain ⟨entry, member, rfl⟩ := (List.mem_map (f := closeEv nm inc.pair)).1 found
            obtain ⟨a, b, c, d, time, _, _, owed⟩ := facts entry member
            exact ⟨a, b, c, d, time, owed⟩
          have tagQuiet : ∀ x ∈ tags, x.ev.isOpen = false ∧ x.ev.time = some s0.clock.val := by
            intro x found
            obtain ⟨entry, member, rfl⟩ :=
              (List.mem_map (f := TcpLayerTopTimersTickReads.tickTag inc.pair)).1 found
            obtain ⟨_, _, _, _, _, openCall, time, _⟩ := facts entry member
            exact ⟨openCall, time⟩
          have holdRec : RowRecords (runsLaw laws) row inc := (hRec slot row hslot).last inc hlast
          have hlastRec1 : LastRecords (runsLaw laws) row1 (records (slotRecordId slot row1)) := by
            rw [recordId_of_generation fields.generation_eq]
            change LastRecords (runsLaw laws) row1
              (TcpLayerTopTimersTickReads.csAppend cs nm init inc (es.map Ev.entry) (slotRecordId slot row))
            rw [step.cs'_nm]
            exact lastRecords_close_open_rto_backoff hinv matched holdRec hco hstate hbranch hrun0
              hretry containsAfter
          have framed : TcpTopRel mem laws config key installed (l ++ evs) h ∧
              ∃ cs',
                HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
                  (toHostLog (l ++ evs)) cs' ∧
                RowsInv mem laws config key installed cs' (l ++ evs) ∧
                NotBeforeInv mem laws installed cs' (l ++ evs) ∧
                DueInv mem laws installed cs' (l ++ evs) ∧
                (∀ n, n ≠ slotRecordId slot row → cs' n = cs n) ∧ cs' = records := by
            refine TcpLayerTopTimersTickFrameLog.rel_of_slot_update_log (xs := tags)
              (recordsFit := fun cs' => cs' = records) hRel hslot update
              TcpLayerTopTimersTickHost.raiseFlags_ro TcpLayerTopTimersTickHost.raiseFlags_ao
              fields.generation_eq (keptParts .ends (by decide)) (keptParts .bound (by decide))
              fields.reset_eq hlive (Or.inl hstate)
              (fun _ bit => ⟨hlive, fields.deferred_eq ▸ bit⟩)
              (TcpLayerTopTimersTickCloseLog.toHostLog_closeEvs nm inc.pair es)
              (TcpLayerTopTimersTickCloseLog.closeEvs_no_wire_close (by
                intro e found _
                rcases mem_backoff found with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;>
                  intro equal <;> cases equal))
              (fun x found => (tagQuiet x found).1) (fun x found => (tagQuiet x found).2)
              (fun x found => by obtain ⟨a, b, c, d, _⟩ := quiet x found; exact ⟨a, b, c, d⟩)
              (fun x found => (quiet x found).2.2.2.2.1)
              (fun owed x found => (quiet x found).2.2.2.2.2 owed)
              reportsAfter pendingAfter hR hRows hNB hDue ?_
            intro _
            refine ⟨records, afterInc, hhostRead, step.cs'_other, ?_, ?_, ?_, ?_, goodSlot,
              (fun impossible => (hlive (hstate.symm.trans impossible)).elim),
              (fun _ => matchAfter), rfl⟩
            · intro c found
              have installedLast : records (slotRecordId slot row) = init ++ [afterInc] := step.cs'_nm
              rw [installedLast] at found
              rw [hcs_last, List.dropLast_concat]
              rcases List.mem_append.1 found with present | final
              · exact Or.inl present
              · exact Or.inr (List.mem_singleton.1 final)
            · exact hRows.reopen_no_syn_data nm hnamed inc hmember
            · intro listening
              have ended := TcpLayerTopTimersTickEcnShape.ended_of_nextStart_listen
                afterInc.toConn listening
              change TcpProtoSpec.ended afterInc.proto = true at ended
              rw [logEq, ended_cw, matched.not_ended] at ended
              cases ended
            · rw [logEq, crossingSyns_cw, ourSyns_cw, peerSyns_cw]
              exact hRows.all_syns_ws nm hnamed inc hmember
          obtain ⟨kept, chosen, reads', rows', nb', due', off, rfl⟩ := framed
          have hrec' : RecordsInv laws installed records :=
            recordsInv_of_slotUpdate hRec update hslot off (fun _ => hlastRec1)
          have atNow : (tcpHostForm config.receive_bytes key).At s0.clock.val evs :=
            TcpLayerTopTimersTickShared.at_of_time_list _ (fun x found => (quiet x found).2.2.2.2.1)
          have own : ∀ e ∈ evs, (tcpHostForm config.receive_bytes key).Own e :=
            fun x found => ⟨(quiet x found).1, (quiet x found).2.1⟩
          have rowOut := tick_row_out_of_due hslot hmut (Or.inl hwake) hactual (Or.inl hstate)
            ⟨evs, kept, atNow, own⟩ hselectedTick
          have onTime' : OnTime (tcpHostForm config.receive_bytes key) l evs s0.clock.val s0.clock.val :=
            (onTime_backoff_of_step hRel hR hRows kept reads' rows' step update.clock hlive hstate
              logEq atNow own
              (fun _ found t feedback same => by
                obtain ⟨x, _, rfl⟩ := List.mem_map.1 found
                cases x <;> simp [TcpLayerTopTimersTickCloseLog.closeEv] at same)).2.2
          have closedIff : (false = true ↔ row1.state = .Closed) :=
            ⟨fun h => Bool.false_ne_true h |>.elim, fun hc => absurd (hstate.symm.trans hc) hlive⟩
          exact ⟨false, installed, row1, evs, records, hselectedTick, rowOut, hframe, currentSlot,
            closedIff, Or.inl hstate, mkPlus installed evs records kept reads' ⟨rows', hrec'⟩ nb' due',
            reads', ⟨rows', hrec'⟩, nb', due', off, own, atNow, onTime'⟩
      · by_cases held : row.ecn.timer_hold = true
        · have release : TcpLayerTopTimersTickEcnShape.TickEcnRelease row s0.clock :=
            ⟨hnotTw, hwake, hnoIdle.1, hret, houtstanding, held⟩
          cases marker : row.retrans.first_handoff with
          | None =>
            -- Branch 4: legacy ECN timer-hold release with `first_handoff = .None` (`closed = false`).
            obtain ⟨out, es, kept, atNow, own, onTime', frame, cs', reads', rows', nb', due',
              off, hgen1, currentSlot, pre, inc, hcs_last, hlastLog⟩ :=
              TcpLayerTopTimersTickEcnRel.tick_row_out_ecn_release_with_last
                hRel hR hRows hNB hDue rfl hslot hmut release marker
                (hinputs.2.2 release marker) hrun_bumped htick
            obtain ⟨_, _, _, _, _, _, cur, curSlot', closedIff, stateOf⟩ := id out
            have hcurEq : cur = row1 := slot_row_eq curSlot' currentSlot
            subst cur
            have hlast : (cs (slotRecordId slot row)).getLast? = some inc := by simp [hcs_last]
            have hcs'_eq : cs' (slotRecordId slot row) =
                pre ++ [extendLast inc (.entry (.timerExpired s0.clock.val))] :=
              hlastLog.elim (fun htw => absurd htw.1 hco.ne_timeWait) (fun hntw => hntw.2)
            obtain ⟨_, rowI, r2, a', at', pt', wt', hk, hr2_call, hack_s, _, _, hrow1_eq⟩ :=
              TcpLayerTopTimersTickEcnShape.tick_ecn_shape
                mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                hinv rfl release marker hrun0
            obtain ⟨mask, hmask, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec
              mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
              { rowI with
                incarnation.timers := { rowI.timers with retransmit := seq.FAR },
                incarnation.ecn := { rowI.ecn with timer_hold := false } }
            have hr2_eq : r2 = { rowI with
                incarnation.cold_mask := mask,
                incarnation.timers := { rowI.timers with retransmit := seq.FAR },
                incarnation.ecn := { rowI.ecn with timer_hold := false } } :=
              ok_inj (hr2_call.symm.trans hmask)
            have hstate1 : row1.state = row.state := by
              rw [hrow1_eq, hr2_eq]
              exact (TcpLayerTopTimersTickCalmIdle.idleKept_fields hk).1
            have hunaEq : row.send.una = row.send.max :=
              UScalar.eq_of_val_eq (by have := hpre.una; omega)
            obtain ⟨inc0, hlast0, matched0, _⟩ :=
              TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc hRows hslot hft
            rw [hlast] at hlast0
            obtain rfl := Option.some.inj hlast0
            have hsackInv : TcpLayerSackInv.RunsInv (runsLaw laws) row.sacked
                row.send.una.val row.send.max.val :=
              hinv.slot_wf.2.2.2.2.2.2.1
            have hlastRec1 : LastRecords (runsLaw laws) row1 (cs' (slotRecordId slot row1)) := by
              rw [recordId_of_generation hgen1, hcs'_eq]
              exact lastRecords_close_open_ecn_release matched0 ((hRec slot row hslot).last inc hlast)
                hco hstate1 (hpre.iss hft) hunaEq marker hsackInv hle_now hk hr2_eq hack_s hrow1_eq
            have hrec' : RecordsInv laws after cs' := by
              intro j r' hslot'
              by_cases hji : j = slot
              · subst j
                rw [slot_row_eq hslot' currentSlot]
                exact hlastRec1
              · have holdSlot : SlotSome mem s0 j r' := (frame.slotSome_iff_of_ne hji).mp hslot'
                have hneId : slotRecordId j r' ≠ slotRecordId slot row :=
                  fun heq => hji (TcpLayerTopTimersTickFrameLog.slotRecordId_eq_iff heq)
                rw [off _ hneId]
                exact hRec j r' holdSlot
            exact ⟨closed, after, row1, es, cs', htick, out, frame, currentSlot, closedIff,
              stateOrOf row1 stateOf, mkPlus after es cs' kept reads' ⟨rows', hrec'⟩ nb' due',
              reads', ⟨rows', hrec'⟩, nb', due', off, own, atNow, onTime'⟩
          | Deferred =>
            by_cases hdDue : DeferredDeadlineDue row s0.clock
            · -- Branch 6b: held-deferred expiry (`heldExpiry` via `TickDeferredPlusReceipt`).
              obtain ⟨out, es, kept, atNow, own, cs', reads', rowsPlus', nb', due', off, onTime'⟩ :=
                (hdeferred houtstanding).heldExpiry s0 after cs l h slot row closed
                  hRel hR hRowsPlus hNB hDue hslot ⟨⟨release, marker⟩, hdDue⟩ htick
              obtain ⟨_, _, _, _, frame, _, cur, currentSlot, closedIff, stateOf⟩ := id out
              exact ⟨closed, after, cur, es, cs', htick, out, frame, currentSlot, closedIff,
                stateOrOf cur stateOf, mkPlus after es cs' kept reads' rowsPlus' nb' due',
                reads', rowsPlus', nb', due', off, own, atNow, onTime'⟩
            · -- The pacing hold expires while the first handoff remains deferred.
              let es := [TcpLayerTopTimersTickCloseLog.closeEv (slotRecordId slot row)
                (endsToPair row.ends) (.ecnHoldReleased s0.clock.val)]
              obtain ⟨out, frame, kept, atNow, own, timed, cs', reads', rows', nb', due', other, recStep,
                _, _, currentSlot⟩ :=
                tick_row_out_held_future_with_last hRel hR hRows hNB hDue rfl hslot hmut
                  ⟨release, marker⟩ hdDue hco.ne_timeWait hrun_bumped htick
              obtain ⟨_, _, _, _, _, _, cur, curSlot', closedIff, stateOf⟩ := id out
              have hcurEq : cur = row1 := slot_row_eq curSlot' currentSlot
              subst cur
              have rowsPlus' : RowsInvPlus mem laws config key after cs' (l ++ es) :=
                ⟨rows', recStep hRec⟩
              exact ⟨closed, after, row1, es, cs', htick, out, frame, currentSlot, closedIff,
                stateOrOf row1 stateOf, mkPlus after es cs' kept reads' rowsPlus' nb' due',
                reads', rowsPlus', nb', due', other, own, atNow, timed⟩
        · -- Branch 6a: unheld deferred-RTO expiry (`unheld` via `TickDeferredPlusReceipt`).
          have hnoHold : row.ecn.timer_hold = false := Bool.eq_false_iff.mpr held
          obtain ⟨out, es, kept, atNow, own, cs', reads', rowsPlus', nb', due', off, onTime'⟩ :=
            (hdeferred houtstanding).unheld s0 after cs l h slot row closed
              hRel hR hRowsPlus hNB hDue hslot ⟨hnotTw, hwake, hnoIdle, hret, houtstanding, hnoHold⟩
              htick
          obtain ⟨_, _, _, _, frame, _, cur, currentSlot, closedIff, stateOf⟩ := id out
          exact ⟨closed, after, cur, es, cs', htick, out, frame, currentSlot, closedIff,
            stateOrOf cur stateOf, mkPlus after es cs' kept reads' rowsPlus' nb' due',
            reads', rowsPlus', nb', due', off, own, atNow, onTime'⟩
    · -- Branch 7: calm tick (`closed = false`, `events = []`).
      have hcalm : TcpLayerTopTimersTickCalm.TickCalm
          { row with now := if s0.clock > row.now then s0.clock else row.now } s0.clock := by
        change TcpLayerTopTimersTickCalm.TickCalm row s0.clock
        exact ⟨hnotTw, fun _ => ⟨hnoIdle.1, hnoIdle.2, hret⟩⟩
      obtain ⟨out, kept, rows', nb', due'⟩ :=
        TcpLayerTopTimersTickRelCalm.tick_row_out_calm_with_records
          hRel hR hRows hNB hDue rfl hslot hdue hcalm htick
      obtain ⟨_, _, _, _, frame, _, cur, currentSlot, closedIff, stateOf⟩ := id out
      have hspec := TcpLayerTopTimersTickRto.output_tick_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row s0.clock hpre.iss hpre.una hpre.diff hpre.mss hpre.cfg hpre.valid hpre.bounded
        hpre.rto_lo hpre.rto_hi hpre.idle_exact
      dsimp only at hspec
      have hnow_eq : (if row.now.val < s0.clock.val then s0.clock else row.now) = s0.clock := by
        split
        · rfl
        · rename_i hn; exact UScalar.eq_of_val_eq (by omega)
      rw [hnow_eq] at hspec
      obtain ⟨row', htick', _, _, hwake_spec⟩ := hspec
      have hr1_eq : row1 = row' := ok_inj (hrun0.symm.trans htick')
      subst hr1_eq
      obtain ⟨closedI, rowI, hidl, _, hcf⟩ := hwake_spec ⟨hwake, hnotTw⟩
      obtain ⟨rI', hI'⟩ := TcpLayerTopTimersTickCalmIdle.idle_due_kept_of
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        ({ ({ row with now := s0.clock } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
        s0.clock hpre.iss hpre.idle_exact hnoIdle
      have hpair : (closedI, rowI) = (false, rI') := ok_inj (hidl.symm.trans hI')
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      obtain ⟨hk, _⟩ := TcpLayerTopTimersTickCalmIdle.idle_due_kept
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        ({ ({ row with now := s0.clock } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
        rowI s0.clock hpre.iss hpre.idle_exact hI'
      obtain ⟨f1, f2, _, _, _, _, _, _, _, _, _, _, _, _, f15, _, _, _, _, _, _⟩ :=
        TcpLayerTopTimersTickCalmIdle.idleKept_fields hk
      obtain ⟨row2, hstep2, a', at', pt', wt', hack_s, _, _, hrow1_eq⟩ := hcf rfl
      have hnoRetI : ¬ (rowI.timers.retransmit.val ≤ s0.clock.val ∧
          rowI.timers.retransmit.val < seq.FAR.val) := by
        rw [f15]; exact hret
      rw [ite_eq_right hnoRetI] at hstep2
      subst hstep2
      have hstate1 : row1.state = row.state := by rw [hrow1_eq]; exact f1
      have hgen1 : row1.generation = row.generation := by rw [hrow1_eq]; exact f2
      have hcurEq : cur = row1 := by
        have hafterEq := (hdirect (hco.backToListen_false row1.state)).2
        have hup := TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := row1) hmut
        have hslot1 : SlotSome mem after slot row1 := by
          rw [hafterEq]
          exact (TcpLayerTopTimersTickFrame.slot_cases hup hslot slot row1).2 (Or.inl ⟨rfl, rfl⟩)
        exact slot_row_eq currentSlot hslot1
      subst cur
      have hrec' : RecordsInv laws after cs := by
        intro j r' hslot'
        by_cases hji : j = slot
        · subst j
          rw [slot_row_eq hslot' currentSlot, recordId_of_generation hgen1]
          exact lastRecords_close_open_calm_tick (hRec slot row hslot) hco hstate1 hle_now hk
            hack_s hrow1_eq
        · exact hRec j r' ((frame.slotSome_iff_of_ne hji).mp hslot')
      have kept' : TcpTopRel mem laws config key after (l ++ []) h := by
        simpa only [List.append_nil] using kept
      have reads' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
          (toHostLog (l ++ [])) cs := by
        simpa only [List.append_nil] using hR
      have rowsPlus' : RowsInvPlus mem laws config key after cs (l ++ []) := by
        rw [List.append_nil]; exact ⟨rows', hrec'⟩
      have nb'' : NotBeforeInv mem laws after cs (l ++ []) := by
        simpa only [List.append_nil] using nb'
      have due'' : DueInv mem laws after cs (l ++ []) := by
        simpa only [List.append_nil] using due'
      exact ⟨closed, after, row1, [], cs, htick, out, frame, currentSlot, closedIff,
        stateOrOf row1 stateOf, mkPlus after [] cs kept' reads' rowsPlus' nb'' due'',
        reads', rowsPlus', nb'', due'', fun _ _ => rfl,
        fun _ h0 => absurd h0 List.not_mem_nil,
        fun _ h0 => absurd h0 List.not_mem_nil,
        fun h0 => by simpa only [List.append_nil] using h0⟩

/-- **Arrival-level 7-branch due-tick producer over `TcpTopInvPlus`:**
steps the host clock (`Tcp.step_clock`) and runs `close_open_due_tick_plus`, upgrading
`TcpLayerTopTimersTickRtoOk.arrival_due_tick_records` to carry `RowsInvPlus` and `TcpTopInvPlus`
across every branch for any `IsCloseOrOpenState` row. -/
theorem close_open_arrival_due_tick_plus {laws : TcpStorageLaws mem} {config : memory.Config}
    {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn}
    (now : U64)
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rowsPlus : RowsInvPlus mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l)
    (dueBefore : DueInv mem laws s cs l)
    (present : SlotSome mem s i row)
    (hco : IsCloseOrOpenState row.state)
    (hwake : row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake.val < seq.FAR.val)
    (inputs : TcpLayerTopTimersTickRtoOk.TickRecordInputsCs laws config key cs i row (effNow s now))
    (deferred : ¬ row.send.una.val < row.send.max.val →
      TickDeferredPlusReceipt laws config key) :
    let eff := effNow s now
    let clocked := stepped s now
    let clockEvents : List (CallsEv Msg) := if now > s.clock then [.clockTick now.val] else []
    ∃ closed after current events cs',
      Tcp.step_clock mem s now = ok (eff, clocked) ∧
      Tcp.tick_row_for_take mem clocked i eff = ok (closed, after) ∧
      TickFrame mem clocked after i ∧
      SlotSome mem after i current ∧
      (closed = true ↔ current.state = .Closed) ∧
      (current.state = row.state ∨ current.state = .Closed) ∧
      TcpTopInvPlus mem laws config key after (l ++ (clockEvents ++ events)) h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ (clockEvents ++ events))) cs' ∧
      RowsInvPlus mem laws config key after cs' (l ++ (clockEvents ++ events)) ∧
      NotBeforeInv mem laws after cs' (l ++ (clockEvents ++ events)) ∧
      DueInv mem laws after cs' (l ++ (clockEvents ++ events)) ∧
      (∀ n, n ≠ slotRecordId i row → cs' n = cs n) ∧
      (∀ e ∈ events, (tcpHostForm config.receive_bytes key).Own e) ∧
      (tcpHostForm config.receive_bytes key).At eff.val (clockEvents ++ events) ∧
      OnTime (tcpHostForm config.receive_bytes key) l (clockEvents ++ events) eff.val eff.val := by
  dsimp only
  let clocked := stepped s now
  obtain ⟨step, rowsSame, clockSame, time, clockedRel, clockedReads, clockedRows,
    clockedNotBefore, clockedDue, atClock, timelyClock⟩ :=
    TcpLayerTopTimersReset.step_clock_rel_with_reads now rel reads rowsPlus.1 notBefore dueBefore
  have clockedSlot : SlotSome mem clocked i row := by
    unfold SlotSome
    rw [show clocked.rows = s.rows from rowsSame]
    exact present
  have clockedRec : RecordsInv laws clocked cs := by
    intro j r' hslot'
    exact rowsPlus.2 j r' (by unfold SlotSome at hslot' ⊢; rwa [← rowsSame])
  have clockedRowsPlus : RowsInvPlus mem laws config key clocked cs
      (l ++ if now > s.clock then [.clockTick now.val] else []) :=
    ⟨clockedRows, clockedRec⟩
  obtain ⟨closed, after, current, events, cs', htick, _, hframe, currentSlot, isClosed, stateOf,
    hplus, keptReads, keptRowsPlus, keptNotBefore, keptDue, other, own, atTick, timelyTick⟩ :=
    close_open_due_tick_plus clockedRel clockedReads clockedRowsPlus clockedNotBefore clockedDue
      clockSame clockedSlot hco hwake inputs deferred
  rw [← time] at atClock timelyClock
  refine ⟨closed, after, current, events, cs', step, htick, hframe, currentSlot, isClosed, stateOf,
    ?_, ?_, ?_, ?_, ?_, other, own, ?_, ?_⟩
  · simpa only [List.append_assoc] using hplus
  · simpa only [List.append_assoc] using keptReads
  · simpa only [List.append_assoc] using keptRowsPlus
  · simpa only [List.append_assoc] using keptNotBefore
  · simpa only [List.append_assoc] using keptDue
  · intro e member t timeOf
    exact (List.mem_append.1 member).elim (fun h0 => atClock e h0 t timeOf)
      (fun h0 => atTick e h0 t timeOf)
  · intro recoverable
    simpa only [List.append_assoc] using timelyTick (timelyClock recoverable)

end UnifiedDueTick

/-! ## Section 3: Due `CLOSING` and `LAST-ACK` arrival producers over `TcpTopInvPlus` -/

section ClosingDuePlus

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Due `CLOSING` or `LAST-ACK` arrival tick over `TcpTopInvPlus`:**
specializes `close_open_arrival_due_tick_plus` to `row.state = .Closing ∨ row.state = .LastAck`
with `TickRecordSoundResidual`. -/
theorem closing_due_tick_plus
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn}
    (now : U64)
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rowsPlus : RowsInvPlus mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l)
    (dueBefore : DueInv mem laws s cs l)
    (present : SlotSome mem s i row)
    (state : row.state = .Closing ∨ row.state = .LastAck)
    (hwake : row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake.val < seq.FAR.val)
    (res : TickRecordSoundResidual laws cs i row (effNow s now))
    (deferred : ¬ row.send.una.val < row.send.max.val →
      TickDeferredPlusReceipt laws config key) :
    let eff := effNow s now
    let clocked := stepped s now
    let clockEvents : List (CallsEv Msg) := if now > s.clock then [.clockTick now.val] else []
    ∃ closed after current events cs',
      Tcp.step_clock mem s now = ok (eff, clocked) ∧
      Tcp.tick_row_for_take mem clocked i eff = ok (closed, after) ∧
      TickFrame mem clocked after i ∧
      SlotSome mem after i current ∧
      (closed = true ↔ current.state = .Closed) ∧
      (current.state = row.state ∨ current.state = .Closed) ∧
      TcpTopInvPlus mem laws config key after (l ++ (clockEvents ++ events)) h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ (clockEvents ++ events))) cs' ∧
      RowsInvPlus mem laws config key after cs' (l ++ (clockEvents ++ events)) ∧
      NotBeforeInv mem laws after cs' (l ++ (clockEvents ++ events)) ∧
      DueInv mem laws after cs' (l ++ (clockEvents ++ events)) ∧
      (∀ n, n ≠ slotRecordId i row → cs' n = cs n) ∧
      (∀ e ∈ events, (tcpHostForm config.receive_bytes key).Own e) ∧
      (tcpHostForm config.receive_bytes key).At eff.val (clockEvents ++ events) ∧
      OnTime (tcpHostForm config.receive_bytes key) l (clockEvents ++ events) eff.val eff.val :=
  close_open_arrival_due_tick_plus now rel reads rowsPlus notBefore dueBefore present
    (IsCloseOrOpenState.of_closing state) hwake
    (tickRecordInputs_of_sound_residual now rel reads rowsPlus present res)
    deferred

/-- **Due `LAST-ACK` arrival tick over `TcpTopInvPlus`:**
requires no `TickDeferredPlusReceipt`, since
`lastAck_una_lt_max` rules out `¬ (row.send.una < row.send.max)` unconditionally. -/
theorem lastAck_due_tick_plus
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn}
    (now : U64)
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rowsPlus : RowsInvPlus mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l)
    (dueBefore : DueInv mem laws s cs l)
    (present : SlotSome mem s i row)
    (state : row.state = .LastAck)
    (hwake : row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake.val < seq.FAR.val)
    (res : TickRecordSoundResidual laws cs i row (effNow s now)) :
    let eff := effNow s now
    let clocked := stepped s now
    let clockEvents : List (CallsEv Msg) := if now > s.clock then [.clockTick now.val] else []
    ∃ closed after current events cs',
      Tcp.step_clock mem s now = ok (eff, clocked) ∧
      Tcp.tick_row_for_take mem clocked i eff = ok (closed, after) ∧
      TickFrame mem clocked after i ∧
      SlotSome mem after i current ∧
      (closed = true ↔ current.state = .Closed) ∧
      (current.state = row.state ∨ current.state = .Closed) ∧
      TcpTopInvPlus mem laws config key after (l ++ (clockEvents ++ events)) h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ (clockEvents ++ events))) cs' ∧
      RowsInvPlus mem laws config key after cs' (l ++ (clockEvents ++ events)) ∧
      NotBeforeInv mem laws after cs' (l ++ (clockEvents ++ events)) ∧
      DueInv mem laws after cs' (l ++ (clockEvents ++ events)) ∧
      (∀ n, n ≠ slotRecordId i row → cs' n = cs n) ∧
      (∀ e ∈ events, (tcpHostForm config.receive_bytes key).Own e) ∧
      (tcpHostForm config.receive_bytes key).At eff.val (clockEvents ++ events) ∧
      OnTime (tcpHostForm config.receive_bytes key) l (clockEvents ++ events) eff.val eff.val :=
  have hlt : row.send.una.val < row.send.max.val := lastAck_una_lt_max rel present state
  closing_due_tick_plus now rel reads rowsPlus notBefore dueBefore present (.inr state) hwake res
    (fun _ _ hheld _ => absurd hlt hheld.1.2.2.2.2.1)
    (fun hnot => absurd hlt hnot)

/-- **Post-kept-tick `CLOSING` / `LAST-ACK` arrival handler over `RowsInvPlus`:**
discharges all arrival outcomes (`reset`, `nonProc`, `Go`, and `LAST-ACK -> CLOSED`) on the
post-tick host `(after1, cs1, l ++ events)` using `rowsPlus1 : RowsInvPlus` directly, with
**zero** `challengeCountOk`, **zero** `unaIssCrossingOffers`, and **zero** `lastAckFinAckedLog`. -/
theorem closing_due_kept_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {sy : Syns} {ce : Bool}
    {rows : Rw} {after1 : Tcp M Bf Rn Rw Ow} {cT0 : conn.Conn Bf Rn}
    {events : List (CallsEv Msg)} {cs1 : Nat → List (Inc Msg)}
    (state : row.state = .Closing ∨ row.state = .LastAck)
    (unicast : DestinationUnicast b)
    (relS : TcpTopRel mem laws config key { s with rows := rows } l h)
    (observed : ∃ proto dg src dst decoded,
      b = .Upward (.Transport proto dg) ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
      network_of src dst = ok (some net) ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
      syns_of dg = ok sy ∧ syn_ignored decoded.fields.flags sy net = ok false ∧
      Tcp.find_for mem { s with rows := rows } net decoded.fields.source_port
        decoded.fields.destination_port = ok (some i) ∧
      SlotSome mem { s with rows := rows } i row ∧ ce_of net dg = ok ce)
    (targetS : TargetsRow mem { s with rows := rows } b i row hasFin)
    (publicRun : ∀ r final, Tcp.take_general mem { s with rows := rows } net bytes sy ce now =
        ok (r, final) →
      (tcpTakes mem).arrive s now b = ok (.Done, final))
    (hstep : Tcp.step_clock mem { s with rows := rows } now =
      ok (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now,
        stepped ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now))
    (htick : Tcp.tick_row_for_take mem (stepped ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now) i
      (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now) = ok (false, after1))
    (frame : TickFrame mem (stepped ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now) after1 i)
    (curSlot : SlotSome mem after1 i cT0)
    (curState : cT0.state = row.state)
    (rel1 : TcpTopRel mem laws config key after1 (l ++ events) h)
    (reads1 : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ events)) cs1)
    (rowsPlus1 : RowsInvPlus mem laws config key after1 cs1 (l ++ events))
    (nb1 : NotBeforeInv mem laws after1 cs1 (l ++ events))
    (due1 : DueInv mem laws after1 cs1 (l ++ events))
    (at1 : (tcpHostForm config.receive_bytes key).At
      (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now).val events)
    (on1 : OnTime (tcpHostForm config.receive_bytes key) l events
      (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now).val
      (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now).val)
    (closeGoInputs : TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs) :
    ArriveObl mem laws config key s l h now b := by
  have rows1 := rowsPlus1.1
  obtain ⟨proto, dg, src, dst, decoded, hb_eq, haddr, hnet, hbytes, hdec, hsy, hign,
    hfind, hslot, hce⟩ := observed
  let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
  let now1 : U64 := effNow start now
  have hstepped : stepped start now = { start with clock := now1 } := by
    unfold stepped now1 effNow; split_ifs <;> rfl
  have hclk0 : Tcp.step_clock mem start now = ok (now1, { start with clock := now1 }) := by
    rw [hstep, hstepped]
  have htick0 : Tcp.tick_row_for_take mem { start with clock := now1 } i now1 = ok (false, after1) := by
    rw [← hstepped]; exact htick
  have hfind0 : Tcp.find_for mem { start with clock := now1 } net
      decoded.fields.source_port decoded.fields.destination_port = ok (some i) :=
    TcpLayerTopDataTake.find_for_congr mem start _ net _ _ rfl (fun _ => rfl) _ hfind
  have hclk1 : after1.clock = now1 := frame.clock.trans (by rw [hstepped])
  have hnow1_t : now1.val = (tcpHostForm config.receive_bytes key).clock l now := by
    show (effNow start now).val = (tcpHostForm config.receive_bytes key).clock l now
    rw [effNow_val]
    unfold Machines.Rfc.clock
    rw [← relS.clock_inv.clock_eq]
  have hce_eq : ce = dgCeBit dg :=
    Result.ok_injective (hce.symm.trans (ce_of_eq_dgCeBit haddr hnet))
  subst hce_eq
  -- Extract `cT0.now = now1`, `cT0.ends = row.ends`, and `rowTick cT0 now1 = ok cT0`
  have slotC : SlotSome mem (stepped start now) i row := by rw [hstepped]; exact hslot
  obtain ⟨oC, backC, hreadC, hmutC⟩ := laws.rows.1 (stepped start now).rows i
  obtain ⟨-, -, -, hrC⟩ := slotC
  rw [hrC] at hreadC
  obtain rfl := ok_inj hreadC
  obtain ⟨csA, -, hRowsA, hNbA, hDueA⟩ := relS.witness
  have h4tA : HasFourTuple row.state := (IsCloseOrOpenState.of_closing state).four
  have hwfA := TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRowsA hslot
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, a17, a18, _, _, _, _, _, _,
    _, a26, _⟩ := hwfA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4tA
  have hnsA : ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn).incarnation.state
      ≠ .SynReceived := (IsCloseOrOpenState.of_closing state).ne_synReceived
  have hwakeA := hNbA.timers_wake_eq i row hslot
  have hleA : row.now.val ≤ now1.val := by
    have h1 : row.now.val ≤ start.clock.val := relS.clock_inv.row_now_le i row hslot
    have h2 : now1.val = max now.val start.clock.val := effNow_val start now
    omega
  have htwA : row.incarnation.tw_at_far = false :=
    (hNbA.time_wait_only i row hslot (IsCloseOrOpenState.of_closing state).ne_timeWait).2
  obtain ⟨cT, htc, -, -, -, -, -, -, -, -, -, hendsT, -, -⟩ :=
    TcpLayerTopDataTick.output_tick_spec (bufLaw laws) (runsLaw laws)
      ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn)
      now1 hnsA hwfA.2.1 hwfA.1 a26.1 a17 a18
  have hbl_row : ∀ r' : conn.Conn Bf Rn, backToListen row.state r'.state = false :=
    fun r' => (IsCloseOrOpenState.of_closing state).backToListen_false r'.state
  have state1 : cT0.state = .Closing ∨ cT0.state = .LastAck := curState ▸ state
  have h4t1 : HasFourTuple cT0.state := (IsCloseOrOpenState.of_closing state1).four
  have ⟨hnow1, hends1, hrowTick1⟩ :
      cT0.now = now1 ∧ cT0.ends = row.ends ∧
      TcpLayerTopDataGeneralRowWith.rowTick mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst cT0 now1 = ok cT0 := by
    by_cases hdue1 : row.timers.wake.val ≤ now1.val ∧ row.timers.wake.val < seq.FAR.val
    · have hrun : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row now1 cT := by
        unfold TickRun
        simp only [show ((row.timers.wake.val ≤ now1.val ∧ row.timers.wake.val < seq.FAR.val) ∨
          (now1 = seq.FAR ∧ row.incarnation.tw_at_far = true)) from Or.inl hdue1, ↓reduceIte]
        exact htc
      have htickC := tick_row_for_take_spec mem (stepped start now) i now1 row cT backC hmutC hrun
      rw [hbl_row cT] at htickC
      simp only [Bool.false_eq_true, ↓reduceIte] at htickC
      obtain ⟨-, hafter⟩ := Prod.mk.inj (ok_inj (htick.symm.trans htickC))
      obtain ⟨-, hrdC⟩ := laws.rows.2.1 (stepped start now).rows i row backC hmutC cT
      have hrow1 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row after1.rows i = ok (some cT) := by
        rw [hafter]
        show mem.fictionet_corelayerRowsSelf_RowsConnInst.row (backC (some cT)) i = ok (some cT)
        rw [hrdC]; simp
      have hcurSlot := curSlot
      obtain ⟨-, -, -, hcur⟩ := hcurSlot
      rw [hrow1] at hcur
      have hcTeq : cT = cT0 := Option.some.inj (ok_inj hcur)
      subst cT
      have premA : TcpLayerTopCloseArriveClosingDueSurvive.TickPremises row :=
        TcpLayerTopTimersTickCloseRow.tick_premises
          (slotInv_of_invs relS.clock_inv relS.host_queue hRowsA hNbA hDueA hslot) h4tA
      have prem1 : TcpLayerTopCloseArriveClosingDueSurvive.TickPremises cT0 :=
        TcpLayerTopTimersTickCloseRow.tick_premises
          (slotInv_of_invs rel1.clock_inv rel1.host_queue rows1 nb1 due1 curSlot) h4t1
      have htick_raw : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row now1 = ok cT0 :=
        (TcpLayerTopTimersTickHost.output_tick_bumped _ _ _ _ row now1).symm.trans htc
      obtain ⟨hnow1', hrowTick1'⟩ := TcpLayerTopCloseArriveClosingDueSurvive.rowTick_after_tick
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row cT0 now1 premA prem1 state hleA hwakeA hdue1 htick_raw curState
      exact ⟨hnow1', hendsT, hrowTick1'⟩
    · let rowNow : conn.Conn Bf Rn := { row with now := if now1 > row.now then now1 else row.now }
      have hrun : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row now1 rowNow := by
        unfold TickRun
        have hnot : ¬ ((row.timers.wake.val ≤ now1.val ∧ row.timers.wake.val < seq.FAR.val) ∨
            (now1 = seq.FAR ∧ row.incarnation.tw_at_far = true)) := by
          rintro (h0 | ⟨-, h0⟩)
          · exact hdue1 h0
          · rw [htwA] at h0; cases h0
        simp only [hnot, ↓reduceIte]; rfl
      have htickC := tick_row_for_take_spec mem (stepped start now) i now1 row rowNow backC hmutC hrun
      rw [hbl_row rowNow] at htickC
      simp only [Bool.false_eq_true, ↓reduceIte] at htickC
      obtain ⟨-, hafter⟩ := Prod.mk.inj (ok_inj (htick.symm.trans htickC))
      obtain ⟨-, hrdC⟩ := laws.rows.2.1 (stepped start now).rows i row backC hmutC rowNow
      have hrow1 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row after1.rows i = ok (some rowNow) := by
        rw [hafter]
        show mem.fictionet_corelayerRowsSelf_RowsConnInst.row (backC (some rowNow)) i = ok (some rowNow)
        rw [hrdC]; simp
      obtain ⟨-, -, -, hcur⟩ := curSlot
      rw [hrow1] at hcur
      obtain rfl := Option.some.inj (ok_inj hcur)
      have hnow_eq : rowNow.now = now1 := by
        show (if now1 > row.now then now1 else row.now) = now1
        by_cases hgt : now1 > row.now
        · simp only [hgt, ↓reduceIte]
        · have hnotlt : ¬ (row.now.val < now1.val) := hgt
          simp only [hgt, ↓reduceIte]
          exact UScalar.eq_of_val_eq (by omega)
      have hng : ¬ (now1 > rowNow.now) := by rw [hnow_eq]; exact Nat.lt_irrefl _
      have hcond : ((rowNow.incarnation.timers.wake <= now1) &&
          (rowNow.incarnation.timers.wake < seq.FAR)) = false := by
        apply Bool.eq_false_iff.mpr
        intro h0
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
        exact hdue1 ⟨h0.1, h0.2⟩
      refine ⟨hnow_eq, rfl, ?_⟩
      unfold TcpLayerTopDataGeneralRowWith.rowTick
      dsimp only
      rw [hcond]
      simp [hng]
  -- Extract segment, record, and `RowRecords` facts on `(after1, cs1, L1, cT0)`
  let L1 : List (CallsEv Msg) := l ++ events
  have hL1 : (tcpHostForm config.receive_bytes key).clock L1 now1 = now1.val := by
    have hclock : after1.clock.val = (tcpHostForm config.receive_bytes key).latest L1 :=
      rel1.clock_inv.clock_eq
    unfold Machines.Rfc.clock
    rw [← hclock, hclk1]
    exact Nat.max_self _
  have hnow0 : cT0.now.val = (tcpHostForm config.receive_bytes key).clock L1 now1 := by
    rw [hL1, hnow1]
  have hwf1 := TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv rows1 curSlot
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    inc, hlast, hmatch, _⟩ := (rows1.slot_wf i cT0 curSlot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4t1
  obtain ⟨init, hcs_eq⟩ := List.getLast?_eq_some_iff.mp hlast
  have hrec1 : RowRecords (runsLaw laws) cT0 inc := (rowsPlus1.2 i cT0 curSlot).last inc hlast
  have hcnt_bound := TcpLayerTopChallengeWire.challengeCount_of_rowReads
    config.receive_bytes key hrec1.2.1 h4t1
  have hst6 : cT0.state = .Established ∨ cT0.state = .FinWait1 ∨ cT0.state = .FinWait2 ∨
      cT0.state = .CloseWait ∨ cT0.state = .Closing ∨ cT0.state = .LastAck :=
    state1.elim (fun hcl => .inr (.inr (.inr (.inr (.inl hcl)))))
      (fun hla => .inr (.inr (.inr (.inr (.inr hla)))))
  have hco : TcpLayerTopDataGeneralEnvTrace.CrossingOffers cT0 inc.agreed inc.proto :=
    hmatch.crossing_offers h4t1
  obtain ⟨rs, env⟩ := TcpLayerTopDataGeneralEnv.openEnv_of_slot rows1 curSlot hst6 hmatch
    (TcpLayerTopDataGeneralEnvTrace.envTrace_of_slot_of_crossingOffers rows1 reads1 curSlot hst6
      hlast hmatch hco)
  obtain ⟨hdp_eq, hsp_eq, hnet_m⟩ := find_for_conn_ends mem start net decoded.fields.source_port
    decoded.fields.destination_port i row hfind hslot h4tA
  rw [← hends1] at hdp_eq hsp_eq hnet_m
  have hnet_m_sym : NetMatches net cT0.ends.network := by
    cases h1 : net <;> cases h2 : cT0.ends.network <;> rw [h1, h2] at hnet_m <;>
      unfold NetMatches at hnet_m ⊢ <;> first | exact False.elim hnet_m | exact ⟨hnet_m.2.symm, hnet_m.1.symm⟩
  obtain ⟨_, _, _, haddr0, hnet0, _, _, hfam⟩ := dg_addresses_ok dg
  rw [haddr] at haddr0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective haddr0)
  rw [hnet] at hnet0; obtain rfl := Option.some.inj (Result.ok_injective hnet0)
  obtain ⟨hrem_a, hloc_a, hnet_pair⟩ := pair_addrs_and_network_of_match hfam hnet_m_sym
  have hpair_eq : endsToPair cT0.ends = inc.pair := hmatch.pair_eq h4t1
  rw [hpair_eq] at hrem_a hloc_a hnet_pair
  obtain ⟨_, hlen_max, _, h4do, _⟩ := decode_received_ok_hdr_facts hdec
  obtain ⟨sg, hseg, -, -, hseg_fl, -, -, hseg_at, hseg_text, -⟩ := seg_of_spec decoded bytes h4do
  have htext : sg.text.val ≤ 65535 := by omega
  have harrival : DecodedArrival b dg src dst net bytes decoded sg :=
    ⟨⟨proto, hb_eq⟩, haddr, hnet, hbytes, hdec, hseg⟩
  have hign_seg : syn_ignored sg.flags sy net = ok false := by rw [hseg_fl]; exact hign
  obtain ⟨hrecv, hrep, hsr, hsrcp, hdstp⟩ := takeSeg_facts hdec hseg
  let segSpec : Segment := TcpLayerTopDataGeneralGoHost.takeSeg hdec
  let arv : Arrival := dgArrival dg net segSpec
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [] }
  have hloc_port : arv.segment.header.dstPort = inc.pair.localSocket.port := by
    rw [← hpair_eq]; change segSpec.header.dstPort = _; rw [hdstp]; unfold endsToPair; rw [hdp_eq]
  have hrem_port : arv.segment.header.srcPort = inc.pair.remoteSocket.port := by
    rw [← hpair_eq]; change segSpec.header.srcPort = _; rw [hsrcp]; unfold endsToPair; rw [hsp_eq]
  have hfl : segSpec.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hsr.flags
  obtain ⟨hdis_f, hsyn_lg⟩ := syn_ignored_false_facts hsy hign_seg hfl
  have hdisc : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (netSwap (TcpSegmentRfc.netOf net)).localGroup)) = false := by
    change (discardsSyn arv ||
      (segSpec.header.flags.syn && (TcpLayerTopCloseArriveUntaken.netSwap (TcpSegmentRfc.netOf net)).localGroup)) = false
    rw [hdis_f, hsyn_lg]; rfl
  have hnc : ∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false :=
    fun x _ => crossingSynAck_false_of_synchronized inc.agreed inc.proto x env.phase
  have hnd : Lookup.discardsIngress arv = false := by
    change (_ || discardsSyn (dgArrival dg net segSpec)) = false
    exact Bool.or_eq_false_iff.mpr ⟨unicast _ _ _ _ _ hb_eq haddr hnet, hdis_f⟩
  have hce' : (if sackUsed cT0 decoded sg (dgCeBit dg) = true then dgCeBit dg else false) = true →
      arv.ce = true := by
    intro hc; change dgCeBit dg = true
    split at hc
    · exact hc
    · exact absurd hc Bool.false_ne_true
  have hsync1 : TcpLayerTopCloseArriveTotal.SyncState cT0.state :=
    state1.elim (fun hcl => .inr (.inr (.inr (.inr (.inl hcl)))))
      (fun hla => .inr (.inr (.inr (.inr (.inr hla)))))
  obtain ⟨final, hrun⟩ := TcpLayerTopCloseArriveTotal.arrive_open_general_with_sync_total_spec
    (mem := mem) (laws := laws) cT0 sg bytes
    (runSack cT0 decoded sg (dgCeBit dg)) (runSackLen cT0 decoded sg (dgCeBit dg))
    (if sackUsed cT0 decoded sg (dgCeBit dg) then dgCeBit dg else false)
    hsync1 hwf1 (rows1.cold_mask_sound _ _ curSlot) (by omega) (by omega)
  obtain ⟨ends, hends, -, -, -⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net
    decoded.fields.source_port decoded.fields.destination_port
  have hrow_arr := TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    cT0 cT0 after1.key decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port
    (dgCeBit dg) now1 ends hrowTick1
    (state1.elim (fun hcl => .inr (.inr (.inr (.inr (.inr (.inl hcl))))))
      (fun hla => .inr (.inr (.inr (.inr (.inr (.inr hla))))))) hends
  have hroute := TcpLayerTopCloseArriveSyncSpec.arrive_open_with_reduce_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    cT0 decoded sg bytes ends (dgCeBit dg) now1
    (TcpLayerTopCloseArriveSpec.reopenTwScope_false_of_state cT0 sg (close_state_ne state1).2.1)
    (Or.inl (close_state_ne state1).2.2.1)
    (IsCloseOrOpenState.of_closing state1).ne_synReceived
  dsimp only at hroute
  have harr : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst cT0 after1.key decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port (dgCeBit dg) now1 =
        ok (arrive.Reply.None, final) := by
    rw [hrow_arr, hroute]; exact hrun
  have outcome := TcpLayerTopDataGeneralClassifyRun.classify_general_with config.receive_bytes key
    (netSwap (TcpSegmentRfc.netOf net)) (bufLaw laws) (runsLaw laws) env now1.val (tcpOcts bytes.val)
    arv hsr (congrArg UScalar.val hnow1).symm hrecv hdisc hce' hrun
  have finish : ∀ (afterF : Tcp M Bf Rn Rw Ow) (es' : List (CallsEv Msg)),
      Tcp.take_general mem start net bytes sy (dgCeBit dg) now = ok (.Row i, afterF) →
      TcpTopRel mem laws config key afterF (L1 ++ es') (h ++ [.below b]) →
      (tcpHostForm config.receive_bytes key).At now1.val es' →
      OnTime (tcpHostForm config.receive_bytes key) L1 es' now1.val now1.val →
      ArriveObl mem laws config key s l h now b := by
    intro afterF es' htake hrelF hatF honF
    refine ⟨.Done, afterF, publicRun _ _ htake, trivial,
      Or.inl ⟨events ++ es', ?_, ?_, ?_, (fun h => by cases h), (fun _ h => by cases h)⟩⟩
    · exact (by simpa only [L1, List.append_assoc] using hrelF :
        TcpTopRel mem laws config key afterF (l ++ (events ++ es')) (h ++ [.below b]))
    · intro ev hev te hte
      rcases List.mem_append.mp hev with hm | hm
      · exact (at1 ev hm te hte).trans hnow1_t
      · exact (hatF ev hm te hte).trans hnow1_t
    · intro hrec
      rw [← hnow1_t] at hrec ⊢
      simpa only [L1, List.append_assoc] using honF (on1 hrec)
  have hrep_after : (cT0.reports.pending || after1.reports_owed) = after1.reports_owed := by
    cases hro : after1.reports_owed with
    | true => exact Bool.or_true _
    | false => rw [rel1.host_queue.reports_owed_sound hro i cT0 curSlot]; rfl
  cases outcome with
  | reset hnone hrecvR hseq hrst =>
    have hrst' : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = true := by rw [← hfl]; exact hrst
    obtain ⟨-, hres⟩ := TcpLayerTopDataGeneralOpenBranch.aogw_rst
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      cT0 sg bytes _ _ _ _ final hrun hrst'
    have hns : cT0.incarnation.state ≠ conn.State.SynReceived :=
      (IsCloseOrOpenState.of_closing state1).ne_synReceived
    obtain ⟨pos, hpos, c', hres', hat, -, -⟩ := TcpLayerTopCloseArriveSyncSpec.arrive_reset_sync_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      cT0 sg.seq hns env.next_lim env.wnd_le
    rw [hres] at hres'; obtain rfl := Result.ok_injective hres'
    have hsq : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
    have hseq' : sg.seq.val = cT0.recv.next.val % 4294967296 := by
      have e : segSpec.header.seq = TcpLayerTopDataGeneralRx.rxRcvNxt cT0 := hseq
      rw [hsr.seq, TcpLayerTopDataGeneralRx.rxRcvNxt, TcpLayerArrive.ofNat32_eq,
        Nat.mod_eq_of_lt hsq] at e
      exact e
    have hpos_v : pos.val = cT0.recv.next.val := by
      have hlimv : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
      obtain ⟨p, hp, hpv⟩ := TcpLayerAcceptable.ok_of_spec
        (TcpLayerAcceptable.lift_seq_spec cT0.recv.next sg.seq (by have := env.next_lim; omega))
      rw [hpos] at hp; obtain rfl := ok_inj hp
      rw [hpv]; exact (TcpLayerAcceptable.at_next _ _ env.next_lo hsq).mpr hseq'
    obtain ⟨cm, hc', hdef0, hsound⟩ := hat (UScalar.eq_of_val_eq hpos_v)
    subst hc'
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ :=
      TcpLayerTopCloseArriveClosingDueSurvive.take_general_closing_after_tick mem laws start net
        bytes sy (dgCeBit dg) now now1 hdec hseg hign_seg hfind0 hclk0 htick0 curSlot state1 harr
        (Or.inl rfl)
    let xR : Rx := TcpLayerTopDataGeneralRx.openRx cT0 now1.val (tcpOcts bytes.val) arv .reset false
      rs.queued none
    have hb : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (xR.input m)) := by
      rw [hb_eq]
      exact below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
    have hchallenge := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      cT0 (tcpOcts bytes.val) arv .reset false rs.queued false
      (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig inc.agreed (entries inc.log)
      hmatch.settings_reads.2.1 hmatch.settings_reads.2.2 hcnt_bound
      (fun ht => absurd ht Bool.false_ne_true)
    rw [hnow1] at hchallenge
    have hwf := rows1.slot_wf i cT0 curSlot
    have hnr : cT0.reset = conn.Reset.None := rows1.live_no_reset i cT0 curSlot (close_state_ne state1).1
    let afterR : Tcp M Bf Rn Rw Ow := { after1 with
      rows := rows_final
      reports_owed := true || after1.reports_owed }
    have H := TcpLayerTopDataArriveRst.arrive_reset_step_rel (x := xR) (m := m) (s' := afterR)
      (now := now1) (b := b) (rep := .aborted) (crep := .Aborted)
      rel1 reads1 rows1 nb1 due1 curSlot h4t1 (close_state_ne state1).2.1
      (by rw [env.phase]; intro h0; cases h0) hcs_eq hmatch rfl hL1.symm hb ⟨hloc_port, hrem_port, hloc_a.symm⟩
      (fun hr => absurd hr (by simp [xR, arv, dgArrival, TcpLayerTopDataGeneralRx.openRx]))
      ⟨hnd, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff reads1 rows1 inc.pair).mpr
        ⟨i, cT0, curSlot, h4t1, hpair_eq⟩⟩
      hchallenge
      (fun net' hnet' => by rw [hnet_pair] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvR)
      (by rw [hclk1]; exact (Nat.max_self _).symm)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl hcount hotherF hrowF
      rfl rfl (by show TcpLayerTopCloseSpec.resetOwes cT0.reset = false; rw [hnr]; rfl) rfl
      (fun hadv => rel1.host_queue.advice_owed_sound hadv i cT0 curSlot)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hwf.2.2.2.2.2.2.2.2.2.1 rfl (Or.inl ⟨rfl, rfl⟩)
      (by unfold resetReport; rw [env.phase]; rfl) rfl rfl rfl
      (TcpLayerTopCloseHelpers.ringWf_clear hwf.1) (TcpLayerTopCloseHelpers.ringWf_clear hwf.2.1)
      rfl rfl rfl rfl rfl rfl hdef0 hsound
      (by change cT0.now.val ≤ after1.clock.val; rw [hnow1, hclk1])
    obtain ⟨hR1, hAt, hOT⟩ := H
    rw [hL1] at hR1 hAt hOT
    exact finish afterR _ htake hR1 hAt hOT
  | nonProc act ceHon throttled _ hact hrecvN hrowN hece hreply hthrottle =>
    have hne : act ≠ .process := by rcases hact with rfl | rfl <;> decide
    obtain ⟨ak, ow, ch, ece, cm, rfl⟩ : ∃ ak ow ch ece cm,
        final = TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm := ⟨_, _, _, _, _, hrowN.eq⟩
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ :=
      TcpLayerTopCloseArriveClosingDueSurvive.take_general_closing_after_tick mem laws start net
        bytes sy (dgCeBit dg) now now1 hdec hseg hign_seg hfind0 hclk0 htick0 curSlot state1 harr
        (Or.inr ⟨(close_state_ne state1).1, (close_state_ne state1).2.2.2⟩)
    let xN : Rx := TcpLayerTopDataGeneralRx.openRxWithThrottle cT0 now1.val (tcpOcts bytes.val) arv
      act ceHon rs.queued none throttled
    have hb : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (xN.input m)) := by
      rw [hb_eq]
      exact below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
    have hchallenge := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      cT0 (tcpOcts bytes.val) arv act ceHon rs.queued throttled
      (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig inc.agreed (entries inc.log)
      hmatch.settings_reads.2.1 hmatch.settings_reads.2.2 hcnt_bound
      (fun ht => (hthrottle ht).2.2)
    rw [hnow1] at hchallenge
    have hon_of : cT0.agreed.stamps = conn.Stamps.On →
        TcpLayerTopDataGeneralRx.rxTsOn cT0 = true := by
      intro hst; show (match cT0.agreed.stamps with | .On => true | .Off => false) = true; rw [hst]
    have hnss : cT0.state ≠ .SynSent := (IsCloseOrOpenState.of_closing state1).ne_synSent
    have hts' : (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm).agreed.stamps =
        conn.Stamps.On →
        ∀ tc, tsState inc.agreed (inc.proto ++ [.received xN]) = some tc →
          tc.st.tsRecent = UInt32.ofNat
            (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm).ts_recent.val ∧
          tc.st.lastAckSent = UInt32.ofNat
            (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm).last_ack_sent.val ∧
          tc.lastRecordMs =
            (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm).recv_cold.ts_recent_at.val ∧
          (tc.st.tsRecentValid = false →
            TcpProtoSpec.tsIdleLimitMs <
              (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm).now.val -
              (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm).recv_cold.ts_recent_at.val) ∧
          (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm).last_ack_sent.val ≤
            (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm).recv.next.val ∧
          (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm).recv.edge.val -
            (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm).last_ack_sent.val ≤ 1073741824 := by
      intro hst tc htc
      have hT := TcpLayerTopDataGeneralRx.tsState_snoc_open_stay inc.agreed inc.proto cT0
        (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm) _
        env.peer_syn env.paws env.ts_now env.ts_some env.ts_sync rfl hne rfl rfl rfl (Nat.le_refl _)
        (hon_of hst) tc htc
      have hts := hmatch.ts_sync h4t1 hst
      obtain ⟨tc0, htc0⟩ := Option.isSome_iff_exists.mp (hts.1 hnss)
      have h6 := hts.2.2.2.2.2.2 tc0 htc0
      exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2, h6.2.2.2.2.1, h6.2.2.2.2.2⟩
    have hece' : eceOn (inc.proto ++ [.received xN]) = true ↔
        (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm).ecn.ece_owed = true := by
      show eceOn (inc.proto ++ [.received _]) = true ↔ ece = true
      rw [TcpLayerTopCloseArriveOpenFinRfc.eceOn_snoc_received_open]
      simp only [xN, TcpLayerTopDataGeneralRx.openRxWithThrottle, TcpLayerTopDataGeneralRx.openRx]
      have hece2 : ece = (cT0.ecn.ece_owed || ceHon) := hece
      have hbeq : (act == .process) = false := by simpa using hne
      cases ceHon with
      | true => simp [hece2]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hbeq, Bool.and_false]
        rw [hece2, Bool.or_false]
        exact (hmatch.ecn_sync h4t1).2.2.2.1
    let afterN : Tcp M Bf Rn Rw Ow := { after1 with
      rows := rows_final
      reports_owed := (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm).reports.pending ||
        after1.reports_owed }
    have H := TcpLayerTopDataArriveRfcCore.arrive_nonProcess_step_rel (x := xN) (m := m)
      (s' := afterN) (now := now1) (b := b)
      rel1 reads1 rows1 nb1 due1 curSlot h4t1 (close_state_ne state1).2.1
      (by rw [env.phase]; intro h0; cases h0) hcs_eq hmatch hact.symm (hnc xN rfl)
      (fun rs' hrs' => by rw [env.rcv] at hrs'; obtain rfl := Option.some.inj hrs'; rfl)
      hL1.symm hb ⟨hloc_port, hrem_port, hloc_a.symm⟩
      (fun hr => absurd hr (by simp [xN, arv, dgArrival, TcpLayerTopDataGeneralRx.openRxWithThrottle,
        TcpLayerTopDataGeneralRx.openRx]))
      ⟨hnd, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff reads1 rows1 inc.pair).mpr
        ⟨i, cT0, curSlot, h4t1, hpair_eq⟩⟩
      hchallenge
      (fun net' hnet' => by rw [hnet_pair] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvN)
      (by rw [hclk1]; exact (Nat.max_self _).symm)
      rfl rfl rfl rfl rfl hrep_after rfl rfl rfl hcount hotherF hrowF
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl
      hrowN.challenge_le (by change cT0.now.val ≤ after1.clock.val; rw [hnow1, hclk1])
      (Nat.le_refl _) hrowN.deferred hrowN.cold hrowN.owes_mono
      hrowN.ack_mono (fun h0 => Or.inl (hreply h0).1) (fun h0 => (hreply h0).2) hts' hece'
    obtain ⟨hR1, hAt, hOT⟩ := H
    rw [hL1] at hAt hOT
    exact finish afterN _ htake hR1 hAt hOT
  | ackStage hverd hflags hact hstep _ _ =>
    obtain ⟨ack, step, c2, hgo, hlift, hlo, hhi, hnotgo, _⟩ := hstep
    by_cases hstepGo : step = .Go
    · subst hstepGo
      obtain ⟨o', back', erow', emut'⟩ := laws.rows.1 after1.rows i
      have hcurSlot2 := curSlot
      obtain ⟨-, -, -, hr1⟩ := hcurSlot2
      rw [hr1] at erow'; obtain rfl := ok_inj erow'
      obtain ⟨ecount', eread'⟩ := laws.rows.2.1 after1.rows i cT0 back' emut' final
      let s' : Tcp M Bf Rn Rw Ow := { after1 with
        rows := back' (some final)
        reports_owed := final.reports.pending || after1.reports_owed }
      have hrep' : s'.reports_owed = (after1.reports_owed || cT0.reports.pending || final.reports.pending) := by
        change (final.reports.pending || after1.reports_owed) =
          (after1.reports_owed || cT0.reports.pending || final.reports.pending)
        cases hp : cT0.reports.pending with
        | false => cases final.reports.pending <;> cases after1.reports_owed <;> rfl
        | true =>
          cases hro : after1.reports_owed with
          | true => cases final.reports.pending <;> rfl
          | false =>
            have := rel1.host_queue.reports_owed_sound hro i cT0 curSlot
            rw [hp] at this; cases this
      have hclk' : s'.clock.val = (tcpHostForm config.receive_bytes key).clock L1 now1 := by
        rw [hL1]; exact congrArg UScalar.val hclk1
      have hother' : ∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row after1.rows j := by
        intro j hj
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back' (some final)) j = _
        rw [eread']; simp only [hj, ↓reduceIte]
      have hat' : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows i = ok (some final) := by
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back' (some final)) i = _
        rw [eread']; simp
      let go : CloseGoStep := TcpLayerTopCloseArriveClosingGoStep.closeGoStep_of_inputs closeGoInputs
      obtain ⟨ceHon, q, samp, rest, inc', urg, hout⟩ :=
        go (m := m) rel1 reads1 rowsPlus1 nb1 due1 curSlot
          state1 hcs_eq hmatch env hnow0 hrecv hdec hseg rfl hrep hdisc hnc hce' hnet_pair hloc_a.symm
          hloc_port hrem_port (fun hr => absurd hr (by simp [arv, dgArrival]))
          hverd.1 hverd.2 hflags.1 hflags.2.1 hflags.2.2 hnd hact
          hgo hrun hclk' rfl rfl rfl rfl rfl hrep' rfl rfl rfl ecount' hother' hat'
      have hb : tcpReading.below (downs h) (.record b) =
          .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address
            ((TcpLayerTopDataGeneralRx.openRx cT0 cT0.now.val (tcpOcts bytes.val) arv .process
              ceHon q samp).input m)) := by
        rw [hb_eq]
        exact below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
      obtain ⟨relS', atS', onS'⟩ := TcpLayerTopDataGeneralGo.arrive_process_step_rel_of_out rel1 reads1
        rows1 nb1 due1 curSlot h4t1 hcs_eq hmatch hb hout
        (by rw [hclk1]; exact (Nat.max_self _).symm) rfl rfl rfl rfl rfl hrep'
        rfl rfl rfl ecount' hother' hat'
      obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ :=
        TcpLayerTopCloseArriveClosingDueSurvive.take_general_closing_after_tick mem laws start net
          bytes sy (dgCeBit dg) now now1 hdec hseg hign_seg hfind0 hclk0 htick0 curSlot state1 harr
          (Or.inr ⟨hout.not_closed, hout.not_listen⟩)
      let afterP : Tcp M Bf Rn Rw Ow := { after1 with
        rows := rows_final
        reports_owed := final.reports.pending || after1.reports_owed }
      have hobs' : TcpObsEq mem afterP s' := by
        refine ⟨rfl, hcount.trans ecount'.symm, fun j => ?_⟩
        by_cases hj : j = i
        · subst hj; rw [hrowF, hat']
        · rw [hotherF j hj, hother' j hj]
      let esP : List (CallsEv Msg) := procEv (slotRecordId i cT0) inc.pair
        (TcpLayerTopDataGeneralRx.openRx cT0 cT0.now.val (tcpOcts bytes.val) arv .process ceHon q samp) m ::
        rest
      have relA : TcpTopRel mem laws config key afterP (L1 ++ esP) (h ++ [.below b]) :=
        tcpTopRel_of_obsEq hobs' relS'
      rw [hL1] at atS' onS'
      exact finish afterP esP htake relA atS' onS'
    · -- `step ≠ .Go`: only reachable when `cT0.state = .LastAck` and our FIN is ACKed -> `CLOSED`.
      have hU2 : cT0.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
      have flight : cT0.send.max.val - cT0.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
        rw [UScalarTy.Usize_numBits_eq]
        have := env.flight_le
        rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> omega
      obtain ⟨ack', step', c2', hgo', hlift', -, inside⟩ :=
        TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          (bufLaw laws) (runsLaw laws) cT0 sg (runSack cT0 decoded sg (dgCeBit dg))
          (runSackLen cT0 decoded sg (dgCeBit dg)) env.state env.cold env.send_buf env.sacked env.iss_lo
          (Nat.lt_of_le_of_lt env.iss_le_una hU2) env.iss_le_una env.una_le_max (le_of_lt env.max_lim) hU2
          env.next_lim env.send_shift env.cong env.rtt_valid env.rtt_bounded flight
      rw [hgo] at hgo'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hgo')
      rw [hlift] at hlift'
      obtain rfl := Result.ok_injective hlift'
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, afterFin⟩ := inside ⟨hlo, hhi⟩
      by_cases finished : (match cT0.send.fin with
        | .Sent at' => decide ((if cT0.send.una.val < ack.val then ack.val else cT0.send.una.val) > at'.val)
        | _ => false) = true
      · rcases state1 with hcl | hla
        · exact absurd ((afterFin.2 finished).2.1 hcl).1 hstepGo
        · have hclosed := (afterFin.2 finished).2.2.1 hla
          have hfinal : final = { c2 with owes := c2.ack_owed || c2.owes } := (hnotgo hstepGo).2
          have hfinal_st : final.state = .Closed := by rw [hfinal]; exact hclosed.2.1
          have hrst_f : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false := by
            rw [← hfl]; exact hflags.1
          have hsyn_f : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false := by
            rw [← hfl]; exact hflags.2.1
          have hack_f : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true := by
            rw [← hfl]; exact hflags.2.2
          obtain ⟨hmiss, hpass⟩ := TcpLayerTopCloseArriveClosingArms.lastAck_closed_run_checks
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            cT0 sg bytes _ _ _ .None final hla hrun hrst_f hfinal_st env.next_lim htext
          have hfin_at : ∃ at' : U64, cT0.send.fin = conn.Fin.Sent at' ∧
              at'.val < (if cT0.send.una.val < ack.val then ack.val else cT0.send.una.val) := by
            cases hf : cT0.send.fin with
            | Sent at' => rw [hf] at finished; exact ⟨at', rfl, of_decide_eq_true finished⟩
            | None => rw [hf] at finished; simp at finished
            | Queued => rw [hf] at finished; simp at finished
          -- Build `SelectedCloseArrival` and `ActiveRowInc` on `after1` for `lastAck_finAckedLog_of_run`
          have hfind1 : Tcp.find_for mem after1 net decoded.fields.source_port
              decoded.fields.destination_port = ok (some i) :=
            TcpLayerTopCloseArriveClosingDueSurvive.find_for_after_same_ends rows1 hslot h4tA
              curSlot h4t1 hends1 hfind
          have hfin_target : hasFin = ((decoded.fields.flags.val &&& arrive.FIN.val) != 0) := by
            obtain ⟨p', d', a', z', n', bs', dec', sy', hb', ha', hn', hd', hdec', _, _, _, _, hf'⟩ := targetS
            rw [hb_eq] at hb'; cases hb'
            rw [haddr] at ha'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective ha')
            rw [hnet] at hn'; obtain rfl := Option.some.inj (Result.ok_injective hn')
            rw [hbytes] at hd'; obtain rfl := Result.ok_injective hd'
            rw [hdec] at hdec'
            injection (Result.ok_injective hdec') with hdd; subst hdd
            exact hf'
          have htarget1 : TargetsRow mem after1 b i cT0 hasFin :=
            ⟨proto, dg, src, dst, net, bytes, decoded, sy, hb_eq, haddr, hnet, hbytes, hdec,
              hsy, hign, hfind1, curSlot, hfin_target⟩
          have hact1 : ActiveRowInc mem laws after1 cs1 L1 i cT0 inc :=
            ⟨curSlot, (close_state_ne (.inr hla)).1, hlast, hmatch⟩
          have hsel1 : SelectedCloseArrival mem laws config key after1 L1 b i cT0 hasFin :=
            ⟨htarget1, ⟨cs1, inc, reads1, rows1, nb1, due1, hact1⟩⟩
          have harr_clk1 : arrivalClock after1 now1 = now1 := by
            unfold arrivalClock; rw [hclk1]; simp
          have hrun_fin : TcpLayerTopCloseArriveClosingLastAck.FinAckedRun mem cT0 decoded sg bytes
              (dgCeBit dg) (arrivalClock after1 now1) := by
            have hrow_eq : ({ cT0 with now := arrivalClock after1 now1 } : conn.Conn Bf Rn) = cT0 := by
              rw [harr_clk1, ← hnow1]
            refine ⟨hrst_f, hmiss, by simpa only [hrow_eq] using hpass, hsyn_f, hack_f, ack, .None,
              final, hlift, ⟨hlo, hhi⟩, hfin_at, ?_⟩
            simpa only [hrow_eq, runSack, runSackLen] using hrun
          obtain ⟨x, rsE, hxt, hxb, hxarr, hact_proc, hrsEL, htrkL, hno1⟩ :=
            TcpLayerTopDataCloseDueCompose.lastAck_finAckedLog_of_run now1 b i cT0 hasFin rel1 hsel1
              hla cs1 inc reads1 hact1 dg src dst net bytes decoded sg segSpec harrival hrecv hrun_fin
          rw [harr_clk1] at hxt
          have hxs : x.seg = segSpec := by unfold Rx.seg; rw [hxarr]; rfl
          have hndL : Lookup.discardsIngress x.arrival = false := by rw [hxarr]; exact hnd
          have hinc_mem : inc ∈ cs1 (slotRecordId i cT0) := by
            rw [hcs_eq]; exact List.mem_append_right _ (List.mem_singleton_self _)
          obtain ⟨hiss_lo, hiss_una, huna_nxt, hnxt_max, hmax_lim, hflight, -, hmaxw, -, -,
            -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfin_wf, -, -, -⟩ :=
            hwf1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4t1
          have hmax_buf := rows1.send_max_le_buf i cT0 curSlot h4t1
          have huna_iss := (rows1.syn_una_iss_sync i cT0 curSlot h4t1).2
          have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
          have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
          have hss := hmatch.state_sync h4t1
          rw [hla] at hss
          obtain ⟨-, -, hla_log, -⟩ := hss
          obtain ⟨rsL, hrsL, -, hfinDone, -, hpeerFin, -⟩ :=
            hmatch.rcv_sync h4t1 (IsCloseOrOpenState.of_closing (.inr hla)).ne_synSent
          have hdoneL : rsL.finDone = true := by
            rw [hfinDone, ← hpeerFin]
            have hla' := hla_log
            unfold lastAck at hla'
            simp only [Bool.and_eq_true] at hla'
            exact hla'.2
          obtain ⟨_, _, _, hev_inc⟩ :=
            (reads1.1 (slotRecordId i cT0) hmatch.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
          have hack_x : x.seg.header.flags.ack = true := by rw [hxs, hfl]; exact hack_f
          have hlift_v : ack.val = TcpLayerAcceptable.lifted cT0.send.una.val sg.ack.val := by
            have spec := TcpLayerAcceptable.lift_seq_spec cT0.send.una sg.ack (by omega)
            rw [hlift] at spec
            simpa using spec
          obtain ⟨hiss1, hend1, hnrst1, hpab1, hla1, hfa1, htw1⟩ :=
            TcpLayerTopCloseArriveFinAckRfc.lastAck_rfc_after hmatch hla hev_inc hiss_una (by omega)
              hflight hfin_wf hmax_buf huna_iss x sg.ack.val ack.val cT0.send.max_window.val
              hact_proc hack_x (by rw [hxs, hsr.ack]) (by have := sg.ack.hBounds; simpa using this)
              (by omega) hlift_v ⟨hlo, hhi⟩ hmaxw hfin_at
          have hws1 := TcpLayerTopDataGeneralGoSyns.syns_agree_append_quiet inc.proto [.received x]
            (by
              intro e he; rw [List.mem_singleton] at he; subst he
              refine ⟨rfl, fun r hr => ?_⟩; cases hr; rw [hxs, hfl]; exact hsyn_f)
            (rows1.all_syns_ws (slotRecordId i cT0) hmatch.in_names inc hinc_mem)
          have hreset1 : cT0.reset = conn.Reset.None :=
            rows1.live_no_reset i cT0 curSlot (close_state_ne (.inr hla)).1
          have hwf_cT0 : TcpLayerTopCloseFrame.SlotWf laws config cs1 L1 i cT0 := rows1.slot_wf i cT0 curSlot
          have hclose : TcpLayerTopCloseArriveLastAckBurst.LastAckCloseRel laws config i cT0 final now1 := by
            have hunsent1 := TcpLayerArrive.syn_ack_unsent_false
              mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
              cT0 (.inl (IsCloseOrOpenState.of_closing (.inr hla)).ne_synReceived)
            obtain ⟨step0, ackRow0, hack0, hstop0, -⟩ := TcpLayerTopDataGeneralOpenBranch.aogw_ack
              mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
              cT0 sg bytes _ _ _ .None final cT0 hrun hrst_f hunsent1 hmiss hpass ⟨hsyn_f, rfl⟩ hack_f
            obtain ⟨hdrop0, -, -, hcl0⟩ := TcpLayerTopCloseArriveLastAckRow.lastAck_close_row_fin_acked
              laws config hwf_cT0 env hla hreset1 (now1 := now1) (by rw [hnow1]) hack0 hlift ⟨hlo, hhi⟩ hfin_at
            obtain ⟨-, hframe0⟩ := hstop0 (by rw [hdrop0]; exact arrive.Step.noConfusion)
            rw [hframe0]; exact hcl0
          obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ :=
            TcpLayerTopCloseArriveClosingDueSurvive.take_general_closing_after_tick mem laws start net
              bytes sy (dgCeBit dg) now now1 hdec hseg hign_seg hfind0 hclk0 htick0 curSlot (.inr hla)
              harr (Or.inl hclose.state)
          obtain ⟨es, hrel', hat, htime⟩ := TcpLayerTopCloseArriveLastAckFinish.lastAck_close_step mem laws
            config key now1 b rel1 reads1 rows1 nb1 due1 hact1 hcs_eq hla (by rw [hclk1]) hL1.symm
            hb_eq haddr hnet hbytes
            hrem_a.symm hloc_a.symm hloc_port hrem_port hnet_pair hcount hrowF hotherF
            hxt hxb hxarr hact_proc hndL hrsL hdoneL hiss1 hend1 hnrst1 hpab1 hla1 hfa1 htw1 hws1
            hrsEL htrkL hno1 hclose
          let afterT : Tcp M Bf Rn Rw Ow :=
            { after1 with rows := rows_final, reports_owed := final.reports.pending || after1.reports_owed }
          let afterS : Tcp M Bf Rn Rw Ow :=
            { after1 with clock := now1, rows := rows_final, reports_owed := true }
          have heq : afterT = afterS := by
            change ({ after1 with rows := rows_final, reports_owed := final.reports.pending || after1.reports_owed } : Tcp M Bf Rn Rw Ow) =
              ({ after1 with clock := now1, rows := rows_final, reports_owed := true } : Tcp M Bf Rn Rw Ow)
            simp only [hclose.reports, Bool.true_or]
            rw [← hclk1]
          rw [hL1] at hat htime
          exact finish afterT es htake (by rw [heq]; exact hrel') hat htime
      · exact absurd (afterFin.1 (Bool.eq_false_iff.mpr finished)).1 hstepGo

private theorem phase3_public_take_general_plus
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (now : U64) (b : Bl)
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rowsPlus : RowsInvPlus mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l)
    (dueBefore : DueInv mem laws s cs l)
    (target : TargetsRow mem s b i row hasFin)
    (phase3 : IsClosingState row.state ∨ (IsOpenDataState row.state ∧ hasFin = true))
    (unicast : DestinationUnicast b) :
    ∃ net bytes sy ce rows,
      let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
      TcpTopRel mem laws config key start l h ∧
      RowsInvPlus mem laws config key start cs l ∧
      NotBeforeInv mem laws start cs l ∧
      DueInv mem laws start cs l ∧
      (∃ proto dg src dst decoded,
        b = .Upward (.Transport proto dg) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
        network_of src dst = ok (some net) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
        fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
        syns_of dg = ok sy ∧ syn_ignored decoded.fields.flags sy net = ok false ∧
        Tcp.find_for mem start net decoded.fields.source_port decoded.fields.destination_port =
          ok (some i) ∧ SlotSome mem start i row ∧ ce_of net dg = ok ce) ∧
      TargetsRow mem start b i row hasFin ∧
      ∀ r after, Tcp.take_general mem start net bytes sy ce now = ok (r, after) →
        (tcpTakes mem).arrive s now b = ok (.Done, after) := by
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, input, addresses, network, datagram,
    decode, syns, keep, find, slot, fin⟩ := target
  let ce := dgCeBit dg
  have readCe : ce_of net dg = ok ce := ce_of_eq_dgCeBit addresses network
  obtain ⟨rows, same, raw⟩ :=
    take_with_ce_phase3_to_general_received mem laws s net bytes sy ce now decode find slot fin phase3
  let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
  have hobs : TcpObsEq mem start s := ⟨rfl, same.1, same.2⟩
  obtain ⟨startRel, startRows, startNb, startDue⟩ :=
    TcpLayerTopDataGeneralDefs.tcpTopRel_of_obsEq_with_records hobs rel reads rowsPlus.1
      notBefore dueBefore
  have startRec : RecordsInv laws start cs :=
    recordsInv_of_rows rowsPlus.2 same.1 same.2
  have found : Tcp.find_for mem start net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i) :=
    find_for_congr_ok mem same net _ _ find
  have startSlot : SlotSome mem start i row := by
    obtain ⟨count, counted, inside, readRow⟩ := slot
    exact ⟨count, same.1.trans counted, inside, (same.2 i).trans readRow⟩
  refine ⟨net, bytes, sy, ce, rows, startRel, ⟨startRows, startRec⟩, startNb, startDue,
    ⟨proto, dg, src, dst, decoded, input, addresses, network, datagram, decode, syns,
      keep, found, startSlot, readCe⟩,
    ⟨proto, dg, src, dst, net, bytes, decoded, sy, input, addresses, network, datagram,
      decode, syns, keep, found, startSlot, fin⟩, ?_⟩
  intro r after run
  have rerun : Tcp.take_general mem { s with clock := effNow s now, rows := rows } net bytes sy ce
      (effNow s now) = Tcp.take_general mem start net bytes sy ce now := by
    unfold Tcp.take_general Tcp.step_clock
    by_cases later : now > s.clock
    · have notLater : ¬ now > now := Nat.lt_irrefl _
      simp only [effNow, later, ↓reduceIte, notLater, start, bind_ok, uncurry_apply_pair]
    · simp only [effNow, later, ↓reduceIte, lt_irrefl, start, bind_ok, uncurry_apply_pair]
  rw [input]
  exact takes_arrive_of_take_with_ce mem s after now proto dg addresses network datagram syns readCe
    (raw.trans (rerun.trans run)) (unicast _ _ _ _ _ input addresses network)

/-- **Full (quiet + due) `CLOSING` / `LAST-ACK` arrival over `TcpTopInvPlus`:**
discharges quiet ticks, closing ticks, and state-keeping due ticks from `TcpTopInvPlus`,
`prepare`, `TickRecordSoundResidual`, `TickDeferredPlusReceipt`,
`deferredControl`, and `CloseGoInputs` — eliminating `PrepareTotal`, `rowReads`,
`challengeCountOk`, `unaIssCrossingOffers`, `lastAckFinAckedLog`, `timerTickRecordInputs`,
and `timerTickDeferredReceipt`. -/
theorem closing_due_arrive_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64}
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (closeGoInputs : TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs)
    (b : Bl)
    (relPlus : TcpTopInvPlus mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : SelectedCloseArrival mem laws config key s l b i row hasFin)
    (state : row.state = .Closing ∨ row.state = .LastAck)
    (res : ∀ cs, HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInvPlus mem laws config key s cs l →
      TickRecordSoundResidual laws cs i row (effNow s now))
    (deferred : ¬ row.send.una.val < row.send.max.val →
      TickDeferredPlusReceipt laws config key)
    (deferredControl : ClosingDeferredDue row (effNow s now) →
      TcpLayerTopTimersTickReturnRun.R2Hit row (effNow s now) →
      s.owed_len = Slice.len ((owedLaw laws).view s.owed) →
      (∀ proto dg net bytes decoded seg,
        b = .Upward (.Transport proto dg) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
        fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
        arrive.seg_of decoded (Slice.len bytes) = ok seg →
        ((seg.flags &&& arrive.RST) != 0#u8) = false →
        (tcpHostForm config.receive_bytes key).controlOnly l
          (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))))) :
    ArriveObl mem laws config key s l h now b := by
  have rel := relPlus.toRel
  have phase : IsPhase3Arrival mem s b :=
    ⟨i, row, hasFin, selected.target, .inl (close_state_closing state)⟩
  have offerRead : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead laws :=
    fun _ _ _ _ hm => hm.settings_reads.1
  refine arrive_close_transport now b rel phase fun unicast => ?_
  obtain ⟨cs, reads, rowsPlus, notBefore, dueBefore⟩ := relPlus.witness
  obtain ⟨net, bytes, sy, ce, rows, startRel, startRowsPlus, startNb, startDue, observed,
    startTarget, publicRun⟩ :=
    phase3_public_take_general_plus now b rel reads rowsPlus notBefore dueBefore
      selected.target (.inl (close_state_closing state)) unicast
  let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
  have ⟨_, _, _, _, _, _, _, _, _, dec0, _, _, startFind, startSlot, _⟩ := observed
  by_cases due : row.timers.wake.val ≤ (arrivalClock s now).val ∧ row.timers.wake.val < seq.FAR.val
  · have hwakeStart : row.timers.wake.val ≤ (effNow start now).val ∧
        row.timers.wake.val < seq.FAR.val := due
    obtain ⟨closed, after, current, events, cs', step, tick, frame, currentSlot, isClosed, stateOf,
      keptPlus, keptReads, keptRowsPlus, keptNb, keptDue, _, _, atTime, onTime⟩ :=
      closing_due_tick_plus now startRel reads startRowsPlus startNb startDue startSlot state
        hwakeStart (res cs reads rowsPlus) deferred
    cases closed with
    | true =>
      have currentClosed : current.state = .Closed := isClosed.mp rfl
      obtain ⟨_, sameRows, _, _, steppedRel, _, _, _, _, _, _⟩ :=
        TcpLayerTopTimersReset.step_clock_rel_with_reads now startRel reads startRowsPlus.1
          startNb startDue
      have steppedSlot : SlotSome mem (stepped start now) i row := by
        unfold SlotSome
        rw [show (stepped start now).rows = start.rows from sameRows]
        exact startSlot
      have closes : ClosingTickCloses row (effNow start now) :=
        (closing_tick_closes_iff steppedRel steppedSlot state tick).mp rfl
      refine finish_closing_after_closing_tick rel prepare offerRead state unicast startRel observed
        startTarget publicRun step tick frame currentSlot currentClosed keptPlus.toRel atTime onTime ?_
      intro proto' dg' src' dst' decoded' seg' input' addr' net' data' dec' segOf' full noRst'
      obtain ⟨_, idle | ⟨_, _, outstanding, _⟩ | ⟨defDue, reached⟩⟩ := closes
      · rw [dec0] at dec'
        injection (Result.ok_injective dec') with sameDec
        subst sameDec
        exact closing_due_controlOnly (h := h) (proto := proto') startRel state
          (idle_close_control_guard startRel startSlot idle)
          addr' net' data' dec0 segOf' startFind startSlot noRst'
      · rw [dec0] at dec'
        injection (Result.ok_injective dec') with sameDec
        subst sameDec
        exact closing_due_controlOnly (h := h) (proto := proto') startRel state (.inl outstanding)
          addr' net' data' dec0 segOf' startFind startSlot noRst'
      · exact deferredControl defDue reached full proto' dg' net bytes decoded' seg'
          input' data' dec' segOf' noRst'
    | false =>
      have notClosed : current.state ≠ .Closed := fun hc => Bool.false_ne_true (isClosed.mpr hc)
      have sameState : current.state = row.state := stateOf.resolve_right notClosed
      exact closing_due_kept_plus now b state unicast startRel observed startTarget publicRun
        step tick frame currentSlot sameState keptPlus.toRel keptReads keptRowsPlus keptNb keptDue
        atTime onTime closeGoInputs
  · obtain ⟨step, sameRows, sameClock, clockTime, steppedRel, steppedReads, steppedRows,
      steppedNb, steppedDue, atClock, onTimeClock⟩ :=
      TcpLayerTopTimersReset.step_clock_rel_with_reads now startRel reads startRowsPlus.1
        startNb startDue
    rw [← clockTime] at atClock onTimeClock
    have steppedRec : RecordsInv laws (stepped start now) cs :=
      recordsInv_of_rows_eq startRowsPlus.2 sameRows
    have steppedSlot : SlotSome mem (stepped start now) i row := by
      unfold SlotSome
      rw [show (stepped start now).rows = start.rows from sameRows]
      exact startSlot
    obtain ⟨_, back, hrd, hmut⟩ := laws.rows.1 (stepped start now).rows i
    have hmut' : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut (stepped start now).rows i =
        ok (some row, back) := by
      obtain ⟨_, _, _, hr⟩ := steppedSlot
      rw [hrd] at hr
      rw [hmut, ok_inj hr]
    let now1 : U64 := effNow start now
    let row0 : conn.Conn Bf Rn := { row with now := if now1 > row.now then now1 else row.now }
    have htwA : row.incarnation.tw_at_far = false :=
      (steppedNb.time_wait_only i row steppedSlot (IsCloseOrOpenState.of_closing state).ne_timeWait).2
    have hrun : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row now1 row0 := by
      unfold TickRun
      have hnot : ¬ ((row.timers.wake.val ≤ now1.val ∧ row.timers.wake.val < seq.FAR.val) ∨
          (now1 = seq.FAR ∧ row.incarnation.tw_at_far = true)) := by
        rintro (h0 | ⟨-, h0⟩)
        · exact due h0
        · rw [htwA] at h0; cases h0
      simp only [hnot, ↓reduceIte]; rfl
    let after1 : Tcp M Bf Rn Rw Ow :=
      raiseFlags row0 { stepped start now with rows := back (some row0) }
    have hcl_false : stateClosed row0.state = false := by
      rcases state with h0 | h0 <;> (change stateClosed row.state = false; rw [h0]; rfl)
    have htick : Tcp.tick_row_for_take mem (stepped start now) i now1 = ok (false, after1) := by
      rw [tick_row_for_take_spec mem (stepped start now) i now1 row row0 back hmut' hrun,
        (IsCloseOrOpenState.of_closing state).backToListen_false row0.state]
      simp only [Bool.false_eq_true, ↓reduceIte, hcl_false]; rfl
    have hup := TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := row0) hmut'
    have frame : TickFrame mem (stepped start now) after1 i := tickFrame_of_slotUpdate hup rfl rfl
    have curSlot : SlotSome mem after1 i row0 := slotSome_of_slotUpdate hup steppedSlot
    have hle : row.now.val ≤ row0.now.val := by
      change row.now.val ≤ (if now1 > row.now then now1 else row.now).val
      split
      · rename_i hg; have : row.now.val < now1.val := hg; omega
      · exact le_refl _
    have hclk : row0.now.val ≤ (stepped start now).clock.val := by
      change (if now1 > row.now then now1 else row.now).val ≤ (stepped start now).clock.val
      have := steppedRel.clock_inv.row_now_le i row steppedSlot
      split
      · rw [sameClock]
      · exact this
    obtain ⟨rel1, rows1, nb1, due1⟩ :=
      TcpLayerTopTimersTickFrame.rel_of_slot_update_with_records steppedRel steppedReads
        steppedRows steppedNb steppedDue steppedSlot hup
        TcpLayerTopTimersTickHost.raiseFlags_ro TcpLayerTopTimersTickHost.raiseFlags_ao
        rfl rfl rfl rfl rfl rfl rfl rfl
        (fun _ hm => TcpLayerTopTimersTickRfc.rmi_now_bump hm hle)
        (fun hold => TcpLayerTopTimersTickFrame.slotInv_host
          (TcpLayerTopTimersTickNow.slotInv_now_bump hold hle hclk) hup.clock
          TcpLayerTopTimersTickHost.raiseFlags_ro TcpLayerTopTimersTickHost.raiseFlags_ao)
    have rec1 : RecordsInv laws after1 cs :=
      TcpLayerTopDataArriveQuietInputs.recordsInv_of_now_bump steppedRec steppedSlot hle
        hup.count hup.other hup.at_row
    exact closing_due_kept_plus now b state unicast startRel observed startTarget publicRun
      step htick frame curSlot rfl rel1 steppedReads ⟨rows1, rec1⟩ nb1 due1
      atClock onTimeClock closeGoInputs

/-- **Full (quiet + due) `LAST-ACK` arrival over `TcpTopInvPlus`:**
requires **zero** `TickDeferredPlusReceipt` and **zero**
`deferredControl`, **zero** `PrepareTotal`, **zero** `rowReads`, **zero** `challengeCountOk`,
**zero** `unaIssCrossingOffers`, and **zero** `lastAckFinAckedLog`. -/
theorem lastAck_due_arrive_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64}
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (closeGoInputs : TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs)
    (b : Bl)
    (relPlus : TcpTopInvPlus mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : SelectedCloseArrival mem laws config key s l b i row hasFin)
    (state : row.state = .LastAck)
    (res : ∀ cs, HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInvPlus mem laws config key s cs l →
      TickRecordSoundResidual laws cs i row (effNow s now)) :
    ArriveObl mem laws config key s l h now b :=
  have hslot : SlotSome mem s i row := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hs, _⟩ := selected.target
    exact hs
  have hlt : row.send.una.val < row.send.max.val := lastAck_una_lt_max relPlus.toRel hslot state
  closing_due_arrive_plus prepare closeGoInputs b relPlus selected (.inr state) res
    (fun _ _ _ _ _ hheld _ => absurd hlt hheld.1.2.2.2.2.1)
    (fun hnot => absurd hlt hnot)
    (fun hdef _ _ => absurd hlt (hdef.elim (fun d => d.2.2.2.2.1) (fun d => d.1.1.2.2.2.2.1)))

end ClosingDuePlus

/-! ## Section 4: Due peer-`<FIN>` arrival producers over `TcpTopInvPlus` -/

section PeerFinDuePlus

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Due peer-`<FIN>` (open-data) arrival tick over `TcpTopInvPlus`:**
specializes `close_open_arrival_due_tick_plus` to `IsOpenDataState row.state` with
`TickRecordSoundResidual`. -/
theorem peerFin_due_tick_plus
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn}
    (now : U64)
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rowsPlus : RowsInvPlus mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l)
    (dueBefore : DueInv mem laws s cs l)
    (present : SlotSome mem s i row)
    (openRow : IsOpenDataState row.state)
    (hwake : row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake.val < seq.FAR.val)
    (res : TickRecordSoundResidual laws cs i row (effNow s now))
    (deferred : ¬ row.send.una.val < row.send.max.val →
      TickDeferredPlusReceipt laws config key) :
    let eff := effNow s now
    let clocked := stepped s now
    let clockEvents : List (CallsEv Msg) := if now > s.clock then [.clockTick now.val] else []
    ∃ closed after current events cs',
      Tcp.step_clock mem s now = ok (eff, clocked) ∧
      Tcp.tick_row_for_take mem clocked i eff = ok (closed, after) ∧
      TickFrame mem clocked after i ∧
      SlotSome mem after i current ∧
      (closed = true ↔ current.state = .Closed) ∧
      (current.state = row.state ∨ current.state = .Closed) ∧
      TcpTopInvPlus mem laws config key after (l ++ (clockEvents ++ events)) h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ (clockEvents ++ events))) cs' ∧
      RowsInvPlus mem laws config key after cs' (l ++ (clockEvents ++ events)) ∧
      NotBeforeInv mem laws after cs' (l ++ (clockEvents ++ events)) ∧
      DueInv mem laws after cs' (l ++ (clockEvents ++ events)) ∧
      (∀ n, n ≠ slotRecordId i row → cs' n = cs n) ∧
      (∀ e ∈ events, (tcpHostForm config.receive_bytes key).Own e) ∧
      (tcpHostForm config.receive_bytes key).At eff.val (clockEvents ++ events) ∧
      OnTime (tcpHostForm config.receive_bytes key) l (clockEvents ++ events) eff.val eff.val :=
  close_open_arrival_due_tick_plus now rel reads rowsPlus notBefore dueBefore present
    (IsCloseOrOpenState.of_open openRow) hwake
    (tickRecordInputs_of_sound_residual now rel reads rowsPlus present res)
    deferred

/-- Post-kept-tick peer-`<FIN>` continuation carrying `TcpTopInvPlus` and `RowsInvPlus`
on the post-tick host (`PeerFinKeptArm` upgraded to `RowsInvPlus`). -/
def PeerFinKeptPlusArm (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) : Prop :=
  ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) {i : Usize} {row : conn.Conn Bf Rn}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {sy : Syns} {ce : Bool}
    {rows : Rw} {after : Tcp M Bf Rn Rw Ow} {current : conn.Conn Bf Rn}
    {events : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)},
    TcpTopInvPlus mem laws config key s l h →
    SelectedCloseArrival mem laws config key s l b i row true →
    IsOpenDataState row.state →
    DestinationUnicast b →
    TcpTopRel mem laws config key { s with rows := rows } l h →
    (∃ proto dg src dst decoded,
      b = .Upward (.Transport proto dg) ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
      network_of src dst = ok (some net) ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
      syns_of dg = ok sy ∧ syn_ignored decoded.fields.flags sy net = ok false ∧
      Tcp.find_for mem { s with rows := rows } net decoded.fields.source_port
        decoded.fields.destination_port = ok (some i) ∧
      SlotSome mem { s with rows := rows } i row ∧ ce_of net dg = ok ce) →
    TargetsRow mem { s with rows := rows } b i row true →
    (∀ r final, Tcp.take_general mem { s with rows := rows } net bytes sy ce now =
        ok (r, final) →
      (tcpTakes mem).arrive s now b = ok (.Done, final)) →
    Tcp.step_clock mem { s with rows := rows } now =
      ok (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now,
        stepped ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now) →
    Tcp.tick_row_for_take mem (stepped ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now) i
      (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now) = ok (false, after) →
    TickFrame mem (stepped ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now) after i →
    SlotSome mem after i current →
    current.state = row.state →
    TcpTopInvPlus mem laws config key after (l ++ events) h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ events)) cs →
    RowsInvPlus mem laws config key after cs (l ++ events) →
    NotBeforeInv mem laws after cs (l ++ events) →
    DueInv mem laws after cs (l ++ events) →
    (tcpHostForm config.receive_bytes key).At
      (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now).val events →
    OnTime (tcpHostForm config.receive_bytes key) l events
      (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now).val
      (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now).val →
    ArriveObl mem laws config key s l h now b

/-- **Discharge `PeerFinKeptPlusArm` directly from `PeerFinGoPlusStep`:**
uses `rowsPlus1 : RowsInvPlus` on the post-tick host to discharge `challengeCountOk`,
`unaIssCrossingOffers`, and the `RowRecords` premise of `PeerFinGoPlusStep` directly. -/
theorem peerFinKeptPlus_of_goPlus
    (goPlus : PeerFinGoPlusStep) :
    PeerFinKeptPlusArm mem laws config key := by
  intro s l h now b i row net bytes sy ce rows after1 cT0 events cs1
    _ selected openRow unicast relS observed targetS publicRun
    hstep htick frame curSlot curState relPlus1 reads1 rowsPlus1 nb1 due1 at1 on1
  have rel1 := relPlus1.toRel
  have rows1 := rowsPlus1.1
  obtain ⟨proto, dg, src, dst, decoded, hb_eq, haddr, hnet, hbytes, hdec, hsy, hign,
    hfind, hslot, hce⟩ := observed
  let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
  let now1 : U64 := effNow start now
  have hstepped : stepped start now = { start with clock := now1 } := by
    unfold stepped now1 effNow; split_ifs <;> rfl
  have hclk0 : Tcp.step_clock mem start now = ok (now1, { start with clock := now1 }) := by
    rw [hstep, hstepped]
  have htick0 : Tcp.tick_row_for_take mem { start with clock := now1 } i now1 = ok (false, after1) := by
    rw [← hstepped]; exact htick
  have hfind0 : Tcp.find_for mem { start with clock := now1 } net
      decoded.fields.source_port decoded.fields.destination_port = ok (some i) :=
    TcpLayerTopDataTake.find_for_congr mem start _ net _ _ rfl (fun _ => rfl) _ hfind
  have hclk1 : after1.clock = now1 := frame.clock.trans (by rw [hstepped])
  have hnow1_t : now1.val = (tcpHostForm config.receive_bytes key).clock l now := by
    show (effNow start now).val = (tcpHostForm config.receive_bytes key).clock l now
    rw [effNow_val]
    unfold Machines.Rfc.clock
    rw [← relS.clock_inv.clock_eq]
  have hce_eq : ce = dgCeBit dg :=
    Result.ok_injective (hce.symm.trans (ce_of_eq_dgCeBit haddr hnet))
  subst hce_eq
  -- Read `TickRun` + `tick_settles_open` + `tick_fixed_open` on the kept ticked row `cT0`
  have slotC : SlotSome mem (stepped start now) i row := by rw [hstepped]; exact hslot
  obtain ⟨oC, backC, hreadC, hmutC⟩ := laws.rows.1 (stepped start now).rows i
  obtain ⟨-, -, -, hrC⟩ := slotC
  rw [hrC] at hreadC
  obtain rfl := ok_inj hreadC
  obtain ⟨csA, -, hRowsA, hNbA, hDueA⟩ := relS.witness
  have h4tA : HasFourTuple row.state := open_data_has_four_tuple openRow
  have hwfA := TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRowsA hslot
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, a17, a18, _, _, _, _, _, _,
    _, a26, _⟩ := hwfA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4tA
  have hnsA : ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn).incarnation.state
      ≠ .SynReceived := (open_data_state_ne openRow).2.2.2.1
  have hwakeA := hNbA.timers_wake_eq i row hslot
  have hleA : row.now.val ≤ now1.val := by
    have h1 : row.now.val ≤ start.clock.val := relS.clock_inv.row_now_le i row hslot
    have h2 : now1.val = max now.val start.clock.val := effNow_val start now
    omega
  have hstepA : ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn).now.val
      ≤ now1.val := by
    show (if now1 > row.now then now1 else row.now).val ≤ now1.val
    by_cases hgt : now1 > row.now
    · simp only [hgt, ↓reduceIte]; exact Nat.le_refl _
    · simp only [hgt, ↓reduceIte]; exact hleA
  have htwA : row.incarnation.tw_at_far = false :=
    (hNbA.time_wait_only i row hslot (open_data_state_ne openRow).2.1).2
  obtain ⟨cT, htc, -, -, -, -, -, -, -, -, -, hendsT, -, -⟩ :=
    TcpLayerTopDataTick.output_tick_spec (bufLaw laws) (runsLaw laws)
      ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn)
      now1 hnsA hwfA.2.1 hwfA.1 a26.1 a17 a18
  have hbl_row : ∀ r' : conn.Conn Bf Rn, backToListen row.state r'.state = false :=
    fun r' => (IsCloseOrOpenState.of_open openRow).backToListen_false r'.state
  have hopen1 : IsOpenDataState cT0.state := by rw [curState]; exact openRow
  have h4t1 : HasFourTuple cT0.state := open_data_has_four_tuple hopen1
  have htw1 : cT0.incarnation.tw_at_far = false :=
    (nb1.time_wait_only i cT0 curSlot (open_data_state_ne hopen1).2.1).2
  have ⟨hnow1, hends1, hrowTick1⟩ :
      cT0.now = now1 ∧ cT0.ends = row.ends ∧
      TcpLayerTopDataGeneralRowWith.rowTick mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst cT0 now1 = ok cT0 := by
    by_cases hdue : row.timers.wake.val ≤ now1.val ∧ row.timers.wake.val < seq.FAR.val
    · have hrun : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row now1 cT := by
        unfold TickRun
        simp only [show ((row.timers.wake.val ≤ now1.val ∧ row.timers.wake.val < seq.FAR.val) ∨
          (now1 = seq.FAR ∧ row.incarnation.tw_at_far = true)) from Or.inl hdue, ↓reduceIte]
        exact htc
      have htickC := tick_row_for_take_spec mem (stepped start now) i now1 row cT backC hmutC hrun
      rw [hbl_row cT] at htickC
      simp only [Bool.false_eq_true, ↓reduceIte] at htickC
      obtain ⟨-, hafter⟩ := Prod.mk.inj (ok_inj (htick.symm.trans htickC))
      obtain ⟨-, hrdC⟩ := laws.rows.2.1 (stepped start now).rows i row backC hmutC cT
      have hrow1 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row after1.rows i = ok (some cT) := by
        rw [hafter]
        show mem.fictionet_corelayerRowsSelf_RowsConnInst.row (backC (some cT)) i = ok (some cT)
        rw [hrdC]; simp
      have hcurSlot := curSlot
      obtain ⟨-, -, -, hcur⟩ := hcurSlot
      rw [hrow1] at hcur
      obtain rfl := Option.some.inj (ok_inj hcur)
      have premA : TcpLayerTopCloseArriveClosingTick.TickPremises row :=
        TcpLayerTopTimersTickCloseRow.tick_premises
          (slotInv_of_invs relS.clock_inv relS.host_queue hRowsA hNbA hDueA hslot) h4tA
      have prem1 : TcpLayerTopCloseArriveClosingTick.TickPremises cT :=
        TcpLayerTopTimersTickCloseRow.tick_premises
          (slotInv_of_invs rel1.clock_inv rel1.host_queue rows1 nb1 due1 curSlot) h4t1
      obtain ⟨hnow1', hset1, hka1⟩ := TcpLayerTopDataArriveDueKeep.tick_settles_open
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn)
        cT now1 premA openRow hstepA hwakeA hdue htc curState
      have hfixed := TcpLayerTopDataArriveDueKeep.tick_fixed_open
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        cT now1 prem1 hopen1 hnow1' hset1 hka1
      exact ⟨hnow1', hendsT, TcpLayerTopDataCloseDueCompose.rowTick_of_tickRun_fixed
        _ _ _ _ cT now1 hnow1' htw1 hfixed⟩
    · let rowNow : conn.Conn Bf Rn := { row with now := if now1 > row.now then now1 else row.now }
      have hrun : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row now1 rowNow := by
        unfold TickRun
        have hnot : ¬ ((row.timers.wake.val ≤ now1.val ∧ row.timers.wake.val < seq.FAR.val) ∨
            (now1 = seq.FAR ∧ row.incarnation.tw_at_far = true)) := by
          rintro (h0 | ⟨-, h0⟩)
          · exact hdue h0
          · rw [htwA] at h0; cases h0
        simp only [hnot, ↓reduceIte]; rfl
      have htickC := tick_row_for_take_spec mem (stepped start now) i now1 row rowNow backC hmutC hrun
      rw [hbl_row rowNow] at htickC
      simp only [Bool.false_eq_true, ↓reduceIte] at htickC
      obtain ⟨-, hafter⟩ := Prod.mk.inj (ok_inj (htick.symm.trans htickC))
      obtain ⟨-, hrdC⟩ := laws.rows.2.1 (stepped start now).rows i row backC hmutC rowNow
      have hrow1 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row after1.rows i = ok (some rowNow) := by
        rw [hafter]
        show mem.fictionet_corelayerRowsSelf_RowsConnInst.row (backC (some rowNow)) i = ok (some rowNow)
        rw [hrdC]; simp
      obtain ⟨-, -, -, hcur⟩ := curSlot
      rw [hrow1] at hcur
      obtain rfl := Option.some.inj (ok_inj hcur)
      have hnow_eq : rowNow.now = now1 := by
        show (if now1 > row.now then now1 else row.now) = now1
        by_cases hgt : now1 > row.now
        · simp only [hgt, ↓reduceIte]
        · have hnotlt : ¬ (row.now.val < now1.val) := hgt
          simp only [hgt, ↓reduceIte]
          exact UScalar.eq_of_val_eq (by omega)
      have hng : ¬ (now1 > rowNow.now) := by rw [hnow_eq]; exact Nat.lt_irrefl _
      have hcond : ((rowNow.incarnation.timers.wake <= now1) &&
          (rowNow.incarnation.timers.wake < seq.FAR)) = false := by
        apply Bool.eq_false_iff.mpr
        intro h0
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
        exact hdue ⟨h0.1, h0.2⟩
      refine ⟨hnow_eq, rfl, ?_⟩
      unfold TcpLayerTopDataGeneralRowWith.rowTick
      dsimp only
      rw [hcond]
      simp [hng]
  -- Extract segment, record, and `RowRecords` facts on `(after1, cs1, L1, cT0)`
  let L1 : List (CallsEv Msg) := l ++ events
  have hL1 : (tcpHostForm config.receive_bytes key).clock L1 now1 = now1.val := by
    have hclock : after1.clock.val = (tcpHostForm config.receive_bytes key).latest L1 :=
      rel1.clock_inv.clock_eq
    unfold Machines.Rfc.clock
    rw [← hclock, hclk1]
    exact Nat.max_self _
  have hnow0 : cT0.now.val = (tcpHostForm config.receive_bytes key).clock L1 now1 := by
    rw [hL1, hnow1]
  have hwf1 := TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv rows1 curSlot
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    inc, hlast, hmatch, _⟩ := (rows1.slot_wf i cT0 curSlot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4t1
  obtain ⟨init, hcs_eq⟩ := List.getLast?_eq_some_iff.mp hlast
  have hrec1 : RowRecords (runsLaw laws) cT0 inc := (rowsPlus1.2 i cT0 curSlot).last inc hlast
  have hcnt_bound := TcpLayerTopChallengeWire.challengeCount_of_rowReads
    config.receive_bytes key hrec1.2.1 h4t1
  have hst6 := open_data_state6 (st := cT0.state) hopen1
  have hco : TcpLayerTopDataGeneralEnvTrace.CrossingOffers cT0 inc.agreed inc.proto :=
    hmatch.crossing_offers h4t1
  obtain ⟨rs, env⟩ := TcpLayerTopDataGeneralEnv.openEnv_of_slot rows1 curSlot hst6 hmatch
    (TcpLayerTopDataGeneralEnvTrace.envTrace_of_slot_of_crossingOffers rows1 reads1 curSlot hst6
      hlast hmatch hco)
  obtain ⟨hdp_eq, hsp_eq, hnet_m⟩ := find_for_conn_ends mem start net decoded.fields.source_port
    decoded.fields.destination_port i row hfind hslot h4tA
  rw [← hends1] at hdp_eq hsp_eq hnet_m
  have hnet_m_sym : NetMatches net cT0.ends.network := by
    cases h1 : net <;> cases h2 : cT0.ends.network <;> rw [h1, h2] at hnet_m <;>
      unfold NetMatches at hnet_m ⊢ <;> first | exact False.elim hnet_m | exact ⟨hnet_m.2.symm, hnet_m.1.symm⟩
  obtain ⟨_, _, _, haddr0, hnet0, _, _, hfam⟩ := dg_addresses_ok dg
  rw [haddr] at haddr0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective haddr0)
  rw [hnet] at hnet0; obtain rfl := Option.some.inj (Result.ok_injective hnet0)
  obtain ⟨hrem_a, hloc_a, hnet_pair⟩ := pair_addrs_and_network_of_match hfam hnet_m_sym
  have hpair_eq : endsToPair cT0.ends = inc.pair := hmatch.pair_eq h4t1
  rw [hpair_eq] at hrem_a hloc_a hnet_pair
  have hfin_eq : ((decoded.fields.flags.val &&& arrive.FIN.val) != 0) = true := by
    obtain ⟨p', d', a', z', n', bs', dec', sy', hb', ha', hn', hd', hdec', _, _, _, _, hf'⟩ := targetS
    rw [hb_eq] at hb'; cases hb'
    rw [haddr] at ha'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective ha')
    rw [hnet] at hn'; obtain rfl := Option.some.inj (Result.ok_injective hn')
    rw [hbytes] at hd'; obtain rfl := Result.ok_injective hd'
    rw [hdec] at hdec'
    injection (Result.ok_injective hdec') with hdd; subst hdd
    exact hf'.symm
  obtain ⟨_, hlen_max, _, h4do, _⟩ := decode_received_ok_hdr_facts hdec
  obtain ⟨sg, hseg, -, -, hseg_fl, -, -, hseg_at, hseg_text, -⟩ := seg_of_spec decoded bytes h4do
  have hign_seg : syn_ignored sg.flags sy net = ok false := by rw [hseg_fl]; exact hign
  have hfin_u8 : ((sg.flags &&& arrive.FIN) != 0#u8) = true := by
    rw [hseg_fl]; exact fin_bit_u8_of_nat decoded.fields.flags hfin_eq
  have hfin_flag_sg : (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true :=
    flags_fin_of_u8 sg.flags hfin_u8
  obtain ⟨hrecv, hrep, hsr, hsrcp, hdstp⟩ := takeSeg_facts hdec hseg
  let segSpec : Segment := TcpLayerTopDataGeneralGoHost.takeSeg hdec
  let arv : Arrival := dgArrival dg net segSpec
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [] }
  have hloc_port : arv.segment.header.dstPort = inc.pair.localSocket.port := by
    rw [← hpair_eq]; change segSpec.header.dstPort = _; rw [hdstp]; unfold endsToPair; rw [hdp_eq]
  have hrem_port : arv.segment.header.srcPort = inc.pair.remoteSocket.port := by
    rw [← hpair_eq]; change segSpec.header.srcPort = _; rw [hsrcp]; unfold endsToPair; rw [hsp_eq]
  have hfl : segSpec.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hsr.flags
  have hfin_arv : arv.segment.header.flags.fin = true := by
    change segSpec.header.flags.fin = true; rw [hfl]; exact hfin_flag_sg
  obtain ⟨hdis_f, hsyn_lg⟩ := syn_ignored_false_facts hsy hign_seg hfl
  have hdisc : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (netSwap (TcpSegmentRfc.netOf net)).localGroup)) = false := by
    change (discardsSyn arv ||
      (segSpec.header.flags.syn && (TcpLayerTopCloseArriveUntaken.netSwap (TcpSegmentRfc.netOf net)).localGroup)) = false
    rw [hdis_f, hsyn_lg]; rfl
  have hnc : ∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false :=
    fun x _ => crossingSynAck_false_of_synchronized inc.agreed inc.proto x env.phase
  have hnd : Lookup.discardsIngress arv = false := by
    change (_ || discardsSyn (dgArrival dg net segSpec)) = false
    exact Bool.or_eq_false_iff.mpr ⟨unicast _ _ _ _ _ hb_eq haddr hnet, hdis_f⟩
  have hce' : (if sackUsed cT0 decoded sg (dgCeBit dg) = true then dgCeBit dg else false) = true →
      arv.ce = true := by
    intro hc; change dgCeBit dg = true
    split at hc
    · exact hc
    · exact absurd hc Bool.false_ne_true
  obtain ⟨final, hrun⟩ := TcpLayerTopCloseArriveTotal.arrive_open_general_with_sync_total_spec
    (mem := mem) (laws := laws) cT0 sg bytes
    (runSack cT0 decoded sg (dgCeBit dg)) (runSackLen cT0 decoded sg (dgCeBit dg))
    (if sackUsed cT0 decoded sg (dgCeBit dg) then dgCeBit dg else false)
    (open_data_sync_state hopen1) hwf1 (rows1.cold_mask_sound _ _ curSlot) (by omega) (by omega)
  obtain ⟨ends, hends, -, -, -⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net
    decoded.fields.source_port decoded.fields.destination_port
  have hrow_arr := TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    cT0 cT0 after1.key decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port
    (dgCeBit dg) now1 ends hrowTick1 (open_data_open_with_state hopen1) hends
  have hroute := TcpLayerTopCloseArriveSyncSpec.arrive_open_with_reduce_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    cT0 decoded sg bytes ends (dgCeBit dg) now1
    (TcpLayerTopCloseArriveSpec.reopenTwScope_false_of_state cT0 sg (open_data_state_ne hopen1).2.1)
    (Or.inr hfin_u8)
    (open_data_state_ne hopen1).2.2.2.1
  dsimp only at hroute
  have harr : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst cT0 after1.key decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port (dgCeBit dg) now1 =
        ok (arrive.Reply.None, final) := by
    rw [hrow_arr, hroute]; exact hrun
  have outcome := TcpLayerTopDataGeneralClassifyRun.classify_general_with config.receive_bytes key
    (netSwap (TcpSegmentRfc.netOf net)) (bufLaw laws) (runsLaw laws) env now1.val (tcpOcts bytes.val)
    arv hsr (congrArg UScalar.val hnow1).symm hrecv hdisc hce' hrun
  have finish : ∀ (afterF : Tcp M Bf Rn Rw Ow) (es' : List (CallsEv Msg)),
      Tcp.take_general mem start net bytes sy (dgCeBit dg) now = ok (.Row i, afterF) →
      TcpTopRel mem laws config key afterF (L1 ++ es') (h ++ [.below b]) →
      (tcpHostForm config.receive_bytes key).At now1.val es' →
      OnTime (tcpHostForm config.receive_bytes key) L1 es' now1.val now1.val →
      ArriveObl mem laws config key s l h now b := by
    intro afterF es' htake hrelF hatF honF
    refine ⟨.Done, afterF, publicRun _ _ htake, trivial,
      Or.inl ⟨events ++ es', ?_, ?_, ?_, (fun h => by cases h), (fun _ h => by cases h)⟩⟩
    · exact (by simpa only [L1, List.append_assoc] using hrelF :
        TcpTopRel mem laws config key afterF (l ++ (events ++ es')) (h ++ [.below b]))
    · intro ev hev te hte
      rcases List.mem_append.mp hev with hm | hm
      · exact (at1 ev hm te hte).trans hnow1_t
      · exact (hatF ev hm te hte).trans hnow1_t
    · intro hrec
      rw [← hnow1_t] at hrec ⊢
      simpa only [L1, List.append_assoc] using honF (on1 hrec)
  have hrep_after : (cT0.reports.pending || after1.reports_owed) = after1.reports_owed := by
    cases hro : after1.reports_owed with
    | true => exact Bool.or_true _
    | false => rw [rel1.host_queue.reports_owed_sound hro i cT0 curSlot]; rfl
  cases outcome with
  | reset hnone hrecvR hseq hrst =>
    have hrst' : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = true := by rw [← hfl]; exact hrst
    obtain ⟨-, hres⟩ := TcpLayerTopDataGeneralOpenBranch.aogw_rst
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      cT0 sg bytes _ _ _ _ final hrun hrst'
    have hns : cT0.incarnation.state ≠ conn.State.SynReceived := (open_data_state_ne hopen1).2.2.2.1
    obtain ⟨pos, hpos, c', hres', hat, -, -⟩ := TcpLayerTopCloseArriveSyncSpec.arrive_reset_sync_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      cT0 sg.seq hns env.next_lim env.wnd_le
    rw [hres] at hres'; obtain rfl := Result.ok_injective hres'
    have hsq : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
    have hseq' : sg.seq.val = cT0.recv.next.val % 4294967296 := by
      have e : segSpec.header.seq = TcpLayerTopDataGeneralRx.rxRcvNxt cT0 := hseq
      rw [hsr.seq, TcpLayerTopDataGeneralRx.rxRcvNxt, TcpLayerArrive.ofNat32_eq,
        Nat.mod_eq_of_lt hsq] at e
      exact e
    have hpos_v : pos.val = cT0.recv.next.val := by
      have hlimv : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
      obtain ⟨p, hp, hpv⟩ := TcpLayerAcceptable.ok_of_spec
        (TcpLayerAcceptable.lift_seq_spec cT0.recv.next sg.seq (by have := env.next_lim; omega))
      rw [hpos] at hp; obtain rfl := ok_inj hp
      rw [hpv]; exact (TcpLayerAcceptable.at_next _ _ env.next_lo hsq).mpr hseq'
    obtain ⟨cm, hc', hdef0, hsound⟩ := hat (UScalar.eq_of_val_eq hpos_v)
    subst hc'
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ :=
      take_general_open_after_kept_tick_closed mem laws start net bytes sy (dgCeBit dg) now now1
        hdec hseg hign_seg hfind0 hclk0 htick0 curSlot hopen1 harr rfl
    let xR : Rx := TcpLayerTopDataGeneralRx.openRx cT0 now1.val (tcpOcts bytes.val) arv .reset false
      rs.queued none
    have hb : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (xR.input m)) := by
      rw [hb_eq]
      exact below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
    have hchallenge := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      cT0 (tcpOcts bytes.val) arv .reset false rs.queued false
      (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig inc.agreed (entries inc.log)
      hmatch.settings_reads.2.1 hmatch.settings_reads.2.2 hcnt_bound
      (fun ht => absurd ht Bool.false_ne_true)
    rw [hnow1] at hchallenge
    have hwf := rows1.slot_wf i cT0 curSlot
    have hnr : cT0.reset = conn.Reset.None := rows1.live_no_reset i cT0 curSlot (open_data_state_ne hopen1).1
    let afterR : Tcp M Bf Rn Rw Ow := { after1 with
      rows := rows_final
      reports_owed := true || after1.reports_owed }
    have H := TcpLayerTopDataArriveRst.arrive_reset_step_rel (x := xR) (m := m) (s' := afterR)
      (now := now1) (b := b) (rep := .aborted) (crep := .Aborted)
      rel1 reads1 rows1 nb1 due1 curSlot h4t1 (open_data_state_ne hopen1).2.1
      (by rw [env.phase]; intro h0; cases h0) hcs_eq hmatch rfl hL1.symm hb ⟨hloc_port, hrem_port, hloc_a.symm⟩
      (fun hr => absurd hr (by simp [xR, arv, dgArrival, TcpLayerTopDataGeneralRx.openRx]))
      ⟨hnd, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff reads1 rows1 inc.pair).mpr
        ⟨i, cT0, curSlot, h4t1, hpair_eq⟩⟩
      hchallenge
      (fun net' hnet' => by rw [hnet_pair] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvR)
      (by rw [hclk1]; exact (Nat.max_self _).symm)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl hcount hotherF hrowF
      rfl rfl (by show TcpLayerTopCloseSpec.resetOwes cT0.reset = false; rw [hnr]; rfl) rfl
      (fun hadv => rel1.host_queue.advice_owed_sound hadv i cT0 curSlot)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hwf.2.2.2.2.2.2.2.2.2.1 rfl (Or.inl ⟨rfl, rfl⟩)
      (by unfold resetReport; rw [env.phase]; rfl) rfl rfl rfl
      (TcpLayerTopCloseHelpers.ringWf_clear hwf.1) (TcpLayerTopCloseHelpers.ringWf_clear hwf.2.1)
      rfl rfl rfl rfl rfl rfl hdef0 hsound
      (by change cT0.now.val ≤ after1.clock.val; rw [hnow1, hclk1])
    obtain ⟨hR1, hAt, hOT⟩ := H
    rw [hL1] at hR1 hAt hOT
    exact finish afterR _ htake hR1 hAt hOT
  | nonProc act ceHon throttled _ hact hrecvN hrowN hece hreply hthrottle =>
    have hne : act ≠ .process := by rcases hact with rfl | rfl <;> decide
    obtain ⟨ak, ow, ch, ece, cm, rfl⟩ : ∃ ak ow ch ece cm,
        final = TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm := ⟨_, _, _, _, _, hrowN.eq⟩
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ :=
      take_general_open_after_kept_tick_row mem laws start net bytes sy (dgCeBit dg) now now1
        hdec hseg hign_seg hfind0 hclk0 htick0 curSlot hopen1 harr
        ⟨(open_data_state_ne hopen1).1, (open_data_state_ne hopen1).2.2.1⟩
    let xN : Rx := TcpLayerTopDataGeneralRx.openRxWithThrottle cT0 now1.val (tcpOcts bytes.val) arv
      act ceHon rs.queued none throttled
    have hb : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (xN.input m)) := by
      rw [hb_eq]
      exact below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
    have hchallenge := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      cT0 (tcpOcts bytes.val) arv act ceHon rs.queued throttled
      (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig inc.agreed (entries inc.log)
      hmatch.settings_reads.2.1 hmatch.settings_reads.2.2 hcnt_bound
      (fun ht => (hthrottle ht).2.2)
    rw [hnow1] at hchallenge
    have hon_of : cT0.agreed.stamps = conn.Stamps.On →
        TcpLayerTopDataGeneralRx.rxTsOn cT0 = true := by
      intro hst; show (match cT0.agreed.stamps with | .On => true | .Off => false) = true; rw [hst]
    have hnss : cT0.state ≠ .SynSent := (open_data_state_ne hopen1).2.2.2.2
    have hts' : (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm).agreed.stamps =
        conn.Stamps.On →
        ∀ tc, tsState inc.agreed (inc.proto ++ [.received xN]) = some tc →
          tc.st.tsRecent = UInt32.ofNat
            (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm).ts_recent.val ∧
          tc.st.lastAckSent = UInt32.ofNat
            (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm).last_ack_sent.val ∧
          tc.lastRecordMs =
            (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm).recv_cold.ts_recent_at.val ∧
          (tc.st.tsRecentValid = false →
            TcpProtoSpec.tsIdleLimitMs <
              (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm).now.val -
              (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm).recv_cold.ts_recent_at.val) ∧
          (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm).last_ack_sent.val ≤
            (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm).recv.next.val ∧
          (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm).recv.edge.val -
            (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm).last_ack_sent.val ≤ 1073741824 := by
      intro hst tc htc
      have hT := TcpLayerTopDataGeneralRx.tsState_snoc_open_stay inc.agreed inc.proto cT0
        (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm) _
        env.peer_syn env.paws env.ts_now env.ts_some env.ts_sync rfl hne rfl rfl rfl (Nat.le_refl _)
        (hon_of hst) tc htc
      have hts := hmatch.ts_sync h4t1 hst
      obtain ⟨tc0, htc0⟩ := Option.isSome_iff_exists.mp (hts.1 hnss)
      have h6 := hts.2.2.2.2.2.2 tc0 htc0
      exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2, h6.2.2.2.2.1, h6.2.2.2.2.2⟩
    have hece' : eceOn (inc.proto ++ [.received xN]) = true ↔
        (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm).ecn.ece_owed = true := by
      show eceOn (inc.proto ++ [.received _]) = true ↔ ece = true
      rw [TcpLayerTopCloseArriveOpenFinRfc.eceOn_snoc_received_open]
      simp only [xN, TcpLayerTopDataGeneralRx.openRxWithThrottle, TcpLayerTopDataGeneralRx.openRx]
      have hece2 : ece = (cT0.ecn.ece_owed || ceHon) := hece
      have hbeq : (act == .process) = false := by simpa using hne
      cases ceHon with
      | true => simp [hece2]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hbeq, Bool.and_false]
        rw [hece2, Bool.or_false]
        exact (hmatch.ecn_sync h4t1).2.2.2.1
    let afterN : Tcp M Bf Rn Rw Ow := { after1 with
      rows := rows_final
      reports_owed := (TcpLayerTopDataGeneralClassify.owing cT0 ak ow ch ece cm).reports.pending ||
        after1.reports_owed }
    have H := TcpLayerTopDataArriveRfcCore.arrive_nonProcess_step_rel (x := xN) (m := m)
      (s' := afterN) (now := now1) (b := b)
      rel1 reads1 rows1 nb1 due1 curSlot h4t1 (open_data_state_ne hopen1).2.1
      (by rw [env.phase]; intro h0; cases h0) hcs_eq hmatch hact.symm (hnc xN rfl)
      (fun rs' hrs' => by rw [env.rcv] at hrs'; obtain rfl := Option.some.inj hrs'; rfl)
      hL1.symm hb ⟨hloc_port, hrem_port, hloc_a.symm⟩
      (fun hr => absurd hr (by simp [xN, arv, dgArrival, TcpLayerTopDataGeneralRx.openRxWithThrottle,
        TcpLayerTopDataGeneralRx.openRx]))
      ⟨hnd, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff reads1 rows1 inc.pair).mpr
        ⟨i, cT0, curSlot, h4t1, hpair_eq⟩⟩
      hchallenge
      (fun net' hnet' => by rw [hnet_pair] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvN)
      (by rw [hclk1]; exact (Nat.max_self _).symm)
      rfl rfl rfl rfl rfl hrep_after rfl rfl rfl hcount hotherF hrowF
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl
      hrowN.challenge_le (by change cT0.now.val ≤ after1.clock.val; rw [hnow1, hclk1])
      (Nat.le_refl _) hrowN.deferred hrowN.cold hrowN.owes_mono
      hrowN.ack_mono (fun h0 => Or.inl (hreply h0).1) (fun h0 => (hreply h0).2) hts' hece'
    obtain ⟨hR1, hAt, hOT⟩ := H
    rw [hL1] at hAt hOT
    exact finish afterN _ htake hR1 hAt hOT
  | ackStage hverd hflags hact hstep _ hchecks =>
    obtain ⟨ack, step, c2, hgo, hlift, hlo, hhi, -, _⟩ := hstep
    have hstepGo : step = .Go :=
      open_data_ack_always_go (c := cT0) hopen1 hwf1 (rows1.cold_mask_sound _ _ curSlot)
        hlift ⟨hlo, hhi⟩ hgo
    subst hstepGo
    obtain ⟨o', back', erow', emut'⟩ := laws.rows.1 after1.rows i
    have hcurSlot2 := curSlot
    obtain ⟨-, -, -, hr1⟩ := hcurSlot2
    rw [hr1] at erow'; obtain rfl := ok_inj erow'
    obtain ⟨ecount', eread'⟩ := laws.rows.2.1 after1.rows i cT0 back' emut' final
    let s' : Tcp M Bf Rn Rw Ow := { after1 with
      rows := back' (some final)
      reports_owed := final.reports.pending || after1.reports_owed }
    have hrep' : s'.reports_owed = (after1.reports_owed || cT0.reports.pending || final.reports.pending) := by
      change (final.reports.pending || after1.reports_owed) =
        (after1.reports_owed || cT0.reports.pending || final.reports.pending)
      cases hp : cT0.reports.pending with
      | false => cases final.reports.pending <;> cases after1.reports_owed <;> rfl
      | true =>
        cases hro : after1.reports_owed with
        | true => cases final.reports.pending <;> rfl
        | false =>
          have := rel1.host_queue.reports_owed_sound hro i cT0 curSlot
          rw [hp] at this; cases this
    have hclk' : s'.clock.val = (tcpHostForm config.receive_bytes key).clock L1 now1 := by
      rw [hL1]; exact congrArg UScalar.val hclk1
    have hother' : ∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row after1.rows j := by
      intro j hj
      change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back' (some final)) j = _
      rw [eread']; simp only [hj, ↓reduceIte]
    have hat' : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows i = ok (some final) := by
      change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back' (some final)) i = _
      rw [eread']; simp
    obtain ⟨ceHon, q, samp, rest, inc', urg, hout⟩ :=
      goPlus (m := m) rel1 reads1 rows1 nb1 due1 curSlot
        hopen1 hcs_eq hmatch hrec1 env hco hnow0 hrecv hdec hseg rfl hrep hdisc hnc hnet_pair hloc_a.symm
        hloc_port hrem_port (fun hr => absurd hr (by simp [arv, dgArrival]))
        hverd.1 hverd.2 hflags.1 hflags.2.1 hflags.2.2 hfin_arv hchecks hnd hact
        hgo hrun hclk' rfl rfl rfl rfl rfl hrep' rfl rfl rfl ecount' hother' hat'
    have hb : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address
          ((TcpLayerTopDataGeneralRx.openRx cT0 cT0.now.val (tcpOcts bytes.val) arv .process
            ceHon q samp).input m)) := by
      rw [hb_eq]
      exact below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
    obtain ⟨relS', atS', onS'⟩ := TcpLayerTopDataGeneralGo.arrive_process_step_rel_of_out rel1 reads1
      rows1 nb1 due1 curSlot h4t1 hcs_eq hmatch hb hout
      (by rw [hclk1]; exact (Nat.max_self _).symm) rfl rfl rfl rfl rfl hrep'
      rfl rfl rfl ecount' hother' hat'
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ :=
      take_general_open_after_kept_tick_row mem laws start net bytes sy (dgCeBit dg) now now1
        hdec hseg hign_seg hfind0 hclk0 htick0 curSlot hopen1 harr ⟨hout.not_closed, hout.not_listen⟩
    let afterP : Tcp M Bf Rn Rw Ow := { after1 with
      rows := rows_final
      reports_owed := final.reports.pending || after1.reports_owed }
    have hobs' : TcpObsEq mem afterP s' := by
      refine ⟨rfl, hcount.trans ecount'.symm, fun j => ?_⟩
      by_cases hj : j = i
      · subst hj; rw [hrowF, hat']
      · rw [hotherF j hj, hother' j hj]
    let esP : List (CallsEv Msg) := procEv (slotRecordId i cT0) inc.pair
      (TcpLayerTopDataGeneralRx.openRx cT0 cT0.now.val (tcpOcts bytes.val) arv .process ceHon q samp) m ::
      rest
    have relA : TcpTopRel mem laws config key afterP (L1 ++ esP) (h ++ [.below b]) :=
      tcpTopRel_of_obsEq hobs' relS'
    rw [hL1] at atS' onS'
    exact finish afterP esP htake relA atS' onS'

/-- **Discharge `PeerFinKeptPlusArm` directly from `PeerFinGoInputsResidual`:**
zero `challengeCountOk`, zero `unaIssCrossingOffers`, zero full `PeerFinGoInputs`. -/
theorem peerFinKeptPlus_of_inputsResidual
    (res : PeerFinGoInputsResidual) :
    PeerFinKeptPlusArm mem laws config key :=
  peerFinKeptPlus_of_goPlus (peerFinGoPlusStep_of_inputsResidual res)

/-- **Full due peer-`<FIN>` arrival over `TcpTopInvPlus`:**
ticks the selected open-data row via `peerFin_due_tick_plus` (preserving `TcpTopInvPlus` and
`RowsInvPlus`), sends a closing tick to `arrive_open_tick_closed`, and hands a state-keeping
tick directly to `PeerFinKeptPlusArm`. -/
theorem peerFin_due_arrive_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64}
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (deferredControl : PeerFinDeferredControl mem laws config key)
    (kept : PeerFinKeptPlusArm mem laws config key)
    (b : Bl)
    (relPlus : TcpTopInvPlus mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn}
    (selected : SelectedCloseArrival mem laws config key s l b i row true)
    (openRow : IsOpenDataState row.state)
    (due : row.timers.wake.val ≤ (arrivalClock s now).val ∧ row.timers.wake.val < seq.FAR.val)
    (res : ∀ cs, HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInvPlus mem laws config key s cs l →
      TickRecordSoundResidual laws cs i row (effNow s now))
    (deferred : ¬ row.send.una.val < row.send.max.val →
      TickDeferredPlusReceipt laws config key) :
    ArriveObl mem laws config key s l h now b := by
  have rel := relPlus.toRel
  have phase : IsPhase3Arrival mem s b :=
    ⟨i, row, true, selected.target, .inr ⟨openRow, rfl⟩⟩
  have offerRead : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead laws :=
    fun _ _ _ _ hm => hm.settings_reads.1
  refine arrive_close_transport now b rel phase fun unicast => ?_
  obtain ⟨cs, reads, rowsPlus, notBefore, dueBefore⟩ := relPlus.witness
  obtain ⟨net, bytes, sy, ce, rows, startRel, startRowsPlus, startNb, startDue, observed,
    startTarget, publicRun⟩ :=
    phase3_public_take_general_plus now b rel reads rowsPlus notBefore dueBefore
      selected.target (.inr ⟨openRow, rfl⟩) unicast
  let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, startSlot, _⟩ := observed
  have hwakeStart : row.timers.wake.val ≤ (effNow start now).val ∧
      row.timers.wake.val < seq.FAR.val := due
  obtain ⟨closed, after, current, events, cs', step, tick, frame, currentSlot, isClosed, stateOf,
    keptPlus, keptReads, keptRowsPlus, keptNb, keptDue, _, _, atTime, onTime⟩ :=
    peerFin_due_tick_plus now startRel reads startRowsPlus startNb startDue startSlot openRow
      hwakeStart (res cs reads rowsPlus) deferred
  cases closed with
  | true =>
    exact TcpLayerTopCloseArriveOpenDueClose.arrive_open_tick_closed rel prepare offerRead openRow
      unicast startRel observed startTarget publicRun step tick frame currentSlot (isClosed.mp rfl)
      keptPlus.toRel atTime onTime
      (fun defDue reached full => deferredControl now b relPlus selected openRow defDue reached full)
  | false =>
    have notClosed : current.state ≠ .Closed := fun hc => Bool.false_ne_true (isClosed.mpr hc)
    have sameState : current.state = row.state := stateOf.resolve_right notClosed
    exact kept now b relPlus selected openRow unicast startRel observed startTarget publicRun step
      tick frame currentSlot sameState keptPlus keptReads keptRowsPlus keptNb keptDue atTime onTime

/-- **Drop-in full (quiet + due) peer-`<FIN>` arrival over `TcpTopInvPlus`:**
composes `TcpLayerTopCloseArrivePeerFinInputs.peerFin_arrival_plus` with
`peerFin_due_arrive_plus` and `peerFinKeptPlus_of_inputsResidual`, **eliminating `peerFinDue`**,
`PrepareTotal`, `challengeCountOk`, `unaIssCrossingOffers`, `timerTickRecordInputs`, and
`timerTickDeferredReceipt` completely. -/
theorem peerFin_arrival_plus_of_residuals
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64}
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (finRes : PeerFinGoInputsResidual)
    (deferredControl : PeerFinDeferredControl mem laws config key)
    (b : Bl)
    (relPlus : TcpTopInvPlus mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn}
    (selected : SelectedCloseArrival mem laws config key s l b i row true)
    (openRow : IsOpenDataState row.state)
    (tickRes : ∀ cs, HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInvPlus mem laws config key s cs l →
      TickRecordSoundResidual laws cs i row (effNow s now))
    (deferred : ¬ row.send.una.val < row.send.max.val →
      TickDeferredPlusReceipt laws config key) :
    ArriveObl mem laws config key s l h now b :=
  peerFin_arrival_plus now b relPlus selected openRow
    (peerFinGoPlusStep_of_inputsResidual finRes)
    (fun hdue =>
      peerFin_due_arrive_plus prepare deferredControl (peerFinKeptPlus_of_inputsResidual finRes)
        b relPlus selected openRow ⟨hdue.1, hdue.2⟩ tickRes deferred)

end PeerFinDuePlus

/-! ## Axiom checks -/

#print axioms rowRecords_close_open_calm_tick
#print axioms lastRecords_close_open_calm_tick
#print axioms rowRecords_close_open_ecn_release
#print axioms lastRecords_close_open_ecn_release
#print axioms rowRecovery_backoff_not_synSent
#print axioms rowRecords_close_open_rto_backoff
#print axioms lastRecords_close_open_rto_backoff
#print axioms selectedTickPlusReceipt_of_plain
#print axioms tickDeferredPlusReceipt_of_plain
#print axioms close_open_due_tick_plus
#print axioms close_open_arrival_due_tick_plus
#print axioms closing_due_tick_plus
#print axioms lastAck_due_tick_plus
#print axioms closing_due_kept_plus
#print axioms closing_due_arrive_plus
#print axioms lastAck_due_arrive_plus
#print axioms peerFin_due_tick_plus
#print axioms peerFinKeptPlus_of_goPlus
#print axioms peerFinKeptPlus_of_inputsResidual
#print axioms peerFin_due_arrive_plus
#print axioms peerFin_arrival_plus_of_residuals

end TcpLayerTopCloseArriveDuePlus
