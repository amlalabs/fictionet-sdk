import TcpLayerTopTimersProgressWrap
import TcpLayerTopCloseArriveDeferredControl
import TcpLayerTopDataArriveQuietInputs
import TcpLayerTopDataArriveDueClose
import TcpLayerTopDataCloseDueCompose
import TcpLayerTopCloseArriveOpenDueClose
import TcpLayerTopTimersTickResidual
import TcpLayerTopTimersTickHeldFuture
import TcpLayerTopHandshakeSynSentDuePlus
import TcpLayerTopTimersTickRelCalm
import TcpLayerTopTimersTickEcnRel
import TcpLayerTopTimersTickEcnShape
import TcpLayerTopTimersTickDeferredReceipt
import TcpLayerTopTimersTickRtoOk
import TcpLayerTopTimersTickRtoShape
import TcpLayerTopTimersTickCloseIdle
import TcpLayerTopTimersTickCloseR2
import TcpLayerTopRowsInvPlusTimers
import TcpLayerTopRowsInvPlusClose
import TcpLayerTopRowSack
import TcpLayerTopRowPath
import TcpLayerTopRowReads
import TcpLayerTopRowRecovery

/-! # Due open-data arrival carrying `TcpTopInvPlus`

Discharges `dataDuePlus` (for open data rows in `.Established`, `.FinWait1`,
`.FinWait2`, `.CloseWait`) and `DataArrivePlus` cleanly over `TcpTopInvPlus`:

1. **Section 1 (`RowRecords` & `RecordsInv` across due open-data ticks):**
   Proves `RowRecords` across every kept tick branch (`TickCalm`,
   `TickRtoBackoff`, unheld/none `TickEcnRelease`, `heldFuture`, and deferred
   waiting RTO backoff for both `unheld` and `heldExpiry`), threading
   `TcpTopInvPlus` across `Tcp.step_clock` + `Tcp.tick_row_for_take` in
   `open_data_due_tick_plus` with zero `plusRecords` assumption.
2. **Section 2 (`dataStillDue_plus` & `open_data_kept_arm_plus`):**
   Re-proves `dataStillDue` over `TcpTopInvPlus` using `DataQuietGoPlusStep`
   (eliminating `challengeCountOk`, `unaIssCrossingOffers`, and
   `OpenDataGoInputs`), and shares the quiet open-data step.
3. **Section 3 (`dataDue_plus_of_residuals`):**
   Composes due open-data arrivals.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowsInvPlusSteps
open TcpLayerTopRowsInvPlusTimers
open TcpLayerTopRowRecovery
open TcpLayerTopRowReads
open TcpLayerTopRowPath
open TcpLayerTopRowSack
open TcpLayerTopTimersChosen
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickCalmIdle
open TcpLayerTopTimersTickCalmTail
open TcpLayerTopTimersTickRtoShape
open TcpLayerTopAssembly
open TcpLayerTopFrame
open TcpLayerTopTimersTickTake
open TcpLayerTopTimersTickRelOut
open TcpLayerTopTimersTickRto
open TcpLayerTopTimersRtoRfc
open TcpLayerTopTimersTickRtoCond
open TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersTickRtoRmiQuiet
open TcpLayerTopTimersTickRtoOk
open TcpLayerTopTimersTickEcnShape
open TcpLayerTopTimersTickEcnRel
open TcpLayerTopTimersTickHeldFuture
open TcpLayerTopTimersTickDeferredReceipt
open TcpLayerTopTimersTickResidual
open TcpLayerTopTimersTickCloseLog
open TcpLayerTopCloseArriveCommon
open TcpLayerTopDataArriveDueClose
open TcpLayerTopDataArriveDueKeep
open TcpLayerTopDataCloseDueCompose
open TcpLayerTopDataArriveQuietInputs
open TcpLayerTopCloseArriveDeferredControl
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopDataArriveDuePlus

section Helpers

/-- `RowSackCong` on any row with empty flight (`send.una = send.max`) given `SackBoardInv`
on a pre-row whose `sacked.len` is kept. -/
private theorem rowSackCong_of_una_eq_max {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row row' : conn.Conn Bf Rn} {inc' : Inc Msg}
    (hsack : TcpLayerSackInv.SackBoardInv lwE row)
    (huna : row.send.una = row.send.max)
    (hlen : row'.sacked.len = row.sacked.len)
    (hist : HasFourTuple row'.state → sackedBlocksSinceRto inc'.agreed (entries inc'.log) = []) :
    RowSackCong lwE row' inc' := by
  have hlen0 : row.sacked.len.val = 0 := by
    have hruns : TcpLayerSackInv.RunsInv lwE row.sacked row.send.una.val row.send.una.val := by
      change TcpLayerSackInv.RunsInv lwE row.sacked row.send.una.val row.send.max.val at hsack
      rwa [← huna] at hsack
    exact TcpLayerTopRowsInvPlusClose.runs_len_zero_of_eq hruns
  exact RowSackCong.of_empty (by rw [hlen, hlen0]) hist

/-- Appending `.timerExpired t` preserves `(rtoAfter p a tr).estimate`. -/
private theorem rtoAfter_estimate_snoc_timer (p : RtoProfile) (a : Agreed)
    (tr : List (Entry Msg)) (t : Nat) :
    (rtoAfter p a (tr ++ [.timerExpired t])).estimate = (rtoAfter p a tr).estimate := by
  unfold rtoAfter
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only [rtoStep]
  rw [TcpLayerTopDataRfc.proj_snoc_none tr (.timerExpired t) rfl, Bool.and_assoc,
    Bool.and_not_self, Bool.and_false]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · cases h : (earliestRtoPosition a tr).isSome <;> rfl
  · cases h : (earliestRtoPosition a tr).isSome <;> rfl

/-- `ecnMayMark` under `cwOpt`. -/
private theorem ecnMayMark_cwOpt (cr : Bool) (t : Nat) (p : List Event) :
    ecnMayMark (cwOpt cr t p) = ecnMayMark p :=
  TcpLayerTopTimersTickRtoRmiQuiet.ecnMayMark_cw cr t p

private theorem closingNoText_of_openData {Bf Rn : Type} {row : conn.Conn Bf Rn}
    (h : IsOpenDataState row.state) : ClosingNoText row := by
  intro st
  rw [st] at h
  exact h.elim

private theorem isOpenDataState_ne_synSent {st : conn.State} (h : IsOpenDataState st) :
    st ≠ .SynSent := (open_ne h).2.2.2.2

private theorem isOpenDataState_ne_synReceived {st : conn.State} (h : IsOpenDataState st) :
    st ≠ .SynReceived := (open_ne h).2.2.1

private theorem isOpenDataState_ne_timeWait {st : conn.State} (h : IsOpenDataState st) :
    st ≠ .TimeWait := (open_ne h).2.1

private theorem synAck_mem_cw {cr : Bool} {t : Nat} {a : Agreed} {p : List Event}
    (h : Reply.synAck ∈ owedReplies a (cwOpt cr t p)) : Reply.synAck ∈ owedReplies a p := by
  cases cr with
  | false => exact h
  | true => exact TcpLayerTopRowSynUnacked.mem_snoc_noRx (e := Event.cwndReduced t) rfl h

private theorem finAckOwed_of_tail {Bf Rn : Type} {row row1 r2 : conn.Conn Bf Rn}
    {now at' : U64} {a' : Bool}
    (old : FinAckOwed row)
    (hstate : row1.state = r2.state) (hstateR : r2.state = row.state)
    (hfin : row1.recv.fin = r2.recv.fin) (hfinR : r2.recv.fin = row.recv.fin)
    (hackR : r2.timers.ack = row.timers.ack)
    (howedR : r2.ack_owed = row.ack_owed)
    (htail : if r2.timers.ack.val ≤ now.val ∧ r2.timers.ack.val < seq.FAR.val
      then a' = true ∧ at' = seq.FAR
      else a' = r2.ack_owed ∧ at' = r2.timers.ack)
    (hack1 : row1.timers.ack = at')
    (howed1 : row1.ack_owed = a') :
    FinAckOwed row1 := by
  intro four ntw fin neFar
  rw [hack1] at neFar
  rw [howed1]
  split at htail
  · exact absurd htail.2 neFar
  · rw [htail.1, howedR]
    apply old (hstateR ▸ hstate ▸ four) (hstateR ▸ hstate ▸ ntw) (hfinR ▸ hfin ▸ fin)
    rw [← hackR, ← htail.2]
    exact neFar

private theorem quiet_of_restKind {t : Nat} {e : Entry Msg}
    (h : RestKind t e) : TcpLayerTopRowRecovery.Quiet e := by
  rcases h with ⟨c, rfl⟩ | rfl | rfl | rfl
  · exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
  · exact ⟨Or.inr ⟨t, rfl⟩, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
  · exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
  · exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩

private theorem u64_le_far (u : U64) : u.val ≤ seq.FAR.val := by
  unfold seq.FAR; exact Nat.le_of_lt_succ u.hBounds

private theorem u64_lt_far_iff (u : U64) : u.val < seq.FAR.val ↔ u ≠ seq.FAR :=
  ⟨fun h he => by rw [he] at h; exact Nat.lt_irrefl _ h,
   fun h => lt_of_le_of_ne (u64_le_far u)
     (fun he => h (UScalar.eq_of_val_eq he))⟩

private theorem recordId_of_gen {Bf Rn : Type}
    {i : Usize} {r1 r2 : conn.Conn Bf Rn} (h : r1.generation = r2.generation) :
    slotRecordId i r1 = slotRecordId i r2 := by
  unfold slotRecordId tcpNameId; rw [h]

private theorem lt32_of_nat_diff (a b : Nat) (h1 : a < b) (h2 : b - a < 2147483648) :
    TcpProtoSpec.lt32 (UInt32.ofNat a) (UInt32.ofNat b) = true := by
  rw [TcpLayerArrive.lt32_nat]
  simp only [UInt32.toNat_ofNat', decide_eq_true_eq, Nat.reducePow]
  have ham : a % 4294967296 < 4294967296 := Nat.mod_lt _ (by decide)
  have hbm : b % 4294967296 < 4294967296 := Nat.mod_lt _ (by decide)
  have hdiv : a / 4294967296 ≤ b / 4294967296 := Nat.div_le_div_right (Nat.le_of_lt h1)
  have ha := (Nat.div_add_mod a 4294967296).symm
  have hb := (Nat.div_add_mod b 4294967296).symm
  have hmod : (b % 4294967296 + 4294967296 - a % 4294967296) % 4294967296 = b - a := by
    by_cases hle : a % 4294967296 ≤ b % 4294967296
    · have hdeq : b / 4294967296 = a / 4294967296 := by
        by_contra hne
        have hlt : a / 4294967296 + 1 ≤ b / 4294967296 := Nat.lt_of_le_of_ne hdiv (Ne.symm hne)
        have : 4294967296 ≤ b - a := by omega
        omega
      have hsub : b - a = b % 4294967296 - a % 4294967296 := by omega
      rw [show b % 4294967296 + 4294967296 - a % 4294967296 =
        (b % 4294967296 - a % 4294967296) + 4294967296 by omega]
      rw [Nat.add_mod_right, ← hsub]
      exact Nat.mod_eq_of_lt (by omega)
    · have hdeq : b / 4294967296 = a / 4294967296 + 1 := by
        by_cases h0 : b / 4294967296 = a / 4294967296
        · exfalso; omega
        · by_cases h1' : a / 4294967296 + 2 ≤ b / 4294967296
          · exfalso; omega
          · omega
      have hsub : b - a = b % 4294967296 + 4294967296 - a % 4294967296 := by omega
      rw [← hsub]
      exact Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  exact ⟨Nat.sub_pos_of_lt h1, h2⟩

private theorem idleKept_now {B E : Type} {row rowI : conn.Conn B E} {now : U64}
    (hk : IdleKept row rowI now) : rowI.now = row.now := by
  rcases hk with rfl | ⟨_, r1, _, _, _, _, hr1, rfl, _⟩
  · rfl
  · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> rfl

end Helpers

/-! ## Section 1: Open-data `RowRecords` across every due-tick branch -/

section OpenDueTickPlus

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- `RowRecords` across the calm-tick branch of `Conn::tick` on an open data row. -/
private theorem rowRecords_open_calm_tick
    {row rowI row1 : conn.Conn Bf Rn} {inc : Inc Msg}
    {now : U64} {a' : Bool} {at' pt' wt' : U64}
    (old : RowRecords (runsLaw laws) row inc)
    (openRow : IsOpenDataState row.state)
    (hle_now : row.now.val ≤ now.val)
    (hk : IdleKept ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
      rowI now)
    (hack_s : if rowI.timers.ack.val ≤ now.val ∧ rowI.timers.ack.val < seq.FAR.val
      then a' = true ∧ at' = seq.FAR
      else a' = rowI.ack_owed ∧ at' = rowI.timers.ack)
    (hrow1 : row1 = { rowI with
      incarnation.ack_owed := a',
      incarnation.timers := { rowI.timers with ack := at', persist := pt', wake := wt' } }) :
    RowRecords (runsLaw laws) row1 inc := by
  have hnotSs : row1.state ≠ .SynSent := by
    subst hrow1
    rcases hk with rfl | ⟨_, r1, _, _, _, _, hr1, rfl, _⟩
    · exact isOpenDataState_ne_synSent openRow
    · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> exact isOpenDataState_ne_synSent openRow
  have hnotSr : row1.state ≠ .SynReceived := by
    subst hrow1
    rcases hk with rfl | ⟨_, r1, _, _, _, _, hr1, rfl, _⟩
    · exact isOpenDataState_ne_synReceived openRow
    · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> exact isOpenDataState_ne_synReceived openRow
  have rowRec_of : ∀ (stEq : row1.state = row.state) (sendEq : row1.send = row.send)
      (recEq : row1.congestion.recover = row.congestion.recover)
      (limEq : row1.send_cold.limited_sent = row.send_cold.limited_sent)
      (retEq : row1.retrans = row.retrans)
      (karnEq : row1.karn = row.karn) (rttEq : row1.rtt = row.rtt)
      (lastEq : row1.incarnation.last_send = row.incarnation.last_send)
      (kaEq : row1.keep_alive_ms = row.keep_alive_ms)
      (prEq : row1.probes_unanswered = row.probes_unanswered)
      (paEq : row1.probe_answered = row.probe_answered)
      (agEq : row1.agreed = row.agreed) (ecnEq : row1.ecn = row.ecn)
      (chEq : row1.challenge = row.challenge) (pmEq : row1.send_cold.path_mss = row.send_cold.path_mss)
      (lfsEq : row1.send_cold.largest_flight_segment = row.send_cold.largest_flight_segment)
      (cmEq : row1.congestion.mss = row.congestion.mss) (enEq : row1.ends.network = row.ends.network)
      (skEq : row1.sacked = row.sacked) (rcEq : row1.congestion.recovery = row.congestion.recovery)
      (rfinEq : row1.recv.fin = row.recv.fin)
      (r2stEq : rowI.state = row.state) (r2finEq : rowI.recv.fin = row.recv.fin)
      (r2ackEq : rowI.timers.ack = row.timers.ack) (r2owedEq : rowI.ack_owed = row.ack_owed)
      (hnow1 : row.now.val ≤ row1.now.val)
      (rtEq : row1.timers.retransmit = row.timers.retransmit)
      (cgEq : row1.congestion = row.congestion) (scEq : row1.send_cold = row.send_cold),
      RowRecords (runsLaw laws) row1 inc := by
    intro stEq sendEq recEq limEq retEq karnEq rttEq lastEq kaEq prEq paEq agEq ecnEq chEq
      pmEq lfsEq cmEq enEq skEq rcEq rfinEq r2stEq r2finEq r2ackEq r2owedEq hnow1 rtEq cgEq scEq
    have trEq : row1.send_cold.timer_resent_end = row.send_cold.timer_resent_end :=
      congrArg (·.timer_resent_end) scEq
    have hissEq : row1.send.iss = row.send.iss := congrArg (·.iss) sendEq
    have hunaEq : row1.send.una = row.send.una := congrArg (·.una) sendEq
    have hmaxEq : row1.send.max = row.send.max := congrArg (·.max) sendEq
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine old.1.append_quiet (es := []) (fun four => stEq ▸ four) hissEq hunaEq hmaxEq recEq
        limEq (congrArg (·.una_since) retEq) (congrArg (·.retransmissions) retEq)
        (congrArg (·.first_handoff) retEq) rfl (by simp) (fun _ h => by cases h)
        (fun h => absurd h hnotSs) rcEq
        (fun k => by
          intro four off act
          rw [congrArg (·.stamps) agEq] at off
          rw [karnEq] at act
          rw [karnEq, hunaEq, hmaxEq]
          exact k (stEq ▸ four) off act)
        (fun e => rtoEst_of_same e (fun four => stEq ▸ four) rttEq rfl)
        (fun l => lastSendLe_of_same l (fun four => stEq ▸ four) lastEq rfl)
        (fun k => by
          intro four off act
          rw [congrArg (·.stamps) agEq] at off
          rw [karnEq] at act
          rw [karnEq, hunaEq, hmaxEq]
          exact k (stEq ▸ four) off act)
        (fun o => o.append_quiet (es := []) stEq sendEq rtEq
          (congrArg (·.timer_hold) ecnEq) (congrArg (·.first_handoff) retEq)
          (congrArg (·.probe_since) retEq) rfl (by simp) (fun _ h => by cases h))
        (fun u => u.of_same (fun four => stEq ▸ four) hunaEq hmaxEq
          (congrArg (·.first_handoff) retEq) (congrArg (·.una_since) retEq) rtEq)
        (fun fc => flightCover_of_same fc (fun four => stEq ▸ four) sendEq lfsEq rfl
          ⟨[], (List.append_nil _).symm⟩)
        trEq
    · exact
        { ka_off_probes := kaOffProbes_of_same old.2.1.ka_off_probes stEq kaEq prEq
          tw_probes_zero := twProbesZero_of_same old.2.1.tw_probes_zero stEq prEq
          ecn_off_quiet := ecnOffQuiet_of_same old.2.1.ecn_off_quiet stEq
            (congrArg (·.ecn) agEq) (congrArg (·.ece_owed) ecnEq)
          ecn_may_mark := ecnMayMark_of_mono old.2.1.ecn_may_mark stEq
            (congrArg (·.ecn) agEq) (ecnMayMarkReady_of_same stEq hissEq hmaxEq) id
          tw_no_handoff := twNoHandoff_of_same old.2.1.tw_no_handoff stEq
            (congrArg (·.first_handoff) retEq)
          challenge_sync := by
            simpa only [List.append_nil] using
              challengeSync_of_append (es := []) old.2.1.challenge_sync stEq hnow1 chEq
          syn_sent := fun h => absurd h hnotSs
          probe_sync := probeSync_of_same old.2.1.probe_sync stEq
            (congrArg (·.probe_seen) retEq) paEq rfl
          crossing_taken := crossingTaken_of_not_synRecv hnotSr
          crossing_awaited := crossingAwaited_of_not_synRecv hnotSr
          unsent_wnd := (unsent_of_not (Or.inl hnotSr)).1
          unsent_crossing := (unsent_of_not (Or.inl hnotSr)).2
          awaited_syns := awaitedSyns_of_not_synRecv hnotSr
          awaited_fresh := awaitedFresh_of_not_synRecv hnotSr
          synrecv_max := synRecvMaxLe_of_not_synRecv hnotSr
          awaited_open := awaitedOpen_of_not_synRecv hnotSr
          awaited_quiet := awaitedQuiet_of_not_synRecv hnotSr
          syn_unseen := synUnseen_of_same old.2.1.syn_unseen stEq hissEq hunaEq
            (congrArg (·.probe_seen) retEq)
          synack_head := synackHead_of_log old.2.1.synack_head stEq rfl rfl
          shift_off := shiftOff_of_agreed old.2.1.shift_off stEq agEq
          recv_fin_state := recvFinState_of_same old.2.1.recv_fin_state stEq rfinEq
          fin_past_iss := finPastIss_of_send old.2.1.fin_past_iss (fun f => stEq ▸ f) sendEq
          closing_no_text := closingNoText_of_openData (stEq ▸ openRow)
          syn_recv_fresh := synRecvFresh_of_not_synRecv hnotSr
          syn_recv_lost := synRecvLost_of_not_synRecv hnotSr
          fast_una_le := fastUnaLe_of_same old.2.1.fast_una_le stEq cgEq hunaEq
          fw1_syn_cong := fw1SynCong_of_kept old.2.1.fw1_syn_cong stEq cgEq
            (congrArg (·.send_mss) agEq) (congrArg (·.prev_loss_end) scEq) hunaEq hissEq
            (congrArg (·.next) sendEq) rfl rfl
          reopened_settled := reopenedSettled_of_not_synRecv hnotSr
          fin_ack_owed := finAckOwed_of_tail (r2 := rowI) old.2.1.fin_ack_owed
            (by rw [hrow1]) r2stEq (by rw [hrow1]) r2finEq r2ackEq r2owedEq hack_s
            (by rw [hrow1]) (by rw [hrow1])
          synack_ack := synAckAck_of_step old.2.1.synack_ack stEq id hmaxEq hissEq
            (tickAck_mono r2owedEq hack_s (by rw [hrow1])) hunaEq
          seat_reads := seatReads_of_state ⟨hnotSs, hnotSr⟩
          rto_armed := TcpLayerTopRowReads.rtoArmed_of_same old.2.1.rto_armed stEq
            (congrArg (·.timer_hold) ecnEq) hunaEq hmaxEq rtEq (congrArg (·.rto) rttEq) hnow1 }
    · exact old.2.2.1.of_same (RowPathCong.same_state stEq) enEq pmEq cmEq
        (congrArg (·.stamps) agEq) (fun _ => rfl)
    · exact old.2.2.2.of_same_hist (fun four => stEq ▸ four) (by rw [skEq]) (fun _ => rfl)
        hunaEq (Nat.le_of_eq (by rw [hmaxEq])) (by rw [skEq])
  subst hrow1
  rcases hk with rfl | ⟨_, r1, _, _, _, _, hr1, rfl, _⟩
  · exact rowRec_of rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl hle_now rfl rfl rfl
  · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;>
      exact rowRec_of rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl hle_now rfl rfl rfl

/-- Preserved fields outside `TickRtoShape` needed by open-data `RowRecords`. -/
private theorem open_rto_backoff_extra_fields
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {slot : Usize}
    {row rowI r2 row1 : conn.Conn Bf Rn} {a' : Bool} {at' pt' wt' : U64}
    (hinv : SlotInv laws config key cs l clk ro ao slot row)
    (hbr : TickRtoBackoff row clk)
    (openRow : IsOpenDataState row.state)
    (hk : IdleKept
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
      row1.retrans.first_handoff = row.retrans.first_handoff ∧
      row1.incarnation.last_send = row.incarnation.last_send ∧
      row1.recv.fin = row.recv.fin ∧
      row1.send_cold.largest_flight_segment = row.send_cold.largest_flight_segment := by
  have ⟨_, _, _, _, hlt, noR2⟩ := hbr
  have hft : HasFourTuple row.state := open_four openRow
  obtain ⟨_, _, _, _, _, a6, _, _, _, _, _, _, _, _, _, _, a17, a18, a19, a20, _, _, _, _,
    _, a26, _⟩ := hinv.slot_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  obtain ⟨_, _, _, _, _, _, f7, _, _, f10, _, _, _, _, _, _, _, _, f19, f20, f21⟩ :=
    idleKept_fields hk
  have hI_eqs : rowI.send_cold = row.send_cold ∧
      rowI.incarnation.last_send = row.incarnation.last_send ∧
      rowI.recv = row.recv := by
    rcases hk with rfl | ⟨_, r1, _, _, _, _, hr1, rfl, _⟩
    · exact ⟨rfl, rfl, rfl⟩
    · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩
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
    exact ⟨congrArg (·.path_mss) hI_eqs.1, congrArg (·.probe_seen) f7,
      congrArg (·.first_handoff) f7, hI_eqs.2.1, congrArg (·.fin) hI_eqs.2.2,
      congrArg (·.largest_flight_segment) hI_eqs.1⟩

/-- `RowRecords` across an RTO backoff on an open data row (both open-window
and zero-window probe modes). -/
private theorem rowRecords_open_rto_backoff
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {slot : Usize}
    {row row1 : conn.Conn Bf Rn} {inc : Inc Msg}
    (hinv : SlotInv laws config key cs l clk ro ao slot row)
    (matched : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId slot row) row inc)
    (old : RowRecords (runsLaw laws) row inc)
    (openRow : IsOpenDataState row.state)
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
  have hft : HasFourTuple row.state := open_four openRow
  obtain ⟨_, issUna, unaNext, nextMax, _, flightLe, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _⟩ := hinv.slot_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  obtain ⟨_, rowI, r2, a', at', pt', wt', ⟨hk, _⟩, hstep, _, _, _, hrow1,
    hkarn_false, hdeadline, _, _, huna_since, _, _, hack_timer, howed_mono, _, _, _,
    hecn, hcong, hloss, fields, _, _, keptParts⟩ :=
    tick_rto_shape
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      hinv rfl hbr hrun
  have hlossWin := hloss
  obtain ⟨hpath_mss, hprobe_seen, hfirst_handoff, hlast_send, hrecv_fin, hlfs⟩ :=
    open_rto_backoff_extra_fields hinv hbr openRow hk hstep hrow1
  have hstate : row1.state = row.state := keptParts .state (by decide)
  have hopen1 : IsOpenDataState row1.state := hstate ▸ openRow
  have hnotSs1 : row1.state ≠ .SynSent := isOpenDataState_ne_synSent hopen1
  have hnotSr1 : row1.state ≠ .SynReceived := isOpenDataState_ne_synReceived hopen1
  have hiss : row1.send.iss = row.send.iss := keptParts .sendIss (by decide)
  have huna : row1.send.una = row.send.una := keptParts .sendUna (by decide)
  have hsmax : row1.send.max = row.send.max := keptParts .sendMax (by decide)
  have houtstanding : row.send.una.val < row.send.max.val := hbr.2.2.2.2.1
  have hnow_le : row.now.val ≤ row1.now.val := by
    rw [fields.clock_eq]; exact hinv.row_now_le
  have hentries : entries afterInc.log = entries inc.log ++ es := by
    rw [appendOwn_entries, entries_map_entry]
  have hagreed : afterInc.agreed = inc.agreed := appendOwn_agreed _ _
  have hproto_cw : afterInc.proto =
      cwOpt (!rtoZwp row && ectEver inc.proto) clk.val inc.proto := by
    change proj (entries (Inc.appendOwn inc (es.map Ev.entry)).log) = _
    rw [appendOwn_entries, entries_map_entry]
    exact proj_backoff (entries inc.log) clk.val _ _ _ _
  let esRest : List (Entry Msg) := backoffRest clk.val (rtoCong inc row row1.congestion)
    (!rtoZwp row && ectEver inc.proto) (rtoR1Hit row clk) (rtoR1Report row clk)
  have hlog_cons : entries afterInc.log = entries inc.log ++ .timerExpired clk.val :: esRest := by
    rw [hentries]; exact congrArg (entries inc.log ++ ·) (rtoBackoffEntries_eq _ _ _ _ _)
  have hlog_app : entries afterInc.log = (entries inc.log ++ [.timerExpired clk.val]) ++ esRest := by
    rw [hlog_cons]; simp
  have hquiet : ∀ e ∈ esRest, TcpLayerTopRowRecovery.Quiet e :=
    fun _ he => quiet_of_restKind (restKind_of_mem he)
  have hRec1 : RowRecovery row1 afterInc := by
    have heo : earliestOutstanding inc.agreed inc.proto = some (UInt32.ofNat row.send.una.val) := by
      rw [TcpLayerTopTimersTickRow.earliestOutstanding_of_row matched hft issUna
        (unaNext.trans nextMax) flightLe, ite_eq_left houtstanding]
    have hsent : row.send.iss.val < row.send.max.val := by omega
    have hnxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat row.send.max.val :=
      (matched.snd_sync hft hsent).2.2.1
    have hrec_max : row1.congestion.recover.val + 1 = row.send.max.val := by
      have h0 := hcong.2.2.1; omega
    have hcnt : row1.retrans.retransmissions.val =
        min (retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired clk.val])
          (UInt32.ofNat row.send.una.val)) U8.max := by
      rw [fields.counted_expiry]; exact retry.1
    have hlastText : lastTextSendAt (entries afterInc.log) = lastTextSendAt (entries inc.log) := by
      unfold lastTextSendAt
      have htx : txs (proj (entries afterInc.log)) = txs inc.proto := by
        change txs afterInc.proto = txs inc.proto
        rw [hproto_cw, TcpLayerTopTimersTickRtoRmiQuiet.txs_cw]
      rw [htx]; rfl
    refine
      { newreno_sync := fun _ _ => by
          have hend : newRenoRecoveryEnd afterInc.agreed (entries afterInc.log) =
              some (UInt32.ofNat row.send.max.val) := by
            rw [hagreed, hlog_app,
              append_quiet_of_snoc _ (newRenoRecoveryEnd_snoc_quiet inc.agreed) _ _ hquiet,
              newRenoRecoveryEnd_snoc_timer]
            change (if (earliestOutstanding inc.agreed inc.proto).isSome then
              some (sndState inc.agreed inc.proto).nxt else _) = _
            rw [heo, hnxt]; simp
          rw [hend, huna, hsmax, hrec_max]
          refine ⟨fun e he => ?_, fun he => by cases he⟩
          cases he
          exact ⟨rfl, Nat.le_of_lt houtstanding, Nat.le_refl _⟩
        limited_sync := fun _ _ _ _ => by
          rw [hagreed, hlog_app,
            append_quiet_of_snoc _ (limitedSent_snoc_quiet inc.agreed) _ _ hquiet,
            limitedSent_snoc_timer]
          exact Nat.zero_le _
        retrans_origin_sync := fun _ _ => by
          obtain ⟨hpos, hsince, _⟩ := old.1.retrans_origin_sync hft houtstanding
          have hpos1 : earliestRtoPosition inc.agreed (entries inc.log ++ [.timerExpired clk.val]) =
              some (UInt32.ofNat row.send.una.val) := by
            rw [earliestRtoPosition_snoc_timer, hpos]
          obtain ⟨p1, p2, p3⟩ := rto_append_quiet inc.agreed _ esRest hquiet _ hpos1
          rw [hagreed, hlog_app, huna, huna_since, p1, p2, p3,
            ordinaryRtoStallSince_snoc_timer inc.agreed _ clk.val _ hpos]
          exact ⟨rfl, hsince, hcnt⟩
        rto_sync := fun _ _ rp hrp => by
          have hold := old.1.rto_sync hft hsent
          have hpt : rtoRecoveryPoint afterInc.agreed (entries afterInc.log) =
              some (UInt32.ofNat row.send.max.val) := by
            rw [hagreed, hlog_app,
              append_quiet_of_snoc _ (rtoRecoveryPoint_snoc_quiet inc.agreed) _ _ hquiet,
              rtoRecoveryPoint_snoc_timer]
            have heo' : earliestOutstanding inc.agreed (proj (entries inc.log)) =
                some (UInt32.ofNat row.send.una.val) := heo
            have hnxt' : (sndState inc.agreed (proj (entries inc.log))).nxt =
                UInt32.ofNat row.send.max.val := hnxt
            rw [heo', hnxt', ite_eq_left_of_eq_true _ _ (eq_true Option.isSome_some)]
            cases hr0 : rtoRecoveryPoint inc.agreed (entries inc.log) with
            | none => rfl
            | some r0 =>
              dsimp only
              obtain ⟨hr0e, hr0_una, hr0_max⟩ := hold r0 hr0
              by_cases hlt : lt32 r0 (UInt32.ofNat row.send.max.val) = true
              · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]
                by_cases heq : row.congestion.recover.val + 1 = row.send.max.val
                · rw [hr0e, heq]
                · have hlt' : lt32 (UInt32.ofNat (row.congestion.recover.val + 1))
                      (UInt32.ofNat row.send.max.val) = true :=
                    lt32_of_nat_diff (row.congestion.recover.val + 1) row.send.max.val
                      (Nat.lt_of_le_of_ne hr0_max heq)
                      (Nat.lt_of_le_of_lt (Nat.sub_le_sub_left (Nat.le_trans hr0_una (Nat.le_succ _)) row.send.max.val)
                        (Nat.lt_of_le_of_lt flightLe (by decide)))
                  exact absurd (hr0e ▸ hlt') hlt
          rw [hpt] at hrp
          obtain rfl := Option.some.inj hrp
          rw [huna, hsmax, hrec_max]
          exact ⟨rfl, by omega, Nat.le_refl _⟩
        handoff_sync := fun _ hidle => by
          rw [huna, hsmax] at hidle
          exact absurd (congrArg UScalar.val hidle) (Nat.ne_of_lt houtstanding)
        syn_resent_timeout := fun hss => absurd hss hnotSs1
        karn_before := karnBefore_of_inactive hkarn_false
        rto_est_sync := fun _ => containsAfter (old.1.rto_est_sync hft)
        last_send_sync := lastSendLe_of_same old.1.last_send_sync (fun _ => hft) hlast_send hlastText
        karn_after := karnAfter_of_inactive hkarn_false
        deferred_origin := fun _ => DeferredOriginRowInv.of_flight
          (by rw [huna, hsmax]; exact houtstanding)
          (by rw [hfirst_handoff]; exact (old.1.deferred_origin hft).flight_no_handoff houtstanding)
          (by
            rw [hagreed, hlog_app]
            exact syn_prefix_sync_append_quiet inc.agreed _ _ hquiet
              (syn_prefix_sync_snoc_timer inc.agreed _ clk.val (old.1.deferred_origin hft).syn_prefix_sync))
        una_since_far := old.1.una_since_far.of_armed hft (Or.inl houtstanding)
          (fun h0 => by have hlt := hbr.2.2.2.1.2; rw [h0] at hlt; exact Nat.lt_irrefl _ hlt)
          huna_since
        flight_cover := flightCover_of old.1.flight_cover (fun _ => hft) hiss
          (Nat.le_of_eq (by rw [huna])) (Nat.le_of_eq (by rw [hsmax])) (fun p hp => by
            rw [show row1.send.fin = row.send.fin from keptParts .sendFin (by decide)]; exact hp)
          (Nat.le_of_eq (by rw [hlfs])) hagreed ⟨es, hentries⟩
        resent_sync := TcpLayerTopTimersTickRecordInputs.resentSync_backoff matched
          old.1.resent_sync (fun _ => hft) hft issUna houtstanding heo hiss huna hsmax hloss.1
          hcong.2.2.2.1 hagreed hlog_cons hquiet }
  have hag : row1.agreed = row.agreed := keptParts .agreed (by decide)
  have hecn_eq : row1.agreed.ecn = row.agreed.ecn := congrArg (·.ecn) hag
  have hstamps_eq : row1.agreed.stamps = row.agreed.stamps := congrArg (·.stamps) hag
  have heffProbe : effProbeAny afterInc.agreed afterInc.proto = effProbeAny inc.agreed inc.proto := by
    rw [hagreed, hproto_cw]
    by_cases hcw : (!rtoZwp row && ectEver inc.proto) = true
    · simp only [cwOpt, hcw]
      exact effProbeAny_append_no_sent _ _ _ (by intro e he; simp at he; subst he; trivial)
    · simp [cwOpt, hcw]
  have hfinAck : FinAckOwed row1 := by
    intro _ _ fin1 neFar1
    rcases hack_timer with hfar | hsame
    · exact absurd hfar neFar1
    · exact howed_mono (old.2.1.fin_ack_owed hft (isOpenDataState_ne_timeWait openRow)
        (hrecv_fin ▸ fin1) (hsame ▸ neFar1))
  have hReads1 : RowReads row1 afterInc :=
    { ka_off_probes := kaOffProbes_of_same old.2.1.ka_off_probes hstate
        (keptParts .keepAliveMs (by decide)) (keptParts .probesUnanswered (by decide))
      tw_probes_zero := twProbesZero_of_same old.2.1.tw_probes_zero hstate
        (keptParts .probesUnanswered (by decide))
      ecn_off_quiet := ecnOffQuiet_of_same old.2.1.ecn_off_quiet hstate hecn_eq hecn.1
      ecn_may_mark := ecnMayMark_of_mono old.2.1.ecn_may_mark hstate hecn_eq
        (ecnMayMarkReady_of_same hstate hiss hsmax) (fun hm => by rw [hproto_cw, ecnMayMark_cwOpt]; exact hm)
      tw_no_handoff := twNoHandoff_of_same old.2.1.tw_no_handoff hstate hfirst_handoff
      challenge_sync := by
        rw [hagreed, hentries]
        exact challengeSync_of_append old.2.1.challenge_sync hstate hnow_le fields.challenge_eq
      syn_sent := fun hss => absurd hss hnotSs1
      probe_sync := probeSync_of_same old.2.1.probe_sync hstate hprobe_seen
        (keptParts .probeAnswered (by decide)) heffProbe
      crossing_taken := crossingTaken_of_not_synRecv hnotSr1
      crossing_awaited := crossingAwaited_of_not_synRecv hnotSr1
      unsent_wnd := (unsent_of_not (Or.inl hnotSr1)).1
      unsent_crossing := (unsent_of_not (Or.inl hnotSr1)).2
      awaited_syns := awaitedSyns_of_not_synRecv hnotSr1
      awaited_fresh := awaitedFresh_of_not_synRecv hnotSr1
      synrecv_max := synRecvMaxLe_of_not_synRecv hnotSr1
      awaited_open := awaitedOpen_of_not_synRecv hnotSr1
      awaited_quiet := awaitedQuiet_of_not_synRecv hnotSr1
      syn_unseen := synUnseen_of_same old.2.1.syn_unseen hstate hiss huna hprobe_seen
      synack_head := fun four ntw => by
        unfold TcpLayerTopRowSynUnacked.SynAckOwedHead
        rw [hagreed, hproto_cw]
        have oldHead := old.2.1.synack_head (hstate ▸ four) (hstate ▸ ntw)
        cases (!rtoZwp row && ectEver inc.proto)
        · exact oldHead
        · exact TcpLayerTopRowSynUnacked.head_snoc_quiet rfl rfl (fun _ _ => nofun) oldHead
      shift_off := shiftOff_of_agreed old.2.1.shift_off hstate hag
      recv_fin_state := recvFinState_of_same old.2.1.recv_fin_state hstate
        (keptParts .recvFin (by decide))
      fin_past_iss := finPastIss_of_same old.2.1.fin_past_iss (fun f => hstate ▸ f) (keptParts .sendFin (by decide)) hiss
      closing_no_text := closingNoText_of_openData hopen1
      reopened_settled := reopenedSettled_of_not_synRecv hnotSr1
      fin_ack_owed := hfinAck
      synack_ack := synAckAck_of_step old.2.1.synack_ack hstate
        (fun h => by rw [hagreed, hproto_cw] at h; exact synAck_mem_cw h) hsmax hiss howed_mono huna
      seat_reads := seatReads_of_state ⟨hnotSs1, hnotSr1⟩
      syn_recv_fresh := synRecvFresh_of_not_synRecv hnotSr1
      syn_recv_lost := synRecvLost_of_not_synRecv hnotSr1
      fast_una_le := fastUnaLe_of_not_fast (TcpLayerTopTimersTickRtoShape.CongestionBackoff.not_fast hcong)
      -- RFC 6298 section 5.5, RFC 5681 section 3.1: the RTO at SND.UNA = ISS sets one SMSS
      fw1_syn_cong := fun hfw hu => by
        have hu0 : row.send.una = row.send.iss := by rw [← huna, ← hiss]; exact hu
        obtain ⟨h0, -⟩ := old.2.1.fw1_syn_cong (by rw [← hstate]; exact hfw) hu0
        have hle := TcpLayerTopTimersTickRtoShape.CongestionBackoff.cwnd_le_mss hcong hu0
        exact ⟨⟨hcong.1.trans (h0.mss_eq.trans (congrArg (·.send_mss) hag).symm),
          TcpLayerTopTimersTickRtoShape.CongestionBackoff.not_fast hcong,
          (hlossWin.2.2 h0.not_fast).2.trans h0.prev_loss_zero,
          Nat.le_trans hle (TcpLayerTopRowReads.le_initialWindow _)⟩, fun _ => hle⟩
      rto_armed := TcpLayerTopRowReads.rtoArmed_of_deadline_val (by rw [fields.clock_eq]; exact hdeadline) }
  have hPath1 : RowPathCong row1 afterInc :=
    old.2.2.1.of_append (RowPathCong.same_state hstate)
      (congrArg (·.network) (keptParts .ends (by decide)))
      hpath_mss hcong.1 hstamps_eq hentries
      (fun e he _ _ => by
        rcases mem_backoff he with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;>
          exact ⟨(by intro h; cases h), (by intro h; cases h)⟩)
  have hSack1 : RowSackCong (runsLaw laws) row1 afterInc :=
    RowSackCong.of_empty (by rw [fields.sacked_eq]; rfl)
      (fun _ => by
        rw [hagreed, hentries]
        exact TcpLayerTopTimersTickRtoRmiLog.sackedBlocks_rtoBackoff _ _ _ _ _ _ _)
  exact ⟨hRec1, hReads1, hPath1, hSack1⟩

/-- `RowRecords` across `TickEcnRelease` (with `first_handoff = .None`) on an open data row. -/
private theorem rowRecords_open_ecn_release
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {slot : Usize}
    {row row1 : conn.Conn Bf Rn} {inc : Inc Msg}
    (hinv : SlotInv laws config key cs l clk ro ao slot row)
    (matched : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId slot row) row inc)
    (old : RowRecords (runsLaw laws) row inc)
    (openRow : IsOpenDataState row.state)
    (hbr : TickEcnRelease row clk)
    (noHandoff : row.retrans.first_handoff = .None)
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row clk = ok row1) :
    RowRecords (runsLaw laws) row1 (TcpLayerTopRecoverable.extendLast inc (.entry (.timerExpired clk.val))) := by
  have hft : HasFourTuple row.state := open_four openRow
  have huna : row.send.una = row.send.max := by
    have := hinv.slot_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
    have h1 := this.2.2.1; have h2 := this.2.2.2.1
    have hno := hbr.2.2.2.2.1
    exact UScalar.eq_of_val_eq (by omega)
  have hiss : row.send.iss.val ≤ row.send.una.val :=
    (hinv.slot_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft).2.1
  have heo : earliestOutstanding inc.agreed inc.proto = none :=
    TcpLayerTopTimersTickEcnRfc.earliestOutstanding_none matched hft hiss huna
  obtain ⟨_, rowI, r2, a', at', _, _, hk, hrel, hack_s, _, _, hrow1⟩ :=
    tick_ecn_shape
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      hinv rfl hbr noHandoff hrun
  obtain ⟨mask, hmaskRun, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { rowI with
      incarnation.timers := { rowI.timers with retransmit := seq.FAR },
      incarnation.ecn := { rowI.ecn with timer_hold := false } }
  have hr2eq : r2 = { rowI with
      incarnation.cold_mask := mask,
      incarnation.timers := { rowI.timers with retransmit := seq.FAR },
      incarnation.ecn := { rowI.ecn with timer_hold := false } } :=
    ok_inj (hrel.symm.trans hmaskRun)
  set inc' := TcpLayerTopRecoverable.extendLast inc (.entry (.timerExpired clk.val))
  have hentries : entries inc'.log = entries inc.log ++ [.timerExpired clk.val] :=
    TcpLayerTopTimersTickEcnRfc.entries_extendLast inc (.timerExpired clk.val)
  have hproto : inc'.proto = inc.proto :=
    TcpLayerTopTimersTickEcnRfc.proto_extendLast_timer inc clk.val
  have hagreed : inc'.agreed = inc.agreed := rfl
  have hnow_le : row.now.val ≤ row1.now.val := by
    have hi : row.now.val ≤ clk.val := hinv.row_now_le
    rw [hrow1, hr2eq]; change row.now.val ≤ rowI.now.val
    rw [idleKept_now hk]; exact hi
  have hnotSs1 : row1.state ≠ .SynSent := by
    rw [hrow1, hr2eq]
    rcases hk with rfl | ⟨_, r1, _, _, _, _, hr1, rfl, _⟩
    · exact isOpenDataState_ne_synSent openRow
    · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> exact isOpenDataState_ne_synSent openRow
  have hnotSr1 : row1.state ≠ .SynReceived := by
    rw [hrow1, hr2eq]
    rcases hk with rfl | ⟨_, r1, _, _, _, _, hr1, rfl, _⟩
    · exact isOpenDataState_ne_synReceived openRow
    · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> exact isOpenDataState_ne_synReceived openRow
  have mk_of : ∀ (stEq : rowI.state = row.state) (sendEq : rowI.send = row.send)
      (congEq : rowI.congestion = row.congestion) (scEq : rowI.send_cold = row.send_cold)
      (retEq : rowI.retrans = row.retrans) (karnEq : rowI.karn = row.karn)
      (rttEq : rowI.rtt = row.rtt) (lastEq : rowI.incarnation.last_send = row.incarnation.last_send)
      (kaEq : rowI.keep_alive_ms = row.keep_alive_ms) (prEq : rowI.probes_unanswered = row.probes_unanswered)
      (paEq : rowI.probe_answered = row.probe_answered) (agEq : rowI.agreed = row.agreed)
      (ecnEq : rowI.ecn = row.ecn) (chEq : rowI.challenge = row.challenge)
      (enEq : rowI.ends.network = row.ends.network) (skEq : rowI.sacked = row.sacked)
      (rfinEq : rowI.recv.fin = row.recv.fin)
      (rackEq : rowI.timers.ack = row.timers.ack) (rowedEq : rowI.ack_owed = row.ack_owed),
      RowRecords (runsLaw laws) row1 inc' := by
    intro stEq sendEq congEq scEq retEq karnEq rttEq lastEq kaEq prEq paEq agEq ecnEq chEq
      enEq skEq rfinEq rackEq rowedEq
    have hst1 : row1.state = row.state := by rw [hrow1, hr2eq]; exact stEq
    have hsend1 : row1.send = row.send := by rw [hrow1, hr2eq]; exact sendEq
    have hiss1 : row1.send.iss = row.send.iss := congrArg (·.iss) hsend1
    have huna1 : row1.send.una = row.send.una := congrArg (·.una) hsend1
    have hmax1 : row1.send.max = row.send.max := congrArg (·.max) hsend1
    have hcong1 : row1.congestion = row.congestion := by rw [hrow1, hr2eq]; exact congEq
    have hsc1 : row1.send_cold = row.send_cold := by rw [hrow1, hr2eq]; exact scEq
    have hret1 : row1.retrans = row.retrans := by rw [hrow1, hr2eq]; exact retEq
    have hkarn1 : row1.karn = row.karn := by rw [hrow1, hr2eq]; exact karnEq
    have hrtt1 : row1.rtt = row.rtt := by rw [hrow1, hr2eq]; exact rttEq
    have hlast1 : row1.incarnation.last_send = row.incarnation.last_send := by
      rw [hrow1, hr2eq]; exact lastEq
    have hag1 : row1.agreed = row.agreed := by rw [hrow1, hr2eq]; exact agEq
    have hrec1 : RowRecovery row1 inc' :=
      { newreno_sync := fun _ hsyn => by
          rw [hagreed, hentries, newRenoRecoveryEnd_snoc_timer]
          have heo' : earliestOutstanding inc.agreed (proj (entries inc.log)) = none := heo
          rw [heo']; simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          rw [huna1, hmax1, congrArg (·.recover) hcong1]
          exact old.1.newreno_sync hft (by rw [← hiss1, ← hmax1]; exact hsyn)
        limited_sync := fun _ _ _ _ => by
          rw [hagreed, hentries, limitedSent_snoc_timer]; exact Nat.zero_le _
        retrans_origin_sync := fun _ hfl => by
          rw [huna1, hmax1, huna] at hfl; exact absurd hfl (Nat.lt_irrefl _)
        rto_sync := fun _ hsyn rp hrp => by
          rw [hagreed, hentries, rtoRecoveryPoint_snoc_timer] at hrp
          have heo' : earliestOutstanding inc.agreed (proj (entries inc.log)) = none := heo
          rw [heo'] at hrp; simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hrp
          rw [huna1, hmax1, congrArg (·.recover) hcong1]
          exact old.1.rto_sync hft (by rw [← hiss1, ← hmax1]; exact hsyn) rp hrp
        handoff_sync := fun _ _ => by
          rw [congrArg (·.first_handoff) hret1, noHandoff]
          refine ⟨(fun h => by cases h), (fun _ => ?_)⟩
          rw [hagreed, hentries, deferredRtoOrigin_snoc_timer]
          exact (old.1.handoff_sync hft huna).2 noHandoff
        syn_resent_timeout := fun hss => absurd hss hnotSs1
        karn_before := karnBefore_snoc old.1.karn_before (fun _ => hft)
          (congrArg (·.stamps) hag1) hkarn1 huna1 hmax1 hagreed hentries
          (fun _ _ h => by cases h)
        rto_est_sync := fun _ => by
          rw [hagreed, hentries, rtoAfter_estimate_snoc_timer, hrtt1]
          exact old.1.rto_est_sync hft
        last_send_sync := lastSendLe_of_same old.1.last_send_sync (fun _ => hft) hlast1 (by
          unfold lastTextSendAt
          simp only [show proj (entries inc'.log) = inc.proto from hproto]
          rfl)
        karn_after := karnAfter_snoc old.1.karn_after (fun _ => hft)
          (congrArg (·.stamps) hag1) hkarn1 huna1 hmax1 hagreed hentries
          (fun _ _ h => by cases h)
        deferred_origin := fun _ => DeferredOriginRowInv.of_none
          (by rw [congrArg (·.first_handoff) hret1]; exact noHandoff)
          (by rw [hrow1, hr2eq])
          (by
            rw [hagreed, hentries]
            exact syn_prefix_sync_snoc_timer inc.agreed _ clk.val (old.1.deferred_origin hft).syn_prefix_sync)
        una_since_far := UnaSinceFar.of_disarmed (by rw [hrow1, hr2eq])
        flight_cover := flightCover_of_same old.1.flight_cover (fun _ => hft) hsend1
          (congrArg (·.largest_flight_segment) hsc1) hagreed ⟨_, hentries⟩
        resent_sync := old.1.resent_sync.timer_idle (fun _ => hft) hiss1 huna1 hmax1
          (congrArg (·.timer_resent_end) hsc1) (congrArg (·.recovery) hcong1)
          (Nat.le_of_eq (by rw [huna])) heo hagreed hentries (fun _ h => by cases h) }
    have hece1 : row1.ecn.ece_owed = row.ecn.ece_owed := by
      rw [hrow1, hr2eq]; exact congrArg (·.ece_owed) ecnEq
    have hreads1 : RowReads row1 inc' :=
      { ka_off_probes := kaOffProbes_of_same old.2.1.ka_off_probes hst1
          (by rw [hrow1, hr2eq]; exact kaEq) (by rw [hrow1, hr2eq]; exact prEq)
        tw_probes_zero := twProbesZero_of_same old.2.1.tw_probes_zero hst1
          (by rw [hrow1, hr2eq]; exact prEq)
        ecn_off_quiet := ecnOffQuiet_of_same old.2.1.ecn_off_quiet hst1
          (congrArg (·.ecn) hag1) hece1
        ecn_may_mark := ecnMayMark_of_mono old.2.1.ecn_may_mark hst1
          (congrArg (·.ecn) hag1) (ecnMayMarkReady_of_same hst1 hiss1 hmax1)
          (fun hm => by rw [hproto]; exact hm)
        tw_no_handoff := twNoHandoff_of_same old.2.1.tw_no_handoff hst1
          (congrArg (·.first_handoff) hret1)
        challenge_sync := by
          rw [hagreed, hentries]
          exact challengeSync_of_append old.2.1.challenge_sync hst1 hnow_le
            (by rw [hrow1, hr2eq]; exact chEq)
        syn_sent := fun hss => absurd hss hnotSs1
        probe_sync := probeSync_of_same old.2.1.probe_sync hst1
          (congrArg (·.probe_seen) hret1) (by rw [hrow1, hr2eq]; exact paEq)
          (by rw [hagreed, hproto])
        crossing_taken := crossingTaken_of_not_synRecv hnotSr1
        crossing_awaited := crossingAwaited_of_not_synRecv hnotSr1
        unsent_wnd := (unsent_of_not (Or.inl hnotSr1)).1
        unsent_crossing := (unsent_of_not (Or.inl hnotSr1)).2
        awaited_syns := awaitedSyns_of_not_synRecv hnotSr1
        awaited_fresh := awaitedFresh_of_not_synRecv hnotSr1
        synrecv_max := synRecvMaxLe_of_not_synRecv hnotSr1
        awaited_open := awaitedOpen_of_not_synRecv hnotSr1
        awaited_quiet := awaitedQuiet_of_not_synRecv hnotSr1
        syn_unseen := synUnseen_of_same old.2.1.syn_unseen hst1 hiss1 huna1
          (congrArg (·.probe_seen) hret1)
        synack_head := synackHead_of_log old.2.1.synack_head hst1 hagreed hproto
        shift_off := shiftOff_of_agreed old.2.1.shift_off hst1 hag1
        recv_fin_state := recvFinState_of_same old.2.1.recv_fin_state hst1
          (by rw [hrow1, hr2eq]; exact rfinEq)
        fin_past_iss := finPastIss_of_send old.2.1.fin_past_iss (fun f => hst1 ▸ f) hsend1
        closing_no_text := closingNoText_of_openData (hst1 ▸ openRow)
        syn_recv_fresh := synRecvFresh_of_not_synRecv hnotSr1
        syn_recv_lost := synRecvLost_of_not_synRecv hnotSr1
        fast_una_le := fastUnaLe_of_same old.2.1.fast_una_le hst1 hcong1 (congrArg (·.una) hsend1)
        fw1_syn_cong := fw1SynCong_of_kept old.2.1.fw1_syn_cong hst1 hcong1
          (congrArg (·.send_mss) hag1) (congrArg (·.prev_loss_end) hsc1) (congrArg (·.una) hsend1)
          (congrArg (·.iss) hsend1) (congrArg (·.next) hsend1) (by rw [hproto]) (by rw [hproto])
        reopened_settled := reopenedSettled_of_not_synRecv hnotSr1
        fin_ack_owed := finAckOwed_of_tail old.2.1.fin_ack_owed
          (by rw [hrow1]) (by rw [hr2eq]; exact stEq) (by rw [hrow1]) (by rw [hr2eq]; exact rfinEq)
          (by rw [hr2eq]; exact rackEq) (by rw [hr2eq]; exact rowedEq) hack_s
          (by rw [hrow1]) (by rw [hrow1])
        synack_ack := synAckAck_of_step old.2.1.synack_ack hst1
          (fun h => by rw [hagreed, hproto] at h; exact h) hmax1 hiss1
          (tickAck_mono (by rw [hr2eq]; exact rowedEq) hack_s (by rw [hrow1])) huna1
        seat_reads := seatReads_of_state ⟨hnotSs1, hnotSr1⟩
        rto_armed := TcpLayerTopRowReads.rtoArmed_of_una_eq_max (by rw [huna1, hmax1]; exact huna) }
    have hpath1 : RowPathCong row1 inc' :=
      old.2.2.1.of_append (RowPathCong.same_state hst1)
        (by rw [hrow1, hr2eq]; exact enEq) (congrArg (·.path_mss) hsc1)
        (congrArg (·.mss) hcong1) (congrArg (·.stamps) hag1) hentries
        (fun e he _ _ => by
          simp only [List.mem_singleton] at he; subst he
          exact ⟨(by intro h; cases h), (by intro h; cases h)⟩)
    have hsack1 : RowSackCong (runsLaw laws) row1 inc' :=
      rowSackCong_of_una_eq_max hinv.slot_wf.2.2.2.2.2.2.1 huna
        (by rw [hrow1, hr2eq, skEq])
        (fun _ => by
          rw [hagreed, hentries]
          exact TcpLayerTopRowSack.sackedBlocks_timeout _ _ _)
    exact ⟨hrec1, hreads1, hpath1, hsack1⟩
  rcases hk with rfl | ⟨_, r1, _, _, _, _, hr1, rfl, _⟩
  · exact mk_of rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;>
      exact mk_of rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-! ### Unified deferred waiting RTO backoff preserving `TcpTopInvPlus` (`unheld` & `heldExpiry` below R2) -/

private structure WaitingRowFields (row rowI row1 marked : conn.Conn Bf Rn)
    (rtt' : fictionet_core.rtt.Tcp) (deadline now : U64) : Prop where
  state : row1.state = row.state
  send : row1.send = row.send
  rtt : row1.rtt = rtt'
  rtt_config : row1.rtt_config = row.rtt_config
  settings : row1.settings = row.settings
  reopen : row1.reopen = row.reopen
  opened : row1.opened = row.opened
  probe_answered : row1.probe_answered = row.probe_answered
  idle : row1.idle = row.idle
  keep_alive_ms : row1.keep_alive_ms = row.keep_alive_ms
  user_timeout_ms : row1.user_timeout_ms = row.user_timeout_ms
  now : row1.now = now
  generation : row1.generation = row.generation
  ends : row1.ends = row.ends
  bound : row1.bound = row.bound
  reset : row1.reset = row.reset
  congestion : row1.congestion = row.congestion
  cc : row1.cc = row.cc
  agreed : row1.agreed = row.agreed
  send_cold : row1.send_cold = { row.send_cold with
    limited_sent := marked.send_cold.limited_sent,
    limited_credit := marked.send_cold.limited_credit }
  recv : row1.recv = row.recv
  recv_cold : row1.recv_cold = row.recv_cold
  send_buffer : row1.send_buffer = row.send_buffer
  recv_buffer : row1.recv_buffer = row.recv_buffer
  early : row1.early = row.early
  sacked : row1.sacked = row.sacked
  karn : row1.karn = row.karn
  resend : row1.resend = row.resend
  ecn : row1.ecn = { row.ecn with
    timer_hold := false
    reduced_until := TcpLayerTier1.waitingFirstReducedUntil row.send (decide (row.send.una = row.send.iss)) }
  probes_unanswered : row1.probes_unanswered = row.probes_unanswered
  last_heard : row1.last_heard = row.last_heard
  outstanding_since : row1.outstanding_since = row.outstanding_since
  tw_at_far : row1.tw_at_far = row.tw_at_far
  ack_delay_ms : row1.ack_delay_ms = row.ack_delay_ms
  challenge : row1.challenge = row.challenge
  tx_base_sum : row1.tx_base_sum = row.tx_base_sum
  tx_max_len : row1.tx_max_len = row.tx_max_len
  tos : row1.tos = row.tos
  hop_limit : row1.hop_limit = row.hop_limit
  nagle : row1.nagle = row.nagle
  has_rx_ack_window : row1.has_rx_ack_window = row.has_rx_ack_window
  last_rx_ack_window : row1.last_rx_ack_window = row.last_rx_ack_window
  ts_recent : row1.ts_recent = row.ts_recent
  last_ack_sent : row1.last_ack_sent = row.last_ack_sent
  timers_retransmit : row1.timers.retransmit = deadline
  timers_time_wait : row1.timers.time_wait = row.timers.time_wait
  owes : row1.owes = true
  reports : row1.reports = marked.reports
  retrans : row1.retrans = marked.retrans
  cold_mask : row1.cold_mask = marked.cold_mask
  keep_alive_from : row1.keep_alive_from = rowI.keep_alive_from
  keep_alive_owed : row1.keep_alive_owed = rowI.keep_alive_owed
  timers_ack_cases : row1.timers.ack = seq.FAR ∨ row1.timers.ack = row.timers.ack
  ack_owed_imp : row1.ack_owed = true → row.ack_owed = true ∨ row.timers.ack ≠ seq.FAR
  ack_owed_mono : row.ack_owed = true → row1.ack_owed = true
  timers_persist_cases : row1.timers.persist = seq.FAR ∨ row1.timers.persist = row.timers.persist
  timers_wake_eq : row1.timers.wake.val = min row1.timers.retransmit.val
    (min row1.timers.ack.val (min row1.timers.time_wait.val
      (min row1.timers.persist.val row1.timers.idle.val)))

private theorem waiting_idle_bounds
    {row after : conn.Conn Bf Rn} {now : U64}
    (hft : HasFourTuple row.state) (huna : row.send.una = row.send.max)
    (hkaMs : row.keep_alive_ms = seq.FAR ∨ (1 ≤ row.keep_alive_ms.val ∧ row.keep_alive_ms.val ≤ seq.FAR.val / 4))
    (hutMs : row.user_timeout_ms = seq.FAR ∨ (1 ≤ row.user_timeout_ms.val ∧ row.user_timeout_ms.val ≤ seq.FAR.val / 4))
    (hkaOff : after.keep_alive_ms = seq.FAR → after.keep_alive_owed = .No)
    (hstate : after.state = row.state) (hsend : after.send = row.send)
    (hidleEq : after.idle = row.idle)
    (hkaMsEq : after.keep_alive_ms = row.keep_alive_ms)
    (hutMsEq : after.user_timeout_ms = row.user_timeout_ms)
    (hnow : after.now = now) (hkaFromLe : after.keep_alive_from.val ≤ now.val)
    (hon : row.idle = .On)
    (hkaVal : after.keep_alive_at.val = keepAliveDeadline after)
    (hutVal : after.user_timeout_at.val = userTimeoutDeadline after)
    (hidleVal : after.timers.idle.val = min after.keep_alive_at.val after.user_timeout_at.val) :
    (after.user_timeout_at ≠ seq.FAR → after.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple after.state ∧
      (after.send.una.val < after.send.max.val ∨
        (after.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ after.probes_unanswered.val))) ∧
    (after.timers.idle ≠ seq.FAR → IdleEligibleOrUserTimeoutActive after ∧
      ∃ t_arm, t_arm ≤ after.now.val ∧ t_arm < after.timers.idle.val) ∧
    after.timers.idle.val = min after.keep_alive_at.val after.user_timeout_at.val ∧
    (after.keep_alive_ms = seq.FAR → after.keep_alive_owed = .No) ∧
    (after.idle = .Off → after.keep_alive_at = seq.FAR ∧ after.user_timeout_at = seq.FAR ∧
      after.keep_alive_owed = .No) ∧
    (after.idle = .On → after.keep_alive_at.val = keepAliveDeadline after ∧
      after.user_timeout_at.val = userTimeoutDeadline after) := by
  have hunaAfter : after.send.una = after.send.max := by rw [hsend]; exact huna
  have hnotLt : ¬ after.send.una.val < after.send.max.val := by rw [hunaAfter]; exact Nat.lt_irrefl _
  have hftAfter : HasFourTuple after.state := hstate.symm ▸ hft
  have hite_lt : ∀ {P : Prop} [Decidable P] {a : Nat},
      (if P then seq.FAR.val else a) < seq.FAR.val → ¬ P ∧ a < seq.FAR.val := by
    intro P _ a h
    by_cases hp : P
    · rw [ite_eq_left hp] at h; exact (Nat.lt_irrefl _ h).elim
    · rw [ite_eq_right hp] at h; exact ⟨hp, h⟩
  have hite_lt_else : ∀ {P : Prop} [Decidable P] {a : Nat},
      (if P then a else seq.FAR.val) < seq.FAR.val → P ∧ a < seq.FAR.val := by
    intro P _ a h
    by_cases hp : P
    · rw [ite_eq_left hp] at h; exact ⟨hp, h⟩
    · rw [ite_eq_right hp] at h; exact (Nat.lt_irrefl _ h).elim
  have hutValid : after.user_timeout_at ≠ seq.FAR →
      after.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple after.state ∧
      ¬ (after.send.window = 0#u64 ∧ after.probe_answered = .Yes ∧ after.send.una ≠ after.send.iss) ∧
      after.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ after.probes_unanswered.val := by
    intro hne
    have hlt := (u64_lt_far_iff _).mpr hne
    rw [hutVal] at hlt
    unfold userTimeoutDeadline at hlt
    dsimp only at hlt
    obtain ⟨h1, hlt⟩ := hite_lt hlt
    obtain ⟨h2, hlt⟩ := hite_lt hlt
    rw [ite_eq_right hnotLt] at hlt
    obtain ⟨h3, _⟩ := hite_lt_else hlt
    refine ⟨fun he => h1 (Or.inl he), hftAfter, ?_, h3.1, h3.2⟩
    rintro ⟨hw0, hpa, hns⟩
    exact h2 ⟨hw0, by rw [hpa], by simpa [beq_iff_eq] using hns⟩
  have hkaValid : after.keep_alive_at ≠ seq.FAR →
      after.keep_alive_ms ≠ seq.FAR ∧ after.keep_alive_owed = .No ∧
      (after.state = .Established ∨ after.state = .CloseWait ∨ after.state = .FinWait2) := by
    intro hne
    have hlt := (u64_lt_far_iff _).mpr hne
    rw [hkaVal] at hlt
    unfold keepAliveDeadline at hlt
    dsimp only at hlt
    obtain ⟨h1, _⟩ := hite_lt hlt
    refine ⟨fun h => h1 (Or.inl h), ?_, ?_⟩
    · cases ho : after.keep_alive_owed
      · rfl
      · exact (h1 (Or.inr (Or.inr (Or.inr (by rw [ho]))))).elim
    · cases hs : after.state <;>
        first
        | exact Or.inl rfl
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr rfl)
        | exact (h1 (Or.inr (Or.inl (by rw [hs])))).elim
  refine ⟨fun hne => by obtain ⟨h1, h2, _, h4, h5⟩ := hutValid hne; exact ⟨h1, h2, Or.inr ⟨h4, h5⟩⟩,
    fun hne => ?_, hidleVal, hkaOff,
    (fun hoff => by rw [hidleEq, hon] at hoff; cases hoff),
    fun _ => ⟨hkaVal, hutVal⟩⟩
  have hidleLt := (u64_lt_far_iff _).mpr hne
  rw [hidleVal] at hidleLt
  have hkaPos : after.keep_alive_at ≠ seq.FAR → after.keep_alive_from.val < after.keep_alive_at.val := by
    intro hkaNe
    obtain ⟨hkaMsNe, _, _⟩ := hkaValid hkaNe
    have hkaLt := (u64_lt_far_iff _).mpr hkaNe
    have hkaGe1 : 1 ≤ after.keep_alive_ms.val := by
      rw [hkaMsEq] at hkaMsNe ⊢
      rcases hkaMs with h | h
      · exact (hkaMsNe h).elim
      · exact h.1
    rw [hkaVal] at hkaLt ⊢
    unfold keepAliveDeadline at hkaLt ⊢
    dsimp only at hkaLt ⊢
    obtain ⟨h1, hkaLt⟩ := hite_lt hkaLt
    rw [ite_eq_right h1]
    by_cases hp : 0 < after.probes_unanswered.val
    · rw [ite_eq_left hp] at hkaLt ⊢; omega
    · rw [ite_eq_right hp] at hkaLt ⊢; omega
  have hutPos : after.user_timeout_at ≠ seq.FAR → after.last_heard.val < after.user_timeout_at.val := by
    intro hutNe
    obtain ⟨hutMsNe, _, _, _, _⟩ := hutValid hutNe
    have hutLt := (u64_lt_far_iff _).mpr hutNe
    have hutGe1 : 1 ≤ after.user_timeout_ms.val := by
      rw [hutMsEq] at hutMsNe ⊢
      rcases hutMs with h | h
      · exact (hutMsNe h).elim
      · exact h.1
    rw [hutVal] at hutLt ⊢
    unfold userTimeoutDeadline at hutLt ⊢
    dsimp only at hutLt ⊢
    obtain ⟨h1, hutLt⟩ := hite_lt hutLt
    obtain ⟨h2, hutLt⟩ := hite_lt hutLt
    rw [ite_eq_right hnotLt] at hutLt
    obtain ⟨h3, hutLt⟩ := hite_lt_else hutLt
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hnotLt, ite_eq_left h3]
    omega
  constructor
  · refine ⟨by rw [hidleEq]; exact hon, ?_⟩
    by_cases hkaNe : after.keep_alive_at ≠ seq.FAR
    · obtain ⟨h1, h2, h3⟩ := hkaValid hkaNe
      exact Or.inl ⟨hkaNe, h1, h2, h3, hunaAfter.symm⟩
    · have hkaEq : after.keep_alive_at = seq.FAR := Classical.not_not.mp hkaNe
      have hutNe : after.user_timeout_at ≠ seq.FAR := fun h => by
        rw [hkaEq, h] at hidleLt; simp at hidleLt
      obtain ⟨h1, h2, h3, h4, h5⟩ := hutValid hutNe
      exact Or.inr ⟨hutNe, h1, h2, h3, Or.inr ⟨h4, h5⟩⟩
  · refine ⟨min after.keep_alive_from.val after.last_heard.val,
      by rw [hnow]; exact le_trans (Nat.min_le_left _ _) hkaFromLe, ?_⟩
    rw [hidleVal]
    refine lt_min ?_ ?_
    · by_cases hkaNe : after.keep_alive_at ≠ seq.FAR
      · exact lt_of_le_of_lt (Nat.min_le_left _ _) (hkaPos hkaNe)
      · have hkaEq : after.keep_alive_at = seq.FAR := Classical.not_not.mp hkaNe
        have hutNe : after.user_timeout_at ≠ seq.FAR := fun h => by
          rw [hkaEq, h] at hidleLt; simp at hidleLt
        have := hutPos hutNe
        have := (u64_lt_far_iff _).mpr hutNe
        rw [hkaEq]; omega
    · by_cases hutNe : after.user_timeout_at ≠ seq.FAR
      · exact lt_of_le_of_lt (Nat.min_le_right _ _) (hutPos hutNe)
      · have hutEq : after.user_timeout_at = seq.FAR := Classical.not_not.mp hutNe
        have hkaNe : after.keep_alive_at ≠ seq.FAR := fun h => by
          rw [h, hutEq] at hidleLt; simp at hidleLt
        have := hkaPos hkaNe
        have := (u64_lt_far_iff _).mpr hkaNe
        rw [hutEq]; omega

private theorem rowPendingReports_r1_mem {B E : Type} (row : conn.Conn B E) (r0 : Report) :
    r0 ∈ rowPendingReports { row with reports := TcpLayerTopTimersTickReturnRows.r1Reports row } ↔
      r0 ∈ rowPendingReports row ∨
        ((!row.retrans.r1_advised &&
          (match row.settings.reports with | .On => true | .Off => false)) = true ∧
          r0 = .excessiveRetransmission) := by
  unfold rowPendingReports TcpLayerTopTimersTickReturnRows.r1Reports
  cases row.retrans.r1_advised <;> cases row.settings.reports <;>
    cases row.reports.r1 <;> cases row.reports.close <;>
    simp <;> tauto

set_option linter.unusedSimpArgs false in
private theorem waiting_rowMatchesInc
    {l : List (CallsEv Msg)} {nm : Nat} {p : TcpProtoSpec.Lookup.Pair Address} {netInc : Network}
    {row rowI row1 marked : conn.Conn Bf Rn} {inc : Inc Msg} {now : U64}
    {rtt' : fictionet_core.rtt.Tcp} {deadline : U64}
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc)
    (hbounds : HasFourTuple row.state → RowBounds row)
    (hcongClean : HasFourTuple row.state → established inc.agreed inc.proto = true →
      dupAcks inc.agreed (entries inc.log) = 0 ∧
      inRecovery inc.agreed (entries inc.log) = false ∧
      (lossEpisode inc.agreed (entries inc.log)).1 = none)
    (hft : HasFourTuple row.state) (hopen : IsOpenDataState row.state)
    (hiss : row.send.iss.val ≤ row.send.una.val)
    (huna : row.send.una = row.send.max)
    (hlim : row.send.max.val < seq.LIMIT.val)
    (hdef : row.retrans.first_handoff = .Deferred)
    (hle : row.now.val ≤ now.val) (hpair : p = inc.pair)
    (hrec : RowRecovery row inc) (horig : DeferredOriginFacts row inc)
    (htr0 : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key netInc 0 tcpEndpointConfig
      inc.agreed (entries inc.log) inc.start.isReopened)
    (hno' : NoPendingEndpointObligations tcpEndpointConfig
      (Inc.appendOwn inc ((waitingBackoffEntries row now).map Ev.entry)).agreed
      (entries (Inc.appendOwn inc ((waitingBackoffEntries row now).map Ev.entry)).log)
      (Inc.appendOwn inc ((waitingBackoffEntries row now).map Ev.entry)).start.isReopened)
    (hproto' : (Inc.appendOwn inc ((waitingBackoffEntries row now).map Ev.entry)).proto = inc.proto)
    (hwf : WaitingRowFields row rowI row1 marked rtt' deadline now)
    (hrtoVal : rtt'.rto.val = min 60000 (2 * row.rtt.rto.val))
    (hssVal : rtt'.short_syn_timeout = (row.rtt.short_syn_timeout || decide (row.send.una = row.send.iss)))
    (hkeepFromLe : row.keep_alive_from.val ≤ row1.keep_alive_from.val) :
    RowMatchesInc (bufLaw laws) (runsLaw laws)
      (l ++ (waitingBackoffEntries row now).map (closeEv nm p)) nm row1
      (Inc.appendOwn inc ((waitingBackoffEntries row now).map Ev.entry)) := by
  have hntw : row.state ≠ .TimeWait := isOpenDataState_ne_timeWait hopen
  let na : Bool := @decide (RtoR1Due row now) (Classical.propDecidable _)
  let rep : Bool := na && !row.retrans.r1_advised &&
    (match row.settings.reports with | .On => true | .Off => false)
  let entriesB : List (Entry Msg) := waitingBackoffEntries row now
  have hwb_def : waitingBackoffEntries row now = rtoBackoffEntries now.val none false na rep := rfl
  have hwb : entriesB = rtoBackoffEntries now.val none false na rep := rfl
  let inc' : Inc Msg := Inc.appendOwn inc (entriesB.map Ev.entry)
  have hstarted : phase inc.agreed inc.proto ≠ .start := by
    rw [hm.phase_eq]; unfold rowPhase
    rcases open_cases hopen with hs | hs | hs | hs <;> simp [hs]
  have hkept : ∀ o ∈ backoffKept,
      o.Kept nm l inc (l ++ entriesB.map (closeEv nm inc.pair)) (entriesB.map Ev.entry) := by
    rw [hwb]
    exact backoff_log_kept nm l inc now.val none false na rep hstarted (by
      simpa only [appendOwn_agreed, appendOwn_start, appendOwn_entries, entries_map_entry,
        hwb_def] using hno')
  let waitingChangedParts : List Part :=
    [.keepAliveFrom, .keepAliveOwed, .ecnState, .retransState, .timersRetransmit, .rtt, .ackOwed, .timersAck]
  have hpartsSame : ∀ part, part ∉ waitingChangedParts → part.Same row row1 := by
    intro part hnot
    cases part <;>
      first
      | exact False.elim (hnot (by decide))
      | { simp only [Part.Same, TcpLayerUser.connSynTimestampOffer, conn.Conn.offer_timestamps,
          hwf.state, hwf.send, hwf.rtt_config, hwf.settings, hwf.reopen, hwf.opened,
          hwf.probe_answered, hwf.idle, hwf.keep_alive_ms, hwf.user_timeout_ms,
          hwf.generation, hwf.ends, hwf.bound, hwf.reset, hwf.congestion, hwf.cc, hwf.agreed,
          hwf.send_cold, hwf.recv, hwf.recv_cold, hwf.send_buffer, hwf.recv_buffer,
          hwf.early, hwf.sacked, hwf.karn, hwf.resend, hwf.ecn, hwf.probes_unanswered, hwf.last_heard,
          hwf.outstanding_since, hwf.tw_at_far, hwf.ack_delay_ms, hwf.challenge,
          hwf.tx_base_sum, hwf.tx_max_len, hwf.tos, hwf.hop_limit, hwf.nagle,
          hwf.has_rx_ack_window, hwf.last_rx_ack_window, hwf.ts_recent, hwf.last_ack_sent,
          hwf.timers_time_wait, hwf.now, hle, and_self] }
  rw [hpair]
  refine rowMatchesInc_frame hm hbounds waitingChangedParts hpartsSame backoffKept hkept ?_
  frame_rest
  case listen_sync => exact listen_sync_backoff hft hwf.state
  case tw_una_max =>
    intro htw'; rw [hwf.state] at htw'; exact (hntw htw').elim
  case last_send_rto =>
    intro four _ y _ _ hout _
    have heo0 : earliestOutstanding inc.agreed inc.proto = none :=
      TcpLayerTopTimersTickEcnRfc.earliestOutstanding_none hm (hwf.state ▸ four) hiss huna
    change outstanding (sndState inc.agreed inc'.proto) y = true at hout
    have hno : outstanding (sndState inc.agreed inc.proto) y = false := by
      cases ho : outstanding (sndState inc.agreed inc.proto) y with
      | false => rfl
      | true =>
        unfold outstanding at ho
        rw [Bool.and_eq_true] at ho
        by_cases heq : (sndState inc.agreed inc.proto).una = (sndState inc.agreed inc.proto).nxt
        · have h2 := ho.2; rw [heq, UInt32.sub_self] at h2; simp [TcpLayerAcceptable.inRange32_eq] at h2
        · simp [earliestOutstanding, ho.1, heq] at heo0
    rw [hproto', hno] at hout
    cases hout
  case cong_sync =>
    simp only [Fld.holds, appendOwn_agreed, appendOwn_entries, entries_map_entry,
      hwf.state, hwf.send, hwf.congestion, hwf.cc, hwf.send_cold, hwf.resend,
      hwf.agreed, hwf.ends, hwf.has_rx_ack_window, hwf.last_rx_ack_window]
    intro four hest
    have hest0 : established inc.agreed inc.proto = true := by
      change established inc.agreed inc'.proto = true at hest; rwa [hproto'] at hest
    obtain ⟨hdup0, hir0, hle0⟩ := hcongClean four hest0
    have prev := hm.cong_sync four hest0
    unfold rowCongestionHistory rowPreviousLoss rowAvoidanceHistory at prev ⊢
    simp only [appendOwn_agreed, appendOwn_entries, entries_map_entry, hwf.send, hwf.send_cold]
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, _, _⟩ := prev
    have heo0 : earliestOutstanding inc.agreed inc.proto = none :=
      TcpLayerTopTimersTickEcnRfc.earliestOutstanding_none hm four hiss huna
    have hdup' : dupAcks inc.agreed (entries inc.log ++ entriesB) = 0 := by
      rw [hwb]; exact dupAcks_backoff inc.agreed (entries inc.log) now.val none false na rep
    have hir' : inRecovery inc.agreed (entries inc.log ++ entriesB) = false := by
      rw [hwb]; exact inRecovery_backoff inc.agreed (entries inc.log) now.val none false na rep
    have hloss' : lossEpisode inc.agreed (entries inc.log ++ entriesB) =
        lossEpisode inc.agreed (entries inc.log) := by
      rw [hwb, lossEpisode_backoff inc.agreed (entries inc.log) now.val none false na rep]
      cases hp : lossEpisode inc.agreed (entries inc.log) with
      | mk fst snd => rw [hp] at hle0; dsimp only at hle0; subst hle0; simp [prevAfterTimeout, hp]
    have hrtorec' : rtoRecoveryPoint inc.agreed (entries inc.log ++ entriesB) =
        rtoRecoveryPoint inc.agreed (entries inc.log) := by
      rw [hwb, rtoRecoveryPoint_backoff inc.agreed (entries inc.log) now.val none false na rep]
      change (if (earliestOutstanding inc.agreed inc.proto).isSome then _ else _) = _
      rw [heo0]; rfl
    have hcongNow' : congestionNow (entries inc.log ++ entriesB) = congestionNow (entries inc.log) := by
      rw [hwb]; exact congestionNow_backoff (entries inc.log) now.val none false na rep
    refine ⟨(by rw [hcongNow']; exact c1), c2, c3,
      (by rw [hdup', ← hdup0]; exact c4), (by rw [hdup', ← hdup0]; exact c5),
      (by rw [hir', hloss', ← hir0]; exact c6), (by rw [hir', hloss', ← hir0]; exact c7),
      (fun ep hep => by rw [hloss', hle0] at hep; cases hep),
      (by rw [hrtorec']; exact c9),
      (by change row.has_rx_ack_window = true ↔ ((rxs inc'.proto).filter _).isEmpty = false; rw [hproto']; exact c10),
      (by intro r hr; change ((rxs inc'.proto).filter _).getLast? = some r at hr; rw [hproto'] at hr; exact c11 r hr),
      (by rw [hloss']; exact c12),
      (fun _ _ _ _ _ _ y hy1 hy2 _ => by rw [huna] at hy1; omega),
      rowRepairHistory_after_timer (entries inc.log)
        (backoffRest now.val none false na rep) now.val
        (by rw [appendOwn_entries, entries_map_entry, hwb_def];
            exact congrArg _ (rtoBackoffEntries_eq now.val none false na rep))
        (fun e he x m h => by
          subst h
          rcases restKind_of_mem he with ⟨_, h⟩ | h | h | h <;> cases h)⟩
  case ecn_sync =>
    simp only [Fld.holds, appendOwn_agreed, appendOwn_entries, entries_map_entry,
      hwf.state, hwf.agreed, hwf.ecn, hwf.send]
    intro four
    obtain ⟨e1, e2, e3, e4, e5, e6, _, _, _, _, _⟩ := hm.ecn_sync four
    have markerBound := TcpLayerTier1.waitingFirstReducedUntil_le_ceiling
      row.send (decide (row.send.una = row.send.iss))
    have hprotoEq : inc'.proto = inc.proto := hproto'
    rw [hprotoEq]
    refine ⟨e1, e2, e3, e4, e5, e6,
      fun _ => by rw [hwb_def]; exact reducedThisWindow_backoff inc.agreed (entries inc.log) now.val none false na rep,
      ?_, by
        rw [hwb_def]
        exact reductionWindow_at_sent
          ((lastReductionOffset_backoff _ _ _ _ _ _ _).trans
            (congrArg some (sentNew_backoff _ _ _ _ _ _ _).symm)) markerBound
          (TcpLayerTopTimersTickDeferredReceipt.waitingBackoff_marker_covers row hiss (by rw [huna]) hlim)⟩
    intro _ i x m hi _ _ _ _ _ _ _ hnoTe
    have hilt : i < (entries inc.log).length := by
      by_contra hge
      have hmem' : Entry.received x m ∈ entriesB := by
        have := List.getElem?_append_right (Nat.not_lt.mp hge) (l₁ := entries inc.log) (l₂ := entriesB)
        rw [this] at hi; exact List.mem_of_getElem? hi
      rw [hwb] at hmem'
      rcases mem_backoff hmem' with h0 | ⟨_, h0⟩ | h0 | h0 | h0 <;> cases h0
    have hne := hnoTe (entries inc.log).length hilt
      (by rw [List.length_append, hwb_def, rtoBackoffEntries_eq]; simp)
      (.timerExpired now.val)
      (by rw [List.getElem?_append_right (le_refl _), Nat.sub_self, hwb_def, rtoBackoffEntries_eq]; rfl)
    simp [Entry.ecnHoldExpiry?] at hne
  case cubic_sync =>
    have noOutstanding : earliestOutstanding inc.agreed inc.proto = none :=
      TcpLayerTopTimersTickEcnRfc.earliestOutstanding_none hm hft hiss huna
    have bounds := TcpLayerTopTimersTickRtoRmiLog.cubicCaBounds_quiet_backoff
      inc.agreed (entries inc.log) now.val na rep (by
        change ((earliestOutstanding inc.agreed inc.proto).isSome && _) = false
        rw [noOutstanding]
        rfl)
    intro four live active
    rw [hproto']
    simp only [appendOwn_agreed, appendOwn_entries, entries_map_entry, hwb_def, bounds,
      hwf.settings, hwf.congestion, hwf.send, hwf.cc] at active ⊢
    exact hm.cubic_sync (hwf.state ▸ four) (hwf.state ▸ live) active
  case owed_sync =>
    simp only [Fld.holds, hwf.state, hwf.send, hwf.recv]
    intro four r0 hr0
    have hprotoEq : inc'.proto = inc.proto := hproto'
    rw [hprotoEq] at hr0
    rcases hm.owed_sync four r0 hr0 with ⟨n, rfl, ha, hle'⟩ | ⟨rfl, ha⟩ | ⟨rfl, hnx⟩
    · exact Or.inl ⟨n, rfl, hwf.ack_owed_mono ha, hle'⟩
    · exact Or.inr (Or.inl ⟨rfl, hwf.ack_owed_mono ha⟩)
    · exact Or.inr (Or.inr ⟨rfl, hnx⟩)
  case alive_sync =>
    simp only [Fld.holds, hwf.state, hwf.send, hwf.probe_answered, hwf.idle,
      hwf.probes_unanswered, hwf.last_heard]
    intro four
    have hprotoEq : inc'.proto = inc.proto := hproto'
    rw [hprotoEq]
    obtain ⟨c1, c2, c3⟩ := hm.alive_sync four
    refine ⟨c1, fun hon => ?_, c3⟩
    obtain ⟨d1, d2, d3⟩ := c2 hon
    exact ⟨d1, fun x hx => (d2 x hx).trans hkeepFromLe, fun t0 ht0 => (d3 t0 ht0).trans hkeepFromLe⟩
  case ack_allowance_sync =>
    simp only [Fld.holds, hwf.state, hwf.agreed, hwf.recv, hwf.recv_cold, hwf.recv_buffer]
    intro four hns
    have hprotoEq : inc'.proto = inc.proto := hproto'
    rw [hprotoEq]
    obtain ⟨a1, a2, a3⟩ := hm.ack_allowance_sync four hns
    refine ⟨a1, a2, fun ha => ?_⟩
    rcases hwf.ack_owed_imp ha with ho | hf
    · exact a3 ho
    · exact Or.inl (le_trans (hm.ack_timer_unacked four hns hf) a1)
  case ack_timer_unacked =>
    exact ack_timer_unacked_backoff hm hwf.state
      (show row1.recv.unacknowledged = row.recv.unacknowledged by rw [hwf.recv])
      hwf.timers_ack_cases
  case tw_retransmit_clear =>
    intro htw'; rw [hwf.state] at htw'; exact (hntw htw').elim
  case retrans_sync =>
    intro _ hlt; rw [hwf.send, huna] at hlt; exact (Nat.lt_irrefl _ hlt).elim
  case rto_sync =>
    rw [hwb_def]
    exact deferred_rto_sync_backoff hm hwf.state hiss huna hdef hrec horig htr0
      (by rw [hwf.rtt, hrtoVal]) (by rw [hwf.rtt, hssVal]) na rep
  case retrans_timer_ge_lastSend =>
    intro _ _ hlt; rw [hwf.send, huna] at hlt; exact (Nat.lt_irrefl _ hlt).elim
  case karn_sync =>
    simp only [Fld.holds, appendOwn_agreed, appendOwn_entries, entries_map_entry,
      hwf.state, hwf.send, hwf.agreed, hwf.karn]
    intro four
    obtain ⟨k1, _⟩ := hm.karn_sync four
    refine ⟨(fun ha => by obtain ⟨a1, a2, _⟩ := k1 ha; rw [huna] at a1; omega),
      (fun _ _ _ _ _ _ _ _ _ _ hy1 hy2 _ => by rw [huna] at hy1; omega)⟩

/-- `RowRecords` across a waiting deferred RTO backoff on an open data row. -/
private theorem rowRecords_open_deferred_backoff
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {row rowI row1 marked : conn.Conn Bf Rn} {inc : Inc Msg} {now : U64}
    {rtt' : fictionet_core.rtt.Tcp} {deadline : U64}
    (hS : SlotInv laws config key cs l now
      (row.reports.pending || s.reports_owed) (row.retrans.negative_advice_owed || s.advice_owed) at_ row)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (old : RowRecords (runsLaw laws) row inc)
    (hopen : IsOpenDataState row.state) (huna : row.send.una = row.send.max)
    (hdef : row.retrans.first_handoff = .Deferred)
    (hle : row.now.val ≤ now.val) (hwf : WaitingRowFields row rowI row1 marked rtt' deadline now)
    (hfh1 : row1.retrans.first_handoff = .Deferred)
    (hus1 : row1.retrans.una_since = row.retrans.una_since)
    (hr1Count : row1.retrans.retransmissions.val =
      min (retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired now.val])
        (UInt32.ofNat row.send.una.val)) U8.max)
    (hestimate : (RttProofs.tcp row1.rtt).estimate = (RttProofs.tcp row.rtt).estimate)
    (hmss12 : row1.congestion.mss = row.congestion.mss)
    (hprobe_seen1 : row1.retrans.probe_seen = row.retrans.probe_seen)
    (hlast_send1 : row1.incarnation.last_send = row.incarnation.last_send)
    (hprobe_since1 : row1.retrans.probe_since = row.retrans.probe_since)
    (_hisn1 : row1.isn = row.isn) (armed : row.timers.retransmit ≠ seq.FAR) :
    let entriesB := waitingBackoffEntries row now
    let inc' := Inc.appendOwn inc (entriesB.map Ev.entry)
    RowRecords (runsLaw laws) row1 inc' := by
  dsimp only
  let na : Bool := @decide (RtoR1Due row now) (Classical.propDecidable _)
  let rep : Bool := na && !row.retrans.r1_advised &&
    (match row.settings.reports with | .On => true | .Off => false)
  let entriesB : List (Entry Msg) := waitingBackoffEntries row now
  have hwb : entriesB = rtoBackoffEntries now.val none false na rep := rfl
  let inc' := Inc.appendOwn inc (entriesB.map Ev.entry)
  have hft : HasFourTuple row.state := open_four hopen
  have hiss : row.send.iss.val ≤ row.send.una.val :=
    (hS.slot_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft).2.1
  have heo : earliestOutstanding inc.agreed inc.proto = none :=
    TcpLayerTopTimersTickEcnRfc.earliestOutstanding_none hm hft hiss huna
  have hentries : entries inc'.log = entries inc.log ++ entriesB := by
    rw [appendOwn_entries, entries_map_entry]
  have hagreed : inc'.agreed = inc.agreed := appendOwn_agreed _ _
  have hproto : inc'.proto = inc.proto := by
    change proj (entries inc'.log) = _
    rw [hentries, hwb, proj_backoff]
    rfl
  let esRest : List (Entry Msg) := backoffRest now.val none false na rep
  have hlog_cons : entries inc'.log = entries inc.log ++ .timerExpired now.val :: esRest := by
    rw [hentries, hwb]; exact congrArg (entries inc.log ++ ·) (rtoBackoffEntries_eq _ _ _ _ _)
  have hlog_app : entries inc'.log = (entries inc.log ++ [.timerExpired now.val]) ++ esRest := by
    rw [hlog_cons]; simp
  have hquiet : ∀ e ∈ esRest, TcpLayerTopRowRecovery.Quiet e :=
    fun _ he => quiet_of_restKind (restKind_of_mem he)
  have hst1 : row1.state = row.state := hwf.state
  have hopen1 : IsOpenDataState row1.state := hst1 ▸ hopen
  have hnotSs1 : row1.state ≠ .SynSent := isOpenDataState_ne_synSent hopen1
  have hnotSr1 : row1.state ≠ .SynReceived := isOpenDataState_ne_synReceived hopen1
  have hiss1 : row1.send.iss = row.send.iss := congrArg (·.iss) hwf.send
  have huna1 : row1.send.una = row.send.una := congrArg (·.una) hwf.send
  have hmax1 : row1.send.max = row.send.max := congrArg (·.max) hwf.send
  have hnow_le : row.now.val ≤ row1.now.val := by rw [hwf.now]; exact hle
  have hRec1 : RowRecovery row1 inc' :=
    { newreno_sync := fun _ hsyn => by
        rw [hagreed, hlog_app,
          append_quiet_of_snoc _ (newRenoRecoveryEnd_snoc_quiet inc.agreed) _ _ hquiet,
          newRenoRecoveryEnd_snoc_timer]
        have heo' : earliestOutstanding inc.agreed (proj (entries inc.log)) = none := heo
        rw [heo']; simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        rw [huna1, hmax1, congrArg (·.recover) hwf.congestion]
        exact old.1.newreno_sync hft (by rw [← hiss1, ← hmax1]; exact hsyn)
      limited_sync := fun _ _ _ _ => by
        rw [hagreed, hlog_app,
          append_quiet_of_snoc _ (limitedSent_snoc_quiet inc.agreed) _ _ hquiet,
          limitedSent_snoc_timer]
        exact Nat.zero_le _
      retrans_origin_sync := fun _ hfl => by
        rw [huna1, hmax1, huna] at hfl; exact absurd hfl (Nat.lt_irrefl _)
      rto_sync := fun _ hsyn rp hrp => by
        rw [hagreed, hlog_app,
          append_quiet_of_snoc _ (rtoRecoveryPoint_snoc_quiet inc.agreed) _ _ hquiet,
          rtoRecoveryPoint_snoc_timer] at hrp
        have heo' : earliestOutstanding inc.agreed (proj (entries inc.log)) = none := heo
        rw [heo'] at hrp; simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hrp
        rw [huna1, hmax1, congrArg (·.recover) hwf.congestion]
        exact old.1.rto_sync hft (by rw [← hiss1, ← hmax1]; exact hsyn) rp hrp
      handoff_sync := fun _ _ => by
        obtain ⟨o, ho, hseq, htime, hpos, _⟩ := (old.1.handoff_sync hft huna).1 hdef
        have hpos1 : earliestRtoPosition inc.agreed (entries inc.log ++ [.timerExpired now.val]) =
            some (UInt32.ofNat row.send.una.val) := by
          rw [earliestRtoPosition_snoc_timer, hpos]
        obtain ⟨p1, _, p3⟩ := rto_append_quiet inc.agreed _ esRest hquiet _ hpos1
        have hdef1 : deferredRtoOrigin inc'.agreed (entries inc'.log) = some o := by
          rw [hagreed, hlog_app, append_quiet_of_snoc _ (deferredRtoOrigin_snoc_quiet inc.agreed) _ _ hquiet,
            deferredRtoOrigin_snoc_timer, ho]
        rw [hfh1]
        refine ⟨fun _ => ⟨o, hdef1, by rw [huna1]; exact hseq, by rw [hus1]; exact htime, ?_, ?_⟩,
          fun h => by cases h⟩
        · rw [hagreed, hlog_app, huna1, p1]
        · rw [hagreed, hlog_app, huna1, p3]; exact hr1Count
      syn_resent_timeout := fun hss => absurd hss hnotSs1
      karn_before := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hle1 hlt1 _ => by
        rw [hwf.send, huna] at hle1; rw [hwf.send] at hlt1; omega
      rto_est_sync := fun _ => by
        rw [hagreed, hentries, hwb, rtoAfter_backoff, rtoAfter_estimate_snoc_timer, hestimate]
        exact old.1.rto_est_sync hft
      last_send_sync := lastSendLe_of_same old.1.last_send_sync (fun _ => hft) hlast_send1 (by
        unfold lastTextSendAt
        simp only [show proj (entries inc'.log) = inc.proto from hproto]
        rfl)
      karn_after := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hle1 hlt1 _ => by
        rw [hwf.send, huna] at hle1; rw [hwf.send] at hlt1; omega
      deferred_origin := fun _ =>
        { unheld_deferred := fun _ _ _ _ _ _ => hfh1
          flight_no_handoff := fun hfl => by
            rw [huna1, hmax1, huna] at hfl; exact absurd hfl (Nat.lt_irrefl _)
          non_live_no_handoff := fun hnl => by
            rw [hst1] at hnl
            exact absurd ((old.1.deferred_origin hft).non_live_no_handoff hnl) (by rw [hdef]; nofun)
          fin_acked_no_handoff := fun hfw => by
            rw [hst1] at hfw
            exact absurd ((old.1.deferred_origin hft).fin_acked_no_handoff hfw) (by rw [hdef]; nofun)
          syn_prefix_sync := by
            rw [hagreed, hlog_app]
            exact syn_prefix_sync_append_quiet inc.agreed _ _ hquiet
              (syn_prefix_sync_snoc_timer inc.agreed _ now.val (old.1.deferred_origin hft).syn_prefix_sync)
          idle_probe_sync := fun _ _ _ o ho => by
            rw [hagreed, hlog_app,
              append_quiet_of_snoc _ (deferredRtoOrigin_snoc_quiet inc.agreed) _ _ hquiet,
              deferredRtoOrigin_snoc_timer] at ho
            refine Or.inl ?_
            rw [hwf.send, hprobe_since1]
            exact (old.1.deferred_origin hft).probe hft huna hdef armed o ho }
      una_since_far := old.1.una_since_far.of_armed hft (Or.inr hdef) armed hus1
      flight_cover := flightCover_of_idle (Nat.le_of_eq (by rw [hwf.send, huna]))
      resent_sync := old.1.resent_sync.timer_idle (fun _ => hft) hiss1 huna1 hmax1
        (by rw [hwf.send_cold]) (by rw [hwf.congestion]) (Nat.le_of_eq (by rw [huna])) heo hagreed
        hlog_cons hquiet }
  have hfinAck : FinAckOwed row1 := by
    intro _ _ fin1 neFar1
    rcases hwf.timers_ack_cases with hfar | hsame
    · exact absurd hfar neFar1
    · exact hwf.ack_owed_mono (old.2.1.fin_ack_owed hft (isOpenDataState_ne_timeWait hopen)
        (by rw [hwf.recv] at fin1; exact fin1) (hsame ▸ neFar1))
  have hag_ecn : row1.agreed.ecn = row.agreed.ecn := congrArg (·.ecn) hwf.agreed
  have hag_stamps : row1.agreed.stamps = row.agreed.stamps := congrArg (·.stamps) hwf.agreed
  have hece1 : row1.ecn.ece_owed = row.ecn.ece_owed := by rw [hwf.ecn]
  have hReads1 : RowReads row1 inc' :=
    { ka_off_probes := kaOffProbes_of_same old.2.1.ka_off_probes hst1
        hwf.keep_alive_ms hwf.probes_unanswered
      tw_probes_zero := twProbesZero_of_same old.2.1.tw_probes_zero hst1 hwf.probes_unanswered
      ecn_off_quiet := ecnOffQuiet_of_same old.2.1.ecn_off_quiet hst1 hag_ecn hece1
      ecn_may_mark := ecnMayMark_of_mono old.2.1.ecn_may_mark hst1 hag_ecn
        (ecnMayMarkReady_of_same hst1 hiss1 hmax1) (fun hm => by rw [hproto]; exact hm)
      tw_no_handoff := twNoHandoff_of_same old.2.1.tw_no_handoff hst1
        (by rw [hfh1, hdef])
      challenge_sync := by
        rw [hagreed, hentries]
        exact challengeSync_of_append old.2.1.challenge_sync hst1 hnow_le hwf.challenge
      syn_sent := fun hss => absurd hss hnotSs1
      probe_sync := probeSync_of_same old.2.1.probe_sync hst1 hprobe_seen1
        hwf.probe_answered (by rw [hagreed, hproto])
      crossing_taken := crossingTaken_of_not_synRecv hnotSr1
      crossing_awaited := crossingAwaited_of_not_synRecv hnotSr1
      unsent_wnd := (unsent_of_not (Or.inl hnotSr1)).1
      unsent_crossing := (unsent_of_not (Or.inl hnotSr1)).2
      awaited_syns := awaitedSyns_of_not_synRecv hnotSr1
      awaited_fresh := awaitedFresh_of_not_synRecv hnotSr1
      synrecv_max := synRecvMaxLe_of_not_synRecv hnotSr1
      awaited_open := awaitedOpen_of_not_synRecv hnotSr1
      awaited_quiet := awaitedQuiet_of_not_synRecv hnotSr1
      syn_unseen := synUnseen_of_same old.2.1.syn_unseen hst1 hiss1 huna1 hprobe_seen1
      synack_head := synackHead_of_log old.2.1.synack_head hst1 hagreed hproto
      shift_off := shiftOff_of_agreed old.2.1.shift_off hst1 hwf.agreed
      recv_fin_state := recvFinState_of_same old.2.1.recv_fin_state hst1 (by rw [hwf.recv])
      fin_past_iss := finPastIss_of_send old.2.1.fin_past_iss (fun f => hst1 ▸ f) hwf.send
      closing_no_text := closingNoText_of_openData hopen1
      reopened_settled := reopenedSettled_of_not_synRecv hnotSr1
      fin_ack_owed := hfinAck
      synack_ack := synAckAck_of_step old.2.1.synack_ack hst1
        (fun h => by rw [hagreed, hproto] at h; exact h) hmax1 hiss1 hwf.ack_owed_mono huna1
      seat_reads := seatReads_of_state ⟨hnotSs1, hnotSr1⟩
      syn_recv_fresh := synRecvFresh_of_not_synRecv hnotSr1
      syn_recv_lost := synRecvLost_of_not_synRecv hnotSr1
      fast_una_le := fastUnaLe_of_same old.2.1.fast_una_le hst1 hwf.congestion huna1
      fw1_syn_cong := fw1SynCong_of_kept old.2.1.fw1_syn_cong hst1 hwf.congestion
        (congrArg (·.send_mss) hwf.agreed) (by rw [hwf.send_cold]) huna1 hiss1
        (congrArg (·.next) hwf.send) (by rw [hproto]) (by rw [hproto])
      rto_armed := TcpLayerTopRowReads.rtoArmed_of_una_eq_max (by rw [huna1, hmax1]; exact huna) }
  have hPath1 : RowPathCong row1 inc' :=
    old.2.2.1.of_append (RowPathCong.same_state hst1)
      (congrArg (·.network) hwf.ends)
      (by rw [hwf.send_cold]) hmss12 hag_stamps hentries
      (fun e he _ _ => by
        rw [hwb] at he
        rcases mem_backoff he with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;>
          exact ⟨(by intro h; cases h), (by intro h; cases h)⟩)
  have hSack1 : RowSackCong (runsLaw laws) row1 inc' :=
    rowSackCong_of_una_eq_max hS.slot_wf.2.2.2.2.2.2.1 huna (by rw [hwf.sacked])
      (fun _ => by
        rw [hagreed, hentries, hwb]
        exact TcpLayerTopTimersTickRtoRmiLog.sackedBlocks_rtoBackoff _ _ _ _ _ _ _)
  exact ⟨hRec1, hReads1, hPath1, hSack1⟩

/-- Unified waiting deferred RTO backoff (`unheld` or `heldExpiry` with `¬ RtoR2Hit`)
on an open data row, preserving `TcpTopInvPlus`. -/
private theorem deferred_backoff_step_plus
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row rowI ready rowRto row1 : conn.Conn Bf Rn}
    {after : Tcp M Bf Rn Rw Ow} {ack : Bool} {ackAt persist wake : U64} {closed : Bool}
    {inc : Inc Msg} {back : Option (conn.Conn Bf Rn) → Rw}
    (hRel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRowsPlus : RowsInvPlus mem laws config key s cs l)
    (oldNotBefore : NotBeforeInv mem laws s cs l) (oldDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (hopen : IsOpenDataState row.state)
    (huna : row.send.una = row.send.max)
    (hdef : row.retrans.first_handoff = .Deferred)
    (hlast : (cs (slotRecordId at_ row)).getLast? = some inc)
    (hnoR2 : ¬ RtoR2Hit row s.clock)
    (hdue : row.timers.wake.val ≤ s.clock.val ∧ row.timers.wake.val < seq.FAR.val)
    (hret : row.timers.retransmit.val ≤ s.clock.val)
    (hdispatch : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.clock row1)
    (hready : DeferredReady row rowI ready s.clock)
    (hecnReady : ready.ecn = { row.ecn with timer_hold := false })
    (hrtoRun : output.Conn.retransmit_timeout mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst ready s.clock = ok rowRto)
    (hack : if rowRto.timers.ack.val ≤ s.clock.val ∧ rowRto.timers.ack.val < seq.FAR.val
      then ack = true ∧ ackAt = seq.FAR else ack = rowRto.ack_owed ∧ ackAt = rowRto.timers.ack)
    (hpers : persist = seq.FAR ∨ persist = rowRto.timers.persist)
    (hwake : wake.val = min rowRto.timers.retransmit.val
      (min ackAt.val (min rowRto.timers.time_wait.val (min persist.val rowRto.timers.idle.val))))
    (hrow1Eq : row1 = { rowRto with
      incarnation.ack_owed := ack,
      incarnation.timers := { rowRto.timers with ack := ackAt, persist := persist, wake := wake } })
    (htick : Tcp.tick_row_for_take mem s at_ s.clock = ok (closed, after))
    (hretFar : row.timers.retransmit.val < seq.FAR.val) :
    closed = false ∧
    TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key s l h at_ row s.clock false after ∧
    SlotSome mem after at_ row1 ∧
    row1.state = row.state ∧
    ∃ events cs',
      (tcpHostForm config.receive_bytes key).At s.clock.val events ∧
      (∀ e ∈ events, (tcpHostForm config.receive_bytes key).Own e) ∧
      OnTime (tcpHostForm config.receive_bytes key) l events s.clock.val s.clock.val ∧
      TcpTopInvPlus mem laws config key after (l ++ events) h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ events)) cs' ∧
      RowsInvPlus mem laws config key after cs' (l ++ events) ∧
      NotBeforeInv mem laws after cs' (l ++ events) ∧
      DueInv mem laws after cs' (l ++ events) ∧
      (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) := by
  set clk : U64 := s.clock
  have hnow : s.clock = clk := rfl
  have hRows := hRowsPlus.1
  have hRecs := hRowsPlus.2
  have hS := slotInv_of_invs hRel.clock_inv hRel.host_queue hRows oldNotBefore oldDue hslot
  have hft : HasFourTuple row.state := open_four hopen
  have hntw : row.state ≠ .TimeWait := isOpenDataState_ne_timeWait hopen
  have hlive : row.state ≠ .Closed := ne_closed_of_ft hft
  have horig : DeferredOriginFacts row inc :=
    TcpLayerTopTimersTickResidual.deferredOriginFacts_of_rowsInvPlus hR hRowsPlus hslot hlast
  have armed : row.timers.retransmit ≠ seq.FAR := fun h0 => by
    rw [h0] at hretFar; exact Nat.lt_irrefl _ hretFar
  have hrec : RowRecovery row inc := hRowsPlus.recovery hslot hlast
  obtain ⟨_, _, _, _, _, _, hrI⟩ := TcpLayerTopTimersTickReturnRows.idleKept_eq hready.idle
  have hnoR2R : ¬ RtoR2Hit ready clk := by
    intro hit
    apply hnoR2
    unfold RtoR2Hit at hit ⊢
    rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI] at hit <;> exact hit
  have ⟨_, _, _, _, _, _, _, _, _, _, hkaMs, hutMs, hidleOff, _, _, hF⟩ := hS.slot_wf
  obtain ⟨h1, hiss, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, b21, hus, houtS, hlastH, hchk, hcw, hfin, hrecvR, hps, inc0, hlast0, hm0, hgen⟩ :=
    hF hft
  rw [hlast] at hlast0; obtain rfl := Option.some.inj hlast0
  have hmssR : ready.congestion.mss.val ≤ 65535 := by
    rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]; exact hcw.1; exact hcw.1
  have hcfgR : ready.rtt_config = row.rtt_config := by
    rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
  have hvalR : (RttProofs.config ready.rtt_config).Valid := by
    rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]; exact h17; exact h17
  have hbndR : (RttProofs.tcp ready.rtt).Bounded := by
    rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]; exact h18; exact h18
  have hloR : 1000 ≤ ready.rtt.rto.val := by
    rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]; exact h19; exact h19
  have hhiR : ready.rtt.rto.val ≤ 60000 := by
    rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]; exact h20; exact h20
  have hmax_eq : ready.send.max = ready.send.una := by
    rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]; exact huna.symm; exact huna.symm
  have hest_rto : (RttProofs.tcp rowRto.rtt).estimate = (RttProofs.tcp ready.rtt).estimate :=
    TcpLayerTopTimersTickRto.retransmit_timeout_backoff_estimate
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      ready rowRto clk (by rw [hmax_eq]) (by rw [hmax_eq, Nat.sub_self]; decide)
      hmssR (hcfgR.trans hS.rtt_min_floor.2) hvalR hbndR hloR hhiR hnoR2R hrtoRun
  obtain ⟨rtoOut, hrunOut, _, hspecOut⟩ := TcpLayerTopTimersTickRto.retransmit_timeout_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    ready clk (by rw [hmax_eq]) (by rw [hmax_eq, Nat.sub_self]; decide)
    hmssR (hcfgR.trans hS.rtt_min_floor.2) hvalR hbndR hloR hhiR
  have hrto_eq : rowRto = rtoOut := ok_inj (hrtoRun.symm.trans hrunOut)
  have hwait := ((hspecOut hnoR2R).resolve_right (fun wire => wire.1 hmax_eq)).2
  dsimp only at hwait
  let marked : conn.Conn Bf Rn :=
    @ite _ (TcpLayerTopTimersTickReturnRun.R1Hit ready clk) (Classical.propDecidable _)
      { TcpLayerTopTimersTickRto.clearLimitedTransmit ready with
        reports := match ready.retrans.r1_advised, ready.settings.reports with
          | false, conn.ReportSwitch.On => { ready.reports with r1 := true, pending := true }
          | _, _ => ready.reports
        incarnation := { (TcpLayerTopTimersTickRto.clearLimitedTransmit ready).incarnation with
          retrans := { ready.retrans with
            r1_advised := true
            negative_advice_owed := true
            retransmissions := rtoExpiryCount ready }
          cold_mask := if ready.retrans.r1_advised = true then
            (TcpLayerTopTimersTickRto.clearLimitedTransmit ready).cold_mask else
            (TcpLayerTopTimersTickRto.clearLimitedTransmit ready).cold_mask ||| conn.COLD_RX } }
      { TcpLayerTopTimersTickRto.clearLimitedTransmit ready with
        incarnation := { (TcpLayerTopTimersTickRto.clearLimitedTransmit ready).incarnation with
          retrans := { ready.retrans with
            retransmissions := rtoExpiryCount ready } } }
  have hwaitM : TcpLayerTopTimersTickRto.WaitingBackoff
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      marked rowRto clk := by
    have ite_conn_left_any : ∀ {P : Prop} (inst : Decidable P) (a b : conn.Conn Bf Rn),
        P → @ite _ P inst a b = a := fun _ _ _ h => ite_eq_left h
    have ite_conn_right_any : ∀ {P : Prop} (inst : Decidable P) (a b : conn.Conn Bf Rn),
        ¬ P → @ite _ P inst a b = b := fun _ _ _ h => ite_eq_right h
    rw [hrto_eq]
    by_cases h1 : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
    · have h1u : _ := h1
      unfold TcpLayerTopTimersTickReturnRun.R1Hit at h1u
      simp only [marked, ite_conn_left_any _ _ _ h1]
      rw [ite_conn_left_any _ _ _ h1u] at hwait
      exact hwait
    · have h1u : _ := h1
      unfold TcpLayerTopTimersTickReturnRun.R1Hit at h1u
      simp only [marked, ite_conn_right_any _ _ _ h1]
      rw [ite_conn_right_any _ _ _ h1u] at hwait
      exact hwait
  clear hwait
  obtain ⟨rtt', deadline, hrttBnd, hrtoVal, hrtoLo, hrtoHi, hssVal, hdeadVal, hidleCases⟩ := hwaitM
  have hr1Iff : TcpLayerTopTimersTickReturnRun.R1Hit ready clk ↔ RtoR1Due row clk := by
    unfold TcpLayerTopTimersTickReturnRun.R1Hit RtoR1Due
    rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI] <;> exact Iff.rfl
  have hcmMarked : ColdMaskSound marked ∧
      (marked.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    have hdefReady : (ready.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (row.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
      rcases hready.fields_eq with rfl | ⟨_, _, rfl, hbit, _⟩
      · rw [hrI]
      · exact hbit.trans (by rw [hrI])
    have hcmReady : ColdMaskSound ready := by
      rcases hready.fields_eq with rfl | ⟨_, _, rfl, _, hs, _⟩
      · refine ⟨fun ht => ?_, fun hr => ?_⟩
        · rw [hrI]
          exact hS.cold_mask_sound.1 (by unfold coldTx at ht ⊢; rw [hrI] at ht; exact ht)
        · rw [hrI]
          exact hS.cold_mask_sound.2 (by unfold coldRx at hr ⊢; rw [hrI] at hr; exact hr)
      · exact hs
    have hcmCleared := TcpLayerTopTimersTickCloseR2Row.coldMaskSound_clearLimitedTransmit ready hcmReady
    have hdefCleared : ((TcpLayerTopTimersTickRto.clearLimitedTransmit ready).cold_mask.val &&&
        conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val) :=
      (TcpLayerTopTimersTickRto.clearLimitedTransmit_deferred ready).trans hdefReady
    by_cases hr1 : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
    · simp only [marked, hr1, ↓reduceIte]
      refine ⟨⟨fun ht => ?_, fun hr => ?_⟩,
        (TcpLayerTopTimersTickRto.r1_cold_mask_deferred ready.retrans.r1_advised
          (TcpLayerTopTimersTickRto.clearLimitedTransmit ready).cold_mask).trans hdefCleared⟩
      · have htx0 : ((TcpLayerTopTimersTickRto.clearLimitedTransmit ready).cold_mask.val &&&
            conn.COLD_TX.val) ≠ 0 := hcmCleared.1 (by simpa [coldTx] using ht)
        cases hra : ready.retrans.r1_advised
        · have htx_disj : (conn.COLD_RX.val &&& conn.COLD_TX.val) = 0 := by
            unfold conn.COLD_RX conn.COLD_TX; decide
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [UScalar.val_or, Nat.and_or_distrib_right, htx_disj, Nat.or_zero]
          exact htx0
        · simpa [hra] using htx0
      · cases hra : ready.retrans.r1_advised
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [UScalar.val_or, Nat.and_or_distrib_right]
          have hrx_self : (conn.COLD_RX.val &&& conn.COLD_RX.val) ≠ 0 := by
            unfold conn.COLD_RX; decide
          intro hzero
          exact hrx_self (Nat.or_eq_zero_iff.1 hzero).2
        · simp only [↓reduceIte]
          have hr0 : coldRx (TcpLayerTopTimersTickRto.clearLimitedTransmit ready) = true := by
            unfold coldRx; rw [hra]; simp [TcpLayerTopTimersTickRto.clearLimitedTransmit]
          exact hcmCleared.2 hr0
    · simp only [marked, hr1, ↓reduceIte]
      exact ⟨⟨fun ht => hcmCleared.1 (by simpa [coldTx] using ht),
              fun hr => hcmCleared.2 (by simpa [coldRx] using hr)⟩, hdefCleared⟩
  have hwf : WaitingRowFields row rowI row1 marked rtt' deadline clk := by
    have hreadyKa : ready.keep_alive_from = rowI.keep_alive_from ∧
        ready.keep_alive_owed = rowI.keep_alive_owed := by
      rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> exact ⟨rfl, rfl⟩
    have hreadyBase :
        ready.state = row.state ∧ ready.send = row.send ∧ ready.rtt_config = row.rtt_config ∧
        ready.settings = row.settings ∧ ready.reopen = row.reopen ∧ ready.opened = row.opened ∧
        ready.probe_answered = row.probe_answered ∧ ready.idle = row.idle ∧
        ready.keep_alive_ms = row.keep_alive_ms ∧ ready.user_timeout_ms = row.user_timeout_ms ∧
        ready.now = clk ∧ ready.generation = row.generation ∧ ready.ends = row.ends ∧
        ready.bound = row.bound ∧ ready.reset = row.reset ∧ ready.congestion = row.congestion ∧
        ready.cc = row.cc ∧ ready.agreed = row.agreed ∧ ready.recv = row.recv ∧
        ready.recv_cold = row.recv_cold ∧ ready.send_buffer = row.send_buffer ∧
        ready.recv_buffer = row.recv_buffer ∧ ready.early = row.early ∧ ready.sacked = row.sacked ∧
        ready.karn = row.karn ∧ ready.resend = row.resend ∧
        ready.probes_unanswered = row.probes_unanswered ∧ ready.last_heard = row.last_heard ∧
        ready.outstanding_since = row.outstanding_since ∧ ready.tw_at_far = row.tw_at_far ∧
        ready.ack_delay_ms = row.ack_delay_ms ∧ ready.challenge = row.challenge ∧
        ready.tx_base_sum = row.tx_base_sum ∧ ready.tx_max_len = row.tx_max_len ∧
        ready.tos = row.tos ∧ ready.hop_limit = row.hop_limit ∧ ready.nagle = row.nagle ∧
        ready.has_rx_ack_window = row.has_rx_ack_window ∧
        ready.last_rx_ack_window = row.last_rx_ack_window ∧ ready.ts_recent = row.ts_recent ∧
        ready.last_ack_sent = row.last_ack_sent ∧ ready.timers.ack = row.timers.ack ∧
        ready.timers.time_wait = row.timers.time_wait ∧
        ready.timers.persist = row.timers.persist ∧ ready.ack_owed = row.ack_owed ∧
        ready.owes = true ∧ ready.send_cold = row.send_cold := by
      rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI] <;>
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
               rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
               rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
               rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
               rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨rb1, rb2, rb3, rb4, rb5, rb6, rb7, rb8, rb9, rb10, rb11, rb12, rb13, rb14, rb15, rb16,
      rb17, rb18, rb19, rb20, rb21, rb22, rb23, rb24, rb25, rb26, rb27, rb28, rb29, rb30, rb31, rb32,
      rb33, rb34, rb35, rb36, rb37, rb38, rb39, rb40, rb41, rb42, rb43, rb44, rb45, rb46, rb47⟩ :=
      hreadyBase
    have hmarkedSc : marked.send_cold = { row.send_cold with
        limited_sent := marked.send_cold.limited_sent,
        limited_credit := marked.send_cold.limited_credit } := by
      dsimp only [marked, TcpLayerTopTimersTickRto.clearLimitedTransmit]
      by_cases h1 : TcpLayerTopTimersTickReturnRun.R1Hit ready clk <;>
        simp only [h1, ↓reduceIte] <;> rw [rb47]
    have hmarkedEq :
        marked.state = row.state ∧ marked.send = row.send ∧ marked.rtt_config = row.rtt_config ∧
        marked.settings = row.settings ∧ marked.reopen = row.reopen ∧ marked.opened = row.opened ∧
        marked.probe_answered = row.probe_answered ∧ marked.idle = row.idle ∧
        marked.keep_alive_ms = row.keep_alive_ms ∧ marked.user_timeout_ms = row.user_timeout_ms ∧
        marked.now = clk ∧ marked.generation = row.generation ∧ marked.ends = row.ends ∧
        marked.bound = row.bound ∧ marked.reset = row.reset ∧ marked.congestion = row.congestion ∧
        marked.cc = row.cc ∧ marked.agreed = row.agreed ∧ marked.recv = row.recv ∧
        marked.recv_cold = row.recv_cold ∧ marked.send_buffer = row.send_buffer ∧
        marked.recv_buffer = row.recv_buffer ∧ marked.early = row.early ∧ marked.sacked = row.sacked ∧
        marked.karn = row.karn ∧ marked.resend = row.resend ∧
        marked.ecn = { row.ecn with timer_hold := false } ∧
        marked.probes_unanswered = row.probes_unanswered ∧ marked.last_heard = row.last_heard ∧
        marked.outstanding_since = row.outstanding_since ∧ marked.tw_at_far = row.tw_at_far ∧
        marked.ack_delay_ms = row.ack_delay_ms ∧ marked.challenge = row.challenge ∧
        marked.tx_base_sum = row.tx_base_sum ∧ marked.tx_max_len = row.tx_max_len ∧
        marked.tos = row.tos ∧ marked.hop_limit = row.hop_limit ∧ marked.nagle = row.nagle ∧
        marked.has_rx_ack_window = row.has_rx_ack_window ∧
        marked.last_rx_ack_window = row.last_rx_ack_window ∧
        marked.ts_recent = row.ts_recent ∧ marked.last_ack_sent = row.last_ack_sent ∧
        marked.timers.ack = row.timers.ack ∧ marked.timers.time_wait = row.timers.time_wait ∧
        marked.timers.persist = row.timers.persist ∧ marked.ack_owed = row.ack_owed ∧
        marked.owes = true ∧ marked.keep_alive_from = rowI.keep_alive_from ∧
        marked.keep_alive_owed = rowI.keep_alive_owed := by
      by_cases h1 : TcpLayerTopTimersTickReturnRun.R1Hit ready clk <;>
        simp only [marked, h1, ↓reduceIte, TcpLayerTopTimersTickRto.clearLimitedTransmit] <;>
        exact ⟨rb1, rb2, rb3, rb4, rb5, rb6, rb7, rb8, rb9, rb10, rb11, rb12, rb13, rb14, rb15, rb16,
          rb17, rb18, rb19, rb20, rb21, rb22, rb23, rb24, rb25, rb26, hecnReady, rb27, rb28, rb29,
          rb30, rb31, rb32, rb33, rb34, rb35, rb36, rb37, rb38, rb39, rb40, rb41, rb42, rb43, rb44,
          rb45, rb46, hreadyKa.1, hreadyKa.2⟩
    obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17, m18,
      m19, m20, m21, m22, m23, m24, m25, m26, m27, m28, m29, m30, m31, m32, m33, m34, m35, m36,
      m37, m38, m39, m40, m41, m42, m43, m44, m45, m46, m47, m48, m49⟩ := hmarkedEq
    have hackRowRto : rowRto.timers.ack = row.timers.ack ∧ rowRto.ack_owed = row.ack_owed ∧
        rowRto.timers.persist = row.timers.persist := by
      rcases hidleCases with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;> exact ⟨m43, m46, m45⟩
    have hack_cases : (ackAt = seq.FAR ∨ ackAt = row.timers.ack) ∧
        (ack = true → row.ack_owed = true ∨ row.timers.ack ≠ seq.FAR) ∧
        (row.ack_owed = true → ack = true) := by
      split at hack
      · rename_i hdueAck
        obtain ⟨rfl, rfl⟩ := hack
        refine ⟨Or.inl rfl, fun _ => Or.inr (fun hf => by
          rw [hackRowRto.1] at hdueAck; rw [hf] at hdueAck; exact Nat.lt_irrefl _ hdueAck.2),
          fun _ => rfl⟩
      · obtain ⟨rfl, rfl⟩ := hack
        exact ⟨Or.inr hackRowRto.1, fun h0 => Or.inl (hackRowRto.2.1 ▸ h0),
          fun h0 => hackRowRto.2.1.trans h0⟩
    rcases hidleCases with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;> rw [hrow1Eq] <;>
      exact {
        state := m1, send := m2, rtt := rfl, rtt_config := m3, settings := m4, reopen := m5,
        opened := m6, probe_answered := m7, idle := m8, keep_alive_ms := m9,
        user_timeout_ms := m10, now := m11, generation := m12, ends := m13, bound := m14,
        reset := m15, congestion := m16, cc := m17, agreed := m18, send_cold := hmarkedSc,
        recv := m19, recv_cold := m20, send_buffer := m21, recv_buffer := m22, early := m23,
        sacked := m24, karn := m25, resend := m26, ecn := by simp only [m27, m2], probes_unanswered := m28,
        last_heard := m29, outstanding_since := m30, tw_at_far := m31, ack_delay_ms := m32,
        challenge := m33, tx_base_sum := m34, tx_max_len := m35, tos := m36, hop_limit := m37,
        nagle := m38, has_rx_ack_window := m39, last_rx_ack_window := m40, ts_recent := m41,
        last_ack_sent := m42, timers_retransmit := rfl, timers_time_wait := m44, owes := m47,
        reports := rfl, retrans := rfl, cold_mask := rfl, keep_alive_from := m48,
        keep_alive_owed := m49, timers_ack_cases := hack_cases.1, ack_owed_imp := hack_cases.2.1,
        ack_owed_mono := hack_cases.2.2,
        timers_persist_cases := hpers.imp id (fun h0 => h0.trans hackRowRto.2.2),
        timers_wake_eq := hwake }
  have hcold1 : ColdMaskSound row1 := by
    refine ⟨fun ht => ?_, fun hr => ?_⟩
    · rw [hwf.cold_mask]
      exact hcmMarked.1.1 (by
        unfold coldTx at ht ⊢
        rcases hidleCases with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;> rw [hrow1Eq] at ht <;> exact ht)
    · rw [hwf.cold_mask]
      exact hcmMarked.1.2 (by
        unfold coldRx at hr ⊢
        rcases hidleCases with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;> rw [hrow1Eq] at hr <;> exact hr)
  set nm := slotRecordId at_ row
  obtain ⟨pre, hcs⟩ := List.getLast?_eq_some_iff.1 hlast
  have hnm : nm ∈ names (toHostLog l) := hm0.in_names
  have hpair : endsToPair row.ends = inc.pair := hm0.pair_eq hft
  set p := endsToPair row.ends
  let na : Bool := @decide (RtoR1Due row clk) (Classical.propDecidable _)
  let rep : Bool := na && !row.retrans.r1_advised &&
    (match row.settings.reports with | .On => true | .Off => false)
  let entriesB : List (Entry Msg) := waitingBackoffEntries row clk
  have hentriesB : entriesB = rtoBackoffEntries clk.val none false na rep := rfl
  let es : List (CallsEv Msg) := entriesB.map (closeEv nm p)
  have hci := hRel.clock_inv
  have hle : row.now.val ≤ clk.val := hci.row_now_le at_ row hslot
  have hmem : inc ∈ cs nm := by rw [hcs]; simp
  have hok : inc.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig :=
    (hR.1 nm hnm).2.2.2.2.2.2.2.2 inc hmem
  have ⟨_, _, _, htr0⟩ := hok
  have hhost_t : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ clk.val := hci.host_time_le
  have htimes : ∀ ev ∈ inc.log, ∀ ta, ev.time = some ta → ta ≤ clk.val :=
    TcpLayerTopTimersTickShared.ev_time_le_of_recReads (hR.1 nm hnm)
      (fun x hx ta hta => hhost_t _ (TcpLayerTopRecoverable.mem_subLog hx) ta hta) inc hmem
  obtain ⟨hok', hno', hproto'⟩ := deferred_backoff_ok hm0 hft hntw hiss huna hdef
    hS.retrans_limits_wf hrec horig (hus.trans hle) (hps.imp id (fun h0 => h0.trans hle))
    hret hnoR2 hok htimes armed
  let inc' : Inc Msg := Inc.appendOwn inc (entriesB.map Ev.entry)
  let cs' : Nat → List (Inc Msg) := TcpLayerTopTimersTickReads.csAppend cs nm pre inc (entriesB.map Ev.entry)
  have hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) cs' := by
    rw [toHostLog_append, toHostLog_closeEvs]
    refine TcpLayerTopTimersTickReads.hostReads_append_tick_reopens hR hnm hcs hpair entriesB
      hhost_t ?_ ?_ ?_ ?_ hok'
    · intro e he; rw [hentriesB] at he
      rcases mem_backoff he with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;> rfl
    · intro e he; rw [hentriesB] at he
      rcases mem_backoff he with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;> trivial
    · intro t0 ht0; rw [hentriesB] at ht0
      rcases mem_backoff ht0 with h0 | ⟨_, h0⟩ | h0 | h0 | h0 <;> cases h0
    · intro hend; change ended inc'.proto = true at hend
      rw [hproto', hm0.not_ended] at hend; cases hend
  have hcongClean := cong_clean_of_row hm0 hiss huna h8 htr0
  have hkeepFromLe : row.keep_alive_from.val ≤ row1.keep_alive_from.val := by
    rw [hwf.keep_alive_from]
    rcases hready.idle with rfl | ⟨_, _, _, _, _, _, hr1, rfl, _⟩
    · exact le_refl _
    · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> [exact le_refl _; exact le_refl _; exact b21.trans hle]
  have hkeepFromNow : row1.keep_alive_from.val ≤ clk.val := by
    rw [hwf.keep_alive_from]
    rcases hready.idle with rfl | ⟨_, _, _, _, _, _, hr1, rfl, _⟩
    · exact b21.trans hle
    · rcases hr1 with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;> [exact b21.trans hle; exact b21.trans hle; exact le_refl _]
  have hbounds : HasFourTuple row.state → RowBounds row := fun _ => ⟨hiss, h3.trans h4, h6⟩
  have hrttMark : marked.rtt = row.rtt := by
    have hreadyRtt : ready.rtt = row.rtt := by
      rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
    by_cases h1 : TcpLayerTopTimersTickReturnRun.R1Hit ready clk <;>
      simp only [marked, h1, ↓reduceIte, TcpLayerTopTimersTickRto.clearLimitedTransmit] <;>
      exact hreadyRtt
  have hsendMark : marked.send = row.send := by
    have hreadySend : ready.send = row.send := by
      rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
    by_cases h1 : TcpLayerTopTimersTickReturnRun.R1Hit ready clk <;>
      simp only [marked, h1, ↓reduceIte, TcpLayerTopTimersTickRto.clearLimitedTransmit] <;>
      exact hreadySend
  have hrm1 : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) nm row1 inc' :=
    waiting_rowMatchesInc hm0 hbounds hcongClean hft hopen hiss huna h5 hdef hle hpair
      hrec horig htr0 hno' hproto' hwf (hrtoVal.trans (by rw [hrttMark]))
      (hssVal.trans (by rw [hrttMark, hsendMark])) hkeepFromLe
  have hup := TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := row1) hmut
  have hE : ∀ e ∈ entriesB, CloseEntry clk.val e := by
    intro e he
    rw [hentriesB, rtoBackoffEntries_eq] at he
    rcases Bool.dichotomy na with hna | hna <;> rcases Bool.dichotomy rep with hrep | hrep <;>
      rw [hna, hrep] at he <;>
      simp only [backoffRest, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil,
        List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at he
    · rw [he]; simp [CloseEntry]
    · rcases he with rfl | rfl <;> simp [CloseEntry]
    · rcases he with rfl | rfl <;> simp [CloseEntry]
    · rcases he with rfl | rfl | rfl <;> simp [CloseEntry]
  obtain ⟨hhost, hxopen, hxtime, hsilent, htime, howed⟩ := closeEvs_frame (nm := nm) (p := p) hE
  have hiteL : ∀ {Q : Prop} (inst : Decidable Q) {α : Type} (a b : α), Q → @ite α Q inst a b = a := by
    intro Q inst α a b h; exact ite_eq_left h
  have hiteR : ∀ {Q : Prop} (inst : Decidable Q) {α : Type} (a b : α), ¬ Q → @ite α Q inst a b = b := by
    intro Q inst α a b h; exact ite_eq_right h
  have hreadyRet : ready.retrans = row.retrans := by
    rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
  have hreadySet : ready.settings = row.settings := by
    rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
  have hreadyRep : ready.reports = row.reports := by
    rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
  have hpendReports : ∀ r0, r0 ∈ rowPendingReports row1 ↔
      r0 ∈ rowPendingReports row ∨
        (rep = true ∧ r0 = .excessiveRetransmission) := by
    have hrepEq : rep = (@ite _ (TcpLayerTopTimersTickReturnRun.R1Hit ready clk) (Classical.propDecidable _)
        (!row.retrans.r1_advised && (match row.settings.reports with | .On => true | .Off => false)) false) := by
      classical
      dsimp only [rep, na]
      by_cases h1 : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
      · rw [decide_eq_true (hr1Iff.mp h1), ite_eq_left h1]; rfl
      · rw [decide_eq_false (fun h => h1 (hr1Iff.mpr h)), ite_eq_right h1]; rfl
    intro r0
    rw [hrepEq]
    by_cases h1 : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
    · have hB : row1.reports = TcpLayerTopTimersTickReturnRows.r1Reports row := by
        rw [hwf.reports]
        dsimp only [marked]
        rw [hiteL _ _ _ h1]
        unfold TcpLayerTopTimersTickReturnRows.r1Reports
        dsimp only
        rw [hreadyRet, hreadySet, hreadyRep]
        cases row.retrans.r1_advised <;> cases row.settings.reports <;> rfl
      rw [hiteL _ _ _ h1]
      have hEq : rowPendingReports row1 =
          rowPendingReports
            { row with reports := TcpLayerTopTimersTickReturnRows.r1Reports row } := by
        unfold rowPendingReports; rw [hB]
      rw [hEq]; exact rowPendingReports_r1_mem row r0
    · have hB : row1.reports = row.reports := by
        rw [hwf.reports]
        dsimp only [marked]
        rw [hiteR _ _ _ h1]
        rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
      rw [hiteR _ _ _ h1]
      simp only [Bool.false_eq_true, false_and, or_false]
      unfold rowPendingReports; rw [hB]
  have hprs : ∀ prs, pendingReports l = some prs → prs.Nodup →
      (∀ r, (nm, r) ∈ prs ↔ r ∈ rowPendingReports row) →
      ∃ prs', pendingReports (l ++ es) = some prs' ∧ prs'.Nodup ∧
        ∀ n r, (n, r) ∈ prs' ↔ ((n, r) ∈ prs ∧ n ≠ nm) ∨
          (n = nm ∧ r ∈ rowPendingReports row1) := by
    have foldReports (na0 rep0 : Bool) (prs : List (Nat × Report)) :
        pendingReportsFrom prs
          ((rtoBackoffEntries clk.val none false na0 rep0 : List (Entry Msg)).map (closeEv nm p)) =
        some (if rep0 then upsertReport prs nm .excessiveRetransmission else prs) := by
      cases na0 <;> cases rep0 <;> rfl
    have hpf : ∀ prs, pendingReportsFrom prs es =
        some (if rep then upsertReport prs nm .excessiveRetransmission else prs) := by
      intro prs; dsimp only [es]; rw [hentriesB]; exact foldReports na rep prs
    intro prs hprs0 hnd hmem0
    refine ⟨if rep then upsertReport prs nm .excessiveRetransmission else prs, ?_, ?_, ?_⟩
    · unfold pendingReports at hprs0 ⊢
      rw [pendingReportsFrom_append, hprs0, Option.bind_some, hpf]
    · cases hrep : rep
      · exact hnd
      · exact (TcpLayerTopTimersTickShared.upsertReport_r1_spec nm prs hnd).1
    · intro n r
      cases hrep : rep with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hn : n = nm
        · subst n
          simp only [hmem0, hpendReports, hrep, Bool.false_eq_true, false_and, or_false,
            ne_eq, not_true_eq_false, and_false, false_or, true_and]
        · simp only [hn, ne_eq, not_false_eq_true, and_true, false_and, or_false]
      | true =>
        simp only [↓reduceIte]
        rw [(TcpLayerTopTimersTickShared.upsertReport_r1_spec nm prs hnd).2]
        by_cases hn : n = nm
        · subst n
          constructor
          · rintro (heq | hmem')
            · obtain ⟨_, rfl⟩ := Prod.mk.inj heq
              exact Or.inr ⟨rfl, (hpendReports _).2 (Or.inr ⟨hrep, rfl⟩)⟩
            · exact Or.inr ⟨rfl, (hpendReports _).2 (Or.inl ((hmem0 r).1 hmem'))⟩
          · rintro (⟨_, hne⟩ | ⟨_, hr1⟩)
            · exact (hne rfl).elim
            · rcases (hpendReports _).1 hr1 with hr0 | ⟨_, rfl⟩
              · exact Or.inr ((hmem0 r).2 hr0)
              · exact Or.inl rfl
        · constructor
          · rintro (heq | hmem')
            · obtain ⟨rfl, _⟩ := Prod.mk.inj heq; exact (hn rfl).elim
            · exact Or.inl ⟨hmem', hn⟩
          · rintro (⟨hmem', _⟩ | ⟨heq, _⟩)
            · exact Or.inr hmem'
            · exact (hn heq).elim
  have hpend' : row1.reports.pending = true ↔ rowPendingReports row1 ≠ [] := by
    obtain ⟨_, _, _, hpm, _⟩ := hRel.host_queue.pending_reports_match
    have hrowEq := hpm at_ row hslot
    by_cases h1 : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
    · have hB : row1.reports = TcpLayerTopTimersTickReturnRows.r1Reports row := by
        rw [hwf.reports]
        dsimp only [marked]
        rw [hiteL _ _ _ h1]
        unfold TcpLayerTopTimersTickReturnRows.r1Reports
        dsimp only
        rw [hreadyRet, hreadySet, hreadyRep]
        cases row.retrans.r1_advised <;> cases row.settings.reports <;> rfl
      have hmemR1 : ∀ r0, r0 ∈ rowPendingReports row1 ↔
          r0 ∈ rowPendingReports row ∨
            ((!row.retrans.r1_advised &&
              (match row.settings.reports with | .On => true | .Off => false)) = true ∧
              r0 = .excessiveRetransmission) := by
        intro r0
        have hEq : rowPendingReports row1 =
            rowPendingReports { row with reports := TcpLayerTopTimersTickReturnRows.r1Reports row } := by
          unfold rowPendingReports; rw [hB]
        rw [hEq]; exact rowPendingReports_r1_mem row r0
      constructor
      · intro hp1
        rw [hB, TcpLayerTopTimersTickReturnRows.r1Reports_pending] at hp1
        rw [Bool.or_eq_true] at hp1
        rcases hp1 with hp0 | hfresh
        · obtain ⟨r0, hr0⟩ := List.exists_mem_of_ne_nil _ (hrowEq.1 hp0)
          exact List.ne_nil_of_mem ((hmemR1 r0).2 (Or.inl hr0))
        · unfold TcpLayerTopTimersTickReturnRows.r1Fresh at hfresh
          have hmem : (!row.retrans.r1_advised &&
              (match row.settings.reports with | .On => true | .Off => false)) = true := by
            cases hrad : row.retrans.r1_advised with
            | true => rw [hrad] at hfresh; simp at hfresh
            | false =>
              cases hrepS : row.settings.reports with
              | Off => rw [hrad, hrepS] at hfresh; simp at hfresh
              | On => exact rfl
          exact List.ne_nil_of_mem ((hmemR1 .excessiveRetransmission).2 (Or.inr ⟨hmem, rfl⟩))
      · intro hne
        obtain ⟨r0, hr0⟩ := List.exists_mem_of_ne_nil _ hne
        rcases (hmemR1 r0).1 hr0 with hr0' | ⟨hfresh, _⟩
        · rw [hB, TcpLayerTopTimersTickReturnRows.r1Reports_pending,
            hrowEq.2 (List.ne_nil_of_mem hr0'), Bool.true_or]
        · rw [hB, TcpLayerTopTimersTickReturnRows.r1Reports_pending]
          have hf : TcpLayerTopTimersTickReturnRows.r1Fresh row = true := by
            unfold TcpLayerTopTimersTickReturnRows.r1Fresh
            cases hrad : row.retrans.r1_advised with
            | true => rw [hrad] at hfresh; simp at hfresh
            | false =>
              cases hrepS : row.settings.reports with
              | Off => rw [hrad, hrepS] at hfresh; simp at hfresh
              | On => exact rfl
          rw [hf, Bool.or_true]
    · have hB : row1.reports = row.reports := by
        rw [hwf.reports]
        dsimp only [marked]
        rw [hiteR _ _ _ h1]
        rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
      have hEq : rowPendingReports row1 = rowPendingReports row := by
        unfold rowPendingReports; rw [hB]
      rw [hB, hEq]; exact hrowEq
  have hmarkedIdle : marked.idle = row.idle := by
    have h1 : ready.idle = row.idle := by rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
    by_cases h1c : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
    · dsimp only [marked]; rw [hiteL _ _ _ h1c]; exact h1
    · dsimp only [marked]; rw [hiteR _ _ _ h1c]; exact h1
  have hidleBounds :
      (row1.user_timeout_at ≠ seq.FAR → row1.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple row1.state ∧
        (row1.send.una.val < row1.send.max.val ∨
          (row1.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row1.probes_unanswered.val))) ∧
      (row1.timers.idle ≠ seq.FAR → IdleEligibleOrUserTimeoutActive row1 ∧
        ∃ t_arm, t_arm ≤ row1.now.val ∧ t_arm < row1.timers.idle.val) ∧
      row1.timers.idle.val = min row1.keep_alive_at.val row1.user_timeout_at.val ∧
      (row1.keep_alive_ms = seq.FAR → row1.keep_alive_owed = .No) ∧
      (row1.idle = .Off → row1.keep_alive_at = seq.FAR ∧ row1.user_timeout_at = seq.FAR ∧
        row1.keep_alive_owed = .No) ∧
      (row1.idle = .On → row1.keep_alive_at.val = keepAliveDeadline row1 ∧
        row1.user_timeout_at.val = userTimeoutDeadline row1) := by
    have hkaOff1 : row1.keep_alive_ms = seq.FAR → row1.keep_alive_owed = .No := by
      intro hkaFar
      rw [hwf.keep_alive_ms] at hkaFar
      have hkaOffI : rowI.keep_alive_owed = .No := by
        rcases hready.idle with hId | ⟨hon, r1, _, _, _, _, hr1, hri, _⟩
        · rw [hId]; exact hS.idle_deadlines_exact.2.1 hkaFar
        · rw [hri]
          rcases hr1 with rfl | ⟨_, hkr2, ⟨_, _, rfl⟩ | rfl⟩
          · exact hS.idle_deadlines_exact.2.1 hkaFar
          · exfalso
            have hka_eq := (hS.idle_deadlines_exact.2.2.2 hon).1
            rw [hka_eq] at hkr2
            unfold keepAliveDeadline at hkr2
            have hms' : row.keep_alive_ms = seq.FAR := hkaFar
            simp [hms'] at hkr2
          · exact hS.idle_deadlines_exact.2.1 hkaFar
      rw [hwf.keep_alive_owed]; exact hkaOffI
    cases ho : row.idle
    · have hidleOffM : marked.idle = .Off := hmarkedIdle.trans ho
      rcases hready.idle with hId | ⟨hon, _⟩
      · rcases hidleCases with ⟨_, rfl⟩ | ⟨honM, _⟩
        · have h1 := hS.idle_deadlines_exact.2.2.1 ho
          have hreadyKaUt : ready.keep_alive_at = row.keep_alive_at ∧
              ready.user_timeout_at = row.user_timeout_at ∧ ready.timers.idle = row.timers.idle := by
            rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hId] <;> exact ⟨rfl, rfl, rfl⟩
          have hmarkedKaUt : marked.keep_alive_at = row.keep_alive_at ∧
              marked.user_timeout_at = row.user_timeout_at ∧ marked.timers.idle = row.timers.idle := by
            by_cases h1c : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
            · dsimp only [marked]; rw [hiteL _ _ _ h1c]; exact hreadyKaUt
            · dsimp only [marked]; rw [hiteR _ _ _ h1c]; exact hreadyKaUt
          have hk1 : row1.keep_alive_at = seq.FAR ∧ row1.user_timeout_at = seq.FAR ∧
              row1.timers.idle = seq.FAR := by
            rw [hrow1Eq]
            refine ⟨hmarkedKaUt.1.trans h1.1, hmarkedKaUt.2.1.trans h1.2.1, ?_⟩
            rw [hmarkedKaUt.2.2]
            exact UScalar.eq_of_val_eq (by rw [hS.idle_deadlines_exact.1, h1.1, h1.2.1, Nat.min_self])
          refine ⟨fun hne => absurd hk1.2.1 hne, fun hne => absurd hk1.2.2 hne, ?_, hkaOff1,
            fun _ => ⟨hk1.1, hk1.2.1, hkaOff1 (hwf.keep_alive_ms.trans (hidleOff.1 ho).1)⟩,
            fun hon => absurd (hwf.idle.trans ho) (by rw [hon]; exact fun h => nomatch h)⟩
          rw [hk1.1, hk1.2.1, hk1.2.2, Nat.min_self]
        · rw [show marked.incarnation.idle = marked.idle from rfl, hidleOffM] at honM; cases honM
      · rw [ho] at hon; cases hon
    · have honM : marked.idle = .On := hmarkedIdle.trans ho
      rcases hidleCases with ⟨hoffM, _⟩ | ⟨_, _, _, _, _, harm, _⟩
      · rw [show marked.incarnation.idle = marked.idle from rfl, honM] at hoffM; cases hoffM
      · have hissBacked : HasFourTuple marked.state → marked.send.iss.val ≤ marked.send.una.val := by
          intro _; rw [hsendMark]; exact hiss
        let backed : conn.Conn Bf Rn := { marked with
          incarnation.ecn.reduced_until := TcpLayerTier1.waitingFirstReducedUntil marked.send (decide (marked.send.una = marked.send.iss))
          incarnation.timers.retransmit := deadline
          incarnation.rtt := rtt' }
        obtain ⟨ka', ut', idleT', wakeT', harm', hka', hut', hidle', _⟩ :=
          TcpLayerTopTimersTickRow.arm_idle_spec
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            backed hissBacked
        have heq := ok_inj (harm.symm.trans harm')
        have hkaSame : keepAliveDeadline row1 = keepAliveDeadline backed := by
          rw [hrow1Eq, heq]; rfl
        have hutSame : userTimeoutDeadline row1 = userTimeoutDeadline backed := by
          rw [hrow1Eq, heq]; rfl
        exact waiting_idle_bounds hft huna hkaMs hutMs hkaOff1
          hwf.state hwf.send hwf.idle hwf.keep_alive_ms hwf.user_timeout_ms
          hwf.now hkeepFromNow ho
          (by rw [hkaSame, hrow1Eq, heq]; exact hka')
          (by rw [hutSame, hrow1Eq, heq]; exact hut')
          (by rw [hrow1Eq, heq]; exact hidle')
  have hisn1 : row1.isn = row.isn := by
    have hreadyIsn : ready.incarnation.isn = row.incarnation.isn := by
      rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
    have hmarkedIsn : marked.incarnation.isn = row.incarnation.isn := by
      by_cases h1c : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
      · dsimp only [marked]; rw [hiteL _ _ _ h1c]; exact hreadyIsn
      · dsimp only [marked]; rw [hiteR _ _ _ h1c]; exact hreadyIsn
    rcases hidleCases with ⟨_, hrtoB⟩ | ⟨_, _, _, _, _, _, hrtoB⟩ <;>
      rw [hrow1Eq, hrtoB] <;> exact hmarkedIsn
  have hslot1 : SlotInv laws config key cs' (l ++ es) clk
      (row1.reports.pending || s.reports_owed)
      (row1.retrans.negative_advice_owed || s.advice_owed) at_ row1 := by
    have hid : slotRecordId at_ row1 = nm := by
      dsimp only [nm]; unfold slotRecordId tcpNameId; rw [hwf.generation]
    have hlast' : (cs' (slotRecordId at_ row1)).getLast? = some inc' := by
      rw [hid]; simp [cs', TcpLayerTopTimersTickReads.csAppend,
        TcpLayerTopTimersTickReads.extendMany, inc', Inc.appendOwn]
    have hact0 : ActiveAt laws cs l at_ row inc := ⟨hlive, hlast, hm0⟩
    have hcur : ∀ c, ActiveAt laws cs' (l ++ es) at_ row1 c → c = inc' := fun c hc => by
      have := hc.2.1; rw [hlast'] at this; exact (Option.some.inj this).symm
    have hrm1' : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId at_ row1) row1 inc' := by
      rw [hid]; exact hrm1
    have hrtoFloor : row1.timers.retransmit ≠ seq.FAR → ∃ t_arm, t_arm ≤ row1.now.val ∧
        min (t_arm + max 1000 row1.rtt.rto.val) seq.FAR.val ≤ row1.timers.retransmit.val := by
      intro _; refine ⟨clk.val, by rw [hwf.now], ?_⟩
      rw [hwf.rtt, Nat.max_eq_right hrtoLo, hwf.timers_retransmit, hdeadVal]
    have hpersFloor : row1.timers.persist ≠ seq.FAR → ∃ t_arm, t_arm ≤ row1.now.val ∧
        min (t_arm + 1) seq.FAR.val ≤ row1.timers.persist.val := by
      intro hne
      rcases hwf.timers_persist_cases with hfar | hsame
      · exact (hne hfar).elim
      · obtain ⟨t0, ht0, hb0⟩ := hS.persist_floor inc hact0 (fun h0 => hne (hsame.trans h0))
        exact ⟨t0, by rw [hwf.now]; exact ht0.trans hle, hsame ▸ hb0⟩
    have hpersAtUna : PersistWake clk row1 := by
      intro hne
      rcases hwf.timers_persist_cases with hfar | hsame
      · exact (hne hfar).elim
      · rcases hS.persist_at_una inc hact0 (fun h0 => hne (hsame.trans h0)) with hnu | ⟨hst, hbd⟩
        · exact Or.inl (by rw [hwf.send]; exact hnu)
        · exact Or.inr ⟨by rw [hwf.agreed]; exact hst, by rw [hsame]; exact hbd⟩
    have howed : RowReadyOrDeferred row1 := Or.inl hwf.owes
    have hr2SynEq : row1.retrans.r2_syn_ms = row.retrans.r2_syn_ms := by
      rw [hwf.retrans]
      by_cases h1c : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
      · dsimp only [marked]; rw [hiteL _ _ _ h1c]
        rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
      · dsimp only [marked]; rw [hiteR _ _ _ h1c]
        rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
    have hunaSinceEq : row1.retrans.una_since = row.retrans.una_since := by
      rw [hwf.retrans]
      by_cases h1c : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
      · dsimp only [marked]; rw [hiteL _ _ _ h1c]
        rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
      · dsimp only [marked]; rw [hiteR _ _ _ h1c]
        rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
    have hprobeSinceEq : row1.retrans.probe_since = row.retrans.probe_since := by
      rw [hwf.retrans]
      by_cases h1c : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
      · dsimp only [marked]; rw [hiteL _ _ _ h1c]
        rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
      · dsimp only [marked]; rw [hiteR _ _ _ h1c]
        rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
    have hcloseRepEq : row1.reports.close = row.reports.close := by
      rw [hwf.reports]
      by_cases h1c : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
      · dsimp only [marked]; rw [hiteL _ _ _ h1c]
        cases ready.retrans.r1_advised <;> cases ready.settings.reports <;> dsimp only <;>
          rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
      · dsimp only [marked]; rw [hiteR _ _ _ h1c]
        rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
    refine {
      row_now_le := by rw [hwf.now]
      row_ecn_hold_clock := fun _ _ hh _ => by rw [hwf.ecn] at hh; cases hh
      reports_owed_sound := fun h0 => (Bool.or_eq_false_iff.1 h0).1
      advice_owed_sound := fun h0 => (Bool.or_eq_false_iff.1 h0).1
      cold_mask_sound := hcold1
      live_no_reset := by simpa only [hwf.state, hwf.reset] using hS.live_no_reset
      live_no_close_report := by simpa only [hwf.state, hcloseRepEq] using hS.live_no_close_report
      est_fin_none := by simpa only [hwf.state, hwf.send] using hS.est_fin_none
      est_recv_fin := by simpa only [hwf.state, hwf.recv] using hS.est_recv_fin
      rx_shift_eq := by simpa only [hwf.recv_buffer] using hS.rx_shift_eq
      retrans_limits_wf := by simpa only [hr2SynEq] using hS.retrans_limits_wf
      syn_una_iss_sync := by simpa only [hwf.state, hwf.send] using hS.syn_una_iss_sync
      ts_offset_sync := by simpa only [hwf.state, hwf.ends, hwf.send_cold] using hS.ts_offset_sync
      receive_shift_sync := by simpa only [hwf.state, hwf.agreed] using hS.receive_shift_sync
      pre_sync_clean := by
        simpa only [hwf.state, hwf.send, hwf.recv, hwf.recv_buffer, hwf.send_buffer, hwf.early,
          hwf.agreed] using hS.pre_sync_clean
      send_max_le_buf := by
        simpa only [hwf.state, hwf.send, textStart, hwf.send_buffer] using hS.send_max_le_buf
      slot_wf := by
        obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, _, _, _⟩ := hS.slot_wf
        refine ⟨by simpa only [hwf.recv_buffer] using r1,
          by simpa only [hwf.send_buffer] using r2,
          by simpa only [hwf.recv_buffer] using r3,
          by simpa only [hwf.send_buffer] using r4,
          by simpa only [hwf.early] using r5,
          by simpa only [hwf.sacked] using r6,
          by simpa only [TcpLayerSackInv.SackBoardInv, hwf.send, hwf.sacked] using r7,
          by simpa only [hwf.recv, hwf.recv_buffer, hwf.early] using r8,
          by simpa only [hwf.ack_delay_ms] using r9,
          by simpa only [hwf.settings, hwf.challenge] using r10,
          by simpa only [hwf.keep_alive_ms] using r11,
          by simpa only [hwf.user_timeout_ms] using r12,
          by simpa only [hwf.idle, hwf.keep_alive_ms, hwf.user_timeout_ms] using r13,
          fun hc => absurd (hwf.state.symm.trans hc) hlive,
          fun hl => absurd (hwf.state.symm.trans hl) (ne_listen_of_ft hft),
          fun _ => by
            simp only [hwf.send, hwf.rtt, hwf.rtt_config, hwf.now, hwf.congestion,
              hwf.cc, hwf.agreed, hwf.recv, hwf.send_buffer,
              hwf.recv_buffer, hwf.last_heard, hwf.outstanding_since, hunaSinceEq, hprobeSinceEq]
            refine ⟨h1, hiss, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
              hrttBnd, hrtoLo, hrtoHi, hkeepFromNow, hus.trans hle, houtS.trans hle,
              hlastH.trans hle,
              by simpa only [TxChecksumAndMtuOk, hwf.ends, hwf.tx_base_sum, hwf.tx_max_len] using hchk,
              hcw, by simpa only [textStart, hwf.send, hwf.send_buffer] using hfin,
              hrecvR, hps.imp id (fun h0 => h0.trans hle), inc', hlast', hrm1',
              by rw [hwf.generation]; exact hgen⟩⟩
      reopen_saved_sync := fun inc1 ha htw' => by
        obtain rfl := hcur inc1 ha
        rw [hwf.reopen] at htw'
        obtain ⟨b1, b2, sv, pre0, prev, hs, hc, hb, hbSeat⟩ := hS.reopen_saved_sync inc hact0 htw'
        have hpre : pre = pre0 ++ [prev] := List.append_inj_left' (by rw [← hcs, hc]; simp) rfl
        refine ⟨hwf.state.trans b1, b2, sv, pre0, prev, by rw [hwf.reopen]; exact hs,
          by rw [hid]; simp [cs', TcpLayerTopTimersTickReads.csAppend,
            TcpLayerTopTimersTickReads.extendMany, inc', Inc.appendOwn, hpre], ?_, TcpLayerTopInv.ReopenSeatIss.of_eqs hbSeat hwf.send hwf.reopen hisn1⟩
        rw [hwf.settings, hwf.reopen, hwf.ends, hwf.recv_buffer, hwf.now]
        exact reopenBody_now_mono (reopenBody_backoff clk.val none false na rep hb) hle
      rto_floor := fun _ _ hne => hrtoFloor hne
      persist_floor := fun _ _ hne => hpersFloor hne
      persist_at_una := fun _ _ => hpersAtUna
      time_wait_exact := fun _ _ htw' => absurd (hwf.state.symm.trans htw') hntw
      time_wait_only := fun _ => by
        change row1.timers.time_wait = seq.FAR ∧ row1.tw_at_far = false
        rw [hwf.timers_time_wait, hwf.tw_at_far]; exact hS.time_wait_only hntw
      user_timeout_valid := hidleBounds.1
      idle_positive_and_eligible := hidleBounds.2.1
      idle_deadlines_exact := hidleBounds.2.2
      rtt_min_floor := by simpa only [hwf.rtt_config] using hS.rtt_min_floor
      timers_wake_eq := hwf.timers_wake_eq
      owed_conn_replies := fun _ _ _ => howed
      active_open_syn_due := fun _ _ _ _ => Or.inl howed
      ack_deadline_armed := fun inc1 idx rx ha hrx hneed hnoAck => by
        obtain rfl := hcur inc1 ha
        rw [hproto'] at hrx hneed hnoAck
        obtain ⟨c1, c2, c3, hd⟩ := hS.ack_deadline_armed inc idx rx hact0 hrx hneed hnoAck
        refine ⟨by rw [hwf.state]; exact c1, by rw [hwf.state]; exact c2,
          by rw [hwf.state]; exact c3, ?_⟩
        rcases hd with ⟨ho, _⟩ | ⟨ho, _, _⟩ | ⟨hfinA, hdeadA⟩
        · exact Or.inl ⟨hwf.ack_owed_mono ho, hwf.owes⟩
        · exact Or.inl ⟨hwf.ack_owed_mono ho, hwf.owes⟩
        · rcases hwf.timers_ack_cases with hfar | hsame
          · have hackTrue : row1.ack_owed = true := by
              split at hack
              · rw [hrow1Eq]; exact hack.1
              · exfalso
                have h1 : row1.timers.ack = row.timers.ack := by
                  have hreadyAck : ready.timers.ack = row.timers.ack := by
                    rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
                  have hmarkedAck : marked.timers.ack = row.timers.ack := by
                    by_cases h1c : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
                    · dsimp only [marked]; rw [hiteL _ _ _ h1c]; exact hreadyAck
                    · dsimp only [marked]; rw [hiteR _ _ _ h1c]; exact hreadyAck
                  rw [hrow1Eq]; refine hack.2.trans ?_
                  rcases hidleCases with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;> exact hmarkedAck
                exact hfinA (h1.symm.trans hfar)
            exact Or.inl ⟨hackTrue, hwf.owes⟩
          · exact Or.inr (Or.inr ⟨hsame.symm ▸ hfinA, hsame.symm ▸ hdeadA⟩)
      unacked_rto_armed := fun inc1 t0 ha heo => by
        obtain rfl := hcur inc1 ha
        rw [hproto'] at heo
        change earliestOutstanding inc.agreed inc.proto = some t0 at heo
        have := TcpLayerTopTimersTickEcnRfc.earliestOutstanding_none hm0 hft hiss huna
        rw [this] at heo; cases heo
      unacked_retransmit_armed := fun _ _ hlt => by
        rw [hwf.send, huna] at hlt
        exact (Nat.lt_irrefl _ hlt).elim
      zwp_armed := fun _ _ _ _ _ => ⟨fun _ => Or.inl howed, fun _ => Or.inl howed⟩
      fin_queued_progress := fun _ _ _ => Or.inl howed
      fin_queued_ready := fun _ _ _ _ _ => howed
      unsent_progress := fun _ _ _ _ _ _ => Or.inl howed
      pending_reset_tracked := fun _ => hwf.owes
      pending_report_pullable := fun inc1 ha hnot => by
        obtain rfl := hcur inc1 ha
        exact (hnot hno').elim }
  let installed : Tcp M Bf Rn Rw Ow := raiseFlags row1 { s with rows := back (some row1) }
  have hup := TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := row1) hmut
  have hatNow := TcpLayerTopTimersTickShared.at_of_time_list (tcpHostForm config.receive_bytes key) htime
  have hownEs : ∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e :=
    fun e he => ⟨(hsilent e he).1, (hsilent e he).2.1⟩
  have framed := TcpLayerTopTimersTickFrameLog.rel_of_slot_update_log
    (recordsFit := fun records => records = cs')
    hRel hslot hup TcpLayerTopTimersTickHost.raiseFlags_ro TcpLayerTopTimersTickHost.raiseFlags_ao
    hwf.generation hwf.ends hwf.bound hwf.reset hlive (Or.inl hwf.state)
    (fun _ hb => ⟨hlive, by
      have hbit : (row1.cold_mask.val &&& conn.COLD_DEFERRED.val) =
          (row.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
        rw [hwf.cold_mask]; exact hcmMarked.2
      rwa [← hbit]⟩)
    hhost (closeEvs_no_wire_close_of_close hE) hxopen hxtime hsilent htime howed hprs hpend'
    hR hRows oldNotBefore oldDue (by
      intro _
      refine ⟨cs', inc', hR',
        (fun n hn => by simp only [cs', TcpLayerTopTimersTickReads.csAppend, nm]; exact ite_eq_right hn),
        (fun c hc => by
          simp only [cs', TcpLayerTopTimersTickReads.csAppend, nm,
            TcpLayerTopTimersTickReads.extendMany] at hc
          rw [hcs, List.dropLast_concat]
          rcases List.mem_append.1 hc with hc | hc
          · exact Or.inl hc
          · exact Or.inr (List.mem_singleton.1 hc)),
        hRows.reopen_no_syn_data nm hnm inc hmem,
        (fun hli => by
          have hended := TcpLayerTopTimersTickEcnShape.ended_of_nextStart_listen inc'.toConn hli
          change TcpProtoSpec.ended inc'.proto = true at hended
          rw [hproto', hm0.not_ended] at hended; cases hended),
        (by rw [hproto']; exact hRows.all_syns_ws nm hnm inc hmem),
        hslot1,
        (fun hcl => absurd (hwf.state.symm.trans hcl) hlive),
        (fun _ => hrm1), rfl⟩)
  obtain ⟨keptRel, _, reads', rows', nb', due', off, rfl⟩ := framed
  have hstep : TcpLayerTopFrameHost.SlotStep mem laws s installed cs cs' l es clk.val
      at_ row row1 pre inc inc' :=
    { slot := hslot
      at_row := hup.at_row
      count := hup.count
      other := hup.other
      generation_eq := hwf.generation
      cs_nm := hcs
      cs'_nm := by
        simp [cs', TcpLayerTopTimersTickReads.csAppend, nm,
          TcpLayerTopTimersTickReads.extendMany, inc', Inc.appendOwn]
      cs'_other := fun n hn => by simp only [cs', TcpLayerTopTimersTickReads.csAppend, nm]; exact ite_eq_right hn
      start_eq := rfl
      pair_eq := rfl
      carried_eq := rfl
      agreed_eq := rfl
      match0 := hm0
      quiet := fun h0 hh0 => by
        rw [hhost] at hh0
        obtain ⟨tg, htg, rfl⟩ := List.mem_map.1 hh0
        exact ⟨tg, rfl, hxopen tg htg, hxtime tg htg⟩
      clk_le := by rw [hup.clock]
      reports_owed := TcpLayerTopTimersTickHost.raiseFlags_ro }
  have onTime' : OnTime (tcpHostForm config.receive_bytes key) l es clk.val clk.val :=
    (onTime_backoff_of_step hRel hR hRows keptRel reads' rows' hstep hup.clock hlive hwf.state
      (reduced := false) (by simpa only [cwOpt, List.append_nil] using hproto') hatNow hownEs
      (fun _ found _ feedback same => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.1 found
        cases x <;> simp [closeEv] at same)).2.2
  have hnoLis : backToListen row.state row1.state = false := by
    rw [hwf.state]; rcases open_cases hopen with hs | hs | hs | hs <;> simp [backToListen, hs]
  have hclF_st : TcpLayerTopTimersTickTake.stateClosed row1.state = false := by
    rw [hwf.state]; rcases open_cases hopen with hs | hs | hs | hs <;>
      simp [TcpLayerTopTimersTickTake.stateClosed, hs]
  have selected := tick_row_for_take_spec mem s at_ clk row row1 back hmut hdispatch
  rw [hnoLis, hclF_st] at selected
  simp only [Bool.false_eq_true, ↓reduceIte] at selected
  have hpair_tick := ok_inj (htick.symm.trans selected)
  have hclF : closed = false := (Prod.mk.inj hpair_tick).1
  have hafterInst : after = installed := (Prod.mk.inj hpair_tick).2
  subst hclF hafterInst
  have hslot_after : SlotSome mem installed at_ row1 := by
    obtain ⟨n, hn, hlt, _⟩ := hslot
    obtain ⟨_, srd⟩ := laws.rows.2.1 s.rows at_ row back hmut row1
    exact ⟨n, hup.count.trans hn, hlt, by
      change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row1)) at_ = ok (some row1)
      rw [srd]; simp⟩
  have hrtoCountAfter : row1.retrans.retransmissions.val =
      min (retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired clk.val])
        (UInt32.ofNat row.send.una.val)) U8.max := by
    obtain ⟨_, _, _, _, hcntAfter⟩ :=
      deferred_rtoStallSince_and_count (now := clk) hm0 hft hntw hiss huna hdef hrec horig htr0
        armed
    have hrtoEqCnt : rtoExpiryCount ready = rtoExpiryCount row := by
      unfold rtoExpiryCount
      have hrs : ready.send = row.send := by
        rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
      have hrr : ready.retrans = row.retrans := hreadyRet
      have hrp : ready.incarnation.probe_answered = row.incarnation.probe_answered := by
        rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
      simp only [hrs, hrr, hrp]
    rw [← hcntAfter, hwf.retrans]
    by_cases h1c : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
    · dsimp only [marked]; rw [hiteL _ _ _ h1c]; exact congrArg UScalar.val hrtoEqCnt
    · dsimp only [marked]; rw [hiteR _ _ _ h1c]; exact congrArg UScalar.val hrtoEqCnt
  have hfh1 : row1.retrans.first_handoff = .Deferred := by
    rw [hwf.retrans]
    by_cases h1c : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
    · dsimp only [marked]; rw [hiteL _ _ _ h1c]; change ready.retrans.first_handoff = _; rw [hreadyRet]; exact hdef
    · dsimp only [marked]; rw [hiteR _ _ _ h1c]; change ready.retrans.first_handoff = _; rw [hreadyRet]; exact hdef
  have hus1 : row1.retrans.una_since = row.retrans.una_since := by
    rw [hwf.retrans]
    by_cases h1c : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
    · dsimp only [marked]; rw [hiteL _ _ _ h1c]; change ready.retrans.una_since = _; rw [hreadyRet]
    · dsimp only [marked]; rw [hiteR _ _ _ h1c]; change ready.retrans.una_since = _; rw [hreadyRet]
  have hprobe_seen1 : row1.retrans.probe_seen = row.retrans.probe_seen := by
    rw [hwf.retrans]
    by_cases h1c : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
    · dsimp only [marked]; rw [hiteL _ _ _ h1c]; change ready.retrans.probe_seen = _; rw [hreadyRet]
    · dsimp only [marked]; rw [hiteR _ _ _ h1c]; change ready.retrans.probe_seen = _; rw [hreadyRet]
  have hprobe_since1 : row1.retrans.probe_since = row.retrans.probe_since := by
    rw [hwf.retrans]
    by_cases h1c : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
    · dsimp only [marked]; rw [hiteL _ _ _ h1c]; change ready.retrans.probe_since = _; rw [hreadyRet]
    · dsimp only [marked]; rw [hiteR _ _ _ h1c]; change ready.retrans.probe_since = _; rw [hreadyRet]
  have hlast_send1 : row1.incarnation.last_send = row.incarnation.last_send := by
    have hreadyLastSend : ready.incarnation.last_send = row.incarnation.last_send := by
      rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
    have hmarkedLastSend : marked.incarnation.last_send = row.incarnation.last_send := by
      by_cases h1c : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
      · dsimp only [marked]; rw [hiteL _ _ _ h1c]; exact hreadyLastSend
      · dsimp only [marked]; rw [hiteR _ _ _ h1c]; exact hreadyLastSend
    rcases hidleCases with ⟨_, hrtoB⟩ | ⟨_, _, _, _, _, _, hrtoB⟩ <;>
      rw [hrow1Eq, hrtoB] <;> exact hmarkedLastSend
  have hest1 : (RttProofs.tcp row1.rtt).estimate = (RttProofs.tcp row.rtt).estimate := by
    have hrtt1 : row1.rtt = rowRto.rtt := by rw [hrow1Eq]
    have hrttReady : ready.rtt = row.rtt := by
      rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
    rw [hrtt1, hest_rto, hrttReady]
  have hmss12 : row1.congestion.mss = row.congestion.mss := by rw [hwf.congestion]
  have hrep_eq : (row.reports.pending || s.reports_owed) = s.reports_owed := by
    cases hs : s.reports_owed
    · simp [hRel.host_queue.reports_owed_sound hs at_ row hslot]
    · simp
  have hadv_eq : (row.retrans.negative_advice_owed || s.advice_owed) = s.advice_owed := by
    cases hs : s.advice_owed
    · simp [hRel.host_queue.advice_owed_sound hs at_ row hslot]
    · simp
  have hrowRec1 : RowRecords (runsLaw laws) row1 inc' :=
    rowRecords_open_deferred_backoff (s := s)
      (by rw [hrep_eq, hadv_eq]; exact hS : SlotInv laws config key cs l clk
        (row.reports.pending || s.reports_owed)
        (row.retrans.negative_advice_owed || s.advice_owed) at_ row)
      hm0 ⟨hrec, hRowsPlus.reads hslot hlast, hRowsPlus.path hslot hlast, hRowsPlus.sack hslot hlast⟩
      hopen huna hdef hle hwf hfh1 hus1 hrtoCountAfter hest1 hmss12 hprobe_seen1 hlast_send1
      hprobe_since1 hisn1 armed
  have hoffCs : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n := fun n hn => by
    simp only [cs', TcpLayerTopTimersTickReads.csAppend, nm]; exact ite_eq_right hn
  have hRecs1 : RecordsInv laws installed cs' :=
    recordsInv_of_slotUpdate hRecs hup hslot hoffCs (fun _ => by
      have hid := recordId_of_gen (i := at_) hwf.generation
      have hlast_nm : (cs' nm).getLast? = some inc' := by
        simp [cs', TcpLayerTopTimersTickReads.csAppend,
          TcpLayerTopTimersTickReads.extendMany, inc', Inc.appendOwn]
      exact ⟨fun c hc => by
        rw [hid, hlast_nm] at hc
        obtain rfl := Option.some.inj hc
        exact hrowRec1,
        SavedEst.of_not_synReceived (hwf.state ▸ isOpenDataState_ne_synReceived hopen)⟩)
  have hPlus1 : TcpTopInvPlus mem laws config key installed (l ++ es) h :=
    ⟨keptRel.kept, keptRel.clock_inv, keptRel.host_queue,
      ⟨cs', reads', ⟨rows', hRecs1⟩, nb', due'⟩, keptRel.no_wire_close, keptRel.open_first⟩
  have htickOut : TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key s l h at_ row clk false installed :=
    TcpLayerTopTimersTickRelOut.tick_row_out_of_due hslot hmut (Or.inl hdue) hdispatch (Or.inl hwf.state)
      ⟨es, keptRel, hatNow, hownEs⟩ htick
  exact ⟨rfl, htickOut, hslot_after, hwf.state, es, cs', hatNow, hownEs, onTime',
    hPlus1, reads', ⟨rows', hRecs1⟩, nb', due', hoffCs⟩

/-- Due open-data arrival tick threading `TcpTopInvPlus` on `clocked` through every
non-closing branch, or proving `closed = true` with `TcpTopRel`. -/
theorem open_data_due_tick_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row : conn.Conn Bf Rn}
    (H : TcpTopInvPlus mem laws config key s l h)
    (now : U64)
    (hslot : SlotSome mem s at_ row)
    (openRow : IsOpenDataState row.state)
    (due : row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake.val < seq.FAR.val)
    :
    let eff := effNow s now
    let clocked := stepped s now
    let clockEvents : List (CallsEv Msg) := if now > s.clock then [.clockTick now.val] else []
    ∃ closed after current tickEvents,
      Tcp.step_clock mem s now = ok (eff, clocked) ∧
      Tcp.tick_row_for_take mem clocked at_ eff = ok (closed, after) ∧
      TickFrame mem clocked after at_ ∧
      SlotSome mem after at_ current ∧
      (tcpHostForm config.receive_bytes key).At eff.val (clockEvents ++ tickEvents) ∧
      OnTime (tcpHostForm config.receive_bytes key) l (clockEvents ++ tickEvents) eff.val eff.val ∧
      ((closed = true ∧ current.state = .Closed ∧
          TcpTopRel mem laws config key after (l ++ (clockEvents ++ tickEvents)) h) ∨
        (closed = false ∧ current.state = row.state ∧
          TcpTopInvPlus mem laws config key after (l ++ (clockEvents ++ tickEvents)) h)) := by
  dsimp only
  set eff := effNow s now
  set clocked := stepped s now
  set clockEvents : List (CallsEv Msg) := if now > s.clock then [.clockTick now.val] else []
  have rel := H.toRel
  obtain ⟨cs, reads, rowsPlus, nb, dueBefore⟩ := H.witness
  have rows := rowsPlus.1
  have records := rowsPlus.2
  obtain ⟨stepClock, sameRowsS, sameClockS, clockTimeS, steppedRel, steppedReads, steppedRows,
    steppedNB, steppedDue, atClock, onTimeClock⟩ :=
    TcpLayerTopTimersReset.step_clock_rel_with_reads now rel reads rows nb dueBefore
  have steppedRec : RecordsInv laws clocked cs := recordsInv_of_rows_eq records sameRowsS
  have steppedRowsPlus : RowsInvPlus mem laws config key clocked cs (l ++ clockEvents) :=
    ⟨steppedRows, steppedRec⟩
  have deferredInputs : DeferredHostInputs mem clocked cs :=
    TcpLayerTopTimersTickResidual.deferredHostInputs_of_rowsInvPlus steppedReads steppedRowsPlus
  have steppedSlot : SlotSome mem clocked at_ row := by
    unfold SlotSome; rw [show clocked.rows = s.rows from sameRowsS]; exact hslot
  have dueAtClock : TcpLayerTopTimersTickEarly.TickDue row clocked.clock := by
    rw [show clocked.clock = eff from sameClockS]; exact Or.inl due
  have inv := slotInv_of_invs steppedRel.clock_inv steppedRel.host_queue
    steppedRows steppedNB steppedDue steppedSlot
  obtain ⟨_, back, closed, after, _, _, htick0, _⟩ :=
    TcpLayerTopTimersTickRelCalm.tick_row_for_take_due_exists clocked clocked.clock inv
      steppedSlot dueAtClock
  have htick : Tcp.tick_row_for_take mem clocked at_ eff = ok (closed, after) := by
    rw [← show clocked.clock = eff from sameClockS]; exact htick0
  have hft : HasFourTuple row.state := open_four openRow
  have hntw : row.state ≠ .TimeWait := isOpenDataState_ne_timeWait openRow
  have hlive : row.state ≠ .Closed := ne_closed_of_ft hft
  have hnotTw : ¬ TcpLayerTopTimersTickReturnRun.TwDue row clocked.clock := fun htw => hntw htw.1
  have hnotSr : row.state ≠ .SynReceived := isOpenDataState_ne_synReceived openRow
  have hdirect : ¬ (row.state = .SynReceived ∧
      ((row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true) ∨
        row.opened = conn.Opened.Passive)) := fun h => hnotSr h.1
  have hdueClock : row.timers.wake.val ≤ clocked.clock.val ∧ row.timers.wake.val < seq.FAR.val := by
    rw [show clocked.clock = eff from sameClockS]; exact due
  have hnow_le : row.now.val ≤ clocked.clock.val := steppedRel.clock_inv.row_now_le at_ row steppedSlot
  have hbumped_now : (if clocked.clock > row.now then clocked.clock else row.now) = clocked.clock := by
    split
    · rfl
    · rename_i hng
      have hnotlt : ¬ (row.now.val < clocked.clock.val) := hng
      exact UScalar.eq_of_val_eq (by omega)
  have hAtMerge : ∀ {events : List (CallsEv Msg)},
      (tcpHostForm config.receive_bytes key).At clocked.clock.val events →
      (tcpHostForm config.receive_bytes key).At eff.val (clockEvents ++ events) := by
    intro events hat e he t ht
    rcases List.mem_append.1 he with hc | htv
    · rw [← clockTimeS] at atClock; exact atClock e hc t ht
    · exact (hat e htv t ht).trans (congrArg UScalar.val sameClockS)
  have hOTMerge : ∀ {events : List (CallsEv Msg)},
      OnTime (tcpHostForm config.receive_bytes key) (l ++ clockEvents) events
        clocked.clock.val clocked.clock.val →
      OnTime (tcpHostForm config.receive_bytes key) l (clockEvents ++ events) eff.val eff.val := by
    intro events hot hrec
    rw [← clockTimeS] at onTimeClock
    have hot' : OnTime (tcpHostForm config.receive_bytes key) (l ++ clockEvents) events eff.val eff.val := by
      simpa only [show clocked.clock.val = eff.val from congrArg UScalar.val sameClockS] using hot
    simpa only [List.append_assoc] using hot' (onTimeClock hrec)
  have finishClosed : ∀ {events : List (CallsEv Msg)},
      TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key clocked (l ++ clockEvents) h
        at_ row clocked.clock closed after →
      TcpTopRel mem laws config key after ((l ++ clockEvents) ++ events) h →
      (tcpHostForm config.receive_bytes key).At clocked.clock.val events →
      OnTime (tcpHostForm config.receive_bytes key) (l ++ clockEvents) events
        clocked.clock.val clocked.clock.val →
      closed = true →
      ∃ closed after current tickEvents,
        Tcp.step_clock mem s now = ok (eff, clocked) ∧
        Tcp.tick_row_for_take mem clocked at_ eff = ok (closed, after) ∧
        TickFrame mem clocked after at_ ∧
        SlotSome mem after at_ current ∧
        (tcpHostForm config.receive_bytes key).At eff.val (clockEvents ++ tickEvents) ∧
        OnTime (tcpHostForm config.receive_bytes key) l (clockEvents ++ tickEvents) eff.val eff.val ∧
        ((closed = true ∧ current.state = .Closed ∧
            TcpTopRel mem laws config key after (l ++ (clockEvents ++ tickEvents)) h) ∨
          (closed = false ∧ current.state = row.state ∧
            TcpTopInvPlus mem laws config key after (l ++ (clockEvents ++ tickEvents)) h)) := by
    intro events outRel hrelAfter hatEv hotEv hclT
    obtain ⟨_, _, _, _, frame, _, current, curSlot, isCl, _⟩ := outRel
    subst closed
    exact ⟨true, after, current, events, stepClock, htick, frame, curSlot,
      hAtMerge hatEv, hOTMerge hotEv,
      Or.inl ⟨rfl, isCl.mp rfl, by simpa only [List.append_assoc] using hrelAfter⟩⟩
  have hlast_ex : ∃ inc, (cs (slotRecordId at_ row)).getLast? = some inc := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      inc0, hlast0, _, _⟩ := (steppedRows.slot_wf at_ row steppedSlot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
    exact ⟨inc0, hlast0⟩
  obtain ⟨inc, hlast⟩ := hlast_ex
  obtain ⟨init, hcs_eq⟩ := List.getLast?_eq_some_iff.1 hlast
  have hrec0 : RowRecords (runsLaw laws) row inc :=
    ⟨steppedRowsPlus.recovery steppedSlot hlast, steppedRowsPlus.reads steppedSlot hlast,
      steppedRowsPlus.path steppedSlot hlast, steppedRowsPlus.sack steppedSlot hlast⟩
  have hrm0 : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ clockEvents) (slotRecordId at_ row) row inc := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      inc0, hlast0, hm0, _⟩ := (steppedRows.slot_wf at_ row steppedSlot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
    rw [hlast] at hlast0; obtain rfl := Option.some.inj hlast0
    exact hm0
  obtain ⟨_, backC, hrdC, hmutC⟩ := laws.rows.1 clocked.rows at_
  have hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut clocked.rows at_ =
      ok (some row, backC) := by
    obtain ⟨_, _, _, hsrd⟩ := steppedSlot
    rw [hrdC] at hsrd
    obtain rfl := ok_inj hsrd
    exact hmutC
  obtain ⟨row1, hrun0⟩ := TcpLayerTopTimersTickRelCalm.output_tick_exists
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    clocked.clock inv hft
  have hrun_bumped : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if clocked.clock > row.now then clocked.clock else row.now }
      clocked.clock = ok row1 :=
    (TcpLayerTopTimersTickHost.output_tick_bumped _ _ _ _ row clocked.clock).trans hrun0
  have hdispatch : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row clocked.clock row1 := by
    unfold TickRun; dsimp only; rw [ite_eq_left (Or.inl hdueClock)]; exact hrun_bumped
  have hclosed_iff_eq : row1.state = .Closed → closed = true := by
    intro hcl1
    have hnoLis : backToListen row.state row1.state = false := by
      rw [hcl1]; cases row.state <;> rfl
    have hcl1' : TcpLayerTopTimersTickTake.stateClosed row1.state = true := by
      rw [hcl1]; rfl
    have hsel := tick_row_for_take_spec mem clocked at_ clocked.clock row row1 backC hmut hdispatch
    rw [hnoLis, hcl1'] at hsel
    simp only [Bool.false_eq_true, ↓reduceIte] at hsel
    exact (Prod.mk.inj (ok_inj (htick0.symm.trans hsel))).1
  have finishKept : ∀ {events : List (CallsEv Msg)} {cs' : Nat → List (Inc Msg)},
      closed = false →
      TickFrame mem clocked after at_ →
      SlotSome mem after at_ row1 →
      row1.state = row.state →
      (tcpHostForm config.receive_bytes key).At clocked.clock.val events →
      OnTime (tcpHostForm config.receive_bytes key) (l ++ clockEvents) events
        clocked.clock.val clocked.clock.val →
      TcpTopInvPlus mem laws config key after ((l ++ clockEvents) ++ events) h →
      ∃ closed after current tickEvents,
        Tcp.step_clock mem s now = ok (eff, clocked) ∧
        Tcp.tick_row_for_take mem clocked at_ eff = ok (closed, after) ∧
        TickFrame mem clocked after at_ ∧
        SlotSome mem after at_ current ∧
        (tcpHostForm config.receive_bytes key).At eff.val (clockEvents ++ tickEvents) ∧
        OnTime (tcpHostForm config.receive_bytes key) l (clockEvents ++ tickEvents) eff.val eff.val ∧
        ((closed = true ∧ current.state = .Closed ∧
            TcpTopRel mem laws config key after (l ++ (clockEvents ++ tickEvents)) h) ∨
          (closed = false ∧ current.state = row.state ∧
            TcpTopInvPlus mem laws config key after (l ++ (clockEvents ++ tickEvents)) h)) := by
    intro events cs' hclF frame curSlot hstEq hatEv hotEv hplusAfter
    subst hclF
    exact ⟨false, after, row1, events, stepClock, htick, frame, curSlot,
      hAtMerge hatEv, hOTMerge hotEv,
      Or.inr ⟨rfl, hstEq, by simpa only [List.append_assoc] using hplusAfter⟩⟩
  by_cases hidle : (row.user_timeout_at.val ≤ clocked.clock.val ∧ row.user_timeout_at.val < seq.FAR.val) ∨
      TcpLayerTopTimersTickRow.idleUtAtFar row clocked.clock
  · obtain ⟨_, _, _, _, _, _, hrow1_cl, _, _, _, _, _, _, _, _⟩ :=
      TcpLayerTopTimersTickCloseIdle.tick_row_idle_rel_with_timing
        steppedRel steppedReads steppedRows steppedNB steppedDue rfl steppedSlot hmut
        hrun_bumped hdueClock hnotTw hidle
    obtain ⟨out, events, hrelAfter, hatEv, _, _, _, _, _, _, _, hotEv⟩ :=
      TcpLayerTopTimersTickCloseIdle.tick_row_out_close_with_timing
        steppedReads steppedRows steppedNB steppedDue steppedRel rfl steppedSlot
        (Or.inr ⟨hdueClock, hnotTw, hidle⟩) htick0
    exact finishClosed out hrelAfter hatEv hotEv (hclosed_iff_eq hrow1_cl)
  · have hnoIdle : IdleNoClose row clocked.clock := by
      simpa [IdleNoClose, TcpLayerTopTimersTickRow.idleUtAtFar, not_or] using hidle
    by_cases hretDue : row.timers.retransmit.val ≤ clocked.clock.val ∧
        row.timers.retransmit.val < seq.FAR.val
    · by_cases hout : row.send.una.val < row.send.max.val
      · by_cases hr2 : RtoR2Hit row clocked.clock
        · have hinputs := TcpLayerTopTimersTickRecordInputs.tickRecordInputsCs_of_rowsInvPlus
            (clk := clocked.clock) steppedRel steppedReads steppedRowsPlus steppedSlot
          have hretry := (hinputs.2.1 hft hout hr2).2
          obtain ⟨_, _, _, _, _, _, hrow1_cl, _, _, _, _, _, _, _, _⟩ :=
            TcpLayerTopTimersTickCloseR2.tick_row_r2_rel_with_timing_cs
              steppedRel steppedReads steppedRows steppedNB steppedDue rfl steppedSlot hmut
              hrun_bumped hdueClock hnoIdle hretDue hout hr2 hretry hdirect
          obtain ⟨out, events, hrelAfter, hatEv, _, _, _, _, _, _, _, hotEv⟩ :=
            TcpLayerTopTimersTickCloseR2.tick_row_out_r2_with_timing_cs
              steppedReads steppedRows steppedNB steppedDue steppedRel rfl steppedSlot
              hdueClock hnoIdle hretDue hout hr2 hretry hdirect htick0
          exact finishClosed out hrelAfter hatEv hotEv (hclosed_iff_eq hrow1_cl)
        · -- `TickRtoBackoff`
          have hbr : TickRtoBackoff row clocked.clock :=
            ⟨hnotTw, hdueClock, hnoIdle, hretDue, hout, hr2⟩
          have hinputs := TcpLayerTopTimersTickRecordInputs.tickRecordInputsCs_of_rowsInvPlus
            (clk := clocked.clock) steppedRel steppedReads steppedRowsPlus steppedSlot
          obtain ⟨hres, hretry⟩ := hinputs.1 hbr init inc hcs_eq
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, wfF⟩ := inv.slot_wf
          obtain ⟨_, hiss, _, _, _, hflight, _⟩ := wfF hft
          let nm := slotRecordId at_ row
          let es := rtoEntries inc row row1.congestion clocked.clock
          let evs := es.map (closeEv nm inc.pair)
          let tags := es.map (TcpLayerTopTimersTickReads.tickTag inc.pair)
          let afterInc := Inc.appendOwn inc (es.map Ev.entry)
          let records := TcpLayerTopTimersTickReads.csAppend cs nm init inc (es.map Ev.entry)
          let installed : Tcp M Bf Rn Rw Ow :=
            TcpLayerTopTimersTickTake.raiseFlags row1 { clocked with rows := backC (some row1) }
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
            congestion, _, fields, _, _, keptParts⟩ :=
            tick_rto_shape mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst inv rfl hbr hrun0
          have hst1 : row1.state = row.state := keptParts .state (by decide)
          have hnamed : nm ∈ names (toHostLog (l ++ clockEvents)) := hrm0.in_names
          have hmember : inc ∈ cs nm := by rw [hcs_eq]; simp
          have hvalid : inc.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig :=
            (steppedReads.1 nm hnamed).2.2.2.2.2.2.2.2 inc hmember
          have hsamples : RttSamplesOk inc.agreed (entries inc.log) := by
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, sampleRule, _⟩ := hvalid
            exact sampleRule
          have holdTimes := steppedRel.clock_inv.host_time_le
          have htimed := TcpLayerTopTimersTickShared.ev_time_le_of_recReads (steppedReads.1 nm hnamed)
            (fun ev found ta eq => holdTimes _ (TcpLayerTopRecoverable.mem_subLog found) ta eq)
            inc hmember
          have hresent := resent_by_timer_of_range hrm0 hft hiss hout hflight hres
          have hepisode : established inc.agreed inc.proto = true → row.congestion.recovery = .Fast →
              row.send.max.val + max row.send_cold.loss_flight.val 1 -
                (row.congestion.recover.val + 1) < 2147483648 := fun opened fast =>
            TcpLayerTopDataCong.episode_span_of_saved_flight hrm0 hft opened hflight
              (saved_flight_from_log hrm0 hvalid hft opened fast) fast
          have hhist : established inc.agreed inc.proto = true → rowAvoidanceHistory row1 afterInc := by
            intro opened
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, prior⟩ := hrm0.cong_sync hft opened
            exact rowAvoidanceHistory_backoff row row1 inc clocked.clock.val
              (rtoCong inc row row1.congestion) (!rtoZwp row && ectEver inc.proto)
              (rtoR1Hit row clocked.clock) (rtoR1Report row clocked.clock)
              prior.2.1 (keptParts .sendUna (by decide)) (keptParts .sendMax (by decide))
              congestion.2.2.2.2.1
          obtain ⟨hvalidAfter, _, hmatchAfter, containsAfter⟩ :=
            row_matches_backoff inv hrm0 hbr hrun0 hsamples hvalid htimed hresent hretry
              hepisode hhist
          have hhostRead : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
              (toHostLog ((l ++ clockEvents) ++ evs)) records :=
            host_reads_backoff steppedReads hnamed hcs_eq holdTimes hrm0.not_ended hvalidAfter
          have hnoLis : backToListen row.state row1.state = false := by
            rw [hst1]; rcases open_cases openRow with hs | hs | hs | hs <;> simp [backToListen, hs]
          have hclF_st : TcpLayerTopTimersTickTake.stateClosed row1.state = false := by
            rw [hst1]; rcases open_cases openRow with hs | hs | hs | hs <;>
              simp [TcpLayerTopTimersTickTake.stateClosed, hs]
          have hsel := tick_row_for_take_spec mem clocked at_ clocked.clock row row1 backC hmut hdispatch
          rw [hnoLis, hclF_st] at hsel
          simp only [Bool.false_eq_true, ↓reduceIte] at hsel
          have hpair_tick := ok_inj (htick0.symm.trans hsel)
          have hclF : closed = false := (Prod.mk.inj hpair_tick).1
          have hafterEq : after = installed := (Prod.mk.inj hpair_tick).2
          have htickInst : Tcp.tick_row_for_take mem clocked at_ clocked.clock = ok (false, installed) := by
            rw [htick0, hclF, hafterEq]
          obtain ⟨_, hframe, curSlot, reportFlags, adviceFlags, step⟩ :=
            slot_step_backoff inv steppedSlot hmut hcs_eq hbr hrun0 htickInst
          have hup := TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := row1) hmut
          have hgoodSlot := slot_inv_backoff inv hbr hrun0 reportFlags adviceFlags step hmatchAfter
          obtain ⟨_, _, _, hpending, _⟩ := steppedRel.host_queue.pending_reports_match
          obtain ⟨hpendingAfter, hreportsAfter⟩ := backoff_reports fields (hpending at_ row steppedSlot)
          have hfacts : ∀ e ∈ es,
              let x := closeEv nm inc.pair e
              let tag := TcpLayerTopTimersTickReads.tickTag inc.pair e
              x.below = [] ∧ x.above = [] ∧ x.up = [] ∧ x.down = [] ∧
              x.time = some clocked.clock.val ∧ tag.ev.isOpen = false ∧
              tag.ev.time = some clocked.clock.val ∧ ∀ owed, owedStep owed x = some owed := by
            intro e found
            change e ∈ rtoEntries inc row row1.congestion clocked.clock at found
            rcases mem_backoff found with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;>
              exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
          have hquiet : ∀ x ∈ evs,
              x.below = [] ∧ x.above = [] ∧ x.up = [] ∧ x.down = [] ∧
              x.time = some clocked.clock.val ∧ ∀ owed, owedStep owed x = some owed := by
            intro x found
            obtain ⟨entry, member, rfl⟩ := (List.mem_map (f := closeEv nm inc.pair)).1 found
            obtain ⟨a, b0, c0, d0, time, _, _, owed⟩ := hfacts entry member
            exact ⟨a, b0, c0, d0, time, owed⟩
          have htagQuiet : ∀ x ∈ tags, x.ev.isOpen = false ∧ x.ev.time = some clocked.clock.val := by
            intro x found
            obtain ⟨entry, member, rfl⟩ :=
              (List.mem_map (f := TcpLayerTopTimersTickReads.tickTag inc.pair)).1 found
            obtain ⟨_, _, _, _, _, openCall, time, _⟩ := hfacts entry member
            exact ⟨openCall, time⟩
          have hlogEq : afterInc.proto = cwOpt (!rtoZwp row && ectEver inc.proto) clocked.clock.val inc.proto := by
            change proj (entries (Inc.appendOwn inc ((rtoEntries inc row row1.congestion clocked.clock).map Ev.entry)).log) = _
            rw [appendOwn_entries, entries_map_entry, rtoEntries, proj_backoff]
            rfl
          have hframed : TcpTopRel mem laws config key installed ((l ++ clockEvents) ++ evs) h ∧
              ∃ cs',
                HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
                  (toHostLog ((l ++ clockEvents) ++ evs)) cs' ∧
                RowsInv mem laws config key installed cs' ((l ++ clockEvents) ++ evs) ∧
                NotBeforeInv mem laws installed cs' ((l ++ clockEvents) ++ evs) ∧
                DueInv mem laws installed cs' ((l ++ clockEvents) ++ evs) ∧
                (∀ n, n ≠ nm → cs' n = cs n) ∧ cs' = records := by
            refine TcpLayerTopTimersTickFrameLog.rel_of_slot_update_log (xs := tags)
              (recordsFit := fun cs' => cs' = records) steppedRel steppedSlot hup
              TcpLayerTopTimersTickHost.raiseFlags_ro TcpLayerTopTimersTickHost.raiseFlags_ao
              fields.generation_eq (keptParts .ends (by decide)) (keptParts .bound (by decide))
              fields.reset_eq hlive (Or.inl hst1)
              (fun _ bit => ⟨hlive, fields.deferred_eq ▸ bit⟩)
              (TcpLayerTopTimersTickCloseLog.toHostLog_closeEvs nm inc.pair es)
              (TcpLayerTopTimersTickCloseLog.closeEvs_no_wire_close (by
                intro e found _
                rcases mem_backoff found with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;>
                  intro equal <;> cases equal))
              (fun x found => (htagQuiet x found).1) (fun x found => (htagQuiet x found).2)
              (fun x found => by obtain ⟨a, b0, c0, d0, _⟩ := hquiet x found; exact ⟨a, b0, c0, d0⟩)
              (fun x found => (hquiet x found).2.2.2.2.1)
              (fun owed x found => (hquiet x found).2.2.2.2.2 owed)
              hreportsAfter hpendingAfter steppedReads steppedRows steppedNB steppedDue ?_
            intro _
            refine ⟨records, afterInc, hhostRead, step.cs'_other, ?_, ?_, ?_, ?_, hgoodSlot,
              (fun impossible => (hlive (hst1.symm.trans impossible)).elim), (fun _ => hmatchAfter), rfl⟩
            · intro c found
              have hinstLast : records nm = init ++ [afterInc] := step.cs'_nm
              rw [hinstLast] at found
              rw [hcs_eq, List.dropLast_concat]
              rcases List.mem_append.1 found with present | final
              · exact Or.inl present
              · exact Or.inr (List.mem_singleton.1 final)
            · exact steppedRows.reopen_no_syn_data nm hnamed inc hmember
            · intro listening
              have hended := TcpLayerTopTimersTickEcnShape.ended_of_nextStart_listen afterInc.toConn listening
              change TcpProtoSpec.ended afterInc.proto = true at hended
              rw [hlogEq, ended_cw, hrm0.not_ended] at hended
              cases hended
            · rw [hlogEq, crossingSyns_cw, ourSyns_cw, peerSyns_cw]
              exact steppedRows.all_syns_ws nm hnamed inc hmember
          obtain ⟨hrelAfter, _, hreads', hrows', hnb', hdue', hoff, rfl⟩ := hframed
          have hatEv : (tcpHostForm config.receive_bytes key).At clocked.clock.val evs :=
            TcpLayerTopTimersTickShared.at_of_time_list _ (fun x found => (hquiet x found).2.2.2.2.1)
          have hownEv : ∀ e ∈ evs, (tcpHostForm config.receive_bytes key).Own e :=
            fun x found => ⟨(hquiet x found).1, (hquiet x found).2.1⟩
          have hotEv : OnTime (tcpHostForm config.receive_bytes key) (l ++ clockEvents) evs
              clocked.clock.val clocked.clock.val :=
            (onTime_backoff_of_step steppedRel steppedReads steppedRows hrelAfter hreads' hrows' step
              hup.clock hlive hst1 hlogEq hatEv hownEv
              (fun _ found _ feedback same => by
                obtain ⟨x, _, rfl⟩ := List.mem_map.1 found
                cases x <;> simp [TcpLayerTopTimersTickCloseLog.closeEv] at same)).2.2
          have hrowRec1 := rowRecords_open_rto_backoff inv hrm0 hrec0 openRow hbr hrun0 hretry containsAfter
          have hRecs1 : RecordsInv laws installed records :=
            recordsInv_of_slotUpdate steppedRec hup steppedSlot hoff (fun _ => by
              dsimp only [records]
              rw [recordId_of_gen (i := at_) fields.generation_eq, step.cs'_nm]
              exact ⟨fun c hc => by
                simp only [List.getLast?_append, List.getLast?_singleton] at hc
                obtain rfl := Option.some.inj hc; exact hrowRec1,
                SavedEst.of_not_synReceived (hst1 ▸ isOpenDataState_ne_synReceived openRow)⟩)
          have hPlus1 : TcpTopInvPlus mem laws config key installed ((l ++ clockEvents) ++ evs) h :=
            ⟨hrelAfter.kept, hrelAfter.clock_inv, hrelAfter.host_queue,
              ⟨records, hreads', ⟨hrows', hRecs1⟩, hnb', hdue'⟩, hrelAfter.no_wire_close, hrelAfter.open_first⟩
          have curSlot' : SlotSome mem after at_ row1 := by rw [hafterEq]; exact curSlot
          have hframe' : TickFrame mem clocked after at_ := by rw [hafterEq]; exact hframe
          have hPlus1' : TcpTopInvPlus mem laws config key after ((l ++ clockEvents) ++ evs) h := by
            rw [hafterEq]; exact hPlus1
          exact finishKept (cs' := records) hclF hframe' curSlot' hst1 hatEv hotEv hPlus1'
      · -- `¬ row.send.una.val < row.send.max.val` -> `row.send.una = row.send.max`
        have huna : row.send.una = row.send.max := by
          have wfF := inv.slot_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
          have hsu := wfF.2.2.1
          have hsm := wfF.2.2.2.1
          exact UScalar.eq_of_val_eq (by omega)
        by_cases hecnHold : row.ecn.timer_hold = true
        · have hbrEcn : TickEcnRelease row clocked.clock :=
            ⟨hnotTw, hdueClock, hnoIdle.1, hretDue, hout, hecnHold⟩
          cases hfh : row.retrans.first_handoff with
          | None =>
            -- `TickEcnRelease` `.None`
            have noRetry : ∀ inc1, (cs (slotRecordId at_ row)).getLast? = some inc1 →
                earliestRtoPosition inc1.agreed (entries inc1.log) = none := by
              have hti := TcpLayerTopTimersTickRecordInputs.tickRecordInputsCs_of_rowsInvPlus
                (clk := clocked.clock) steppedRel steppedReads steppedRowsPlus steppedSlot
              exact hti.2.2 hbrEcn hfh
            obtain ⟨⟨events, hatEv, hownEv, hotEv, hrelAfter, cs', reads', rows', nb', due', off,
                pre, inc1, hcs1, hres1⟩, hgenEq, _, hstEq⟩ :=
              tick_row_ecn_release_rel_with_last steppedRel steppedReads steppedRows steppedNB steppedDue
                rfl steppedSlot hmut hbrEcn hfh noRetry hrun_bumped
            have hntw1 : row.state ≠ .TimeWait := hntw
            rcases hres1 with ⟨htw0, _⟩ | ⟨_, hcs_after⟩
            · exact absurd htw0 hntw1
            · rw [hcs_eq] at hcs1
              have hpre : pre = init ∧ inc1 = inc := by
                have hrev := congrArg List.reverse hcs1
                simp only [List.reverse_append, List.reverse_cons, List.reverse_nil,
                  List.nil_append, List.cons_append, List.cons.injEq] at hrev
                have hrev2 := congrArg List.reverse hrev.2
                simp only [List.reverse_reverse] at hrev2
                exact ⟨hrev2.symm, hrev.1.symm⟩
              obtain ⟨rfl, rfl⟩ := hpre
              have hnoLis : backToListen row.state row1.state = false := by
                rw [hstEq]; rcases open_cases openRow with hs | hs | hs | hs <;> simp [backToListen, hs]
              have hclF_st : TcpLayerTopTimersTickTake.stateClosed row1.state = false := by
                rw [hstEq]; rcases open_cases openRow with hs | hs | hs | hs <;>
                  simp [TcpLayerTopTimersTickTake.stateClosed, hs]
              have hsel := tick_row_for_take_spec mem clocked at_ clocked.clock row row1 backC hmut hdispatch
              rw [hnoLis, hclF_st] at hsel; simp only [Bool.false_eq_true, ↓reduceIte] at hsel
              have hpair_tick := ok_inj (htick0.symm.trans hsel)
              have hclF : closed = false := (Prod.mk.inj hpair_tick).1
              have hafterEq : after = raiseFlags row1 { clocked with rows := backC (some row1) } :=
                (Prod.mk.inj hpair_tick).2
              have hup := TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := row1) hmut
              have hup' : TcpLayerTopTimersTickFrame.SlotUpdate mem clocked after at_ row1 := by
                rw [hafterEq]; exact hup
              have curSlot : SlotSome mem after at_ row1 := by
                obtain ⟨n, hn, hlt, _⟩ := steppedSlot
                obtain ⟨_, srd⟩ := laws.rows.2.1 clocked.rows at_ row backC hmut row1
                rw [hafterEq]
                exact ⟨n, (hup.count.trans hn), hlt, by
                  change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (backC (some row1)) at_ = ok (some row1)
                  rw [srd]; simp⟩
              have hrowRec1 := rowRecords_open_ecn_release inv hrm0 hrec0 openRow hbrEcn hfh hrun0
              have hRecs1 : RecordsInv laws after cs' :=
                recordsInv_of_slotUpdate steppedRec hup' steppedSlot off (fun _ => by
                  have hid := recordId_of_gen (i := at_) hgenEq
                  have hlast_nm : (cs' (slotRecordId at_ row)).getLast? =
                      some (TcpLayerTopRecoverable.extendLast inc1 (.entry (.timerExpired clocked.clock.val))) := by
                    rw [hcs_after]; exact List.getLast?_concat
                  exact ⟨fun c hc => by
                    rw [hid, hlast_nm] at hc
                    obtain rfl := Option.some.inj hc
                    exact hrowRec1,
                    SavedEst.of_not_synReceived (hstEq ▸ isOpenDataState_ne_synReceived openRow)⟩)
              have hPlus1 : TcpTopInvPlus mem laws config key after ((l ++ clockEvents) ++ events) h := by
                rw [← hafterEq] at hrelAfter rows' nb' due'
                exact ⟨hrelAfter.kept, hrelAfter.clock_inv, hrelAfter.host_queue,
                  ⟨cs', reads', ⟨rows', hRecs1⟩, nb', due'⟩, hrelAfter.no_wire_close, hrelAfter.open_first⟩
              have hframe : TickFrame mem clocked after at_ := by
                rw [hafterEq]
                exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hup.count, hup.other⟩
              exact finishKept (cs' := cs') hclF hframe curSlot hstEq hatEv hotEv hPlus1
          | Deferred =>
            have hheld : TickHeldDeferred row clocked.clock := ⟨hbrEcn, hfh⟩
            by_cases hdead : DeferredDeadlineDue row clocked.clock
            · by_cases hr2 : RtoR2Hit row clocked.clock
              · have hinputsDef : DeferredHostInputs mem clocked cs :=
                  deferredInputs
                obtain ⟨out, events, hrelAfter, hatEv, _, _, _, _, _, _, _, hotEv⟩ :=
                  tick_deferred_heldExpiry_receipt steppedRel steppedReads steppedRows steppedNB steppedDue
                    steppedSlot ⟨hheld, hdead⟩ hinputsDef htick0
                have hclT : closed = true := by
                  obtain ⟨hft', _, huna', _, ready, rowRto, _, _, _, _,
                    hready, hrto, _, _, _, hafter'⟩ :=
                    tick_deferred_heldExpiry_shape inv rfl ⟨hheld, hdead⟩ hrun0
                  obtain ⟨_, _, _, _, _, _, hrI⟩ := TcpLayerTopTimersTickReturnRows.idleKept_eq hready.idle
                  have hmaxR : ready.send.max = ready.send.una := by
                    rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI] <;> exact huna'.symm
                  have hr2R : RtoR2Hit ready clocked.clock := by
                    unfold RtoR2Hit at hr2 ⊢
                    rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI] <;> exact hr2
                  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, a17, a18, a19, a20, _, _, _, _, _, a26, _⟩ :=
                    inv.slot_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft'
                  have ⟨hmssR, hcfgR, hvalR, hbndR, hloR, hhiR⟩ :
                      ready.congestion.mss.val ≤ 65535 ∧
                      ready.rtt_config = row.rtt_config ∧
                      (RttProofs.config ready.rtt_config).Valid ∧
                      (RttProofs.tcp ready.rtt).Bounded ∧ 1000 ≤ ready.rtt.rto.val ∧ ready.rtt.rto.val ≤ 60000 := by
                    rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI] <;>
                      exact ⟨a26.1, rfl, a17, a18, a19, a20⟩
                  obtain ⟨rtoOut, hrunOut, hcloseOut, _⟩ := TcpLayerTopTimersTickRto.retransmit_timeout_spec
                    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                    ready clocked.clock (by rw [hmaxR]) (by rw [hmaxR, Nat.sub_self]; decide)
                    hmssR (hcfgR.trans inv.rtt_min_floor.2) hvalR hbndR hloR hhiR
                  have hrtoEq : rowRto = rtoOut := ok_inj (hrto.symm.trans hrunOut)
                  have hdirectR : ¬ (ready.incarnation.state = .SynReceived ∧
                      ((ready.reopen.from_tw = true ∧ ready.reopen.saved.isSome = true) ∨
                        ready.incarnation.opened = conn.Opened.Passive)) := by
                    rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI] <;> exact hdirect
                  obtain ⟨_, _, hrs⟩ := (hcloseOut hr2R).2.2 hdirectR
                  have hclRto : rowRto.state = .Closed := by rw [hrtoEq, hrs]
                  have hcl1 : row1.state = .Closed := by rw [hafter', hclRto]
                  exact hclosed_iff_eq hcl1
                exact finishClosed out hrelAfter hatEv hotEv.1 hclT
              · obtain ⟨_, _, _, rowI, ready, rowRto, ack, ackAt, persist, wake,
                  hready, hrtoRun, hack, hpers, hwake, hrow1Eq⟩ :=
                  tick_deferred_heldExpiry_shape inv rfl ⟨hheld, hdead⟩ hrun0
                have hecnR : ready.ecn = { row.ecn with timer_hold := false } := by
                  obtain ⟨_, _, _, _, _, _, hrI⟩ := TcpLayerTopTimersTickReturnRows.idleKept_eq hready.idle
                  rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩
                  · have hthF : ready.ecn.timer_hold = false := hready.timer_hold_false
                    rw [hrI] at hthF ⊢
                    cases hecn : row.ecn
                    rw [hecn] at hthF
                    dsimp only at hthF
                    subst hthF
                    rfl
                  · rw [hrI]
                obtain ⟨hclF, htickOut, curSlot, hstEq, events, cs', hatEv, _, hotEv,
                  hPlus1, _, _, _, _, _⟩ :=
                  deferred_backoff_step_plus steppedRel steppedReads steppedRowsPlus steppedNB steppedDue
                    steppedSlot hmut openRow huna hfh hlast hr2 hdueClock hretDue.1 hdispatch hready hecnR
                    hrtoRun hack hpers hwake hrow1Eq htick0 hretDue.2
                obtain ⟨_, _, _, _, frame, _, _, _, _, _⟩ := htickOut
                exact finishKept (cs' := cs') hclF frame curSlot hstEq hatEv hotEv hPlus1
            · -- `heldFuture` (`closed = false`)
              let es := [TcpLayerTopTimersTickCloseLog.closeEv (slotRecordId at_ row)
                (endsToPair row.ends) (.ecnHoldReleased clocked.clock.val)]
              obtain ⟨keptRel, hatEv, _, hotEv, ⟨cs', reads', rows', nb', due', _, recStep⟩, _, _, hstEq⟩ :=
                tick_row_held_future_rel_with_last steppedRel steppedReads steppedRows steppedNB steppedDue
                  rfl steppedSlot hmut hheld hdead hntw hrun_bumped
              have hnoLis : backToListen row.state row1.state = false := by
                rw [hstEq]; rcases open_cases openRow with hs | hs | hs | hs <;> simp [backToListen, hs]
              have hclF_st : TcpLayerTopTimersTickTake.stateClosed row1.state = false := by
                rw [hstEq]; rcases open_cases openRow with hs | hs | hs | hs <;>
                  simp [TcpLayerTopTimersTickTake.stateClosed, hs]
              have hsel := tick_row_for_take_spec mem clocked at_ clocked.clock row row1 backC hmut hdispatch
              rw [hnoLis, hclF_st] at hsel; simp only [Bool.false_eq_true, ↓reduceIte] at hsel
              have hpair_tick := ok_inj (htick0.symm.trans hsel)
              have hclF : closed = false := (Prod.mk.inj hpair_tick).1
              have hafterEq : after = raiseFlags row1 { clocked with rows := backC (some row1) } :=
                (Prod.mk.inj hpair_tick).2
              have hup := TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := row1) hmut
              have hframe : TickFrame mem clocked after at_ := by
                rw [hafterEq]
                exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hup.count, hup.other⟩
              have curSlot : SlotSome mem after at_ row1 := by
                obtain ⟨n, hn, hlt, _⟩ := steppedSlot
                obtain ⟨_, srd⟩ := laws.rows.2.1 clocked.rows at_ row backC hmut row1
                rw [hafterEq]
                exact ⟨n, hup.count.trans hn, hlt, by
                  change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (backC (some row1)) at_ = ok (some row1)
                  rw [srd]; simp⟩
              subst hclF
              rw [← hafterEq] at keptRel rows' nb' due' recStep
              have hRecs1 : RecordsInv laws after cs' := recStep steppedRec
              have hPlus1 : TcpTopInvPlus mem laws config key after ((l ++ clockEvents) ++ es) h :=
                ⟨keptRel.kept, keptRel.clock_inv, keptRel.host_queue,
                  ⟨cs', reads', ⟨rows', hRecs1⟩, nb', due'⟩,
                  keptRel.no_wire_close, keptRel.open_first⟩
              exact ⟨false, after, row1, es, stepClock, htick, hframe, curSlot,
                hAtMerge hatEv, hOTMerge hotEv,
                Or.inr ⟨rfl, hstEq, by simpa only [List.append_assoc] using hPlus1⟩⟩
        · -- `row.ecn.timer_hold = false` (`TickDeferredDue`)
          have hdefDue : TickDeferredDue row clocked.clock :=
            ⟨hnotTw, hdueClock, hnoIdle, hretDue, hout, Bool.eq_false_iff.mpr hecnHold⟩
          have hfh : row.retrans.first_handoff = .Deferred :=
            ((deferredInputs at_ row steppedSlot inc hlast).2).unheld_deferred hft huna (fun hf => by rw [hf] at hretDue; exact Nat.lt_irrefl _ hretDue.2)
              (Bool.eq_false_iff.mpr hecnHold)
          by_cases hr2 : RtoR2Hit row clocked.clock
          · have hinputsDef : DeferredHostInputs mem clocked cs :=
              deferredInputs
            obtain ⟨out, events, hrelAfter, hatEv, _, _, _, _, _, _, _, hotEv⟩ :=
              tick_deferred_unheld_receipt steppedRel steppedReads steppedRows steppedNB steppedDue
                steppedSlot hdefDue hinputsDef htick0
            have hclT : closed = true := by
              obtain ⟨hft', _, huna', _, ready, rowRto, _, _, _, _,
                hready, hrto, _, _, _, hafter'⟩ :=
                tick_deferred_unheld_shape inv rfl hdefDue hrun0
              obtain ⟨_, _, _, _, _, _, hrI⟩ := TcpLayerTopTimersTickReturnRows.idleKept_eq hready.idle
              have hmaxR : ready.send.max = ready.send.una := by
                rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI] <;> exact huna'.symm
              have hr2R : RtoR2Hit ready clocked.clock := by
                unfold RtoR2Hit at hr2 ⊢
                rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI] <;> exact hr2
              have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, a17, a18, a19, a20, _, _, _, _, _, a26, _⟩ :=
                inv.slot_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft'
              have ⟨hmssR, hcfgR, hvalR, hbndR, hloR, hhiR⟩ :
                  ready.congestion.mss.val ≤ 65535 ∧
                  ready.rtt_config = row.rtt_config ∧
                  (RttProofs.config ready.rtt_config).Valid ∧
                  (RttProofs.tcp ready.rtt).Bounded ∧ 1000 ≤ ready.rtt.rto.val ∧ ready.rtt.rto.val ≤ 60000 := by
                rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI] <;>
                  exact ⟨a26.1, rfl, a17, a18, a19, a20⟩
              obtain ⟨rtoOut, hrunOut, hcloseOut, _⟩ := TcpLayerTopTimersTickRto.retransmit_timeout_spec
                mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                ready clocked.clock (by rw [hmaxR]) (by rw [hmaxR, Nat.sub_self]; decide)
                hmssR (hcfgR.trans inv.rtt_min_floor.2) hvalR hbndR hloR hhiR
              have hrtoEq : rowRto = rtoOut := ok_inj (hrto.symm.trans hrunOut)
              have hdirectR : ¬ (ready.incarnation.state = .SynReceived ∧
                  ((ready.reopen.from_tw = true ∧ ready.reopen.saved.isSome = true) ∨
                    ready.incarnation.opened = conn.Opened.Passive)) := by
                rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI] <;> exact hdirect
              obtain ⟨_, _, hrs⟩ := (hcloseOut hr2R).2.2 hdirectR
              have hclRto : rowRto.state = .Closed := by rw [hrtoEq, hrs]
              have hcl1 : row1.state = .Closed := by rw [hafter', hclRto]
              exact hclosed_iff_eq hcl1
            exact finishClosed out hrelAfter hatEv hotEv.1 hclT
          · obtain ⟨_, _, _, rowI, ready, rowRto, ack, ackAt, persist, wake,
              hready, hrtoRun, hack, hpers, hwake, hrow1Eq⟩ :=
              tick_deferred_unheld_shape inv rfl hdefDue hrun0
            have hecnR : ready.ecn = { row.ecn with timer_hold := false } := by
              obtain ⟨_, _, _, _, _, _, hrI⟩ := TcpLayerTopTimersTickReturnRows.idleKept_eq hready.idle
              rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩
              · have hthF : row.ecn.timer_hold = false := Bool.eq_false_iff.mpr hecnHold
                rw [hrI]
                cases hecn : row.ecn
                rw [hecn] at hthF
                dsimp only at hthF
                subst hthF
                rfl
              · rw [hrI]
            obtain ⟨hclF, htickOut, curSlot, hstEq, events, cs', hatEv, _, hotEv,
              hPlus1, _, _, _, _, _⟩ :=
              deferred_backoff_step_plus steppedRel steppedReads steppedRowsPlus steppedNB steppedDue
                steppedSlot hmut openRow huna hfh hlast hr2 hdueClock hretDue.1 hdispatch hready hecnR
                hrtoRun hack hpers hwake hrow1Eq htick0 hretDue.2
            obtain ⟨_, _, _, _, frame, _, _, _, _, _⟩ := htickOut
            exact finishKept (cs' := cs') hclF frame curSlot hstEq hatEv hotEv hPlus1
    · -- `TickCalm` (`closed = false`)
      have hcalm : TcpLayerTopTimersTickCalm.TickCalm row clocked.clock :=
        ⟨hnotTw, fun _ => ⟨hnoIdle.1, hnoIdle.2, hretDue⟩⟩
      obtain ⟨out, keptRel, rows', nb', due'⟩ :=
        TcpLayerTopTimersTickRelCalm.tick_row_out_calm_with_records
          steppedRel steppedReads steppedRows steppedNB steppedDue rfl steppedSlot dueAtClock
          hcalm htick0
      obtain ⟨_, _, _, _, frame, _, cur, curSlot, isCl, _⟩ := out
      obtain ⟨_, hstEq, hgenEq, _, _, _, _, _, _, _⟩ :=
        TcpLayerTopTimersTickCalm.slotInv_tick_calm
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          inv hft rfl hcalm hrun0
      have hnoLis : backToListen row.state row1.state = false := by
        rw [hstEq]; rcases open_cases openRow with hs | hs | hs | hs <;> simp [backToListen, hs]
      have hclF_st : TcpLayerTopTimersTickTake.stateClosed row1.state = false := by
        rw [hstEq]; rcases open_cases openRow with hs | hs | hs | hs <;>
          simp [TcpLayerTopTimersTickTake.stateClosed, hs]
      have hsel := tick_row_for_take_spec mem clocked at_ clocked.clock row row1 backC hmut hdispatch
      rw [hnoLis, hclF_st] at hsel; simp only [Bool.false_eq_true, ↓reduceIte] at hsel
      have hpair_tick := ok_inj (htick0.symm.trans hsel)
      have hclF : closed = false := (Prod.mk.inj hpair_tick).1
      have hafterEq : after = raiseFlags row1 { clocked with rows := backC (some row1) } :=
        (Prod.mk.inj hpair_tick).2
      have hcurEq : cur = row1 := by
        obtain ⟨_, _, _, hsrd⟩ := curSlot
        obtain ⟨_, hrb⟩ := laws.rows.2.1 clocked.rows at_ row backC hmut row1
        rw [hafterEq] at hsrd
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (backC (some row1)) at_ = ok (some cur) at hsrd
        rw [hrb at_, ite_eq_left rfl] at hsrd
        exact (Option.some.inj (ok_inj hsrd)).symm
      subst cur
      have hspec := TcpLayerTopTimersTickRto.output_tick_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row clocked.clock
        (fun _ => (inv.slot_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft).2.1)
        (by have := inv.slot_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft; exact this.2.2.1.trans this.2.2.2.1)
        (inv.slot_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft).2.2.2.2.2.1
        (inv.slot_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
        inv.rtt_min_floor.2
        (inv.slot_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (inv.slot_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (inv.slot_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (inv.slot_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        ⟨inv.idle_deadlines_exact.1, fun hoff => ⟨(inv.idle_deadlines_exact.2.2.1 hoff).1,
          (inv.idle_deadlines_exact.2.2.1 hoff).2.1⟩, inv.idle_deadlines_exact.2.2.2⟩
      have hbumped_now' : (if row.now.val < clocked.clock.val then clocked.clock else row.now) =
          clocked.clock := by
        split
        · rfl
        · exact UScalar.eq_of_val_eq (by omega)
      dsimp only at hspec; rw [hbumped_now'] at hspec
      obtain ⟨row', htick', _, _, hwakeS⟩ := hspec
      obtain rfl : row1 = row' := ok_inj (hrun0.symm.trans htick')
      obtain ⟨clI, rowI, hidl, _, hcf⟩ := hwakeS ⟨hdueClock, hnotTw⟩
      obtain ⟨rI', hI'⟩ := idle_due_kept_of
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        ({ ({ row with now := clocked.clock } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
        clocked.clock (fun _ => (inv.slot_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft).2.1)
        ⟨inv.idle_deadlines_exact.1, fun hoff => ⟨(inv.idle_deadlines_exact.2.2.1 hoff).1,
          (inv.idle_deadlines_exact.2.2.1 hoff).2.1⟩, inv.idle_deadlines_exact.2.2.2⟩ hnoIdle
      have hpairI : (clI, rowI) = (false, rI') := ok_inj (hidl.symm.trans hI')
      have hclI : clI = false := (Prod.mk.inj hpairI).1
      have hrI : rowI = rI' := (Prod.mk.inj hpairI).2
      subst hclI hrI
      obtain ⟨hk, _⟩ := idle_due_kept
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        ({ ({ row with now := clocked.clock } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
        rowI clocked.clock (fun _ => (inv.slot_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft).2.1)
        ⟨inv.idle_deadlines_exact.1, fun hoff => ⟨(inv.idle_deadlines_exact.2.2.1 hoff).1,
          (inv.idle_deadlines_exact.2.2.1 hoff).2.1⟩, inv.idle_deadlines_exact.2.2.2⟩ hI'
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, f15, _, _, _, _, _, _⟩ := idleKept_fields hk
      obtain ⟨row2, hstep, a', at', pt', wt', hack_s, _, _, hrow1_tail⟩ := hcf rfl
      have hnoRtoI : ¬ (rowI.timers.retransmit.val ≤ clocked.clock.val ∧
          rowI.timers.retransmit.val < seq.FAR.val) := by rw [f15]; exact hretDue
      have hrow2Eq : row2 = rowI := by
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnoRtoI)] at hstep; exact hstep
      subst row2
      have hRecs1 : RecordsInv laws after cs :=
        recordsInv_of_tickFrame steppedRec frame steppedSlot curSlot (fun _ _ => rfl)
          (fun old => by
            rw [recordId_of_gen hgenEq]
            exact ⟨fun c hc => rowRecords_open_calm_tick (old.last c hc) openRow hnow_le hk hack_s hrow1_tail,
              SavedEst.of_not_synReceived (hstEq ▸ isOpenDataState_ne_synReceived openRow)⟩)
      subst hclF
      have hPlus1 : TcpTopInvPlus mem laws config key after (l ++ clockEvents) h :=
        ⟨keptRel.kept, keptRel.clock_inv, keptRel.host_queue,
          ⟨cs, steppedReads, ⟨rows', hRecs1⟩, nb', due'⟩,
          keptRel.no_wire_close, keptRel.open_first⟩
      exact ⟨false, after, row1, [], stepClock, htick, frame, curSlot,
        hAtMerge (fun _ h0 => by cases h0),
        hOTMerge (fun hrec => by simpa only [List.append_nil] using hrec),
        Or.inr ⟨rfl, hstEq, by simpa only [List.append_nil, List.append_assoc] using hPlus1⟩⟩

end OpenDueTickPlus

/-! ## Section 2: `dataStillDue_plus` and `open_data_kept_arm_plus` -/

section StillDuePlus

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Still-due persist branch over `TcpTopInvPlus`**, powered by `DataQuietGoPlusStep`
(eliminating `challengeCountOk`, `unaIssCrossingOffers`, and `OpenDataGoInputs`). -/
theorem dataStillDue_plus
    (goPlus : DataQuietGoPlusStep)
    (now : U64) (b : Bl)
    (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool)
    (base : Tcp M Bf Rn Rw Ow) (effective : U64) (at_ : Usize) (row : conn.Conn Bf Rn)
    {l : List (CallsEv Msg)} {h : List LayerEv}
    (hb_eq : b = .Upward (.Transport proto dg))
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hsy : syns_of dg = ok sy)
    (hce : ce_of net dg = ok ce)
    (unicast : DestinationUnicast b)
    (hclk_le : base.clock.val ≤ effective.val)
    (Hplus : TcpTopInvPlus mem laws config key base
      (l ++ (if ce then [] else [.clockTick ((tcpHostForm config.receive_bytes key).clock l now)])) h)
    (clockP : (tcpHostForm config.receive_bytes key).clock
      (l ++ (if ce then [] else [.clockTick ((tcpHostForm config.receive_bytes key).clock l now)]))
      effective = (tcpHostForm config.receive_bytes key).clock l now)
    (targets : TargetsRow mem base b at_ row false)
    (openRow : IsOpenDataState row.state)
    (hfixed : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row effective row)
    (hper : row.timers.persist.val ≤ effective.val ∧ row.timers.persist.val < seq.FAR.val) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let prelude : List (CallsEv Msg) := if ce then [] else [.clockTick t]
    ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
      TcpTopRel mem laws config key after ((l ++ prelude) ++ es) (h ++ [.below b]) ∧
      r.At t es ∧ OnTime r (l ++ prelude) es t t := by
  dsimp only
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  let prelude : List (CallsEv Msg) := if ce then [] else [.clockTick t]
  let L1 : List (CallsEv Msg) := l ++ prelude
  have relP := Hplus.toRel
  have hce_eq : ce = TcpLayerTopCloseArriveCommon.dgCeBit dg :=
    Result.ok_injective (hce.symm.trans (TcpLayerTopCloseArriveCommon.ce_of_eq_dgCeBit haddr hnet))
  subst hce_eq
  obtain ⟨cs, hR, hRowsPlus, hNb, hDue⟩ := Hplus.witness
  have hRows := hRowsPlus.1
  have h4t : HasFourTuple row.state := open_four openRow
  obtain ⟨p', d', a', z', n', bs', decoded, sy', hb', ha', hn', hd', hdec, hsy', hign, hfind, hslot,
    hfin_eq⟩ := targets
  rw [hb_eq] at hb'; injection hb' with hu; injection hu with _ hdg; subst hdg
  rw [haddr] at ha'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective ha')
  rw [hnet] at hn'; obtain rfl := Option.some.inj (Result.ok_injective hn')
  rw [hbytes] at hd'; obtain rfl := Result.ok_injective hd'
  rw [hsy] at hsy'; obtain rfl := Result.ok_injective hsy'
  have hwake_eq := hNb.timers_wake_eq at_ row hslot
  have hdue : row.timers.wake.val ≤ effective.val ∧ row.timers.wake.val < seq.FAR.val := by
    have : row.timers.wake.val ≤ row.timers.persist.val := by rw [hwake_eq]; omega
    omega
  have hwf := TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRows hslot
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, a17, a18, _, _, _, _, _, _,
    _, a26, _⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4t
  have hns : ({ row with now := if effective > row.now then effective else row.now } : conn.Conn Bf Rn).incarnation.state
      ≠ .SynReceived := (open_ne openRow).2.2.1
  have htc : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      ({ row with now := if effective > row.now then effective else row.now } : conn.Conn Bf Rn)
      effective = ok row := by
    unfold TickRun at hfixed
    simp only [show ((row.timers.wake.val ≤ effective.val ∧ row.timers.wake.val < seq.FAR.val) ∨
      (effective = seq.FAR ∧ row.incarnation.tw_at_far = true)) from Or.inl hdue, ↓reduceIte] at hfixed
    exact hfixed
  obtain ⟨cT, htc', -, -, -, -, -, -, -, -, -, -, hnow_cT, -⟩ :=
    TcpLayerTopDataTick.output_tick_spec (bufLaw laws) (runsLaw laws)
      ({ row with now := if effective > row.now then effective else row.now } : conn.Conn Bf Rn)
      effective hns hwf.2.1 hwf.1 a26.1 a17 a18
  have hcT_eq : cT = row := TcpLayerArrive.ok_inj (htc'.symm.trans htc)
  subst cT
  have hrow_le_eff : row.now.val ≤ effective.val :=
    Nat.le_trans (relP.clock_inv.row_now_le at_ row hslot) hclk_le
  have hnow_eq : row.now = effective := by
    apply UScalar.eq_of_val_eq
    have hstep_v : ({ row with now := if effective > row.now then effective else row.now } : conn.Conn Bf Rn).now.val
        = effective.val := by
      show (if effective > row.now then effective else row.now).val = effective.val
      by_cases hgt : effective > row.now
      · simp only [hgt, ↓reduceIte]
      · have hnotlt : ¬ (row.now.val < effective.val) := hgt
        simp only [hgt, ↓reduceIte]; omega
    rw [hnow_cT, hstep_v]; exact Nat.max_self _
  have htw : row.incarnation.tw_at_far = false :=
    (hNb.time_wait_only at_ row hslot (open_ne openRow).2.1).2
  have hrowTick : TcpLayerTopDataGeneralRowWith.rowTick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row effective = ok row :=
    rowTick_of_tickRun_fixed _ _ _ _ row effective hnow_eq htw hfixed
  have heff_t : effective.val = t := by
    change effective.val = r.clock l now
    rw [← clockP]
    change effective.val = max effective.val (r.latest L1)
    rw [← relP.clock_inv.clock_eq]
    exact (Nat.max_eq_left hclk_le).symm
  have hnow0 : row.now.val = r.clock L1 effective := by rw [clockP, hnow_eq, heff_t]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    inc, hlast, hmatch, _⟩ := (hRows.slot_wf at_ row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4t
  obtain ⟨init, hcs_eq⟩ := List.getLast?_eq_some_iff.1 hlast
  have hst6 := TcpLayerTopCloseArrivePeerFin.open_data_state6 (st := row.state) openRow
  have hco : TcpLayerTopDataGeneralEnvTrace.CrossingOffers row inc.agreed inc.proto :=
    hmatch.crossing_offers h4t
  obtain ⟨rs, env⟩ := TcpLayerTopDataGeneralEnv.openEnv_of_slot hRows hslot hst6 hmatch
    (TcpLayerTopDataGeneralEnvTrace.envTrace_of_slot_of_crossingOffers hRows hR hslot hst6
      hlast hmatch hco)
  obtain ⟨hdp_eq, hsp_eq, hnet_m⟩ := TcpLayerTopCloseArriveUntaken.find_for_conn_ends mem base net
    decoded.fields.source_port decoded.fields.destination_port at_ row hfind hslot h4t
  have hnet_m_sym : TcpLayerTopCloseArriveUntaken.NetMatches net row.ends.network := by
    cases h1 : net <;> cases h2 : row.ends.network <;> rw [h1, h2] at hnet_m <;>
      unfold TcpLayerTopCloseArriveUntaken.NetMatches at hnet_m ⊢ <;>
      first | exact False.elim hnet_m | exact ⟨hnet_m.2.symm, hnet_m.1.symm⟩
  obtain ⟨_, _, _, haddr0, hnet0, _, _, hfam⟩ := TcpLayerTopCloseArriveUntaken.dg_addresses_ok dg
  rw [haddr] at haddr0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective haddr0)
  rw [hnet] at hnet0; obtain rfl := Option.some.inj (Result.ok_injective hnet0)
  obtain ⟨hrem_a, hloc_a, hnet_pair⟩ :=
    TcpLayerTopCloseArriveCommon.pair_addrs_and_network_of_match hfam hnet_m_sym
  have hpair_eq : endsToPair row.ends = inc.pair := hmatch.pair_eq h4t
  rw [hpair_eq] at hrem_a hloc_a hnet_pair
  obtain ⟨_, hbytes_le, _, h4do, _⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts hdec
  obtain ⟨sg, hseg, -, -, hseg_fl, -, -, hsg_at, hsg_text, -⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes h4do
  have hign_seg : syn_ignored sg.flags sy net = ok false := by rw [hseg_fl]; exact hign
  obtain ⟨hrecv, hrep, hsr, hsrcp, hdstp⟩ := TcpLayerTopCloseArriveClosingGo.takeSeg_facts hdec hseg
  let segSpec : Segment := TcpLayerTopDataGeneralGoHost.takeSeg hdec
  let arv : Arrival := TcpLayerTopCloseArriveCommon.dgArrival dg net segSpec
  let m : RecvMore := { localAddress := TcpLayerTopCloseArriveUntaken.toAddr dst, ipOptions := [] }
  have hloc_port : arv.segment.header.dstPort = inc.pair.localSocket.port := by
    rw [← hpair_eq]; change segSpec.header.dstPort = _; rw [hdstp]; unfold endsToPair; rw [hdp_eq]
  have hrem_port : arv.segment.header.srcPort = inc.pair.remoteSocket.port := by
    rw [← hpair_eq]; change segSpec.header.srcPort = _; rw [hsrcp]; unfold endsToPair; rw [hsp_eq]
  have hfl : segSpec.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hsr.flags
  have hfin_arv : arv.segment.header.flags.fin = false := by
    change segSpec.header.flags.fin = false
    rw [hfl, hseg_fl]
    have h1 := TcpLayerArrive.has_fin decoded.fields.flags
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at h1
    have h0 : ((decoded.fields.flags &&& arrive.FIN) != 0#u8) = false := by
      apply Bool.eq_false_iff.mpr
      intro ht
      have hne : (decoded.fields.flags &&& arrive.FIN) ≠ 0#u8 := bne_iff_ne.mp ht
      have hv : (decoded.fields.flags.val &&& arrive.FIN.val) = 0 := by
        have hf := hfin_eq.symm; simp only [bne_eq_false_iff_eq] at hf; exact hf
      apply hne; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; exact hv
    rw [h0] at h1; exact (Result.ok_injective h1).symm
  obtain ⟨hdis_f, hsyn_lg⟩ := TcpLayerTopCloseArriveCommon.syn_ignored_false_facts hsy hign_seg hfl
  have hdisc : (TcpProtoSpec.discardsSyn arv ||
      (arv.segment.header.flags.syn && (TcpLayerTopCloseArriveUntaken.netSwap (TcpSegmentRfc.netOf net)).localGroup)) = false := by
    change (TcpProtoSpec.discardsSyn arv ||
      (segSpec.header.flags.syn && (TcpLayerTopCloseArriveUntaken.netSwap (TcpSegmentRfc.netOf net)).localGroup)) = false
    rw [hdis_f, hsyn_lg]; rfl
  have hnc : ∀ x : Rx, x.arrival = arv → TcpProtoSpec.crossingSynAck inc.proto x = false :=
    fun x _ => TcpProtoSpec.crossingSynAck_false_of_synchronized inc.agreed inc.proto x env.phase
  have hnd : TcpProtoSpec.Lookup.discardsIngress arv = false := by
    change (_ || TcpProtoSpec.discardsSyn (TcpLayerTopCloseArriveCommon.dgArrival dg net segSpec)) = false
    exact Bool.or_eq_false_iff.mpr ⟨unicast _ _ _ _ _ hb_eq haddr hnet, hdis_f⟩
  have hce' : (if TcpLayerTopCloseArriveClosingLastAck.sackUsed row decoded sg (TcpLayerTopCloseArriveCommon.dgCeBit dg) = true
      then TcpLayerTopCloseArriveCommon.dgCeBit dg else false) = true → arv.ce = true := by
    intro hc; change TcpLayerTopCloseArriveCommon.dgCeBit dg = true
    split at hc
    · exact hc
    · exact absurd hc (by decide)
  obtain ⟨ends, hends, -, -, -⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net
    decoded.fields.source_port decoded.fields.destination_port
  obtain ⟨final, hopen_with, hrun⟩ := TcpLayerTopDataCloseDueCompose.arrive_open_with_sync_total_general
    row decoded sg bytes ends (TcpLayerTopCloseArriveCommon.dgCeBit dg) effective openRow hwf
    (hRows.cold_mask_sound _ _ hslot) env (TcpLayerTopDataGeneralPredictedStep.syn_acked_of_rows hRows hslot)
    (by omega) (by omega)
  have hrow_arr := TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row row base.key decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port
    (TcpLayerTopCloseArriveCommon.dgCeBit dg) effective ends hrowTick (TcpLayerTopCloseArrivePeerFin.open_data_open_with_state openRow) hends
  have harr : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row base.key decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port (TcpLayerTopCloseArriveCommon.dgCeBit dg) effective =
        ok (arrive.Reply.None, final) := by
    rw [hrow_arr]; exact hopen_with
  have outcome := TcpLayerTopDataGeneralClassifyRun.classify_general_with config.receive_bytes key
    (TcpLayerTopCloseArriveUntaken.netSwap (TcpSegmentRfc.netOf net)) (bufLaw laws) (runsLaw laws) env effective.val
    (tcpOcts bytes.val) arv hsr (congrArg UScalar.val hnow_eq).symm hrecv hdisc hce' hrun
  have hadvice : (row.retrans.negative_advice_owed || base.advice_owed) = base.advice_owed := by
    cases he : base.advice_owed with
    | false => rw [relP.host_queue.advice_owed_sound he at_ row hslot]; rfl
    | true => exact Bool.or_true _
  have hrep_base : (row.reports.pending || base.reports_owed) = base.reports_owed := by
    cases hro : base.reports_owed with
    | true => exact Bool.or_true _
    | false => rw [relP.host_queue.reports_owed_sound hro at_ row hslot]; rfl
  have hchallCount : row.incarnation.challenge.count.val ≤
      TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf config.receive_bytes key) inc.agreed
        (entries inc.log) row.incarnation.challenge.window_ms.val :=
    TcpLayerTopChallengeWire.challengeCount_of_rowReads config.receive_bytes key
      (hRowsPlus.reads hslot hlast) h4t
  cases outcome with
  | reset hnone hrecvR hseq hrst =>
    have hrst' : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = true := by rw [← hfl]; exact hrst
    obtain ⟨-, hres⟩ := TcpLayerTopDataGeneralOpenBranch.aogw_rst
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row sg bytes _ _ _ _ final hrun hrst'
    have hns' : row.incarnation.state ≠ conn.State.SynReceived := (TcpLayerTopCloseArrivePeerFin.open_data_state_ne openRow).2.2.2.1
    obtain ⟨pos, hpos, c', hres', hat, -, -⟩ := TcpLayerTopCloseArriveSyncSpec.arrive_reset_sync_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row sg.seq hns' env.next_lim env.wnd_le
    rw [hres] at hres'; obtain rfl := Result.ok_injective hres'
    have hsq : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
    have hseq' : sg.seq.val = row.recv.next.val % 4294967296 := by
      have e : segSpec.header.seq = TcpLayerTopDataGeneralRx.rxRcvNxt row := hseq
      rw [hsr.seq, TcpLayerTopDataGeneralRx.rxRcvNxt, TcpLayerArrive.ofNat32_eq,
        Nat.mod_eq_of_lt hsq] at e; exact e
    have hpos_v : pos.val = row.recv.next.val := by
      have hlimv : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
      obtain ⟨p, hp, hpv⟩ := TcpLayerAcceptable.ok_of_spec
        (TcpLayerAcceptable.lift_seq_spec row.recv.next sg.seq (by have := env.next_lim; omega))
      rw [hpos] at hp; obtain rfl := TcpLayerArrive.ok_inj hp
      rw [hpv]; exact (TcpLayerAcceptable.at_next _ _ env.next_lo hsq).mpr hseq'
    obtain ⟨cm, hc', hdef0, hsound⟩ := hat (UScalar.eq_of_val_eq hpos_v)
    subst hc'
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ :=
      take_general_open_fixed_closed mem laws base net bytes sy (TcpLayerTopCloseArriveCommon.dgCeBit dg) effective
        hdec hseg hign_seg hfind hslot openRow hclk_le hfixed harr rfl
    let xR : Rx := TcpLayerTopDataGeneralRx.openRx row effective.val (tcpOcts bytes.val) arv .reset
      false rs.queued none
    have hb : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (xR.input m)) := by
      rw [hb_eq]; exact TcpLayerTopCloseArriveClosingGo.below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
    have hchallenge := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row (tcpOcts bytes.val) arv .reset false rs.queued false
      (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig inc.agreed (entries inc.log)
      hmatch.settings_reads.2.1 hmatch.settings_reads.2.2 hchallCount (fun ht => absurd ht (by decide))
    rw [hnow_eq] at hchallenge
    have hnr : row.reset = conn.Reset.None := hRows.live_no_reset at_ row hslot (TcpLayerTopCloseArrivePeerFin.open_data_state_ne openRow).1
    let afterR : Tcp M Bf Rn Rw Ow := { base with
      clock := effective
      rows := rows_final
      reports_owed := true || (row.reports.pending || base.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || base.advice_owed }
    have H := TcpLayerTopDataArriveRst.arrive_reset_step_rel (x := xR) (m := m) (s' := afterR)
      (now := effective) (b := b) (rep := .aborted) (crep := .Aborted)
      relP hR hRows hNb hDue hslot h4t (TcpLayerTopCloseArrivePeerFin.open_data_state_ne openRow).2.1
      (by rw [env.phase]; intro h0; cases h0) hcs_eq hmatch rfl
      ((congrArg UScalar.val hnow_eq).symm.trans hnow0)
      hb ⟨hloc_port, hrem_port, hloc_a.symm⟩
      (fun hr => absurd hr (by simp [xR, arv, TcpLayerTopCloseArriveCommon.dgArrival,
        TcpLayerTopDataGeneralRx.openRx]))
      ⟨hnd, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
        ⟨at_, row, hslot, h4t, hpair_eq⟩⟩
      hchallenge
      (fun net' hnet' => by rw [hnet_pair] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvR)
      (by change effective.val = max effective.val base.clock.val; exact (Nat.max_eq_left hclk_le).symm)
      rfl rfl rfl rfl rfl rfl hadvice rfl rfl hcount hotherF hrowF
      rfl rfl (by show TcpLayerTopCloseSpec.resetOwes row.reset = false; rw [hnr]; rfl) rfl
      (fun hadv => relP.host_queue.advice_owed_sound hadv at_ row hslot)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hwf.2.2.2.2.2.2.2.2.2.1 rfl (Or.inl ⟨rfl, rfl⟩)
      (by unfold resetReport; rw [env.phase]; rfl) rfl rfl rfl
      (TcpLayerTopCloseHelpers.ringWf_clear hwf.1) (TcpLayerTopCloseHelpers.ringWf_clear hwf.2.1)
      rfl rfl rfl rfl rfl rfl hdef0 hsound hrow_le_eff
    obtain ⟨hR1, hAt, hOT⟩ := H
    let ev1 : CallsEv Msg :=
      .host (.conn (slotRecordId at_ row) ⟨some inc.pair, none, .entry (.received xR m)⟩)
    let ev2 : CallsEv Msg :=
      .queueReport (slotRecordId at_ row) ((tcpHostForm config.receive_bytes key).clock l now) .aborted
    rw [clockP] at hR1 hAt hOT
    exact ⟨at_, afterR, [ev1, ev2], htake, hR1, hAt, hOT⟩
  | nonProc act ceHon throttled _ hact hrecvN hrowN hece hreply hthrottle =>
    have hne : act ≠ .process := by rcases hact with rfl | rfl <;> decide
    obtain ⟨ak, ow, ch, ece, cm, rfl⟩ : ∃ ak ow ch ece cm,
        final = TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm := ⟨_, _, _, _, _, hrowN.eq⟩
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ :=
      take_general_open_fixed_row mem laws base net bytes sy (TcpLayerTopCloseArriveCommon.dgCeBit dg) effective
        hdec hseg hign_seg hfind hslot openRow hclk_le hfixed harr
        ⟨(TcpLayerTopCloseArrivePeerFin.open_data_state_ne openRow).1,
         (TcpLayerTopCloseArrivePeerFin.open_data_state_ne openRow).2.2.1⟩
    let xN : Rx := TcpLayerTopDataGeneralRx.openRxWithThrottle row effective.val
      (tcpOcts bytes.val) arv act ceHon rs.queued none throttled
    have hb_read : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (xN.input m)) := by
      rw [hb_eq]
      exact TcpLayerTopCloseArriveClosingGo.below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
    have hchallenge := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row (tcpOcts bytes.val) arv act ceHon rs.queued throttled
      (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig inc.agreed (entries inc.log)
      hmatch.settings_reads.2.1 hmatch.settings_reads.2.2 hchallCount (fun ht => (hthrottle ht).2.2)
    rw [hnow_eq] at hchallenge
    have hon_of : row.agreed.stamps = conn.Stamps.On → TcpLayerTopDataGeneralRx.rxTsOn row = true := by
      intro hst
      show (match row.agreed.stamps with | .On => true | .Off => false) = true
      rw [hst]
    have hnss : row.state ≠ .SynSent := (TcpLayerTopCloseArrivePeerFin.open_data_state_ne openRow).2.2.2.2
    have hts' : (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm).agreed.stamps =
        conn.Stamps.On →
        ∀ tc, TcpProtoSpec.tsState inc.agreed (inc.proto ++ [.received xN]) = some tc →
          tc.st.tsRecent = UInt32.ofNat
            (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm).ts_recent.val ∧
          tc.st.lastAckSent = UInt32.ofNat
            (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm).last_ack_sent.val ∧
          tc.lastRecordMs =
            (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm).recv_cold.ts_recent_at.val ∧
          (tc.st.tsRecentValid = false →
            TcpProtoSpec.tsIdleLimitMs <
              (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm).now.val -
              (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm).recv_cold.ts_recent_at.val) ∧
          (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm).last_ack_sent.val ≤
            (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm).recv.next.val ∧
          (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm).recv.edge.val -
            (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm).last_ack_sent.val ≤ 1073741824 := by
      intro hst tc htc
      have hT := TcpLayerTopDataGeneralRx.tsState_snoc_open_stay inc.agreed inc.proto row
        (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm) _
        env.peer_syn env.paws env.ts_now env.ts_some env.ts_sync rfl hne rfl rfl rfl (Nat.le_refl _)
        (hon_of hst) tc htc
      have hts := hmatch.ts_sync h4t hst
      obtain ⟨tc0, htc0⟩ := Option.isSome_iff_exists.mp (hts.1 hnss)
      have h6 := hts.2.2.2.2.2.2 tc0 htc0
      exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2, h6.2.2.2.2.1, h6.2.2.2.2.2⟩
    have hece' : eceOn (inc.proto ++ [.received xN]) = true ↔
        (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm).ecn.ece_owed = true := by
      show eceOn (inc.proto ++ [.received _]) = true ↔ ece = true
      rw [TcpLayerTopCloseArriveOpenFinRfc.eceOn_snoc_received_open]
      simp only [xN, TcpLayerTopDataGeneralRx.openRxWithThrottle, TcpLayerTopDataGeneralRx.openRx]
      have hece2 : ece = (row.ecn.ece_owed || ceHon) := hece
      have hbeq : (act == .process) = false := by simpa using hne
      cases ceHon with
      | true => simp [hece2]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hbeq, Bool.and_false]
        rw [hece2, Bool.or_false]
        exact (hmatch.ecn_sync h4t).2.2.2.1
    have hrep_owed : ((TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm).reports.pending ||
        (row.reports.pending || base.reports_owed)) = base.reports_owed := by
      show (row.reports.pending || (row.reports.pending || base.reports_owed)) = base.reports_owed
      rw [hrep_base, hrep_base]
    let afterN : Tcp M Bf Rn Rw Ow := { base with
      clock := effective
      rows := rows_final
      reports_owed := (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm).reports.pending ||
        (row.reports.pending || base.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || base.advice_owed }
    have H := TcpLayerTopDataArriveRfcCore.arrive_nonProcess_step_rel (x := xN) (m := m)
      (s' := afterN) (now := effective) (b := b)
      relP hR hRows hNb hDue hslot h4t (TcpLayerTopCloseArrivePeerFin.open_data_state_ne openRow).2.1
      (by rw [env.phase]; intro h0; cases h0) hcs_eq hmatch hact.symm (hnc xN rfl)
      (fun rs' hrs' => by rw [env.rcv] at hrs'; obtain rfl := Option.some.inj hrs'; rfl)
      ((congrArg UScalar.val hnow_eq).symm.trans hnow0) hb_read ⟨hloc_port, hrem_port, hloc_a.symm⟩
      (fun hr => absurd hr (by simp [xN, arv, TcpLayerTopCloseArriveCommon.dgArrival,
        TcpLayerTopDataGeneralRx.openRxWithThrottle, TcpLayerTopDataGeneralRx.openRx]))
      ⟨hnd, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
        ⟨at_, row, hslot, h4t, hpair_eq⟩⟩
      hchallenge
      (fun net' hnet' => by rw [hnet_pair] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvN)
      (by change effective.val = max effective.val base.clock.val; exact (Nat.max_eq_left hclk_le).symm)
      rfl rfl rfl rfl rfl hrep_owed hadvice rfl rfl hcount
      hotherF hrowF
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl
      hrowN.challenge_le (by change row.now.val ≤ effective.val; rw [hnow_eq])
      (Nat.le_refl _) hrowN.deferred hrowN.cold hrowN.owes_mono
      hrowN.ack_mono (fun h0 => Or.inl (hreply h0).1) (fun h0 => (hreply h0).2) hts' hece'
    obtain ⟨hR1, hAt, hOT⟩ := H
    let evN : CallsEv Msg :=
      .host (.conn (slotRecordId at_ row) ⟨some inc.pair, none, .entry (.received xN m)⟩)
    rw [clockP] at hAt hOT
    exact ⟨at_, afterN, [evN], htake, hR1, hAt, hOT⟩
  | ackStage hverd hflags hact hstep _ hchecks =>
    obtain ⟨ack, step, c2, hgo, hlift, hlo, hhi, -, -⟩ := hstep
    have hstepGo : step = .Go :=
      TcpLayerTopCloseArrivePeerFin.open_data_ack_always_go (c := row) openRow hwf
        (hRows.cold_mask_sound _ _ hslot) hlift ⟨hlo, hhi⟩ hgo
    subst hstepGo
    obtain ⟨o', back', erow', emut'⟩ := laws.rows.1 base.rows at_
    have hr0 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row base.rows at_ = ok (some row) := by
      obtain ⟨_, _, _, hr⟩ := hslot; exact hr
    rw [hr0] at erow'; obtain rfl := TcpLayerArrive.ok_inj erow'
    obtain ⟨ecount', eread'⟩ := laws.rows.2.1 base.rows at_ row back' emut' final
    let s' : Tcp M Bf Rn Rw Ow := { base with
      clock := effective
      rows := back' (some final)
      reports_owed := final.reports.pending || (row.reports.pending || base.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || base.advice_owed }
    have hrep' : s'.reports_owed = (base.reports_owed || row.reports.pending || final.reports.pending) := by
      change (final.reports.pending || (row.reports.pending || base.reports_owed)) =
        (base.reports_owed || row.reports.pending || final.reports.pending)
      cases final.reports.pending <;> cases row.reports.pending <;> cases base.reports_owed <;> rfl
    have hclk' : s'.clock.val = r.clock L1 effective := by rw [clockP]; exact heff_t
    have hother' : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row base.rows j := by
      intro j hj; change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back' (some final)) j = _
      rw [eread']; simp only [hj, ↓reduceIte]
    have hat' : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some final) := by
      change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back' (some final)) at_ = _
      rw [eread']; simp
    have hRecs_row : RowRecords (runsLaw laws) row inc :=
      ⟨hRowsPlus.recovery hslot hlast, hRowsPlus.reads hslot hlast,
       hRowsPlus.path hslot hlast, hRowsPlus.sack hslot hlast⟩
    have hce_back : (if TcpLayerTopCloseArriveClosingLastAck.sackUsed row decoded sg (TcpLayerTopCloseArriveCommon.dgCeBit dg) = true
        then TcpLayerTopCloseArriveCommon.dgCeBit dg else false) = true → arv.ce = true := hce'
    have hce_fwd : arv.ce = true → row.agreed.ecn = .On →
        (if TcpLayerTopCloseArriveClosingLastAck.sackUsed row decoded sg (TcpLayerTopCloseArriveCommon.dgCeBit dg) = true
        then TcpLayerTopCloseArriveCommon.dgCeBit dg else false) = true :=
      fun harv hecn => sackUsed_ce_back row decoded sg (TcpLayerTopCloseArriveCommon.dgCeBit dg)
        (by exact harv) hecn
    obtain ⟨ceHon, q, samp, rest, inc', urg, hout⟩ :=
      goPlus (m := m) relP hR hRows hNb hDue hslot openRow hcs_eq hmatch hRecs_row env
        hnow0 hrecv hdec hseg rfl rfl hrep hdisc hce_back hce_fwd hnet_pair hloc_a.symm
        hloc_port hrem_port rfl hverd.1 hverd.2
        hflags.1 hflags.2.1 hflags.2.2 hfin_arv hnd hact hgo hrun hclk' rfl rfl rfl rfl rfl
        hrep' hadvice rfl rfl ecount' hother' hat'
    have hb : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address
          ((TcpLayerTopDataGeneralRx.openRx row row.now.val (tcpOcts bytes.val) arv .process
            ceHon q samp).input m)) := by
      rw [hb_eq]; exact TcpLayerTopCloseArriveClosingGo.below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
    obtain ⟨relS', atS', onS'⟩ := TcpLayerTopDataGeneralGo.arrive_process_step_rel_of_out relP hR
      hRows hNb hDue hslot h4t hcs_eq hmatch hb hout
      (by change effective.val = max effective.val base.clock.val; exact (Nat.max_eq_left hclk_le).symm)
      rfl rfl rfl rfl rfl hrep' hadvice rfl rfl ecount' hother' hat'
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ :=
      take_general_open_fixed_row mem laws base net bytes sy (TcpLayerTopCloseArriveCommon.dgCeBit dg) effective
        hdec hseg hign_seg hfind hslot openRow hclk_le hfixed harr
        ⟨hout.not_closed, hout.not_listen⟩
    let afterP : Tcp M Bf Rn Rw Ow := { base with
      clock := effective
      rows := rows_final
      reports_owed := final.reports.pending || (row.reports.pending || base.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || base.advice_owed }
    have hobs' : TcpLayerTopDataGeneralDefs.TcpObsEq mem afterP s' := by
      refine ⟨rfl, hcount.trans ecount'.symm, fun j => ?_⟩
      by_cases hj : j = at_
      · subst hj; rw [hrowF, hat']
      · rw [hotherF j hj, hother' j hj]
    let esP : List (CallsEv Msg) := TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair
      (TcpLayerTopDataGeneralRx.openRx row row.now.val (tcpOcts bytes.val) arv .process ceHon q samp) m ::
      rest
    have relA : TcpTopRel mem laws config key afterP (L1 ++ esP) (h ++ [.below b]) :=
      TcpLayerTopDataGeneralDefs.tcpTopRel_of_obsEq hobs' relS'
    rw [clockP] at atS' onS'
    exact ⟨at_, afterP, esP, htake, relA, atS', onS'⟩

/-- **Kept-tick arm over `TcpTopInvPlus`**: dispatches a non-closing due tick on
an open data row (`Established`, `FinWait1`, `FinWait2`, `CloseWait`) to
`dataStillDue_plus` or the shared quiet arrival at `after1`. -/
theorem open_data_kept_arm_plus
    (goPlus : DataQuietGoPlusStep)
    {s after1 : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) {at_ : Usize} {row current : conn.Conn Bf Rn}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {sy : Syns} {ce : Bool} {rows : Rw}
    (openRow : IsOpenDataState row.state)
    (due : row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake.val < seq.FAR.val)
    (unicast : DestinationUnicast b)
    (relS : TcpTopRel mem laws config key { s with rows := rows } l h)
    (hex : ∃ proto dg src dst decoded,
      b = .Upward (.Transport proto dg) ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
      network_of src dst = ok (some net) ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
      syns_of dg = ok sy ∧ syn_ignored decoded.fields.flags sy net = ok false ∧
      Tcp.find_for mem { s with rows := rows } net decoded.fields.source_port
        decoded.fields.destination_port = ok (some at_) ∧
      SlotSome mem { s with rows := rows } at_ row ∧ ce_of net dg = ok ce)
    (targetS : TargetsRow mem { s with rows := rows } b at_ row false)
    (publicRun : ∀ r final, Tcp.take_general mem { s with rows := rows } net bytes sy ce now =
        ok (r, final) →
      (tcpTakes mem).arrive s now b = ok (.Done, final))
    (hstep : Tcp.step_clock mem { s with rows := rows } now =
      ok (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now,
        stepped ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now))
    (htick : Tcp.tick_row_for_take mem (stepped ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now) at_
      (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now) = ok (false, after1))
    (frame : TickFrame mem (stepped ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now) after1 at_)
    (curSlot : SlotSome mem after1 at_ current)
    (curState : current.state = row.state)
    (Hplus : TcpTopInvPlus mem laws config key after1 (l ++ events) h)
    (at1 : (tcpHostForm config.receive_bytes key).At
      (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now).val events)
    (on1 : OnTime (tcpHostForm config.receive_bytes key) l events
      (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now).val
      (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now).val) :
    ArriveObl mem laws config key s l h now b := by
  have rel1 := Hplus.toRel
  obtain ⟨cs1, reads1, rowsPlus1, nb1, due1⟩ := Hplus.witness
  have rows1 := rowsPlus1.1
  obtain ⟨proto, dg, src, dst, decoded, hb, ha, hn, hd, hdecode, hsy, hign, hfind, hslot, hce⟩ := hex
  generalize hbase : ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) = base
    at relS hstep htick frame hfind hslot targetS publicRun at1 on1
  have heffs : effNow base now = effNow s now := by rw [← hbase]; rfl
  have due' : row.timers.wake.val ≤ (effNow base now).val ∧ row.timers.wake.val < seq.FAR.val := by
    rw [heffs]; exact due
  have hstepped : stepped base now = { base with clock := effNow base now } := by
    unfold stepped effNow; split_ifs <;> rfl
  have heffT : (effNow base now).val = (tcpHostForm config.receive_bytes key).clock l now := by
    rw [effNow_val]; unfold Machines.Rfc.clock; rw [← relS.clock_inv.clock_eq]
  have slotC : SlotSome mem (stepped base now) at_ row := by rw [hstepped]; exact hslot
  obtain ⟨oC, backC, hreadC, hmutC⟩ := laws.rows.1 (stepped base now).rows at_
  obtain ⟨-, -, -, hrC⟩ := slotC
  rw [hrC] at hreadC
  obtain rfl := ok_inj hreadC
  obtain ⟨csA, -, hRowsA, hNbA, hDueA⟩ := relS.witness
  have h4t : HasFourTuple row.state := open_four openRow
  have hwfA := TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRowsA hslot
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, a17, a18, _, _, _, _, _, _,
    _, a26, _⟩ := hwfA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4t
  have hnsA : ({ row with now := if effNow base now > row.now then effNow base now else row.now } :
      conn.Conn Bf Rn).incarnation.state ≠ .SynReceived := (open_ne openRow).2.2.1
  obtain ⟨cT, htc, -, -, -, -, -, -, -, -, -, hendsT, -, -⟩ :=
    TcpLayerTopDataTick.output_tick_spec (bufLaw laws) (runsLaw laws)
      ({ row with now := if effNow base now > row.now then effNow base now else row.now } : conn.Conn Bf Rn)
      (effNow base now) hnsA hwfA.2.1 hwfA.1 a26.1 a17 a18
  have hrun : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (effNow base now) cT := by
    unfold TickRun
    simp only [show ((row.timers.wake.val ≤ (effNow base now).val ∧ row.timers.wake.val < seq.FAR.val) ∨
      (effNow base now = seq.FAR ∧ row.incarnation.tw_at_far = true)) from Or.inl due', ↓reduceIte]
    exact htc
  have htickC := tick_row_for_take_spec mem (stepped base now) at_ (effNow base now) row cT backC hmutC hrun
  have hbl : backToListen row.state cT.state = false := by
    rcases open_cases openRow with hs | hs | hs | hs <;> simp [backToListen, hs]
  rw [hbl] at htickC; simp only [Bool.false_eq_true, ↓reduceIte] at htickC
  obtain ⟨-, hafter⟩ := Prod.mk.inj (ok_inj (htick.symm.trans htickC))
  have hclk1 : after1.clock = effNow base now := frame.clock.trans (by rw [hstepped])
  obtain ⟨-, hrdC⟩ := laws.rows.2.1 (stepped base now).rows at_ row backC hmutC cT
  have hrow1 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row after1.rows at_ = ok (some cT) := by
    rw [hafter]; change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (backC (some cT)) at_ = ok (some cT)
    rw [hrdC]; simp
  obtain ⟨o1, back1, hread1, hmut1⟩ := laws.rows.1 after1.rows at_
  rw [hrow1] at hread1; obtain rfl := ok_inj hread1
  obtain ⟨n1, hn1, hlt1, hcur⟩ := curSlot
  rw [hrow1] at hcur; obtain rfl := Option.some.inj (ok_inj hcur)
  have cSlot1 : SlotSome mem after1 at_ cT := ⟨n1, hn1, hlt1, hrow1⟩
  have hkept : cT.state = row.state := curState
  have open1 : IsOpenDataState cT.state := by rw [hkept]; exact openRow
  have premA : TcpLayerTopCloseArriveClosingTick.TickPremises row :=
    TcpLayerTopTimersTickCloseRow.tick_premises
      (slotInv_of_invs relS.clock_inv relS.host_queue hRowsA hNbA hDueA hslot) h4t
  have prem1 : TcpLayerTopCloseArriveClosingTick.TickPremises cT :=
    TcpLayerTopTimersTickCloseRow.tick_premises
      (slotInv_of_invs rel1.clock_inv rel1.host_queue rows1 nb1 due1 cSlot1) (open_four open1)
  have hwakeA := hNbA.timers_wake_eq at_ row hslot
  have hleA : row.now.val ≤ (effNow base now).val := by
    have h1 := relS.clock_inv.row_now_le at_ row hslot
    rw [effNow_val]; omega
  have hstepA : ({ row with now := if effNow base now > row.now then effNow base now else row.now } :
      conn.Conn Bf Rn).now.val ≤ (effNow base now).val := by
    show (if effNow base now > row.now then effNow base now else row.now).val ≤ _
    by_cases hgt : effNow base now > row.now
    · simp only [hgt, ↓reduceIte]; exact Nat.le_refl _
    · simp only [hgt, ↓reduceIte]; exact hleA
  obtain ⟨hnow1, hset1, hka1⟩ := tick_settles_open
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    ({ row with now := if effNow base now > row.now then effNow base now else row.now } : conn.Conn Bf Rn)
    cT (effNow base now) premA openRow hstepA hwakeA due' htc hkept
  have hfixed := tick_fixed_open
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    cT (effNow base now) prem1 open1 hnow1 hset1 hka1
  have hfindAfter : ∀ (net' : fictionet_proto_tcp.segment.Network) (sp dp : U16),
      Tcp.find_for mem base net' sp dp = ok (some at_) →
      Tcp.find_for mem after1 net' sp dp = ok (some at_) := by
    intro net' sp dp hf
    have hfC : Tcp.find_for mem (stepped base now) net' sp dp = ok (some at_) := by
      rw [hstepped]
      exact TcpLayerTopDataTake.find_for_congr mem base _ net' _ _ rfl (fun _ => rfl) _ hf
    refine find_for_congr_match mem net' _ _ frame.count ?_ hfC
    intro j
    by_cases hj : j = at_
    · subst hj
      exact Or.inr ⟨cT, row, hrow1, hrC,
        matches_peer_open_congr cT row net' _ _ hkept hendsT openRow⟩
    · exact Or.inl (frame.other j hj)
  have hfind1 := hfindAfter net _ _ hfind
  have targets1 : TargetsRow mem after1 b at_ cT false := by
    obtain ⟨p', d', a', z', n', bs', dec', sy'', hb', ha', hn', hd', hdec', hsy', hign', hfind',
      -, hfin'⟩ := targetS
    exact ⟨p', d', a', z', n', bs', dec', sy'', hb', ha', hn', hd', hdec', hsy', hign',
      hfindAfter n' _ _ hfind', cSlot1, hfin'⟩
  obtain ⟨relP, atP, onP, clockP⟩ := prelude_step rel1 hclk1 ce _ rfl
  have HplusP : TcpTopInvPlus mem laws config key after1
      ((l ++ events) ++ if ce then [] else [.clockTick ((tcpHostForm config.receive_bytes key).clock (l ++ events) (effNow base now))])
      h := by
    cases ce with
    | true => simpa only [↓reduceIte, List.append_nil] using Hplus
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hcsStep := TcpLayerTopDataArrivePrep.tcpTopRel_clock_step_core_with (effNow base now) []
        rfl rfl rfl rfl rel1 reads1 rows1 nb1 due1
      have hsClk : (if effNow base now > after1.clock then { after1 with clock := effNow base now } else after1) = after1 := by
        have hng : ¬ (effNow base now > after1.clock) := by rw [hclk1]; exact Nat.lt_irrefl _
        simp [hng]
      rw [hsClk, List.append_nil] at hcsStep
      exact ⟨hcsStep.1.kept, hcsStep.1.clock_inv, hcsStep.1.host_queue,
        ⟨cs1, hcsStep.2.2.2.1, ⟨hcsStep.2.2.2.2.1, rowsPlus1.2⟩,
          hcsStep.2.2.2.2.2.1, hcsStep.2.2.2.2.2.2⟩, hcsStep.1.no_wire_close, hcsStep.1.open_first⟩
  have heffAfter1 : (effNow after1 (effNow base now)).val = (effNow base now).val := by
    rw [effNow_val, hclk1, Nat.max_self]
  have notdue : ¬ (cT.timers.persist.val ≤ (effNow base now).val ∧ cT.timers.persist.val < seq.FAR.val) →
      ¬ (cT.timers.wake.val ≤ (effNow after1 (effNow base now)).val ∧
        cT.timers.wake.val < seq.FAR.val) := by
    rw [heffAfter1]
    intro hper hw
    obtain ⟨-, sUt, -, sRet, sAck, -, sWake⟩ := hset1
    obtain ⟨-, -, -, -, -, -, -, -, -, pIdle, -, -⟩ := prem1
    have hTW := (nb1.time_wait_only at_ cT cSlot1 (open_ne open1).2.1).1
    have hka' : ¬ (cT.keep_alive_at.val ≤ (effNow base now).val ∧ cT.keep_alive_at.val < seq.FAR.val) := hka1
    rw [hTW] at sWake; omega
  obtain ⟨i', A', es', htake1, relA, atA, onA⟩ :=
    if hper : cT.timers.persist.val ≤ (effNow base now).val ∧ cT.timers.persist.val < seq.FAR.val then
      dataStillDue_plus goPlus (effNow base now) b proto dg src dst net bytes sy ce after1
        (effNow base now) at_ cT hb ha hn hd hsy hce unicast
        (le_of_eq (congrArg UScalar.val hclk1)) HplusP clockP targets1 open1 hfixed hper
    else
      dataQuiet_open_step_plus (effNow base now) (effNow base now) b
        proto dg src dst net bytes sy ce at_ cT hb ha hn hd unicast hsy hce
        HplusP clockP targets1 open1 (notdue hper) goPlus
  have hclk0 : Tcp.step_clock mem base now =
      ok (effNow base now, { base with clock := effNow base now }) := by
    rw [hstep, hstepped]
  have hfind0 : Tcp.find_for mem { base with clock := effNow base now } net
      decoded.fields.source_port decoded.fields.destination_port = ok (some at_) :=
    TcpLayerTopDataTake.find_for_congr mem base _ net _ _ rfl (fun _ => rfl) _ hfind
  have htick0 : Tcp.tick_row_for_take mem { base with clock := effNow base now } at_
      (effNow base now) = ok (false, after1) := by
    rw [← hstepped]; exact htick
  obtain ⟨_, _, _, h4do, _⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts hdecode
  obtain ⟨sg, hseg, -, -, hseg_fl, -⟩ := TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes h4do
  have hign_seg : syn_ignored sg.flags sy net = ok false := by rw [hseg_fl]; exact hign
  have hrep : cT.reports.pending = true → after1.reports_owed = true := by
    intro hp; rw [hafter]; simp [TcpLayerTopTimersTickTake.raiseFlags, hp]
  have hadv : cT.retrans.negative_advice_owed = true → after1.advice_owed = true := by
    intro hp; rw [hafter]; simp [TcpLayerTopTimersTickTake.raiseFlags, hp]
  obtain ⟨A, htake0, obs⟩ := take_general_retake mem laws base after1 net bytes sy ce now
    (effNow base now) hdecode hseg hign_seg hclk0 hfind0 htick0 hclk1 hmut1 open1 hfixed hrep hadv
    rel1.clock_inv.owed_cap_pos rel1.clock_inv.owed_cap_ok rel1.clock_inv.owed_len_le
    rel1.clock_inv.owed_start_lt hfind1 htake1
  obtain ⟨i2, A2, es, htake2, relF, atF, onF⟩ :=
    keep_finish (L0 := l) htake0 obs relA at1 on1 atP onP atA onA heffT
      ((clock_of_rel rel1 hclk1).trans heffT)
  exact ⟨.Done, A2, publicRun _ _ htake2, trivial,
    Or.inl ⟨es, relF, atF, onF, (fun h => by cases h), (fun _ h => by cases h)⟩⟩

end StillDuePlus

/-! ## Section 3: Drop-in `dataDuePlus` and `DataArrivePlus` composers -/

section TopPlus

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Compose the selected open-data tick with the closed or kept arrival. -/
theorem dataDue_plus_of_residuals
    (prepareTotal : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv}
      (now0 : U64), TcpTopInvPlus mem laws config key s0 l0 h0 →
      ∃ o s', (tcpTakes mem).LayerInst.prepare s0 now0 = ok (o, s'))
    (goPlus : DataQuietGoPlusStep) :
    ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopInvPlus mem laws config key s l h →
      ∀ at_ row, TargetsRow mem s b at_ row false → IsOpenDataState row.state →
      (row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake.val < seq.FAR.val) →
      ArriveObl mem laws config key s l h now b := by
  intro s l h now b H at_ row target openRow due
  have rel := H.toRel
  have offerRead : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead laws :=
    fun _ _ _ _ hm => hm.settings_reads.1
  refine arrive_data_transport now b rel target (fun unicast => ?_)
  obtain ⟨cs, reads, rowsPlus, nb, dueBefore⟩ := H.witness
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, hb, addresses, network, datagram,
    decode, syns, keep, find, slot, fin⟩ := target
  let ce := TcpLayerTopCloseArriveCommon.dgCeBit dg
  have readCe : ce_of net dg = ok ce := TcpLayerTopCloseArriveCommon.ce_of_eq_dgCeBit addresses network
  obtain ⟨rows, same, raw⟩ :=
    take_with_ce_due_to_general_received mem laws s net bytes sy ce now decode find slot openRow due
  let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
  have eqStart : TcpLayerTopHandshakeRowSpecs.TcpRowsEquiv mem start s :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, same.1, same.2⟩
  have startInvPlus : TcpTopInvPlus mem laws config key start l h := by
    have startRel := TcpLayerTopHandshakeRowSpecs.tcpTopRel_of_rowsEquiv eqStart rel
    have startRowsPlus := TcpLayerTopHandshakeSynSentDuePlus.rowsInvPlus_of_rowsEquiv eqStart rowsPlus
    have startNB := TcpLayerTopHandshakeSynSentDue.notBeforeInv_of_rowsEquiv eqStart nb
    have startDue := TcpLayerTopHandshakeSynSentDue.dueInv_of_rowsEquiv eqStart dueBefore
    exact ⟨startRel.kept, startRel.clock_inv, startRel.host_queue,
      ⟨cs, reads, startRowsPlus, startNB, startDue⟩, startRel.no_wire_close, startRel.open_first⟩
  have startRel := startInvPlus.toRel
  have startSlot : SlotSome mem start at_ row := by
    obtain ⟨cnt, hcnt, hlt, hr⟩ := slot
    exact ⟨cnt, same.1.trans hcnt, hlt, (same.2 at_).trans hr⟩
  have startFind : Tcp.find_for mem start net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_) :=
    TcpLayerTopCloseArriveUntaken.find_for_congr_ok mem same net _ _ find
  have startTarget : TargetsRow mem start b at_ row false :=
    ⟨proto, dg, src, dst, net, bytes, decoded, sy, hb, addresses, network, datagram,
      decode, syns, keep, startFind, startSlot, fin⟩
  have observed : ∃ proto dg src dst decoded,
      b = .Upward (.Transport proto dg) ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
      network_of src dst = ok (some net) ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
      syns_of dg = ok sy ∧ syn_ignored decoded.fields.flags sy net = ok false ∧
      Tcp.find_for mem start net decoded.fields.source_port
        decoded.fields.destination_port = ok (some at_) ∧
      SlotSome mem start at_ row ∧ ce_of net dg = ok ce :=
    ⟨proto, dg, src, dst, decoded, hb, addresses, network, datagram, decode, syns, keep,
      startFind, startSlot, readCe⟩
  have publicRun : ∀ r final, Tcp.take_general mem start net bytes sy ce now = ok (r, final) →
      (tcpTakes mem).arrive s now b = ok (.Done, final) := by
    intro r final run
    have rerun : Tcp.take_general mem { s with clock := effNow s now, rows := rows }
        net bytes sy ce (effNow s now) =
        Tcp.take_general mem start net bytes sy ce now := by
      unfold Tcp.take_general Tcp.step_clock
      by_cases later : now > s.clock
      · have notLater : ¬ now > now := Nat.lt_irrefl _
        simp only [effNow, later, ↓reduceIte, notLater, start, bind_ok, uncurry_apply_pair]
      · simp only [effNow, later, ↓reduceIte, lt_irrefl, start, bind_ok, uncurry_apply_pair]
    rw [hb]
    exact TcpLayerTopCloseArriveUntaken.takes_arrive_of_take_with_ce mem s final now proto dg
      addresses network datagram syns readCe (raw.trans (rerun.trans run))
      (unicast _ _ _ _ _ hb addresses network)
  have dueStart : row.timers.wake.val ≤ (effNow start now).val ∧ row.timers.wake.val < seq.FAR.val := due
  obtain ⟨closed, after, current, tickEvents, step, tick, frame, currentSlot, atTime, onTime, branch⟩ :=
    open_data_due_tick_plus startInvPlus now startSlot openRow dueStart
  cases closed with
  | true =>
    rcases branch with ⟨_, curCl, keptRel⟩ | ⟨hf, _⟩
    · exact TcpLayerTopCloseArriveOpenDueClose.arrive_open_tick_closed rel
        (fun pos => TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem
          now rel pos (prepareTotal now H)) offerRead openRow
        unicast startRel observed startTarget publicRun step tick frame currentSlot curCl keptRel
        atTime onTime (fun defDue _ _ =>
          fourTuple_deferred_controlOnly_of_plus (h := h) reads rowsPlus
            (fun selected _ last =>
              (TcpLayerTopTimersTickResidual.deferredOriginFacts_of_rowsInvPlus reads rowsPlus selected
                last).unheld_deferred)
            ⟨proto, dg, src, dst, net, bytes, decoded, sy, hb, addresses,
              network, datagram, decode, syns, keep, find, slot, fin⟩
            (TcpLayerTopCloseArrivePeerFin.open_data_has_four_tuple openRow) defDue)
    · exact absurd hf (by decide)
  | false =>
    rcases branch with ⟨ht, _⟩ | ⟨_, curState, Hplus1⟩
    · exact absurd ht (by decide)
    · exact open_data_kept_arm_plus goPlus now b openRow due unicast startRel observed startTarget
        publicRun step tick frame currentSlot curState Hplus1 atTime onTime

#print axioms open_data_due_tick_plus
#print axioms dataStillDue_plus
#print axioms open_data_kept_arm_plus
#print axioms dataDue_plus_of_residuals

end TopPlus

end TcpLayerTopDataArriveDuePlus




