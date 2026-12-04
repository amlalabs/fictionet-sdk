import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Handshake.StatusSet.Observers
import TcpLayer.Lemmas.Handshake.SynRecv.Resumed
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Sack.Newest
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Rto.Specs

/-! # A SYN-RECEIVED reopened from TIME-WAIT back to TIME-WAIT: the TIME-WAIT row

RFC 9293 §3.6.1 (MAY-2, condition (2)) and RFC 6191: the reopened connection
is reset (or takes an in-window SYN) and the row goes back to the TIME-WAIT
it was reopened from. `arrive.Conn.restore_time_wait` puts the saved
TIME-WAIT state back; `restoredRow` is that row (`restore_time_wait_spec`).
The record's next log is `resumedNext`: the TIME-WAIT log without the SYN that
reopened it.

* `SavedTw`: what `RowsInv.reopen_saved_sync` keeps of the TIME-WAIT log and
  the saved state (its body, read at one slot).
* `restoredRow_match`: the TIME-WAIT row matches the resumed log
  (`RowMatchesInc`).

It takes as hypotheses the facts the invariant and the Rust do not give yet
(board, Worker 2, 18:05 and 18:27): the TIME-WAIT log's phase and SYN
acknowledged, no reply owed, its sent bytes fixed after `row.now`, the saved
MSS bound, its SYNs' window scale, and of the row the Karn sample off, the
unacknowledged count, the keep-alive state and (v2.1) `last_send`.
-/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopHandshakeSynRecvToListen TcpLayerTopHandshakeSynRecvResumed
open TcpLayerTopHandshakeStatusSet TcpLayerTopHandshakeUserTrace

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvEndNextResumed

/-- `RowsInv.reopen_saved_sync`'s facts about the TIME-WAIT log `prev` before
the reopened log `inc` and the state the row saved, as the field states them. -/
def SavedTw {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)
    (row : conn.Conn Bf Rn) (inc prev : Inc Msg) (sv : conn.Incarnation) : Prop :=
  TcpLayerTopTimersTickSlot.ReopenBody config key inc prev sv row.settings row.reopen.prev_max row.ends
    ((bufLaw laws).view row.recv_buffer.storage).length row.now.val

theorem savedTw_of_rowsInv {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hRows : RowsInv mem laws config key s cs l) {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hact : ActiveRowInc mem laws s cs l i row inc) (hftw : row.reopen.from_tw = true) :
    row.state = .SynReceived ∧ inc.start = .reopened ∧
    ∃ sv pre prev, row.reopen.saved = some sv ∧
      cs (slotRecordId i row) = pre ++ [prev, inc] ∧ SavedTw laws config key row inc prev sv := by
  obtain ⟨state, start, sv, pre, prev, saved, history, body, -⟩ :=
    hRows.reopen_saved_sync i row inc hact hftw
  exact ⟨state, start, sv, pre, prev, saved, history, body⟩

/-- The successful native restore selects the saved incarnation and its
estimator while preserving the current settings. -/
theorem restore_time_wait_rtt {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row restored : conn.Conn B E) (sv : conn.Incarnation)
    (present : row.reopen.saved = some sv)
    (run : arrive.Conn.restore_time_wait bR bM eR eM row = Result.ok restored) :
    restored.incarnation.rtt = sv.rtt := by
  obtain ⟨mask, actual, _⟩ :=
    TcpLayerTopTimersTickRto.restore_time_wait_spec bR bM eR eM row sv present
  have same := TcpLayerArrive.ok_inj (actual.symm.trans run)
  exact (congrArg (fun c : conn.Conn B E => c.incarnation.rtt) same).symm

/-- The saved estimator bound belongs to the previous TIME-WAIT receive
history. The restored setting calls do not change the RTT estimator. -/
theorem restore_time_wait_estimate_containment {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row restored : conn.Conn B E) (sv : conn.Incarnation) (prev inc : Inc Msg)
    (present : row.reopen.saved = some sv)
    (run : arrive.Conn.restore_time_wait bR bM eR eM row = Result.ok restored)
    (saved : RttSpec.Precision.ContainsEstimate (RttProofs.tcp sv.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto prev.agreed (entries prev.log.dropLast)).estimate) :
    RttSpec.Precision.ContainsEstimate (RttProofs.tcp restored.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto (resumedNext prev inc).agreed
        (entries (resumedNext prev inc).log)).estimate := by
  have history := resumedNext_read_previous prev inc (rtoAfter tcpEndpointConfig.rto prev.agreed)
    (fun tr t c hc => rtoAfter_snoc_user _ _ tr t c (ne_close_of_isStatusOrSetting hc))
  change RttSpec.Precision.ContainsEstimate (RttProofs.tcp restored.incarnation.rtt).estimate
    (rtoAfter tcpEndpointConfig.rto prev.agreed (entries (resumedNext prev inc).log)).estimate
  rw [restore_time_wait_rtt bR bM eR eM row restored sv present run, history]
  exact saved

#print axioms restore_time_wait_estimate_containment

/-- The native restored row keeps the live settings alongside saved protocol state. -/
def restoredRow {B E : Type} (row : conn.Conn B E) (sv : conn.Incarnation) (mask : U8) :
    conn.Conn B E :=
  { TcpLayerTopTimersTickRto.timeWaitRestoreRow row sv with incarnation.cold_mask := mask, changed := true }

#print axioms savedTw_of_rowsInv
#print axioms restore_time_wait_rtt

theorem if_getLast_iff {α β : Type} (b : Bool) (v : β) (L : List α) (f : α → β)
    (h : (if b then some v else none) = L.getLast?.map f) :
    (b = true ↔ L.isEmpty = false) ∧ (∀ r, L.getLast? = some r → v = f r) := by
  cases b <;> cases hL : L.getLast? <;> simp_all [List.getLast?_eq_none_iff]
  · intro hnil; rw [hnil] at hL; simp at hL

/-- A log in `Phase.synchronized` has the peer's SYN. -/
theorem peerSyn_isSome_of_synchronized (a : Agreed) (p : List Event)
    (h : phase a p = .synchronized) : (peerSyn p).isSome = true := by
  unfold phase at h
  cases hps : (peerSyn p).isSome with
  | true => rfl
  | false => simp [hps, established] at h; split at h <;> cases h

set_option maxHeartbeats 4000000 in
/-- The TIME-WAIT row matches the resumed log. -/
theorem restoredRow_match {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc prev : Inc Msg}
    (sv : conn.Incarnation) (mask : U8)
    (hsv : SavedTw laws config key row inc prev sv)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc)
    (hst : row.state = .SynReceived)
    (y : Rx) (my : RecvMore) (hlast : prev.log.getLast? = some (.entry (.received y my)))
    (hcarry : ∃ z mz, inc.carried = reopenCarried prev.log z mz)
    (hpending : NoPendingEndpointObligations tcpEndpointConfig (resumedNext prev inc).agreed
      (entries (resumedNext prev inc).log) (resumedNext prev inc).start.isReopened)
    (hnames : nm ∈ names (toHostLog l'))
    -- The TIME-WAIT log's path MTU events (`RowMatchesInc.path_room` of the row
    -- before the reopening SYN; v2.2 `reopen_saved_sync` does not carry it yet).
    (hpath : ∀ e ∈ prev.proto.dropLast, ∀ t n,
      (e = .pathMtuReduced t n ∨ e = .pathMtuConfirmed t n) → TcpProtoSpec.fixedHeaderLen + 12 ≤ n)
    -- The TIME-WAIT log's arrivals and keep-alive probes came before the row's clock
    -- (`restore_time_wait` sets last_heard and keep_alive_from to it).
    (hrx_t : ∀ r ∈ rxs prev.proto.dropLast, r.t ≤ row.now.val)
    (hka_t : ∀ t0, lastKeepAliveTime prev.agreed prev.proto.dropLast = some t0 → t0 ≤ row.now.val) :
    RowMatchesInc (bufLaw laws) (runsLaw laws) l' nm (restoredRow row sv mask)
      (resumedNext prev inc) := by
  unfold SavedTw TcpLayerTopTimersTickSlot.ReopenBody at hsv
  dsimp only at hsv
  obtain ⟨hpairPrev, s2, s3, s4, s5, s6, s7, _, s9, _, s11, s12, s13, s14, s15, _,
    _, s18, _, _, _, s22, s23, s24, s25, _, _, _, _, _, _, _,
    s33, s34, s35, s36, s37, s38, _, _, s41, s42, s43, s44, s45, s46, s47, s48,
    s49, _, s51, s52, s53, s54, s55, s56, s57, s58, s59, s60, s61, s62, s63, s64,
    s65, ⟨savedReduced, savedReductionCeiling, savedMarker⟩, s67, _, _, _, s70, s71,
    nagle, cubic, r2, user, keep, keepMs, reports, tos,
    ttl, passive, _, _, hphase, hsynAcked, hackedAll, hsent, hmss, _, _, _, _, hsyns2, _, _,
    savedUna, _, savedFin, savedAck, savedAllowance, savedAcked, savedProbes, savedKarn, savedEnds, savedNative, savedSynAckTs, savedClosed⟩ := hsv
  have howed : owedReplies prev.agreed prev.proto.dropLast = [] := s7
  have hsyns := fun h => (hsyns2 h).1
  have hP : (resumedNext prev inc).proto = prev.proto.dropLast := resumedNext_proto prev inc y my hlast
  have hRead {A : Type} (read : List (Entry Msg) → A) := resumedNext_read_previous prev inc read
  obtain ⟨z, mz, hcarry⟩ := hcarry
  have hSettings := fun defaults => resumedNext_read_settings defaults prev inc y z my mz hlast hcarry
  have hCurrent : settingsNow tcpEndpointConfig (entries (resumedNext prev inc).log) =
      settingsNow tcpEndpointConfig (entries inc.log) := hSettings _
  have hCubic := congrArg Settings.cubic (hSettings {})
  have hUser := congrArg Settings.userTimeout (hSettings {})
  have hPassive := hRead openedPassively openedPassively_snoc_status_or_setting
  have hSent := hRead (sendStream : List (Entry Msg) → _) sendStream_snoc_status_or_setting
  have hRecv := hRead (receivedStream : List (Entry Msg) → _) receivedStream_snoc_status_or_setting
  have hWritten := hRead (written : List (Entry Msg) → _) written_snoc_status_or_setting
  have hSentNew := hRead (sentNew prev.agreed) (fun tr t c _ => sentNew_snoc_status_or_setting _ tr t c)
  have hUrgent := hRead urgentEndOffset urgentEndOffset_snoc_status_or_setting
  have hRto := hRead (rtoAfter tcpEndpointConfig.rto prev.agreed)
    (fun tr t c hc => rtoAfter_snoc_user _ _ tr t c (ne_close_of_isStatusOrSetting hc))
  have hCong := hRead congestionNow (fun tr t c _ => congestionNow_snoc_user tr t c)
  have hDup := hRead (dupAcks prev.agreed) (fun tr t c _ => dupAcks_snoc_user _ tr t c)
  have hRecovery := hRead (inRecovery prev.agreed) (fun tr t c _ => inRecovery_snoc_user _ tr t c)
  have hEpisode := hRead (lossEpisode prev.agreed) (fun tr t c _ => lossEpisode_snoc_user _ tr t c)
  have hRecoveryPoint := hRead (rtoRecoveryPoint prev.agreed) (fun tr t c _ => rtoRecoveryPoint_snoc_user _ tr t c)
  have hReduced := hRead (reducedThisWindow prev.agreed)
    (fun tr t c hc => reducedThisWindow_snoc_user _ tr t c (ne_close_of_isStatusOrSetting hc))
  have hLro := hRead (lastReductionOffset prev.agreed)
    (fun tr t c _ => TcpLayerTopInv.lro_snoc_user _ tr t c)
  have hLive := hRead (fun tr => connectionLive prev.agreed tr prev.start.isReopened)
    (fun tr t c hc => connectionLive_snoc_status_or_setting _ tr _ t c hc)
  have hClosed := hRead (·.any Entry.closeCall) any_closeCall_snoc_status_or_setting
  have hAbort := hRead (·.any Entry.abortCall) (fun tr t c hc => by
    have clear : Entry.abortCall (Entry.user t c : Entry Msg) = false := by
      cases c <;> simp [IsStatusOrSetting, UserCall.isSetting] at hc <;> rfl
    simp [List.any_append, clear])
  have hListen := hRead listening listening_snoc_status_or_setting
  have hJ : proj (entries prev.log.dropLast) = prev.proto.dropLast :=
    proj_entries_dropLast_rx prev.log y my hlast
  have hA : (resumedNext prev inc).agreed = prev.agreed := rfl
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  obtain ⟨at', hfin, hfinseq, hat_lt⟩ := s15
  obtain ⟨hiff38, hval38⟩ := if_getLast_iff _ _ _ _ s38
  set R := restoredRow row sv mask with hR
  have hRst : R.state = .TimeWait := rfl
  have hRfin : R.recv.fin = true := savedFin
  have hRuna : R.send.una = R.send.max := savedUna
  have hRends : R.ends = row.ends := savedEnds
  have noOutstanding : ∀ y : Nat, R.send.una.val ≤ y → y < R.send.max.val → False := by
    intro y hlo hhi
    rw [hRuna] at hlo
    omega
  have sendAdvanced : R.send.iss.val < R.send.una.val := by rw [hRuna]; exact s18
  have noHeld : ∀ r ∈ TcpLayerSackInv.boardOf ((runsLaw laws).view R.early.rows) R.early.len, False := by
    have empty : R.early.len.val = 0 := rfl
    simp [TcpLayerSackInv.boardOf, empty]
  refine TcpLayerTopFrame.rowMatchesInc_of_states [.TimeWait] (List.mem_singleton.mpr hRst) ?_
  intro f hoff
  cases f <;> try exact absurd hoff (by decide)
  case in_names =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    exact hnames
  case not_ended =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    rw [hP]; exact s3
  case not_awaiting_rst =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    rw [hP]; exact s4
  case not_pending_abort =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    rw [hP]; exact s5
  case no_abort_call =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    exact hAbort.trans s6
  case no_owed_rst =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    rw [hP, hA, howed]; intro o ho; cases ho
  case no_pending_obl =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    exact hpending
  case sent_le_now =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    rw [hP]; exact hsent
  case pair_eq =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    exact fun _ => by rw [hRends]; exact hm.pair_eq hft
  case phase_eq =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    rw [hP]; exact hphase
  case listening_eq =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    show listening (entries (resumedNext prev inc).log) = false
    rw [hListen]
    have hps := peerSyn_isSome_of_synchronized _ _ hphase
    have hps' : peerSyn prev.proto.dropLast ≠ none := by
      intro h; rw [h] at hps; cases hps
    unfold listening
    rw [hJ]
    simp only [Bool.and_eq_false_imp, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true, Option.isNone_iff_eq_none, List.isEmpty_iff, and_imp]
    intro _ _ h; exact absurd h hps'
  case agreed_scaling_sync =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    exact fun _ _ => by rw [hP]; exact s47
  case agreed_sack_sync =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    exact fun _ _ h => (h rfl).elim
  case repair_sack_sync =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    exact fun _ => savedNative.repair_sack_sync
  case live_sync =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    exact fun _ => ⟨hLive.trans s9, fun h => by cases h⟩
  case state_sync =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    exact fun _ => by rw [hP]; exact ⟨s2, s11, s12, s13⟩
  case fin_called_iff =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    exact fun _ => by
      rw [hClosed]
      refine ⟨fun _ => s14, fun _ => ?_⟩
      show sv.send.fin ≠ conn.Fin.None
      rw [hfin]; intro h; cases h
  case fin_in_closing =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    exact fun _ => by
      show sv.send.fin ≠ conn.Fin.None
      rw [hfin]; intro h; cases h
  case fin_sent_iff =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    intro _
    rw [hP]
    refine ⟨fun at'' h => ?_, fun h => ?_⟩
    · have h' : sv.send.fin = conn.Fin.Sent at'' := h
      rw [hfin] at h'; cases h'; exact hfinseq
    · have h' : sv.send.fin = conn.Fin.None ∨ sv.send.fin = conn.Fin.Queued := h
      rw [hfin] at h'; rcases h' with h' | h' <;> cases h'
  case snd_sync =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    intro _ _
    rw [hA, hP, hRuna]
    exact ⟨s22, s23, s24, by rw [hsynAcked]; exact (decide_eq_true s18).symm, s25, fun h => absurd rfl h,
      fun h => absurd rfl h⟩
  case unsent_syn_no_syns =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    exact fun _ h => absurd h (Nat.ne_of_gt s18)
  case rcv_sync =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    intro _ _
    rw [hA, hP, hRfin]
    obtain ⟨rs, hrs, hnext, hfd, hq, hpf, hw1, hw2⟩ := s37
    refine ⟨rs, hrs, hnext, hfd, (fun h => by cases h), hpf, hw1, hw2, ?_⟩
    rw [hq]; intro z hz; cases hz
  case rx_ack_window_sync =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    exact fun _ => by rw [hP]; exact s38
  case rx_urgent_sync =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    exact fun _ _ h => by rw [hRfin] at h; cases h
  case early_above_next =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    exact fun _ r hr => (noHeld r hr).elim
  case kept_fin_backed =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    exact fun _ queued => by
      have empty : keptPeerFin R = none := (keptPeerFin_none_iff R).mpr (by simp [hRfin])
      rw [empty] at queued
      cases queued
  case rx_urgent_floor =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    exact fun _ _ h => by rw [hRfin] at h; cases h
  case agreed_sync =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    exact fun _ _ => by rw [hA, hP, hRends]; exact ⟨s42, s43, s44, s45, s46, s48⟩
  case our_syns_ws =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    rw [hP]; exact hsyns
  case crossing_offers =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    exact fun _ hest => by
      rw [hA, hP] at hest
      have hps := peerSyn_isSome_of_synchronized _ _ hphase
      unfold established at hest
      rw [hps, hsynAcked] at hest
      cases hest
  case ts_sync =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    exact fun _ hon => by rw [hP]; have h := s41 hon; exact ⟨fun _ => h.1, h.2⟩
  case settings_sync =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    refine ⟨?_, hCubic.trans cubic, ?_, hUser.trans user, ?_, ?_, ?_, ?_, ?_, hPassive.trans passive⟩
    · exact (congrArg Settings.nagle hCurrent).trans nagle
    · exact (congrArg (fun cfg : Settings => r2AboveR1 tcpEndpointConfig.r1 cfg.r2) hCurrent).trans r2
    · exact (congrArg (fun cfg : Settings => cfg.keepAlive.1) hCurrent).trans keep
    · intro enabled
      exact (congrArg (fun cfg : Settings => cfg.keepAlive.2) hCurrent).trans (keepMs enabled)
    · exact (congrArg Settings.reports hCurrent).trans reports
    · exact (congrArg Settings.diffserv hCurrent).trans tos
    · exact (congrArg Settings.ttl hCurrent).trans ttl
  case cong_sync =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    intro _ _
    unfold rowCongestionHistory rowPreviousLoss rowAvoidanceHistory
    rw [hA, hP, hCong, hDup, hRecovery, hEpisode, hRecoveryPoint, hRends, hRuna]
    refine ⟨s49, s51, s52, s53, s54, s55, s56, ?_, s58, ?_, ?_, ?_, ?_⟩
    · intro ep found
      obtain ⟨recover, flight, lo, hi, budget, last, _⟩ := s57 ep found
      have hLast := hRead
        (fun tr => RoundLast prev.agreed tr R.send_cold.ep_last_seq.val)
        (fun tr t c _ => propext (RoundLast.append_iff (es := [Entry.user t c])
          (fun e he s n h => by subst h; simp at he)))
      refine ⟨recover, flight, lo, hi, budget, fun hpos => ⟨(last hpos).1, ?_⟩, ?_⟩
      · exact Eq.mpr hLast (last hpos).2
      · rintro _ _ _ _ _ _ _ _ ⟨y, hlo, hhi, _⟩ _
        exact (noOutstanding y (hRuna.symm ▸ hlo) hhi).elim
    · exact hiff38
    · intro r hr
      show sv.last_rx_ack_window.val = r.seg.header.window.toNat
      rw [← hval38 r hr]
      have hlt : sv.last_rx_ack_window.val < 2 ^ 16 :=
        sv.last_rx_ack_window.hBounds
      simp [UInt16.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    · rcases s59 with ⟨h0, h1⟩ | ⟨w0, h1, h2⟩
      · rw [h1]; exact h0
      · rw [h1]; exact h2
    · refine ⟨?_, ?_⟩
      · dsimp only
        intro i s n _ _ _ y hy1 hy2
        exact (Nat.not_lt_of_ge hy1 hy2).elim
      · -- the restored row is in TIME-WAIT with nothing outstanding
        unfold rowRepairHistory
        dsimp only
        intro _ _ _ _ _ _ _
        exact ⟨fun h => absurd rfl h,
          fun _ _ _ _ _ _ _ y hy1 hy2 => (noOutstanding y hy1 hy2).elim⟩
  case ecn_sync =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    intro _
    rw [hA, hP, hReduced, hRuna]
    refine ⟨s60, s61, s62, s63, s64, s65, fun h => (savedReduced ?_).1,
      fun h => absurd rfl h, fun h => ?_, savedReductionCeiling, fun g off hoff => ?_⟩
    · rcases h with h | h
      · exact Nat.le_trans (TcpLayerTier1.eceDataEnd_le_max _) (Nat.le_of_lt h)
      · exact h
    · rw [hLro, hSentNew]
      obtain ⟨off, h1, h2⟩ := (savedReduced (by
        rcases h with h | h
        · exact Nat.le_trans (TcpLayerTier1.eceDataEnd_le_max _) (Nat.le_of_lt h)
        · exact h)).2
      exact ⟨off, h1, fun _ => Or.inl h2, fun _ => h2⟩
    · -- the marker's cover: the restored row is the saved TIME-WAIT state
      rw [hLro] at hoff
      rw [hSentNew]
      exact savedMarker (g.resolve_right (fun h => by cases hRst.symm.trans h)) off hoff
  case owed_sync =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    exact fun _ => by rw [hP, hA, howed]; intro r hr; cases hr
  case receive_mss_ok =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    exact fun _ => hmss
  case path_room =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    rw [hP]; exact hpath
  case early_fin_below_edge =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    exact fun _ h => by rw [hRfin] at h; cases h
  case syn_ack_ts_stamps =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    exact fun _ s0 hf => by
      rw [hP] at hf
      refine ⟨fun h => (by cases h), ?_⟩
      rw [savedSynAckTs s0 hf]
      exact s45
  case ecn_setup_syn_ack =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    exact fun _ _ h => absurd (congrArg UScalar.val h) (Nat.ne_of_gt sendAdvanced)
  case syn_unacked_syn_acks =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    exact fun _ h => absurd (congrArg UScalar.val h) (Nat.ne_of_gt sendAdvanced)
  case syn_ack_ts_offer =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    exact fun _ h => absurd (congrArg UScalar.val h) (Nat.ne_of_gt sendAdvanced)
  case stream_closed =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    -- the TIME-WAIT log's closures (saved at the reopen), then only setting calls
    refine StreamClosed.append_eq savedClosed (by rw [hpairPrev]; rfl) (resumedNext_entries prev inc) ?_
    intro e he
    have hs : e.setting = true := (List.mem_filter.mp he).2
    cases e with
    | user t c => trivial
    | _ => simp [Entry.setting] at hs
  case unacked_rx_le =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    intro _
    refine ⟨fun hss => ?_, fun idx rx q hlt hidx hneeds _ hno => ?_⟩
    · rw [hRst] at hss; cases hss
    · rw [hP] at hlt hidx hneeds hno
      rw [hA] at hneeds hno
      obtain ⟨k, tx, hik, hk, hacks⟩ := hackedAll idx rx hidx hneeds
      have hklt : k < prev.proto.dropLast.length := (List.getElem?_eq_some_iff.mp hk).1
      rw [hno k tx hik hklt hk] at hacks
      cases hacks
  case urgent_sync =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    exact fun _ => by rw [hUrgent, hP]; exact s67
  case alive_sync =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    exact fun _ => by
      rw [hP]
      exact ⟨savedProbes, fun _ => ⟨fun r hr => hrx_t r (List.mem_filter.mp hr).1,
        fun r hr => hrx_t r (List.mem_filter.mp hr).1, hka_t⟩, fun live => False.elim (live rfl),
        fun live => False.elim (live rfl)⟩
  case ack_owed_read =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    exact fun _ _ h => by
      change sv.ack_owed = true at h
      rw [savedAck] at h
      cases h
  case ack_allowance_sync =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    exact fun _ _ => by
      rw [hP]
      refine ⟨savedAllowance, savedAcked, ?_⟩
      intro h
      change sv.ack_owed = true at h
      rw [savedAck] at h
      cases h
  case ack_timer_unacked =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    exact fun _ _ h => by
      exfalso; apply h; show conn.Timers.NONE.ack = seq.FAR; unfold conn.Timers.NONE; rfl
  case syn_probe_unanswered =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    exact fun _ h => absurd (congrArg UScalar.val h) (Nat.ne_of_gt sendAdvanced)
  case tw_una_max =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    exact fun _ => ⟨savedUna, savedNative.probe_clear⟩
  case tw_retransmit_clear =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    exact fun _ => by
      show conn.Timers.NONE.retransmit = seq.FAR; unfold conn.Timers.NONE; rfl
  case settings_reads =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    obtain ⟨offer, limit, interval⟩ := hm.settings_reads
    exact ⟨offer.trans (congrArg Settings.timestamps (hSettings {})).symm,
      limit.trans (congrArg Settings.challengeLimit hCurrent).symm,
      interval.trans (congrArg Settings.challengeIntervalMs hCurrent).symm⟩
  case retrans_sync =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    exact fun _ h => absurd h (by change ¬ sv.send.una.val < sv.send.max.val; rw [savedUna]; omega)
  case rto_sync =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    exact fun _ => by rw [hA, hRto]; exact ⟨s70, s71⟩
  case retrans_timer_ge_lastSend =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    exact fun _ h => by
      exfalso; apply h; show conn.Timers.NONE.retransmit = seq.FAR; unfold conn.Timers.NONE; rfl
  case last_send_rto =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    exact fun _ _ y _ _ hout _ => by
      exfalso
      rw [hP, hA] at hout
      unfold outstanding at hout
      rw [s23, s24, UInt32.sub_self] at hout
      simp [TcpLayerAcceptable.inRange32_eq] at hout
  case karn_sync =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    exact fun _ => by
      refine ⟨?_, ?_, ?_⟩
      · intro h
        change sv.karn.active = true at h
        rw [savedKarn] at h
        cases h
      · intro _ _ i s n _ _ _ _ y hy1 hy2
        exact (noOutstanding y hy1 hy2).elim
      · intro h
        change sv.karn.active = true at h
        rw [savedKarn] at h
        cases h
  case sent_before =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    intro _ y hy1 hy2
    exfalso
    have h1 : textStart R = sv.send.max.val := by
      change max sv.send.una.val (sv.send.iss.val + 1) = _
      rw [savedUna]; omega
    have h2 : R.send_buffer.len.val = 0 := rfl
    rw [h1] at hy1; rw [h1, h2] at hy2
    omega
  case written_eq =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    intro _
    rw [hA, hWritten, hSentNew]
    have h1 : textStart R = sv.send.max.val := by
      change max sv.send.una.val (sv.send.iss.val + 1) = _
      rw [savedUna]; omega
    have h2 : R.send_buffer.len.val = 0 := rfl
    have h3 : R.send.max.val = sv.send.max.val := rfl
    rw [h1, h2, h3, s36, Nat.max_self]
    simp
  case send_buf_bytes =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    intro _
    rw [hSent]
    have h1 : textStart R = sv.send.max.val := by
      change max sv.send.una.val (sv.send.iss.val + 1) = _
      rw [savedUna]; omega
    have hfR : R.send.fin = conn.Fin.Sent at' := hfin
    have hunaR : R.send.una.val = sv.send.max.val := congrArg UScalar.val savedUna
    have hissR : R.send.iss.val = sv.send.iss.val := rfl
    have h2 : R.send_buffer.len.val = 0 := rfl
    rw [hfR, h1, h2, hissR, hunaR]
    simp only [hat_lt, ↓reduceIte]
    refine ⟨by rw [s35]; omega, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  case recv_buf_bytes =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    intro _ _
    rw [hA, hRecv, hP, hRfin]
    have h2 : R.recv_buffer.len.val = 0 := rfl
    refine ⟨by rw [h2, s34]; rfl, ?_, (fun _ h => by cases h), fun k hk => absurd hk (by rw [h2]; omega)⟩
    show sv.recv.next.val - 1 = sv.recv.irs.val + 1 + _
    exact s33
  case recv_early_bytes =>
    dsimp only [TcpLayerTopFrame.Fld.holds]
    exact fun _ _ r hr => (noHeld r hr).elim
  case early_last_newest => exact TcpLayerTopSackNewest.earlyLastNewest_of_len_zero rfl

#print axioms restoredRow_match

end TcpLayerTopHandshakeSynRecvEndNextResumed
