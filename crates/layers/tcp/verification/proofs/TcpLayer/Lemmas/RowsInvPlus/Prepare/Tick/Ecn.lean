import TcpLayer.Lemmas.Timers.Tick.TimerMade
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Row.IdleProbeFar
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Iw.Frames
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.Frame.Frame
import TcpLayer.Lemmas.Row.Reads.Frame.OfStates
import TcpLayer.Lemmas.Row.Reads.Log
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate.Idle
import TcpLayer.Lemmas.Row.Recovery.R1.Rx
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.RtoSyncReceived
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.Sack.Merge.SackIsLostOfHistory
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Tick.Probe
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Ecn.Rel
import TcpLayer.Lemmas.Timers.Tick.Ecn.Shape.TickEcnShape
import TcpLayer.Lemmas.Timers.Tick.Now
import TcpLayer.Lemmas.Timers.Tick.RecordInputs
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Return.Rows
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskEval
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopRowsInvPlusPrepare: the row tick that releases the ECN hold -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowRecovery (RowRecovery KarnUnsampled RtoEst LastSendLe)
open TcpLayerTopRowReads (RowReads SynSentFresh CrossingTaken CrossingAwaited
  OurSynIss PeerSynIrs UnsentWnd UnsentCrossing AwaitedSyns ReopenedSettled FinAckOwed
  AwaitedFresh SynRecvMaxLe)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock step_clock_eq)
open TcpLayerTopTimersTickEcnMain (EcnReleased tick_ecn_main)
open TcpLayerTopTimersTickProbe (written TimersLogged)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec add_ok)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusPrepare

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section RowTickOfferAndPreparePlus

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

private theorem deferredRtoOrigin_snoc_timer_none (a : Agreed) (tr : List (Entry Msg)) (t : Nat)
    (hdef : deferredRtoOrigin a tr = none) :
    deferredRtoOrigin a (tr ++ [.timerExpired t]) = none := by
  unfold deferredRtoOrigin at hdef ⊢
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only
  rw [hdef]

private theorem rtoAfter_snoc_timer_idle (a : Agreed) (tr : List (Entry Msg)) (t : Nat)
    (heo : earliestOutstanding a (proj tr) = none)
    (hdef : deferredRtoOrigin a tr = none) :
    rtoAfter tcpEndpointConfig.rto a (tr ++ [.timerExpired t]) =
      rtoAfter tcpEndpointConfig.rto a tr := by
  have hp : proj (tr ++ [.timerExpired t]) = proj tr := by
    unfold proj; rw [List.filterMap_append]; simp [Entry.event?]
  have hdef' := deferredRtoOrigin_snoc_timer_none a tr t hdef
  unfold rtoAfter
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  dsimp only [rtoStep, earliestRtoPosition]
  simp [hp, heo, hdef, hdef']

/-- The main step of a tick that releases an ECN hold (`EcnReleased`) keeps the invariants with
the row records, on the host that holds the step's row. -/
theorem ecn_release_main_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row main : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw} {cs : Nat → List (Inc Msg)}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (oldNotBefore : NotBeforeInv deviceMtu mem laws s cs l) (oldDue : DueInv deviceMtu mem laws s cs l)
    (clock : s.clock = now) (slot : SlotSome mem s at_ row)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (release : TcpLayerTopTimersTickEcnShape.TickEcnRelease row now)
    (noHandoff : row.retrans.first_handoff = .None)
    (released : EcnReleased mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now > row.now then now else row.now } main now) :
    ∃ es, TcpTopRel mem laws config key cookieKey deviceMtu (written s back main) (l ++ es) h ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At now.val es ∧
      (∀ e ∈ es, TimerMade (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) e) ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es now.val now.val ∧
      TcpLayerTopTimersTickRelOut.TickFrame mem s (written s back main) at_ ∧
      ∃ cs',
        HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
          (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
        RowsInvPlus mem laws config key cookieKey deviceMtu (written s back main) cs' (l ++ es) ∧
        NotBeforeInv deviceMtu mem laws (written s back main) cs' (l ++ es) ∧
        DueInv deviceMtu mem laws (written s back main) cs' (l ++ es) ∧
        (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
        TimersLogged (cs (slotRecordId at_ row)) (cs' (slotRecordId at_ row)) ∧
        main.generation = row.generation ∧ main.state = row.state := by
  have noRetry := TcpLayerTopTimersTickRecordInputs.ecnRelease_no_rto_of_rowsInvPlus
    hRows slot (clock.symm ▸ release) noHandoff
  have rowReads := TcpLayerTopTimersTickRecordInputs.ecnRelease_reads_of_rowsInvPlus hRows slot
    release noHandoff
  obtain ⟨⟨es, atNow, own, timed, keptRel, cs', reads', rows', notBefore', due', off, lastLog⟩,
      gen, _, state⟩ :=
    TcpLayerTopTimersTickEcnRel.tick_row_ecn_release_rel_with_last rel hR hRows.1 oldNotBefore
      oldDue clock slot read release (fun inc hlast => by simpa only [clock] using noRetry inc hlast)
      rowReads.1 rowReads.2 released
  have logged : TimersLogged (cs (slotRecordId at_ row)) (cs' (slotRecordId at_ row)) := by
    obtain ⟨pre, inc, before, ⟨-, after⟩ | ⟨-, after⟩⟩ := lastLog <;> rw [before, after]
    · exact .refl _
    · exact .of_snoc rfl (TcpLayerTopTimersTickEcnRfc.entries_extendLast inc _)
        fun e member => by rw [List.mem_singleton.mp member]; trivial
  have written_ := TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := main) read
  have frame := TcpLayerTopTimersTickRelOut.tickFrame_of_slotUpdate written_ rfl rfl
  have slot1 := (TcpLayerTopTimersTickFrame.slot_cases written_ slot at_ main).2 (Or.inl ⟨rfl, rfl⟩)
  have hnow_le : row.now.val ≤ now.val := clock ▸ rel.clock_inv.row_now_le at_ row slot
  have hft : HasFourTuple row.state := release.four
    (TcpLayerTopTimersTickSlot.slotInv_of_invs rel.clock_inv rel.host_queue hRows.1 oldNotBefore
      oldDue slot)
  obtain ⟨rowI, r2, a', at', pt', wt', hk, hr2, hack_s, _, _, hrow1⟩ := released
  obtain ⟨mask, hm, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { rowI with
      incarnation.timers := { rowI.timers with retransmit := seq.FAR },
      incarnation.ecn := TcpLayerTier1.releasedEcn rowI }
  have hr2eq : r2 = { rowI with
      incarnation.cold_mask := mask,
      incarnation.timers := { rowI.timers with retransmit := seq.FAR },
      incarnation.ecn := TcpLayerTier1.releasedEcn rowI } := ok_inj (hr2.symm.trans hm)
  have hlimRow : (main.cold_mask.val &&& conn.COLD_LIMITED.val) =
      (row.cold_mask.val &&& conn.COLD_LIMITED.val) := by
    have h := TcpLayerTopTimersTickRow.refresh_cold_mask_lim_of _ _ _ _ _ mask hm
    obtain ⟨_, _, _, _, _, -, hrI⟩ := TcpLayerTopTimersTickReturnRows.idleKept_eq hk
    rw [hrow1, hr2eq]
    refine h.trans ?_
    rw [hrI]
  have hiwRow : (main.cold_mask.val &&& conn.COLD_IW.val) =
      (row.cold_mask.val &&& conn.COLD_IW.val) := by
    have h := TcpLayerTopTimersTickRow.refresh_cold_mask_iw_of _ _ _ _ _ mask hm
    obtain ⟨_, _, _, _, _, -, hrI⟩ := TcpLayerTopTimersTickReturnRows.idleKept_eq hk
    rw [hrow1, hr2eq]
    refine h.trans ?_
    rw [hrI]
  obtain ⟨_, _, _, _, _, -, hrI⟩ := TcpLayerTopTimersTickReturnRows.idleKept_eq hk
  have hI_fields :
      rowI.state = row.state ∧ rowI.reopen = row.reopen ∧ rowI.now = now ∧
      rowI.send = row.send ∧ rowI.congestion = row.congestion ∧
      rowI.send_cold = row.send_cold ∧ rowI.retrans = row.retrans ∧
      rowI.karn = row.karn ∧ rowI.rtt = row.rtt ∧
      rowI.incarnation.last_send = row.incarnation.last_send ∧
      rowI.agreed = row.agreed ∧ rowI.ends = row.ends ∧
      rowI.keep_alive_ms = row.keep_alive_ms ∧
      rowI.probes_unanswered = row.probes_unanswered ∧
      rowI.ecn = row.ecn ∧ rowI.challenge = row.challenge ∧
      rowI.probe_answered = row.probe_answered ∧ rowI.recv = row.recv ∧
      rowI.recv_cold = row.recv_cold ∧ rowI.sacked = row.sacked ∧
      rowI.opened = row.opened ∧
      rowI.last_ack_sent = row.last_ack_sent ∧
      rowI.offer_timestamps = row.offer_timestamps := by
    rcases hk with rfl | ⟨r_mid, _, rfl, rearmed⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;>
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨i_st, i_reop, i_now, i_send, i_cong, i_sc, i_ret, i_karn, i_rtt, i_ls,
    i_ag, i_ends, i_ka, i_pu, i_ecn, i_chal, i_pa, i_recv, i_rc, i_sack,
    i_open, i_la, i_ot⟩ := hI_fields
  have i_da : TcpEffect.DelayedAck row rowI :=
    match (TcpLayerTopTimersTickCalmIdle.idleKept_fields hk).delayed_ack with
    | .kept (ack_owed := a) (timer := t) => .kept a t
    | .owedNow (eligible := e) (flight_empty := f) (delayed_ack := d)
        (ack_owed := a) (timer := t) => .owedNow e f d a t
  have i_buf : rowI.send_buffer = row.send_buffer := by
    rcases hk with rfl | ⟨r_mid, _, rfl, rearmed⟩
    · rfl
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
  have i_early : rowI.early = row.early := by
    rcases hk with rfl | ⟨r_mid, _, rfl, rearmed⟩
    · rfl
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
  have i_isn : rowI.isn = row.isn := by
    rcases hk with rfl | ⟨r_mid, _, rfl, rearmed⟩
    · rfl
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
  have i_res : rowI.incarnation.resend = row.incarnation.resend := by
    rcases hk with rfl | ⟨r_mid, _, rfl, rearmed⟩
    · rfl
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
  have i_flight : rowI.flight = row.flight := by
    rcases hk with rfl | ⟨r_mid, _, rfl, rearmed⟩
    · rfl
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
  have g_flight : main.flight = row.flight := by rw [hrow1, hr2eq]; exact i_flight
  have g_res : main.incarnation.resend = row.incarnation.resend := by rw [hrow1, hr2eq]; exact i_res
  have g_isn : main.isn = row.isn := by rw [hrow1, hr2eq]; exact i_isn
  have g_st : main.state = row.state := by rw [hrow1, hr2eq]; exact i_st
  have g_reop : main.reopen = row.reopen := by rw [hrow1, hr2eq]; exact i_reop
  have g_now : main.now = now := by rw [hrow1, hr2eq]; exact i_now
  have g_send : main.send = row.send := by rw [hrow1, hr2eq]; exact i_send
  have g_cong : main.congestion = row.congestion := by rw [hrow1, hr2eq]; exact i_cong
  have g_sc : main.send_cold = row.send_cold := by rw [hrow1, hr2eq]; exact i_sc
  have g_ret : main.retrans = row.retrans := by rw [hrow1, hr2eq]; exact i_ret
  have g_karn : main.karn = row.karn := by rw [hrow1, hr2eq]; exact i_karn
  have g_rtt : main.rtt = row.rtt := by rw [hrow1, hr2eq]; exact i_rtt
  have g_ls : main.incarnation.last_send = row.incarnation.last_send := by rw [hrow1, hr2eq]; exact i_ls
  have g_ag : main.agreed = row.agreed := by rw [hrow1, hr2eq]; exact i_ag
  have g_ends : main.ends = row.ends := by rw [hrow1, hr2eq]; exact i_ends
  have g_ka : main.keep_alive_ms = row.keep_alive_ms := by rw [hrow1, hr2eq]; exact i_ka
  have g_pu : main.probes_unanswered = row.probes_unanswered := by rw [hrow1, hr2eq]; exact i_pu
  have g_ecn_ece : main.ecn.ece_owed = row.ecn.ece_owed := by rw [hrow1, hr2eq]; exact congrArg (·.ece_owed) i_ecn
  have g_ecn_hold : main.ecn.timer_hold = false := by
    rw [hrow1, hr2eq]
    change (TcpLayerTier1.releasedEcn rowI).timer_hold = false
    rfl
  have g_tret : main.timers.retransmit = seq.FAR := by rw [hrow1, hr2eq]
  have g_chal : main.challenge = row.challenge := by rw [hrow1, hr2eq]; exact i_chal
  have g_pa : main.probe_answered = row.probe_answered := by rw [hrow1, hr2eq]; exact i_pa
  have g_recv : main.recv = row.recv := by rw [hrow1, hr2eq]; exact i_recv
  have g_rc : main.recv_cold = row.recv_cold := by rw [hrow1, hr2eq]; exact i_rc
  have g_sack : main.sacked = row.sacked := by rw [hrow1, hr2eq]; exact i_sack
  have g_open : main.opened = row.opened := by rw [hrow1, hr2eq]; exact i_open
  have g_la : main.last_ack_sent = row.last_ack_sent := by rw [hrow1, hr2eq]; exact i_la
  have g_buf : main.send_buffer = row.send_buffer := by rw [hrow1, hr2eq]; exact i_buf
  have g_early : main.early = row.early := by rw [hrow1, hr2eq]; exact i_early
  have g_ackm : row.ack_owed = true → main.ack_owed = true := by
    intro ho
    rw [hrow1]
    split at hack_s
    · exact hack_s.1
    · exact hack_s.1.trans (by rw [hr2eq]; exact i_da.owed_mono ho)
  have g_offer : TcpLayerUser.connSynTimestampOffer main = TcpLayerUser.connSynTimestampOffer row := by
    unfold TcpLayerUser.connSynTimestampOffer; rw [g_sc]; rw [hrow1, hr2eq]; dsimp only; rw [i_ot]
  have g_fao : FinAckOwed row → FinAckOwed main := fun old => by
    by_cases hd : r2.timers.ack.val ≤ now.val ∧ r2.timers.ack.val < seq.FAR.val
    · rw [ite_eq_left hd] at hack_s
      apply TcpLayerTopRowReads.finAckOwed_of_owed
      rw [hrow1]; exact hack_s.1
    · rw [ite_eq_right hd] at hack_s
      match i_da with
      | .kept (ack_owed := ha) (timer := ht) =>
        have hr2_tack : r2.timers.ack = row.timers.ack := by rw [hr2eq]; exact ht
        have hr2_ack : r2.ack_owed = row.ack_owed := by rw [hr2eq]; exact ha
        refine TcpLayerTopRowReads.finAckOwed_of_same old g_st (congrArg (·.fin) g_recv) ?_ ?_
        · rw [hrow1]; exact hack_s.2.trans hr2_tack
        · intro ho; rw [hrow1]; exact hack_s.1.trans (hr2_ack.trans ho)
      | .owedNow (ack_owed := ha) .. =>
        apply TcpLayerTopRowReads.finAckOwed_of_owed
        rw [hrow1]; exact hack_s.1.trans (by rw [hr2eq]; exact ha)
  have g_ack_ss : ∀ inc, RowRecords deviceMtu (runsLaw laws) row inc →
      main.state = .SynSent → main.timers.ack = seq.FAR := by
    intro inc hr0 hss
    have hss0 : row.state = .SynSent := g_st ▸ hss
    have hr2_ack : r2.timers.ack = seq.FAR := by
      rw [hr2eq]
      exact i_da.timer_cases.elim id (fun ht => ht.trans (hr0.2.1.syn_sent hss0).ack_far)
    have hnd : ¬ (r2.timers.ack.val ≤ now.val ∧ r2.timers.ack.val < seq.FAR.val) := by
      rw [hr2_ack]; exact fun h0 => Nat.lt_irrefl _ h0.2
    rw [ite_eq_right hnd] at hack_s
    rw [hrow1]
    exact hack_s.2.trans hr2_ack
  have hRecords' : RecordsInv deviceMtu laws (written s back main) cs' := by
    refine TcpLayerTopRowsInvPlusSteps.recordsInv_of_tickFrame hRows.2 frame slot slot1 off ?_
      (fun _ => .of_four (by rw [g_st]; exact hft))
    intro old
    rw [TcpLayerTopRowsInvPlusSteps.recordId_of_generation gen]
    obtain ⟨pre, inc, lastOld, cases⟩ := lastLog
    have hlast_some : (cs (slotRecordId at_ row)).getLast? = some inc := by rw [lastOld]; simp
    have hr0 : RowRecords deviceMtu (runsLaw laws) row inc := old.last inc hlast_some
    rw [lastOld] at old
    rcases cases with ⟨htw, _⟩ | ⟨hntw, lastNew⟩
    · have hft_wf := (hRows.1.slot_wf at_ row slot).connected
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, inc0, last0, rmi0, _⟩ := hft_wf hft
      rw [hlast_some] at last0
      obtain rfl := Option.some.inj last0
      have hfinite := release.retransmit_due.2
      rw [rmi0.tw_retransmit_clear htw] at hfinite
      exact (Nat.lt_irrefl _ hfinite).elim
    · rw [lastNew]
      refine old.of_snoc (fun _ => ?_) ?_ (retry := ?_) (expiry := ?_)
      rotate_left
      · exact TcpLayerTopTimersTickCloseRow.orphanDeadlineStep_quiet
          (TcpLayerTopTimersTickEcnRfc.entries_extendLast inc (.timerExpired now.val)) rfl rfl rfl g_st
          (by rw [hrow1, hr2eq, hrI]) (by rw [hrow1, hr2eq, hrI]) (by rw [hrow1, hr2eq, hrI])
      · -- the release keeps the table and the send positions; the log grows by a timer
        exact fun retry => TcpLayerPathRetry.RowRetry.of_silent (es := [.timerExpired now.val])
          retry g_flight
          (congrArg (·.una) g_send) (congrArg (·.max) g_send) (congrArg (·.fin) g_send)
          (congrArg (·.send_mss) g_ag) (fun four => g_st ▸ four) rfl
          (by
            show entries (TcpLayerTopFrame.Inc.appendOwn inc [.entry (.timerExpired now.val)]).log = _
            rw [TcpLayerTopFrame.appendOwn_entries]; rfl)
          (fun e member => by rw [List.mem_singleton] at member; subst member; rfl)
      · intro _ silent _ _
        have added := TcpLayerTopTimersTickEcnRfc.entries_extendLast inc (.timerExpired now.val)
        have prior := silent.of_extension added rfl (TcpLayerSynExpiry.activeOpen_frame added rfl)
        obtain ⟨_, _, _, rmi⟩ := TcpLayerTopTimersTickRecordInputs.rowMatchesInc_of_last hRows.1 slot hft hlast_some
        obtain ⟨_, _, _, trace⟩ := (hR.1 _ rmi.in_names).2.2.2.2.2.2.2.2 inc (List.mem_of_getLast? hlast_some)
        have state := TcpLayerTopRowsInvPlus.synSent_of_silent hft trace.1 rmi.phase_eq prior
        exact Bool.noConfusion ((hr0.2.1.syn_sent state).hold_clear.symm.trans release.timer_held)
      set inc' := TcpLayerTopRecoverable.extendLast inc (.entry (.timerExpired now.val))
      have hinc'_ag : inc'.agreed = inc.agreed := rfl
      have hinc'_ent : entries inc'.log = entries inc.log ++ [.timerExpired now.val] := by
        show entries (TcpLayerTopFrame.Inc.appendOwn inc [.entry (.timerExpired now.val)]).log = _
        rw [TcpLayerTopFrame.appendOwn_entries]; rfl
      have hinc'_proto : inc'.proto = inc.proto := by
        change proj (entries inc'.log) = proj (entries inc.log)
        rw [hinc'_ent]; unfold proj; rw [List.filterMap_append]; simp [Entry.event?]
      have hsack_wf := (hRows.1.slot_wf at_ row slot).sack_board
      have hft_wf := (hRows.1.slot_wf at_ row slot).connected
      obtain ⟨_, issUna, unaNext, nextMax, _, flightLe, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, inc0, last0, rmi0, _⟩ := hft_wf hft
      rw [hlast_some] at last0
      obtain rfl := Option.some.inj last0
      have huna_max_le : row.send.una.val ≤ row.send.max.val := unaNext.trans nextMax
      have hnot_lt : ¬ row.send.una.val < row.send.max.val := release.no_outstanding
      have huna_max : row.send.una = row.send.max := UScalar.eq_of_val_eq (by omega)
      have heo : earliestOutstanding inc.agreed inc.proto = none := by
        rw [TcpLayerTopTimersTickRow.earliestOutstanding_of_row rmi0 hft issUna huna_max_le (span_of_room flightLe),
          ite_eq_right hnot_lt]
      have heo' : earliestOutstanding inc.agreed (proj (entries inc.log)) = none := heo
      have hdef0 : deferredRtoOrigin inc.agreed (entries inc.log) = none :=
        (hr0.1.handoff_sync hft huna_max).2 noHandoff
      have ⟨hrec0, hrd0, hpath0, _⟩ := hr0
      refine ⟨?_, ?_, ?_, ?_⟩
      · -- `RowRecovery main inc'`
        refine
          TcpLayerTopRowRecovery.RowRecovery.of_idle (Nat.le_of_eq (by rw [g_send, huna_max]))
          { r1 := fun _ => TcpLayerTopRowRecovery.R1Row.of_idle
              (Nat.le_of_eq (by rw [g_send, huna_max])) (by rw [g_ret]; exact noHandoff)
              (by change earliestOutstanding inc'.agreed inc'.proto = none
                  rw [hinc'_ag, hinc'_proto]; exact heo)
              (by rw [hinc'_ag, hinc'_ent]; exact deferredRtoOrigin_snoc_timer_none _ _ _ hdef0)
            iw_count := by
              iw_same hrec0.iw_count [hiwRow, hrow1, hr2eq, hrI]
                (TcpLayerTopRowRecovery.iwLogKept_append_silent hinc'_ag hinc'_ent
                  (TcpLayerTopRowIwFrames.silent_singleton (TcpLayerTopRowIwFrames.silent_timer _)))
            lt_credit := TcpLayerTopRowIwFrames.ltCredit_of_idle hrec0.lt_credit hrec0.dup_idle (fun hf => g_st ▸ hf)
              huna_max (by rw [g_sc])
              (TcpLayerTopRowIwFrames.est_of_append_silent hinc'_ag hinc'_ent
                (TcpLayerTopRowIwFrames.silent_singleton (TcpLayerTopRowIwFrames.silent_timer _)))
              (fun t e => t (g_st.trans e))
            newreno_sync := fun _ hsyn => by
              rw [g_send, g_cong]
              rw [g_send] at hsyn
              rw [hinc'_ag, hinc'_ent, TcpLayerTopRowRecovery.newRenoRecoveryEnd_snoc_timer]
              simp only [heo', Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hdef0]
              exact hrec0.newreno_sync hft hsyn
            limited_sync := fun _ _ _ _ => by
              rw [hinc'_ag, hinc'_ent, TcpLayerTopRowRecovery.limitedSent_snoc_timer]
              exact Nat.zero_le _
            rto_sync := fun _ hsyn rp hrp => by
              rw [g_send, g_cong]
              rw [g_send] at hsyn
              rw [hinc'_ag, hinc'_ent, TcpLayerTopRowRecovery.rtoRecoveryPoint_snoc_timer] at hrp
              simp only [heo', Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hrp
              exact hrec0.rto_sync hft hsyn rp hrp
            handoff_sync := fun _ _ => by
              rw [g_ret, noHandoff]
              refine ⟨(fun hd => nomatch hd), fun _ => ?_⟩
              rw [hinc'_ag, hinc'_ent]
              exact deferredRtoOrigin_snoc_timer_none inc.agreed (entries inc.log) now.val hdef0
            syn_resent_timeout := fun hss hsyns => by
              rw [hinc'_proto] at hsyns
              rw [g_cong]
              exact hrec0.syn_resent_timeout (g_st ▸ hss) hsyns
            karn_unsampled :=
              TcpLayerTopRowRecovery.karnUnsampled_snoc hrec0.karn_unsampled
                (fun hf => g_st ▸ hf) (congrArg (·.stamps) g_ag) g_karn
                (congrArg (·.una) g_send) (congrArg (·.max) g_send)
                hinc'_ag hinc'_ent (fun _ _ h => by cases h)
            rto_est_sync := fun _ => by
              rw [g_rtt, hinc'_ag, hinc'_ent, rtoAfter_snoc_timer_idle inc.agreed (entries inc.log) now.val heo hdef0]
              exact hrec0.rto_est_sync hft
            last_send_sync := fun _ t0 ht0 => by
              unfold TcpLayerTopRowRecovery.lastTextSendAt at ht0
              change ((txs inc'.proto).filter _).getLast?.map _ = some t0 at ht0
              rw [hinc'_proto] at ht0
              rw [g_ls]
              exact hrec0.last_send_sync hft t0 ht0
            deferred_origin := fun _ => TcpLayerTopRowRecovery.DeferredOriginRowInv.of_none
              (by rw [g_ret]; exact noHandoff) g_tret
              (by
                rw [hinc'_ag, hinc'_ent]
                exact TcpLayerTopRowRecovery.syn_prefix_sync_snoc_timer _ _ _
                  (hrec0.deferred_origin hft).syn_prefix_sync)
              ((hrec0.deferred_origin hft).idle_probe_far.of_send (fun _ => hft) g_send
                (by rw [g_ret]))
            timer_start := .of_idle (Nat.le_of_eq (by rw [g_send, huna_max])) (by rw [g_ret]; exact noHandoff)
            hold_start := hrec0.hold_start.release hinc'_ag hinc'_ent (by simp)
              (fun f => ⟨hft, fun t => f.2 (g_st.trans t)⟩) g_ecn_hold
              (by rw [g_ret]; exact fun put => nomatch noHandoff.symm.trans put)
            una_since_far := TcpLayerTopRowRecovery.UnaSinceFar.of_disarmed g_tret
            fast_gate := TcpLayerTopRowRecovery.FastGate.of_idle_row hrec0.fast_gate
              (fun hf => g_st ▸ hf) (by rw [g_st]) (by rw [g_send]) (by rw [g_send])
              (by rw [g_cong]) (by rw [g_cong]) (by rw [g_cong]) (by rw [g_ag]) g_res
              (by rw [g_sc]) (by rw [g_sc]) (by rw [g_sc]) (by rw [g_sc]) (by
                intro fast
                by_cases hss : row.state = .SynSent
                · exact (hrd0.syn_sent hss).not_fast fast
                by_cases hsr : row.state = .SynReceived
                · exact (hrd0.syn_recv_fresh hsr).not_fast fast
                have hst : row.state = .Established ∨ row.state = .FinWait1 ∨
                    row.state = .FinWait2 ∨ row.state = .CloseWait ∨ row.state = .Closing ∨
                    row.state = .LastAck := by
                  revert hft hss hsr hntw
                  cases row.state <;> simp [HasFourTuple]
                have hsynSent : row.send.iss.val < row.send.max.val :=
                  TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows.1 hR slot hst hlast_some
                    rmi0
                exact TcpLayerTopRowRecovery.not_fast_of_idle_row hrec0 hrd0.fast_una_le hft
                  hsynSent (congrArg UScalar.val huna_max) fast)
              (fun h h0 => h (hlimRow.symm.trans h0))
            dup_idle := TcpLayerTopRowRecovery.dupIdle_of_zero (by rw [hinc'_ag, hinc'_ent, TcpLayerTopRowRecovery.dupAcks_snoc_timer_zero])
            spec_round := TcpLayerTopRowRecovery.specRound_of_rto (es := []) hinc'_ag hinc'_ent
              (fun _ impossible => nomatch impossible)
            resent_sync := hrec0.resent_sync.timer_idle (fun hf => g_st ▸ hf)
              (congrArg (·.iss) g_send) (congrArg (·.una) g_send) (congrArg (·.max) g_send) (by rw [g_sc]) (by rw [g_cong])
              (Nat.le_of_eq (by rw [huna_max])) heo' hinc'_ag hinc'_ent (fun _ h => by cases h) }
      · -- `RowReads main inc'`
        refine TcpLayerTopRowReads.RowReads.frame hrd0 ([.ackOwed, .timersAck, .timersRetransmit] ++ TcpLayerTopRowReads.unreadParts)
          (by parts_by [g_st, g_ka, g_pu, g_ag, g_send, g_now, hnow_le, g_recv, g_rc, g_sc, g_ret, g_open, g_cong, g_pa, g_reop, g_offer, g_la, g_buf, g_rtt,
            g_early])
          ([.ecnHold, .reducedUntil, .persist])
          (by xparts_by [g_ret, g_chal, g_isn, g_sc, g_ecn_ece, g_res])
          (.challenge :: TcpLayerTopRowReads.RObs.protoGroups)
          (fun o ho => by
            rcases List.mem_cons.mp ho with rfl | ho
            · exact TcpLayerTopRowReads.RObs.challenge_of_append hinc'_ag _ hinc'_ent
            · exact TcpLayerTopRowReads.RObs.kept_of_proto hinc'_ag hinc'_proto o ho)
          TcpLayerTopRowReads.allStates
          (TcpLayerTopRowReads.mem_allStates _) ?_
        reads_rest
        case fast_recover_lt_ru =>
          -- SND.UNA = SND.MAX: fast recovery would have SND.UNA <= recover (`fast_una_le`) and,
          -- once our SYN is out, recover + 1 <= SND.MAX (`newreno_sync`); SYN-SENT and
          -- SYN-RECEIVED rows have no fast recovery
          refine TcpLayerTopRowReads.fastRecoverLtRu_of_not_fast ?_
          intro fast
          rw [g_cong] at fast
          by_cases hss : row.state = .SynSent
          · exact (hrd0.syn_sent hss).not_fast fast
          by_cases hsr : row.state = .SynReceived
          · exact (hrd0.syn_recv_fresh hsr).not_fast fast
          have hst : row.state = .Established ∨ row.state = .FinWait1 ∨ row.state = .FinWait2 ∨
              row.state = .CloseWait ∨ row.state = .Closing ∨ row.state = .LastAck := by
            revert hft hss hsr hntw
            cases row.state <;> simp [HasFourTuple]
          have hsynSent : row.send.iss.val < row.send.max.val :=
            TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows.1 hR slot hst hlast_some rmi0
          have hle := hrd0.fast_una_le hft fast
          have hnr := hrec0.newreno_sync hft hsynSent
          cases he : newRenoRecoveryEnd inc.agreed (entries inc.log) with
          | none => have := hnr.2 he; omega
          | some e =>
            have hu := congrArg UScalar.val huna_max
            rcases (hnr.1 e he).2.2 with h | ⟨_, _, hnf⟩
            · omega
            · exact hnf fast
        case iss_guard =>
          -- the release clears the hold and puts the marker at the data end
          refine TcpLayerTopRowReads.issGuard_of_marker g_ecn_hold ?_ (fun st hu _ _ => by
            rw [g_st] at st
            rw [g_send] at hu
            have h0 := (hrd0.iss_guard st hu).1
            rw [release.timer_held] at h0
            cases h0)
          have hred : main.ecn.reduced_until = TcpLayerTier1.eceDataEnd rowI.send := by
            rw [hrow1, hr2eq]; rfl
          have hs : rowI.send = main.send := by rw [hrow1, hr2eq]
          rw [hred, hs]
        case syn_sent =>
          intro hss
          have hss0 : row.state = .SynSent := g_st ▸ hss
          have sf0 := hrd0.syn_sent hss0
          exact
            { ack_far := g_ack_ss inc hr0 hss
              unacked_zero := by rw [g_recv]; exact sf0.unacked_zero
              urgent_clear := by rw [g_rc]; exact sf0.urgent_clear
              no_kept_fin := by rw [g_recv, g_rc]; exact sf0.no_kept_fin
              no_owed := by rw [hinc'_ag, hinc'_proto]; exact sf0.no_owed
              ts_bytes_zero := by rw [g_sc]; exact sf0.ts_bytes_zero
              ts_bytes_at_le := by rw [g_sc, g_now]; exact le_trans sf0.ts_bytes_at_le hnow_le
              prev_loss_zero := by rw [g_sc]; exact sf0.prev_loss_zero
              ece_clear := by rw [g_ecn_ece]; exact sf0.ece_clear
              hold_clear := g_ecn_hold
              early_far := by rw [g_rc]; exact sf0.early_far
              bytes_zero := fun t => by rw [hinc'_proto]; exact sf0.bytes_zero t
              stamps_off := by rw [g_ag]; exact sf0.stamps_off
              probe_far := by rw [g_ret]; exact sf0.probe_far
              our_syn := TcpLayerTopRowReads.ourSynIss_of_same sf0.our_syn
                (congrArg (·.iss) g_send) (congrArg (·.max) g_send) (by rw [hinc'_proto])
              ecn_off := by rw [g_ag]; exact sf0.ecn_off
              active := by rw [g_open]; exact sf0.active
              recover_iss := by rw [g_cong, g_send]; exact sf0.recover_iss
              handoff_sent := by rw [g_send, g_ret]; exact sf0.handoff_sent
              not_fast := by rw [g_cong]; exact sf0.not_fast
              unsent_ts_offer := by rw [g_send, g_sc]; exact sf0.unsent_ts_offer
              rewound_timeout := by rw [g_send, g_cong]; exact sf0.rewound_timeout
              limited_credit_zero := by rw [g_sc]; exact sf0.limited_credit_zero }
        case fin_ack_owed =>
          exact g_fao hrd0.fin_ack_owed
        case synack_ack =>
          exact TcpLayerTopRowReads.synAckAck_of_timer hrd0.synack_ack hrd0.syn_timers_quiet g_st
            (by rw [hinc'_ag, hinc'_proto])
            (congrArg (·.max) g_send) (congrArg (·.iss) g_send) g_ackm (congrArg (·.una) g_send)
            (congrArg (·.first_syn_ack) g_sc) (by
              intro owed
              by_cases due : r2.timers.ack.val ≤ now.val ∧ r2.timers.ack.val < seq.FAR.val
              · exact Or.inr (fun far => by
                  rw [hr2eq] at due
                  rcases i_da.timer_cases with h | h
                  · rw [h] at due; exact (Nat.lt_irrefl _ due.2)
                  · rw [h, far] at due; exact (Nat.lt_irrefl _ due.2))
              · rw [ite_eq_right due] at hack_s
                rw [hrow1] at owed
                apply i_da.owed_origin
                have same : r2.ack_owed = rowI.ack_owed := by rw [hr2eq]
                exact same.symm.trans (hack_s.1.symm.trans owed))
        case syn_recv_unheld =>
          exact TcpLayerTopRowReads.synRecvUnheld_of_clear g_ecn_hold
        case syn_timers_quiet =>
          -- no ECN hold is released in SYN-SENT or SYN-RECEIVED: neither holds
          rintro (st | st)
          · have c := (hrd0.syn_sent (g_st ▸ st)).hold_clear
            rw [release.timer_held] at c; cases c
          · have c := hrd0.syn_recv_unheld (g_st ▸ st)
            rw [release.timer_held] at c; cases c
        case seat_reads =>
          have seat := hrd0.seat_reads
          intro state unseated due
          rw [g_st] at state
          rw [g_send] at unseated
          rw [g_isn] at due
          have clear := (seat state unseated due).2.2.1
          rw [release.timer_held] at clear
          cases clear
        case rto_armed =>
          exact TcpLayerTopRowReads.rtoArmed_of_idle
              (by rw [g_send]; exact Nat.le_of_not_lt release.no_outstanding)
      · -- `RowPathCong main inc'`
        exact hpath0.of_same (fun _ t => ⟨hft, by rw [g_st] at t; exact t⟩) (by rw [g_ends])
          (by rw [g_sc]) (by rw [g_cong]) (by rw [g_ag]) (fun _ => by rw [hinc'_proto])
          (sm := by rw [g_ag]) (ss := fun h => by rwa [g_st] at h)
      · -- `RowSackCong (runsLaw laws) main inc'`
        refine { sack_board := fun _ rn hrn p hp1 hp2 => ?_
                 sack_right := fun _ blk hb => ?_
                 sack_above := fun _ rn hrn _ p hp1 hp2 => ?_
                 sack_hist := fun _ blk hb => ?_
                 sack_crossed := fun _ blk hb => ?_
                 first_owed := TcpLayerTopRowSack.FirstOwed.of_none_out (by rw [g_send]; exact Nat.le_of_not_lt hnot_lt)
                 sack_dups_le := fun four => by
                   rw [g_sc, hr0.2.2.2.sack_dups_idle (g_st ▸ four) (Nat.le_of_not_lt hnot_lt)]
                   exact Nat.zero_le _
                 sack_dups_idle := fun four _ => by
                   rw [g_sc]
                   exact hr0.2.2.2.sack_dups_idle (g_st ▸ four) (Nat.le_of_not_lt hnot_lt) }
        · rw [g_sack] at hrn
          obtain ⟨hlo, hhi⟩ := hsack_wf.within rn hrn
          exact absurd (lt_of_le_of_lt (le_trans (Nat.le_succ _) (le_trans hlo hp1)) (lt_of_lt_of_le hp2 hhi)) hnot_lt
        · rw [hinc'_ag, hinc'_ent, TcpLayerTopRowSack.sackedBlocks_timeout] at hb
          cases hb
        · rw [g_sack] at hrn
          obtain ⟨hlo, hhi⟩ := hsack_wf.within rn hrn
          exact absurd (lt_of_le_of_lt (le_trans (Nat.le_succ _) (le_trans hlo hp1)) (lt_of_lt_of_le hp2 hhi)) hnot_lt
        · rw [hinc'_ag, hinc'_ent, TcpLayerTopRowSack.sackedBlocks_timeout] at hb
          cases hb
        · rw [hinc'_ag, hinc'_ent, TcpLayerTopRowSack.sackedBlocks_timeout] at hb
          cases hb
  exact ⟨es, keptRel, atNow, own, timed, frame, cs', reads', ⟨rows', hRecords'⟩,
    notBefore', due', off, logged, gen, state⟩

/-- The tick that releases an ECN hold, and then takes the probe step if a probe is due, keeps
the invariants with the row records. -/
theorem tick_row_out_ecn_release_plus {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row row1 : conn.Conn Bf Rn} {now : U64} {closed : Bool}
    {back : Option (conn.Conn Bf Rn) → Rw} {cs : Nat → List (Inc Msg)}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (oldNotBefore : NotBeforeInv deviceMtu mem laws s cs l) (oldDue : DueInv deviceMtu mem laws s cs l)
    (clock : s.clock = now) (slot : SlotSome mem s at_ row)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (release : TcpLayerTopTimersTickEcnShape.TickEcnRelease row now)
    (noHandoff : row.retrans.first_handoff = .None)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now > row.now then now else row.now } now = ok row1)
    (tick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key cookieKey deviceMtu s l h at_ row now closed s' ∧
    ∃ es, TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) h ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At now.val es ∧
      (∀ e ∈ es, TimerMade (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) e) ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es now.val now.val ∧
      TcpLayerTopTimersTickRelOut.TickFrame mem s s' at_ ∧
      ∃ cs',
        HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
          (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
        RowsInvPlus mem laws config key cookieKey deviceMtu s' cs' (l ++ es) ∧
        NotBeforeInv deviceMtu mem laws s' cs' (l ++ es) ∧
        DueInv deviceMtu mem laws s' cs' (l ++ es) ∧
        (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) := by
  have inv := TcpLayerTopTimersTickSlot.slotInv_of_invs rel.clock_inv rel.host_queue hRows.1 oldNotBefore oldDue slot
  have bumped := TcpLayerTopTimersTickRelOut.slotInv_bumped rel hRows.1 oldNotBefore oldDue clock slot
  obtain ⟨main, released, probe, ready⟩ := tick_ecn_main _ _ _ _ bumped clock.symm
    (release.with_now _) noHandoff run
  obtain ⟨es, kept, atNow, own, timed, _, records, reads, rows, notBefore, due, off, logged, gen, state⟩ :=
    ecn_release_main_plus rel hR hRows oldNotBefore oldDue clock slot read release noHandoff released
  obtain ⟨probes, cs', rel', atNow', own', timed', reads', rows', notBefore', due', off', _⟩ :=
    probe_after_main_plus hR hRows (fun _ => .of_slot inv (release.four inv) release.idle_kept.1 release.idle_kept.2.1)
      logged gen state read slot clock atNow own timed kept reads rows notBefore due probe
      (fun probing _ => ready probing
        (TcpLayerTopTimersTickRecordInputs.ecnRelease_reads_of_rowsInvPlus hRows slot release
          noHandoff).2)
  have step : TcpLayerTickRowForTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now row1 := by
    simpa [TcpLayerTickRowForTake.TickRun, release.wake_due] using run
  have result := TcpLayerTopTimersTickRelOut.tick_row_out_of_due slot read (Or.inl release.wake_due)
    step (probe.state.imp (·.trans state) id) ⟨_, rel', atNow', own_of_timerMade own'⟩ tick
  rw [TcpLayerTickRowForTake.tick_row_for_take_spec mem s at_ now row row1 back read step] at tick
  obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj tick)
  exact ⟨result, _, rel', atNow', own', timed',
    TcpLayerTopTimersTickRelOut.tickFrame_of_slotUpdate
      (TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := row1) read) rfl rfl,
    cs', reads', rows', notBefore', due', fun n other => (off' n
      (TcpLayerTopRowsInvPlusSteps.recordId_of_generation gen ▸ other)).trans (off n other)⟩

end RowTickOfferAndPreparePlus

#print axioms tick_row_out_ecn_release_plus

end TcpLayerTopRowsInvPlusPrepare
