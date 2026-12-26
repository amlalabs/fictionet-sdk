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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.Prepare.SameFields
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Calm
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Early
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Host.TickLoopDone
import TcpLayer.Lemmas.Timers.Tick.Rel.Calm
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Return.Rows
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Rto
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Inv.PathRetry.Kept
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopRowsInvPlusPrepare: the calm row tick -/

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
open TcpLayerTopTimersChosen (deferRow canArmDeferredFirst firstDeferredEvent)
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock step_clock_eq)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec add_ok)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusPrepare

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! ## Section 4: Row Tick, `offerTail`, `Tcp.offer`, & `Layer.prepare` over `TcpTopInvPlus` -/

section RowTickOfferAndPreparePlus

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Unconditional `RowRecords` preservation across a calm `output.Conn.tick`
(`TickCalm` — neither user-timeout, TimeWait expiry, nor retransmit timer due). -/
theorem rowRecords_tick_calm
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {ro ao : Bool} {at_ : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    (hsi : TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey deviceMtu cs l now ro ao at_ row)
    (hft : HasFourTuple row.state)
    (hcalm : TcpLayerTopTimersTickCalm.TickCalm
      { row with now := if now > row.now then now else row.now } now)
    (hrun0 : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now > row.now then now else row.now } now = ok row1) :
    row1.state = row.state ∧ row1.reopen = row.reopen ∧ row.now.val ≤ row1.now.val ∧
    (∀ history : List (Inc Msg), OrphanDeadlineRead history row → OrphanDeadlineRead history row1) ∧
    (∀ history : List (Inc Msg), TcpLayerPathRetry.RowRetry (runsLaw laws) row history →
      TcpLayerPathRetry.RowRetry (runsLaw laws) row1 history) ∧
    ∀ inc, RowRecords deviceMtu (runsLaw laws) row inc → RowRecords deviceMtu (runsLaw laws) row1 inc := by
  have hle : row.now.val ≤ now.val := hsi.row_now_le
  have hnow_bump : (if now > row.now then now else row.now) = now := by
    split
    · rfl
    · rename_i hng; have : ¬ row.now.val < now.val := hng
      exact UScalar.eq_of_val_eq (by omega)
  have hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := now } now = ok row1 := by
    simpa only [hnow_bump] using hrun0
  have hfr := hsi.slot_wf.connected
  obtain ⟨_, a2, a3, a4, _, a6, _, _, _, _, _, _, _, _, _, _, a17, a18, a19, a20, _, _, _, _,
    _, a26, _⟩ := hfr hft
  have hidle : row.timers.idle.val = min row.keep_alive_at.val row.user_timeout_at.val ∧
      (row.idle = conn.Idle.Off →
        row.keep_alive_at = seq.FAR ∧ row.user_timeout_at = seq.FAR) ∧
      (row.idle = conn.Idle.On →
        row.keep_alive_at.val = keepAliveDeadline row ∧
        row.user_timeout_at.val = userTimeoutDeadline row) := by
    obtain ⟨e1, _, e3, e4, -⟩ := hsi.idle_deadlines_exact
    exact ⟨e1, fun hoff => ⟨(e3 hoff).1, (e3 hoff).2.1⟩, e4⟩
  have hspec := TcpLayerTopTimersTickRto.output_tick_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { row with now := now } now (fun _ => a2)
    (by change row.send.una.val ≤ row.send.max.val; exact a3.trans a4)
    (span_of_room a6) a26.1 hsi.rtt_min_floor.2
    a17 a18 a19 a20 hidle
  dsimp only at hspec
  rw [ite_eq_right (Nat.lt_irrefl _)] at hspec
  obtain ⟨row', htick, hearly, _, _, hwake⟩ := hspec
  obtain rfl := ok_inj (hrun.symm.trans htick)
  have hcalm' : TcpLayerTopTimersTickCalm.TickCalm { row with now := now } now :=
    hcalm.withNow now
  by_cases hw : TcpEffect.tickWakeDue row now = true
  · obtain ⟨hut, hfar, hka, hret⟩ := hcalm'.timers hw
    obtain ⟨closed, rowI, hidl, _, hcf⟩ := hwake ⟨hw, hcalm'.timeWait, hcalm'.orphan⟩
    obtain ⟨rI', hI'⟩ := TcpLayerTopTimersTickCalmIdle.idle_due_kept_of
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      ({ row with now := now, owes := true } : conn.Conn Bf Rn) now
      (fun _ => a2) hidle ⟨hut, hfar, hka⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (hidl.symm.trans hI'))
    obtain ⟨hk, _⟩ := TcpLayerTopTimersTickCalmIdle.idle_due_kept
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      ({ row with now := now, owes := true } : conn.Conn Bf Rn) rowI now
      (fun _ => a2) hidle hI'
    obtain ⟨row2, hstep, a', at', pt', wt', hack_s, hpers_s, _, hrow1⟩ := hcf rfl
    subst hrow1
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
        rowI.timers.retransmit = row.timers.retransmit ∧
        rowI.opened = row.opened ∧
        rowI.last_ack_sent = row.last_ack_sent ∧
        rowI.offer_timestamps = row.offer_timestamps := by
      rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;>
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨i_st, i_reop, i_now, i_send, i_cong, i_sc, i_ret, i_karn, i_rtt, i_ls,
      i_ag, i_ends, i_ka, i_pu, i_ecn, i_chal, i_pa, i_recv, i_rc, i_sack, i_tret,
      i_open, i_la, i_ot⟩ := hI_fields
    have i_da : TcpEffect.DelayedAck row rowI :=
      match (TcpLayerTopTimersTickCalmIdle.idleKept_fields hk).delayed_ack with
      | .kept (ack_owed := a) (timer := t) => .kept a t
      | .owedNow (eligible := e) (flight_empty := f) (delayed_ack := d)
          (ack_owed := a) (timer := t) => .owedNow e f d a t
    have i_buf : rowI.send_buffer = row.send_buffer := by
      rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
      · rfl
      · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
    have i_isn : rowI.isn = row.isn := by
      rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
      · rfl
      · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
    have i_per : rowI.timers.persist = row.timers.persist := by
      rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
      · rfl
      · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
    have i_res : rowI.incarnation.resend = row.incarnation.resend := by
      rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
      · rfl
      · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
    have i_mask : rowI.cold_mask = row.cold_mask := by
      rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
      · rfl
      · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
    have i_early : rowI.early = row.early := by
      rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
      · rfl
      · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> rfl
    have noRto : ¬ (rowI.timers.retransmit.val ≤ now.val ∧
        rowI.timers.retransmit.val < seq.FAR.val) := by
      rw [i_tret]; exact hret
    rw [ite_eq_right noRto] at hstep
    subst row2
    refine ⟨i_st, i_reop, by rw [i_now]; exact hle, ?_,
      fun _ retry => retry.of_send (TcpLayerTopTimersTickCalmIdle.idleKept_fields hk).flight i_send i_ag i_st,
      fun inc hr0 => ?_⟩
    · intro history read
      obtain ⟨_, _, _, _, _, _, idleShape⟩ := TcpLayerTopTimersTickReturnRows.idleKept_eq hk
      subst rowI
      exact read.of_frame rfl rfl rfl rfl
    refine rowRecords_of_same_fields
      (hackOrigin := fun owed => by
        by_cases due : rowI.timers.ack.val ≤ now.val ∧ rowI.timers.ack.val < seq.FAR.val
        · exact Or.inr (fun far => by
            rcases i_da.timer_cases with h | h
            · rw [h] at due; exact (Nat.lt_irrefl _ due.2)
            · rw [h, far] at due; exact (Nat.lt_irrefl _ due.2))
        · rw [ite_eq_right due] at hack_s
          exact i_da.owed_origin (hack_s.1.symm.trans owed))
      (hiw := congrArg (fun m : U8 => m.val &&& conn.COLD_IW.val) i_mask) (hearly := i_early)
      (hhold := fun h => by rw [i_ecn]; exact h)
      (hreports := by
        obtain ⟨_, _, _, _, _, -, hI⟩ := TcpLayerTopTimersTickReturnRows.idleKept_eq hk
        subst hI; rfl)
      (hlim := fun h h0 => h ((congrArg (fun m : U8 => m.val &&& conn.COLD_LIMITED.val) i_mask).symm.trans h0))
      (hsynTimers := fun o st => by
        -- the calm tick stops or keeps the delayed ACK and the persist deadline
        obtain ⟨a0, p0, q0⟩ := o (by rw [← i_st]; exact st)
        refine ⟨?_, ?_, i_pu.trans q0⟩
        · by_cases hd : rowI.timers.ack.val ≤ now.val ∧ rowI.timers.ack.val < seq.FAR.val
          · rw [ite_eq_left hd] at hack_s; exact hack_s.2
          · rw [ite_eq_right hd] at hack_s
            rcases i_da.timer_cases with hfar | hsame
            · exact hack_s.2.trans hfar
            · exact hack_s.2.trans (hsame.trans a0)
        · split at hpers_s
          · exact hpers_s
          · exact hpers_s.trans (i_per.trans p0))
      (holdStart := fun old => old.of_same (fun f => ⟨i_st ▸ f.1, fun t => f.2 (i_st.trans t)⟩)
        (congrArg (·.una) i_send) (congrArg (·.max) i_send) (congrArg (·.first_handoff) i_ret) i_tret
        ⟨congrArg (·.timer_hold) i_ecn, congrArg (·.hold_end) i_ecn⟩ (congrArg (·.rto) i_rtt))
      (hresend := Or.inl i_res) (hroundResend := fun _ _ _ _ => i_res) hr0 i_st (by rw [i_now]; exact hle)
      i_send i_cong i_sc i_ret i_karn i_rtt i_ls i_ag i_ends i_ka i_pu
      (congrArg (·.enabled) i_ecn) (congrArg (·.ece_owed) i_ecn) i_chal i_pa i_recv i_rc i_sack
      (fun hss => ?_) (fun hss => ?_) i_open (congrArg (·.from_tw) i_reop)
      (fun old => by
        by_cases hd : rowI.timers.ack.val ≤ now.val ∧ rowI.timers.ack.val < seq.FAR.val
        · rw [ite_eq_left hd] at hack_s
          exact TcpLayerTopRowReads.finAckOwed_of_owed hack_s.1
        · rw [ite_eq_right hd] at hack_s
          match i_da with
          | .kept (ack_owed := ha) (timer := ht) =>
            exact TcpLayerTopRowReads.finAckOwed_of_same old i_st (congrArg (·.fin) i_recv)
              (hack_s.2.trans ht) (fun ho => hack_s.1.trans (ha.trans ho))
          | .owedNow (ack_owed := ha) .. =>
            exact TcpLayerTopRowReads.finAckOwed_of_owed (hack_s.1.trans ha))
      i_la
      (by unfold TcpLayerUser.connSynTimestampOffer; rw [i_sc, i_ot]) i_buf
      (fun o => o.append_quiet (es := []) i_st i_send i_tret
        (congrArg (·.timer_hold) i_ecn) (congrArg (·.first_handoff) i_ret)
        (congrArg (·.probe_since) i_ret) rfl (by simp) (by simp))
      (fun u => u.of_same (fun f => i_st ▸ f) (by rw [i_send]) (by rw [i_send])
        (congrArg (·.first_handoff) i_ret) (congrArg (·.retry_since) i_ret) i_tret)
      (fun ho => by
        split at hack_s
        · exact hack_s.1
        · exact hack_s.1.trans (i_da.owed_mono ho))
      (congrArg (·.reduced_until) i_ecn) i_isn
      (fun o => TcpLayerTopRowReads.rtoArmed_of_same o i_st (congrArg (·.timer_hold) i_ecn)
        (congrArg (·.una) i_send) (congrArg (·.max) i_send) i_tret (congrArg (·.rto) i_rtt)
        (by rw [i_now]; exact hle))
    · have hss0 : row.state = .SynSent := i_st ▸ hss
      have hfar0 : rowI.timers.ack = seq.FAR :=
        i_da.timer_cases.elim id (fun ht => ht.trans (hr0.2.1.syn_sent hss0).ack_far)
      have hnd : ¬ (rowI.timers.ack.val ≤ now.val ∧ rowI.timers.ack.val < seq.FAR.val) := by
        rw [hfar0]; exact fun h => Nat.lt_irrefl _ h.2
      rw [ite_eq_right hnd] at hack_s
      exact hack_s.2.trans hfar0
    · have hss0 : row.state = .SynSent := i_st ▸ hss
      exact (congrArg (·.timer_hold) i_ecn).trans (hr0.2.1.syn_sent hss0).hold_clear
  · have heq := hearly ⟨hw, hcalm'.timeWait⟩
    subst heq
    refine ⟨rfl, rfl, hle, fun _ read => read.of_frame rfl rfl rfl rfl,
      fun _ retry => retry.of_send rfl rfl rfl rfl, fun inc hr0 => ?_⟩
    exact rowRecords_of_same_fields hr0 rfl hle rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl
      (fun hss => (hr0.2.1.syn_sent hss).ack_far)
      (fun hss => (hr0.2.1.syn_sent hss).hold_clear)
      rfl rfl (fun old => TcpLayerTopRowReads.finAckOwed_of_same old rfl rfl rfl id)
      rfl rfl rfl (fun o => o.append_quiet (es := []) rfl rfl rfl rfl rfl rfl rfl (by simp) (by simp)) (fun u => u.of_same id rfl rfl rfl rfl rfl) id rfl rfl
      (fun o => TcpLayerTopRowReads.rtoArmed_of_same o rfl rfl rfl rfl rfl rfl hle)

/-- **100% Unconditional** `RowsInvPlus` upgrade of `tick_row_out_calm_with_records`. -/
theorem tick_row_out_calm_plus {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row : conn.Conn Bf Rn} {now : U64} {closed : Bool}
    {cs : Nat → List (Inc Msg)}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l) (due : DueInv deviceMtu mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hdue : TcpLayerTopTimersTickEarly.TickDue row now)
    (hcalm : TcpLayerTopTimersTickCalm.TickCalm
      { row with now := if now > row.now then now else row.now } now)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key cookieKey deviceMtu s l h at_ row now closed s' ∧
      TcpTopRel mem laws config key cookieKey deviceMtu s' l h ∧ RowsInvPlus mem laws config key cookieKey deviceMtu s' cs l ∧
      NotBeforeInv deviceMtu mem laws s' cs l ∧ DueInv deviceMtu mem laws s' cs l := by
  have H := TcpLayerTopTimersTickRelCalm.tick_row_out_calm_with_records hRel reads rows.1
    notBefore due hnow hslot hdue hcalm htick
  obtain ⟨_, back, hrd, hmut⟩ := laws.rows.1 s.rows at_
  have hmut' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ =
      ok (some row, back) := by
    obtain ⟨_, _, _, hr⟩ := hslot
    rw [hrd] at hr; rw [hmut, ok_inj hr]
  have hsi := TcpLayerTopTimersTickSlot.slotInv_of_invs hRel.clock_inv hRel.host_queue
    rows.1 notBefore due hslot
  have hsi_now : TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey deviceMtu cs l now
      s.reports_owed s.advice_owed at_ row := hnow ▸ hsi
  have hft := TcpLayerTopTimersTickRelCalm.hasFourTuple_of_due hsi_now hdue
  obtain ⟨row1, hrun⟩ := TcpLayerTopTimersTickRelCalm.output_tick_exists
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    now hsi_now hft
  have hrun0 := (TcpLayerTopTimersTickHost.output_tick_bumped
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row now).trans hrun
  have trigger := hdue.trigger hsi_now.wake_le_time_wait
  have hrunT : TcpLayerTickRowForTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now row1 := by
    unfold TcpLayerTickRowForTake.TickRun
    simp only [trigger, ↓reduceIte]
    exact hrun0
  obtain ⟨hst, hreop, hrowNow, deadline, retryStep, hrec_tr⟩ :=
    rowRecords_tick_calm hsi_now hft hcalm hrun0
  have htick' := htick
  rw [TcpLayerTickRowForTake.tick_row_for_take_spec mem s at_ now row row1 back hmut' hrunT] at htick'
  obtain ⟨_, hs'_eq⟩ := Prod.mk.inj (ok_inj htick')
  have hup := TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := row1) hmut'
  refine TcpLayerTopRowsInvPlusSteps.tick_row_out_calm_with_records_plus H rows.2 hslot ?_ ?_
  swap
  · intro row' hslot' _
    obtain ⟨_, _, _, hr'⟩ := hslot'
    rw [← hs'_eq] at hr'
    obtain rfl := Option.some.inj (ok_inj (hup.at_row.symm.trans hr'))
    exact .of_four (by rw [hst]; exact hft)
  intro row' hslot' hold
  obtain ⟨_, _, _, hr'⟩ := hslot'
  rw [← hs'_eq] at hr'
  have hat1 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
      (TcpLayerTickRowForTake.raiseFlags row1 { s with rows := back (some row1) }).rows at_ =
      ok (some row1) := hup.at_row
  obtain rfl := Option.some.inj (ok_inj (hat1.symm.trans hr'))
  obtain ⟨_, _, hgen, _⟩ := TcpLayerTopTimersTickCalm.slotInv_tick_calm
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    hsi_now hft rfl (hcalm.withNow row.now) hrun
  rw [TcpLayerTopRowsInvPlusSteps.recordId_of_generation hgen]
  have timer := (TcpLayerTopTimersTickCalm.tick_calm_timers_keep
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    hsi_now hft rfl (hcalm.withNow row.now) hrun).retransmit
  exact hold.of_kept (fun inc _ => hrec_tr inc) (deadline _) (retryStep _)
    (expiry := fun expiry => expiry.frame hst timer)

end RowTickOfferAndPreparePlus

#print axioms rowRecords_tick_calm

#print axioms tick_row_out_calm_plus

end TcpLayerTopRowsInvPlusPrepare
