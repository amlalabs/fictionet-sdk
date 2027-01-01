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
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Tick.Probe
import TcpLayer.Lemmas.Close.Arrive.TimeWait.NotWaits
import TcpLayer.Lemmas.Timers.Tick.Calm.Main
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
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock step_clock_eq)
open TcpLayerTopTimersTickProbe (written)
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
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- The main step of a plain tick keeps the row's records. -/
theorem rowRecords_plain_main {config : RowPlaces}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {ro ao : Bool} {at_ : Usize} {row main : conn.Conn Bf Rn} {now : U64}
    (hsi : TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey deviceMtu cs l now ro ao at_ row)
    (plain : TcpLayerTopTimersTickCalm.PlainMain row main now) :
    main.state = row.state ∧ main.reopen = row.reopen ∧ row.now.val ≤ main.now.val ∧
    (∀ history : List (Inc Msg), OrphanDeadlineRead history row → OrphanDeadlineRead history main) ∧
    (∀ history : List (Inc Msg), TcpLayerPathRetry.RowRetry (runsLaw laws) row history →
      TcpLayerPathRetry.RowRetry (runsLaw laws) main history) ∧
    ∀ inc, RowRecords deviceMtu (runsLaw laws) row inc → RowRecords deviceMtu (runsLaw laws) main inc := by
  have hle : row.now.val ≤ now.val := hsi.row_now_le
  rcases plain with rfl | ⟨rowI, a', at', pt', wt', hk, hack_s, hpers_s, _, rfl⟩
  swap
  · have hI_fields :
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
    have ⟨i_isn, i_chosen⟩ : rowI.isn = row.isn ∧ rowI.incarnation.isn_chosen_at = row.incarnation.isn_chosen_at := by
      rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
      · exact ⟨rfl, rfl⟩
      · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> exact ⟨rfl, rfl⟩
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
      (hiw := congrArg (fun m : U8 => m.val &&& conn.COLD_IW.val) i_mask) (hearly := i_early) (hchosen := i_chosen)
      (hflight := (TcpLayerTopTimersTickCalmIdle.idleKept_fields hk).flight)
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
        · exact hpers_s.elim And.left (·.trans (i_per.trans p0)))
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
  · refine ⟨rfl, rfl, hle, fun _ read => read.of_frame rfl rfl rfl rfl,
      fun _ retry => retry.of_send rfl rfl rfl rfl, fun inc hr0 => ?_⟩
    exact rowRecords_of_same_fields hr0 rfl hle rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl
      (fun hss => (hr0.2.1.syn_sent hss).ack_far)
      (fun hss => (hr0.2.1.syn_sent hss).hold_clear)
      rfl rfl (fun old => TcpLayerTopRowReads.finAckOwed_of_same old rfl rfl rfl id)
      rfl rfl rfl (fun o => o.append_quiet (es := []) rfl rfl rfl rfl rfl rfl rfl (by simp) (by simp)) (fun u => u.of_same id rfl rfl rfl rfl rfl) id rfl rfl
      (fun o => TcpLayerTopRowReads.rtoArmed_of_same o rfl rfl rfl rfl rfl rfl hle)

/-- The host that holds the main step's row of a plain tick, with the row records. -/
theorem plain_main_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row main : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw} {cs : Nat → List (Inc Msg)}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l) (due : DueInv deviceMtu mem laws s cs l)
    (clock : s.clock = now) (slot : SlotSome mem s at_ row)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (four : HasFourTuple row.state)
    (plain : TcpLayerTopTimersTickCalm.PlainMain row main now) :
    TcpTopRel mem laws config key cookieKey deviceMtu (written s back main) l h ∧
      RowsInvPlus mem laws config key cookieKey deviceMtu (written s back main) cs l ∧
      NotBeforeInv deviceMtu mem laws (written s back main) cs l ∧
      DueInv deviceMtu mem laws (written s back main) cs l ∧
      main.state = row.state ∧ main.generation = row.generation := by
  subst clock
  have inv := TcpLayerTopTimersTickSlot.slotInv_of_invs rel.clock_inv rel.host_queue rows.1
    notBefore due slot
  obtain ⟨_, state, gen, _⟩ := TcpLayerTopTimersTickCalm.slotInv_plain_main inv four rfl plain
  obtain ⟨_, _, _, deadline, retry, records⟩ := rowRecords_plain_main inv plain
  obtain ⟨rel', rows', notBefore', due'⟩ := TcpLayerTopTimersTickCalmRel.plain_main_rel rel reads
    rows.1 notBefore due rfl slot read four plain
  have update := TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := main) read
  refine ⟨rel', ⟨rows', ?_⟩, notBefore', due', state, gen⟩
  refine TcpLayerTopRowsInvPlusSteps.recordsInv_of_slotUpdate rows.2 update slot (fun _ _ => rfl)
    (fun old => ?_) (fun _ => .of_four (by rw [state]; exact four))
  rw [TcpLayerTopRowsInvPlusSteps.recordId_of_generation gen]
  exact old.of_kept (fun inc _ => records inc) (deadline _) (retry _)
    (expiry := fun expiry => expiry.frame state plain.frame.retransmit)

/-- **A due tick whose main step logs nothing**, with its probe step if a probe is due. -/
theorem tick_row_out_plain_plus {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row : conn.Conn Bf Rn} {now : U64} {closed : Bool}
    {cs : Nat → List (Inc Msg)}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l) (due : DueInv deviceMtu mem laws s cs l)
    (clock : s.clock = now) (slot : SlotSome mem s at_ row)
    (dueTick : TcpLayerTopTimersTickEarly.TickDue row now)
    (plain : TcpLayerTopTimersTickCalm.TickPlain row now)
    (tick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key cookieKey deviceMtu s l h at_ row now closed s' ∧
    ∃ es, TcpLayerTopTimersTickRelOut.TickReturnLogged mem s' at_ (slotRecordId at_ row) now es ∧
      TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) h ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At now.val es ∧
      (∀ e ∈ es, TimerMade (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) e) ∧
      ∃ cs',
        HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
          (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
        RowsInvPlus mem laws config key cookieKey deviceMtu s' cs' (l ++ es) ∧
        NotBeforeInv deviceMtu mem laws s' cs' (l ++ es) ∧
        DueInv deviceMtu mem laws s' cs' (l ++ es) ∧
        (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
        OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es now.val now.val ∧
        (closed = false → owedState (l ++ es) = owedState l) := by
  have inv := TcpLayerTopTimersTickSlot.slotInv_of_invs rel.clock_inv rel.host_queue rows.1
    notBefore due slot
  have four := TcpLayerTopTimersTickRelCalm.hasFourTuple_of_due inv dueTick
  obtain ⟨_, back, one, two⟩ := laws.rows.1 s.rows at_
  have read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ =
      ok (some row, back) := by
    obtain ⟨_, _, _, here⟩ := slot
    rw [one] at here; rw [two, ok_inj here]
  obtain ⟨row1, run⟩ := TcpLayerTopTimersTickRelCalm.output_tick_exists _ _ _ _ now inv four
  obtain ⟨main, step, probe, ready⟩ :=
    TcpLayerTopTimersTickCalm.tick_plain_main inv four clock.symm plain run
  obtain ⟨rel₁, rows₁, notBefore₁, due₁, state, gen⟩ :=
    plain_main_plus rel reads rows notBefore due clock slot read four step
  obtain ⟨inc, last, matched⟩ := (inv.slot_wf.connected four).matched
  have waits (timeWait : row.state = .TimeWait) : ¬ TcpLayerTopTimersWaits.Waits row :=
    TcpLayerTopCloseArriveTimeWait.timeWait_not_waits reads rows.1 notBefore
      ⟨slot, fun gone => by rw [gone] at four; exact four, last, matched.1⟩ timeWait
  obtain ⟨probes, cs', rel', atNow, own, timed, reads', rows', notBefore', due', off, probed⟩ :=
    probe_after_main_plus (es := []) reads rows
      (fun due => .of_slot inv four (plain.timers due.1).1 (plain.timers due.1).2.1) (.refl _) gen state read slot clock (fun _ found => absurd found List.not_mem_nil)
      (fun _ found => absurd found List.not_mem_nil) (fun before => by simpa only [List.append_nil] using before)
      (by simpa only [List.append_nil] using rel₁) (by simpa only [List.append_nil] using reads)
      (by simpa only [List.append_nil] using rows₁) (by simpa only [List.append_nil] using notBefore₁)
      (by simpa only [List.append_nil] using due₁) probe
      (fun probing reached => ready probing reached waits (rows.reads slot last).fin_past_iss)
  have trigger := dueTick.trigger inv.wake_le_time_wait
  have ticked : TcpLayerTickRowForTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now row1 := by
    unfold TcpLayerTickRowForTake.TickRun
    simp only [trigger, ↓reduceIte]
    exact (TcpLayerTopTimersTickHost.output_tick_bumped _ _ _ _ row now).trans run
  have result := TcpLayerTopTimersTickRelOut.tick_row_out_of_due slot read trigger ticked
    (probe.state.imp (·.trans state) id) ⟨_, rel', atNow, own_of_timerMade own⟩ tick
  rw [TcpLayerTickRowForTake.tick_row_for_take_spec mem s at_ now row row1 back read ticked] at tick
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj tick)
  have current := TcpLayerTopTimersTickRelOut.slotSome_of_slotUpdate
    (TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := row1) read) slot
  exact ⟨result, _, .of_stayed current (TcpLayerTopTimersTickCalmIdle.ne_listen_of_ft four)
    (probe.state.imp (·.trans state) id), rel', atNow, own, cs', reads', rows', notBefore', due', fun n other => off n
    (TcpLayerTopRowsInvPlusSteps.recordId_of_generation gen ▸ other), timed, probed.owedState⟩

/-- A due tick that logs nothing (`TickCalm`), with the row records. -/
theorem tick_row_out_calm_plus {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row : conn.Conn Bf Rn} {now : U64} {closed : Bool}
    {cs : Nat → List (Inc Msg)}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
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
  obtain ⟨out, _⟩ := TcpLayerTopTimersTickRelCalm.tick_row_out_calm_with_records hRel reads rows.1
    notBefore due hnow hslot hdue hcalm htick
  have inv := TcpLayerTopTimersTickSlot.slotInv_of_invs hRel.clock_inv hRel.host_queue rows.1
    notBefore due hslot
  have four := TcpLayerTopTimersTickRelCalm.hasFourTuple_of_due inv hdue
  obtain ⟨_, back, one, two⟩ := laws.rows.1 s.rows at_
  have read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ =
      ok (some row, back) := by
    obtain ⟨_, _, _, here⟩ := hslot
    rw [one] at here; rw [two, ok_inj here]
  obtain ⟨row1, run⟩ := TcpLayerTopTimersTickRelCalm.output_tick_exists _ _ _ _ now inv four
  have ticked : TcpLayerTickRowForTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now row1 := by
    unfold TcpLayerTickRowForTake.TickRun
    simp only [hdue.trigger inv.wake_le_time_wait, ↓reduceIte]
    exact (TcpLayerTopTimersTickHost.output_tick_bumped _ _ _ _ row now).trans run
  have plain := TcpLayerTopTimersTickCalm.tick_calm_main inv four hnow.symm (hcalm.withNow row.now) run
  obtain ⟨rel, rows, notBefore, due, _⟩ :=
    plain_main_plus hRel reads rows notBefore due hnow hslot read four plain
  rw [TcpLayerTickRowForTake.tick_row_for_take_spec mem s at_ now row row1 back read ticked] at htick
  obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj htick)
  exact ⟨out, rel, rows, notBefore, due⟩

end RowTickOfferAndPreparePlus

#print axioms tick_row_out_plain_plus

#print axioms tick_row_out_calm_plus

end TcpLayerTopRowsInvPlusPrepare
