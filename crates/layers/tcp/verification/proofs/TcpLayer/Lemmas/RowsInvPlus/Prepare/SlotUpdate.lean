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
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Frame.Trans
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
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Now
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.Frame.Rows.Parts
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopRowsInvPlusPrepare: the congestion-control update and the slot update in the connection set -/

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

section RowTickOfferAndPreparePlus

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem rmi_update_cc_local
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc) (cc : conn.Cc)
    (epoch : cc.cubic.epoch_active = true → cc.cubic = row.cc.cubic) :
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm { row with incarnation.cc := cc } inc := by
  refine TcpLayerTopFrame.rowMatchesInc_row_step hm [.cubic]
    (fun p hp => by
      cases p <;> first
        | exact (hp (by decide)).elim
        | simp [TcpLayerTopFrame.Part.Same, TcpLayerUser.connSynTimestampOffer]) ?_
  intro f hf
  cases f <;> try exact absurd hf (by decide)
  case cubic_sync =>
    dsimp only [TcpLayerTopFrame.Fld.holds, rowCubicSync]
    intro four live active
    change cc.cubic.epoch_active = true at active
    have kept := epoch active
    rw [kept] at active
    rw [kept]
    exact hm.cubic_sync four live active

theorem slotInv_update_cc_local
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row : conn.Conn Bf Rn}
    (h : TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row) (cc : conn.Cc)
    (epoch : cc.cubic.epoch_active = true → cc.cubic = row.cc.cubic) :
    TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i
      { row with incarnation.cc := cc } := by
  have hback : ∀ inc, TcpLayerTopTimersTickSlot.ActiveAt deviceMtu laws cs l i
      { row with incarnation.cc := cc } inc → TcpLayerTopTimersTickSlot.ActiveAt deviceMtu laws cs l i row inc :=
    fun inc ha => TcpLayerTopTimersTickCalmIdle.activeAt_back' h ha rfl rfl
  refine
    { h with
      slot_wf := ?_
      reopen_saved_sync := fun inc ha => h.reopen_saved_sync inc (hback inc ha)
      rto_floor := fun inc ha => h.rto_floor inc (hback inc ha)
      persist_floor := fun inc ha => h.persist_floor inc (hback inc ha)
      persist_at_una := fun inc ha => h.persist_at_una inc (hback inc ha)
      time_wait_exact := fun inc ha => h.time_wait_exact inc (hback inc ha)
      owed_conn_replies := fun inc ha => h.owed_conn_replies inc (hback inc ha)
      active_open_syn_due := fun inc ha => h.active_open_syn_due inc (hback inc ha)
      ack_deadline_armed := fun inc idx rx ha => h.ack_deadline_armed inc idx rx (hback inc ha)
      unacked_rto_armed := fun inc t0 ha => h.unacked_rto_armed inc t0 (hback inc ha)
      unacked_retransmit_armed := fun inc ha => h.unacked_retransmit_armed inc (hback inc ha)
      zwp_armed := fun inc b ha => h.zwp_armed inc b (hback inc ha)
      window_waits := fun inc ha => (h.window_waits inc (hback inc ha)).of_frame id
      fin_queued_progress := fun inc ha => h.fin_queued_progress inc (hback inc ha)
      fin_queued_ready := fun inc ha => h.fin_queued_ready inc (hback inc ha)
      text_kept := fun inc ha => (h.text_kept inc (hback inc ha)).of_frame id
      resend_kept := fun inc ha => (h.resend_kept inc (hback inc ha)).of_frame id
      unsent_progress := fun inc ha => h.unsent_progress inc (hback inc ha)
      pending_report_pullable := fun inc ha => h.pending_report_pullable inc (hback inc ha) }
  have h1 := h.slot_wf.recv_ring
  have h2 := h.slot_wf.send_ring
  have h3 := h.slot_wf.recv_storage
  have h4 := h.slot_wf.send_storage
  have h5 := h.slot_wf.early_rows
  have h15 := h.slot_wf.listener
  have bounds := h.slot_wf.connected
  refine { h.slot_wf with
      listener := fun hl => by
          obtain ⟨w1, inc, last, matched, g⟩ := h15 hl
          exact ⟨w1, inc, last, rmi_update_cc_local matched cc epoch, g⟩
      connected := fun ft => by
          obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
            a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
            inc, last, matched, g⟩ := bounds ft
          exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
            a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
            inc, last, rmi_update_cc_local matched cc epoch, g⟩ }

theorem rmi_denied_shape_update_local
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (persist wake : U64) (eff : U64) (hNow : row.now.val ≤ eff.val) :
    let current : conn.Conn Bf Rn :=
      { row with
        incarnation.timers := { row.timers with persist := persist, wake := wake } }
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm { current with owes := false } inc ∧
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm { current with now := eff } inc := by
  intro current
  have hcur : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm current inc :=
    TcpLayerTopFrame.rowMatchesInc_row_step hm []
      (fun p _ => by cases p <;> simp [current, TcpLayerTopFrame.Part.Same, TcpLayerUser.connSynTimestampOffer])
      (fun f hf => by cases f <;> exact absurd hf (by decide))
  refine ⟨?_, TcpLayerTopTimersTickRfc.rmi_now_bump hcur hNow⟩
  refine TcpLayerTopFrame.rowMatchesInc_row_step hcur []
    (fun p _ => by cases p <;> simp [current, TcpLayerTopFrame.Part.Same, TcpLayerUser.connSynTimestampOffer]) ?_
  intro f hf; cases f <;> exact absurd hf (by decide)

theorem build_inputs_of_slotInv_local
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row : conn.Conn Bf Rn}
    (inv : TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row)
    (four : HasFourTuple row.state) :
    RingWf (bufLaw laws) row.recv_buffer ∧
    row.early.len.val ≤ ((runsLaw laws).view row.early.rows).length ∧
    row.agreed.receive_shift.val ≤ 14 ∧
    row.recv.edge.val - row.recv.next.val ≤ 1073741824 ∧
    (row.state ≠ .SynSent →
      row.agreed.send_mss.val ≤ (TcpEffect.deviceMss row.ends.network deviceMtu).val) ∧
    TcpLayerTopTimersBurstHost.ColdTxSound row ∧
    TxChecksumAndMtuOk row := by
  have hRing := inv.slot_wf.recv_ring
  have hRuns := inv.slot_wf.early_runs
  have bounds := inv.slot_wf.connected
  obtain ⟨_, _, _, _, _, _, _, _, _, hShift, _, _, _, hWnd, _, _, _, _, _, _, _, _, _, _, hTx, _, _, _, _,
    _, _, matched, _⟩ := bounds four
  refine ⟨hRing, hRuns.1, hShift, hWnd, fun hns => ?_, inv.cold_mask_sound.1, hTx⟩
  have ha := (matched.agreed_sync four hns).1
  cases hst : row.agreed.stamps <;> simp only [hst] at ha <;> omega

/-- RCV.NXT stays at most `LIMIT - 2` on a live row: RCV.NXT <= right edge < LIMIT - 1. -/
theorem next_lim_of_slotInv_local
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row : conn.Conn Bf Rn}
    (inv : TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row)
    (four : HasFourTuple row.state) :
    row.recv.next.val ≤ seq.LIMIT.val - 2 := by
  have bounds := inv.slot_wf.connected
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hle, _, _, hlt, _⟩ := bounds four
  omega

theorem rel_row_now_bump_plus
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row : conn.Conn Bf Rn} {eff : U64}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s cs l) (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hup : TcpLayerTopTimersTickFrame.SlotUpdate mem s s' at_ { row with now := eff })
    (hro : s.reports_owed = true → s'.reports_owed = true)
    (hao : s.advice_owed = true → s'.advice_owed = true)
    (hNowLe : row.now.val ≤ eff.val) (hEffEq : eff = s.clock) :
    TcpTopInvPlus mem laws config key cookieKey deviceMtu s' l h := by
  obtain ⟨rel', rows', nb', due'⟩ :=
    TcpLayerTopTimersTickFrame.rel_of_slot_update_with_records hRel hR hRows.1 hNB hDue hslot hup
      hro hao rfl rfl rfl rfl rfl rfl rfl rfl
      (fun _ matched => TcpLayerTopTimersTickRfc.rmi_now_bump matched hNowLe)
      (fun inv => TcpLayerTopTimersTickFrame.slotInv_host
        (TcpLayerTopTimersTickNow.slotInv_now_bump inv hNowLe (by rw [hEffEq])) hup.clock hro hao)
  have hRec' : RecordsInv deviceMtu laws s' cs := by
    refine TcpLayerTopRowsInvPlusSteps.recordsInv_of_slotUpdate hRows.2 hup hslot (fun _ _ => rfl) ?_
    intro old
    exact old.of_kept (fun _ _ hr0 =>
      rowRecords_of_same_fields hr0 rfl hNowLe rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl rfl rfl
        (fun hss => (hr0.2.1.syn_sent hss).ack_far)
        (fun hss => (hr0.2.1.syn_sent hss).hold_clear)
        rfl rfl (fun old => TcpLayerTopRowReads.finAckOwed_of_same old rfl rfl rfl id)
        rfl rfl rfl (fun o => o.append_quiet (es := []) rfl rfl rfl rfl rfl rfl rfl (by simp) (by simp)) (fun u => u.of_same id rfl rfl rfl rfl rfl) id rfl rfl
        (fun o => TcpLayerTopRowReads.rtoArmed_of_same o rfl rfl rfl rfl rfl rfl hNowLe))
  exact ⟨rel'.kept, rel'.clock_inv, rel'.host_queue, ⟨cs, hR, ⟨rows', hRec'⟩, nb', due'⟩,
    rel'.only_logged, rel'.opened⟩

end RowTickOfferAndPreparePlus

end TcpLayerTopRowsInvPlusPrepare
