import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Lemmas.Timers.Tick.TimerMade
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.Frame.Frame
import TcpLayer.Lemmas.Row.Reads.Frame.OfStates
import TcpLayer.Lemmas.Row.Reads.Log
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.RetransOriginSyncSame
import TcpLayer.Lemmas.Row.Recovery.Round
import TcpLayer.Lemmas.Row.Recovery.RtoSyncReceived
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.Sack.First
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.IdleRestart.IdleRestartStep
import TcpLayer.Lemmas.Timers.IdleRestart.PlanOpenZeroOfEmpty
import TcpLayer.Lemmas.Timers.IdleRestart.RestartAfterIdleFullFrame
import TcpLayer.Lemmas.Timers.Tick.Frame.Log
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Inv.PathRetry.Kept
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot (SlotInv ActiveAt slotInv_of_invs)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersIdleRestart

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopFrame

section ReceiptAndPlus

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- The idle-restart receipt on `RowsInvPlus`: the restart record holds from
`RowReads.closing_no_text` (the row is established, `established_of_open_state`)
and `RowRecovery.last_send_sync` (the gap is measured from the log's last text
send), and `RowsInvPlus` holds on the post-state. -/
theorem idleRestartReceipt_plus
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row restarted : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} {plan : output.Plan} (now : U64)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hPlus : TcpLayerTopRowsInvPlus.RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s i row)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some row, back))
    (hclk : s.clock = TcpLayerStepClock.effNow s now)
    (hplan : output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok (.Segment plan))
    (hpos : plan.text > 0#u64)
    (hrun : output.Conn.restart_after_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (TcpLayerStepClock.effNow s now) =
        ok (true, restarted)) :
    let s' : Tcp M Bf Rn Rw Ow := { s with rows := back (some restarted) }
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ esIdle cs',
      TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ esIdle) h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ esIdle)) cs' (tcpCookieTags cookieKey) ∧
      TcpLayerTopRowsInvPlus.RowsInvPlus mem laws config key cookieKey deviceMtu s' cs' (l ++ esIdle) ∧
      NotBeforeInv deviceMtu mem laws s' cs' (l ++ esIdle) ∧
      DueInv deviceMtu mem laws s' cs' (l ++ esIdle) ∧
      MadeAt r (TcpLayerStepClock.effNow s now).val esIdle ∧
      OnTime r l esIdle (TcpLayerStepClock.effNow s now).val
        (TcpLayerStepClock.effNow s now).val := by
  dsimp only
  obtain ⟨four, noTw, noSs, noSr⟩ := plan_text_pos_open_state
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row plan hplan hpos
  have hRows := hPlus.rows
  have hold := slotInv_of_invs hRel.clock_inv hRel.host_queue hRows hnb hdue hslot
  have hft := hold.slot_wf.connected
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcw_bnd, _, _, _,
    inc, hlast, hrm, _⟩ := hft four
  obtain ⟨esIdle, cs', hRel', hR', hRows', hnb', hdue', hAt, hOnTime, hcs_ne, hcs_nm⟩ :=
    idleRestart_step now hRel hR hRows hnb hdue hslot hmut hclk hplan hpos hrun
      (hPlus.reads hslot hlast).closing_no_text
      (fun _ hlast' => (hPlus.recovery hslot hlast').last_send_sync)
  have mssBound : row.congestion.mss.val ≤ 65535 := hcw_bnd.1
  have hrun_clk : output.Conn.restart_after_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.clock = ok (true, restarted) := by
    rw [hclk]; exact hrun
  have hframe := restart_after_idle_full_frame
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row restarted s.clock mssBound hrun_clk
  obtain ⟨cv, hcs_nm_eq, hcv_eq⟩ := hcs_nm inc hlast
  let s' : Tcp M Bf Rn Rw Ow := { s with rows := back (some restarted) }
  let nm := slotRecordId i row
  let inc' := Inc.appendOwn inc [Ev.entry (.idleRestart s.clock.val cv)]
  have hent' : entries inc'.log = entries inc.log ++ [.idleRestart s.clock.val cv] := by
    rw [TcpLayerTopFrame.appendOwn_entries]; simp [entries]
  have hproto' : inc'.proto = inc.proto := by
    unfold Conn.proto
    rw [show inc'.toConn.log = inc'.log from rfl, show inc.toConn.log = inc.log from rfl]
    rw [hent']
    simp [proj, List.filterMap_append, Entry.event?]
  have hagr' : inc'.agreed = inc.agreed := rfl
  obtain ⟨sameCount, readBack⟩ := laws.rows.2.1 s.rows i row back hmut restarted
  have hrecInv' : TcpLayerTopRowsInvPlus.RecordsInv deviceMtu laws s' cs' := by
    intro j r' hs'
    by_cases hj : j = i
    · rw [hj] at hs'
      have hread_s' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows i = ok (some restarted) := by
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some restarted)) i = _
        rw [readBack]; simp
      have hr_eq : r' = restarted := by
        obtain ⟨_, _, _, hr1⟩ := hs'
        exact Option.some.inj (ok_inj (hr1.symm.trans hread_s'))
      have hid_eq : slotRecordId i restarted = nm := by dsimp only [nm]; unfold slotRecordId; rw [hframe.generation]
      rw [hr_eq, hj, hid_eq, hcs_nm_eq]
      have hcs_eq : cs nm = (cs nm).dropLast ++ [inc] := by
        have hne : cs nm ≠ [] := fun h0 => by rw [h0] at hlast; simp at hlast
        have hdl := List.dropLast_append_getLast hne
        have hget_last : (cs nm).getLast hne = inc := by
          rw [List.getLast?_eq_some_getLast hne] at hlast
          exact Option.some.inj hlast
        simpa only [hget_last] using hdl.symm
      refine ⟨?_, .of_four (by rw [hframe.state]; exact four)⟩
      have hOldLast := hPlus.2.records i row hslot
      change TcpLayerTopRowsInvPlus.LastRecords deviceMtu (runsLaw laws) row (cs nm) at hOldLast
      rw [hcs_eq] at hOldLast
      refine TcpLayerTopRowsInvPlus.LastRecords.of_snoc (inc' := inc') hOldLast
        (expiry := fun expiry => expiry.frame_entries hframe.state (congrArg (·.retransmit) hframe.timers)
          hent' hagr' (TcpLayerSynExpiry.activeOpen_frame hent' rfl)
          (by simp [TcpLayerSynExpiry.Arm]) (by rw [rtoAfter_snoc_idleRestart]))
        (retry := fun r => r.of_silent_one (by rw [hframe.eq]) (by rw [hframe.eq]) (by rw [hframe.eq])
          (by rw [hframe.eq]) (by rw [hframe.eq]) (fun h => by rw [hframe.eq] at h; exact h)
          hagr' hent' rfl)
        (fun hOldRec => ?_) ?_
      swap
      · intro _ _ waiting
        have oldWaiting := hframe.state.symm.trans waiting
        have empty := (TcpLayerTopDataGeneralGoTakesText.finWait2_una_eq_max hR hRows hslot
          hcs_eq hrm oldWaiting).2.1
        have planOpen := hplan
        rw [TcpEffect.plan_of_opened _ _ _ _ (Or.inr (Or.inr (Or.inl oldWaiting)))] at planOpen
        have noText := plan_open_zero_of_empty _ _ _ _ row plan empty planOpen
        rw [noText] at hpos
        exact absurd hpos (by decide)
      have hquiet_rec : ∀ e ∈ [Entry.idleRestart s.clock.val cv], TcpLayerTopRowRecovery.Quiet e := fun e hm => by
        obtain rfl := List.mem_singleton.mp hm
        exact ⟨Or.inl rfl, (fun _ h => by cases h), (fun _ _ _ h => by cases h), (fun _ _ h => by cases h)⟩
      refine ⟨
        TcpLayerTopRowRecovery.RowRecovery.append_quiet
          (timerStart := fun o => o.of_append hagr' hent'
            (TcpLayerTopRowRecovery.noSample_of_all fun e member => by obtain rfl := List.mem_singleton.mp member; rfl)
            (fun f => ⟨hframe.state ▸ f.1, fun t => f.2 (hframe.state.trans t)⟩) (by rw [hframe.send])
            (by rw [hframe.send]) (by rw [hframe.retrans]) (by rw [hframe.retrans]) (by rw [hframe.eq])
            (by rw [hframe.rtt]))
          (holdStart := fun o => o.of_append hagr' hent' (·.quiet (by simp)) (by simp [Entry.ecnHoldExpiry?])
            (by simp [List.takeWhile, Entry.isReaction, Entry.isRtt])
            (fun f => ⟨hframe.state ▸ f.1, fun t => f.2 (hframe.state.trans t)⟩)
            ⟨by rw [hframe.ecn], by rw [hframe.ecn]⟩
            (by rw [hframe.send]; exact fun idle => ⟨idle, by rw [hframe.eq]⟩)
            (fun _ put => ⟨hframe.retrans ▸ put, by rw [hframe.rtt]⟩))
          (iwRow := fun h => TcpLayerTopRowIwCount.IwCount.of_pre h (by rw [hframe.state]; exact id)
            (by rw [hframe.send]) (by rw [hframe.send]) (fun q => by rw [hframe.eq] at q; exact q)
            (fun b => by rw [hframe.eq]; exact b) (by rw [hframe.send_cold])
            (fun a b => ⟨by
                show restarted.incarnation.congestion.cwnd.val ≤ restarted.incarnation.congestion.mss.val
                rw [hframe.mss]; exact Nat.le_trans (Nat.le_of_lt hframe.cwnd_lt) a,
              by
                show restarted.incarnation.congestion.recovery ≠ _
                rw [hframe.recovery]; exact b⟩)
            (TcpLayerTopRowIwCount.IwLogKept.rfl _) (by rw [hframe.state]; exact id))
          (ltRow := fun h => TcpLayerTopRowIwCount.LtCredit.of_same h (by rw [hframe.state]; exact id)
            (by rw [hframe.send_cold]) (TcpLayerTopRowIwCount.LtLogKept.rfl _) (by rw [hframe.state]; exact id))
          hOldRec.1
          (by rw [hframe.state]; exact id) (by rw [hframe.send]) (by rw [hframe.send])
          (by rw [hframe.send]) (by rw [hframe.send]) hframe.recover (by rw [hframe.send_cold])
          (by rw [hframe.retrans]) (by rw [hframe.retrans]) (by rw [hframe.retrans])
          hagr' hent' hquiet_rec (fun h => by rw [hframe.state] at h; exact h) hframe.recovery
          (fun oldKarn => TcpLayerTopRowRecovery.karnUnsampled_snoc oldKarn
            (by rw [hframe.state]; exact id) (by rw [hframe.agreed]) (by rw [hframe.eq])
            (by rw [hframe.send]) (by rw [hframe.send]) hagr' hent' (fun _ _ h => by cases h))
          (fun oldRto => TcpLayerTopRowRecovery.rtoEst_of_same oldRto
            (by rw [hframe.state]; exact id) hframe.rtt
            (by rw [hagr', hent', rtoAfter_snoc_idleRestart]))
          (fun oldLS => TcpLayerTopRowRecovery.lastSendLe_of_same oldLS
            (by rw [hframe.state]; exact id) (by rw [hframe.eq])
            (by rw [hent']; exact TcpLayerTopRowRecovery.lastTextSendAt_append_quiet _ _ hquiet_rec))
          (fun oldOrigin => oldOrigin.append_quiet hframe.state hframe.send
            (by rw [hframe.eq]) (by rw [hframe.ecn]) (by rw [hframe.retrans])
            (by rw [hframe.retrans]) hagr' hent' hquiet_rec)
          (fun oldSince => oldSince.of_same (by rw [hframe.state]; exact id) (by rw [hframe.send])
            (by rw [hframe.send]) (by rw [hframe.retrans]) (by rw [hframe.retrans])
            (by rw [hframe.eq]))
          (fun oldCover => TcpLayerTopRowRecovery.flightCover_of_same oldCover
            (by rw [hframe.state]; exact id) hframe.send (by rw [hframe.send_cold]) hagr'
            ⟨_, hent'⟩)
          (by rw [hframe.send_cold])
          (fun o => TcpLayerTopRowRecovery.FastGate.append_quiet o (by rw [hframe.state]; exact id)
            (by rw [hframe.state]) (by rw [hframe.send]) (by rw [hframe.send]) hframe.recovery
            hframe.recover hframe.repair (by rw [hframe.agreed]) (by rw [hframe.eq])
            (by rw [hframe.send_cold]) (by rw [hframe.send_cold]) (by rw [hframe.send_cold])
            (by rw [hframe.send_cold]) hagr' hent' hquiet_rec (fun h => by rw [hframe.eq]; exact h))
          (by rw [hframe.send]) (by rw [hframe.send_cold]) (by rw [hframe.eq])
          (by unfold TcpLayerTopRowRecovery.RoundColdKept; rw [hframe.send_cold]; simp)
          hframe.repair
          (fun _ a s => by rw [hframe.retrans] at a; rw [hframe.settings] at s; exact ⟨a, s⟩)
          (by rw [hframe.send]) (by rw [hframe.retrans]) (by rw [hframe.eq]),
        (by
          -- An idle restart changes only the congestion state and appends a quiet entry.
          refine TcpLayerTopRowReads.RowReads.frame hOldRec.2.1 idleRestartChangedParts
            (idleRestart_unchanged hframe) [] (idleRestart_xsame hframe)
            TcpLayerTopRowReads.RObs.all
            (TcpLayerTopRowReads.RObs.kept_of_quiet hagr' _ hent' hproto'
              (TcpLayerTopRowReads.noRed_cons True.intro TcpLayerTopRowReads.noRed_nil))
            TcpLayerTopRowReads.syncedStates
            (by
              rw [hframe.state]
              exact TcpLayerTopRowReads.mem_syncedStates_of_four four noTw noSr noSs) ?_
          reads_rest
          -- RFC 5681 section 4.1: the restart window is below the window before it
          case fw1_syn_cong =>
              exact TcpLayerTopRowReads.fw1SynCong_of_cut hOldRec.2.1.fw1_syn_cong hframe.state (by rw [hframe.send])
                (by rw [hframe.send]) hframe.mss (by rw [hframe.agreed]) hframe.recovery
                (by rw [hframe.send_cold]) (Nat.le_of_lt hframe.cwnd_lt)
                (fun h => Nat.le_trans (Nat.le_of_lt hframe.cwnd_lt)
                  (Nat.le_trans h (Nat.le_of_eq (congrArg UScalar.val hframe.mss.symm))))
                (by rw [hproto']) (by rw [hproto'])
          case fast_recover_lt_ru =>
              exact TcpLayerTopRowReads.fastRecoverLtRu_of_kept hOldRec.2.1.fast_recover_lt_ru
                hframe.state (by rw [hframe.agreed]) hframe.recovery hframe.recover
                (by rw [hframe.ecn])
          case fast_una_le =>
              exact TcpLayerTopRowReads.fastUnaLe_of_kept hOldRec.2.1.fast_una_le hframe.state
                hframe.recovery hframe.recover (by rw [hframe.send])
          case timer_resend_cursor =>
              exact TcpLayerTopRowReads.timeoutResendCursor_of_kept hOldRec.2.1.timer_resend_cursor
                (by rw [hframe.state]; exact id) hframe.recovery (by rw [hframe.send])
                (by rw [hframe.send]) (by rw [hframe.send]) (by rw [hframe.send]) (by rw [hframe.eq])
                (by rw [hframe.send_cold]) (by rw [hframe.send_cold])
          case cwnd_le_largest =>
              exact TcpLayerTopRowReads.cwndLeLargest_of_lower hOldRec.2.1.cwnd_le_largest
                hframe.state (Nat.le_of_lt hframe.cwnd_lt) hframe.ssthresh
          case cwnd_floor =>
              -- RFC 5681 section 4.1: the restart window is the initial window, at least SMSS
              intro four
              obtain ⟨ss0, -, ord0⟩ := hOldRec.2.1.cwnd_floor (hframe.state ▸ four)
              have hr : restarted.retrans = row.retrans := by rw [hframe.eq]
              refine ⟨?_, fun _ => ?_, ?_⟩
              · rw [hframe.mss, hframe.ssthresh]; exact ss0
              · rw [hframe.cwnd_iw, hframe.mss]; exact TcpLayerTopRowReads.le_initialWindow _
              · rw [hr, hframe.send]; exact ord0
          case mss_pos =>
              exact TcpLayerTopRowReads.mssPos_of_kept hOldRec.2.1.mss_pos
                (fun h => hframe.state ▸ h) hframe.mss
          case iss_guard =>
              exact TcpLayerTopRowReads.issGuard_of_restart hOldRec.2.1.iss_guard hOldRec.2.1.mss_pos
                hframe.state (by rw [hframe.send]) (by rw [hframe.ecn]) (by rw [hframe.ecn]) hframe.mss
                (Or.inr hframe.cwnd_iw)),
        TcpLayerTopRowPath.RowPathCong.of_append hOldRec.2.2.1
          (TcpLayerTopRowPath.RowPathCong.same_state hframe.state)
          (by rw [hframe.ends]) (by rw [hframe.send_cold]) hframe.mss (by rw [hframe.agreed]) (sm := by rw [hframe.agreed]) (ss := fun h => by rwa [hframe.state] at h)
          (tw := TcpLayerTopRowPath.RowPathCong.tw_same hframe.state)
          hent' (fun _ hm _ _ => by obtain rfl := List.mem_singleton.mp hm; exact ⟨(fun h => by cases h), (fun h => by cases h)⟩),
        TcpLayerTopRowSack.RowSackCong.of_quiet hOldRec.2.2.2
          (fun hft => by rw [← hframe.state]; exact hft) rfl hent' hquiet_rec
          (by rw [hframe.send]) (by rw [hframe.sacked]) (by rw [hframe.eq]) hframe.recovery
          (by rw [hframe.eq]) hframe.mss (by rw [hframe.eq]) ⟩
    · have hslot0 : SlotSome mem s j r' := by
        obtain ⟨cnt', hcnt', hlt', hread'⟩ := hs'
        have hread0 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some r') := by
          change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some restarted)) j = ok (some r') at hread'
          rw [readBack] at hread'
          simpa only [hj, ↓reduceIte] using hread'
        exact ⟨cnt', by rw [← sameCount]; exact hcnt', hlt', hread0⟩
      have hne_id : slotRecordId j r' ≠ nm := fun heq => hj (TcpLayerTopTimersTickFrameLog.slotRecordId_eq_iff heq)
      rw [hcs_ne _ hne_id]
      exact hPlus.2 j r' hslot0
  exact ⟨esIdle, cs', hRel', hR', ⟨hRows', hrecInv'⟩, hnb', hdue', hAt, hOnTime⟩

end ReceiptAndPlus

#print axioms idleRestartReceipt_plus

end TcpLayerTopTimersIdleRestart
