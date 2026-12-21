import FictionetLayerTcp
import TcpLayer.Lemmas.Handshake.Cookie.Stash.Route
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
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Tw.Listener.ListenerDispatch
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Base.TakesArriveOfTakeWithCe
import TcpLayer.Lemmas.Handshake.RowSpecs.CallSetRefused
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.SynRecv.Due.RowsInvOfRowsEquiv
import TcpLayer.Lemmas.Handshake.SynRecv.Due.RowsEquivSteps
import TcpLayer.Lemmas.Handshake.SynRecv.Due.SynRecvProcArmTaken
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.SentDue.SynRecvDueTickPlus
import TcpLayer.Lemmas.Handshake.SynSent.DuePlus.RowsInvPlusOfRowsEquiv
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Lemmas.RowsInvPlus.Arrive.OpenData.ArriveOpenTickClosedPlus
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Progress.Wrap.PrepareOfRowOffersWhenEmpty
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Lemmas.Timers.Reset.PopOwedRelCore
import TcpLayer.Lemmas.Timers.Tick.Close.Idle.TickRowOutCloseWithTiming
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.Close.Rel.TickCloseRelWithTiming
import TcpLayer.Lemmas.Timers.Tick.Early
import TcpLayer.Lemmas.Timers.Tick.Host.TickLoopDone
import TcpLayer.Lemmas.Timers.Tick.RecordInputs
import TcpLayer.Lemmas.Timers.Tick.Rel.Calm
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Timers.Progress.Wrap.HeldBackOfOwedPos
import TcpLayer.Effect.Conn.V6Arrival

/-! # Route 8 of the carried SYN-RECEIVED arrival: idle / user-timeout close

`synRecv_due_idle_close_plus`: a matched transport arrival on a sent `SYN-RECEIVED` row
whose wake is due and whose idle / user-timeout test holds at the arrival clock meets
`ArriveOblPlus`. The tick (`synRecv_due_tick_plus`) carries `TcpTopInvPlus`, closes the row
(`synRecv_idle_tick_closed`), and the second lookup on the closed row goes through
`TcpLayerTopRowsInvPlusArriveOpenData.finish_open_after_closing_tick_plus`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeSynRecvClassifyEnv
open TcpLayerTopHandshakeSynRecvDispatchProc
open TcpLayerTopHandshakeSynRecvConnected (SynRecvRoute)
open TcpLayerTopHandshakeSynRecvDue
open TcpLayerTopHandshakeSynSentDue (rowsInv_of_rowsEquiv)
open TcpLayerTopHandshakeSynSentDuePlus (recordsInv_of_rowsEquiv rowsInvPlus_of_rowsEquiv)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseArriveUntaken hiding netSwap
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpTopRel_of_rowsEquiv)
open TcpLayerTopTimersTickRelOut (TickFrame TickRowOut)
open TcpLayerStepClock (effNow stepped stepped_clock step_clock_eq)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowsInvPlusSteps
open TcpLayerTopRowsInvPlusTimers
open TcpLayerTopFrame
open TcpLayerTopTimersTickCloseLog (closeEv)
open TcpLayerTopTimersTickRtoCond
open TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersTickRtoRmiQuiet
open TcpLayerTopTimersTickRtoShape
open TcpLayerTopTimersTickRtoOk
open TcpLayerTopTimersTickEcnShape (TickEcnRelease)
open TcpLayerArrive (ok_inj)

open TcpLayerTopCloseArriveTwListener (OfferTimestampsRead)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusArriveSynRecvDueIdle

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- A due sent `SYN-RECEIVED` row whose idle / user-timeout test holds at the tick clock:
`tick_row_for_take` closes it. -/
theorem synRecv_idle_tick_closed {s0 : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {slot : Usize} {row : conn.Conn Bf Rn}
    {closed : Bool} {after : Tcp M Bf Rn Rw Ow}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s0 l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s0 cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s0 cs l) (hDue : DueInv deviceMtu mem laws s0 cs l)
    (hslot : SlotSome mem s0 slot row) (hsr : row.state = .SynReceived)
    (hwake : row.timers.wake.val ≤ s0.clock.val ∧ row.timers.wake < seq.FAR)
    (hidle : (row.user_timeout_at.val ≤ s0.clock.val ∧ row.user_timeout_at.val < seq.FAR.val) ∨
      TcpLayerTopTimersTickRow.idleUtAtFar row s0.clock)
    (hcnt_pos : ∀ inc, (cs (slotRecordId slot row)).getLast? = some inc →
      row.state = .SynReceived → row.send.una.val < row.send.max.val →
      row.retrans.retransmissions ≠ 0#u8 →
      0 < retransmissionTimeouts inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val))
    (htick : Tcp.tick_row_for_take mem s0 slot s0.clock = ok (closed, after)) :
    closed = true := by
  have hdue : TcpLayerTopTimersTickEarly.TickDue row s0.clock := Or.inl ⟨hwake.1, hwake.2⟩
  have hinv := TcpLayerTopTimersTickSlot.slotInv_of_invs hRel.clock_inv hRel.host_queue hRows hNB
    hDue hslot
  have hnotTw : ¬ TcpLayerTopTimersTickReturnRun.TwDue row s0.clock := by
    intro htw; have := htw.1; rw [hsr] at this; cases this
  obtain ⟨row1, back, closed1, after1, hrun0, hmut, htick1, hdirect⟩ :=
    TcpLayerTopTimersTickRelCalm.tick_row_for_take_due_exists s0 s0.clock hinv hslot hdue
  have hrun_bumped : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if s0.clock > row.now then s0.clock else row.now } s0.clock = ok row1 :=
    (TcpLayerTopTimersTickHost.output_tick_bumped _ _ _ _ row s0.clock).trans hrun0
  obtain ⟨_, _, _, _, _, _, hrow1Cl, _, _⟩ :=
    TcpLayerTopTimersTickCloseIdle.tick_row_idle_rel_with_timing
      hRel hR hRows hNB hDue rfl hslot hmut hrun_bumped ⟨hwake.1, hwake.2⟩ hnotTw
          (TcpEffect.not_fin_wait_2_due_of_state (by
          change row.state ≠ .FinWait2
          rw [hsr]
          exact conn.State.noConfusion)) hidle hcnt_pos
  have hcl1 : closed1 = true := by
    rw [hdirect.1, hrow1Cl]; rfl
  rw [htick] at htick1
  obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj htick1)
  exact hcl1

/-- **Route 8 (sent, due, idle / user-timeout close) over the carried relation.** -/
theorem synRecv_due_idle_close_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepareTotal : ∀ {s' : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {h' : List LayerEv}
      (clock : U64), TcpTopInvPlus mem laws config key cookieKey deviceMtu s' l' h' →
      ∃ o s'', (tcpTakes mem).LayerInst.prepare s' clock = ok (o, s'')) :
    ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
    network_of src dst = ok (some net) →
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
    fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
    ((match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false →
    syns_of dg = ok sy →
    syn_ignored decoded.fields.flags sy net = ok false →
    Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
    SlotSome mem s slot row → row.state = .SynReceived →
    ((row.send.iss.val < row.send.max.val ∧
        (row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR)) ∧
      ((row.user_timeout_at.val ≤ (effNow s now).val ∧
          row.user_timeout_at.val < seq.FAR.val) ∨
        TcpLayerTopTimersTickRow.idleUtAtFar row (effNow s now))) →
    TcpEffect.V6Device net deviceMtu →
    ArriveOblPlus mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  intro proto dg src dst net bytes decoded sy slot row haddr hnet hbytes hdec hunicast
    hsy hign hfind hslot hsr ⟨⟨hsent, hwake_le, hwake_lt⟩, hidle⟩ v6ev
  have rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h := H.toRel
  obtain ⟨actualSrc, actualDst, actualNet, actualBytes, actualSy, ce, input, addrRead, netRead,
    dataRead, synsRead, ceRead, inputBytes, inputLocal, broadcast, sourceValid, pairNet, below,
    _, _⟩ := arrive_transport_setup mem proto dg h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (haddr.symm.trans addrRead))
  obtain rfl := Option.some.inj (ok_inj (hnet.symm.trans netRead))
  obtain rfl := ok_inj (hbytes.symm.trans dataRead)
  obtain rfl := ok_inj (hsy.symm.trans synsRead)
  set wireSeg := TcpLayerTopDataGeneralGoHost.takeSeg hdec
  have hspec := Classical.choose_spec (TcpLayerCalls.decode_received_rfc_with_options net bytes _ hdec)
  have hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept wireSeg) := by
    have h1 := hspec.1; revert h1; cases net <;> exact id
  have hseg_hdr : wireSeg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val } := hspec.2.1
  obtain ⟨_, _, _, offset, _⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts hdec
  obtain ⟨sg, hsg, _, _, hsg_fl, _, _, _, _⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes offset
  have hign_sg : syn_ignored sg.flags sy net = ok false := by rw [hsg_fl]; exact hign
  obtain ⟨eff, s0, hstep_s, heq0, hroute⟩ :=
    TcpLayerCookieStash.take_with_mtu_route now net bytes sy ce decoded wireSeg rel hdec
      (fun j rj hfj hsj => by
        rw [hfind] at hfj; obtain rfl := Option.some.inj (ok_inj hfj)
        obtain rfl := slotSome_eq_of_row hsj (by obtain ⟨_, _, _, r⟩ := hslot; exact r)
        rw [hsr]; exact conn.State.noConfusion)
      (TcpLayerTopHandshakeArriveDispatch.dueAck_of_slot hfind hslot (fun _ => ⟨hwake_le, hwake_lt⟩))
      hrec_raw hseg_hdr
  have heff_eq : eff = effNow s now := by
    have hs1 := step_clock_eq mem s now
    rw [hstep_s] at hs1
    exact (Prod.mk.inj (ok_inj hs1)).1
  subst heff_eq
  have heff_val : (effNow s now).val = max (callTime now) s.clock.val :=
    TcpLayerStepClock.effNow_val s now
  have heff_clk : (effNow s now).val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now :=
    TcpLayerTopTimersReset.effNow_eq_clock now rel.clock_inv
  have hpublic : ∀ r final, Tcp.take_general_with_mtu mem s0 net bytes sy ce (effNow s now) deviceMtu = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final) :=
    fun r final htg => TcpLayerTopCloseArriveUntaken.takes_arrive_of_take_with_mtu mem s final now proto dg
      haddr hnet hbytes hsy ceRead (hroute r final htg) hunicast
  let clockEvents : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
  obtain ⟨cs, reads, rowsPlus, nb, due⟩ := H.witness
  have rows := rowsPlus.1
  have records := rowsPlus.2
  obtain ⟨_, sameRowsS, sameClockS, clockTimeS, steppedRel, steppedReads, steppedRows,
    steppedNB, steppedDue, atClock, onTimeClock⟩ :=
    TcpLayerTopTimersReset.step_clock_rel_with_reads now rel reads rows nb due
  have steppedRec : RecordsInv deviceMtu laws (stepped s now) cs :=
    recordsInv_of_rows_eq records sameRowsS
  have hsteppedEq : stepped s now = { s with clock := effNow s now } := by
    unfold stepped effNow; split <;> rfl
  have heq0_stepped : TcpRowsEquiv mem s0 (stepped s now) := by
    rw [hsteppedEq]; exact heq0
  have s0Rel := tcpTopRel_of_rowsEquiv heq0_stepped steppedRel
  have s0RowsPlus : RowsInvPlus mem laws config key cookieKey deviceMtu s0 cs (l ++ clockEvents) :=
    rowsInvPlus_of_rowsEquiv heq0_stepped ⟨steppedRows, steppedRec⟩
  have s0Rows := s0RowsPlus.1
  have s0NB := notBeforeInv_of_rowsEquiv heq0_stepped steppedNB
  have s0Due := dueInv_of_rowsEquiv heq0_stepped steppedDue
  have hs0_clk_eq : s0.clock = effNow s now :=
    heq0_stepped.2.2.2.2.2.2.2.2.2.2.2.1.trans (stepped_clock s now)
  have hs0_clk : Tcp.step_clock mem s0 (effNow s now) = ok (effNow s now, s0) :=
    TcpLayerStepClock.step_clock_at_clock mem hs0_clk_eq
  have hs0_owed : s0.owed = s.owed := heq0_stepped.1.trans (by rw [hsteppedEq])
  have hs0_owed_len : s0.owed_len = s.owed_len := heq0_stepped.2.2.1.trans (by rw [hsteppedEq])
  have hrowsSame0 : SameRows mem s0.rows s.rows :=
    ⟨heq0_stepped.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by rw [sameRowsS]),
      fun j => (heq0_stepped.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j).trans (by rw [sameRowsS])⟩
  have hfind_s0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot) :=
    find_for_congr_ok mem hrowsSame0 net _ _ hfind
  have hslot_s0 : SlotSome mem s0 slot row := by
    obtain ⟨n, hn, hlt, hr⟩ := hslot
    exact ⟨n, hrowsSame0.1.trans hn, hlt, (hrowsSame0.2 slot).trans hr⟩
  have hprep : 0 < s.owed_len.val → (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now) := fun pos =>
    TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem now rel pos
      (prepareTotal now H)
  have hwake_eff : row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake < seq.FAR :=
    ⟨by rw [heff_val]; exact hwake_le, hwake_lt⟩
  obtain ⟨closed, after, current, tickEvents, cs', htick, hframe, hslot_after, afterPlus,
    _, _, _, _, atTick, onTimeTick, outcome⟩ :=
    TcpLayerTopHandshakeSynRecvDuePlus.synRecv_due_tick_plus s0Rel steppedReads s0RowsPlus s0NB
      s0Due hs0_clk_eq hslot_s0 hsr hsent hwake_eff
      (TcpLayerTopTimersTickRecordInputs.timerTickRecordInputsCs_of_rowsInvPlus now rel reads
        rowsPlus hslot)
  have hclosed : closed = true := by
    have htick' : Tcp.tick_row_for_take mem s0 slot s0.clock = ok (closed, after) := by
      rw [hs0_clk_eq]; exact htick
    have hcnt_pos : ∀ inc, (cs (slotRecordId slot row)).getLast? = some inc →
        row.state = .SynReceived → row.send.una.val < row.send.max.val →
        row.retrans.retransmissions ≠ 0#u8 →
        0 < retransmissionTimeouts inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) := by
      intro inc hlast _ hlt hnz
      have hcnt := (TcpLayerTopTimersTickRecordInputs.synRetryMatches_of_rowsInvPlus_flight
        s0RowsPlus hslot_s0 (by rw [hsr]; trivial) hlt inc hlast).2.1
      have hpos : 0 < row.retrans.retransmissions.val := by
        rcases Nat.eq_zero_or_pos row.retrans.retransmissions.val with hz | hp
        · exact absurd (UScalar.eq_of_val_eq hz) hnz
        · exact hp
      omega
    exact synRecv_idle_tick_closed s0Rel steppedReads s0Rows s0NB s0Due hslot_s0 hsr
      (by rw [hs0_clk_eq]; exact hwake_eff) (by rw [hs0_clk_eq]; exact hidle) hcnt_pos htick'
  subst hclosed
  have currentClosed : current.state = .Closed := by
    cases outcome with
    | closed _ hst => exact hst
  let events : List (CallsEv Msg) := clockEvents ++ tickEvents
  have hPlus_after : TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ events) h := by
    simpa only [events, List.append_assoc] using afterPlus
  have hAt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At (effNow s now).val events := by
    rw [← clockTimeS] at atClock
    intro e he t ht
    rcases List.mem_append.mp he with h1 | h2
    · exact atClock e h1 t ht
    · exact atTick e h2 t ht
  have hOT : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events
      (effNow s now).val (effNow s now).val := by
    rw [← clockTimeS] at onTimeClock
    intro hrec
    simpa only [events, List.append_assoc] using onTimeTick (onTimeClock hrec)
  have hstepped0 : stepped s0 (effNow s now) = s0 :=
    TcpLayerStepClock.stepped_of_le s0 _ (by rw [hs0_clk_eq]; exact TcpLayerStepClock.callTime_le _)
  have heff0 : effNow s0 (effNow s now) = effNow s now :=
    (TcpLayerStepClock.effNow_of_le s0 _ (by rw [hs0_clk_eq]; exact TcpLayerStepClock.callTime_le _)).trans hs0_clk_eq
  have hfour : HasFourTuple row.state := by rw [hsr]; trivial
  have offerRead : OfferTimestampsRead deviceMtu laws := fun _ _ _ _ hm => hm.settings_reads.1
  have hunicast_b : DestinationUnicast (.Upward (.Transport proto dg)) := by
    intro p' d' s' d2' n' heq ha' hn'
    injection heq with hu; injection hu with hp hd; subst p'; subst d'
    rw [haddr] at ha'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj ha')
    rw [hnet] at hn'; obtain rfl := Option.some.inj (ok_inj hn')
    exact hunicast
  have hstep0 : Tcp.step_clock mem s0 (effNow s now) =
      ok (effNow s0 (effNow s now), stepped s0 (effNow s now)) :=
    step_clock_eq mem s0 (effNow s now)
  have htick0 : Tcp.tick_row_for_take mem (stepped s0 (effNow s now)) slot
      (effNow s0 (effNow s now)) = ok (true, after) := by
    rw [hstepped0, heff0]; exact htick
  have hframe0 : TickFrame mem (stepped s0 (effNow s now)) after slot := by
    rw [hstepped0]; exact hframe
  have hAt0 : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At (effNow s0 (effNow s now)).val events := by
    rw [heff0]; exact hAt
  have hOT0 : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events
      (effNow s0 (effNow s now)).val (effNow s0 (effNow s now)).val := by
    rw [heff0]; exact hOT
  have hclockMatch : (effNow s0 (effNow s now)).val =
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
    rw [heff0]; exact heff_clk
  exact TcpLayerTopRowsInvPlusArriveOpenData.finish_open_after_closing_tick_plus
    (v6ev := TcpEffect.arrival_of_v6Device v6ev haddr hnet)
    (start := s0) (startNow := effNow s now) (hasFin := (decoded.fields.flags.val &&& arrive.FIN.val) != 0)
    rel hprep offerRead hfour hunicast_b ⟨hs0_owed, hs0_owed_len⟩ s0Rel hclockMatch
    ⟨proto, dg, src, dst, decoded, rfl, haddr, hnet, hbytes, hdec, hsy, hign, hfind_s0, hslot_s0,
      ceRead⟩
    ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, haddr, hnet, hbytes, hdec, hsy, hign,
      hfind_s0, hslot_s0, rfl⟩
    (fun r final run => ⟨final, hpublic r final run, TcpLayerTopDataGeneralDefs.TcpObsEq.refl mem final⟩)
    hstep0 htick0 hframe0 hslot_after currentClosed hPlus_after hAt0 hOT0
    (by
      intro proto' dg' src' dst' decoded' seg' input' addr' _ _ dec' segOf' _ noRst'
      injection input' with hu; injection hu with hp hd; subst hp; subst hd
      rw [haddr] at addr'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj addr')
      rw [hdec] at dec'; injection (ok_inj dec') with sameDec; subst sameDec
      exact synRecv_sent_controlOnly rel hslot hsr hsent haddr hnet hbytes hdec segOf' hfind noRst')

#print axioms synRecv_idle_tick_closed
#print axioms synRecv_due_idle_close_plus

end TcpLayerTopRowsInvPlusArriveSynRecvDueIdle
