import FictionetLayerTcp
import TcpLayer.Top.Join.WaitersReturn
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
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Close.Arrive.Closing.Due.Survive.TickTimed
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Reopen.ReopenRowSettings
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rel.SendBufWf
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakePhase3
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveReadyOfTake
import TcpLayer.Lemmas.Handshake.RowSpecs.CallSetRefused
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.SynRecv.Due.RowsInvOfRowsEquiv
import TcpLayer.Lemmas.Handshake.SynRecv.Due.RowsEquivSteps
import TcpLayer.Lemmas.Handshake.SynRecv.Due.SynRecvProcArmTaken
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.Observers.SynRecvEstablishedFalse
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.SentDue.SynRecvDueTickPlusBranch
import TcpLayer.Lemmas.Handshake.SynSent.DuePlus.RowsInvPlusOfRowsEquiv
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynSentSteps.FinishSynSentDueClosedPlus
import TcpLayer.Lemmas.RowsInvPlus.Close.ArriveResetRecordsStep
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Progress.Wrap.PrepareOfRowOffersWhenEmpty
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Lemmas.Timers.Reset.PopOwedRelCore
import TcpLayer.Lemmas.Timers.Tick.RecordInputs
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.IdleBoundsBackoff
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Effect.Arrive.ReturnsToListen
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Timers.Progress.Wrap.HeldBackOfOwedPos
import TcpLayer.Effect.Tcp.TransportNetwork
import TcpLayer.Lemmas.Dispatch.FreeKept

/-! # The carried SYN-RECEIVED arrival after an R2 give-up tick

A sent `SYN-RECEIVED` row whose retransmission timer is due at the arrival's clock and has
reached R2 (`RtoR2Hit`) is given up by `Tcp.tick_row_for_take` before the segment is read
(branches 2 and 3 of `synRecv_due_tick_plus`): it returns passively to LISTEN, or is aborted
to CLOSED. `synRecv_due_r2_after` is the part the two routes share: the clock step, the tick over the carried relation, and the state the tick
left the row in (`synRecv_due_tick_plus_branch`). Each route then finishes on that state.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynRecvDue
open TcpLayerTopHandshakeSynRecvDuePlus
open TcpLayerTopHandshakeSynSentDuePlus (rowsInvPlus_of_rowsEquiv)
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpTopRel_of_rowsEquiv)
open TcpLayerTopTimersTickRelOut (TickFrame)
open TcpLayerStepClock (effNow stepped stepped_clock step_clock_eq)
open TcpLayerTopTimersTickRtoShape (RtoR2Hit)
open TcpLayerTopRowsInvPlus
open TcpLayerTopCloseArriveUntaken hiding netSwap
open TcpLayerTopCloseArriveCommon
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerArrive (ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusArriveSynRecvDueR2

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

private theorem slot_row_eq {s : Tcp M Bf Rn Rw Ow} {i : Usize} {a b : conn.Conn Bf Rn}
    (first : SlotSome mem s i a) (second : SlotSome mem s i b) : a = b := by
  obtain ⟨_, _, _, readA⟩ := first
  obtain ⟨_, _, _, readB⟩ := second
  rw [readA] at readB
  exact Option.some.inj (Result.ok_injective readB)

/-- **The shared part of the R2 routes.** A matched arrival on a sent `SYN-RECEIVED` row
whose wake is due, with no idle / user-timeout close, its retransmission timer due and R2
reached: the clock-stepped host `s0`, the tick of the row over the carried relation, and
the state the tick left it in (CLOSED, or LISTEN after a passive
open), with every fact a post-tick finisher reads. -/
theorem synRecv_due_r2_after {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sy : Syns} {slot : Usize} {row : conn.Conn Bf Rn}
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hunicast : ((match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (hsy : syns_of dg = ok sy)
    (hign : syn_ignored decoded.fields.flags sy net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (hslot : SlotSome mem s slot row) (hsr : row.state = .SynReceived)
    (hsent : row.send.iss.val < row.send.max.val)
    (hwake : row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR)
    (hnoIdle : ¬ ((row.user_timeout_at.val ≤ (effNow s now).val ∧
        row.user_timeout_at.val < seq.FAR.val) ∨
      TcpLayerTopTimersTickRow.idleUtAtFar row (effNow s now)))
    (hret : row.timers.retransmit.val ≤ (effNow s now).val ∧
      row.timers.retransmit.val < seq.FAR.val)
    (hr2 : RtoR2Hit row (effNow s now)) :
    ∃ (sg : arrive.Seg) (wireSeg : TcpProtoSpec.Segment) (traffic : U8)
      (cs0 : Nat → List (Inc Msg)) (s0 after : Tcp M Bf Rn Rw Ow) (current : conn.Conn Bf Rn)
      (closed : Bool) (events : List (CallsEv Msg)),
      arrive.seg_of decoded (Slice.len bytes) = ok sg ∧
      syn_ignored sg.flags sy net = ok false ∧
      dg.traffic_class = traffic ∧
      TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept wireSeg) ∧
      wireSeg.header =
        { srcPort := UInt16.ofNat decoded.fields.source_port.val
          dstPort := UInt16.ofNat decoded.fields.destination_port.val
          seq := UInt32.ofNat decoded.fields.sequence.val
          ack := UInt32.ofNat decoded.fields.acknowledgment.val
          dataOffset := decoded.fields.data_offset.val
          reserved := decoded.fields.reserved.val
          flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
          window := UInt16.ofNat decoded.fields.window.val
          checksum := UInt16.ofNat decoded.fields.checksum.val
          urgent := UInt16.ofNat decoded.fields.urgent.val } ∧
      (((sg.flags &&& arrive.RST) != 0#u8) = false →
        MayOweReset (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (tcpCookieTags cookieKey) l
          (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))))) ∧
      Machines.callTime now ≤ (effNow s now).val ∧
      (effNow s now).val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
      s0.clock = effNow s now ∧ s0.owed = s.owed ∧ s0.owed_len = s.owed_len ∧
      RowsInv mem laws config key cookieKey deviceMtu s0 cs0
        (l ++ (if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else [])) ∧
      HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ (if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []))) cs0 (tcpCookieTags cookieKey) ∧
      Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
        ok (some slot) ∧
      SlotSome mem s0 slot row ∧
      Tcp.tick_row_for_take mem s0 slot (effNow s now) = ok (closed, after) ∧
      TickFrame mem s0 after slot ∧
      SlotSome mem after slot current ∧
      after.clock = effNow s now ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ events) h ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At (effNow s now).val events ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events (effNow s now).val
        (effNow s now).val ∧
      (∀ r final, TcpEffect.takeGeneral mem s0 net bytes sy traffic (effNow s now) deviceMtu = ok (r, final) →
        Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, final)) ∧
      SynRecvDueTickOutcome row (effNow s now) closed current ∧
      SameRows mem s0.rows s.rows ∧ (s0.cookies = s.cookies ∧ s0.cookieSentAt = s.cookieSentAt) ∧
      (current.state = .Closed ∨
        (current.state = .Listen ∧ TcpLayerReturnsToListen.returnsToListen row = true ∧
          slotRecordId slot current = slotRecordId slot row ∧
          TcpLayerTopJoin.ReturnedToListen (slotRecordId slot current) events)) := by
  have rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h := H.toRel
  obtain ⟨actualSrc, actualDst, actualNet, actualBytes, actualSy, traffic, input, addrRead, netRead,
    dataRead, synsRead, ceRead, _, _, _, _, _, _, _, _⟩ := arrive_transport_setup mem proto dg h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (haddr.symm.trans addrRead))
  obtain rfl := Option.some.inj (ok_inj (hnet.symm.trans netRead))
  obtain rfl := ok_inj (hbytes.symm.trans dataRead)
  obtain rfl := ok_inj (hsy.symm.trans synsRead)
  set wireSeg := TcpLayerTopDataGeneralGoHost.takeSeg hdec
  have hspec := Classical.choose_spec
    (TcpLayerCalls.decode_received_rfc_with_options net bytes _ hdec)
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
    TcpLayerTopHandshakeArriveDispatch.take_eq_take_general_of_phase1 now net bytes sy traffic decoded wireSeg rel
      (fun j rj hfj hsj => by
        rw [hfind] at hfj; obtain rfl := Option.some.inj (ok_inj hfj)
        obtain rfl := slot_row_eq hsj hslot
        rw [hsr]; exact conn.State.noConfusion)
      (TcpLayerTopHandshakeArriveDispatch.dueAck_of_slot hfind hslot (fun _ => hwake))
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
  have hpublic : ∀ r final, TcpEffect.takeGeneral mem s0 net bytes sy traffic (effNow s now) deviceMtu =
      ok (r, final) → Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, final) :=
    fun r final htg => TcpLayerTopCloseArriveUntaken.arrive_ready_of_take mem s final now proto dg haddr hnet hbytes hsy ceRead
        rel.clock_inv.device_mtu_eq (hroute.trans htg) hunicast
  let clockEvents : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
  obtain ⟨cs, reads, rowsPlus, nb, due⟩ := H.witness
  have rows := rowsPlus.1
  have records := rowsPlus.2
  obtain ⟨_, sameRowsS, _, clockTimeS, steppedRel, steppedReads, steppedRows,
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
  have s0NB := notBeforeInv_of_rowsEquiv heq0_stepped steppedNB
  have s0Due := dueInv_of_rowsEquiv heq0_stepped steppedDue
  have hs0_clk_eq : s0.clock = effNow s now :=
    heq0_stepped.2.2.2.2.2.2.2.2.2.2.2.1.trans (stepped_clock s now)
  have hs0_owed : s0.owed = s.owed := heq0_stepped.1.trans (by rw [hsteppedEq])
  have hs0_owed_len : s0.owed_len = s.owed_len := heq0_stepped.2.2.1.trans (by rw [hsteppedEq])
  have hrowsSame0 : SameRows mem s0.rows s.rows :=
    ⟨heq0_stepped.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by rw [sameRowsS]),
      fun j => (heq0_stepped.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j).trans (by rw [sameRowsS])⟩
  have hfind_s0 : Tcp.find_for mem s0 net decoded.fields.source_port
      decoded.fields.destination_port = ok (some slot) :=
    find_for_congr_ok mem hrowsSame0 net _ _ hfind
  have hslot_s0 : SlotSome mem s0 slot row := by
    obtain ⟨n, hn, hlt, hr⟩ := hslot
    exact ⟨n, hrowsSame0.1.trans hn, hlt, (hrowsSame0.2 slot).trans hr⟩
  have tickInputs := TcpLayerTopTimersTickRecordInputs.timerTickRecordInputsCs_of_rowsInvPlus now
    rel reads rowsPlus hslot
  obtain ⟨closed, after, current, tickEvents, cs', htick, hframe, hslot_after, afterPlus, _, _, _,
    _, atTick, onTimeTick, outcome, branch⟩ :=
    synRecv_due_tick_plus_branch s0Rel steppedReads s0RowsPlus s0NB s0Due hs0_clk_eq hslot_s0 hsr
      hsent ⟨by rw [heff_val]; exact hwake.1, hwake.2⟩ tickInputs
  have hafter_clk : after.clock = effNow s now := hframe.clock.trans hs0_clk_eq
  have hAt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At (effNow s now).val
      (clockEvents ++ tickEvents) := by
    rw [← clockTimeS] at atClock
    intro e he t ht
    rcases List.mem_append.mp he with h1 | h2
    · exact atClock e h1 t ht
    · exact atTick e h2 t ht
  have hOT : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l (clockEvents ++ tickEvents)
      (effNow s now).val (effNow s now).val := by
    rw [← clockTimeS] at onTimeClock
    intro hrec
    simpa only [List.append_assoc] using onTimeTick (onTimeClock hrec)
  have hcontrol (notReset : ((sg.flags &&& arrive.RST) != 0#u8) = false) :
      MayOweReset (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (tcpCookieTags cookieKey) l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) :=
    synRecv_sent_controlOnly (proto := proto) rel hslot hsr hsent haddr hnet hbytes hdec hsg
      hfind notReset
  refine ⟨sg, wireSeg, traffic, cs, s0, after, current, closed, clockEvents ++ tickEvents, hsg, hign_sg,
    ceRead, hrec_raw, hseg_hdr, hcontrol, by rw [heff_val]; exact Nat.le_max_left _ _, heff_clk,
    hs0_clk_eq, hs0_owed, hs0_owed_len, s0RowsPlus.1, steppedReads, hfind_s0, hslot_s0, htick, hframe,
    hslot_after, hafter_clk, by simpa only [List.append_assoc] using afterPlus, hAt, hOT, hpublic,
    outcome, hrowsSame0, ⟨heq0.cookies, heq0.cookieSentAt⟩, ?_⟩
  refine (branch ⟨hnoIdle, hret, hr2⟩).imp_right fun ⟨state, passive, generation, tag, member, ended⟩ => ?_
  have sameRecord : slotRecordId slot current = slotRecordId slot row := by
    unfold slotRecordId
    rw [generation]
  refine ⟨state, passive, sameRecord, ?_⟩
  have returned : TcpLayerTopJoin.ReturnedToListen (slotRecordId slot row) tickEvents :=
    ⟨tag, member, ended.symm ▸ TcpLayerTopJoin.ReturnsToListenEv.timeout _⟩
  rw [sameRecord]
  exact returned.of_right

/-- A due tick that left the row CLOSED: the second lookup over the carried relation
(`finish_synSent_due_closed_plus`: a redispatched listener, or the CLOSED-port arms). -/
theorem synRecv_due_r2_closed {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepareTotal : ∀ {s' : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {h' : List LayerEv}
      (clock : U64), TcpTopInvPlus mem laws config key cookieKey deviceMtu s' l' h' →
      ∃ o s'', (tcpTakes mem).LayerInst.prepare s' clock = ok (o, s''))
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sy : Syns} {slot : Usize} {row : conn.Conn Bf Rn}
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hunicast : ((match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (hsy : syns_of dg = ok sy)
    (hign : syn_ignored decoded.fields.flags sy net = ok false)
    (hsr : row.state = .SynReceived)
    {sg : arrive.Seg} {traffic : U8} {cs0 : Nat → List (Inc Msg)}
    {s0 after : Tcp M Bf Rn Rw Ow} {current : conn.Conn Bf Rn} {closed : Bool}
    {events : List (CallsEv Msg)}
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign_sg : syn_ignored sg.flags sy net = ok false)
    (ceRead : dg.traffic_class = traffic)
    (hcontrol : ((sg.flags &&& arrive.RST) != 0#u8) = false →
      MayOweReset (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (tcpCookieTags cookieKey) l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))))
    (heff_clk : (effNow s now).val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hs0_clk_eq : s0.clock = effNow s now) (hs0_owed : s0.owed = s.owed)
    (hs0_owed_len : s0.owed_len = s.owed_len)
    (s0Rows : RowsInv mem laws config key cookieKey deviceMtu s0 cs0
      (l ++ (if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else [])))
    (hfind_s0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (hslot_s0 : SlotSome mem s0 slot row)
    (htick : Tcp.tick_row_for_take mem s0 slot (effNow s now) = ok (closed, after))
    (hframe : TickFrame mem s0 after slot)
    (hslot_after : SlotSome mem after slot current)
    (hafter_clk : after.clock = effNow s now)
    (hPlus_after : TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ events) h)
    (hAt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At (effNow s now).val events)
    (hOT : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events (effNow s now).val
      (effNow s now).val)
    (hpublic : ∀ r final, TcpEffect.takeGeneral mem s0 net bytes sy traffic (effNow s now) deviceMtu = ok (r, final) →
      Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, final))
    (outcome : SynRecvDueTickOutcome row (effNow s now) closed current)
    (hcl : current.state = .Closed)
    (v6ev : TcpEffect.V6Device net deviceMtu)
    (free : FreeToTick mem s0 (effNow s now) (.Upward (.Transport proto dg)) := by assumption) :
    TcpLayerTopArriveOver.ArriveOblOver mem config key cookieKey deviceMtu
      (fun final log crossings => TcpTopInvPlus mem laws config key cookieKey deviceMtu final log crossings ∧
        TcpLayerTopJoin.RedispatchWaits mem after final (log.drop l.length))
      s l h now (.Upward (.Transport proto dg)) := by
  have prepare : 0 < s.owed_len.val → OwesReply mem s now := fun pos =>
    TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem now H.toRel pos
      (prepareTotal now H)
  have closedTrue : closed = true := by
    cases outcome with
    | closed => rfl
    | listen _ hst => rw [hst] at hcl; cases hcl
    | synRecv _ hst => rw [hst] at hcl; cases hcl
  subst closedTrue
  exact TcpLayerTopRowsInvPlusArriveSynSent.finish_synSent_due_closed_plus (v6ev := v6ev) H.toRel prepare haddr
    hnet hbytes hdec hsg hsy ceRead hign hign_sg hunicast hcontrol (by rw [hsr]; trivial)
    hs0_clk_eq hs0_owed hs0_owed_len s0Rows hfind_s0 hslot_s0 htick hframe hslot_after hcl
    hafter_clk heff_clk hPlus_after hAt hOT hpublic

/-- **Route 11 (sent, due, R2 active abort), carried.** The tick aborts the row to CLOSED
(it does not go back to LISTEN: opened actively, or the user called CLOSE,
`returnsToListen`), then the second
lookup over the carried relation. -/
theorem synRecv_due_r2_abort_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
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
      ((match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) =
          false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
        ok (some slot) →
      SlotSome mem s slot row → row.state = .SynReceived →
      ((row.send.iss.val < row.send.max.val ∧
          (row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR)) ∧
        ¬ ((row.user_timeout_at.val ≤ (effNow s now).val ∧
            row.user_timeout_at.val < seq.FAR.val) ∨
          TcpLayerTopTimersTickRow.idleUtAtFar row (effNow s now)) ∧
        (row.timers.retransmit.val ≤ (effNow s now).val ∧
          row.timers.retransmit.val < seq.FAR.val) ∧
        RtoR2Hit row (effNow s now) ∧
        ¬ TcpLayerReturnsToListen.returnsToListen row = true) →
      TcpEffect.V6Device net deviceMtu →
      FreeToTick mem s (TcpLayerStepClock.effNow s now) (.Upward (.Transport proto dg)) →
      TcpLayerTopArriveOver.ArriveOblOver mem config key cookieKey deviceMtu
        (fun final log crossings => TcpTopInvPlus mem laws config key cookieKey deviceMtu final log crossings ∧
          TcpLayerTopJoin.RetiresWaits mem s final (log.drop l.length))
        s l h now (.Upward (.Transport proto dg)) := by
  intro proto dg src dst net bytes decoded sy slot row haddr hnet hbytes hdec hunicast hsy hign
    hfind hslot hsr ⟨⟨hsent, hwake⟩, hnoIdle, hret, hr2, hnotBack⟩ v6ev free
  obtain ⟨sg, _, traffic, cs0, s0, after, current, closed, events, hsg, hign_sg, ceRead, _, _,
    hcontrol, _, heff_clk, hs0_clk_eq, hs0_owed, hs0_owed_len, s0Rows, _, hfind_s0, hslot_s0,
    htick, hframe, hslot_after, hafter_clk, hPlus_after, hAt, hOT, hpublic, outcome, startRows, codec, branch⟩ :=
    synRecv_due_r2_after H haddr hnet hbytes hdec hunicast hsy hign hfind hslot hsr hsent hwake
      hnoIdle hret hr2
  have free := free.of_same_rows startRows codec.1 codec.2
  rcases branch with hcl | ⟨_, hpassive, _⟩
  · have priorSlot {j old} (other : j ≠ slot) (present : SlotSome mem s j old) : SlotSome mem after j old := by
      obtain ⟨n, counted, inside, read⟩ := present
      exact (hframe.slotSome_iff_of_ne other).mpr
        ⟨n, startRows.1.trans counted, inside, (startRows.2 j).trans read⟩
    exact TcpLayerTopArriveOver.ArriveOblOver.mono
      (fun _ _ _ related => ⟨related.1, related.2.after_closed_tick hslot_after hcl (fun _ _ => priorSlot)⟩)
      (synRecv_due_r2_closed (v6ev := v6ev) H prepareTotal haddr hnet hbytes hdec hunicast hsy hign hsr hsg
        hign_sg ceRead hcontrol heff_clk hs0_clk_eq hs0_owed hs0_owed_len s0Rows hfind_s0
        hslot_s0 htick hframe hslot_after hafter_clk hPlus_after hAt hOT hpublic outcome hcl)
  · exact absurd hpassive hnotBack

end TcpLayerTopRowsInvPlusArriveSynRecvDueR2
