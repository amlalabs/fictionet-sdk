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
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.Over
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Common.TimeWaitSendClean
import TcpLayer.Lemmas.Close.Arrive.Reopen.ArrivePhase3ReopenTaken
import TcpLayer.Lemmas.Close.Arrive.Reopen.ReopenRowSettings
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.TimeWait.ArrivePhase3TimeWaitTaken
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rel.SendBufWf
import TcpLayer.Lemmas.Close.Arrive.Tw.Listener.ListenerDispatch
import TcpLayer.Lemmas.Close.Arrive.Tw.NoRoom.ArrivePhase3TimeWaitNoRoomTaken
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Base.TakesArriveOfTakeWithCe
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Step
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Timestamps
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.RowSpecs.CallSetRefused
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.SynRecv.Due.ArriveSynRecvDueSentCs
import TcpLayer.Lemmas.Handshake.SynRecv.Due.RowsInvOfRowsEquiv
import TcpLayer.Lemmas.Handshake.SynRecv.Due.SettleListenEquiv
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.ArmTaken.SynRecvGoStepSynDischarge
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.Observers.SynRecvEstablishedFalse
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.Unsent.Arrive.SynRecvDueOutcomeOfDeferredR2
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.Unsent.Steps
import TcpLayer.Lemmas.Handshake.SynSent.DuePlus.RowsInvPlusOfRowsEquiv
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RetryDeferred
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ArriveOblRecordsOfRowsSame
import TcpLayer.Lemmas.RowsInvPlus.Arrive.OpenData.ArriveOpenDataPlus
import TcpLayer.Lemmas.RowsInvPlus.Arrive.RecordsPreservedArriveOfLeaves
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ReplaceListenRowNowWith
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynSentSteps.FinishSynSentDueClosedPlus
import TcpLayer.Lemmas.RowsInvPlus.Close.ArriveResetRecordsStep
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Receipts
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.Progress.Wrap.PrepareOfRowOffersWhenEmpty
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Lemmas.Timers.Reset.PopOwedRelCore
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Keep
import TcpLayer.Lemmas.Timers.Tick.Rel.Calm
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.Timers.Tick.Take

/-! # Route 4 of the carried SYN-RECEIVED arrival: unsent, due, R2

`synRecv_unsent_r2_plus`: a matched arrival on a `SYN-RECEIVED` row whose `<SYN,ACK>` is
unsent (`SND.MAX <= ISS`), whose deferred retry is due and whose retry limit (R2) is
reached, over the carried relation (`ArriveOblPlus`). The arrival first runs the row's
due tick (`SelectedDeferredTickReceiptPlus`, the R2 receipt
`DeferredR2Installed`), then takes the segment on the installed row:

* `CLOSED` (the tick closed the slot): the second lookup
  (`finish_open_after_closing_tick_plus`);
* `LISTEN` (passive return): the carried listener dispatch on the ticked host
  (`arrive_transport_decoded_plus`), lifted back with
  `arriveOblPlus_of_open_tick_owed_pos`; with no reset owed or a `<RST>` the listener
  takes the segment (`listen_room_or_rst_taken_plus`) and `arriveOblPlus_of_open_tick_taken`
  lifts it;
* `TIME-WAIT` (return to the saved TIME-WAIT): `arrive_time_wait_plus`, or the taken
  TIME-WAIT arms (`timeWait_empty_or_rst_taken_plus`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeSynRecvClassifyEnv
open TcpLayerTopHandshakeSynRecvDue
open TcpLayerTopHandshakeSynSentDuePlus (rowsInvPlus_of_rowsEquiv)
open TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseArriveUntaken hiding netSwap
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpTopRel_of_rowsEquiv)
open TcpLayerTopTimersTickRelOut (TickFrame TickRowOut)
open TcpLayerStepClock (effNow stepped stepped_clock step_clock_eq)
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowsInvPlusArrive (TakenOver TakenOver.plus recordsStep_of_rowBump
  arrive_transport_listen_non_syn_with arrive_transport_listener_zero_mss_records
  selected_listener_dispatch_arrive listenSynAcceptPlus arrive_listen_syn_usable_plus
  arrive_transport_decoded_plus)
open TcpLayerTopTimersTickRtoOk
open TcpLayerTopHandshakeSynRecvDuePlus
open TcpLayerArrive (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusArriveSynRecvUnsentR2

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

private theorem slot_row_eq {s : Tcp M Bf Rn Rw Ow} {i : Usize} {a b : conn.Conn Bf Rn}
    (first : SlotSome mem s i a) (second : SlotSome mem s i b) : a = b := by
  obtain ⟨_, _, _, readA⟩ := first
  obtain ⟨_, _, _, readB⟩ := second
  rw [readA] at readB
  exact Option.some.inj (Result.ok_injective readB)

/-! ## Taken TIME-WAIT and LISTEN arrivals on the ticked host -/

/-- A TIME-WAIT arrival with no reset owed, or carrying `<RST>`, is taken over the carried
relation: the taken TIME-WAIT arms (ordinary, stale, no room, reopen) with their records
steps. -/
theorem timeWait_empty_or_rst_taken_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} (now : U64) (b : Bl) {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (H : TcpTopInvPlus mem laws config key s l h)
    (target : TargetsRow mem s b i row hasFin) (state : row.state = .TimeWait)
    (notDue : TcpLayerTopCloseSpec.isTimeWaitDue row (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock) = false)
    (notTimeout : ¬ (row.user_timeout_at.val < seq.FAR.val ∧
      row.user_timeout_at.val ≤ (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock).val))
    (unicast : DestinationUnicast b) (farRto : row.incarnation.timers.retransmit = seq.FAR)
    (emptyOrRst : s.owed_len.val = 0 ∨
      ∀ decoded seg, TcpLayerTopCloseArriveReopen.ReopenInput mem s b i decoded seg →
        ((seg.flags &&& arrive.RST) != 0#u8) = true) :
    TakenOver mem config key (TcpTopInvPlus mem laws config key) s l h now b := by
  have rel := H.toRel
  obtain ⟨cs, reads, rowsPlus, nb, due⟩ := H.witness
  have four : HasFourTuple row.state := by rw [state]; trivial
  have offerRead : ∀ cs inc, ActiveRowInc mem laws s cs l i row inc →
      row.settings.offer_timestamps =
        tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened :=
    fun _ _ hact => hact.2.2.2.settings_reads.1
  have lift (taken : TimeWaitTakenRecords mem laws config key s cs l h now b) :
      TakenOver mem config key (TcpTopInvPlus mem laws config key) s l h now b := by
    obtain ⟨final, es, run, related, step, atTime, onTime⟩ := taken
    exact ⟨final, es, run, TcpTopInvPlus.of_step related step rowsPlus.2, atTime, onTime⟩
  have ordinary (stay : ∀ decoded seg, TcpLayerTopCloseArriveReopen.ReopenInput mem s b i decoded seg →
      TcpLayerTopCloseArriveSpec.reopenTwScope row seg = false) :
      TakenOver mem config key (TcpTopInvPlus mem laws config key) s l h now b :=
    lift (TcpLayerTopCloseArriveTimeWait.arrive_phase3_timeWait_taken mem laws config key now b rel
      target state notDue notTimeout unicast farRto offerRead reads rowsPlus.1 nb due
      (fun _ hact => ⟨hact.2.2.2.settings_reads.2.1, hact.2.2.2.settings_reads.2.2,
        ((rowsPlus.reads hact.1 hact.2.2.1).challenge_sync four).2 config.receive_bytes key⟩)
      stay (fun _ _ _ _ _ hact hstay => twStay_of_plus H hact state hstay))
  rcases emptyOrRst with empty | rst
  · have room : s.owed_len ≠ Slice.len ((owedLaw laws).view s.owed) := by
      intro full
      have positive := rel.clock_inv.owed_cap_pos
      have capacity := congrArg UScalar.val full
      rw [empty, Slice.len_val] at capacity
      omega
    exact TcpLayerTopCloseArriveReopen.timeWait_reopen_cases target ordinary
      (fun stale => lift (TcpLayerTopCloseArriveTimeWait.arrive_phase3_timeWait_stale_taken mem laws
        config key now b rel target state notDue notTimeout unicast farRto stale offerRead reads
        rowsPlus.1 nb due))
      (fun zero => lift (TcpLayerTopCloseArriveTwNoRoom.arrive_phase3_timeWait_noRoom_taken mem laws
        config key now b rel target state notDue notTimeout unicast farRto zero room offerRead reads
        rowsPlus.1 nb due))
      (fun can => lift (TcpLayerTopCloseArriveReopen.arrive_phase3_reopen_taken mem laws config key
        now b rel target state notDue notTimeout farRto offerRead reads rowsPlus.1 nb due can))
  · exact ordinary (fun decoded seg input =>
      TcpLayerTopCloseArriveReopen.reopenTwScope_false_of_rst row seg (rst decoded seg input))

/-- A LISTEN arrival with room in the reset ring, or carrying `<RST>`, is taken over the
carried relation: the usable SYN accept, the zero-MSS SYN reset, and the non-SYN arms
(ignored, ACK reset). -/
theorem listen_room_or_rst_taken_plus
    {host : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {events : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sy : Syns) (slot : Usize)
    (row : conn.Conn Bf Rn)
    (H : TcpTopInvPlus mem laws config key host log events)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (ignored : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem host slot row) (state : row.state = .Listen)
    (roomOrRst : host.owed_len.val < ((owedLaw laws).view host.owed).length ∨
      (Flags.ofNat decoded.fields.flags.val).rst = true) :
    TakenOver mem config key (TcpTopInvPlus mem laws config key) host log events now
      (.Upward (.Transport proto dg)) := by
  have rel := H.toRel
  obtain ⟨actualSrc, actualDst, actualNet, actualBytes, actualSy, ce, input, addrRead, netRead,
    dataRead, synsRead, _, inputBytes, inputLocal, broadcast, sourceValid, pairNet, below, _,
    finish⟩ := arrive_transport_setup mem proto dg events
  obtain ⟨srcEq, dstEq⟩ := Prod.mk.inj (ok_inj (addrRead.symm.trans addresses))
  subst actualSrc actualDst
  have netEq := Option.some.inj (ok_inj (netRead.symm.trans network))
  have bytesEq := ok_inj (dataRead.symm.trans datagram)
  subst actualNet actualBytes
  have syEq := ok_inj (synsRead.symm.trans syns)
  subst actualSy
  have finishUnicast (r : Arrived) (next : Tcp M Bf Rn Rw Ow) :=
    finish host next now r (broadcast.trans unicast)
  obtain ⟨seg, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have receivedWire : Received (netOf net) (tcpOcts bytes.val) (.accept seg) := by
    cases net <;> exact received
  have flags : seg.header.flags = Flags.ofNat decoded.fields.flags.val := by rw [header]
  obtain ⟨cs, reads, rows, _, _⟩ := rel.witness
  by_cases pure : (Flags.ofNat decoded.fields.flags.val).rst = false ∧
      (Flags.ofNat decoded.fields.flags.val).ack = false ∧
      (Flags.ofNat decoded.fields.flags.val).syn = true
  · by_cases usable : TcpLayerTopHandshakeArriveListenSyn.ListenSynMssUsable row decoded
    · obtain ⟨after, evs, arrived, plus, atTime, onTime⟩ :=
        listenSynAcceptPlus now proto dg src dst net bytes decoded sy slot row H addresses network
          datagram decode unicast syns ignored find selected state pure.1 pure.2.1 pure.2.2 usable
      exact ⟨after, evs, arrived, plus, atTime, onTime⟩
    · have room : host.owed_len.val < ((owedLaw laws).view host.owed).length :=
        roomOrRst.resolve_right (fun reset => by rw [pure.1] at reset; cases reset)
      have port := (selected_listener_dispatch_arrive src dst net _ _ slot row network find selected
        state reads rows).1
      exact TakenOver.plus H fun _ reads0 rows0 nb0 due0 =>
        arrive_transport_listener_zero_mss_records now proto dg src dst net bytes sy ce input decoded
          slot row rel network decode ignored find selected state port room usable syns inputBytes
          (broadcast.trans unicast) broadcast sourceValid
          (fun _ incoming r0 w0 => (selected_listener_dispatch_arrive src dst net _ _ slot row
            network find selected state r0 w0).2 incoming)
          (fun _ r0 w0 => TcpLayerTopHandshakeArriveListenSyn.listener_timestamp_of_row_readback slot
            row selected state r0 w0 (fun _ hm => hm.settings_reads.1))
          pure.1 pure.2.1 pure.2.2 inputLocal pairNet below finishUnicast reads0 rows0 nb0 due0
  · have nonSyn : seg.header.flags.rst = true ∨ seg.header.flags.ack = true ∨
        seg.header.flags.syn = false := by
      rw [flags]
      by_cases rst : (Flags.ofNat decoded.fields.flags.val).rst = true
      · exact Or.inl rst
      · by_cases ack : (Flags.ofNat decoded.fields.flags.val).ack = true
        · exact Or.inr (Or.inl ack)
        · exact Or.inr (Or.inr (Bool.eq_false_iff.mpr fun syn =>
            pure ⟨Bool.eq_false_iff.mpr rst, Bool.eq_false_iff.mpr ack, syn⟩))
    have notFull : (seg.header.flags.rst = false ∧ seg.header.flags.ack = true) →
        host.owed_len.val < ((owedLaw laws).view host.owed).length := fun ⟨noRst, _⟩ =>
      roomOrRst.resolve_right (fun reset => by rw [flags] at noRst; rw [noRst] at reset; cases reset)
    exact TakenOver.plus H fun _ reads0 rows0 nb0 due0 =>
      (arrive_transport_listen_non_syn_with now proto dg src dst net bytes sy ce input decoded seg
        slot row rel network decode syns ignored find selected state nonSyn notFull receivedWire
        header inputBytes inputLocal (broadcast.trans unicast) broadcast sourceValid pairNet below
        finishUnicast reads0 rows0 nb0 due0).mono (fun _ _ _ hr => recordsStep_of_rowBump hr)

/-! ## Route 4 -/

/-- **Route 4 (unsent, due, R2) over the carried relation.** The R2 receipt of the due
deferred tick installs a CLOSED, LISTEN or TIME-WAIT row; the arrival is then taken on it. -/
theorem synRecv_unsent_r2_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} (H : TcpTopInvPlus mem laws config key s l h)
    (prepareTotal : ∀ {s' : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {h' : List LayerEv}
      (clock : U64), TcpTopInvPlus mem laws config key s' l' h' →
      ∃ o s'', (tcpTakes mem).LayerInst.prepare s' clock = ok (o, s''))
    (unheld : TcpLayerTopRowsInvPlusPrepare.SelectedDeferredTickReceiptPlus laws config key
      TickDeferredDue)
    (heldExpiry : TcpLayerTopRowsInvPlusPrepare.SelectedDeferredTickReceiptPlus laws config key
      (fun row clock => TickHeldDeferred row clock ∧ DeferredDeadlineDue row clock)) :
    ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
      SlotSome mem s slot row → row.state = .SynReceived →
      (row.send.max.val ≤ row.send.iss.val ∧
        (row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR) ∧
        (row.timers.retransmit.val ≤ max (callTime now) s.clock.val ∧
          row.timers.retransmit.val < seq.FAR.val) ∧
        ¬ (row.ecn.timer_hold = true ∧ (row.retrans.first_handoff = .None ∨
          (row.retrans.first_handoff = .Deferred ∧
            ¬ DeferredDeadlineDue row (effNow s now)))) ∧
        (3 ≤ row.retrans.retransmissions.val ∧
          row.retrans.retry_since.val + 180000 ≤ max (callTime now) s.clock.val)) →
      ArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  intro proto dg src dst net bytes decoded sy slot row haddr hnet hbytes hdec hunicast
    hsy hign hfind hslot hsr ⟨unsent, ⟨hwake_le, hwake_lt⟩, reached, notPacingOnly, threshold⟩
  have rel : TcpTopRel mem laws config key s l h := H.toRel
  have prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now := fun pos =>
    TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem now rel pos
      (prepareTotal now H)
  have prepareAfter {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)}
      (kept : TcpTopInvPlus mem laws config key after l' h) (positive : 0 < after.owed_len.val) :
      OwesPrepare (tcpTakes mem) after (effNow s now) :=
    TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem
      (effNow s now) kept.toRel positive (prepareTotal (effNow s now) kept)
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
  obtain ⟨eff, s0, hstep_s, heq0, htk_eq⟩ :=
    TcpLayerTopHandshakeArriveDispatch.take_eq_take_general_of_phase1 now net bytes sy ce decoded
      wireSeg rel
      (fun j rj hfj hsj => by
        rw [hfind] at hfj; obtain rfl := Option.some.inj (ok_inj hfj)
        obtain rfl := slot_row_eq hsj hslot
        rw [hsr]; exact conn.State.noConfusion)
      hrec_raw hseg_hdr
  have heff_eq : eff = effNow s now := by
    have hs1 := step_clock_eq mem s now
    rw [hstep_s] at hs1
    exact (Prod.mk.inj (ok_inj hs1)).1
  subst heff_eq
  have heff_val : (effNow s now).val = max (callTime now) s.clock.val :=
    TcpLayerStepClock.effNow_val s now
  have heff_clk : (effNow s now).val = (tcpHostForm config.receive_bytes key).clock l now :=
    TcpLayerTopTimersReset.effNow_eq_clock now rel.clock_inv
  have hpublic : ∀ r final, Tcp.take_general mem s0 net bytes sy ce (effNow s now) = ok (r, final) →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, final) := by
    intro r final htg
    exact TcpLayerHost.arrive_take_unicast mem s now proto dg src dst net bytes sy ce r final
      haddr hnet (by cases net <;> exact hunicast) hbytes hsy ceRead (htk_eq.trans htg)
  let clockEvents : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
  obtain ⟨cs, reads, rowsPlus, nb, due⟩ := H.witness
  have rows := rowsPlus.1
  have records := rowsPlus.2
  obtain ⟨_, sameRowsS, sameClockS, clockTimeS, steppedRel, steppedReads, steppedRows,
    steppedNB, steppedDue, atClock, onTimeClock⟩ :=
    TcpLayerTopTimersReset.step_clock_rel_with_reads now rel reads rows nb due
  have steppedRec : RecordsInv laws (stepped s now) cs :=
    recordsInv_of_rows_eq records sameRowsS
  have hsteppedEq : stepped s now = { s with clock := effNow s now } := by
    unfold stepped effNow; split <;> rfl
  have heq0_stepped : TcpRowsEquiv mem s0 (stepped s now) := by
    rw [hsteppedEq]; exact heq0
  have s0Rel := tcpTopRel_of_rowsEquiv heq0_stepped steppedRel
  have s0RowsPlus : RowsInvPlus mem laws config key s0 cs (l ++ clockEvents) :=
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
  -- The due deferred tick at R2 (as in `arrive_synRecv_unsent_deferred_r2_plus`).
  have hfour_s : HasFourTuple row.state := by rw [hsr]; trivial
  have wakeE : row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake < seq.FAR :=
    ⟨by rw [heff_val]; exact hwake_le, hwake_lt⟩
  have reached' : row.timers.retransmit.val ≤ (effNow s now).val ∧
      row.timers.retransmit.val < seq.FAR.val := by rw [heff_val]; exact reached
  have expiry := synRecv_deferred_expiry_of_reached reached' notPacingOnly
  have maxIss : row.send.max = row.send.iss := by
    apply UScalar.eq_of_val_eq
    have wf := (s0Rows.slot_wf slot row hslot_s0).connected hfour_s
    have iss := wf.iss_le_una
    have next := wf.una_le_next
    have max := wf.next_le_max
    omega
  have empty : row.send.una = row.send.max :=
    ((s0Rows.syn_una_iss_sync slot row hslot_s0 hfour_s).1 (.inr hsr)).trans maxIss.symm
  have noTimeout : ¬ (row.user_timeout_at.val ≤ (effNow s now).val ∧
      row.user_timeout_at.val < seq.FAR.val) := by
    rw [synRecv_unsent_user_timeout_far s0Rows s0NB hslot_s0 hsr empty]
    exact fun timeout => (Nat.lt_irrefl _) timeout.2
  have guard := synRecv_unsent_deferred_retry_guard s0Rows hslot_s0 hsr maxIss wakeE expiry
    noTimeout
  have hit := (synRecv_r2_hit_iff (eff := effNow s now) s0Rows hslot_s0 hsr).mpr
    (by rw [heff_val]; exact threshold)
  have inv := TcpLayerTopTimersTickSlot.slotInv_of_invs s0Rel.clock_inv s0Rel.host_queue s0Rows
    s0NB s0Due hslot_s0
  obtain ⟨_, _, closed, after, _, _, htick, _⟩ :=
    TcpLayerTopTimersTickRelCalm.tick_row_for_take_due_exists s0 (effNow s now) inv hslot_s0
      (.inl ⟨wakeE.1, wakeE.2⟩)
  have nativeTick : Tcp.tick_row_for_take mem s0 slot s0.clock = ok (closed, after) := by
    rwa [hs0_clk_eq]
  have result : TickRowOut mem laws config key s0 (l ++ clockEvents) h slot row s0.clock closed
        after ∧
      TcpLayerTopRowsInvPlusPrepare.TickRowRecordsPlus laws config key after cs (l ++ clockEvents) h
        (slotRecordId slot row) s0.clock ∧
      TcpLayerTopTimersTickDeferredReceipt.DeferredR2Installed mem after slot row s0.clock closed ∧
      row.retrans.first_handoff = .Deferred := by
    rw [← hs0_clk_eq] at guard hit
    have receipt := guard.elim
      (fun branch => unheld s0 after cs (l ++ clockEvents) h slot row closed s0Rel steppedReads
        s0RowsPlus s0NB s0Due hslot_s0 branch nativeTick)
      (fun branch => heldExpiry s0 after cs (l ++ clockEvents) h slot row closed s0Rel steppedReads
        s0RowsPlus s0NB s0Due hslot_s0 branch nativeTick)
    exact ⟨receipt.1, receipt.2.1, receipt.2.2.1 hit, receipt.2.2.2⟩
  obtain ⟨out, keep, installed, marker⟩ := result
  obtain ⟨_, _, _, _, hframe, _, _, _, _, _⟩ := out
  rw [hs0_clk_eq] at installed
  obtain ⟨current, hslot_after, outcome, _⟩ := synRecv_due_outcome_of_deferred_r2 installed
  obtain ⟨tickEvents, kept, atTick, _, cs', afterReads, afterPlus, afterNB, afterDue, _, timed⟩ :=
    keep
  rw [hs0_clk_eq] at atTick timed
  -- The ticked host.
  let events : List (CallsEv Msg) := clockEvents ++ tickEvents
  have hafter_clk : after.clock = effNow s now := hframe.clock.trans hs0_clk_eq
  have hPlus_after : TcpTopInvPlus mem laws config key after (l ++ events) h := by
    simpa only [events, List.append_assoc] using
      (⟨kept.kept, kept.clock_inv, kept.host_queue,
        ⟨cs', afterReads, afterPlus, afterNB, afterDue⟩, kept.no_wire_close, kept.no_rtt_cleared, kept.open_first⟩ :
        TcpTopInvPlus mem laws config key after ((l ++ clockEvents) ++ tickEvents) h)
  have hRel_after : TcpTopRel mem laws config key after (l ++ events) h := hPlus_after.toRel
  have hAt : (tcpHostForm config.receive_bytes key).At (effNow s now).val events := by
    rw [← clockTimeS] at atClock
    intro e he t ht
    rcases List.mem_append.mp he with h1 | h2
    · exact atClock e h1 t ht
    · exact atTick e h2 t ht
  have hOT : OnTime (tcpHostForm config.receive_bytes key) l events
      (effNow s now).val (effNow s now).val := by
    rw [← clockTimeS] at onTimeClock
    intro hrec
    simpa only [events, List.append_assoc] using timed (onTimeClock hrec)
  have hRows_after : RowsInv mem laws config key after cs' (l ++ events) := by
    simpa only [events, List.append_assoc] using afterPlus.1
  have hNB_after : NotBeforeInv mem laws after cs' (l ++ events) := by
    simpa only [events, List.append_assoc] using afterNB
  have hofferRead : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead laws :=
    fun _ _ _ _ hm => hm.settings_reads.1
  have hcontrol (notReset : ((sg.flags &&& arrive.RST) != 0#u8) = false) :
      (tcpHostForm config.receive_bytes key).controlOnly l
        (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) := by
    obtain ⟨inc, last, matched, _⟩ :=
      TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows hslot hfour_s
    have recovery := rowsPlus.recovery hslot last
    have position := (recovery.retryDeferred hfour_s empty marker).1
    exact synRecv_controlOnly_of_rto_or_ack (proto := proto) reads hslot hsr last matched
      haddr hnet hbytes hdec hsg hfind (.inl ⟨_, position⟩) notReset
  have hunicast_b : DestinationUnicast (.Upward (.Transport proto dg)) := by
    intro p' d' s' d2' n' heq ha' hn'
    injection heq with hu; injection hu with hp hd; subst p'; subst d'
    rw [haddr] at ha'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj ha')
    rw [hnet] at hn'; obtain rfl := Option.some.inj (ok_inj hn')
    exact hunicast
  have rstBit : (Flags.ofNat decoded.fields.flags.val).rst = ((sg.flags &&& arrive.RST) != 0#u8) := by
    have test := TcpLayerArrive.has_rst sg.flags
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at test
    rw [← hsg_fl]
    exact (ok_inj test).symm
  cases outcome with
  | closed _ hcl =>
    have hstep0 : stepped s0 (effNow s now) = s0 :=
      TcpLayerStepClock.stepped_of_le s0 _ (by rw [hs0_clk_eq]; exact TcpLayerStepClock.callTime_le _)
    have heff0 : effNow s0 (effNow s now) = effNow s now :=
      (TcpLayerStepClock.effNow_of_le s0 _ (by rw [hs0_clk_eq]; exact TcpLayerStepClock.callTime_le _)).trans hs0_clk_eq
    refine TcpLayerTopRowsInvPlusArriveOpenData.finish_open_after_closing_tick_plus
      (start := s0) (startNow := effNow s now) (L0 := l ++ clockEvents)
      rel prepare hofferRead hfour_s hunicast_b ⟨hs0_owed, hs0_owed_len⟩ s0Rel
      (by rw [heff0]; exact heff_clk)
      ⟨proto, dg, src, dst, decoded, rfl, haddr, hnet, hbytes, hdec, hsy, hign, hfind_s0, hslot_s0,
        ceRead⟩
      ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, haddr, hnet, hbytes, hdec, hsy, hign,
        hfind_s0, hslot_s0, rfl⟩
      (fun r final run => ⟨final, hpublic r final run, TcpLayerTopDataGeneralDefs.TcpObsEq.refl mem final⟩)
      (by rw [hstep0, heff0]; exact hs0_clk)
      (by rw [hstep0, heff0]; exact htick)
      (by rw [hstep0]; exact hframe)
      hslot_after hcl hPlus_after (by rw [heff0]; exact hAt) (by rw [heff0]; exact hOT) ?_
    intro proto' dg' src' dst' decoded' seg' input' addr' net' data' dec' segOf' _ noRst
    injection input' with hu; injection hu with hp hd; subst proto'; subst dg'
    rw [haddr] at addr'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj addr')
    rw [hdec] at dec'; obtain rfl := core.result.Result.Ok.inj (ok_inj dec')
    rw [hsg] at segOf'; obtain rfl := ok_inj segOf'
    exact hcontrol noRst
  | listen _ hlis hnowEq hwakeFar hport hbound hpassive hnotTwRow =>
    have htick_false : Tcp.tick_row_for_take mem s0 slot (effNow s now) = ok (false, after) := htick
    have hfind_after := find_for_after_return_listen steppedReads s0Rows hRows_after hframe
      hslot_s0 hsr hpassive hnotTwRow hslot_after hlis hport hbound hfind_s0
    have sameRow : ∀ slot' row', Tcp.find_for mem after net decoded.fields.source_port
        decoded.fields.destination_port = ok (some slot') → SlotSome mem after slot' row' →
        row'.state = .Listen := by
      intro slot' row' found occupied
      rw [hfind_after] at found
      obtain rfl := Option.some.inj (ok_inj found)
      obtain rfl := slot_row_eq occupied hslot_after
      exact hlis
    have hnotEst : current.state ≠ .Established := by rw [hlis]; exact conn.State.noConfusion
    have hneCl : current.state ≠ .Closed := by rw [hlis]; exact conn.State.noConfusion
    have hnotWake : ¬ (current.timers.wake.val ≤ (effNow s now).val ∧
        current.timers.wake.val < seq.FAR.val) := by
      intro due; rw [hwakeFar] at due; exact Nat.lt_irrefl _ due.2
    have hnotFar : ¬ (effNow s now = seq.FAR ∧ current.incarnation.tw_at_far = true) := by
      intro far
      have quiet : current.incarnation.tw_at_far = false := (hNB_after.time_wait_only slot current
        hslot_after (by rw [hlis]; exact conn.State.noConfusion)).2
      have atFar := far.2
      rw [quiet] at atFar
      cases atFar
    by_cases hposRst : 0 < s.owed_len.val ∧ ((sg.flags &&& arrive.RST) != 0#u8) = false
    · have hobl : ArriveOblPlus mem laws config key after (l ++ events) h (effNow s now)
          (.Upward (.Transport proto dg)) :=
        arrive_transport_decoded_plus (effNow s now) proto dg src dst net bytes decoded hPlus_after
          haddr hnet hbytes hdec hunicast (prepareAfter hPlus_after)
          (fun slot' row' occupied listens _ r0 w0 =>
            TcpLayerTopHandshakeArriveListenSyn.listener_timestamp_of_row_readback slot' row'
              occupied listens r0 w0 (fun _ hm => hm.settings_reads.1))
          (fun sy' slot' row' syns' adm' found occupied listens rst ack syn usable =>
            arrive_listen_syn_usable_plus (effNow s now) proto dg src dst net bytes decoded sy'
              slot' row' hPlus_after haddr hnet hbytes hdec hunicast syns' adm' found occupied
              listens rst ack syn usable)
          (fun _ slot' row' _ _ found occupied st => absurd
            ((sameRow slot' row' found occupied).symm.trans st) conn.State.noConfusion)
          (fun _ slot' row' _ _ found occupied st => absurd
            ((sameRow slot' row' found occupied).symm.trans st) conn.State.noConfusion)
          (fun _ slot' row' _ _ found occupied st => by
            rw [sameRow slot' row' found occupied] at st; simp [IsOpenDataState] at st)
          (fun _ slot' row' _ _ found occupied st => by
            rw [sameRow slot' row' found occupied] at st; simp [IsClosingState] at st)
      exact TcpLayerTopRowsInvPlusArriveSynSent.arriveOblPlus_of_open_tick_owed_pos hposRst.1
        prepare (hcontrol hposRst.2) hs0_clk hafter_clk heff_clk haddr hnet hunicast hbytes hdec
        hsg hsy ceRead hign_sg hrec_raw hseg_hdr hfind_s0 htick_false hfind_after hslot_after
        hnotEst hneCl hnotWake hnotFar hnowEq hPlus_after hAt hOT hpublic hobl
    · have roomOrRst : after.owed_len.val < ((owedLaw laws).view after.owed).length ∨
          (Flags.ofNat decoded.fields.flags.val).rst = true := by
        by_cases hpos : 0 < s.owed_len.val
        · right
          rw [rstBit]
          cases h0 : ((sg.flags &&& arrive.RST) != 0#u8)
          · exact absurd ⟨hpos, h0⟩ hposRst
          · rfl
        · left
          have hlen : after.owed_len = s.owed_len := hframe.owed_len.trans hs0_owed_len
          have positive := hRel_after.clock_inv.owed_cap_pos
          rw [hlen]; omega
      obtain ⟨final, es, arrived, plus, atTime, onTime⟩ :=
        listen_room_or_rst_taken_plus (effNow s now) proto dg src dst net bytes decoded sy slot
          current hPlus_after haddr hnet hbytes hdec hunicast hsy hign hfind_after hslot_after hlis
          roomOrRst
      exact TcpLayerTopRowsInvPlusArriveSynSent.arriveOblPlus_of_open_tick_taken hs0_clk
        hafter_clk heff_clk haddr hnet hunicast hbytes hdec hsg hsy ceRead hign_sg hrec_raw
        hseg_hdr hfind_s0 htick_false hfind_after hslot_after hnotEst hneCl hnotWake hnotFar
        hnowEq hPlus_after hAt hOT hpublic ⟨final, es, arrived, plus, atTime, onTime⟩
  | timeWait _ htw hnowEq hnotTwDue hrtoFar hutFar hends hnotWake hnotFar =>
    have htick_false : Tcp.tick_row_for_take mem s0 slot (effNow s now) = ok (false, after) := htick
    have hfour_tw : HasFourTuple current.state := by rw [htw]; trivial
    have hfind_after := find_for_after_same_ends hRows_after hslot_s0 hfour_s hslot_after hfour_tw
      hends hfind_s0
    have htarg_after : TargetsRow mem after (.Upward (.Transport proto dg)) slot current
        ((decoded.fields.flags.val &&& arrive.FIN.val) != 0) :=
      ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, haddr, hnet, hbytes, hdec, hsy, hign,
        hfind_after, hslot_after, rfl⟩
    have hnotEst : current.state ≠ .Established := by rw [htw]; exact conn.State.noConfusion
    have hneCl : current.state ≠ .Closed := by rw [htw]; exact conn.State.noConfusion
    have hclk_if : (if TcpLayerStepClock.clockAt (effNow s now) > after.clock then TcpLayerStepClock.clockAt (effNow s now)
          else after.clock) = effNow s now :=
      (TcpLayerStepClock.effNow_of_le after (effNow s now) (by
        rw [hafter_clk]; exact TcpLayerStepClock.callTime_le _)).trans hafter_clk
    have hnot_tw_if : TcpLayerTopCloseSpec.isTimeWaitDue current
        (if TcpLayerStepClock.clockAt (effNow s now) > after.clock then TcpLayerStepClock.clockAt (effNow s now)
          else after.clock) = false := by
      rw [hclk_if]; exact hnotTwDue
    have hnot_ut_if : ¬ (current.user_timeout_at.val < seq.FAR.val ∧
        current.user_timeout_at.val ≤
          (if TcpLayerStepClock.clockAt (effNow s now) > after.clock then TcpLayerStepClock.clockAt (effNow s now)
          else after.clock).val) := by
      rw [hutFar]; intro h0; exact Nat.lt_irrefl _ h0.1
    by_cases hposRst : 0 < s.owed_len.val ∧ ((sg.flags &&& arrive.RST) != 0#u8) = false
    · have htwLive := TcpLayerTopRowsInvPlusClose.arrive_time_wait_plus (effNow s now)
        (.Upward (.Transport proto dg)) hPlus_after htarg_after htw hunicast_b
        (prepareAfter hPlus_after)
      exact TcpLayerTopRowsInvPlusArriveSynSent.arriveOblPlus_of_open_tick_owed_pos hposRst.1
        prepare (hcontrol hposRst.2) hs0_clk hafter_clk heff_clk haddr hnet hunicast hbytes hdec
        hsg hsy ceRead hign_sg hrec_raw hseg_hdr hfind_s0 htick_false hfind_after hslot_after
        hnotEst hneCl hnotWake hnotFar hnowEq hPlus_after hAt hOT hpublic htwLive
    · have hcond : after.owed_len.val = 0 ∨
          ∀ decoded' seg', TcpLayerTopCloseArriveReopen.ReopenInput mem after
            (.Upward (.Transport proto dg)) slot decoded' seg' →
            ((seg'.flags &&& arrive.RST) != 0#u8) = true := by
        by_cases hpos : 0 < s.owed_len.val
        · right
          have hrstT : ((sg.flags &&& arrive.RST) != 0#u8) = true := by
            cases h0 : ((sg.flags &&& arrive.RST) != 0#u8)
            · exact absurd ⟨hpos, h0⟩ hposRst
            · rfl
          rintro decoded' seg' ⟨proto', dg', src', dst', net', bytes', sy', heq, ha', hn', hb', hd',
            hs', _, _, _⟩
          injection heq with hu; injection hu with hp hd; subst proto'; subst dg'
          rw [haddr] at ha'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj ha')
          rw [hnet] at hn'; obtain rfl := Option.some.inj (ok_inj hn')
          rw [hbytes] at hb'; obtain rfl := ok_inj hb'
          rw [hdec] at hd'; obtain rfl := core.result.Result.Ok.inj (ok_inj hd')
          rw [hsg] at hs'; obtain rfl := ok_inj hs'
          exact hrstT
        · left
          have hlen : after.owed_len = s.owed_len := hframe.owed_len.trans hs0_owed_len
          rw [hlen]; omega
      obtain ⟨final, es, arrived, plus, atTime, onTime⟩ :=
        timeWait_empty_or_rst_taken_plus (effNow s now) (.Upward (.Transport proto dg)) hPlus_after
          htarg_after htw hnot_tw_if hnot_ut_if hunicast_b hrtoFar hcond
      exact TcpLayerTopRowsInvPlusArriveSynSent.arriveOblPlus_of_open_tick_taken hs0_clk
        hafter_clk heff_clk haddr hnet hunicast hbytes hdec hsg hsy ceRead hign_sg hrec_raw
        hseg_hdr hfind_s0 htick_false hfind_after hslot_after hnotEst hneCl hnotWake hnotFar
        hnowEq hPlus_after hAt hOT hpublic ⟨final, es, arrived, plus, atTime, onTime⟩

  | synRecv _ hsr1 _ _ _ _ _ =>
    exfalso
    cases installed with
    | listen sel st _ _ _ _ _ _ =>
      obtain rfl := slot_row_eq sel hslot_after
      rw [hsr1] at st; cases st
    | timeWait sel st _ _ _ _ _ _ _ =>
      obtain rfl := slot_row_eq sel hslot_after
      rw [hsr1] at st; cases st

end TcpLayerTopRowsInvPlusArriveSynRecvUnsentR2
