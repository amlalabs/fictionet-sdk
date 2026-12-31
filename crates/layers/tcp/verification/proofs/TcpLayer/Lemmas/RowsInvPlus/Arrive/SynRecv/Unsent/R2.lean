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
import TcpLayer.Lemmas.Close.Arrive.Reopen.ReopenRowSettings
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rel.SendBufWf
import TcpLayer.Lemmas.Close.Arrive.Tw.Listener.ListenerDispatch
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakePhase3
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveReadyOfTake
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Step
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Timestamps
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.RowSpecs.CallSetRefused
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.SynRecv.Due.ArriveSynRecvDueSentCs
import TcpLayer.Lemmas.Handshake.SynRecv.Due.RowsInvOfRowsEquiv
import TcpLayer.Lemmas.Handshake.SynRecv.Due.RowsEquivSteps
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.ArmTaken.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.Observers.SynRecvEstablishedFalse
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.Unsent.Arrive.SynRecvDueOutcomeOfDeferredR2
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.Unsent.Steps
import TcpLayer.Lemmas.Handshake.SynSent.DuePlus.RowsInvPlusOfRowsEquiv
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RetryDeferred
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ArriveOblRecordsOfRowsSame
import TcpLayer.Lemmas.RowsInvPlus.Arrive.OpenData.ArriveOpenTickClosedPlus
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ListenTick.Plus
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ListenerZeroMssPlus
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ListenNonSynPlus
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
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Timers.Progress.Wrap.HeldBackOfOwedPos
import TcpLayer.Effect.Conn.V6Arrival
import TcpLayer.Lemmas.Dispatch.FreeKept

/-! # Route 4 of the carried SYN-RECEIVED arrival: unsent, due, R2

`synRecv_unsent_r2_plus`: a matched arrival on a `SYN-RECEIVED` row whose `<SYN,ACK>` is
unsent (`SND.MAX <= ISS`), whose deferred retry is due and whose retry limit (R2) is
reached, over the carried relation (`ArriveOblPlus`). The arrival first runs the row's
due tick (`SelectedDeferredTickReceiptPlus`, the R2 receipt
`DeferredR2Installed`), then takes the segment on the installed row:

* `CLOSED` (the tick closed the slot): the second lookup
  (`finish_open_after_closing_tick_plus`);
* `LISTEN` (passive return): the row at the selected slot takes the segment, beside any
  other listener on its port (`TcpLayerTopRowsInvPlusArriveListenTick.listen_tick_plus`).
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
open TcpLayerTopArriveOver (TakenOver)
open TcpLayerTopRowsInvPlusArrive (recordsStep_of_rowBump
  arrive_transport_listen_non_syn_with arrive_transport_listener_zero_mss_records
  selected_listener_dispatch_arrive listenSynAcceptPlus arrive_listen_syn_usable_plus
  arrive_transport_decoded_over)
open TcpLayerTopTimersTickRtoOk
open TcpLayerTopHandshakeSynRecvDuePlus
open TcpLayerArrive (ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusArriveSynRecvUnsentR2

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

private theorem slot_row_eq {s : Tcp M Bf Rn Rw Ow} {i : Usize} {a b : conn.Conn Bf Rn}
    (first : SlotSome mem s i a) (second : SlotSome mem s i b) : a = b := by
  obtain ⟨_, _, _, readA⟩ := first
  obtain ⟨_, _, _, readB⟩ := second
  rw [readA] at readB
  exact Option.some.inj (Result.ok_injective readB)

/-! ## Taken LISTEN arrivals on the ticked host -/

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
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu host log events)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : ((match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (ignored : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem host net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem host slot row) (state : row.state = .Listen)
    (roomOrRst : host.owed_len.val < ((owedLaw laws).view host.owed).length ∨
      (Flags.ofNat decoded.fields.flags.val).rst = true)
    (v6ev : TcpEffect.V6Device net deviceMtu)
    (free : FreeToTick mem host (effNow host now) (.Upward (.Transport proto dg)) := by assumption) :
    TakenOver mem config key cookieKey deviceMtu (TcpTopInvPlus mem laws config key cookieKey deviceMtu) host log events now
      (.Upward (.Transport proto dg)) := by
  have rel := H.toRel
  obtain ⟨actualSrc, actualDst, actualNet, actualBytes, actualSy, traffic, input, addrRead, netRead,
    dataRead, synsRead, ceRead, inputBytes, inputLocal, broadcast, sourceValid, pairNet, below, _,
    finish⟩ := arrive_transport_setup mem proto dg events
  obtain ⟨srcEq, dstEq⟩ := Prod.mk.inj (ok_inj (addrRead.symm.trans addresses))
  subst actualSrc actualDst
  have netEq := Option.some.inj (ok_inj (netRead.symm.trans network))
  have bytesEq := ok_inj (dataRead.symm.trans datagram)
  subst actualNet actualBytes
  have syEq := ok_inj (synsRead.symm.trans syns)
  subst actualSy
  have finishUnicast : ∀ (r : Arrived) (next : Tcp M Bf Rn Rw Ow),
      Tcp.take mem host net bytes sy traffic now host.device_mtu = ok (r, next) →
      Tcp.arrive_ready mem host now (.Upward (.Transport proto dg)) = ok (.Done, next) :=
    fun r next ht => TcpLayerTopCloseArriveUntaken.arrive_ready_of_take mem host next now proto dg addresses network datagram
        synsRead ceRead rfl ht unicast
  obtain ⟨seg, received, header, _⟩ :=
    TcpLayerCalls.decode_received_rfc_with_options net bytes (.Ok decoded) decode
  have receivedWire : Received (netOf net) (tcpOcts bytes.val) (.accept seg) := by
    cases net <;> exact received
  have flags : seg.header.flags = Flags.ofNat decoded.fields.flags.val := by rw [header]
  obtain ⟨cs, reads, rows, _, _⟩ := rel.witness
  by_cases pure : (Flags.ofNat decoded.fields.flags.val).rst = false ∧
      (Flags.ofNat decoded.fields.flags.val).ack = false ∧
      (Flags.ofNat decoded.fields.flags.val).syn = true ∧
      (Flags.ofNat decoded.fields.flags.val).fin = false
  · by_cases usable : TcpLayerTopHandshakeArriveListenSyn.ListenSynMssUsable deviceMtu net row decoded
    · obtain ⟨after, evs, arrived, plus, _, atTime, onTime⟩ :=
        listenSynAcceptPlus now proto dg src dst net bytes decoded sy slot row H free.toFreeToAnswer addresses network
          datagram decode unicast syns ignored find selected state pure.1 pure.2.1 pure.2.2.1 pure.2.2.2 usable v6ev
      exact ⟨after, evs, arrived, plus, atTime, onTime⟩
    · have room : host.owed_len.val < ((owedLaw laws).view host.owed).length :=
        roomOrRst.resolve_right (fun reset => by rw [pure.1] at reset; cases reset)
      have port := (selected_listener_dispatch_arrive src dst net _ _ slot row network find selected
        state reads rows).1
      exact TakenOver.plus (cookieKey := cookieKey) (deviceMtu := deviceMtu) H fun _ reads0 rows0 nb0 due0 =>
        TakenOver.mono (fun _ _ _ related => ⟨related.1, related.2.1⟩)
        (arrive_transport_listener_zero_mss_records (cookieKey := cookieKey) (deviceMtu := deviceMtu) now proto dg src
            dst net bytes sy ceRead input decoded
          slot row rel network decode ignored find selected state port room usable syns inputBytes
          (broadcast.trans unicast) broadcast sourceValid
          (fun _ incoming r0 w0 => (selected_listener_dispatch_arrive src dst net _ _ slot row
            network find selected state r0 w0).2 incoming)
          (fun _ r0 w0 => TcpLayerTopHandshakeArriveListenSyn.listener_timestamp_of_row_readback slot
            row selected state r0 w0 (fun _ hm => hm.settings_reads.1))
          pure.1 pure.2.1 pure.2.2.1 pure.2.2.2 inputLocal pairNet below finishUnicast reads0 rows0 nb0 due0)
  · have nonSyn : seg.header.flags.rst = true ∨ seg.header.flags.ack = true ∨
        seg.header.flags.syn = false ∨ seg.header.flags.fin = true := by
      rw [flags]
      by_cases rst : (Flags.ofNat decoded.fields.flags.val).rst = true
      · exact Or.inl rst
      · by_cases ack : (Flags.ofNat decoded.fields.flags.val).ack = true
        · exact Or.inr (Or.inl ack)
        · by_cases syn : (Flags.ofNat decoded.fields.flags.val).syn = true
          · exact Or.inr (Or.inr (Or.inr (Bool.eq_true_of_not_eq_false fun fin =>
              pure ⟨Bool.eq_false_iff.mpr rst, Bool.eq_false_iff.mpr ack, syn, fin⟩)))
          · exact Or.inr (Or.inr (Or.inl (Bool.eq_false_iff.mpr syn)))
    have notFull : (seg.header.flags.rst = false ∧ seg.header.flags.ack = true) →
        host.owed_len.val < ((owedLaw laws).view host.owed).length := fun ⟨noRst, _⟩ =>
      roomOrRst.resolve_right (fun reset => by rw [flags] at noRst; rw [noRst] at reset; cases reset)
    exact TakenOver.plus (cookieKey := cookieKey) (deviceMtu := deviceMtu) H fun _ reads0 rows0 nb0 due0 =>
      ((arrive_transport_listen_non_syn_with (v6ev := fun _ => v6ev) (cookieKey := cookieKey) (deviceMtu := deviceMtu)
          now proto dg src dst net bytes sy ceRead addresses datagram input decoded seg
        slot row rel network decode syns ignored find selected state nonSyn notFull receivedWire
        header inputBytes inputLocal (broadcast.trans unicast) broadcast sourceValid pairNet below
        finishUnicast reads0 rows0 nb0 due0).mono (fun _ _ _ kept => kept.1))

/-! ## Route 4 -/

/-- **Route 4 (unsent, due, R2) over the carried relation.** The R2 receipt of the due
deferred tick installs a CLOSED, LISTEN or TIME-WAIT row; the arrival is then taken on it. -/
theorem synRecv_unsent_r2_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepareTotal : ∀ {s' : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {h' : List LayerEv}
      (clock : U64), TcpTopInvPlus mem laws config key cookieKey deviceMtu s' l' h' →
      ∃ o s'', (tcpTakes mem).LayerInst.prepare s' clock = ok (o, s''))
    (unheld : TcpLayerTopRowsInvPlusPrepare.SelectedDeferredTickReceiptPlus laws config key cookieKey deviceMtu
      TickDeferredDue)
    (heldExpiry : TcpLayerTopRowsInvPlusPrepare.SelectedDeferredTickReceiptPlus laws config key cookieKey deviceMtu
      (fun row clock => TickHeldDeferred row clock ∧ DeferredDeadlineDue row clock)) :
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
      (row.send.max.val ≤ row.send.iss.val ∧
        (row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR) ∧
        ¬ ((row.user_timeout_at.val ≤ (effNow s now).val ∧ row.user_timeout_at.val < seq.FAR.val) ∨
          TcpLayerTopTimersTickRow.idleUtAtFar row (effNow s now)) ∧
        (row.timers.retransmit.val ≤ max (callTime now) s.clock.val ∧
          row.timers.retransmit.val < seq.FAR.val) ∧
        ¬ (row.ecn.timer_hold = true ∧ (row.retrans.first_handoff = .None ∨
          (row.retrans.first_handoff = .Deferred ∧
            ¬ DeferredDeadlineDue row (effNow s now)))) ∧
        (3 ≤ row.retrans.retransmissions.val ∧
          row.retrans.retry_since.val + conn.r2SynMs.val ≤ max (callTime now) s.clock.val)) →
      TcpEffect.V6Device net deviceMtu →
      FreeToTick mem s (TcpLayerStepClock.effNow s now) (.Upward (.Transport proto dg)) →
      TcpLayerTopArriveOver.ArriveOblOver mem config key cookieKey deviceMtu
        (fun next log crossings => TcpTopInvPlus mem laws config key cookieKey deviceMtu next log crossings ∧
          TcpLayerTopJoin.RetiresWaits mem s next (log.drop l.length))
        s l h now (.Upward (.Transport proto dg)) := by
  intro proto dg src dst net bytes decoded sy slot row haddr hnet hbytes hdec hunicast
    hsy hign hfind hslot hsr ⟨unsent, ⟨hwake_le, hwake_lt⟩, noTimeout, reached, notPacingOnly, threshold⟩ v6ev free
  have rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h := H.toRel
  have prepare : 0 < s.owed_len.val → OwesReply mem s now := fun pos =>
    TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem now rel pos
      (prepareTotal now H)
  have prepareAfter {after : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)}
      (kept : TcpTopInvPlus mem laws config key cookieKey deviceMtu after l' h) (positive : 0 < after.owed_len.val) :
      OwesReply mem after (effNow s now) :=
    TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem
      (effNow s now) kept.toRel positive (prepareTotal (effNow s now) kept)
  obtain ⟨actualSrc, actualDst, actualNet, actualBytes, actualSy, traffic, input, addrRead, netRead,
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
    TcpLayerTopHandshakeArriveDispatch.take_eq_take_general_of_phase1 now net bytes sy traffic decoded wireSeg rel
      (fun j rj hfj hsj => by
        rw [hfind] at hfj; obtain rfl := Option.some.inj (ok_inj hfj)
        obtain rfl := slot_row_eq hsj hslot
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
  have hpublic : ∀ r final, TcpEffect.takeGeneral mem s0 net bytes sy traffic (effNow s now) deviceMtu =
      ok (r, final) → Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, final) :=
    fun r final htg => TcpLayerTopCloseArriveUntaken.arrive_ready_of_take mem s final now proto dg haddr hnet hbytes hsy ceRead
        rel.clock_inv.device_mtu_eq (hroute.trans htg) hunicast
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
  have free := free.of_same_rows hrowsSame0 heq0.cookies heq0.cookieSentAt
  have hfind_s0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot) :=
    find_for_congr_ok mem hrowsSame0 net _ _ hfind
  have hslot_s0 : SlotSome mem s0 slot row := by
    obtain ⟨n, hn, hlt, hr⟩ := hslot
    exact ⟨n, hrowsSame0.1.trans hn, hlt, (hrowsSame0.2 slot).trans hr⟩
  -- The due deferred tick at R2.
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
  have guard := synRecv_unsent_deferred_retry_guard s0Rows s0NB hslot_s0 hsr maxIss wakeE expiry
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
  have result : TickRowOut mem laws config key cookieKey deviceMtu s0 (l ++ clockEvents) h slot row s0.clock closed
        after ∧
      TcpLayerTopRowsInvPlusPrepare.TickRowRecordsPlus laws config key cookieKey deviceMtu after cs (l ++ clockEvents) h
        slot (slotRecordId slot row) s0.clock ∧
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
  obtain ⟨current, hslot_after, outcome, _⟩ := synRecv_due_outcome_of_deferred_r2 (cookieKey := cookieKey) (deviceMtu := deviceMtu) installed
  obtain ⟨tickEvents, tickReturn, kept, atTick, _, cs', afterReads, afterPlus, afterNB, afterDue, _, timed⟩ :=
    keep
  rw [hs0_clk_eq] at atTick timed
  -- The ticked host.
  let events : List (CallsEv Msg) := clockEvents ++ tickEvents
  have hafter_clk : after.clock = effNow s now := hframe.clock.trans hs0_clk_eq
  have hPlus_after : TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ events) h := by
    simpa only [events, List.append_assoc] using
      (⟨kept.kept, kept.clock_inv, kept.host_queue,
        ⟨cs', afterReads, afterPlus, afterNB, afterDue⟩, kept.only_logged, kept.opened⟩ :
        TcpTopInvPlus mem laws config key cookieKey deviceMtu after ((l ++ clockEvents) ++ tickEvents) h)
  have hRel_after : TcpTopRel mem laws config key cookieKey deviceMtu after (l ++ events) h := hPlus_after.toRel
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
    simpa only [events, List.append_assoc] using timed (onTimeClock hrec)
  have hRows_after : RowsInv mem laws config key cookieKey deviceMtu after cs' (l ++ events) := by
    simpa only [events, List.append_assoc] using afterPlus.1
  have hNB_after : NotBeforeInv deviceMtu mem laws after cs' (l ++ events) := by
    simpa only [events, List.append_assoc] using afterNB
  have hofferRead : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead deviceMtu laws :=
    fun _ _ _ _ hm => hm.settings_reads.1
  have hcontrol (notReset : ((sg.flags &&& arrive.RST) != 0#u8) = false) :
      MayOweReset (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (tcpCookieTags cookieKey) l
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
    rw [TcpLayerHas.has_eq] at test
    rw [← hsg_fl]
    exact (ok_inj test).symm
  cases outcome with
  | closed current hcl =>
    have hstep0 : stepped s0 (effNow s now) = s0 :=
      TcpLayerStepClock.stepped_of_le s0 _ (by rw [hs0_clk_eq]; exact TcpLayerStepClock.callTime_le _)
    have heff0 : effNow s0 (effNow s now) = effNow s now :=
      (TcpLayerStepClock.effNow_of_le s0 _ (by rw [hs0_clk_eq]; exact TcpLayerStepClock.callTime_le _)).trans hs0_clk_eq
    have priorSlot {j old} (other : j ≠ slot) (present : SlotSome mem s j old) : SlotSome mem after j old := by
      obtain ⟨n, counted, inside, read⟩ := present
      exact (hframe.slotSome_iff_of_ne other).mpr
        ⟨n, hrowsSame0.1.trans counted, inside, (hrowsSame0.2 j).trans read⟩
    refine TcpLayerTopArriveOver.ArriveOblOver.mono
      (fun _ _ _ related => ⟨related.1, related.2.after_closed_tick hslot_after hcl (fun _ _ => priorSlot)⟩)
      (TcpLayerTopRowsInvPlusArriveOpenData.finish_open_after_closing_tick_plus
      (v6ev := TcpEffect.arrival_of_v6Device v6ev haddr hnet) (free := by rw [heff0]; exact free)
      (start := s0) (startNow := effNow s now) (L0 := l ++ clockEvents)
      rel prepare hofferRead hfour_s hunicast_b ⟨hs0_owed, hs0_owed_len⟩ s0Rel
      (by rw [heff0]; exact heff_clk)
      ⟨proto, dg, src, dst, decoded, rfl, haddr, hnet, hbytes, hdec, hsy, hign, hfind_s0, hslot_s0,
        ceRead⟩
      ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, haddr, hnet, hbytes, hdec, hsy, hign,
        hfind_s0, hslot_s0, rfl⟩
      (fun r final run => ⟨final, hpublic r final run, ⟨by cases final; rfl, rfl, fun _ => rfl⟩⟩)
      (by rw [hstep0, heff0]; exact hs0_clk)
      (by rw [hstep0, heff0]; exact htick)
      (by rw [hstep0]; exact hframe)
      hslot_after hcl hPlus_after (by rw [heff0]; exact hAt) (by rw [heff0]; exact hOT) ?_)
    intro proto' dg' src' dst' decoded' seg' input' addr' net' data' dec' segOf' _ noRst
    injection input' with hu; injection hu with hp hd; subst proto'; subst dg'
    rw [haddr] at addr'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj addr')
    rw [hdec] at dec'; obtain rfl := core.result.Result.Ok.inj (ok_inj dec')
    rw [hsg] at segOf'; obtain rfl := ok_inj segOf'
    exact hcontrol noRst
  | listen _ hlis _ _ hport hbound hpassive _ =>
    obtain ⟨tag, member, event⟩ := tickReturn _ hslot_after hlis
    have returned : TcpLayerTopJoin.ReturnedToListen (slotRecordId slot row) events :=
      (show TcpLayerTopJoin.ReturnedToListen (slotRecordId slot row) tickEvents from
        ⟨tag, member, event.symm ▸ TcpLayerTopJoin.ReturnsToListenEv.timeout _⟩).of_right
    refine TcpLayerTopArriveOver.ArriveOblOver.mono (fun _ _ _ related => ?_)
      (TcpLayerTopRowsInvPlusArriveListenTick.listen_tick_plus (v6ev := v6ev) prepare haddr hnet hbytes hdec hsg
        hsy ceRead hign hign_sg hunicast hcontrol hs0_clk_eq
        (hframe.owed_len.trans hs0_owed_len) hfind_s0 htick
        (TcpLayerTopHandshakeSynRecvDue.listenerTakes_after_return_listen steppedReads s0Rows hframe
          hslot_s0 hsr hpassive hslot_after hlis hport hbound hfind_s0)
        hslot_after hlis hafter_clk heff_clk hPlus_after hAt hOT hpublic)
    obtain ⟨inv, _, _, _, _, _, keepsReturn, otherSlots⟩ := related
    exact ⟨inv, (TcpLayerTopJoin.ClearsWaits.of_slot_return hslot
      (fun j other => (otherSlots j other).trans ((hframe.other j other).trans (hrowsSame0.2 j)))
      (keepsReturn _ returned)).toRetiresWaits⟩
  | synRecv _ hsr1 _ _ _ _ _ =>
    exfalso
    cases installed with
    | listen sel st _ _ _ _ _ _ =>
      obtain rfl := slot_row_eq sel hslot_after
      rw [hsr1] at st; cases st

end TcpLayerTopRowsInvPlusArriveSynRecvUnsentR2
