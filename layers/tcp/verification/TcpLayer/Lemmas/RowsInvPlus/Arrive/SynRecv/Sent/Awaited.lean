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
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Data.Arrive.Prep.TargetsRowDispatchTcb
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Base.TakesArriveOfTakeWithCe
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Other.Untaken
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Rst
import TcpLayer.Lemmas.Handshake.SynRecv.Awaited
import TcpLayer.Lemmas.Handshake.SynRecv.Awaited.Agree
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.ClassifySynReceived
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Env
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.SendBounds
import TcpLayer.Lemmas.Handshake.SynRecv.Connected
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.Slot.HostReadsPassiveResetListen
import TcpLayer.Lemmas.Handshake.SynRecv.Env
import TcpLayer.Lemmas.Handshake.SynRecv.Front
import TcpLayer.Lemmas.Handshake.SynRecv.Front.Step
import TcpLayer.Lemmas.Handshake.SynRecv.KeepsAwaited.GeneralKeepsAwaited
import TcpLayer.Lemmas.Handshake.SynRecv.Total
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.Due.Backoff
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.NonProcExtraOfUnsentRun
import TcpLayer.Lemmas.RowsInvPlus.Folds.SynRecvArmUntakenPlus
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Progress.Wrap.PrepareOfRowOffersWhenEmpty
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

/-! # Carried SYN-RECEIVED arrival, SYN,ACK sent, no timer due, crossing SYN,ACK awaited

Route 15 of `TcpLayerTopRowsInvPlusArriveSynRecvJoin.synRecv_matched_plus`: the dispatch of
`TcpLayerTopRowsInvPlusArriveSynRecvSentQuiet.synRecv_sent_quiet_dispatch` on a row that awaits
the crossing SYN,ACK. The run either marked it (`CrossingTimestampOutcome`, then
`crossing_syn_ack`: `crossingTaken`) or left the marker (`outcome_unmarked`, then the
classifier's outcome: `outcomeTaken`), as in the awaited branch of
`TcpLayerTopRowsInvPlusArriveSynRecvDueBackoff.synRecv_due_backoff_route`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeSynRecvClassifyEnv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopHandshakeSynRecvClassifyRfc
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowsInvPlusArriveSynRecv (TakenArriveOblPlus)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusArriveSynRecvSentAwaited

variable {cookieKey : Option TcpCookieKey}

open TcpLayerArrive (ok_inj)

variable {M Bf Rn Rw Ow : Type}

/-- **The awaited sent dispatch over the carried relation** (see the module comment). -/
theorem synRecv_sent_awaited_dispatch {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (H : TcpTopInvPlus mem laws config key cookieKey s l h)
    (cs : Nat → List (Inc Msg))
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRowsPlus : TcpLayerTopRowsInvPlus.RowsInvPlus mem laws config key cookieKey s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    -- `synRecv_front`'s premises.
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hsyns : syns_of dg = ok syns)
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hwake : ¬ (row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR))
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hsource_eq : segIn.facts.sourceUnspecified = unspecifiedSource (tcpToAddr srcA))
    (hnot_broadcast : segIn.facts.broadcastDestination = false)
    (hbcast_eq : segIn.facts.broadcastDestination =
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup))
    (hsrcv_eq : segIn.facts.sourceValid =
      (!dg.source_directed_broadcast &&
        !dg.source_anycast &&
        !(netSwap (netOf net)).remoteGroup))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)))
    -- The datagram and the layer's reading of it.
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (srcA, dstA))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hce : ce_of net dg = ok ce)
    (hce_eq : segIn.facts.ce = ce)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hret : segIn.facts.returnRoute = none)
    (hprep : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (hsent : row.send.iss.val < row.send.max.val)
    (_sendMax : row.send.max.val ≤ row.send.iss.val + 1)
    (hawaited : row.incarnation.send_cold.crossing = .Awaited)
    (outcomeTaken : (TcpLayerTopRowsInvPlusArriveSynRecvDueBackoff.OutcomeTakenPlus cookieKey))
    (crossingTaken : (TcpLayerTopRowsInvPlusArriveSynRecvDueBackoff.CrossingTakenPlus cookieKey))
    [noCookie : NoCookieKey cookieKey] :
    ArriveOblPlus mem laws config key cookieKey s l h now (.Upward (.Transport proto dg)) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  have hRel := H.toRel
  have hRows := hRowsPlus.rows
  set seg := TcpLayerTopDataGeneralGoHost.takeSeg hdec with hseg_def
  have hspec := Classical.choose_spec (TcpLayerCalls.decode_received_rfc_with_options net bytes _ hdec)
  have hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg) := by
    have h1 := hspec.1
    revert h1
    cases net <;> exact id
  have hseg_hdr : seg.header =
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
  obtain ⟨eff, s0, s2, back2, sg, ends, F⟩ := TcpLayerTopHandshakeSynRecvFrontStep.synRecv_front now dg
    srcA dstA net bytes syns ce segIn decoded seg at_ row hRel hnet_of hdec hsyns hign hfind hslot hsr
    hwake hrec_raw hseg_hdr hbytes_eq hsource_eq hnot_broadcast hbcast_eq hsrcv_eq hnet_pair
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  -- The host answers `Done` with the take's state.
  have htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s') := by
    intro r s' ht
    refine TcpLayerTopCloseArriveUntaken.takes_arrive_of_take_with_ce (r := r) mem s s' now proto dg haddr
      hnet_of hbytes hsyns hce ?_ (hbcast_eq.symm.trans hnot_broadcast)
    rw [TcpLayerTopHandshakeSynRecvArmRst.take_with_ce_spec]; exact ht
  -- The record's last log.
  obtain ⟨inc, hgl, hm, -⟩ := TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc hRows hslot hft
  obtain ⟨init, hcs_nm⟩ := List.getLast?_eq_some_iff.mp hgl
  -- The row's reset check, read when the ring is full.
  have hwf := (hRows.slot_wf at_ row hslot).connected hft
  have huna : row.send.una.val < 2 ^ 62 := by
    have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
    have hmax_lt := hwf.max_lt_limit
    have : row.send.una.val ≤ row.send.max.val := Nat.le_trans hwf.una_le_next hwf.next_le_max
    omega
  obtain ⟨wr, hwr_ok⟩ : ∃ wr, Tcp.row_would_owe_reset mem s2 at_ sg = ok wr := by
    obtain ⟨b, hb, _⟩ :=
      TcpLayerTopHandshakeSynRecvArmOtherUntaken.synRecv_row_would_owe_reset_spec
        mem s2 at_ { row with now := eff } sg F.at2 hsr huna
    exact ⟨b, hb⟩
  have hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr := fun _ => hwr_ok
  by_cases hU : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true
  · obtain ⟨hfull, rfl⟩ := hU
    exact TcpLayerTopRowsInvPlusFolds.synRecv_arm_untaken_plus F H hslot hsr hprep hfull
      hwr_ok hrec_raw hseg_hdr hbytes_eq hbelow_eq htake_arr
  · -- The row takes the segment: its run, read by the classifier.
    have heff := F.eff_eq
    have hn : row.now.val ≤ eff.val := by
      rw [heff]; exact Nat.le_trans (hRel.clock_inv.row_now_le at_ row hslot) (Nat.le_max_right _ _)
    obtain ⟨rs, env⟩ := TcpLayerTopHandshakeSynRecvEnv.synRecvEnv_of_slot hRows hR hRel.no_wire_close hslot hsr hgl hm
      hsent (hm.crossing_offers hft) eff hn
    have hsr1 : ({ row with now := eff } : conn.Conn Bf Rn).state = .SynReceived := hsr
    have timedSlot := TcpLayerTopHandshakeSynRecvEndNextListenSlot.slotWf_now_bump
      (TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRows hslot) hn
    obtain ⟨reply, c', hopen⟩ :=
      TcpLayerTopHandshakeSynRecvTotal.arrive_open_with_syn_received_total_spec
        { row with now := eff } decoded sg bytes ce (TcpEffect.rowSynOffer row sg) hsr1 timedSlot F.text_fit F.text_limit
    obtain ⟨hseq, hack, hflags, hwin, hurg, _, htext, hstamp⟩ := F.sg_fields
    have hrep := (TcpLayerTopDataGeneralGoHost.takeSeg_spec hdec).2
    have hseg := TcpLayerTopHandshakeSynRecvFrontStep.segRel_of_front_fields decoded sg bytes seg
      (netOf net) hrec_raw hseg_hdr hrep
      hseq hack hflags hwin hurg htext hstamp F.text_limit
    have hrecvR : Received (netSwap (netOf net)) segIn.bytes
        (.accept (arrOf srcA dstA segIn seg).arrival.segment) := by
      rw [hbytes_eq]; exact received_swap _ _ _ hrec_raw
    have hdisc : (discardsSyn (arrOf srcA dstA segIn seg).arrival ||
        ((arrOf srcA dstA segIn seg).arrival.segment.header.flags.syn &&
          (netSwap (netOf net)).localGroup)) = false := by
      rw [F.disc, Bool.false_or]
      have localUnicast := (Bool.or_eq_false_iff.mp (hbcast_eq.symm.trans hnot_broadcast)).2
      rw [localUnicast, Bool.and_false]
    have hack_hdr : seg.header.ack = UInt32.ofNat decoded.fields.acknowledgment.val := by
      rw [hseg_hdr]
    obtain ⟨sack, sackLen, ce', run, hce', hceOn⟩ :=
      TcpLayerTopHandshakeSynRecvAwaited.arrive_open_with_awaited_run
        (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
        (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst)
        (eR := mem.coreconvertAsRefSelf_RunsSliceRunInst)
        (eM := mem.coreconvertAsMutSelf_RunsSliceRunInst)
        { row with now := eff } decoded sg bytes ce (TcpEffect.rowSynOffer row sg) hsr1 hawaited
    have splitRun := hopen
    rw [run] at splitRun
    obtain ⟨c1, general, final⟩ := TcpLayerTopHandshakeSynRecvAwaited.awaited_split splitRun
    have mark : ∀ x : Rx, x.arrival = (arrOf srcA dstA segIn seg).arrival →
        x.d.verdict = rxVerd { row with now := eff } (arrOf srcA dstA segIn seg).arrival.segment →
        x.d.action = .replyAck → c1.ack_owed = true → crossingSynAck inc.proto x = true →
        ({ row with now := eff } : conn.Conn Bf Rn).send_cold.crossing = .Awaited ∧
        seq.wire row.recv.irs = ok sg.seq ∧
        (∃ ack, seq.lift_seq row.send.iss sg.ack = ok ack ∧
          row.send.iss < ack ∧ ack ≤ row.send.max) := by
      intro x hx _ _ _ cross
      have reads := hRowsPlus.reads hslot hgl
      have active := (reads.awaited_open hsr1 hawaited).1.1
      have hxseg : SegRel sg x.seg := by
        show SegRel sg x.arrival.segment
        rw [hx]; exact hseg
      obtain ⟨peer, own⟩ :=
        reads.awaited_syns hsr1 active hawaited
      have unaIss := congrArg UScalar.val env.una_iss
      have issUna := env.send_iss_una
      have unaNext := env.send_una_nxt
      have nextMax := env.send_nxt_max
      have span := env.send_span
      obtain ⟨irs, covering⟩ :=
        TcpLayerTopHandshakeSynRecvAwaitedAgree.native_tests_of_crossingSynAck
          { row with now := eff } inc.proto sg x hxseg cross (by omega)
          env.send_max_lim (by omega) peer own
      exact ⟨hawaited, irs, covering⟩
    rcases TcpLayerTopHandshakeSynRecvClassify.classify_synReceived config.receive_bytes key
        (netSwap (netOf net)) (bufLaw laws) (runsLaw laws) env eff.val segIn.bytes
        (arrOf srcA dstA segIn seg).arrival hseg rfl hrecvR hdisc hsent
        mark general
        (by have := TcpLayerStepClock.callTime_lt_far now; have := hRel.clock_inv.clock_lt_far; show eff.val < seq.FAR.val; rw [F.eff_eq]; omega) with ⟨classified, notCross⟩ | crossing
    · have unmarked : c1.incarnation.send_cold.crossing ≠ .Arrived :=
        TcpLayerTopHandshakeSynRecvAwaited.outcome_unmarked
          (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
          (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst)
          (eR := mem.coreconvertAsRefSelf_RunsSliceRunInst)
          (eM := mem.coreconvertAsMutSelf_RunsSliceRunInst)
          (rb := config.receive_bytes) (key := key) (net := netSwap (netOf net))
          (c := { row with now := eff }) (c1 := c1)
          (a := inc.agreed) (p := inc.proto) (rs := rs) (t := eff.val)
          (bts := segIn.bytes) (arv := (arrOf srcA dstA segIn seg).arrival)
          (sg := sg) (bytes := bytes) (sack := sack) (sack_len := sackLen)
          (ce := ce') (reply := reply) hseg hsr1 hawaited
          TcpLayerTopHandshakeSynRecvKeepsAwaited.generalKeepsAwaited general classified
      have rowEq := TcpLayerTopHandshakeSynRecvAwaited.unmarked_final final unmarked
      rw [rowEq] at hopen
      exact (outcomeTaken F H hR hRowsPlus hNB
        hDue hslot hsr1 hcs_nm hm haddr hnet_of hbytes hsyns hce hce_eq (hbcast_eq.symm.trans hnot_broadcast)
        hack_hdr hloc_eq hret hbelow_eq hnet_pair htake_arr
        wr hrw hU env hseg hopen hce' hceOn general classified hsent notCross hdisc).toArriveOblPlus
    · exact (crossingTaken
        F H hR hRowsPlus hNB hDue hslot hsr1
        hcs_nm hm (hRowsPlus.reads hslot hgl)
        haddr hnet_of hbytes hsyns hce hce_eq (hbcast_eq.symm.trans hnot_broadcast) hack_hdr hloc_eq
        hret hbelow_eq hnet_pair htake_arr wr hrw hU env hseg
        (TcpLayerTopDataGeneralGoHost.takeSeg_spec hdec).2
        hopen hce' general crossing final
        ⟨hm.settings_reads.2.1, hm.settings_reads.2.2.1,
          ((hRowsPlus.reads hslot hgl).challenge_sync hft).2
            config.receive_bytes key⟩).toArriveOblPlus

/-- **Route 15** (`synRecv_sent_crossing_carried`): the awaited sent row, no timer due. -/
theorem synRecv_sent_awaited_route {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key cookieKey s l h)
    (prepareTotal : ∀ {s' : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {h' : List LayerEv}
      (clock : U64), TcpTopInvPlus mem laws config key cookieKey s' l' h' →
      ∃ o s'', (tcpTakes mem).LayerInst.prepare s' clock = ok (o, s''))
    (outcomeTaken : (TcpLayerTopRowsInvPlusArriveSynRecvDueBackoff.OutcomeTakenPlus cookieKey))
    (crossingTaken : (TcpLayerTopRowsInvPlusArriveSynRecvDueBackoff.CrossingTakenPlus cookieKey))
    (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (unicast : (dg.directed_broadcast ||
      (match dg.link with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false)
    (syns : syns_of dg = ok sy)
    (ignore : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynReceived)
    (cond : row.send.iss.val < row.send.max.val ∧
      ¬ (row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR) ∧
      row.incarnation.send_cold.crossing = .Awaited)
    [noCookie : NoCookieKey cookieKey] :
    ArriveOblPlus mem laws config key cookieKey s l h now (.Upward (.Transport proto dg)) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  obtain ⟨sent, wake, awaited⟩ := cond
  have rel := H.toRel
  have hprep : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now :=
    fun pos => TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem
      now rel pos (prepareTotal now H)
  obtain ⟨actualSrc, actualDst, actualNet, actualBytes, actualSy, ce, input, addrRead, netRead,
    dataRead, synsRead, ceRead, inputBytes, inputLocal, broadcast, sourceValid, pairNet, below,
    _, _⟩ := TcpLayerTopHandshakeArriveBase.arrive_transport_setup mem proto dg h
  obtain ⟨srcEq, dstEq⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (addrRead.symm.trans addresses))
  subst actualSrc actualDst
  have netEq := Option.some.inj (TcpLayerArrive.ok_inj (netRead.symm.trans network))
  have bytesEq := TcpLayerArrive.ok_inj (dataRead.symm.trans datagram)
  have synEq := TcpLayerArrive.ok_inj (synsRead.symm.trans syns)
  subst actualNet actualBytes actualSy
  let metadata : CallsBelow Msg → Prop
    | .host (.segment source _ item) =>
        item.facts.returnRoute = none ∧
        item.facts.sourceUnspecified = unspecifiedSource source ∧
        item.facts.ce =
          (if dg.packet.val.length < 2 then false
           else if (dg.packet.val.getD 0 0#u8).val / 16 = 6 then
             ((((dg.packet.val.getD 0 0#u8).val % 16 * 16 + (dg.packet.val.getD 1 0#u8).val / 16) % 4) == 3)
           else
             (((dg.packet.val.getD 1 0#u8).val % 4) == 3))
    | _ => True
  have inputMetadata : metadata (.host (.segment (tcpToAddr src) (tcpToAddr dst) input)) := by
    rw [← below]
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨returnRoute, sourceMatch, ceInput⟩ := inputMetadata
  have ceSpec : ce_of net dg = ok
      (if dg.packet.val.length < 2 then false
       else if (dg.packet.val.getD 0 0#u8).val / 16 = 6 then
         ((((dg.packet.val.getD 0 0#u8).val % 16 * 16 + (dg.packet.val.getD 1 0#u8).val / 16) % 4) == 3)
       else
         (((dg.packet.val.getD 1 0#u8).val % 4) == 3)) :=
    TcpLayerTopDataArrivePrep.ce_of_spec net dg
      (TcpLayerTopHandshakeSynRecvConnected.ipVersion dg src dst net addresses network)
  have ceEq : input.facts.ce = ce := by
    rw [ceInput]
    exact TcpLayerArrive.ok_inj (ceSpec.symm.trans ceRead)
  have four : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨cs, hR, hRowsPlus, hNB, hDue⟩ := H.witness
  have sendMax : row.send.max.val ≤ row.send.iss.val + 1 := by
    obtain ⟨inc, last, _, _⟩ :=
      TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc hRowsPlus.rows selected four
    exact (hRowsPlus.reads selected last).synrecv_max state
  exact synRecv_sent_awaited_dispatch now proto dg src dst net bytes
    sy ce input decoded slot row H cs hR hRowsPlus hNB hDue
    network decode syns ignore find selected state wake inputBytes
    sourceMatch (broadcast.trans unicast) broadcast sourceValid pairNet addresses datagram ceRead
    ceEq below inputLocal returnRoute hprep sent sendMax awaited outcomeTaken crossingTaken


#print axioms synRecv_sent_awaited_route

end TcpLayerTopRowsInvPlusArriveSynRecvSentAwaited
