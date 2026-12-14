import TcpLayer.Lemmas.Handshake.Arrive.Base.CeRouteQuiet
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
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Common.TimeWaitSendClean
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Data.Arrive.Prep.TargetsRowDispatchTcb
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Base.TakesArriveOfTakeWithCe
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.RowSpecs.CallSetRefused
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Other.Untaken
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Rst
import TcpLayer.Lemmas.Handshake.SynRecv.Connected
import TcpLayer.Lemmas.Handshake.SynRecv.Due.ArriveSynRecvDueSentCs
import TcpLayer.Lemmas.Handshake.SynRecv.Due.RowsInvOfRowsEquiv
import TcpLayer.Lemmas.Handshake.SynRecv.Due.SynRecvProcArmTaken
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.Observers.SynRecvEstablishedFalse
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.Unsent.Due
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.Slot.HostReadsPassiveResetListen
import TcpLayer.Lemmas.Handshake.SynRecv.Front
import TcpLayer.Lemmas.Handshake.SynRecv.Front.Step
import TcpLayer.Lemmas.Handshake.SynRecv.Open
import TcpLayer.Lemmas.Handshake.SynRecv.Total
import TcpLayer.Lemmas.Handshake.SynRecv.Unsent.Classify
import TcpLayer.Lemmas.Handshake.SynRecv.Unsent.Env
import TcpLayer.Lemmas.Handshake.SynRecv.Unsent.Route.UnsentDispatch
import TcpLayer.Lemmas.Handshake.SynSent.DuePlus.RowsInvPlusOfRowsEquiv
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Progress.Wrap.PrepareOfRowOffersWhenEmpty
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Lemmas.Timers.Reset.PopOwedRelCore
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.Rel.Calm
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Timers.Progress.Wrap.HeldBackOfOwedPos

/-! # TcpLayerTopHandshakeSynRecvDuePlus: the unsent quiet route and calm arrival -/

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
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvDuePlus

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- A quiet arrival carries a taken receipt or evidence of a full reset queue. -/
private theorem synRecv_unsent_quiet_selected
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepare : 0 < s.owed_len.val → (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now)) :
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
      ¬ (row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR)) →
    (TcpLayerTopCloseArriveCommon.TimeWaitTaken mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) ∨
      (0 < s.owed_len.val ∧
       (TcpProtoSpec.Flags.ofNat decoded.fields.flags.val).rst = false ∧
       (TcpProtoSpec.Flags.ofNat decoded.fields.flags.val).ack = true ∧
       ArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)))) := by
  intro proto dg src dst net bytes decoded sy slot row addresses network datagram decode unicast
    syns ignore find selected state ⟨unsent, wake⟩
  have hRel := H.toRel
  obtain ⟨cs, hR, hRowsPlus, hNB, hDue⟩ := H.witness
  have hRows := hRowsPlus.1
  have hft : HasFourTuple row.state := by rw [state]; trivial
  have hwf := (hRows.slot_wf slot row selected).connected hft
  have hmax : row.send.max = row.send.iss := by
    apply UScalar.eq_of_val_eq
    have h1 := hwf.iss_le_una; have h2 := hwf.una_le_next; have h3 := hwf.next_le_max; omega
  obtain ⟨hwnd, pending⟩ := synRecv_unsent_fresh_of_rowsInvPlus hRowsPlus selected state hmax
  obtain ⟨actualSrc, actualDst, actualNet, actualBytes, actualSy, ce, input, addrRead, netRead,
    dataRead, synsRead, ceRead, inputBytes, inputLocal, broadcast, sourceValid, pairNet, below,
    _, _⟩ := arrive_transport_setup mem proto dg h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (addresses.symm.trans addrRead))
  obtain rfl := Option.some.inj (ok_inj (network.symm.trans netRead))
  obtain rfl := ok_inj (datagram.symm.trans dataRead)
  obtain rfl := ok_inj (syns.symm.trans synsRead)
  let metadata : CallsBelow Msg → Prop
    | .host (.segment source _ item) =>
        item.facts.returnRoute = none ∧
        item.facts.sourceUnspecified = unspecifiedSource source ∧
        item.facts.ce =
          (decide (dg.traffic_class.val % 4 = 3))
    | _ => True
  have inputMetadata : metadata (.host (.segment (tcpToAddr src) (tcpToAddr dst) input)) := by
    rw [← below]; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨returnRoute, sourceMatch, ceInput⟩ := inputMetadata
  have ceEq : input.facts.ce = ce := by rw [ceInput]; exact ceRead
  set wireSeg := TcpLayerTopDataGeneralGoHost.takeSeg decode
  have hspec := Classical.choose_spec (TcpLayerCalls.decode_received_rfc_with_options net bytes _ decode)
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
  obtain ⟨eff, s0, s2, back2, sg, ends, F⟩ :=
    TcpLayerTopHandshakeSynRecvFrontStep.synRecv_front now dg src dst net bytes sy ce input
      decoded wireSeg slot row hRel network decode syns ignore find selected state wake hrec_raw
      hseg_hdr inputBytes sourceMatch (broadcast.trans unicast) broadcast sourceValid pairNet
  have htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes sy true now
       else Tcp.take mem s net bytes sy now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s') := by
    intro r s' ht
    refine TcpLayerArriveSynMtu.takes_arrive_of_ceRoute (r := r)
      (TcpLayerArriveSynMtu.ceRoute_of_quiet hRel
        ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, addresses, network, datagram, decode, syns,
          ignore, find, selected, rfl⟩ (by rw [state]; nofun) (by rw [state]; nofun) (by rw [state]; nofun) wake)
      addresses network datagram syns ceRead ?_ unicast
    rw [TcpLayerTopHandshakeSynRecvArmRst.take_with_ce_spec]; exact ht
  obtain ⟨inc, hgl, hm, -⟩ :=
    TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc hRows selected hft
  obtain ⟨init, hcs_nm⟩ := List.getLast?_eq_some_iff.mp hgl
  have huna : row.send.una.val < 2 ^ 62 := by
    have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
    have hmax_lt := hwf.max_lt_limit
    have : row.send.una.val ≤ row.send.max.val := Nat.le_trans hwf.una_le_next hwf.next_le_max
    omega
  obtain ⟨wr, hwr_ok, resetFlags⟩ :=
    TcpLayerTopHandshakeSynRecvArmOtherUntaken.synRecv_row_would_owe_reset_spec
      mem s2 slot { row with now := eff } sg F.at2 state huna
  have hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 slot sg = ok wr := fun _ => hwr_ok
  by_cases hU : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true
  · obtain ⟨hfull, rfl⟩ := hU
    have positive : 0 < s.owed_len.val := by
      have len := congrArg UScalar.val hfull
      rw [Slice.len_val, F.owed_len, F.owed] at len
      rw [len]
      exact hRel.clock_inv.owed_cap_pos
    obtain ⟨notReset, ack⟩ := resetFlags rfl
    refine Or.inr ⟨positive, ?_, ?_, ?_⟩
    · rw [← F.sg_fields.2.2.1]; exact notReset
    · rw [← F.sg_fields.2.2.1]; exact ack
    · exact TcpLayerTopHandshakeSynRecvArmOtherUntaken.synRecv_arm_untaken F hRel selected state
        prepare hfull hwr_ok hrec_raw hseg_hdr inputBytes below htake_arr
  · have hn : row.now.val ≤ eff.val := by
      rw [F.eff_eq]
      exact Nat.le_trans (hRel.clock_inv.row_now_le slot row selected) (Nat.le_max_right _ _)
    obtain ⟨rs, uenv⟩ := TcpLayerTopHandshakeSynRecvUnsentEnv.unsentEnv_of_slot hRows hR hRel.no_wire_close
      selected state hgl hm unsent hwnd eff
    have timedSlot := TcpLayerTopHandshakeSynRecvEndNextListenSlot.slotWf_now_bump
      (TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRows selected) hn
    obtain ⟨reply, c', hopen⟩ :=
      TcpLayerTopHandshakeSynRecvTotal.arrive_open_with_syn_received_total_spec
        { row with now := eff } decoded sg bytes ce (TcpEffect.rowSynOffer row sg) state timedSlot F.text_fit F.text_limit
    obtain ⟨sack, sackLen, ce', hgen_eq, _⟩ :=
      TcpLayerTopHandshakeSynRecvOpen.arrive_open_with_synReceived_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row with now := eff } decoded sg bytes ce (TcpEffect.rowSynOffer row sg) state pending
    have hgen : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } sg bytes sack sackLen ce' =
          ok (reply, c') := by rw [← hgen_eq]; exact hopen
    obtain ⟨hseq, hack, hflags, hwin, hurg, _, htext, hstamp⟩ := F.sg_fields
    have hseg := TcpLayerTopHandshakeSynRecvFrontStep.segRel_of_front_fields decoded sg bytes wireSeg
      (netOf net) hrec_raw hseg_hdr (TcpLayerTopDataGeneralGoHost.takeSeg_spec decode).2
      hseq hack hflags hwin hurg htext hstamp F.text_limit
    have hrecvR : Received (netSwap (netOf net)) input.bytes
        (.accept (arrOf src dst input wireSeg).arrival.segment) := by
      rw [inputBytes]; exact received_swap _ _ _ hrec_raw
    have hdisc : (discardsSyn (arrOf src dst input wireSeg).arrival ||
        ((arrOf src dst input wireSeg).arrival.segment.header.flags.syn &&
          (netSwap (netOf net)).localGroup)) = false := by
      rw [F.disc, Bool.false_or]
      have localUnicast := (Bool.or_eq_false_iff.mp unicast).2
      rw [localUnicast, Bool.and_false]
    have hO := TcpLayerTopHandshakeSynRecvUnsentClassify.classify_unsent config.receive_bytes key
      (netSwap (netOf net)) uenv eff.val input.bytes (arrOf src dst input wireSeg).arrival
      hseg rfl hrecvR hdisc hgen
      (by have := TcpLayerStepClock.callTime_lt_far now; have := hRel.clock_inv.clock_lt_far; show eff.val < seq.FAR.val; rw [F.eff_eq]; omega)
    exact TcpLayerTopHandshakeSynRecvUnsentRoute.unsent_of_outcome_selected F hRel hR hRows hNB hDue
      selected state (congrArg UScalar.val hmax).le hcs_nm hm addresses network datagram syns ceRead unicast
      (by rw [hseg_hdr]) inputLocal returnRoute below pairNet htake_arr wr hrw hU uenv
      prepare hrec_raw inputBytes hseg hopen hO
      (synRecv_challenge_of_rowsInvPlus hRowsPlus selected state hgl hm)

/-- The arrival route for an unsent SYN-RECEIVED row with no due wake. -/
theorem synRecv_unsent_quiet_route_plus
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepare : 0 < s.owed_len.val → (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now)) :
    SynRecvRoute mem laws config key cookieKey deviceMtu s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val ∧
        ¬ (row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR)) := by
  intro proto dg src dst net bytes decoded sy slot row addresses network datagram decode unicast
    syns ignore find selected state quiet v6ev
  exact (synRecv_unsent_quiet_selected H prepare proto dg src dst net bytes decoded sy slot row
    addresses network datagram decode unicast syns ignore find selected state quiet).elim
    TcpLayerTopCloseArriveCommon.TimeWaitTaken.toArriveObl (fun offered => offered.2.2.2)

/-- **Unsent `SYN-RECEIVED` route over `TcpTopInvPlus`:** upgrades
`TcpLayerTopHandshakeSynRecvUnsentRoute.unsent_route` to `TcpTopInvPlus`,
discharging BOTH `hfresh` (`RowReads.unsent_wnd` + `RowReads.unsent_crossing`)
and `hchallenge` (`RowReads.challenge_sync`) unconditionally from `TcpTopInvPlus`. -/
theorem synRecv_unsent_route_plus
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepare : 0 < s.owed_len.val → (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now))
    (due : SynRecvRoute mem laws config key cookieKey deviceMtu s l h now
      (fun row => row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR)) :
    SynRecvRoute mem laws config key cookieKey deviceMtu s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val) := by
  intro proto dg src dst net bytes decoded sy slot row addresses network datagram decode unicast
    syns ignore find selected state unsent v6ev
  by_cases wake : row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR
  · exact due proto dg src dst net bytes decoded sy slot row addresses network datagram decode
      unicast syns ignore find selected state wake v6ev
  · exact synRecv_unsent_quiet_route_plus H prepare proto dg src dst net bytes decoded sy
      slot row addresses network datagram decode unicast syns ignore find selected state ⟨unsent, wake⟩ v6ev

/-- An unsent SYN-RECEIVED row remains selected after an event-free timer tick. -/
theorem arrive_synRecv_unsent_quiet_tick_plus
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepare : 0 < s.owed_len.val → (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now))
    (prepareTotal : ∀ {s' : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {h' : List LayerEv}
      (clock : U64), TcpTopInvPlus mem laws config key cookieKey deviceMtu s' l' h' →
      ∃ o s'', (tcpTakes mem).LayerInst.prepare s' clock = ok (o, s''))
    (condition : conn.Conn Bf Rn → Prop)
    (quietTick : ∀ {s0 after : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)}
      {cs : Nat → List (Inc Msg)} {slot : Usize} {row : conn.Conn Bf Rn} {closed : Bool},
      TcpTopRel mem laws config key cookieKey deviceMtu s0 l0 h →
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l0) cs (tcpCookieTags cookieKey) →
      RowsInvPlus mem laws config key cookieKey deviceMtu s0 cs l0 →
      NotBeforeInv deviceMtu mem laws s0 cs l0 → DueInv deviceMtu mem laws s0 cs l0 →
      s0.clock = effNow s now → SlotSome mem s0 slot row → row.state = .SynReceived →
      row.send.max = row.send.iss →
      (row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake < seq.FAR) →
      Tcp.tick_row_for_take mem s0 slot (effNow s now) = ok (closed, after) →
      condition row →
      TickRowOut mem laws config key cookieKey deviceMtu s0 l0 h slot row (effNow s now) closed after ∧
      ∃ events, TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l0 ++ events) h ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At (effNow s now).val events ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l0 events (effNow s now).val (effNow s now).val ∧
      closed = false ∧ after.clock = effNow s now ∧
      ∃ current, SlotSome mem after slot current ∧
        current.state = .SynReceived ∧ current.now = effNow s now ∧
        current.send = row.send ∧ current.ends = row.ends ∧
        ¬ (current.timers.wake.val ≤ (effNow s now).val ∧ current.timers.wake < seq.FAR) ∧
        current.incarnation.tw_at_far = false) :
    SynRecvRoute mem laws config key cookieKey deviceMtu s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val ∧
        (row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR) ∧
        condition row) := by
  intro proto dg src dst net bytes decoded sy slot row haddr hnet hbytes hdec hunicast
    hsy hign hfind hslot hsr ⟨unsent, hwake, conditionRow⟩ v6ev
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
  have four : HasFourTuple row.state := by rw [hsr]; trivial
  have maxIss : row.send.max = row.send.iss := by
    apply UScalar.eq_of_val_eq
    have wf := (s0Rows.slot_wf slot row hslot_s0).connected four
    have hi := wf.iss_le_una
    have hu := wf.una_le_next
    have hn := wf.next_le_max
    omega
  have wake : row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake < seq.FAR := by
    rw [heff_val]
    exact hwake
  have inv := TcpLayerTopTimersTickSlot.slotInv_of_invs s0Rel.clock_inv s0Rel.host_queue
    s0Rows s0NB s0Due hslot_s0
  obtain ⟨_, _, closed, after, _, _, tick, _⟩ :=
    TcpLayerTopTimersTickRelCalm.tick_row_for_take_due_exists s0 (effNow s now) inv hslot_s0
      (Or.inl ⟨wake.1, wake.2⟩)
  obtain ⟨out, events, afterInv, atTick, onTimeTick, rfl, clockAfter, current,
    selected, state, rowClock, send, ends, quiet, noFar⟩ :=
    quietTick s0Rel steppedReads s0RowsPlus s0NB s0Due hs0_clk_eq hslot_s0 hsr maxIss wake tick
      conditionRow
  obtain ⟨_, _, afterRows, _, _⟩ := afterInv.witness
  have findAfter := find_for_after_same_ends afterRows.1 hslot_s0 four selected
    (show HasFourTuple current.state from by rw [state]; trivial) ends hfind_s0
  have prepareAfter : 0 < after.owed_len.val → (OwesPrepare (tcpTakes mem) after (effNow s now) ∨ HeldBack (tcpTakes mem) after (effNow s now)) :=
    fun positive => TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem
      (effNow s now) afterInv.toRel positive (prepareTotal (effNow s now) afterInv)
  have quietArrival := synRecv_unsent_quiet_selected afterInv prepareAfter
    proto dg src dst net bytes decoded sy slot current haddr hnet hbytes hdec
    hunicast hsy hign findAfter selected state
    ⟨by rw [send]; exact unsent, by rw [clockAfter]; clock_max; exact quiet⟩
  have atAll : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At (effNow s now).val
      (clockEvents ++ events) := by
    intro event member time recorded
    rcases List.mem_append.mp member with earlier | later
    · exact (atClock event earlier time recorded).trans clockTimeS.symm
    · exact atTick event later time recorded
  have onTimeAll : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l
      (clockEvents ++ events) (effNow s now).val (effNow s now).val := by
    rw [← clockTimeS] at onTimeClock
    intro recoverable
    simpa only [List.append_assoc] using onTimeTick (onTimeClock recoverable)
  have afterRel : TcpTopRel mem laws config key cookieKey deviceMtu after (l ++ (clockEvents ++ events)) h := by
    simpa only [List.append_assoc] using afterInv.toRel
  rcases quietArrival with taken | ⟨positive, notReset, ack, offered⟩
  · exact arriveObl_of_open_tick_taken hs0_clk clockAfter heff_clk
      haddr hnet hunicast hbytes hdec hsg hsy ceRead hign_sg hrec_raw hseg_hdr
      hfind_s0 tick findAfter selected (by rw [state]; exact conn.State.noConfusion)
      (by rw [state]; exact conn.State.noConfusion) (fun due => quiet ⟨due.1, due.2⟩)
      (fun far => by rw [noFar] at far; cases far.2) rowClock afterRel atAll onTimeAll hpublic (by
        simpa only [List.append_assoc, TakenArriveObl, TcpLayerTopCloseArriveCommon.TimeWaitTaken] using taken)
  · obtain ⟨_, _, _, _, frame, _, _, _, _, _⟩ := id out
    have owed : 0 < s.owed_len.val := by
      rwa [frame.owed_len.trans hs0_owed_len] at positive
    have nativeAck : ((sg.flags &&& arrive.ACK) != 0#u8) = true := by
      apply ok_inj
      rw [← TcpLayerHas.has_eq, TcpLayerArrive.has_ack, hsg_fl, ack]
    have nativeNotReset : ((sg.flags &&& arrive.RST) != 0#u8) = false := by
      apply ok_inj
      rw [← TcpLayerHas.has_eq, TcpLayerArrive.has_rst, hsg_fl, notReset]
    have control := synRecv_controlOnly_of_sent_or_ack (proto := proto) rel hslot hsr
      haddr hnet hbytes hdec hsg hfind (Or.inr nativeAck) nativeNotReset
    exact arriveObl_of_open_tick_owed_pos owed prepare hs0_clk clockAfter heff_clk
      haddr hnet hunicast hbytes hdec hsg hsy ceRead hign_sg hrec_raw hseg_hdr
      hfind_s0 tick findAfter selected (by rw [state]; exact conn.State.noConfusion)
      (by rw [state]; exact conn.State.noConfusion) (fun due => quiet ⟨due.1, due.2⟩)
      (fun far => by rw [noFar] at far; cases far.2) rowClock afterRel atAll onTimeAll hpublic
      (fun _ => control) (by simpa only [List.append_assoc] using offered)

/-- A due calm tick on the selected unsent SYN-RECEIVED row followed by the arrival.
The existing reset queue provides prepare progress if the arrival is refused. -/
theorem arrive_synRecv_unsent_calm_plus
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepare : 0 < s.owed_len.val → (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now))
    (prepareTotal : ∀ {s' : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {h' : List LayerEv}
      (clock : U64), TcpTopInvPlus mem laws config key cookieKey deviceMtu s' l' h' →
      ∃ o s'', (tcpTakes mem).LayerInst.prepare s' clock = ok (o, s'')) :
    SynRecvRoute mem laws config key cookieKey deviceMtu s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val ∧
        (row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR) ∧
        ¬ (row.timers.retransmit.val ≤ max (callTime now) s.clock.val ∧
          row.timers.retransmit.val < seq.FAR.val)) := by
  have clock : (effNow s now).val = max (callTime now) s.clock.val :=
    TcpLayerStepClock.effNow_val s now
  refine arrive_synRecv_unsent_quiet_tick_plus H prepare prepareTotal _ ?_
  intro s0 after l0 cs slot row closed rel reads rows nb due clock0 selected state maxIss wake tick noRetry
  have noRto : ¬ (row.timers.retransmit.val ≤ (effNow s now).val ∧
      row.timers.retransmit.val < seq.FAR.val) := by rwa [clock]
  obtain ⟨out, events, _, afterInv, _, _, _, _, atTick, onTimeTick, calm, _⟩ :=
    synRecv_unsent_due_tick_plus rel reads rows nb due clock0 selected state maxIss wake tick
      (fun deferred _ => by
        rcases deferred with ⟨_, reached⟩ | ⟨_, _, _, reached⟩ <;> exact (noRto reached).elim)
  obtain ⟨closedFalse, _, stays⟩ := calm noRto
  exact ⟨out, events, afterInv, atTick, onTimeTick, closedFalse, stays⟩

#print axioms synRecv_unsent_quiet_route_plus

#print axioms synRecv_unsent_route_plus

end TcpLayerTopHandshakeSynRecvDuePlus
