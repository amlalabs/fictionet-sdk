import RfcFormTcpCalls.PathAndReceive
import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Close.Arrive.LastAck.RowEnd
import TcpLayer.Lemmas.Close.Spec.ResetRecord
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Common.TimeWaitSendClean
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.TimeWait.RmiTwStay
import TcpLayer.Lemmas.Close.Arrive.TimeWait.SlotWfTwStay
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Facts
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rel.SendBufWf
import TcpLayer.Lemmas.Close.Arrive.Tw.Rfc.AckFin
import TcpLayer.Lemmas.Close.Arrive.Tw.Rfc.Endpoint.Core.EndpointSnocTwCore
import TcpLayer.Lemmas.Close.Arrive.Tw.Rfc.Endpoint.Reset
import TcpLayer.Lemmas.Close.Arrive.Tw.Rfc.Endpoint.Stay
import TcpLayer.Lemmas.Close.Arrive.Tw.Rfc.State
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Close.Frame
import TcpLayer.Lemmas.Close.Helpers.SlotWfOtherSlot
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Close.Log
import TcpLayer.Lemmas.Close.ReceiveState
import TcpLayer.Lemmas.Close.Reopen.HostReadsEntriesEndsMatchPair
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Data.Rfc.HostRx.HostReadsSnocConnReceived
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Timers.Tick.Reads.QuietTags
import TcpLayer.Lemmas.Timers.Tick.LogParts
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Handshake.Arrive.Base.TakesArriveOfTakeWithCe
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.EndpointFinish.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Recoverable.OnTime.OnTimeOfRelSameHost
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Recoverable.Step
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.TwRecords.EstablishedOfTimeWaitRow
import TcpLayer.Lemmas.RowsInvPlus.TwRecords.SavedEstTwReopen
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.Frame.Rows.Parts
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Conn.TimersNone
import TcpLayer.Inv.TopInv.RowClauses.Frame
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseLog TcpLayerTopCloseFrame
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveRfc TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveReopenRfc TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseHelpers TcpLayerTopCloseReopen
open TcpLayerTopCloseArriveTwRfc TcpLayerTopCloseArriveTwSpec
open TcpLayerTopCloseArriveTwClassify
open TcpLayerTopDataRfc (getElem?_snoc_lt take_snoc_of_le lt_length_of_getElem?_snoc_ne)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTimeWait

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! # An exact RST closes the TIME-WAIT row (`finish_tw_reset`)

The arrival is logged as the `.received` entry and the abort report of the row's
record; the slot is left `CLOSED`. -/

variable {M Bf Rn Rw Ow : Type}

/-- The ISN reading of an endpoint trace. -/
private theorem isn_of_trace {Secret Message : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} {tolPpm : Nat} {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)}
    {reopened : Bool} {offers : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened offers handedOff cookie) :
    IsnClockDrivenOkWith handedOff cookie net (cfgOf secret) a tr reopened := by
  rcases trace with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, isn, _⟩
  exact isn

theorem finish_tw_reset
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize)
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl)
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {i : Usize} {row c' : conn.Conn Bf Rn} {rows_final : Rw}
    {cs : Nat → List (Inc Msg)} {pre : List (Inc Msg)} {inc : Inc Msg}
    {segSpec : TcpProtoSpec.Segment} {x : Rx} {rs : ReceiveState} {now1 : U64}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hNb : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hact : ActiveRowInc deviceMtu mem laws s cs l i row inc)
    (hcs_eq : cs (slotRecordId i row) = pre ++ [inc])
    (htw : row.state = conn.State.TimeWait)
    (huna_max : row.send.una = row.send.max)
    (hiss_lt : row.send.iss.val < row.send.max.val)
    (hclk_le : s.clock.val ≤ now1.val)
    (hnow1_clk : now1.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hb_eq : b = .Upward (.Transport proto dg))
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hrem_a : toAddr src = inc.pair.remoteSocket.address)
    (hloc_a : toAddr dst = inc.pair.localSocket.address)
    (hloc_port : segSpec.header.dstPort = inc.pair.localSocket.port)
    (hrem_port : segSpec.header.srcPort = inc.pair.remoteSocket.port)
    (hnet_pair : network inc.pair = some (netSwap (TcpSegmentRfc.netOf net)))
    (harr : (tcpTakes mem).arrive s now b = ok (.Done, { s with clock := now1, rows := rows_final, reports_owed := true }))
    (hcnt_f : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows_final =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hget_fi : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final i = ok (some c'))
    (hget_fne : ∀ j, j ≠ i → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hxt : x.t = now1.val) (hxb : x.bytes = tcpOcts bytes.val) (hxarr : x.arrival = dgArrival dg net segSpec)
    (hact_rst : x.d.action = .reset)
    (hrecv_ok : RecvOk (netSwap (TcpSegmentRfc.netOf net)) (tcpLocalConfigOf config.receive_bytes deviceMtu key)
      inc.agreed inc.proto x)
    (offer : x.d.timestampOffer = tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened)
    (challenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) tcpEndpointConfig
      inc.agreed (entries inc.log) x)
    (hag_ok : AgreedOk (netSwap (TcpSegmentRfc.netOf net)).version
      (tcpLocalConfigOf config.receive_bytes deviceMtu key).rcvShiftWanted (inc.proto ++ [.received x]) inc.agreed)
    (hrs : receiveState inc.agreed inc.proto = some rs) (hdone : rs.finDone = true)
    (hrst : TwResetRel row c' now1)
    (hports : ∀ y ∈ inc.proto.filterMap (fun e => match e with
      | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
      | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
      | _ => none), y = (x.seg.header.dstPort, x.seg.header.srcPort))
    (htw_lt : x.t < twAnchor inc.agreed inc.proto + 2 * mslMs)
    (hnd : Lookup.discardsIngress x.arrival = false) :
    TimeWaitTakenRecords mem laws config key cookieKey deviceMtu s cs l h now b := by
  let s' : Tcp M Bf Rn Rw Ow := { s with clock := now1, rows := rows_final, reports_owed := true }
  let net' := netSwap (TcpSegmentRfc.netOf net)
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [] }
  let nmId : Nat := slotRecordId i row
  let e1 : Ev Msg := .entry (.received x m)
  let e2 : Ev Msg := .entry (.report now1.val .aborted)
  let x1 : Tagged Msg := { pair := some inc.pair, opens := none, ev := e1 }
  let x2 : Tagged Msg := { pair := none, opens := none, ev := e2 }
  let es : List (CallsEv Msg) := [.host (.conn nmId x1), .queueReport nmId now1.val .aborted]
  let l' : List (CallsEv Msg) := l ++ es
  let inc1 : Inc Msg := TcpLayerTopRecoverable.extendLast inc e1
  let inc2 : Inc Msg := TcpLayerTopRecoverable.extendLast inc1 e2
  let cs1 : Nat → List (Inc Msg) := TcpLayerTopRecoverable.csSnoc cs nmId pre inc e1
  let cs' : Nat → List (Inc Msg) := TcpLayerTopRecoverable.csSnoc cs1 nmId pre inc1 e2
  have hClk := hrel.clock_inv
  have hQ := hrel.host_queue
  have hslot := hact.1
  have hrmi := hact.2.2.2
  have h4t : HasFourTuple row.state := by rw [htw]; trivial
  have hinc_mem : inc ∈ cs nmId := by rw [hcs_eq]; simp
  obtain ⟨net0, hnet0_p, hev_inc, het_inc⟩ := (hR.1 nmId hrmi.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have hnet0_eq : net0 = net' := by rw [hnet_pair] at hnet0_p; exact (Option.some.inj hnet0_p).symm
  subst hnet0_eq
  have hhost_eq : toHostLog l' = (toHostLog l ++ [HostEv.conn nmId x1]) ++ [HostEv.conn nmId x2] := by
    dsimp only [l', es]; rw [toHostLog_append]; simp [toHostLog, x1, x2, e1, e2]
  have hcs1_nm : cs1 nmId = pre ++ [inc1] := by simp [cs1, TcpLayerTopRecoverable.csSnoc, inc1]
  have hcs'_nm : cs' nmId = pre ++ [inc2] := by simp [cs', TcpLayerTopRecoverable.csSnoc, inc2]
  have hcs'_ne : ∀ n, n ≠ nmId → cs' n = cs n := fun n hn => by
    simp [cs', cs1, TcpLayerTopRecoverable.csSnoc, hn]
  have hinc1_ent : entries inc1.log = entries inc.log ++ [.received x m] :=
    entries_extendLast_entry inc (.received x m)
  have hinc2_ent : entries inc2.log = entries inc.log ++ [.received x m, .report x.t .aborted] := by
    rw [entries_extendLast_entry, hinc1_ent, hxt]; simp
  have hinc1_proto : inc1.proto = inc.proto ++ [.received x] := by
    show proj (entries inc1.log) = _
    rw [hinc1_ent]; simp [proj, List.filterMap_append, Entry.event?]; rfl
  have hinc2_proto : inc2.proto = inc.proto ++ [.received x] := by
    show proj (entries inc2.log) = _
    rw [hinc2_ent]; simp [proj, List.filterMap_append, Entry.event?]; rfl
  have hhost_le : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ x.t := fun e he ta hta =>
    by rw [hxt]; exact Nat.le_trans (hClk.host_time_le e he ta hta) hclk_le
  have htr_le : ∀ e ∈ entries inc.log, e.time ≤ x.t :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads hR hhost_le hrmi.in_names inc hinc_mem
  have hm_loc : m.localAddress = net'.localAddress := by
    show toAddr dst = net'.localAddress
    rw [hloc_a]
    have hnp : network inc.pair = some net' := hnet_pair
    cases h1 : inc.pair.localSocket.address <;> cases h2 : inc.pair.remoteSocket.address <;>
      simp [network, h1, h2] at hnp
    · rw [← hnp]; rfl
    · rw [← hnp]; rfl
  have htw_proto : timeWait inc.agreed inc.proto = true := by
    have := (hrmi.state_sync h4t).1; rw [htw] at this; exact this
  have hph_sync : phase inc.agreed inc.proto = .synchronized := by
    have := hrmi.phase_eq; unfold rowPhase at this; rw [htw] at this; exact this
  obtain ⟨hsnd_iss, hsnd_una, hsnd_nxt, -, -⟩ := hrmi.snd_sync h4t hiss_lt
  have huna_nxt_p : (sndState inc.agreed inc.proto).una = (sndState inc.agreed inc.proto).nxt := by
    rw [hsnd_una, hsnd_nxt, huna_max]
  have hnp_rst : x.d.action ≠ .process := by rw [hact_rst]; decide
  have het1 := endpoint_snoc_tw_core (tcpLocalConfigOf config.receive_bytes deviceMtu) key net' 0 tcpEndpointConfig
    inc.agreed (entries inc.log) inc.start.isReopened x m het_inc hrmi.no_pending_obl
    hports htr_le hrmi.not_ended hrmi.not_awaiting_rst hrmi.not_pending_abort htw_proto hph_sync
    (by show (sndState inc.agreed inc.proto).iss.isSome = true; rw [hsnd_iss]; rfl) huna_nxt_p htw_lt (Or.inr hnp_rst)
    (fun _ hc => by simp [tcpLocalConfigOf] at hc) hag_ok hrecv_ok hrmi.no_abort_call hm_loc (by rw [hxarr]; rfl)
    (by simpa [isTwSynDrop, hact_rst] using offer) challenge
  obtain ⟨het2, hno2, howed2, hpab2, hend2, hret2, hact2⟩ := endpoint_snoc_tw_reset
    (tcpLocalConfigOf config.receive_bytes deviceMtu) key net' 0 tcpEndpointConfig
    inc.agreed (entries inc.log) inc.start.isReopened x m het_inc hrmi.no_pending_obl
    hports htr_le hrmi.not_ended hrmi.not_awaiting_rst hrmi.not_pending_abort htw_proto hph_sync
    (by show (sndState inc.agreed inc.proto).iss.isSome = true; rw [hsnd_iss]; rfl) huna_nxt_p htw_lt hact_rst hag_ok hrecv_ok hrmi.no_abort_call hm_loc (by rw [hxarr]; rfl) offer challenge
  -- `HostReads` step 1 (`cs1`) and step 2 (`cs'`)
  have hok1 : inc1.Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (hostStaleOffer (toHostLog l) cs nmId inc) (hostHandedOff (toHostLog l) cs nmId inc) := by
    refine ⟨net', hnet_pair, ?_, by
      rw [hinc1_ent]
      exact het1.cookie_eq (TcpLayerCookie.any_isRebuilt_snoc_entry _ _).symm⟩
    intro ev hev; simp only [inc1, TcpLayerTopRecoverable.extendLast, List.mem_append, List.mem_singleton] at hev
    rcases hev with h0 | rfl; exact hev_inc ev h0; trivial
  -- The received entry under the host readings of the log it extends.
  have receivedOk := TcpLayerTopDataRfcHostRx.incOk_snoc_received_non_stale hR hrmi.in_names hcs_eq
    hRows.handOffs_complete (by simp [isTwSynDrop, hact_rst]) hok1
  have receivedTrace :
      EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net' 0 tcpEndpointConfig
        inc.agreed (entries inc.log ++ [.received x m]) inc.start.isReopened
        (hostStaleOffer (toHostLog l ++ [HostEv.conn nmId x1]) cs1 nmId inc1)
        (hostHandedOff (toHostLog l ++ [HostEv.conn nmId x1]) cs1 nmId inc1)
        (inc.own.any Ev.isRebuilt) := by
    obtain ⟨net1, pairRead, _, trace⟩ := receivedOk
    change network inc.pair = some net1 at pairRead
    rw [hnet_pair] at pairRead
    obtain rfl := Option.some.inj pairRead
    change EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key _ 0 tcpEndpointConfig
      inc.agreed (entries inc1.log) inc.start.isReopened
      (hostStaleOffer (toHostLog l ++ [HostEv.conn nmId x1]) cs1 nmId inc1)
      (hostHandedOff (toHostLog l ++ [HostEv.conn nmId x1]) cs1 nmId inc1) (inc1.own.any Ev.isRebuilt) at trace
    rw [hinc1_ent] at trace
    exact trace.cookie_eq (TcpLayerCookie.any_isRebuilt_snoc_entry _ _)
  have het2' :
      EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net' 0 tcpEndpointConfig
        inc.agreed (entries inc.log ++ [.received x m, .report x.t .aborted]) inc.start.isReopened
        (hostStaleOffer (toHostLog l ++ [HostEv.conn nmId x1]) cs1 nmId inc1)
        (hostHandedOff (toHostLog l ++ [HostEv.conn nmId x1]) cs1 nmId inc1)
        (inc.own.any Ev.isRebuilt) := by
    have offers := timestampOfferOkWith_snoc (e := (.report x.t .aborted : Entry Msg))
      (fun _ _ same => nomatch same) (fun _ _ same => nomatch same) receivedTrace.timestampOfferOk
    have isn := (isn_of_trace receivedTrace).snoc_nonSend (e := (.report x.t .aborted : Entry Msg))
      (fun _ _ same => nomatch same)
    rw [List.append_assoc] at offers isn
    exact (het2.replace_timestampOfferOk offers).replace_isnClockDrivenOk isn
  have hok2 : inc2.Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (hostStaleOffer (toHostLog l ++ [HostEv.conn nmId x1]) cs1 nmId inc1)
      (hostHandedOff (toHostLog l ++ [HostEv.conn nmId x1]) cs1 nmId inc1) := by
    refine ⟨net', hnet_pair, ?_, by
      rw [hinc2_ent]
      exact het2'.cookie_eq ((TcpLayerCookie.any_isRebuilt_snoc_entry _ _).trans
        (TcpLayerCookie.any_isRebuilt_snoc_entry _ _)).symm⟩
    intro ev hev; simp only [inc2, inc1, TcpLayerTopRecoverable.extendLast, List.mem_append, List.mem_singleton] at hev
    rcases hev with (h0 | rfl) | rfl; exact hev_inc ev h0; trivial; trivial
  have hxs : x.seg = segSpec := by unfold Rx.seg; rw [hxarr]; rfl
  have hrec_nm := hR.1 nmId hrmi.in_names
  have hlen_sub : (subLog nmId (toHostLog l)).length = TcpLayerTopRecoverable.total pre + inc.own.length := by
    have hflat := hrec_nm.2.2.2.2.2.1; rw [hcs_eq] at hflat
    have := congrArg List.length hflat; simp only [List.length_map] at this
    rw [this]; simp [TcpLayerTopRecoverable.total]
  have hcur_nm : current (pre ++ [inc]) (TcpLayerTopRecoverable.total pre + inc.own.length) = some (inc, inc.log) :=
    TcpLayerTopRecoverable.current_last inc pre
  have hph_ne_start : (phase inc.agreed inc.proto == .start) = false := by rw [hph_sync]; rfl
  have hrecAt_nm : recordAt cs (toHostLog l) nmId = ⟨[inc.pair], []⟩ := by
    unfold recordAt stateOf; rw [hcs_eq, hlen_sub, hcur_nm]; dsimp only
    rw [show proj (entries inc.log) = inc.proto from rfl, hrmi.not_ended, hph_ne_start]; rfl
  have hdisp : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair) :=
    ⟨hnd, rfl, List.mem_flatMap.mpr ⟨nmId, hrmi.in_names, by rw [hrecAt_nm]; simp⟩⟩
  have hend2_p : ended inc2.proto = true := by rw [hinc2_proto]; exact ended_snoc_tw_reset hact_rst
  have hiss1 : (sndState inc.agreed inc1.proto).iss = (sndState inc.agreed inc.proto).iss := by
    rw [hinc1_proto]; exact (sndState_snoc_tw (by rw [hsnd_iss]; rfl) huna_nxt_p (Or.inr hnp_rst)).1
  have hre1 : IncReopens (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 (pre ++ [inc1]) :=
    incReopens_extendLast_nonToListen hR hrmi.in_names hcs_eq hhost_le rfl
      (fun r m0 he => by
        obtain ⟨rfl, rfl⟩ := Entry.received.inj (Ev.entry.inj he)
        rw [hact_rst]; decide) (fun _ h0 => by dsimp only [e1] at h0; cases h0) hiss1 hok1
  have hR1 : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l ++ [HostEv.conn nmId x1]) cs1 (tcpCookieTags cookieKey) :=
    TcpLayerTopDataRfcHostRx.hostReads_snoc_conn_received hR hrmi.in_names hcs_eq hrmi.not_ended
      (by rw [hph_sync]; decide) hhost_le
      ⟨by rw [hxs]; exact hloc_port, by rw [hxs]; exact hrem_port, hloc_a⟩
      ⟨by rw [hact_rst]; decide, by rw [hact_rst]; decide⟩ hre1 hdisp
      hRows.handOffs_complete receivedOk
  have hhost_le1 : ∀ e ∈ toHostLog l ++ [HostEv.conn nmId x1], ∀ ta, e.time = some ta → ta ≤ now1.val := by
    intro e he ta hta; rw [List.mem_append, List.mem_singleton] at he
    rcases he with h0 | rfl
    · exact Nat.le_trans (hClk.host_time_le e h0 ta hta) hclk_le
    · simp [x1, e1, HostEv.time, Ev.time, Entry.time, hxt] at hta; omega
  have hnm1 : nmId ∈ names (toHostLog l ++ [HostEv.conn nmId x1]) := by
    rw [TcpLayerTopRecoverable.names_append]; exact List.mem_append_left _ hrmi.in_names
  have hnext2 : ended inc2.toConn.proto = true → nextStart inc2.toConn = Start.fresh := fun _ => by
    have hl : inc2.toConn.proto.getLast? = some (.received x) := by
      show inc2.proto.getLast? = _; rw [hinc2_proto]; simp
    unfold nextStart; rw [hl]
    simp [hact_rst]
  have hR' : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l') cs' (tcpCookieTags cookieKey) := by
    have complete1 : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog l ++ [HostEv.conn nmId x1]) :=
      TcpLayerTopFrameToListen.handOffsComplete_snoc_conn_ne hRows.handOffs_complete
        (fun _ impossible => nomatch impossible)
    have hcs_fun : TcpLayerTopTimersTickReads.csAppend cs1 nmId pre inc1 [e2] = cs' := by
      funext n
      by_cases hn : n = nmId
      · rw [hn, hcs'_nm]
        show (if nmId = nmId then pre ++ [TcpLayerTopTimersTickReads.extendMany inc1 [e2]]
          else cs1 nmId) = _
        rw [ite_eq_left rfl]
        rfl
      · show (if n = nmId then pre ++ [TcpLayerTopTimersTickReads.extendMany inc1 [e2]]
          else cs1 n) = cs' n
        rw [ite_eq_right hn]
        simp [cs', TcpLayerTopRecoverable.csSnoc, hn]
    rw [hhost_eq, ← hcs_fun]
    exact TcpLayerTopTimersTickReads.hostReads_append_quiet_tags hR1 hnm1 hcs1_nm
      [x2] [.report now1.val .aborted] rfl hhost_le1
      (fun e he => by rw [List.mem_singleton.mp he]; rfl)
      (fun e he => by rw [List.mem_singleton.mp he]; trivial)
      (fun t0 he => nomatch List.mem_singleton.mp he)
      (fun y hy => by
        rw [List.mem_singleton.mp hy]
        exact tagOk_none inc1.pair (.report now1.val .aborted) rfl rfl rfl)
      (fun y hy _ _ => by rw [List.mem_singleton.mp hy]; trivial)
      hnext2 complete1
      (fun u he => nomatch List.mem_singleton.mp he)
      hok2
  -- Slot / record helpers
  have hnames' : names (toHostLog l') = names (toHostLog l) ++ [nmId, nmId] := by
    rw [hhost_eq, TcpLayerTopRecoverable.names_append, TcpLayerTopRecoverable.names_append]; simp [names]
  have hnames_sub : ∀ n, n ∈ names (toHostLog l') → n ∈ names (toHostLog l) := by
    intro n hn; rw [hnames', List.mem_append] at hn
    rcases hn with h0 | h0; exact h0
    simp at h0; subst h0; exact hrmi.in_names
  have hslot_back : ∀ j r', SlotSome mem s' j r' → (j = i ∧ r' = c') ∨ (j ≠ i ∧ SlotSome mem s j r') := by
    intro j r' ⟨n, hn, hjlt, hrj⟩
    rw [hcnt_f] at hn
    by_cases hji : j = i
    · subst hji; rw [hget_fi] at hrj; exact Or.inl ⟨rfl, (Option.some.inj (Result.ok_injective hrj)).symm⟩
    · rw [hget_fne j hji] at hrj; exact Or.inr ⟨hji, n, hn, hjlt, hrj⟩
  have hslot_i' : SlotSome mem s' i c' := by
    obtain ⟨n, hn, hilt, -⟩ := hslot; exact ⟨n, by rw [hcnt_f]; exact hn, hilt, hget_fi⟩
  have hslot_other_fwd : ∀ j r, j ≠ i → SlotSome mem s j r → SlotSome mem s' j r := by
    intro j r hji ⟨n, hn, hjlt, hrj⟩
    exact ⟨n, by rw [hcnt_f]; exact hn, hjlt, by rw [hget_fne j hji]; exact hrj⟩
  have hid_c' : slotRecordId i c' = nmId := by
    dsimp only [nmId]; unfold slotRecordId; rw [hrst.generation]
  have hne_nm_other : ∀ j (r : conn.Conn Bf Rn), j ≠ i → slotRecordId j r ≠ nmId := by
    intro j r hji heq; unfold slotRecordId nmId at heq
    exact hji (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj heq))
  have hact_back : ∀ j r' c0, ActiveRowInc deviceMtu mem laws s' cs' l' j r' c0 →
      j ≠ i ∧ slotRecordId j r' ≠ nmId ∧ ActiveRowInc deviceMtu mem laws s cs l j r' c0 := by
    intro j r' c0 ⟨hsl', hne_cl', hlast', _⟩
    rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨hji, hsl0⟩
    · exact absurd hrst.state hne_cl'
    · have hne_n := hne_nm_other j r' hji
      rw [hcs'_ne _ hne_n] at hlast'
      have hwfj := hRows.slot_wf j r' hsl0
      by_cases hlis : r'.state = .Listen
      · obtain ⟨-, c1, hlast1, hrmi1, -⟩ := hwfj.listener hlis
        rw [hlast'] at hlast1; obtain rfl := Option.some.inj hlast1
        exact ⟨hji, hne_n, hsl0, hne_cl', hlast', hrmi1⟩
      · have hftj : HasFourTuple r'.state := by
          cases h0 : r'.state <;> first | exact absurd h0 hne_cl' | exact absurd h0 hlis | trivial
        obtain ⟨_, hlast1, hrmi1, -⟩ := (hwfj.connected hftj).matched
        rw [hlast'] at hlast1; obtain rfl := Option.some.inj hlast1
        exact ⟨hji, hne_n, hsl0, hne_cl', hlast', hrmi1⟩
  -- `ClockInv`
  have hlat_l' : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l' = now1.val := by
    rw [TcpLayerTopCloseLog.latest_append]
    have hlat_es : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest es = now1.val := by
      simp [es, Machines.Rfc.latest, tcpHostForm, HostCalls.form, CallsEv.time, HostEv.time,
        x1, e1, Ev.time, Entry.time, hxt]
    rw [hlat_es, ← hClk.clock_eq]; omega
  have hnd1 : NonDecreasing (l ++ [.host (.conn nmId x1)]) := by
    simpa using nonDecreasing_insert (l := l) (m := []) (e := .host (.conn nmId x1)) (t := now1.val)
      (by simpa using hClk.non_decreasing) (by simp [CallsEv.time, HostEv.time, x1, e1, Ev.time, Entry.time, hxt])
      (fun a ha ta hta => Nat.le_trans (time_le_latest config.receive_bytes key l a ha ta hta)
        (by rw [← hClk.clock_eq]; exact hclk_le))
      (fun _ hb => by cases hb)
  have hnd2 : NonDecreasing l' := by
    have h2 : NonDecreasing ((l ++ [.host (.conn nmId x1)]) ++ [.queueReport nmId now1.val .aborted]) := by
      have h := nonDecreasing_insert (l := l ++ [.host (.conn nmId x1)]) (m := [])
        (e := .queueReport nmId now1.val .aborted) (t := now1.val)
        (by simpa using hnd1) rfl
        (fun a ha ta hta => by
          rw [List.mem_append, List.mem_singleton] at ha
          rcases ha with h0 | rfl
          · exact Nat.le_trans (time_le_latest config.receive_bytes key l a h0 ta hta)
              (by rw [← hClk.clock_eq]; exact hclk_le)
          · simp [CallsEv.time, HostEv.time, x1, e1, Ev.time, Entry.time, hxt] at hta; omega)
        (fun _ hb => by cases hb)
      simpa only [List.append_nil] using h
    simpa [l', es, List.append_assoc] using h2
  have hClk' : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s' l' := by
    refine hClk.frame [.log, .clock, .rows] ?_ ?_
    · clock_same
    · clock_rest
      case clock_lt_far => show now1.val < seq.FAR.val; rw [hnow1_clk]; exact hClk.call_lt_far now
      case non_decreasing => exact hnd2
      case clock_eq => exact hlat_l'.symm
      case host_time_le =>
        intro e he ta hta
        rw [hhost_eq, List.mem_append, List.mem_singleton] at he
        rcases he with h0 | rfl
        · exact hhost_le1 e h0 ta hta
        · simp [HostEv.time, x2, e2, Ev.time, Entry.time] at hta; show ta ≤ now1.val; omega
      case row_now_le =>
        intro j r' hsl'
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · rw [hrst.now]
        · exact Nat.le_trans (hClk.row_now_le j r' hsl0) hclk_le
      case row_ecn_hold_clock =>
        intro j r' hsl'
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, previous⟩
        · exact EcnHoldClock.of_closed hrst.state
        · exact (hClk.row_ecn_hold_clock j r' previous).clock_mono hclk_le
      case row_fresh_isn =>
        intro j r' hsl'
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, previous⟩
        · exact FreshIsnClock.of_closed hrst.state
        · exact (hClk.row_fresh_isn j r' previous).clock_mono hclk_le
  -- `HostQueueInv`
  have hrow_get : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row) := by
    obtain ⟨_, _, _, hr⟩ := hslot; exact hr
  have hQ' : HostQueueInv mem laws s' l' := by
    obtain ⟨ost, host, hlen, hk1, hnd, hab1, hab2⟩ := hQ.owed_match
    obtain ⟨prs, hprs, hpnd, hp1, hp2⟩ := hQ.pending_reports_match
    have howed_l' : owedState l' = some ost := by
      unfold owedState at host ⊢; rw [show l' = l ++ es from rfl, owedFrom_append, host]
      simp [es, owedFrom, HostCalls.owedStep, noDeferredReply, x1]
    have hprs' : pendingReports l' = some (prs ++ [(nmId, .aborted)]) := by
      unfold pendingReports at hprs ⊢; rw [show l' = l ++ es from rfl, pendingReportsFrom_append, hprs]
      simp [es, pendingReportsFrom, reportsStep, upsertReport_aborted]
    have hcl_none : row.reports.close = conn.CloseReport.None :=
      hRows.live_no_close_report i row hslot (by rw [htw]; intro h0; cases h0)
    have hrpr_c' (r : Report) :
        r ∈ rowPendingReports c' ↔ r = .aborted ∨ r ∈ rowPendingReports row := by
      unfold rowPendingReports
      rw [hrst.reports]
      simp [hcl_none, or_assoc, or_left_comm, or_comm]
    have hnot_mem_prs : (nmId, Report.aborted) ∉ prs := by
      intro hmem
      obtain ⟨j, rj, hslj, hidj, hrj⟩ := (hp2 nmId .aborted).mp hmem
      by_cases hji : j = i
      · subst hji; obtain ⟨_, _, _, hr0⟩ := hslj
        rw [hrow_get] at hr0; obtain rfl := Option.some.inj (Result.ok_injective hr0)
        unfold rowPendingReports at hrj; simp [hcl_none] at hrj
      · exact hne_nm_other j rj hji hidj
    refine
      { owed_match := ⟨ost, howed_l', hlen, hk1, hnd, ?_, ?_⟩
        deferred_rows_sync := ?_, deferred_row_logged := ?_, deferred_timers := ?_,
        deferred_owed_imp := hQ.deferred_owed_imp, deferred_mask_bits := hQ.deferred_mask_bits,
        deferred_at_far := hQ.deferred_at_far,
        reports_owed_sound := (fun h0 => by cases h0),
        advice_owed_sound := fun hao j r' hsl' => by
          rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
          · rw [hrst.retrans]; exact hQ.advice_owed_sound hao j row hslot
          · exact hQ.advice_owed_sound hao j r' hsl0,
        pending_reports_match := ⟨prs ++ [(nmId, .aborted)], hprs',
          List.nodup_append.mpr ⟨hpnd, List.nodup_singleton _, fun a ha b hb => by
            simp only [List.mem_singleton] at hb; subst hb; intro heq; subst heq; exact hnot_mem_prs ha⟩,
          ?_, ?_⟩ }
    · intro nm entry hmem
      obtain ⟨j, r, ends0, seqNo, tos, hop, tp, tv, te, hsl0, hid0, hre0, hm0⟩ := hab1 nm entry hmem
      by_cases hji : j = i
      · subst hji; obtain ⟨_, _, _, hr0⟩ := hsl0
        rw [hrow_get] at hr0; obtain rfl := Option.some.inj (Result.ok_injective hr0)
        have hnr := hRows.live_no_reset j row hslot (by rw [htw]; intro h0; cases h0)
        rw [hnr] at hre0; cases hre0
      · exact ⟨j, r, ends0, seqNo, tos, hop, tp, tv, te, hslot_other_fwd j r hji hsl0, hid0, hre0, hm0⟩
    · intro j r' ends0 seqNo tos hop tp tv te hsl' hre'
      rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
      · rw [hrst.reset] at hre'; cases hre'
      · exact hab2 j r' ends0 seqNo tos hop tp tv te hsl0 hre'
    · rintro ⟨j, r', hsl', hst', hdef'⟩
      rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
      · exact absurd hrst.state hst'
      · exact hQ.deferred_rows_sync ⟨j, r', hsl0, hst', hdef'⟩
    · intro j r' hsl' hst' hdef'
      rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
      · exact absurd hrst.state hst'
      · exact List.mem_append_left _ (hQ.deferred_row_logged j r' hsl0 hst' hdef')
    · intro j r' hsl' hst' hdef'
      rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
      · exact absurd hrst.state hst'
      · deferred_tw (hQ.deferred_timers j r' hsl0 hst' hdef')
    · intro j r' hsl'
      rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
      · rw [hrst.reports]
        constructor
        · intro _ empty
          have report := (hrpr_c' .aborted).mpr (.inl rfl)
          rw [empty] at report
          cases report
        · intro _
          rfl
      · exact hp1 j r' hsl0
    · intro nm rr; rw [List.mem_append, List.mem_singleton, hp2]; constructor
      · rintro (⟨j, r, hsl0, hid0, hin⟩ | heq)
        · by_cases hji : j = i
          · subst hji; obtain ⟨_, _, _, hr0⟩ := hsl0
            rw [hrow_get] at hr0; obtain rfl := Option.some.inj (Result.ok_injective hr0)
            exact ⟨j, c', hslot_i', hid_c'.trans hid0, (hrpr_c' _).mpr (.inr hin)⟩
          · exact ⟨j, r, hslot_other_fwd j r hji hsl0, hid0, hin⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact ⟨i, c', hslot_i', hid_c', (hrpr_c' _).mpr (.inl rfl)⟩
      · rintro ⟨j, r', hsl', hid', hin⟩
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · rw [hrpr_c'] at hin
          rcases hin with rfl | hin0
          · exact Or.inr (Prod.ext (hid'.symm.trans hid_c') rfl)
          · exact Or.inl ⟨j, row, hslot, hid_c'.symm.trans hid', hin0⟩
        · exact Or.inl ⟨j, r', hsl0, hid', hin⟩
  -- `SlotWf` for closed `c'`
  have hwf0 := hRows.slot_wf i row hslot
  have hslotWf_cl : SlotWf laws config deviceMtu cs' l' i c' := by
    have h1 := hwf0.recv_ring
    have h2 := hwf0.send_ring
    have h3 := hwf0.recv_storage
    have h4 := hwf0.send_storage
    have h5 := hwf0.early_rows
    have h6 := hwf0.sacked_rows
    have h9 := hwf0.ack_delay_le
    have h10 := hwf0.challenge_le
    have h11 := hwf0.keep_alive_ms_ok
    have h12 := hwf0.user_timeout_ms_ok
    have h13 := hwf0.idle_off_iff
    exact {
      recv_ring := by rw [hrst.recv_buf]; exact h1,
      send_ring := by rw [hrst.send_buf]; exact ringWf_clear h2,
      recv_storage := by rw [hrst.recv_buf]; exact h3,
      send_storage := by rw [hrst.send_buf]; exact h4,
      early_rows := by rw [hrst.recv_early]; exact h5,
      sacked_rows := by rw [hrst.sacked]; exact h6,
      sack_board := by
        unfold TcpLayerSackInv.SackBoardInv
        rw [hrst.sacked]
        exact TcpLayerSackInv.runs_clear_inv (runsLaw laws) row.sacked _ _ _ rfl,
      early_runs := by
        rw [hrst.recv_early]
        exact TcpLayerSackInv.runs_clear_inv (runsLaw laws) row.early _ _ _ rfl,
      ack_delay_le := by rw [hrst.ack_delay_ms]; exact h9,
      challenge_le := by rw [hrst.challenge, hrst.settings]; exact h10,
      keep_alive_ms_ok := by rw [hrst.keep_alive_ms]; exact h11,
      user_timeout_ms_ok := by rw [hrst.user_timeout_ms]; exact h12,
      keep_alive_intvl_ms_ok := by rw [hrst.settings]; exact hwf0.keep_alive_intvl_ms_ok,
      keep_alive_probes_ok := by rw [hrst.settings]; exact hwf0.keep_alive_probes_ok,
      idle_off_iff := by rw [hrst.idle, hrst.keep_alive_ms, hrst.user_timeout_ms]; exact h13,
      closed := fun _ => ⟨by rw [hrst.owes, hrst.reset],
        by rw [hrst.timers]; rewrite [conn.Timers.NONE_eq]; rfl, hrst.cold_def0⟩,
      listener := (fun h0 => by rw [hrst.state] at h0; cases h0),
      connected := (fun h0 => by rw [hrst.state] at h0; cases h0),
      flight := by
        obtain ⟨_, cleared⟩ := hrst.flight_cleared
        rw [cleared]
        exact FlightSlotWf.of_cleared _ _ _ _ _ _,
      initial_none := hwf0.initial_none.of_frame hrst.send_iss (by rw [hrst.send_cold]) (by rw [hrst.send_max]),
      deferred_first := by rw [hrst.retrans]; exact fun put => nomatch put,
      listener_empty := (fun h0 => by rw [hrst.state] at h0; cases h0) }
  -- `RowsInv`
  have hreop_no_data' : ∀ nm ∈ names (toHostLog l'), ∀ inc0 ∈ cs' nm,
      ∀ y0 m0, (inc0.start = .reopened ∧
        inc0.carried.getLast? = some (.entry (.received y0 m0))) → y0.d.queued = [] ∧ y0.seg.header.flags.fin = false := by
    intro nm hnm inc0 hinc0 y0 m0 hcar
    by_cases hnn : nm = nmId
    · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hinc0
      rcases hinc0 with hpre | rfl
      · exact hRows.reopen_no_syn_data nmId hrmi.in_names inc0 (by rw [hcs_eq]; exact List.mem_append_left _ hpre) y0 m0 hcar
      · exact hRows.reopen_no_syn_data nmId hrmi.in_names inc hinc_mem y0 m0 hcar
    · rw [hcs'_ne nm hnn] at hinc0
      exact hRows.reopen_no_syn_data nm (hnames_sub nm hnm) inc0 hinc0 y0 m0 hcar
  have hall_ws' : ∀ nm ∈ names (toHostLog l'), ∀ inc0 ∈ cs' nm,
      crossingSyns inc0.proto = false →
      ∀ s1 ∈ ourSyns inc0.proto, ∀ s2 ∈ ourSyns inc0.proto, s1.wsValues.isEmpty = s2.wsValues.isEmpty := by
    intro nm hnm inc0 hinc0 hnc
    by_cases hnn : nm = nmId
    · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hinc0
      rcases hinc0 with hpre | rfl
      · exact hRows.all_syns_ws nmId hrmi.in_names inc0 (by rw [hcs_eq]; exact List.mem_append_left _ hpre) hnc
      · rw [hinc2_proto, ourSyns_snoc_received_tw]
        rw [hinc2_proto, crossingSyns_snoc_tw (Or.inr hnp_rst)] at hnc
        exact hRows.all_syns_ws nmId hrmi.in_names inc hinc_mem hnc
    · rw [hcs'_ne nm hnn] at hinc0
      exact hRows.all_syns_ws nm (hnames_sub nm hnm) inc0 hinc0 hnc
  have hhost_eq_list : toHostLog l' = toHostLog l ++ [x1, x2].map (HostEv.conn nmId) := by
    rw [hhost_eq]; simp
  have hlisten' : ∀ nm ∈ names (toHostLog l'), Uniq.AllListenStartClean (cs' nm) := by
    intro nm hnm inc0 hinc0 hnext
    by_cases hnn : nm = nmId
    · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hinc0
      rcases hinc0 with hpre | rfl
      · exact hRows.listen_start_clean nmId hrmi.in_names inc0
          (by rw [hcs_eq]; exact List.mem_append_left _ hpre) hnext
      · rw [hnext2 hend2_p] at hnext; cases hnext
    · rw [hcs'_ne nm hnn] at hinc0
      exact hRows.listen_start_clean nm (hnames_sub nm hnm) inc0 hinc0 hnext
  -- The slot step and the changed row's clauses
  have hnm_after : nmId ∈ names (toHostLog l') := by
    rw [hnames']; exact List.mem_append_left _ hrmi.in_names
  have hinc2_mem : inc2 ∈ cs' nmId := by rw [hcs'_nm]; simp
  have hes : toHostLog es = [HostEv.conn nmId x1, HostEv.conn nmId x2] := by
    simp [es, toHostLog, x1, x2, e1, e2]
  have hstep : TcpLayerTopFrameHost.SlotStep deviceMtu mem laws s s' cs cs' l es now1.val i row c' pre inc inc2 :=
    { slot := hslot
      at_row := hget_fi
      count := hcnt_f
      other := hget_fne
      generation_eq := hrst.generation
      host_generation := rfl
      cs_nm := hcs_eq
      cs'_nm := hcs'_nm
      cs'_other := hcs'_ne
      start_eq := rfl
      pair_eq := rfl
      carried_eq := rfl
      agreed_eq := rfl
      match0 := hrmi
      quiet := fun h0 hh0 => by
        rw [hes] at hh0
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hh0
        rcases hh0 with rfl | rfl
        · exact ⟨x1, rfl, rfl, by simp [x1, e1, Ev.time, Entry.time, hxt]⟩
        · exact ⟨x2, rfl, rfl, rfl⟩
      clk_le := hclk_le
      reports_owed := fun _ => rfl }
  have hchanged : TcpLayerTopFrameHostRows.ChangedRows mem laws config key cookieKey deviceMtu s' cs' l' i c' inc2 :=
    { cold_mask_sound := hrst.cold_sound
      live_no_reset := fun hst => absurd hrst.state hst
      live_no_close_report := fun hst => absurd hrst.state hst
      est_fin_none := fun established => by rw [hrst.state] at established; cases established
      est_recv_fin := fun established => by rw [hrst.state] at established; cases established
      closed_fin_none := fun _ => hrst.send_fin
      iss_lt := by rw [hrst.send_iss]; exact hRows.iss_lt i row hslot
      rx_shift_eq := by rw [hrst.recv_buf]; exact hRows.rx_shift_eq i row hslot
      retrans_limits_wf := by rw [hrst.retrans]; exact hRows.retrans_limits_wf i row hslot
      next_rtt_default := by rw [hrst.next_rtt_config]; exact hRows.next_rtt_default i row hslot
      syn_una_iss_sync := fun hft => by rw [hrst.state] at hft; cases hft
      ts_offset_sync := fun hft => by rw [hrst.state] at hft; cases hft
      receive_shift_sync := fun hft => by rw [hrst.state] at hft; cases hft
      pre_sync_clean := by
        refine ⟨fun _ => ?_, (fun h0 => by rw [hrst.state] at h0; cases h0), (fun h0 => by rw [hrst.state] at h0; cases h0)⟩
        rw [hrst.recv_edge, hrst.recv_next]
        exact (hwf0.connected h4t).window_limit
      send_max_le_buf := fun hft => by rw [hrst.state] at hft; cases hft
      reopen_no_syn_data := hreop_no_data' nmId hnm_after inc2 hinc2_mem
      listen_start_clean := hlisten' nmId hnm_after inc2 hinc2_mem
      all_syns_ws := hall_ws' nmId hnm_after inc2 hinc2_mem
      slot_wf := hslotWf_cl
      closed_inc_ended := fun _ => by
        rw [hid_c']
        have hinc2_proj : proj (entries inc.log ++ [.received x m, .report x.t .aborted]) = inc2.proto := by
          rw [← hinc2_ent]; rfl
        exact TcpLayerTopTimersTickLogParts.ClosedIncOk.of_ended hend2_p hnet_pair
          (by rw [← hinc2_proj]; exact howed2)
          (by rw [← hinc2_proj]; exact hpab2)
          (by rw [hinc2_ent]; exact (by exact_flag hno2))
          (fun hrec' =>
            closed_inc_ack_of_recoverable hR' (hreop_no_data' nmId hnm_after) (hlisten' nmId hnm_after)
              (hall_ws' nmId hnm_after inc2 hinc2_mem)
              (fun e he ta hta => by rw [hlat_l']; exact hClk'.host_time_le e he ta hta)
              hrec' hnm_after hinc2_mem hend2_p)
          (resends := by rw [hinc2_ent]; exact hret2) (opened := by rw [hinc2_ent]; exact hact2)
      reopen_saved_sync := fun hact' _ => absurd hrst.state hact'.2.1 }
  -- `RowsInv`
  have hRows' : RowsInv mem laws config key cookieKey deviceMtu s' cs' l' :=
    TcpLayerTopFrameHostRows.rowsInv_after (way := by rw [hes]; exact .of_arrival (.inl hnp_rst))
      hstep hR hRows hR' hClk' hchanged
      { unique_tcb := fun _ _ _ _ hf1 => by rw [hrst.state] at hf1; cases hf1 }
      (by rw [htw]; exact conn.State.noConfusion) (fun live => absurd hrst.state live)
      (fun n y u member closes => by
        rw [hes] at member
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with same | same
        · obtain ⟨_, rfl⟩ := HostEv.conn.inj same
          have received : (Ev.entry (.received x m) : Ev Msg) = .entry (.wire (.closed u .handOff)) := closes
          cases received
        · obtain ⟨_, rfl⟩ := HostEv.conn.inj same
          have reported : (Ev.entry (.report now1.val .aborted) : Ev Msg) =
              .entry (.wire (.closed u .handOff)) := closes
          cases reported)
  -- `NotBeforeInv`
  have hNb' : NotBeforeInv deviceMtu mem laws s' cs' l' :=
    TcpLayerTopFrameHostDue.notBefore_after hstep hRows hNb
      { rto_floor := fun hact' _ => absurd hrst.state hact'.2.1
        persist_floor := fun hact' _ => absurd hrst.state hact'.2.1
        persist_at_una := fun hact' => absurd hrst.state hact'.2.1
        time_wait_exact := fun hact' _ => absurd hrst.state hact'.2.1
        time_wait_only := fun _ =>
          ⟨by rw [hrst.timers]; rewrite [conn.Timers.NONE_eq]; rfl, hrst.reopen_tw_far⟩
        user_timeout_valid := fun hne_ut => absurd hrst.user_timeout_at hne_ut
        idle_positive_and_eligible := fun hne_id => by
          rw [hrst.timers] at hne_id; simp [conn.Timers.NONE_eq] at hne_id
        idle_deadlines_exact := closed_idle_deadlines_exact hrst.state hrst.timers
          hrst.keep_alive_at hrst.user_timeout_at hrst.keep_alive_owed
        rtt_min_floor := by rw [hrst.rtt_config]; exact hNb.rtt_min_floor i row hslot
        timers_wake_eq := by rw [hrst.timers]; simp [conn.Timers.NONE_eq] }
  -- `DueInv`
  have hDue' : DueInv deviceMtu mem laws s' cs' l' :=
    TcpLayerTopFrameHostDue.due_after hstep hRows hDue
      { owed_conn_replies := fun hact' _ => absurd hrst.state hact'.2.1
        active_open_syn_due := fun hact' _ _ => absurd hrst.state hact'.2.1
        ack_deadline_armed := fun _ _ hact' _ _ _ => absurd hrst.state hact'.2.1
        unacked_rto_armed := fun _ hact' _ => absurd hrst.state hact'.2.1
        unacked_retransmit_armed := fun hact' _ => absurd hrst.state hact'.2.1
        zwp_armed := fun _ hact' _ _ => absurd hrst.state hact'.2.1
        window_waits := fun hact' => absurd hrst.state hact'.2.1
        fin_queued_progress := fun hact' _ => absurd hrst.state hact'.2.1
        fin_queued_ready := fun hact' _ _ _ _ => absurd hrst.state hact'.2.1
        text_kept := fun hact' => absurd hrst.state hact'.2.1
        resend_kept := fun hact' => absurd hrst.state hact'.2.1
        unsent_progress := fun hact' _ _ _ _ => absurd hrst.state hact'.2.1
        pending_reset_tracked := fun hne => absurd hrst.reset hne }
  have hIcmp' : UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig l' (tcpCookieTags cookieKey) := by
    apply unmatchedIcmpOk_append hrel.kept.allowed.2.2.2.2.1
    intro ev member time err
    simp only [es, List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with rfl | rfl <;> intro impossible <;> cases impossible
  have hThrottle' : HostChallengeThrottleOk (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig l' (tcpCookieTags cookieKey) :=
    TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl
  have quietEs : ∀ x ∈ es, x.sizeQuiet = true := by
    intro ev member
    simp only [es, List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with rfl | rfl <;> rfl
  have receiveEs : ∀ x ∈ es, x.receiveQuiet = true := by
    intro ev member
    simp only [es, List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with rfl | rfl <;> rfl
  have hPath' : PathAndReceiveOk (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig l' (tcpCookieTags cookieKey) :=
    pathAndReceiveOk_append hrel.kept.allowed.2.2.2.2.2.2 quietEs receiveEs
  -- `Kept`
  have hkept' : Kept (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading l' (h ++ [.below b]) := by
    obtain ⟨hal, hbe, hab, hu, hd⟩ := hrel.kept
    refine ⟨⟨⟨cs', hR'⟩, ⟨_, hQ'.owed_match.choose_spec.1⟩,
        ⟨_, hQ'.pending_reports_match.choose_spec.1⟩, hClk'.non_decreasing, hIcmp', hThrottle', hPath'⟩, ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_append, hbe, tookBelow_append]; congr 1
      rw [hb_eq]
      have hbl := below_transport_exact h proto dg haddr hnet hbytes
      simp only [tookBelow, List.filterMap, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.nil_append, List.map_cons, List.map_nil, hbl]
      simp only [es, tcpHostForm, HostCalls.form, CallsEv.below, hostBelowToCalls,
        HostEv.below, Tagged.below, x1, e1, TcpProtoSpec.Ev.below, Rx.input, hxb, hxarr, dgArrival, m,
        hrem_a, hloc_a, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil]
      have source : (TcpSegmentRfc.netOf net).localAddress = toAddr src := by
        obtain ⟨_, _, _, readAddrs, readNet, _, _, family⟩ := dg_addresses_ok dg
        rw [haddr] at readAddrs
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective readAddrs)
        rw [hnet] at readNet
        obtain rfl := Option.some.inj (Result.ok_injective readNet)
        rcases family with ⟨a, b, rfl, rfl, rfl⟩ | ⟨a, b, rfl, rfl, rfl⟩ <;> rfl
      rw [source, hrem_a]
    · rw [List.flatMap_append, hab, tookAbove_append]
      simp [tookAbove, es, tcpHostForm, HostCalls.form, CallsEv.above, HostEv.above, Tagged.above, x1, e1,
        TcpProtoSpec.Ev.above]
    · have hups : ups (h ++ [.below b]) = ups h := by simp [ups, Calls.Ev.asUp]
      have hmade : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).madeUp l' =
          (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).madeUp l := by
        unfold Machines.Rfc.madeUp; rw [List.flatMap_append]
        simp [es, tcpHostForm, HostCalls.form, CallsEv.up, HostEv.up, Tagged.up, x1, e1,
          TcpProtoSpec.Ev.up, TcpProtoSpec.Ev.isOpen]
      rw [hups, hmade]; exact hu
    · have hdowns : downs (h ++ [.below b]) = downs h := by simp [downs, Calls.Ev.asDown]
      have hmade : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).madeDown l' =
          (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).madeDown l := by
        unfold Machines.Rfc.madeDown; rw [List.flatMap_append]
        simp [es, tcpHostForm, HostCalls.form, CallsEv.down, HostEv.down, Tagged.down, x1, e1,
          TcpProtoSpec.Ev.down]
      rw [hdowns, hmade]; exact hd
  have hrel' : TcpTopRel mem laws config key cookieKey deviceMtu s' l' (h ++ [.below b]) :=
    { kept := hkept'
      clock_inv := hClk'
      host_queue := hQ'
      witness := ⟨cs', hR', hRows', hNb', hDue'⟩
      only_logged := by
        rw [hhost_eq]
        exact (hrel.only_logged.append (OnlyLogged.arrival (by simp [hact_rst]))).append
          (OnlyLogged.entry rfl)
      opened := by
        rw [hhost_eq]
        exact (hrel.opened.append (NoOpenOrTimer.conn (by intro _ _ _ _ equal; cases equal))).append
          (NoOpenOrTimer.conn (by intro _ _ _ _ equal; cases equal)) }
  -- `OnTime`
  have honTime : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) := by
    rw [← hnow1_clk]
    intro hrec
    obtain ⟨hack_l, hfin_l, hlive_l⟩ :=
      TcpLayerTopRecoverable.ackDeadlines_and_live_of_rel_recoverable hClk hR hRows hclk_le hrec
    have haf_inc2 := ack_and_fin_snoc_tw_reset (es := es)
      (hack_l nmId hrmi.in_names inc hinc_mem) (hlive_l i row inc hact) hrs hdone hxt
      (ended_snoc_tw_reset hact_rst)
    refine TcpLayerTopRecoverable.recoverable_of_rel_at hClk' hQ' hR' hRows' (le_refl _) ?_ ?_ ?_ hIcmp'
      (pathAndReceiveOk_append (TcpLayerTopRecoverable.pathAndReceiveOk_of_recoverable hrec) quietEs receiveEs)
    · intro n hn c0 hc0
      by_cases hnn : n = nmId
      · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc0
        rcases hc0 with hpre | rfl
        · exact TcpLayerTopRecoverable.ackDeadlinesOkCalls_append_right
            (hack_l nmId hrmi.in_names c0 (by rw [hcs_eq]; exact List.mem_append_left _ hpre))
        · rw [hinc2_proto]; exact haf_inc2.1
      · rw [hcs'_ne n hnn] at hc0
        exact TcpLayerTopRecoverable.ackDeadlinesOkCalls_append_right (hack_l n (hnames_sub n hn) c0 hc0)
    · intro n hn c0 hc0 hna'
      by_cases hnn : n = nmId
      · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc0
        rcases hc0 with hpre | rfl
        · have hc0_old : c0 ∈ cs nmId := by rw [hcs_eq]; exact List.mem_append_left _ hpre
          have hend0 : ended c0.proto = true :=
            (hRows'.closed_inc_ended nmId hn c0 (by rw [hcs'_nm]; exact List.mem_append_left _ hpre) hna').1
          have hna0 : ¬ ActiveRowOwns deviceMtu mem laws s l nmId c0 := by
            rintro ⟨_, _, _, _, _, hr0⟩; rw [hr0.not_ended] at hend0; cases hend0
          exact TcpLayerTopRecoverable.finishedAckOkCalls_append_right (hfin_l nmId hrmi.in_names c0 hc0_old hna0)
        · rw [hinc2_proto]; exact haf_inc2.2
      · have hc0_old : c0 ∈ cs n := by rw [hcs'_ne n hnn] at hc0; exact hc0
        have hend0 : ended c0.proto = true := (hRows'.closed_inc_ended n hn c0 hc0 hna').1
        have hna0 : ¬ ActiveRowOwns deviceMtu mem laws s l n c0 := by
          rintro ⟨_, _, _, _, _, hr0⟩; rw [hr0.not_ended] at hend0; cases hend0
        exact TcpLayerTopRecoverable.finishedAckOkCalls_append_right (hfin_l n (hnames_sub n hn) c0 hc0_old hna0)
    · intro j r' c0 hact' idx rx hri hna
      rcases hlive_l j r' c0 (hact_back j r' c0 hact').2.2 idx rx hri hna with
        ⟨k, tx, hik, hk, htime, hacks⟩ | hlt_t | hdef
      · exact Or.inl ⟨k, tx, hik, hk, htime.imp id TcpLayerTopRecoverable.ackDeferredBelow_append_right, hacks⟩
      · exact Or.inr (Or.inl hlt_t)
      · exact Or.inr (Or.inr (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef))
  refine ⟨s', es, harr, hrel', ⟨cs', hR', hRows', hNb', hDue', fun hold =>
    TcpLayerTopRowsInvPlus.recordsInv_gone hold hcnt_f hget_fne hslot hget_fi
      (by rw [hrst.state]; exact id) hcs'_ne (fun _ => by
        rw [TcpLayerTopCloseRowEnd.recordId_same hrst.generation, hcs'_nm]
        exact TcpLayerTopCloseRowEnd.rowEnd_of_accepted_reset hR hRows hslot h4t hcs_eq hrmi
          hact_rst (fun _ read => by
            rw [hrs] at read
            cases read
            exact TcpLayerTopCloseRowEnd.queued_of_trace receivedTrace hrs hdone)
          ⟨hrst.recv_buf, hrst.recv_fin, hrst.orphaned, hrst.ended⟩ hrst.generation)⟩,
    ?_, honTime⟩
  intro y hy t' ht'
  simp only [es, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · simp only [tcpHostForm, HostCalls.form, CallsEv.time, HostEv.time, x1, e1,
      TcpProtoSpec.Ev.time, Entry.time, hxt, Option.some.injEq] at ht'
    show t' = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
    rw [← hnow1_clk]; exact ht'.symm
  · simp only [tcpHostForm, HostCalls.form, CallsEv.time, Option.some.injEq] at ht'
    show t' = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
    rw [← hnow1_clk]; exact ht'.symm

#print axioms finish_tw_reset

end TcpLayerTopCloseArriveTimeWait
