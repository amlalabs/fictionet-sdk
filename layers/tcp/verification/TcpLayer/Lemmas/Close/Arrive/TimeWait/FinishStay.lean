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
import TcpLayer.Lemmas.Data.Rfc.HostRx.IncOkSnocReceivedHostOffer
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Host.Due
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

/-! # The TIME-WAIT row keeps its incarnation after an arrival (`finish_tw_stay`)

The arrival is logged as one `.received` entry of the row's record. A bare SYN that
is silently dropped is recorded with the offer the host read: the first matching
listener's, or the row's own when the log holds none. -/

variable {M Bf Rn Rw Ow : Type}

theorem finish_tw_stay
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
    (harr : (tcpTakes mem).arrive s now b = ok (.Done, { s with clock := now1, rows := rows_final }))
    (hcnt_f : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows_final =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hget_fi : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final i = ok (some c'))
    (hget_fne : ∀ j, j ≠ i → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hxt : x.t = now1.val) (hxb : x.bytes = tcpOcts bytes.val) (hxarr : x.arrival = dgArrival dg net segSpec)
    (hnsyn : x.seg.isSyn = false ∨ x.d.action ≠ .process)
    (hact_stay : x.d.action = .dropSilent ∨ x.d.action = .replyAck ∨ x.d.action = .process)
    (hrecv_ok : RecvOk (netSwap (TcpSegmentRfc.netOf net)) (tcpLocalConfigOf config.receive_bytes deviceMtu key)
      inc.agreed inc.proto x)
    (offerDropped : isTwSynDrop inc.agreed inc.proto x = true →
      x.d.timestampOffer =
        ((firstMatchingListener cs (toHostLog l) inc.pair).map (tsForNewAt cs (toHostLog l))).getD
          (tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened))
    (offerOwn : isTwSynDrop inc.agreed inc.proto x = false →
      x.d.timestampOffer = tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened)
    (challenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes deviceMtu key) tcpEndpointConfig
      inc.agreed (entries inc.log) x)
    (hag_ok : AgreedOk (netSwap (TcpSegmentRfc.netOf net)).version
      (tcpLocalConfigOf config.receive_bytes deviceMtu key).rcvShiftWanted (inc.proto ++ [.received x]) inc.agreed)
    (hrs : receiveState inc.agreed inc.proto = some rs) (hq : x.d.queued = rs.queued) (hdone : rs.finDone = true)
    (hstay : TwStayRel deviceMtu row c' now1 inc x)
    (hports : ∀ y ∈ inc.proto.filterMap (fun e => match e with
      | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
      | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
      | _ => none), y = (x.seg.header.dstPort, x.seg.header.srcPort))
    (htw_lt : x.t < twAnchor inc.agreed inc.proto + 2 * mslMs)
    (hsettled : crossingSyns inc.proto = true → crossingOptionsSettled inc.proto = true)
    (hopen : TwStayOpen row c' inc x)
    (hnd : Lookup.discardsIngress x.arrival = false) :
    TimeWaitTakenRecords mem laws config key cookieKey deviceMtu s cs l h now b := by
  let s' : Tcp M Bf Rn Rw Ow := { s with clock := now1, rows := rows_final }
  let net' := netSwap (TcpSegmentRfc.netOf net)
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [] }
  let nmId : Nat := slotRecordId i row
  let xTag : Tagged Msg := { pair := some inc.pair, opens := none, ev := .entry (.received x m) }
  let es : List (CallsEv Msg) := [.host (.conn nmId xTag)]
  let l' : List (CallsEv Msg) := l ++ es
  let inc' : Inc Msg := TcpLayerTopRecoverable.extendLast inc (.entry (.received x m))
  let cs' : Nat → List (Inc Msg) := TcpLayerTopRecoverable.csSnoc cs nmId pre inc (.entry (.received x m))
  have hClk := hrel.clock_inv
  have hQ := hrel.host_queue
  have hslot := hact.1
  have hrmi := hact.2.2.2
  have h4t : HasFourTuple row.state := by rw [htw]; trivial
  have h4t' : HasFourTuple c'.state := by rw [hstay.state]; trivial
  have hinc_mem : inc ∈ cs nmId := by rw [hcs_eq]; simp
  obtain ⟨net0, hnet0_p, hev_inc, het_inc⟩ := (hR.1 nmId hrmi.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have hnet0_eq : net0 = net' := by rw [hnet_pair] at hnet0_p; exact (Option.some.inj hnet0_p).symm
  subst hnet0_eq
  have hhost_eq : toHostLog l' = toHostLog l ++ [HostEv.conn nmId xTag] := by
    dsimp only [l', es]; rw [toHostLog_append]; rfl
  have hcs'_nm : cs' nmId = pre ++ [inc'] := by simp [cs', TcpLayerTopRecoverable.csSnoc, inc']
  have hcs'_ne : ∀ n, n ≠ nmId → cs' n = cs n := fun n hn => by simp [cs', TcpLayerTopRecoverable.csSnoc, hn]
  have hinc'_ent : entries inc'.log = entries inc.log ++ [.received x m] :=
    entries_extendLast_entry inc (.received x m)
  have hinc'_proto : inc'.proto = inc.proto ++ [.received x] := by
    show proj (entries inc'.log) = _
    rw [hinc'_ent]; simp [proj, List.filterMap_append, Entry.event?]; rfl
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
  -- The record's log before the arrival, read with the arrival's own offer at its index.
  let arrivalOffer : Nat → List (Option Bool) := fun k =>
    if k = (entries inc.log).length then [some x.d.timestampOffer]
    else hostStaleOffer (toHostLog l) cs nmId inc k
  have arrivalOfferAt : arrivalOffer (entries inc.log).length = [some x.d.timestampOffer] := ite_eq_left rfl
  have het₀ : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net' 0 tcpEndpointConfig
      inc.agreed (entries inc.log) inc.start.isReopened arrivalOffer
      (hostHandedOff (toHostLog l) cs nmId inc) (inc.own.any Ev.isRebuilt) :=
    het_inc.congr_staleOffer (fun k y more got _ => by
      have inside := (List.getElem?_eq_some_iff.mp got).1
      exact (ite_eq_right (Nat.ne_of_lt inside)).symm)
  have hoffer₀ : if isTwSynDrop inc.agreed (proj (entries inc.log)) x then
      match arrivalOffer (entries inc.log).length with
      | [] => x.d.timestampOffer = tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened
      | opts => ∀ o ∈ opts, x.d.timestampOffer =
          o.getD (tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened)
    else x.d.timestampOffer = tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened := by
    by_cases dropped : isTwSynDrop inc.agreed (proj (entries inc.log)) x = true
    · rw [ite_eq_left dropped, arrivalOfferAt]
      intro o member
      rw [List.mem_singleton.mp member]
      rfl
    · rw [ite_eq_right dropped]
      exact offerOwn (Bool.eq_false_iff.mpr dropped)
  obtain ⟨het', hno'⟩ := endpoint_snoc_tw_stay
    (tcpLocalConfigOf config.receive_bytes deviceMtu) key net' 0 tcpEndpointConfig
    inc.agreed (entries inc.log) inc.start.isReopened x m het₀ hrmi.no_pending_obl
    hports htr_le hrmi.not_ended hrmi.not_awaiting_rst hrmi.not_pending_abort htw_proto hph_sync
    (by show (sndState inc.agreed inc.proto).iss.isSome = true; rw [hsnd_iss]; rfl) huna_nxt_p htw_lt hnsyn hact_stay
    (fun _ hc => by simp [tcpLocalConfigOf] at hc) hag_ok hrecv_ok hrmi.no_abort_call hm_loc (by rw [hxarr]; rfl) hoffer₀ challenge
  -- `HostReads` on `l'`, `cs'`
  have hend'_f : ended inc'.proto = false := by rw [hinc'_proto]; exact ended_snoc_tw_stay hrmi.not_ended hact_stay
  have hfresh : inc' ∉ pre := by
    intro member
    have hlink := (hR.1 nmId hrmi.in_names).2.1
    rw [hcs_eq] at hlink
    have closed := ended_pre_of_linked none pre inc hlink inc' member
    rw [hend'_f] at closed
    cases closed
  have hbefore : inc'.Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig arrivalOffer
      (hostHandedOff (toHostLog l) cs nmId inc) := by
    refine ⟨net', hnet_pair, ?_, by
      rw [hinc'_ent]
      exact het'.cookie_eq (TcpLayerCookie.any_isRebuilt_snoc_entry _ _).symm⟩
    intro ev hev
    simp only [inc', TcpLayerTopRecoverable.extendLast, List.mem_append, List.mem_singleton] at hev
    rcases hev with h0 | rfl
    · exact hev_inc ev h0
    · trivial
  have hok' := TcpLayerTopDataRfcHostRx.incOk_snoc_received_host_offer hR hrmi.in_names hcs_eq
    hRows.handOffs_complete hfresh
    (fun _ => by
      by_cases dropped : isTwSynDrop inc.agreed inc.proto x = true
      · rw [ite_eq_left dropped]; exact offerDropped dropped
      · rw [ite_eq_right dropped]; exact offerOwn (Bool.eq_false_iff.mpr dropped))
    hbefore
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
  have hnsyn_i : x.seg.isInitialSyn = false ∨ x.d.action ≠ .process :=
    hnsyn.imp (fun h0 => by unfold Segment.isInitialSyn; unfold Segment.isSyn at h0; simp [h0]) id
  have hiss_eq : (sndState inc.agreed inc'.proto).iss = (sndState inc.agreed inc.proto).iss := by
    rw [hinc'_proto]; exact (sndState_snoc_tw (by rw [hsnd_iss]; rfl) huna_nxt_p hnsyn_i).1
  have hre' : IncReopens (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 (pre ++ [inc']) :=
    incReopens_extendLast_nonToListen hR hrmi.in_names hcs_eq hhost_le rfl
      (fun r m0 he => by
        obtain ⟨rfl, rfl⟩ := Entry.received.inj (Ev.entry.inj he)
        rcases hact_stay with ha | ha | ha <;> rw [ha] <;> decide)
      (fun _ h0 => by cases h0) hiss_eq hbefore
  have hR' : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l') cs' (tcpCookieTags cookieKey) := by
    rw [hhost_eq]
    exact TcpLayerTopDataRfcHostRx.hostReads_snoc_conn_received hR hrmi.in_names hcs_eq hrmi.not_ended
      (by rw [hph_sync]; decide) hhost_le
      ⟨by rw [hxs]; exact hloc_port, by rw [hxs]; exact hrem_port, hloc_a⟩
      ⟨by rcases hact_stay with ha | ha | ha <;> rw [ha] <;> decide,
       by rcases hact_stay with ha | ha | ha <;> rw [ha] <;> decide⟩ hre' hdisp
      hRows.handOffs_complete hok'
  -- Slot / record helpers
  have hnames' : names (toHostLog l') = names (toHostLog l) ++ [nmId] := by
    rw [hhost_eq, TcpLayerTopRecoverable.names_append]; rfl
  have hnm_in' : nmId ∈ names (toHostLog l') := by rw [hnames']; simp
  have hnames_sub : ∀ n, n ∈ names (toHostLog l') → n ∈ names (toHostLog l) := by
    intro n hn; rw [hnames', List.mem_append, List.mem_singleton] at hn
    rcases hn with h0 | rfl; exact h0; exact hrmi.in_names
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
    dsimp only [nmId]; unfold slotRecordId; rw [hstay.generation]
  have hne_nm_other : ∀ j (r : conn.Conn Bf Rn), j ≠ i → slotRecordId j r ≠ nmId := by
    intro j r hji heq; unfold slotRecordId nmId at heq
    exact hji (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj heq))
  have hlast_c' : (cs' (slotRecordId i c')).getLast? = some inc' := by rw [hid_c', hcs'_nm]; simp
  have hps_some : (peerSyn inc.proto).isSome = true := by
    have hvu0 : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net' 0 inc.agreed inc.proto :=
      het_inc.2.2.2.2.1
    have h := receiveState_isSome_iff_peerSyn_of_valid hvu0.2.2.2.2.2.2.2.2.2.2
    rw [hrs] at h; exact h.symm
  have hfinAt : rs.fin = some (rs.next - 1) :=
    TcpLayerTopCloseArriveTwSpec.receiveState_fin_of_finDone
      het_inc.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 hrs hdone
  have hrn : x.d.rcvNxt = rs.next := by
    have hsy : synced inc.agreed inc.proto = true := by unfold synced; rw [hph_sync]
    have hrn0 := (hrecv_ok.2.2.2.2.2.2.2.2.2.2 hsy).2.1
    unfold RcvNxtOk at hrn0; rw [hrs] at hrn0; exact hrn0
  have hun_le0 := ((hRows.slot_wf i row hslot).connected h4t).una_le_next
  have hnm_le0 := ((hRows.slot_wf i row hslot).connected h4t).next_le_max
  have hen0 := ((hRows.slot_wf i row hslot).connected h4t).window_limit
  have hkaf_le0 := ((hRows.slot_wf i row hslot).connected h4t).keep_alive_from
  have hlh_le0 := ((hRows.slot_wf i row hslot).connected h4t).last_heard
  have hrmi' : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId i c') c' inc' :=
    rmi_tw_stay hact htw huna_max hiss_lt (Nat.le_trans (hClk.row_now_le i row hslot) hclk_le)
      hlh_le0 hkaf_le0 hxt hnsyn hact_stay hrs hdone hq hrn hfinAt hps_some
      (TcpLayerTopFrame.rowBounds_of_rowsInv hRows hslot h4t) hstay hopen hno'
      (by rw [hid_c']; exact hnm_in') hsettled hen0
      (by rw [hhost_eq]; exact TcpLayerTopHandshakeHostLog.awaitsAt_snoc_non_open _ _ _ rfl)
  have hslotWf' : SlotWf laws config deviceMtu cs' l' i c' :=
    slotWf_tw_stay hRows hact htw (Nat.le_trans (hClk.row_now_le i row hslot) hclk_le) hstay hlast_c' hrmi'
  have hact_new : ActiveRowInc deviceMtu mem laws s' cs' l' i c' inc' :=
    ⟨hslot_i', (by rw [hstay.state]; intro h0; cases h0), hlast_c', hrmi'⟩
  have hact_back : ∀ j r' c0, ActiveRowInc deviceMtu mem laws s' cs' l' j r' c0 →
      (j = i ∧ r' = c' ∧ c0 = inc' ∧ slotRecordId j r' = nmId) ∨
      (j ≠ i ∧ slotRecordId j r' ≠ nmId ∧ ActiveRowInc deviceMtu mem laws s cs l j r' c0) := by
    intro j r' c0 ⟨hsl', hne_cl', hlast', _⟩
    rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨hji, hsl0⟩
    · rw [hlast_c'] at hlast'; obtain rfl := Option.some.inj hlast'
      exact Or.inl ⟨rfl, rfl, rfl, hid_c'⟩
    · have hne_n := hne_nm_other j r' hji
      rw [hcs'_ne _ hne_n] at hlast'
      have hwfj := hRows.slot_wf j r' hsl0
      by_cases hlis : r'.state = .Listen
      · obtain ⟨-, c1, hlast1, hrmi1, -⟩ := hwfj.listener hlis
        rw [hlast'] at hlast1; obtain rfl := Option.some.inj hlast1
        exact Or.inr ⟨hji, hne_n, hsl0, hne_cl', hlast', hrmi1⟩
      · have hftj : HasFourTuple r'.state := by
          cases h0 : r'.state <;> first | exact absurd h0 hne_cl' | exact absurd h0 hlis | trivial
        obtain ⟨_, hlast1, hrmi1, -⟩ := (hwfj.connected hftj).matched
        rw [hlast'] at hlast1; obtain rfl := Option.some.inj hlast1
        exact Or.inr ⟨hji, hne_n, hsl0, hne_cl', hlast', hrmi1⟩
  -- `ClockInv`
  have hlat_l' : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l' = now1.val := by
    rw [TcpLayerTopCloseLog.latest_append]
    have hlat_es : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest es = now1.val := by
      simp [es, Machines.Rfc.latest, tcpHostForm, HostCalls.form, CallsEv.time, HostEv.time,
        xTag, Ev.time, Entry.time, hxt]
    rw [hlat_es, ← hClk.clock_eq]; omega
  have hClk' : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s' l' := by
    refine hClk.frame [.log, .clock, .rows] ?_ ?_
    · clock_same
    · clock_rest
      case clock_lt_far => show now1.val < seq.FAR.val; rw [hnow1_clk]; exact hClk.call_lt_far now
      case non_decreasing =>
        simpa [l', es] using nonDecreasing_insert (l := l) (m := []) (e := .host (.conn nmId xTag)) (t := now1.val)
          (by simpa using hClk.non_decreasing) (by simp [CallsEv.time, HostEv.time, xTag, Ev.time, Entry.time, hxt])
          (fun a ha ta hta => Nat.le_trans (time_le_latest config.receive_bytes key l a ha ta hta)
            (by rw [← hClk.clock_eq]; exact hclk_le))
          (fun _ hb => by cases hb)
      case clock_eq => exact hlat_l'.symm
      case host_time_le =>
        intro e he ta hta
        rw [hhost_eq, List.mem_append, List.mem_singleton] at he
        rcases he with h0 | rfl
        · exact Nat.le_trans (hClk.host_time_le e h0 ta hta) hclk_le
        · simp [HostEv.time, xTag, Ev.time, Entry.time, hxt] at hta; show ta ≤ now1.val; omega
      case row_now_le =>
        intro j r' hsl'
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · rw [hstay.now]
        · exact Nat.le_trans (hClk.row_now_le j r' hsl0) hclk_le
      case row_ecn_hold_clock =>
        intro j r' hsl'
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, previous⟩
        · exact EcnHoldClock.of_time_wait hstay.state
        · exact (hClk.row_ecn_hold_clock j r' previous).clock_mono hclk_le
      case row_fresh_isn =>
        intro j r' hsl'
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, previous⟩
        · exact FreshIsnClock.of_time_wait hstay.state
        · exact (hClk.row_fresh_isn j r' previous).clock_mono hclk_le
  -- `HostQueueInv`
  have howed_l' : owedState l' = owedState l := by
    unfold owedState; rw [show l' = l ++ es from rfl, owedFrom_append]
    obtain ⟨ost, host, -⟩ := hQ.owed_match; unfold owedState at host; rw [host]
    simp [es, owedFrom, HostCalls.owedStep, noDeferredReply, xTag]
  have hrep_l' : pendingReports l' = pendingReports l := by
    unfold pendingReports; rw [show l' = l ++ es from rfl, pendingReportsFrom_append]
    obtain ⟨prs, hprs, -⟩ := hQ.pending_reports_match; unfold pendingReports at hprs; rw [hprs]
    simp [es, pendingReportsFrom, reportsStep, xTag]
  have hrow_get : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row) := by
    obtain ⟨_, _, _, hr⟩ := hslot; exact hr
  have hQ' : HostQueueInv mem laws s' l' := by
    obtain ⟨ost, host, hlen, hk1, hnd, hab1, hab2⟩ := hQ.owed_match
    obtain ⟨prs, hprs, hpnd, hp1, hp2⟩ := hQ.pending_reports_match
    refine
      { owed_match := ⟨ost, by rw [howed_l']; exact host, hlen, hk1, hnd, ?_, ?_⟩
        deferred_rows_sync := ?_, deferred_row_logged := ?_, deferred_timers := ?_,
        deferred_owed_imp := hQ.deferred_owed_imp, deferred_mask_bits := hQ.deferred_mask_bits,
        deferred_at_far := hQ.deferred_at_far, reports_owed_sound := ?_,
        advice_owed_sound := fun hao j r' hsl' => by
          rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
          · rw [hstay.retrans]; exact hQ.advice_owed_sound hao j row hslot
          · exact hQ.advice_owed_sound hao j r' hsl0,
        pending_reports_match := ⟨prs, by rw [hrep_l']; exact hprs, hpnd, ?_, ?_⟩ }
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
      · rw [hstay.reset] at hre'; cases hre'
      · exact hab2 j r' ends0 seqNo tos hop tp tv te hsl0 hre'
    · rintro ⟨j, r', hsl', hst', hdef'⟩
      rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
      · exact hQ.deferred_rows_sync ⟨j, row, hslot, (by rw [htw]; intro h0; cases h0), by rwa [← hstay.cold_def_eq]⟩
      · exact hQ.deferred_rows_sync ⟨j, r', hsl0, hst', hdef'⟩
    · intro j r' hsl' hst' hdef'
      rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
      · rw [hid_c']
        exact List.mem_append_left _ (hQ.deferred_row_logged j row hslot (by rw [htw]; intro h0; cases h0)
          (by rwa [← hstay.cold_def_eq]))
      · exact List.mem_append_left _ (hQ.deferred_row_logged j r' hsl0 hst' hdef')
    · intro j r' hsl' hst' hdef'
      rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
      · -- A TIME-WAIT arrival: the anchor stays (and the arrival came below its
        -- deadline) or moves to the arrival; `deferred_at` is at most the clock.
        have hda : s.deferred_at.val ≤ x.t := by
          rw [hxt]
          exact (hQ.put_off_le hClk hslot (by rw [htw]; nofun) (by rwa [← hstay.cold_def_eq])).trans hclk_le
        refine ⟨fun waits => ?_, TcpLayerTopInv.TwLive.of_exact hstay.tw_exact ?_⟩
        · obtain flight | put := waits
          · rw [hstay.send_una, hstay.send_max, (timeWait_send_clean hR hRows hNb hact htw).1] at flight
            exact absurd flight (Nat.lt_irrefl _)
          · obtain same | far := hstay.retx_eq_or_far
            · rw [same]
              exact (hQ.deferred_timers j row hslot (by rw [htw]; nofun) (by rwa [← hstay.cold_def_eq])).retransmit
                (.inr (by rwa [hstay.retrans] at put))
            · rw [far]
              exact (hQ.put_off_le hClk hslot (by rw [htw]; nofun) (by rwa [← hstay.cold_def_eq])).trans_lt
                hClk.clock_lt_far
        have hmsl : 0 < 2 * mslMs := by decide
        have hda' : s'.deferred_at.val ≤ x.t := hda
        rcases TcpLayerTopCloseArriveRfc.twAnchor_snoc_received_cases inc.agreed inc.proto x with h | h
        · rw [h]; omega
        · rw [h]; omega
      · exact hQ.deferred_timers j r' hsl0 hst' hdef'
    · intro hro j r' hsl'
      rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
      · rw [hstay.reports]; exact hQ.reports_owed_sound hro j row hslot
      · exact hQ.reports_owed_sound hro j r' hsl0
    · intro j r' hsl'
      rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
      · unfold rowPendingReports; rw [hstay.reports]; exact hp1 j row hslot
      · exact hp1 j r' hsl0
    · intro nm rr; rw [hp2]; constructor
      · rintro ⟨j, r, hsl0, hid0, hin⟩
        by_cases hji : j = i
        · subst hji; obtain ⟨_, _, _, hr0⟩ := hsl0
          rw [hrow_get] at hr0; obtain rfl := Option.some.inj (Result.ok_injective hr0)
          exact ⟨j, c', hslot_i', hid_c'.trans hid0, by unfold rowPendingReports; rw [hstay.reports]; exact hin⟩
        · exact ⟨j, r, hslot_other_fwd j r hji hsl0, hid0, hin⟩
      · rintro ⟨j, r', hsl', hid', hin⟩
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · unfold rowPendingReports at hin; rw [hstay.reports] at hin
          exact ⟨j, row, hslot, hid_c'.symm.trans hid', hin⟩
        · exact ⟨j, r', hsl0, hid', hin⟩
  -- The slot step and the changed row's clauses
  have hinc'_mem : inc' ∈ cs' nmId := by rw [hcs'_nm]; simp
  have hstep : TcpLayerTopFrameHost.SlotStep deviceMtu mem laws s s' cs cs' l es now1.val i row c' pre inc inc' :=
    { slot := hslot
      at_row := hget_fi
      count := hcnt_f
      other := hget_fne
      generation_eq := hstay.generation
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
        have hes : toHostLog es = [HostEv.conn nmId xTag] := rfl
        rw [hes, List.mem_singleton] at hh0
        subst hh0
        exact ⟨xTag, rfl, rfl, by simp [xTag, Ev.time, Entry.time, hxt]⟩
      clk_le := hclk_le
      reports_owed := fun owed => owed }
  have hchanged : TcpLayerTopFrameHostRows.ChangedRows mem laws config key cookieKey deviceMtu s' cs' l' i c' inc' :=
    { toRowClauses :=
        (hRows.rows i row hslot).frame [.coldMask, .coldTx, .coldRx, .reset, .recvFin,
            .recvNext, .recvEdge, .recvLen, .earlyLen, .offerTimestamps]
            (by
              row_same <;> first
                | (rw [hstay.state, htw])
                | rw [hstay.send_una]
                | rw [hstay.send_iss]
                | rw [hstay.send_max]
                | rw [hstay.send_buf_len]
                | rw [hstay.send_fin]
                | rw [hstay.recv_buf_storage]
                | rw [hstay.retrans]
                | rw [hstay.ends]
                | rw [hstay.send_cold]
                | rw [hstay.agreed]
                | rw [hstay.reports]
                | rw [hstay.next_rtt_config])
            (by
              row_rest
              case coldMaskSound =>
                exact hstay.cold_sound
              case liveNoReset =>
                exact fun hst => by
                  exact hstay.reset
              case estRecvFin =>
                exact fun established => by
                  rw [hstay.state] at established; cases established
              case tsOffsetSync =>
                exact (hRows.ts_offset_sync i row hslot).of_stamps (fun _ => h4t)
                  (by rw [hstay.state]; nofun) hstay.ends (by rw [hstay.send_cold])
                  (by rw [hstay.agreed])
              case preSyncClean =>
                rw [hstay.state]; exact ⟨(fun h0 => by cases h0), (fun h0 => by cases h0), (fun h0 => by cases h0)⟩)
      reopen_no_syn_data := fun y0 m0 hcar =>
        hRows.reopen_no_syn_data nmId hrmi.in_names inc hinc_mem y0 m0 hcar
      listen_start_clean := fun hnext => by
        have last : inc'.toConn.proto.getLast? = some (.received x) := by
          rw [hinc'_proto]
          simp
        rw [nextStart, last] at hnext
        rcases hact_stay with h | h | h <;> simp [h] at hnext
      all_syns_ws := fun hnc => by
        rw [hinc'_proto, ourSyns_snoc_received_tw]
        rw [hinc'_proto, crossingSyns_snoc_tw hnsyn] at hnc
        exact hRows.all_syns_ws nmId hrmi.in_names inc hinc_mem hnc
      slot_wf := hslotWf'
      closed_inc_ended := fun hno =>
        (hno ⟨i, c', hslot_i', (by rw [hstay.state]; intro h0; cases h0), rfl, hrmi'⟩).elim
      reopen_saved_sync := fun _ hftw' => by
        rw [hstay.reopen_from_tw] at hftw'
        have := (hRows.reopen_saved_sync i row inc hact hftw').1
        rw [htw] at this; cases this }
  -- `RowsInv`
  have hRows' : RowsInv mem laws config key cookieKey deviceMtu s' cs' l' :=
    TcpLayerTopFrameHostRows.rowsInv_after_handoff (way := .of_arrival (.inr hps_some)) hstep hR hRows hR' hClk' hchanged
      (TcpLayerTopFrameHost.changedPairs_of_same hstep hRows hstay.ends (hstay.state.trans htw.symm))
      (by rw [htw]; exact conn.State.noConfusion)
      (fun _ _ => hstay.reopen_from_tw)
      (fun _ missing => by
        have unissued : (sndState inc.agreed inc'.proto).iss = none := missing
        rw [hiss_eq, hsnd_iss] at unissued
        cases unissued)
      (fun n y t member closes => by
        have hes : toHostLog es = [HostEv.conn nmId xTag] := rfl
        rw [hes, List.mem_singleton] at member
        obtain ⟨_, rfl⟩ := HostEv.conn.inj member
        have received : (Ev.entry (.received x m) : Ev Msg) = .entry (.wire (.closed t .handOff)) := closes
        cases received)
  -- `NotBeforeInv`
  have hNb' : NotBeforeInv deviceMtu mem laws s' cs' l' :=
    TcpLayerTopFrameHostDue.notBefore_after hstep hRows hNb
      { rto_floor := fun _ hne => absurd (hstay.retx_eq_or_far.elim
          (fun kept => kept.trans (hrmi.tw_retransmit_clear htw)) id) hne
        persist_floor := fun _ hne => by
          rcases hstay.persist_eq_or_far with hp | hp
          · obtain ⟨ta, hta1, hta2⟩ := hNb.persist_floor i row inc hact (by rwa [← hp])
            exact ⟨ta, by rw [hstay.now]; exact Nat.le_trans hta1 (Nat.le_trans (hClk.row_now_le i row hslot) hclk_le),
              by rw [hp]; exact hta2⟩
          · exact absurd hp hne
        persist_at_una := fun _ => by
          intro _; left
          rw [hstay.send_next, hstay.send_una]
          apply UScalar.eq_of_val_eq
          rw [huna_max] at hun_le0 ⊢; omega
        time_wait_exact := fun _ _ => by rw [hinc'_proto]; exact hstay.tw_exact
        time_wait_only := fun hne_tw => absurd hstay.state hne_tw.1
        user_timeout_valid := fun hne_ut => absurd hstay.idle_far.2.2.1 hne_ut
        idle_positive_and_eligible := fun hne_id => absurd hstay.idle_far.1 hne_id
        idle_deadlines_exact := by
          obtain ⟨-, hka0, hoff0, -⟩ := hNb.idle_deadlines_exact i row hslot
          refine ⟨by rw [hstay.idle_far.1, hstay.idle_far.2.1, hstay.idle_far.2.2.1, Nat.min_self],
            fun hms => ?_, fun hoff => ⟨hstay.idle_far.2.1, hstay.idle_far.2.2.1, ?_⟩, fun _ => ?_,
            (fun ho _ => by
              rcases hstay.idle_far.2.2.2 with h | h
              · rw [h] at ho; cases ho
              · rw [h, hrmi.tw_probe_clear htw] at ho; cases ho)⟩
          · rcases hstay.idle_far.2.2.2 with h | h
            · exact h
            · rw [h]; exact hka0 (by rw [← hstay.keep_alive_ms]; exact hms)
          · rcases hstay.idle_far.2.2.2 with h | h
            · exact h
            · rw [h]; exact (hoff0 (by rw [← hstay.idle]; exact hoff)).2.2
          · have hkd : keepAliveDeadline c' = seq.FAR.val := by unfold keepAliveDeadline; simp [hstay.state]
            have hut : userTimeoutDeadline c' = seq.FAR.val := by unfold userTimeoutDeadline; simp [hstay.state]
            rw [hstay.idle_far.2.1, hstay.idle_far.2.2.1, hkd, hut]; exact ⟨rfl, rfl⟩
        rtt_min_floor := by rw [hstay.rtt_config]; exact hNb.rtt_min_floor i row hslot
        timers_wake_eq := hstay.wake_eq }
  have noneLeft : earliestOutstanding inc'.agreed inc'.proto = none := by
    have hst' := sndState_snoc_tw (x := x) (by rw [hsnd_iss]; rfl) huna_nxt_p hnsyn_i
    have hun : (sndState inc'.agreed (inc.proto ++ [.received x])).una =
        (sndState inc'.agreed (inc.proto ++ [.received x])).nxt := by
      show (sndState inc.agreed (inc.proto ++ [.received x])).una =
        (sndState inc.agreed (inc.proto ++ [.received x])).nxt
      rw [hst'.2.1, hst'.2.2.1, huna_nxt_p]
    rw [hinc'_proto]
    unfold earliestOutstanding
    dsimp only
    rw [hun]
    simp
  -- `DueInv`
  have hDue' : DueInv deviceMtu mem laws s' cs' l' :=
    TcpLayerTopFrameHostDue.due_after hstep hRows hDue
      { owed_conn_replies := fun _ hne => by
          rw [hinc'_proto] at hne
          -- a TIME-WAIT row holds no SYN,ACK retry (`SynAckHeld` is a SYN-RECEIVED row)
          exact Or.inl (hstay.owed_ready hne (fun owed =>
            (hDue.owed_conn_replies i row inc hact owed).resolve_right (fun held => by
              have received := held.2.1
              rw [htw] at received
              cases received)))
        active_open_syn_due := fun _ hss _ => by
          rw [hstay.state] at hss; cases hss
        ack_deadline_armed := fun idx rx _ hidx hna hnoack => by
          rw [hinc'_proto] at hidx hna hnoack
          have hilt : idx < inc.proto.length := by
            have hi_le : idx < inc.proto.length + 1 := by
              have := (List.getElem?_eq_some_iff.mp hidx).1; simp at this; omega
            by_cases hieq : idx = inc.proto.length
            · subst hieq
              simp only [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
                Option.some.injEq, Event.received.injEq] at hidx
              subst hidx
              rw [List.take_append_of_le_length (le_refl _), List.take_length] at hna
              have hna_f : needsAck inc'.agreed inc.proto x = false := needsAck_tw_false hrs hdone
              rw [hna_f] at hna
              cases hna
            · omega
          rw [List.getElem?_append_left hilt] at hidx
          rw [List.take_append_of_le_length (le_of_lt hilt)] at hna
          have hnoack0 : ∀ k tx, idx < k → inc.proto[k]? = some (.sent tx) →
              acksRx inc.agreed (inc.proto.take idx) rx tx = false := fun k tx hik hk => by
            have hklt : k < inc.proto.length := (List.getElem?_eq_some_iff.mp hk).1
            have := hnoack k tx hik (by rwa [List.getElem?_append_left hklt])
            rwa [List.take_append_of_le_length (le_of_lt hilt)] at this
          obtain ⟨_, _, _, hdisj⟩ := hDue.ack_deadline_armed i row inc idx rx hact hidx hna hnoack0
          refine ⟨(by rw [hstay.state]; intro h0; cases h0), (by rw [hstay.state]; intro h0; cases h0),
            (by rw [hstay.state]; intro h0; cases h0), ?_⟩
          rcases hdisj with ⟨ha, ho⟩ | ⟨ha, hd, hdb⟩ | ⟨ht_ne, ht_lt⟩
          · exact Or.inl ⟨hstay.ack_owed_mono ha, hstay.owes_mono ho⟩
          · exact Or.inr (Or.inl ⟨hstay.ack_owed_mono ha, by rw [hstay.cold_def_eq]; exact hd,
              hdb.imp (fun h0 => by rw [hid_c']; exact TcpLayerTopRecoverable.ackDeferredBelow_append_right h0)
                (fun h0 => by show rx.t + ackDelayMs ≤ now1.val; omega)⟩)
          · rcases hstay.ack_eq_or_owed with hak_eq | ⟨_, hao, how⟩
            · exact Or.inr (Or.inr ⟨by rw [hak_eq]; exact ht_ne, by rw [hak_eq]; exact ht_lt⟩)
            · exact Or.inl ⟨hao, how⟩
        unacked_rto_armed := fun t0 _ heo => nomatch noneLeft.symm.trans heo
        unacked_retransmit_armed := fun _ hlt => by
          rw [hstay.send_una, hstay.send_max, (timeWait_send_clean hR hRows hNb hact htw).1] at hlt
          exact absurd hlt (Nat.lt_irrefl _)
        zwp_armed := fun b0 _ hpw hbuf => by
          rw [hstay.send_buf_len] at hbuf
          have hbuf0 := (timeWait_send_clean hR hRows hNb hact htw).2.2.1
          rw [hbuf0] at hbuf; cases hbuf
        window_waits := .of_timeWait hrmi' (by rw [hstay.state]; trivial) (hRows'.connected hslot_i' (by rw [hstay.state]; trivial))
          hstay.state (hstay.send_buf_len.trans (timeWait_send_clean hR hRows hNb hact htw).2.2.1)
        fin_queued_progress := fun _ hfq => by
          rw [hstay.send_fin] at hfq
          have hofa : ourFinAcked inc.agreed inc.proto = true := by
            have := (hrmi.state_sync h4t).2.2.2; rw [htw] at this; exact this
          have hnone := (hrmi.fin_sent_iff h4t).2 (Or.inr hfq)
          unfold ourFinAcked at hofa; rw [hnone] at hofa; cases hofa
        fin_queued_ready := fun _ hfq => by
          rw [hstay.send_fin] at hfq
          have hofa : ourFinAcked inc.agreed inc.proto = true := by
            have := (hrmi.state_sync h4t).2.2.2; rw [htw] at this; exact this
          have hnone := (hrmi.fin_sent_iff h4t).2 (Or.inr hfq)
          unfold ourFinAcked at hofa; rw [hnone] at hofa; cases hofa
        text_kept := fun _ => .of_empty (by
          rw [hstay.send_buf_len, (timeWait_send_clean hR hRows hNb hact htw).2.2.1]; rfl)
        resend_kept := fun _ => .of_idle
          (by rw [hstay.send_una, hstay.send_max]; exact (timeWait_send_clean hR hRows hNb hact htw).1)
          (TcpLayerLetGo.answered_of_idle noneLeft)
          fun _ => by
            rw [hstay.send_cold, hstay.now]
            exact ((hDue.resend_kept i row inc hact).stamps.come h4t).trans ((hClk.row_now_le i row hslot).trans hclk_le)
        unsent_progress := fun _ _ _ hbuf _ => by
          rw [hstay.send_buf_len] at hbuf
          have hbuf0 := (timeWait_send_clean hR hRows hNb hact htw).2.2.1
          rw [hbuf0] at hbuf; cases hbuf
        pending_reset_tracked := fun hne => absurd hstay.reset hne }
  have hIcmp' : UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig l' (tcpCookieTags cookieKey) := by
    apply unmatchedIcmpOk_append hrel.kept.allowed.2.2.2.2.1
    intro ev member time err
    simp only [es, List.mem_singleton] at member
    subst ev
    intro impossible
    cases impossible
  have hThrottle' : HostChallengeThrottleOk (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig l' (tcpCookieTags cookieKey) :=
    TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl
  have quietEs : ∀ x ∈ es, x.sizeQuiet = true := by
    intro ev member
    simp only [es, List.mem_cons, List.mem_nil_iff, or_false] at member
    subst member
    rfl
  have receiveEs : ∀ x ∈ es, x.receiveQuiet = true := by
    intro ev member
    simp only [es, List.mem_cons, List.mem_nil_iff, or_false] at member
    subst member
    rfl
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
        HostEv.below, Tagged.below, xTag, TcpProtoSpec.Ev.below, Rx.input, hxb, hxarr, dgArrival, m,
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
      simp [tookAbove, es, tcpHostForm, HostCalls.form, CallsEv.above, HostEv.above, Tagged.above, xTag,
        TcpProtoSpec.Ev.above]
    · have hups : ups (h ++ [.below b]) = ups h := by simp [ups, Calls.Ev.asUp]
      have hmade : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).madeUp l' =
          (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).madeUp l := by
        unfold Machines.Rfc.madeUp; rw [List.flatMap_append]
        simp [es, tcpHostForm, HostCalls.form, CallsEv.up, HostEv.up, Tagged.up, xTag,
          TcpProtoSpec.Ev.up, TcpProtoSpec.Ev.isOpen]
      rw [hups, hmade]; exact hu
    · have hdowns : downs (h ++ [.below b]) = downs h := by simp [downs, Calls.Ev.asDown]
      have hmade : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).madeDown l' =
          (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).madeDown l := by
        unfold Machines.Rfc.madeDown; rw [List.flatMap_append]
        simp [es, tcpHostForm, HostCalls.form, CallsEv.down, HostEv.down, Tagged.down, xTag,
          TcpProtoSpec.Ev.down]
      rw [hdowns, hmade]; exact hd
  have hrel' : TcpTopRel mem laws config key cookieKey deviceMtu s' l' (h ++ [.below b]) :=
    { kept := hkept'
      clock_inv := hClk'
      host_queue := hQ'
      witness := ⟨cs', hR', hRows', hNb', hDue'⟩
      only_logged := by
        rw [hhost_eq]
        exact hrel.only_logged.append (OnlyLogged.arrival (by rcases hact_stay with a | a | a <;> simp [a]))
      opened := by
        rw [hhost_eq]
        exact hrel.opened.append (NoOpenOrTimer.conn (by intro _ _ _ _ equal; cases equal)) }
  -- `OnTime`
  have honTime : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) := by
    rw [← hnow1_clk]
    intro hrec
    obtain ⟨hack_l, hfin_l, hlive_l⟩ :=
      TcpLayerTopRecoverable.ackDeadlines_and_live_of_rel_recoverable hClk hR hRows hclk_le hrec
    have haf_inc' := ack_and_fin_snoc_tw_stay (es := es)
      (hack_l nmId hrmi.in_names inc hinc_mem) (hlive_l i row inc hact) hrs hdone hxt
    refine TcpLayerTopRecoverable.recoverable_of_rel_at hClk' hQ' hR' hRows' (le_refl _) ?_ ?_ ?_ hIcmp'
      (pathAndReceiveOk_append (TcpLayerTopRecoverable.pathAndReceiveOk_of_recoverable hrec) quietEs receiveEs)
    · intro n hn c0 hc0
      by_cases hnn : n = nmId
      · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc0
        rcases hc0 with hpre | rfl
        · exact TcpLayerTopRecoverable.ackDeadlinesOkCalls_append_right
            (hack_l nmId hrmi.in_names c0 (by rw [hcs_eq]; exact List.mem_append_left _ hpre))
        · rw [hinc'_proto]; exact haf_inc'.1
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
        · exfalso; exact hna' ⟨i, c', hslot_i', (by rw [hstay.state]; intro h0; cases h0), hid_c',
            (by rw [hid_c'] at hrmi'; exact hrmi')⟩
      · have hc0_old : c0 ∈ cs n := by rw [hcs'_ne n hnn] at hc0; exact hc0
        have hend0 : ended c0.proto = true := (hRows'.closed_inc_ended n hn c0 hc0 hna').1
        have hna0 : ¬ ActiveRowOwns deviceMtu mem laws s l n c0 := by
          rintro ⟨_, _, _, _, _, hr0⟩; rw [hr0.not_ended] at hend0; cases hend0
        exact TcpLayerTopRecoverable.finishedAckOkCalls_append_right (hfin_l n (hnames_sub n hn) c0 hc0_old hna0)
    · intro j r' c0 hact' idx rx hri hna
      rcases hact_back j r' c0 hact' with ⟨rfl, rfl, rfl, _⟩ | ⟨_, _, hact0⟩
      · rw [hinc'_proto] at hri hna ⊢; rw [hid_c']; exact haf_inc'.2 idx rx hri hna
      · rcases hlive_l j r' c0 hact0 idx rx hri hna with
          ⟨k, tx, hik, hk, htime, hacks⟩ | hlt_t | hdef
        · exact Or.inl ⟨k, tx, hik, hk, htime.imp id TcpLayerTopRecoverable.ackDeferredBelow_append_right, hacks⟩
        · exact Or.inr (Or.inl hlt_t)
        · exact Or.inr (Or.inr (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef))
  refine ⟨s', es, harr, hrel', ⟨cs', hR', hRows', hNb', hDue', fun hold => ?_⟩, ?_, honTime⟩
  · have hnow_le : row.now.val ≤ now1.val := Nat.le_trans (hClk.row_now_le i row hslot) hclk_le
    have hchal : c'.challenge = row.challenge ∨
        (c'.challenge.window_ms.val ≤ c'.now.val ∧
          ∀ (rb : Usize) (k : Std.Array U8 32#usize), c'.challenge.count.val ≤
            TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb deviceMtu k) inc.agreed
              (entries inc.log ++ [.received x m]) c'.challenge.window_ms.val) := by
      rcases hstay.challenge_write with hsame | ⟨c0, hch0, _, hnow0, hwin, hcnt, hans⟩
      · exact Or.inl hsame
      · right
        have hreads : TcpLayerTopRowReads.RowReads deviceMtu row inc := ((hold.records i row hslot).last inc hact.2.2.1).2.1
        obtain ⟨hw0, hc0⟩ := hreads.challenge_sync h4t
        have hch0' : c0.incarnation.challenge = row.incarnation.challenge := hch0
        have hw0' : c0.incarnation.challenge.window_ms.val ≤ c0.now.val := by
          rw [hch0', hnow0]
          exact Nat.le_trans hw0 hnow_le
        have hwrite := fun (rb : Usize) (k : Std.Array U8 32#usize) =>
          TcpLayerTopCloseArriveSyncSpec.challenge_window_count_of_write
            (lcfg := tcpLocalConfigOf rb deviceMtu k) (a := inc.agreed) (tr := entries inc.log) (x := x) (m := m)
            (c := c0) (ch := c'.incarnation.challenge)
            (by rw [hxt, hnow0]) hw0' (by rw [hch0']; exact hc0 rb k) hwin hcnt
            (fun hav => hans hav rb k)
        refine ⟨?_, fun rb k => (hwrite rb k).2⟩
        have hw1 := (hwrite config.receive_bytes key).1
        rw [hnow0] at hw1
        rw [hstay.now]
        exact hw1
    exact TcpLayerTopRowsInvPlusClose.recordsInv_tw_stay hold hcnt_f hget_fne hslot hget_fi hcs_eq
      hcs'_nm hcs'_ne htw hstay
      (TcpLayerTopRowsInvPlusClose.established_of_timeWait_row hR hRows hNb hact htw)
      huna_max hiss_lt hsnd_una hsnd_nxt
      ((sndState_snoc_tw (by rw [hsnd_iss]; rfl) huna_nxt_p hnsyn_i).2.1.trans hsnd_una)
      hnow_le (Nat.le_of_eq (by rw [hstay.last_send]))
      (fun hm => by rw [ecnMayMark_snoc_tw_settled hnsyn hsettled]; exact hm) hchal
  intro y hy t' ht'
  rw [List.mem_singleton] at hy; subst hy
  simp only [tcpHostForm, HostCalls.form, CallsEv.time, HostEv.time, xTag,
    TcpProtoSpec.Ev.time, Entry.time, hxt, Option.some.injEq] at ht'
  show t' = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
  rw [← hnow1_clk]; exact ht'.symm

#print axioms finish_tw_stay

end TcpLayerTopCloseArriveTimeWait
