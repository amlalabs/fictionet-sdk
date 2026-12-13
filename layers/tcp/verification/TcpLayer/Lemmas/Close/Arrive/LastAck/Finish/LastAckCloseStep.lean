import TcpLayer.Lemmas.Data.General.Go.Reads
import TcpLayer.Lemmas.Timers.Tick.Reads.QuietTags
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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.LastAck.Burst
import TcpLayer.Lemmas.Close.Arrive.LastAck.Log
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Helpers.SlotWfOtherSlot
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Close.Log
import TcpLayer.Lemmas.Close.Reopen.HostReadsEntriesEndsMatchPair
import TcpLayer.Lemmas.Close.User.Rfc.ValidTraceUntimedSnocAbortRst
import TcpLayer.Lemmas.Data.Rfc.HostRx.HostReadsSnocConnReceived
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.EndpointFinish.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Recoverable.OnTime.OnTimeOfRelSameHost
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Recoverable.Step
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.Frame.Rows.Parts
import TcpLayer.Effect.Conn.TimersNone
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseLog TcpLayerTopCloseFrame
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseHelpers TcpLayerTopCloseReopen
open TcpLayerTopCloseArriveLastAckLog TcpLayerTopCloseArriveLastAckBurst

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveLastAckFinish

variable {cookies : Option TcpProtoSpec.Cookie.Tag}

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- **LAST-ACK -> CLOSED, the host step** (RFC 9293 §3.10.7.4): on a
LAST-ACK row whose arrival's ACK acknowledges our FIN, the host that holds
the closed row, the call's clock and the pending report keeps `TcpTopRel`
with the burst's events, all at the call's clock and on time. -/
theorem lastAck_close_step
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
    {rsE : List (Entry Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hNb : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hact : ActiveRowInc deviceMtu mem laws s cs l i row inc)
    (hcs_eq : cs (slotRecordId i row) = pre ++ [inc])
    (hla : row.state = conn.State.LastAck)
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
    (hcnt_f : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows_final =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hget_fi : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final i = ok (some c'))
    (hget_fne : ∀ j, j ≠ i → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hxt : x.t = now1.val) (hxb : x.bytes = tcpOcts bytes.val)
    (hxarr : x.arrival = dgArrival dg net segSpec)
    (hact_proc : x.d.action = .process)
    (hnd : Lookup.discardsIngress x.arrival = false)
    (hrs : receiveState inc.agreed inc.proto = some rs) (hdone : rs.finDone = true)
    (_hiss1 : (sndState inc.agreed (inc.proto ++ [.received x])).iss = (sndState inc.agreed inc.proto).iss)
    (hend1 : ended (inc.proto ++ [.received x]) = false)
    (hnrst1 : awaitingRstClose (inc.proto ++ [.received x]) = false)
    (hpab1 : pendingAbort inc.agreed (inc.proto ++ [.received x]) = false)
    (hla1 : lastAck inc.agreed (inc.proto ++ [.received x]) = true)
    (hfa1 : ourFinAcked inc.agreed (inc.proto ++ [.received x]) = true)
    (htw1 : timeWait inc.agreed (inc.proto ++ [.received x]) = false)
    (hws1 : crossingSyns (inc.proto ++ [.received x]) = false →
      (∀ s1 ∈ ourSyns (inc.proto ++ [.received x]), ∀ s2 ∈ ourSyns (inc.proto ++ [.received x]),
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
      (∀ s1 ∈ peerSyns (inc.proto ++ [.received x]), ∀ s2 ∈ peerSyns (inc.proto ++ [.received x]),
        s1.wsValues.isEmpty = s2.wsValues.isEmpty))
    (hrsE : ∀ e ∈ rsE, IsAckReact e ∧ e.time = x.t)
    (htrk : ∀ k, k ≤ rsE.length →
      EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key (netSwap (TcpSegmentRfc.netOf net)) 0
        tcpEndpointConfig inc.agreed
        (entries inc.log ++ .received x { localAddress := toAddr dst, ipOptions := [] } :: rsE.take k)
        inc.start.isReopened
        (hostStaleOffer (toHostLog l) cs (slotRecordId i row) inc)
        (hostHandedOff (toHostLog l) cs (slotRecordId i row) inc) (inc.own.any Ev.isRebuilt))
    (hno1 : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ .received x { localAddress := toAddr dst, ipOptions := [] } :: rsE)
      inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt))
    (hclose : LastAckCloseRel laws config deviceMtu i row c' now1) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ es, TcpTopRel mem laws config key cookieKey deviceMtu
        { s with clock := now1, rows := rows_final, reports_owed := true } (l ++ es) (h ++ [.below b]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
      -- the step's witness, the other records unchanged (for `lastAck_close_recordsStep`)
      ∃ cs', HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
          (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
        RowsInv mem laws config key cookieKey deviceMtu { s with clock := now1, rows := rows_final, reports_owed := true }
          cs' (l ++ es) ∧
        NotBeforeInv deviceMtu mem laws { s with clock := now1, rows := rows_final, reports_owed := true }
          cs' (l ++ es) ∧
        DueInv deviceMtu mem laws { s with clock := now1, rows := rows_final, reports_owed := true }
          cs' (l ++ es) ∧
        ∀ n, n ≠ slotRecordId i row → cs' n = cs n := by
  intro _
  let s' : Tcp M Bf Rn Rw Ow := { s with clock := now1, rows := rows_final, reports_owed := true }
  let net' := netSwap (TcpSegmentRfc.netOf net)
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [] }
  let nmId : Nat := slotRecordId i row
  let e1 : Ev Msg := .entry (.received x m)
  let x1 : Tagged Msg := { pair := some inc.pair, opens := none, ev := e1 }
  let ec : Ev Msg := .entry (.wire (.closed x.t .finished))
  let xc : Tagged Msg := reactTag (.wire (.closed x.t .finished))
  let er : Ev Msg := .entry (.report x.t .closedNormally)
  let xr : Tagged Msg := { pair := none, opens := none, ev := er }
  let qs : List (Entry Msg) := rsE ++ [.wire (.closed x.t .finished)]
  let es : List (CallsEv Msg) :=
    ((x1 :: qs.map reactTag).map fun y => CallsEv.host (HostEv.conn nmId y)) ++
      [.queueReport nmId x.t .closedNormally]
  let xs : List (Tagged Msg) := (x1 :: qs.map reactTag) ++ [xr]
  let l' : List (CallsEv Msg) := l ++ es
  let inc1 : Inc Msg := TcpLayerTopRecoverable.extendLast inc e1
  let cs1 : Nat → List (Inc Msg) := TcpLayerTopRecoverable.csSnoc cs nmId pre inc e1
  let incR : Inc Msg := reactExtend inc1 rsE
  let cs2 : Nat → List (Inc Msg) := fun n => if n = nmId then pre ++ [incR] else cs1 n
  let incC : Inc Msg := TcpLayerTopRecoverable.extendLast incR ec
  let cs3 : Nat → List (Inc Msg) := TcpLayerTopRecoverable.csSnoc cs2 nmId pre incR ec
  let incF : Inc Msg := TcpLayerTopRecoverable.extendLast incC er
  let cs' : Nat → List (Inc Msg) := TcpLayerTopRecoverable.csSnoc cs3 nmId pre incC er
  have hClk := hrel.clock_inv
  have hQ := hrel.host_queue
  have hslot := hact.1
  have hrmi := hact.2.2.2
  have hinc_mem : inc ∈ cs nmId := by rw [hcs_eq]; simp
  obtain ⟨net0, hnet0_p, hev_inc, -⟩ := (hR.1 nmId hrmi.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have hnet0_eq : net0 = net' := by rw [hnet_pair] at hnet0_p; exact (Option.some.inj hnet0_p).symm
  subst hnet0_eq
  have hrsE' : ∀ e ∈ rsE, IsAckReact e := fun e he => (hrsE e he).1
  -- the record's logs and protocol logs
  have hinc1_ent : entries inc1.log = entries inc.log ++ [.received x m] :=
    entries_extendLast_entry inc (.received x m)
  have hinc1_proto : inc1.proto = inc.proto ++ [.received x] := by
    show proj (entries inc1.log) = _
    rw [hinc1_ent]; simp [proj, List.filterMap_append, Entry.event?]; rfl
  have hincR_ent : entries incR.log = entries inc.log ++ .received x m :: rsE := by
    rw [entries_reactExtend, hinc1_ent]; simp
  have hincR_proto : incR.proto = inc.proto ++ [.received x] := by
    rw [proto_reactExtend inc1 rsE hrsE', hinc1_proto]
  have hprojR : proj (entries inc.log ++ .received x m :: rsE) = inc.proto ++ [.received x] := by
    rw [← hincR_ent]; exact hincR_proto
  have hincC_ent : entries incC.log =
      (entries inc.log ++ .received x m :: rsE) ++ [.wire (.closed x.t .finished)] := by
    rw [entries_extendLast_entry, hincR_ent]
  have hincC_proto : incC.proto = (inc.proto ++ [.received x]) ++ [.closed x.t .finished] := by
    show proj (entries incC.log) = _
    rw [hincC_ent, TcpLayerTopHandshakeReclaim.proj_snoc_closed, hprojR]
  have hincF_ent : entries incF.log =
      (entries inc.log ++ .received x m :: rsE) ++ [.wire (.closed x.t .finished)] ++
        [.report x.t .closedNormally] := by
    rw [entries_extendLast_entry, hincC_ent]
  have hincF_proto : incF.proto = (inc.proto ++ [.received x]) ++ [.closed x.t .finished] := by
    show proj (entries incF.log) = _
    rw [hincF_ent, TcpLayerTopCloseUserRfc.proj_snoc_report, TcpLayerTopHandshakeReclaim.proj_snoc_closed, hprojR]
  -- times
  have hhost_le : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ x.t := fun e he ta hta =>
    by rw [hxt]; exact Nat.le_trans (hClk.host_time_le e he ta hta) hclk_le
  have htr_le : ∀ e ∈ entries inc.log, e.time ≤ x.t :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads hR hhost_le hrmi.in_names inc hinc_mem
  have htimesR : ∀ y ∈ entries inc.log ++ .received x m :: rsE, y.time ≤ x.t := by
    intro y hy
    rcases List.mem_append.mp hy with h0 | h0
    · exact htr_le y h0
    · rcases List.mem_cons.mp h0 with rfl | h1
      · exact le_refl _
      · exact le_of_eq (hrsE y h1).2
  have hxs : x.seg = segSpec := by unfold Rx.seg; rw [hxarr]; rfl
  have hrec_nm := hR.1 nmId hrmi.in_names
  have hlen_sub : (subLog nmId (toHostLog l)).length = TcpLayerTopRecoverable.total pre + inc.own.length := by
    have hflat := hrec_nm.ownEvents; rw [hcs_eq] at hflat
    have := congrArg List.length hflat; simp only [List.length_map] at this
    rw [this]; simp [TcpLayerTopRecoverable.total]
  have hcur_nm : current (pre ++ [inc]) (TcpLayerTopRecoverable.total pre + inc.own.length) =
      some (inc, inc.log) :=
    TcpLayerTopRecoverable.current_last inc pre
  have hph_sync : phase inc.agreed inc.proto = .synchronized := by
    have := hrmi.phase_eq; unfold rowPhase at this; rw [hla] at this; exact this
  have hph_ne_start : (phase inc.agreed inc.proto == .start) = false := by rw [hph_sync]; rfl
  have hrecAt_nm : recordAt cs (toHostLog l) nmId = ⟨[inc.pair], []⟩ := by
    unfold recordAt stateOf; rw [hcs_eq, hlen_sub, hcur_nm]; dsimp only
    rw [show proj (entries inc.log) = inc.proto from rfl, hrmi.not_ended, hph_ne_start]; rfl
  have hdisp1 : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair) :=
    ⟨hnd, rfl, List.mem_flatMap.mpr ⟨nmId, hrmi.in_names, by rw [hrecAt_nm]; simp⟩⟩
  let L2 : List (HostEv Msg) :=
    (toHostLog l ++ [HostEv.conn nmId x1]) ++ rsE.map (fun e => HostEv.conn nmId (reactTag e))
  have traceBefore : ∀ net0, network inc.pair = some net0 →
      EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net0 0 tcpEndpointConfig
        inc.agreed (entries inc.log ++ .received x m :: rsE) inc.start.isReopened
        (hostStaleOffer (toHostLog l) cs nmId inc) (hostHandedOff (toHostLog l) cs nmId inc) (inc.own.any Ev.isRebuilt) := by
    intro net0 hnet0
    rw [hnet_pair] at hnet0
    obtain rfl := Option.some.inj hnet0
    have trace := htrk rsE.length (le_refl _)
    rwa [List.take_of_length_le (le_refl _)] at trace
  have hR2 : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig L2 cs2 (tcpCookieTags cookieKey) := by
    have restEq : toHostLog (rsE.map (fun e => CallsEv.host (HostEv.conn nmId (reactTag e)))) =
        rsE.map (fun e => HostEv.conn nmId (reactTag e)) := by
      have same := toHostLog_map_host nmId (rsE.map reactTag)
      simpa only [List.map_map, Function.comp_def] using same
    have burst := TcpLayerTopDataGeneralGoReads.hostReads_proc_burst
      (rest := rsE.map fun e => CallsEv.host (HostEv.conn nmId (reactTag e))) (es := rsE)
      hR hrmi.in_names hcs_eq hrmi.not_ended (by rw [hph_sync]; decide)
      hhost_le hact_proc (fun e he => ⟨by
        rcases hrsE' e he with hr | hc
        · exact Or.inl hr
        · exact Or.inr (Or.inr (Or.inl hc)), (hrsE e he).2⟩)
      (by rw [restEq]; rfl)
      ⟨by rw [hxs]; exact hloc_port, by rw [hxs]; exact hrem_port, hloc_a⟩
      hdisp1 hRows.handOffs_complete traceBefore
    have historyEq : Function.update cs nmId (pre ++ [TcpLayerTopDataGeneralGoLog.procInc inc (.received x m :: rsE)]) = cs2 := by
      funext n
      by_cases named : n = nmId
      · subst n
        simp [cs2, incR, inc1, e1, reactExtend, TcpLayerTopDataGeneralGoLog.procInc,
          TcpLayerTopRecoverable.extendLast, List.append_assoc]
      · simp [cs2, cs1, TcpLayerTopRecoverable.csSnoc, named]
    rw [historyEq] at burst
    rw [toHostLog_append] at burst
    change HostReads _ _ _ _
      (toHostLog l ++ (HostEv.conn nmId x1 ::
        toHostLog (rsE.map (fun e => CallsEv.host (HostEv.conn nmId (reactTag e)))))) _ _ at burst
    rw [restEq] at burst
    simpa [L2, List.append_assoc] using burst
  have hcs2_nm : cs2 nmId = pre ++ [incR] := by simp [cs2]
  have hnm2 : nmId ∈ names L2 := by
    rw [TcpLayerTopRecoverable.names_append, TcpLayerTopRecoverable.names_append]
    exact List.mem_append_left _ (List.mem_append_left _ hrmi.in_names)
  have hhost_le2 : ∀ e ∈ L2, ∀ ta, e.time = some ta → ta ≤ x.t := by
    intro e he ta hta
    rcases List.mem_append.mp he with h0 | h0
    · rcases List.mem_append.mp h0 with h0 | h0
      · exact hhost_le e h0 ta hta
      · obtain rfl := List.mem_singleton.mp h0
        simp [x1, e1, HostEv.time, Ev.time, Entry.time] at hta; omega
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp h0
      simp [reactTag, HostEv.time, Ev.time] at hta
      rw [← hta, (hrsE e' he').2]
  have complete2 : TcpLayerTopFrameToListen.HandOffsComplete L2 := by
    unfold L2
    refine TcpLayerTopFrameToListen.handOffsComplete_append_safe
      (TcpLayerTopFrameToListen.handOffsComplete_snoc_conn_ne hRows.handOffs_complete (x := x1)
        (fun _ same => by cases same)) ?_
    intro n y u member
    obtain ⟨e, he, eq⟩ := List.mem_map.mp member
    obtain rfl := (HostEv.conn.inj eq).2
    rcases hrsE' e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> intro same <;> cases same
  obtain ⟨net0, hn0, hownR, traceR⟩ := (hR2.1 nmId hnm2).incOk incR (by rw [hcs2_nm]; simp)
  have hn0eq : net0 = net' := Option.some.inj (hn0.symm.trans hnet_pair)
  subst net0
  have htrR : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net' 0 tcpEndpointConfig
      inc.agreed (entries inc.log ++ .received x m :: rsE) inc.start.isReopened
      (hostStaleOffer L2 cs2 nmId incR) (hostHandedOff L2 cs2 nmId incR) (incR.own.any Ev.isRebuilt) := by
    rw [hincR_ent] at traceR
    exact traceR
  have hno_abortR : (entries inc.log ++ .received x m :: rsE).any Entry.abortCall = false := by
    have hr : rsE.any Entry.abortCall = false := List.any_eq_false.mpr (fun e he => by
      rcases hrsE' e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [Entry.abortCall])
    rw [List.any_append, hrmi.no_abort_call, Bool.false_or, List.any_cons, hr]; rfl
  have hflagR : incR.own.any Ev.isRebuilt = inc.own.any Ev.isRebuilt := by
    simp [incR, inc1, e1, reactExtend, TcpLayerTopDataGeneralGoLog.procInc,
      TcpLayerTopRecoverable.extendLast, List.any_append, Ev.isRebuilt]
  obtain ⟨htrC, htrF, hnoF⟩ := lastAck_close_endpoint (t := x.t) htrR (by rw [hflagR]; exact hno1)
    hno_abortR htimesR
    (by rw [hprojR]; exact hend1) (by rw [hprojR]; exact hnrst1) (by rw [hprojR]; exact hpab1)
    (by rw [hprojR]; exact hla1) (by rw [hprojR]; exact hfa1) (by rw [hprojR]; exact htw1)
  have hendF : ended incF.proto = true := by
    rw [hincF_proto]; exact TcpLayerTopHandshakeReclaim.ended_snoc_closed _ _ _
  have hokF : incF.Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (hostStaleOffer L2 cs2 nmId incR) (hostHandedOff L2 cs2 nmId incR) := by
    refine ⟨net', hnet_pair, ?_, by rw [hincF_ent]; exact_flag htrF⟩
    intro ev hev
    simp only [incF, incC, TcpLayerTopRecoverable.extendLast, List.mem_append, List.mem_singleton] at hev
    rcases hev with (h0 | rfl) | rfl
    · exact hownR ev h0
    · trivial
    · trivial
  have hnsF : nextStart incF.toConn = .fresh := by
    have hp : incF.toConn.proto = (inc.proto ++ [.received x]) ++ [.closed x.t .finished] := hincF_proto
    unfold nextStart
    rw [hp, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
  have extendEq : TcpLayerTopTimersTickReads.extendMany incR [ec, er] = incF := by
    simp [TcpLayerTopTimersTickReads.extendMany, TcpLayerTopRecoverable.extendLast, incC, incF, List.append_assoc]
  have csEq : TcpLayerTopTimersTickReads.csAppend cs2 nmId pre incR [ec, er] = cs' := by
    funext n
    by_cases named : n = nmId
    · subst n; simp [TcpLayerTopTimersTickReads.csAppend, cs', cs3, TcpLayerTopRecoverable.csSnoc, extendEq]; rfl
    · simp [TcpLayerTopTimersTickReads.csAppend, cs', cs3, TcpLayerTopRecoverable.csSnoc, named]
  have hR4 : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      ((L2 ++ [HostEv.conn nmId xc]) ++ [HostEv.conn nmId xr]) cs' (tcpCookieTags cookieKey) := by
    rw [← csEq, List.append_assoc]
    exact TcpLayerTopTimersTickReads.hostReads_append_quiet_tags hR2 hnm2 hcs2_nm
      [xc, xr] [.wire (.closed x.t .finished), .report x.t .closedNormally] rfl hhost_le2
      (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> rfl)
      (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> trivial)
      (by intro u he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with eq | eq <;> cases eq)
      (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · exact tagOk_none incR.pair (.wire (.closed x.t .finished)) rfl rfl rfl
          · exact tagOk_none incR.pair (.report x.t .closedNormally) rfl rfl rfl)
      (by intro y hy _ _; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl <;> trivial)
      (by intro _; change nextStart (TcpLayerTopTimersTickReads.extendMany incR [ec, er]).toConn = .fresh; rw [extendEq]; exact hnsF)
      complete2
      (by intro u he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with eq | eq <;> cases eq)
      (by change (TcpLayerTopTimersTickReads.extendMany incR [ec, er]).Ok _ _ _ _ _ _; rw [extendEq]; exact hokF)
  have hhost_eq : toHostLog l' = toHostLog l ++ xs.map (HostEv.conn nmId) := by
    show toHostLog (l ++ es) = _
    rw [toHostLog_append, toHostLog_append, toHostLog_map_host, List.map_append]
    simp [toHostLog, xs, qs, xr, er]
  have hL4 : (L2 ++ [HostEv.conn nmId xc]) ++ [HostEv.conn nmId xr] =
      toHostLog l ++ xs.map (HostEv.conn nmId) := by
    simp [L2, xs, qs, xc, List.map_append, List.map_map, Function.comp_def, List.append_assoc]
  have hR' : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l') cs' (tcpCookieTags cookieKey) := by
    rw [hhost_eq, ← hL4]; exact hR4
  have hcs'_nm : cs' nmId = pre ++ [incF] := by simp [cs', TcpLayerTopRecoverable.csSnoc, incF]
  have hcs'_ne : ∀ n, n ≠ nmId → cs' n = cs n := fun n hn => by
    simp [cs', cs3, cs2, cs1, TcpLayerTopRecoverable.csSnoc, hn]
  -- slots and records
  have hnames_sub : ∀ n, n ∈ names (toHostLog l') → n ∈ names (toHostLog l) := by
    intro n hn
    rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
    rcases List.mem_append.mp hn with h0 | h0
    · exact h0
    · rw [mem_names_map_conn h0]; exact hrmi.in_names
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
    dsimp only [nmId]; unfold slotRecordId; rw [hclose.generation]
  have hne_nm_other : ∀ j (r : conn.Conn Bf Rn), j ≠ i → slotRecordId j r ≠ nmId := by
    intro j r hji heq; unfold slotRecordId nmId at heq
    exact hji (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj heq))
  have hact_back : ∀ j r' c0, ActiveRowInc deviceMtu mem laws s' cs' l' j r' c0 →
      j ≠ i ∧ slotRecordId j r' ≠ nmId ∧ ActiveRowInc deviceMtu mem laws s cs l j r' c0 := by
    intro j r' c0 ⟨hsl', hne_cl', hlast', hrmi'⟩
    rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨hji, hsl0⟩
    · exact absurd hclose.state hne_cl'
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
  have hes_t : ∀ e ∈ es, e.time = some x.t := by
    intro e he
    rcases List.mem_append.mp he with h0 | h0
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h0
      rcases List.mem_cons.mp hy with rfl | hy'
      · rfl
      · obtain ⟨e', he', rfl⟩ := List.mem_map.mp hy'
        rcases List.mem_append.mp he' with h1 | h1
        · simp [CallsEv.time, HostEv.time, reactTag, Ev.time, (hrsE e' h1).2]
        · rw [List.mem_singleton] at h1; subst h1; rfl
    · rw [List.mem_singleton] at h0; subst h0; rfl
  have hl_le : ∀ a ∈ l, ∀ ta, a.time = some ta → ta ≤ x.t := fun a ha ta hta => by
    have h0 := time_le_latest (cookieKey := cookieKey) (deviceMtu := deviceMtu) config.receive_bytes key l a ha ta hta
    rw [← hClk.clock_eq] at h0; omega
  have hnd' : NonDecreasing l' := nonDecreasing_append_at hClk.non_decreasing hl_le hes_t
  have hlat_l' : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l' = now1.val := by
    rw [TcpLayerTopCloseLog.latest_append,
      latest_all_at config.receive_bytes key es (by simp [es]) hes_t, ← hClk.clock_eq]
    omega
  have hhost_le3 : ∀ e ∈ L2 ++ [HostEv.conn nmId xc], ∀ ta, e.time = some ta → ta ≤ x.t := by
    intro e he ta hta
    rw [List.mem_append, List.mem_singleton] at he
    rcases he with h0 | rfl
    · exact hhost_le2 e h0 ta hta
    · simp [xc, reactTag, HostEv.time, Ev.time, Entry.time, Event.time] at hta; omega
  have hhost_le' : ∀ e ∈ toHostLog l', ∀ ta, e.time = some ta → ta ≤ now1.val := by
    intro e he ta hta
    rw [hhost_eq, ← hL4, List.mem_append, List.mem_singleton] at he
    rcases he with h0 | rfl
    · rw [← hxt]; exact hhost_le3 e h0 ta hta
    · simp [xr, er, HostEv.time, Ev.time, Entry.time] at hta; omega
  have hClk' : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s' l' := by
    refine hClk.frame [.log, .clock, .rows] ?_ ?_
    · clock_same
    · clock_rest
      case clock_lt_far => show now1.val < seq.FAR.val; rw [hnow1_clk]; exact hClk.call_lt_far now
      case non_decreasing => exact hnd'
      case clock_eq => exact hlat_l'.symm
      case host_time_le => exact hhost_le'
      case row_now_le =>
        intro j r' hsl'
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · exact hclose.now_le
        · exact Nat.le_trans (hClk.row_now_le j r' hsl0) hclk_le
      case row_ecn_hold_clock =>
        intro j r' hsl'
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, previous⟩
        · exact EcnHoldClock.of_closed hclose.state
        · exact (hClk.row_ecn_hold_clock j r' previous).clock_mono hclk_le
      case row_fresh_isn =>
        intro j r' hsl'
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, previous⟩
        · exact FreshIsnClock.of_closed hclose.state
        · exact (hClk.row_fresh_isn j r' previous).clock_mono hclk_le
  -- `HostQueueInv`
  have hrow_get : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row) := by
    obtain ⟨_, _, _, hr⟩ := hslot; exact hr
  have hne_cl : row.state ≠ conn.State.Closed := by rw [hla]; intro h0; cases h0
  have hQ' : HostQueueInv mem laws s' l' := by
    obtain ⟨ost, host, hlen, hk1, hnd, hab1, hab2⟩ := hQ.owed_match
    obtain ⟨prs, hprs, hpnd, hp1, hp2⟩ := hQ.pending_reports_match
    have howed_l' : owedState l' = some ost := by
      unfold owedState at host ⊢
      rw [show l' = l ++ es from rfl, owedFrom_append, host]
      show owedFrom ost (((x1 :: qs.map reactTag).map fun y => CallsEv.host (HostEv.conn nmId y)) ++
          [CallsEv.queueReport nmId x.t .closedNormally]) = some ost
      rw [owedFrom_append, owedFrom_map_host]
      simp [owedFrom, HostCalls.owedStep]
    have hprs' : pendingReports l' = some (prs ++ [(nmId, .closedNormally)]) := by
      unfold pendingReports at hprs ⊢
      rw [show l' = l ++ es from rfl, pendingReportsFrom_append, hprs]
      show pendingReportsFrom prs (((x1 :: qs.map reactTag).map fun y => CallsEv.host (HostEv.conn nmId y)) ++
          [CallsEv.queueReport nmId x.t .closedNormally]) = some (prs ++ [(nmId, .closedNormally)])
      rw [pendingReportsFrom_append, reportsFrom_map_host]
      simp [pendingReportsFrom, reportsStep, upsertReport_closedNormally]
    have hcl_none : row.reports.close = conn.CloseReport.None := hRows.live_no_close_report i row hslot hne_cl
    have hrpr_c' : rowPendingReports c' = .closedNormally :: rowPendingReports row := by
      unfold rowPendingReports; rw [hclose.reports]; simp [hcl_none]
    have hnot_mem_prs : (nmId, Report.closedNormally) ∉ prs := by
      intro hmem
      obtain ⟨j, rj, hslj, hidj, hrj⟩ := (hp2 nmId .closedNormally).mp hmem
      by_cases hji : j = i
      · subst hji; obtain ⟨_, _, _, hr0⟩ := hslj
        rw [hrow_get] at hr0; obtain rfl := Option.some.inj (Result.ok_injective hr0)
        unfold rowPendingReports at hrj; simp [hcl_none] at hrj
      · exact hne_nm_other j rj hji hidj
    refine
      { owed_match := ⟨ost, howed_l', hlen, hk1, hnd, ?_, ?_⟩
        deferred_rows_sync := ?_, deferred_row_logged := ?_, deferred_tw_live := ?_,
        deferred_owed_imp := hQ.deferred_owed_imp, deferred_mask_bits := hQ.deferred_mask_bits,
        deferred_at_far := hQ.deferred_at_far,
        reports_owed_sound := (fun h0 => by cases h0),
        advice_owed_sound := ?_,
        pending_reports_match := ⟨prs ++ [(nmId, .closedNormally)], hprs',
          List.nodup_append.mpr ⟨hpnd, List.nodup_singleton _, fun a ha b hb => by
            simp only [List.mem_singleton] at hb; subst hb; intro heq; subst heq; exact hnot_mem_prs ha⟩,
          ?_, ?_⟩ }
    · intro nm entry hmem
      obtain ⟨j, r, ends0, seqNo, tos, hop, tsp, tsv, tse, hsl0, hid0, hre0, hm0⟩ := hab1 nm entry hmem
      by_cases hji : j = i
      · subst hji; obtain ⟨_, _, _, hr0⟩ := hsl0
        rw [hrow_get] at hr0; obtain rfl := Option.some.inj (Result.ok_injective hr0)
        rw [hRows.live_no_reset j row hslot hne_cl] at hre0; cases hre0
      · exact ⟨j, r, ends0, seqNo, tos, hop, tsp, tsv, tse, hslot_other_fwd j r hji hsl0, hid0, hre0, hm0⟩
    · intro j r' ends0 seqNo tos hop tsp tsv tse hsl' hre'
      rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
      · rw [hclose.reset] at hre'; cases hre'
      · exact hab2 j r' ends0 seqNo tos hop tsp tsv tse hsl0 hre'
    · rintro ⟨j, r', hsl', hst', hdef'⟩
      rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
      · exact absurd hclose.state hst'
      · exact hQ.deferred_rows_sync ⟨j, r', hsl0, hst', hdef'⟩
    · intro j r' hsl' hst' hdef'
      rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
      · exact absurd hclose.state hst'
      · exact List.mem_append_left _ (hQ.deferred_row_logged j r' hsl0 hst' hdef')
    · intro j r' hsl' hst' hdef'
      rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
      · exact absurd hclose.state hst'
      · deferred_tw (hQ.deferred_tw_live j r' hsl0 hst' hdef')
    · intro hadv j r' hsl'
      rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
      · exact hclose.advice (hQ.advice_owed_sound hadv j row hslot)
      · exact hQ.advice_owed_sound hadv j r' hsl0
    · intro j r' hsl'
      rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
      · rw [hclose.reports, hrpr_c']; simp
      · exact hp1 j r' hsl0
    · intro nm rr; rw [List.mem_append, List.mem_singleton, hp2]; constructor
      · rintro (⟨j, r, hsl0, hid0, hin⟩ | heq)
        · by_cases hji : j = i
          · subst hji; obtain ⟨_, _, _, hr0⟩ := hsl0
            rw [hrow_get] at hr0; obtain rfl := Option.some.inj (Result.ok_injective hr0)
            exact ⟨j, c', hslot_i', hid_c'.trans hid0, by rw [hrpr_c']; exact List.mem_cons_of_mem _ hin⟩
          · exact ⟨j, r, hslot_other_fwd j r hji hsl0, hid0, hin⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact ⟨i, c', hslot_i', hid_c', by rw [hrpr_c']; exact List.mem_cons_self ..⟩
      · rintro ⟨j, r', hsl', hid', hin⟩
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · rw [hrpr_c', List.mem_cons] at hin
          rcases hin with rfl | hin0
          · exact Or.inr (Prod.ext (hid'.symm.trans hid_c') rfl)
          · exact Or.inl ⟨j, row, hslot, hid_c'.symm.trans hid', hin0⟩
        · exact Or.inl ⟨j, r', hsl0, hid', hin⟩
  -- `RowsInv`
  have hreop' : ∀ nm ∈ names (toHostLog l'), ∀ inc0 ∈ cs' nm,
      ∀ y0 m0, (inc0.start = .reopened ∧
        inc0.carried.getLast? = some (.entry (.received y0 m0))) → y0.d.queued = [] ∧ y0.seg.header.flags.fin = false := by
    intro nm hnm inc0 hinc0 y0 m0 hcar
    by_cases hnn : nm = nmId
    · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hinc0
      rcases hinc0 with hpre | rfl
      · exact hRows.reopen_no_syn_data _ hrmi.in_names inc0 (by rw [hcs_eq]; exact List.mem_append_left _ hpre) y0 m0 hcar
      · exact hRows.reopen_no_syn_data _ hrmi.in_names inc hinc_mem y0 m0 hcar
    · rw [hcs'_ne nm hnn] at hinc0
      exact hRows.reopen_no_syn_data nm (hnames_sub nm hnm) inc0 hinc0 y0 m0 hcar
  have hall_ws' : ∀ nm ∈ names (toHostLog l'), ∀ inc0 ∈ cs' nm,
      crossingSyns inc0.proto = false →
      (∀ s1 ∈ ourSyns inc0.proto, ∀ s2 ∈ ourSyns inc0.proto, s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
      (∀ s1 ∈ peerSyns inc0.proto, ∀ s2 ∈ peerSyns inc0.proto, s1.wsValues.isEmpty = s2.wsValues.isEmpty) := by
    intro nm hnm inc0 hinc0 hnc
    by_cases hnn : nm = nmId
    · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hinc0
      rcases hinc0 with hpre | rfl
      · exact hRows.all_syns_ws _ hrmi.in_names inc0 (by rw [hcs_eq]; exact List.mem_append_left _ hpre) hnc
      · have hos : ourSyns incF.proto = ourSyns (inc.proto ++ [.received x]) := by
          rw [hincF_proto, TcpLayerTopHandshakeReclaim.ourSyns_snoc_closed]
        have hps : peerSyns incF.proto = peerSyns (inc.proto ++ [.received x]) := by
          rw [hincF_proto, peerSyns_snoc_closed]
        have hcr : crossingSyns incF.proto = crossingSyns (inc.proto ++ [.received x]) := by
          unfold crossingSyns; rw [hos, hincF_proto, TcpLayerTopHandshakeReclaim.rxs_snoc_closed]
        rw [hcr] at hnc; rw [hos, hps]; exact hws1 hnc
    · rw [hcs'_ne nm hnn] at hinc0
      exact hRows.all_syns_ws nm (hnames_sub nm hnm) inc0 hinc0 hnc
  have hls' : ∀ nm ∈ names (toHostLog l'), ∀ inc0 ∈ cs' nm,
      nextStart inc0.toConn = .listen →
        proj (entries (startPrefix inc0.agreed inc0.log)) = [] := by
    intro nm hnm inc0 hinc0 hns
    by_cases hnn : nm = nmId
    · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hinc0
      rcases hinc0 with hpre | rfl
      · exact hRows.listen_start_clean _ hrmi.in_names inc0
          (by rw [hcs_eq]; exact List.mem_append_left _ hpre) hns
      · rw [hnsF] at hns; cases hns
    · rw [hcs'_ne nm hnn] at hinc0
      exact hRows.listen_start_clean nm (hnames_sub nm hnm) inc0 hinc0 hns
  have ordinary : ∀ n y u, HostEv.conn n y ∈ toHostLog es →
      y.ev ≠ .entry (.wire (.closed u .handOff)) := by
    intro n y u member
    have suffix : toHostLog es = xs.map (HostEv.conn nmId) := by
      have eq := hhost_eq
      change toHostLog (l ++ es) = _ at eq
      rw [toHostLog_append] at eq
      exact List.append_cancel_left eq
    rw [suffix] at member
    obtain ⟨tg, mem, eq⟩ := List.mem_map.mp member
    obtain rfl := (HostEv.conn.inj eq).2
    simp only [xs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with (rfl | mem) | rfl
    · intro same; cases same
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp mem
      rcases List.mem_append.mp he with react | closed
      · rcases hrsE' e react with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> intro same <;> cases same
      · obtain rfl := List.mem_singleton.mp closed
        intro same; cases same
    · intro same; cases same
  have currentFrame (i n : Nat) :
      (current (cs' n) (subLog n ((toHostLog l).take i)).length).map TcpLayerTopRecoverable.key =
      (current (cs n) (subLog n ((toHostLog l).take i)).length).map TcpLayerTopRecoverable.key := by
    by_cases selected : n = nmId
    · subst n
      have extended : TcpLayerTopTimersTickReads.extendMany inc (e1 :: (rsE.map Ev.entry) ++ [ec, er]) = incF := by
        simp [TcpLayerTopTimersTickReads.extendMany, TcpLayerTopRecoverable.extendLast,
          inc1, incR, incC, incF, reactExtend, List.append_assoc]
      rw [hcs'_nm, hcs_eq, ← extended]
      apply TcpLayerTopTimersTickReads.current_key_extendMany
      have length := congrArg List.length (hR.1 nmId hrmi.in_names).ownEvents
      rw [hcs_eq] at length
      have size : (subLog nmId (toHostLog l)).length = TcpLayerTopRecoverable.total pre + inc.own.length := by
        simpa [TcpLayerTopRecoverable.total] using length
      rw [← size]
      exact TcpLayerTopRecoverable.subLog_take_length_le nmId (toHostLog l) i
    · rw [hcs'_ne n selected]
  have complete : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog (l ++ es)) :=
    (toHostLog_append l es).symm ▸ TcpLayerTopFrameToListen.handOffsComplete_append_safe hRows.handOffs_complete ordinary
  have recipient : ∀ j rr c, ActiveRowInc deviceMtu mem laws s' cs' l' j rr c →
      rr.reopen.from_tw = true → hostHandedOff (toHostLog (l ++ es)) cs' (slotRecordId j rr) c = true := by
    intro j rr c active reopen
    obtain ⟨different, neName, old⟩ := hact_back j rr c active
    have same := hcs'_ne (slotRecordId j rr) neName
    rw [toHostLog_append, hostHandedOff_append_same same
      (fun i donor close t _ got closes _ =>
        TcpLayerTopFrameToListen.handOffRecipient_in_prefix hRows.handOffs_complete ordinary i donor close t got closes)
      (fun i n _ _ _ _ _ => TcpLayerTopRecoverable.handoffRead_eq_of_current_key (currentFrame i n))
      (fun i _ n _ => congrArg (·.listening)
        (TcpLayerTopRecoverable.stateOf_congr (awaitsAt n ((toHostLog l).take i)) (currentFrame i n)))
      c (same.symm ▸ List.mem_of_getLast? old.2.2.1)]
    exact hRows.handoff_recipient j rr c old reopen
  have floor : HandoffIsnFloor deviceMtu mem laws s' cs' l' := by
    apply TcpLayerTopRecoverable.handoffIsnFloor_append hRows.handoff_isn_floor
      hRows.handOffs_complete (toHostLog_append l es) ordinary currentFrame
    intro j rr c active k _ chosen
    obtain ⟨different, neName, old⟩ := hact_back j rr c active
    rw [hcs'_ne _ neName] at chosen
    exact ⟨j, rr, c, old, rfl, rfl, id, chosen⟩
  have hRows' : RowsInv mem laws config key cookieKey deviceMtu s' cs' l' :=
    (hRows.keep (complete := complete) (recipient := recipient) (floor := floor) (fun j g hg => by
        have hg0 := hnames_sub _ hg
        exact hg0)
    { count_ok := by obtain ⟨n, hn, hle⟩ := hRows.count_ok; exact ⟨n, by rw [hcnt_f]; exact hn, hle⟩
      rows := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨-, hsl0⟩
        · exact
            { cold_mask_sound := by
                  exact hclose.cold_sound
              live_no_reset := fun hst => by
                  exact absurd hclose.state hst
              live_no_close_report := fun hst => by
                  exact absurd hclose.state hst
              est_fin_none := fun established => by
                  rw [hclose.state] at established; cases established
              est_recv_fin := fun established => by
                  rw [hclose.state] at established; cases established
              rx_shift_eq := by
                  rw [hclose.recv_storage]; exact hRows.rx_shift_eq j row hslot
              retrans_limits_wf := by
                  rw [hclose.r2_syn_ms]; exact hRows.retrans_limits_wf j row hslot
              next_rtt_default := by
                  rw [hclose.next_rtt_config]; exact hRows.next_rtt_default j row hslot
              syn_una_iss_sync := fun hft => by
                  rw [hclose.state] at hft; cases hft
              ts_offset_sync := fun hft => by
                  rw [hclose.state] at hft; cases hft
              receive_shift_sync := fun hft => by
                  rw [hclose.state] at hft; cases hft
              pre_sync_clean := by
                  exact ⟨fun _ => hclose.recv_window, (fun h0 => by rw [hclose.state] at h0; cases h0),
                    (fun h0 => by rw [hclose.state] at h0; cases h0)⟩
              send_max_le_buf := fun hft => by
                  rw [hclose.state] at hft; cases hft }
        · exact hRows.rows j r' hsl0
      reopen_no_syn_data := hreop'
      all_syns_ws := hall_ws'
      listen_start_clean := hls'
      slot_wf := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨hji, hsl0⟩
        · exact hclose.slot_wf cs' l'
        · exact slotWf_other_slot (xs := xs) hji (fun _ _ => hne_nm_other j r' hji)
            hcs'_ne hhost_eq (hne_nm_other j r' hji) (hRows.slot_wf j r' hsl0)
      closed_inc_ended := fun nm hnm c0 hc0 hna' => by
        have hack_of_end : ended c0.proto = true →
            (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l'
                ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l') →
              AckDeadlinesOkCalls l' nm c0.agreed c0.proto ∧
              FinishedAckOkCalls l' nm c0.agreed c0.proto := fun hend hrec' =>
          closed_inc_ack_of_recoverable hR' (hreop' nm hnm)
            (hls' nm hnm)
            (hall_ws' nm hnm c0 hc0)
            (fun e he ta hta => by rw [hlat_l']; exact hClk'.host_time_le e he ta hta)
            hrec' hnm hc0 hend
        by_cases hnn : nm = nmId
        · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc0
          rcases hc0 with hpre | rfl
          · have hc0_old : c0 ∈ cs nmId := by rw [hcs_eq]; exact List.mem_append_left _ hpre
            have hna0 : ¬ ActiveRowOwns deviceMtu mem laws s l nmId c0 := by
              rintro ⟨_, _, _, _, _, hrmi0⟩
              have hlink := (hR.1 nmId hrmi.in_names).2.1; rw [hcs_eq] at hlink
              have hend0 := ended_pre_of_linked none pre inc hlink c0 hpre
              rw [hrmi0.not_ended] at hend0; cases hend0
            have hold := hRows.closed_inc_ended nmId hrmi.in_names c0 hc0_old hna0
            exact ⟨hold.1, hold.2.1, hack_of_end hold.1⟩
          · refine ⟨hendF, ⟨net', hnet_pair,
              by rw [hincF_proto]; exact TcpLayerTopHandshakeReclaim.owedReplies_snoc_closed _ _ _ _,
              by rw [hincF_proto]; exact TcpLayerTopHandshakeReclaim.pendingAbort_snoc_closed _ _ _ _,
              fun _ => hendF, by rw [hincF_ent]; exact (by exact_flag hnoF), fun _ => Or.inr hendF,
              fun _ => hendF, fun _ _ _ _ _ => Or.inr (Or.inr hendF),
              fun _ _ _ _ _ _ _ => Or.inr hendF⟩, hack_of_end hendF⟩
        · have hc0_old : c0 ∈ cs nm := by rw [hcs'_ne nm hnn] at hc0; exact hc0
          have hna0 : ¬ ActiveRowOwns deviceMtu mem laws s l nm c0 := by
            rintro ⟨j, r, hsl0, hst0, hid0, hrmi0⟩
            have hji : j ≠ i := by
              intro heq; subst heq; obtain ⟨_, _, _, hr0⟩ := hsl0
              rw [hrow_get] at hr0; obtain rfl := Option.some.inj (Result.ok_injective hr0)
              exact hnn hid0.symm
            exact hna' ⟨j, r, hslot_other_fwd j r hji hsl0, hst0, hid0,
              rmi_other_slot (xs := xs) hnn hhost_eq hrmi0⟩
          have hold := hRows.closed_inc_ended nm (hnames_sub nm hnm) c0 hc0_old hna0
          exact ⟨hold.1, hold.2.1, hack_of_end hold.1⟩
      unique_tcb := fun j1 j2 r1 r2 hne hsl1 hsl2 hft1 hft2 => by
        rcases hslot_back j1 r1 hsl1 with ⟨rfl, rfl⟩ | ⟨_, hsl10⟩ <;>
          rcases hslot_back j2 r2 hsl2 with ⟨rfl, rfl⟩ | ⟨_, hsl20⟩
        · exact absurd rfl hne
        · rw [hclose.state] at hft1; cases hft1
        · rw [hclose.state] at hft2; cases hft2
        · exact hRows.unique_tcb j1 j2 r1 r2 hne hsl10 hsl20 hft1 hft2
      reopen_saved_sync := fun j r' c0 hact' hftw' => by
        exact hRows.reopen_saved_sync j r' c0 (hact_back j r' c0 hact').2.2 hftw'  })
  -- `NotBeforeInv`
  have hNb' : NotBeforeInv deviceMtu mem laws s' cs' l' :=
    { rto_floor := fun j r' c0 hact' hne => hNb.rto_floor j r' c0 (hact_back j r' c0 hact').2.2 hne
      persist_floor := fun j r' c0 hact' hne => hNb.persist_floor j r' c0 (hact_back j r' c0 hact').2.2 hne
      persist_at_una := fun j r' c0 hact' =>
        (hNb.persist_at_una j r' c0 (hact_back j r' c0 hact').2.2).clock_mono hclk_le
      time_wait_exact := fun j r' c0 hact' htw' => hNb.time_wait_exact j r' c0 (hact_back j r' c0 hact').2.2 htw'
      time_wait_only := fun j r' hsl' hne_tw => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · exact ⟨by rw [hclose.timers]; rewrite [conn.Timers.NONE_eq]; rfl, hclose.reopen_tw_far⟩
        · exact hNb.time_wait_only j r' hsl0 hne_tw
      user_timeout_valid := fun j r' hsl' hne_ut => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · exact absurd hclose.user_timeout_at hne_ut
        · exact hNb.user_timeout_valid j r' hsl0 hne_ut
      idle_positive_and_eligible := fun j r' hsl' hne_id => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · rw [hclose.timers] at hne_id; simp [conn.Timers.NONE_eq] at hne_id
        · exact hNb.idle_positive_and_eligible j r' hsl0 hne_id
      idle_deadlines_exact := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · exact closed_idle_deadlines_exact hclose.state hclose.timers
            hclose.keep_alive_at hclose.user_timeout_at hclose.keep_alive_owed
        · exact hNb.idle_deadlines_exact j r' hsl0
      rtt_min_floor := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · rw [hclose.rtt_config]; exact hNb.rtt_min_floor j row hslot
        · exact hNb.rtt_min_floor j r' hsl0
      timers_wake_eq := fun j r' hsl' => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · rw [hclose.timers]; simp [conn.Timers.NONE_eq]
        · exact hNb.timers_wake_eq j r' hsl0 }
  -- `DueInv`
  have hDue' : DueInv deviceMtu mem laws s' cs' l' :=
    { owed_conn_replies := fun j r' c0 hact' hne =>
        owedHeld_mono (hDue.owed_conn_replies j r' c0 (hact_back j r' c0 hact').2.2 hne) hclk_le
      active_open_syn_due := fun j r' c0 hact' hss hnxt =>
        (hDue.active_open_syn_due j r' c0 (hact_back j r' c0 hact').2.2 hss hnxt).imp id (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => by show seq.FAR.val ≤ now1.val + _; omega)⟩)
      ack_deadline_armed := fun j r' c0 idx rx hact' hidx hna hnoack => by
        obtain ⟨h1, h2, h3, hdisj⟩ :=
          hDue.ack_deadline_armed j r' c0 idx rx (hact_back j r' c0 hact').2.2 hidx hna hnoack
        refine ⟨h1, h2, h3, ?_⟩
        rcases hdisj with ha | ⟨ha, hb, hd⟩ | hc
        · exact Or.inl ha
        · exact Or.inr (Or.inl ⟨ha, hb, hd.imp TcpLayerTopRecoverable.ackDeferredBelow_append_right
            (fun h0 => by show rx.t + ackDelayMs ≤ now1.val; omega)⟩)
        · exact Or.inr (Or.inr hc)
      unacked_rto_armed := fun j r' c0 t0 hact' heo => by
        obtain ⟨h1, hdisj⟩ := hDue.unacked_rto_armed j r' c0 t0 (hact_back j r' c0 hact').2.2 heo
        exact ⟨h1, hdisj.imp id (fun h2 => h2.imp id (fun progress => progress.clock_mono (by show s.clock.val ≤ now1.val; omega)))⟩
      unacked_retransmit_armed := fun j r' c0 hact' hlt =>
        (hDue.unacked_retransmit_armed j r' c0 (hact_back j r' c0 hact').2.2 hlt).imp id
          (fun h2 => h2.imp (fun progress => progress.clock_mono (by show s.clock.val ≤ now1.val; omega)) id)
      zwp_armed := fun j r' c0 b0 hact' hpw hbuf => by
        obtain ⟨h1, h2⟩ := hDue.zwp_armed j r' c0 b0 (hact_back j r' c0 hact').2.2 hpw hbuf
        exact ⟨fun h0 => (h1 h0).imp id (fun h' => h'.imp id (fun hz3 => hz3.imp id (fun progress => progress.clock_mono (by show s.clock.val ≤ now1.val; omega)))),
          fun h0 => (h2 h0).imp id (fun h' => h'.imp id (fun progress => progress.clock_mono (by show s.clock.val ≤ now1.val; omega)))⟩
      fin_queued_ready := fun j r' c0 hact' h1 h2 h3 hfree =>
        hDue.fin_queued_ready j r' c0 (hact_back j r' c0 hact').2.2 h1 h2 h3 hfree
      fin_queued_progress := fun j r' c0 hact' hfq =>
        (hDue.fin_queued_progress j r' c0 (hact_back j r' c0 hact').2.2 hfq).imp id
          (fun h' => h'.imp id (fun h'' => h''.imp id (fun h3 => by show seq.FAR.val ≤ now1.val + _; omega)))
      unsent_progress := fun j r' c0 hact' h4 hss hlen hum =>
        (hDue.unsent_progress j r' c0 (hact_back j r' c0 hact').2.2 h4 hss hlen hum).imp id
          (fun h' => h'.imp id (fun h3 => by show seq.FAR.val ≤ now1.val + _; omega))
      pending_reset_tracked := fun j r' hsl' hne => by
        rcases hslot_back j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · exact absurd hclose.reset hne
        · exact hDue.pending_reset_tracked j r' hsl0 hne
      pending_report_pullable := fun j r' c0 hact' hnot =>
        ⟨(hDue.pending_report_pullable j r' c0 (hact_back j r' c0 hact').2.2 hnot).1, rfl⟩ }
  -- `Kept`
  have hquiet : ∀ e ∈ qs, Quiet e := by
    intro e he
    rcases List.mem_append.mp he with h0 | h0
    · rcases hrsE' e h0 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
    · rw [List.mem_singleton] at h0; subst h0; exact Or.inr (Or.inr ⟨_, _, rfl⟩)
  have hq := quiet_flatMap (cookieKey := cookieKey) (deviceMtu := deviceMtu) config.receive_bytes key nmId qs hquiet
  have unmatched : UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig l' (tcpCookieTags cookieKey) := by
    apply unmatchedIcmpOk_append hrel.kept.allowed.2.2.2.2.1
    intro event member t err equal
    rcases List.mem_append.mp member with host | report
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp host
      cases equal
    · obtain rfl := List.mem_singleton.mp report
      cases equal
  have quietEs : ∀ x ∈ es, x.sizeQuiet = true := by
    intro event member
    rcases List.mem_append.mp member with host | report
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp host
      rfl
    · obtain rfl := List.mem_singleton.mp report
      rfl
  have hkept' : Kept (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading l' (h ++ [.below b]) := by
    obtain ⟨hal, hbe, hab, hu, hd⟩ := hrel.kept
    have hes_split : es = [CallsEv.host (HostEv.conn nmId x1)] ++
        ((qs.map reactTag).map fun y => CallsEv.host (HostEv.conn nmId y)) ++
        [.queueReport nmId x.t .closedNormally] := rfl
    refine ⟨⟨⟨cs', hR'⟩, ⟨_, hQ'.owed_match.choose_spec.1⟩,
        ⟨_, hQ'.pending_reports_match.choose_spec.1⟩, hClk'.non_decreasing, unmatched,
        TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl,
      pathLimitOk_append hrel.kept.allowed.2.2.2.2.2.2 quietEs⟩, ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_append, hbe, tookBelow_append]; congr 1
      rw [hes_split, List.flatMap_append, List.flatMap_append, hq.1]
      rw [hb_eq]
      have hbl := below_transport_exact h proto dg haddr hnet hbytes
      simp only [tookBelow, List.filterMap, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.nil_append, List.map_cons, List.map_nil, hbl]
      simp only [tcpHostForm, HostCalls.form, CallsEv.below, hostBelowToCalls,
        HostEv.below, Tagged.below, x1, e1, TcpProtoSpec.Ev.below, Rx.input, hxb, hxarr, dgArrival, m,
        hrem_a, hloc_a, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil]
      have source : (TcpSegmentRfc.netOf net).localAddress = toAddr src :=
        TcpLayerTopHandshakeArriveBase.netOf_source_of_network hnet
      rw [source, hrem_a]
    · rw [List.flatMap_append, hab, tookAbove_append, hes_split, List.flatMap_append, List.flatMap_append, hq.2.1]
      simp [tookAbove, tcpHostForm, HostCalls.form, CallsEv.above, HostEv.above, Tagged.above, x1, e1,
        TcpProtoSpec.Ev.above]
    · have hups : ups (h ++ [.below b]) = ups h := by simp [ups, Calls.Ev.asUp]
      have hmade : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).madeUp l' =
          (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).madeUp l := by
        unfold Machines.Rfc.madeUp
        rw [List.flatMap_append, hes_split, List.flatMap_append, List.flatMap_append, hq.2.2.1]
        simp [tcpHostForm, HostCalls.form, CallsEv.up, HostEv.up, Tagged.up, x1, e1,
          TcpProtoSpec.Ev.up, TcpProtoSpec.Ev.isOpen]
      rw [hups, hmade]; exact hu
    · have hdowns : downs (h ++ [.below b]) = downs h := by simp [downs, Calls.Ev.asDown]
      have hmade : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).madeDown l' =
          (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).madeDown l := by
        unfold Machines.Rfc.madeDown
        rw [List.flatMap_append, hes_split, List.flatMap_append, List.flatMap_append, hq.2.2.2]
        simp [tcpHostForm, HostCalls.form, CallsEv.down, HostEv.down, Tagged.down, x1, e1,
          TcpProtoSpec.Ev.down]
      rw [hdowns, hmade]; exact hd
  have hrel' : TcpTopRel mem laws config key cookieKey deviceMtu s' l' (h ++ [.below b]) :=
    { kept := hkept'
      clock_inv := hClk'
      host_queue := hQ'
      witness := ⟨cs', hR', hRows', hNb', hDue'⟩
      no_wire_close := by
        rw [hhost_eq]
        apply hrel.no_wire_close.append
        apply NoWireClose.taggedList
        intro tag member _
        rcases List.mem_append.mp member with earlier | report
        · rcases List.mem_cons.mp earlier with rfl | reacted
          · intro equal; cases equal
          · obtain ⟨entry, inQs, rfl⟩ := List.mem_map.mp reacted
            rcases List.mem_append.mp inQs with reaction | close
            · rcases (hrsE entry reaction).1 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
                intro equal <;> cases equal
            · obtain rfl := List.mem_singleton.mp close
              intro equal; cases equal
        · obtain rfl := List.mem_singleton.mp report
          intro equal; cases equal
      no_rtt_cleared := by
        rw [hhost_eq]
        apply hrel.no_rtt_cleared.append
        apply NoRttClearLog.taggedList
        intro tag member _
        rcases List.mem_append.mp member with earlier | report
        · rcases List.mem_cons.mp earlier with rfl | reacted
          · intro equal; cases equal
          · obtain ⟨entry, inQs, rfl⟩ := List.mem_map.mp reacted
            rcases List.mem_append.mp inQs with reaction | close
            · rcases (hrsE entry reaction).1 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
                intro equal <;> cases equal
            · obtain rfl := List.mem_singleton.mp close
              intro equal; cases equal
        · obtain rfl := List.mem_singleton.mp report
          intro equal; cases equal
      open_first := by
        rw [hhost_eq]
        apply hrel.open_first.append
        apply NoActiveOpen.taggedList
        intro tag member _ _ _ _
        rcases List.mem_append.mp member with earlier | report
        · rcases List.mem_cons.mp earlier with rfl | reacted
          · intro equal; cases equal
          · obtain ⟨entry, inQs, rfl⟩ := List.mem_map.mp reacted
            rcases List.mem_append.mp inQs with reaction | close
            · rcases (hrsE entry reaction).1 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
                intro equal <;> cases equal
            · obtain rfl := List.mem_singleton.mp close
              intro equal; cases equal
        · obtain rfl := List.mem_singleton.mp report
          intro equal; cases equal }
  -- `OnTime`
  have honTime : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) := by
    rw [← hnow1_clk]
    intro hrec
    obtain ⟨hack_l, hfin_l, hlive_l⟩ :=
      TcpLayerTopRecoverable.ackDeadlines_and_live_of_rel_recoverable hClk hR hRows hclk_le hrec
    have hlive_i := hlive_l i row inc hact
    rw [← hxt] at hlive_i
    have haf := lastAck_ack_and_fin (es := es) (hack_l nmId hrmi.in_names inc hinc_mem) hlive_i hrs hdone rfl
    refine TcpLayerTopRecoverable.recoverable_of_rel_at hClk' hQ' hR' hRows' (le_refl _) ?_ ?_ ?_ unmatched
      (pathLimitOk_append (TcpLayerTopRecoverable.pathLimitOk_of_recoverable hrec) quietEs)
    · intro n hn c0 hc0
      by_cases hnn : n = nmId
      · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc0
        rcases hc0 with hpre | rfl
        · exact TcpLayerTopRecoverable.ackDeadlinesOkCalls_append_right
            (hack_l _ hrmi.in_names c0 (by rw [hcs_eq]; exact List.mem_append_left _ hpre))
        · rw [hincF_proto]; exact haf.1
      · rw [hcs'_ne n hnn] at hc0
        exact TcpLayerTopRecoverable.ackDeadlinesOkCalls_append_right (hack_l n (hnames_sub n hn) c0 hc0)
    · intro n hn c0 hc0 hna'
      by_cases hnn : n = nmId
      · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc0
        rcases hc0 with hpre | rfl
        · have hc0_old : c0 ∈ cs nmId := by rw [hcs_eq]; exact List.mem_append_left _ hpre
          have hend0 : ended c0.proto = true :=
            (hRows'.closed_inc_ended _ hn c0 (by rw [hcs'_nm]; exact List.mem_append_left _ hpre) hna').1
          have hna0 : ¬ ActiveRowOwns deviceMtu mem laws s l nmId c0 := by
            rintro ⟨_, _, _, _, _, hr0⟩; rw [hr0.not_ended] at hend0; cases hend0
          exact TcpLayerTopRecoverable.finishedAckOkCalls_append_right (hfin_l _ hrmi.in_names c0 hc0_old hna0)
        · rw [hincF_proto]; exact haf.2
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
  refine ⟨es, hrel', ?_, honTime, cs', hR', hRows', hNb', hDue', hcs'_ne⟩
  intro y hy t' ht'
  have ht'' : y.time = some t' := ht'
  rw [hes_t y hy] at ht''
  obtain rfl := Option.some.inj ht''
  rw [← hnow1_clk]; exact hxt

#print axioms TcpLayerTopCloseArriveLastAckFinish.lastAck_close_step

end TcpLayerTopCloseArriveLastAckFinish
