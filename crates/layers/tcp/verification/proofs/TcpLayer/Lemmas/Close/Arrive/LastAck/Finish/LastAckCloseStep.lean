import TcpLayer.Lemmas.Frame.Host.Rel
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Resumed
import TcpLayer.Lemmas.Calls.HeldSyn
import TcpLayer.Lemmas.Close.Arrive.LastAck.RowEnd
import TcpLayer.Lemmas.Data.General.Go.Reads
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Helpers.SlotWfOtherSlot
import TcpLayer.Lemmas.Close.Spec.SlotEnds
import TcpLayer.Lemmas.Close.Reopen.HostReadsEntriesEndsMatchPair
import TcpLayer.Lemmas.Data.Rfc.HostRx.HostReadsSnocConnReceived
import TcpLayer.Lemmas.Recoverable.OnTime.OnTimeOfRelSameHost

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseLog TcpLayerTopCloseFrame
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseHelpers TcpLayerTopCloseReopen
open TcpLayerTopCloseArriveLastAckLog TcpLayerTopCloseArriveLastAckBurst
open TcpLayerTopFrameHost TcpLayerTopFrameHostRows TcpLayerTopFrameHostRel TcpLayerTopDataKept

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
    (config : TcpHostConfig) (key : Std.Array U8 32#usize)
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
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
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
      ∀ s1 ∈ ourSyns (inc.proto ++ [.received x]), ∀ s2 ∈ ourSyns (inc.proto ++ [.received x]),
        s1.wsValues.isEmpty = s2.wsValues.isEmpty)
    (hrsE : ∀ e ∈ rsE, IsAckReact e ∧ e.time = x.t)
    (htrk : ∀ k, k ≤ rsE.length →
      EndpointTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId i row)) deviceMtu) key (netSwap (TcpSegmentRfc.netOf net)) 0
        tcpEndpointConfig inc.agreed
        (entries inc.log ++ .received x {
          localAddress := toAddr dst, ipOptions := [], diffserv := dg.traffic_class.val / 4 } :: rsE.take k)
        inc.start.isReopened
        (hostStaleOffer (toHostLog l) cs (slotRecordId i row) inc)
        (hostHandedOff (toHostLog l) cs (slotRecordId i row) inc) (inc.own.any Ev.isRebuilt))
    (hno1 : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ .received x { localAddress := toAddr dst, ipOptions := [], diffserv := dg.traffic_class.val / 4 } :: rsE)
      inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt))
    (hclose : LastAckCloseRel laws (config.places (slotRecordId i row)) deviceMtu i row c' now1) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ es, TcpTopRel mem laws config key cookieKey deviceMtu
        { s with clock := now1, rows := rows_final, reports_owed := true } (l ++ es) (h ++ [.below b]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
      -- the step's witness, the other records unchanged (for `closed_recordsStep`)
      ∃ cs', HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
          (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
        RowsInv mem laws config key cookieKey deviceMtu { s with clock := now1, rows := rows_final, reports_owed := true }
          cs' (l ++ es) ∧
        NotBeforeInv deviceMtu mem laws { s with clock := now1, rows := rows_final, reports_owed := true }
          cs' (l ++ es) ∧
        DueInv deviceMtu mem laws { s with clock := now1, rows := rows_final, reports_owed := true }
          cs' (l ++ es) ∧
        (∀ n, n ≠ slotRecordId i row → cs' n = cs n) ∧
        RowEnd (bufLaw laws) c' (cs' (slotRecordId i row)) := by
  intro _
  let s' : Tcp M Bf Rn Rw Ow := { s with clock := now1, rows := rows_final, reports_owed := true }
  let net' := netSwap (TcpSegmentRfc.netOf net)
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [], diffserv := dg.traffic_class.val / 4 }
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
      EndpointTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId i row)) deviceMtu) key net0 0 tcpEndpointConfig
        inc.agreed (entries inc.log ++ .received x m :: rsE) inc.start.isReopened
        (hostStaleOffer (toHostLog l) cs nmId inc) (hostHandedOff (toHostLog l) cs nmId inc) (inc.own.any Ev.isRebuilt) := by
    intro net0 hnet0
    rw [hnet_pair] at hnet0
    obtain rfl := Option.some.inj hnet0
    have trace := htrk rsE.length (le_refl _)
    rwa [List.take_of_length_le (le_refl _)] at trace
  have hR2 : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig L2 cs2 (tcpCookieTags cookieKey) := by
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
  have htrR : EndpointTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId i row)) deviceMtu) key net' 0 tcpEndpointConfig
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
  have hokF : incF.Ok (tcpLocalConfigOf (config.receive_bytes (slotRecordId i row)) deviceMtu) key 0 tcpEndpointConfig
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
  have hR4 : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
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
  have hR' : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l') cs' (tcpCookieTags cookieKey) := by
    rw [hhost_eq, ← hL4]; exact hR4
  have hcs'_nm : cs' nmId = pre ++ [incF] := by simp [cs', TcpLayerTopRecoverable.csSnoc, incF]
  have hcs'_ne : ∀ n, n ≠ nmId → cs' n = cs n := fun n hn => by
    simp [cs', cs3, cs2, cs1, TcpLayerTopRecoverable.csSnoc, hn]
  -- What holds of each call event, and of each event of the record.
  have each (P : CallsEv Msg → Prop) (arrival : P (.host (.conn nmId x1)))
      (react : ∀ e ∈ rsE, P (.host (.conn nmId (reactTag e)))) (closed : P (.host (.conn nmId xc)))
      (report : P (.queueReport nmId x.t .closedNormally)) : ∀ e ∈ es, P e := by
    simpa [es, qs, or_imp, forall_and] using ⟨arrival, react, closed, report⟩
  have logged : toHostLog es = xs.map (HostEv.conn nmId) := by
    rw [toHostLog_append] at hhost_eq
    exact List.append_cancel_left hhost_eq
  have tagged (P : Tagged Msg → Prop) (arrival : P x1) (react : ∀ e ∈ rsE, P (reactTag e)) (closed : P xc)
      (report : P xr) : ∀ y ∈ xs, P y := by
    simpa [xs, qs, or_imp, forall_and] using ⟨arrival, react, closed, report⟩
  have times : ∀ e ∈ es, e.time = some now1.val := hxt ▸ each _ rfl
    (fun e member => congrArg some (hrsE e member).2) rfl rfl
  -- The step, and what it leaves alone.
  have live := hact.2.1
  have moved : SlotStep deviceMtu mem laws s s' cs cs' l es s'.clock.val i row c' pre inc incF :=
    { slot := hslot, at_row := hget_fi, count := hcnt_f, other := hget_fne, generation_eq := hclose.generation
      places := hclose.places, cs_nm := hcs_eq, cs'_nm := hcs'_nm, cs'_other := hcs'_ne, start_eq := rfl, pair_eq := rfl, carried_eq := rfl
      match0 := hrmi, clk_le := hclk_le, reports_owed := fun _ => rfl
      quiet := by
        rw [logged]
        exact List.forall_mem_map.mpr (tagged _ ⟨_, rfl, rfl, congrArg some hxt⟩
          (fun e member => ⟨_, rfl, by rcases hrsE' e member with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl,
            congrArg some ((hrsE e member).2.trans hxt)⟩)
          ⟨_, rfl, rfl, congrArg some hxt⟩ ⟨_, rfl, rfl, congrArg some hxt⟩) }
  have update : TcpLayerTopTimersTickFrame.SlotUpdate mem { s with clock := s'.clock } s' i c' :=
    { clock := rfl, owed := rfl, owed_start := rfl, owed_len := rfl, key_eq := rfl, turn := rfl
      deferred_mask := rfl, deferred_at := rfl, count := hcnt_f, other := hget_fne, at_row := hget_fi }
  have same : slotRecordId i c' = nmId := recordId_eq moved
  have seen := TcpLayerTopHandshakeSynRecvEndNextResumed.peerSyn_isSome_of_synchronized _ _ hph_sync
  have clock' : ClockInv mem laws config key cookieKey deviceMtu s' l' := by
    refine clock_after moved update hClk (hnow1_clk ▸ hClk.call_lt_far now) (.inr (List.cons_ne_nil _ _)) times
      (.append (.cons (.of_received fun initial process => ?_) (.of_hosts _ _ ?_)) (.of_none rfl))
      hclose.now_le (.of_closed hclose.state) (.of_closed hclose.state)
    · exact nomatch initial.symm.trans (TcpLayerCalls.untaken_after_heard (htrk 0 (Nat.zero_le _)) seen process)
    · refine List.forall_mem_map.mpr fun e there => ?_
      rcases List.mem_append.mp there with react | closed
      · rcases hrsE' e react with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
      · cases List.mem_singleton.mp closed; rfl
  -- The host's queue: the user is told once.
  have reports : rowPendingReports c' = .closedNormally :: rowPendingReports row := by
    unfold rowPendingReports; rw [hclose.reports]; simp [hRows.live_no_close_report i row hslot live]
  have queue' : HostQueueInv mem laws s' l' := by
    refine queue_after moved update hQ live
      (.inl ⟨hclose.reset.trans (hRows.live_no_reset i row hslot live).symm,
        fun st => each _ rfl (fun _ _ => rfl) rfl rfl⟩)
      (fun open_ => absurd hclose.state open_) (fun prs read once held => ⟨prs ++ [(nmId, .closedNormally)], ?_, ?_, ?_⟩)
      (by rw [hclose.reports, reports]; simp) nofun id
      (fun off => hclose.advice (hQ.advice_owed_sound off i row hslot))
    · unfold pendingReports at read ⊢
      rw [pendingReportsFrom_append, read]
      change pendingReportsFrom prs (((x1 :: qs.map reactTag).map fun y => CallsEv.host (HostEv.conn nmId y)) ++
        [CallsEv.queueReport nmId x.t .closedNormally]) = _
      rw [pendingReportsFrom_append, reportsFrom_map_host]
      simp [pendingReportsFrom, reportsStep, upsertReport_closedNormally]
    · rw [← List.concat_eq_append]
      refine once.concat fun there => ?_
      have := (held _).mp there
      unfold rowPendingReports at this
      simp [hRows.live_no_close_report i row hslot live] at this
    · intro n r
      rw [reports, List.mem_cons, ← held, List.mem_append, List.mem_singleton, Prod.mk.injEq]
      by_cases here : n = nmId <;> simp [here, nmId, or_comm]
  -- The rows.
  have noHandOff : ∀ n y u, HostEv.conn n y ∈ toHostLog es → y.ev ≠ .entry (.wire (.closed u .handOff)) := by
    intro n y u member
    rw [logged] at member
    obtain ⟨tag, there, eq⟩ := List.mem_map.mp member
    obtain rfl := (HostEv.conn.inj eq).2
    exact tagged (fun y => y.ev ≠ .entry (.wire (.closed u .handOff))) nofun
      (fun e member => by rcases hrsE' e member with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact nofun) nofun nofun _ there
  have way : HostOneWay inc.proto (toHostLog es) := by
    have added := proto_grown moved hR hR'
    rw [logged, OpenedLog.subLog_conns, ite_eq_left rfl, hincF_proto, List.append_assoc] at added
    rw [HostOneWay, logged, hostEvents_conns, ← List.append_cancel_left added]
    exact .of_arrival (.inr seen)
  have noSyn : ∀ y m, (incF.start = .reopened ∧ incF.carried.getLast? = some (.entry (.received y m))) →
      y.d.queued = [] ∧ y.seg.header.flags.fin = false :=
    hRows.reopen_no_syn_data nmId hrmi.in_names inc hinc_mem
  have clean : nextStart incF.toConn = .listen → proj (entries (startPrefix incF.agreed incF.log)) = [] :=
    fun next => nomatch hnsF.symm.trans next
  have changed : ChangedRows mem laws config key cookieKey deviceMtu s' cs' l' i c' incF :=
    { cold_mask_sound := hclose.cold_sound
      live_no_reset := (absurd hclose.state ·)
      live_no_close_report := (absurd hclose.state ·)
      est_fin_none := fun established => nomatch hclose.state.symm.trans established
      est_recv_fin := fun established => nomatch hclose.state.symm.trans established
      closed_fin_none := fun _ => hclose.send_fin
      iss_lt := hclose.send_iss ▸ hRows.iss_lt i row hslot
      rx_shift_eq := by rw [same, hclose.recv_buffer]; exact hRows.rx_shift_eq i row hslot
      retrans_limits_wf := hclose.r2_syn_ms ▸ hRows.retrans_limits_wf i row hslot
      next_rtt_default := hclose.next_rtt_config ▸ hRows.next_rtt_default i row hslot
      syn_una_iss_sync := fun four => by rw [hclose.state] at four; exact four.elim
      ts_offset_sync := fun four => by rw [hclose.state] at four; exact four.elim
      receive_shift_sync := fun four => by rw [hclose.state] at four; exact four.elim
      pre_sync_clean := ⟨fun _ => hclose.recv_window, fun listen => (by rw [hclose.state] at listen; cases listen),
        fun sent => (by rw [hclose.state] at sent; cases sent)⟩
      send_max_le_buf := fun four => by rw [hclose.state] at four; exact four.elim
      reopen_no_syn_data := noSyn
      listen_start_clean := clean
      all_syns_ws := by
        have syns : ourSyns incF.proto = ourSyns (inc.proto ++ [.received x]) := by
          rw [hincF_proto, TcpLayerTopHandshakeReclaim.ourSyns_snoc_closed]
        unfold crossingSyns
        rw [syns, hincF_proto, TcpLayerTopHandshakeReclaim.rxs_snoc_closed]
        exact hws1
      slot_wf := by simpa only [SlotWf, same] using hclose.slot_wf cs' l'
      closed_inc_ended := fun _ => by
        rw [same]
        exact .of_ended hendF hnet_pair (by rw [hincF_proto]; exact TcpLayerTopHandshakeReclaim.owedReplies_snoc_closed _ _ _ _)
          (by rw [hincF_proto]; exact TcpLayerTopHandshakeReclaim.pendingAbort_snoc_closed _ _ _ _)
          (by rw [hincF_ent]; exact (by exact_flag hnoF))
          (TcpLayerTopDataRelOnTime.closed_inc_ended_timed_of_rowsInv clock' hR'
            (every_record moved _ hRows.reopen_no_syn_data noSyn) (every_record moved _ hRows.listen_start_clean clean)
            ((names_after moved _).mpr hrmi.in_names) (by rw [hcs'_nm]; simp) hendF)
      reopen_saved_sync := fun active => (active.2.1 hclose.state).elim }
  have rows' : RowsInv mem laws config key cookieKey deviceMtu s' cs' l' :=
    rowsInv_after moved hR hRows hR' clock' changed
      ⟨fun _ _ _ _ four => by rw [hclose.state] at four; exact four.elim⟩ live (absurd hclose.state ·) noHandOff
  -- What the layer below and the user read.
  have nothing := quiet_flatMap (cookieKey := cookieKey) (deviceMtu := deviceMtu) config.receive_bytes key nmId qs
    (List.forall_mem_append.mpr ⟨fun e member => (hrsE' e member).imp_right .inl,
      List.forall_mem_singleton.mpr (.inr (.inr ⟨_, _, rfl⟩))⟩)
  have read : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)) := by
    rw [hb_eq, below_transport_exact h proto dg haddr hnet hbytes, ← hrem_a, ← hloc_a]
    simp only [Rx.input, hxb, hxarr, dgArrival, m]
    rw [show (TcpSegmentRfc.netOf net).localAddress = toAddr src from TcpLayerTopHandshakeArriveBase.netOf_source_of_network hnet]
  obtain ⟨rel', floors', due'⟩ := rel_after moved hrel hR' hRows hNb hDue clock' queue' (h' := h ++ [Calls.Ev.below b])
    { kept := kept_snoc_arrive_burst hrel.kept b nmId inc.pair x m read
        (by rw [List.append_eq, List.flatMap_append, nothing.1]; rfl) (by rw [List.append_eq, List.flatMap_append, nothing.2.1]; rfl)
        (by rw [List.append_eq, List.flatMap_append, nothing.2.2.1]; rfl) (by rw [List.append_eq, List.flatMap_append, nothing.2.2.2]; rfl)
      noIcmp := each _ nofun (fun _ _ => nofun) nofun nofun }
    (by
      rw [logged]
      refine .taggedList (tagged _ ?_ (fun e member => ?_) ?_ ?_)
      · rintro _ ⟨⟩; exact neverLogged_received (by simp [hact_proc])
      · rcases hrsE' e member with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rintro _ ⟨⟩ <;> rfl
      · rintro _ ⟨⟩; rfl
      · rintro _ ⟨⟩; rfl)
    (by
      rw [hhost_eq]
      exact hrel.opened.append (.taggedList
        (tagged _ nofun (fun e member => by rcases hrsE' e member with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact nofun)
          nofun nofun)
        (List.any_eq_false.mpr (tagged _ nofun
          (fun e member => by rcases hrsE' e member with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact nofun) nofun nofun))))
    (each _ rfl (fun _ _ => rfl) rfl rfl)
    (each _ rfl (fun e member => by rcases hrsE' e member with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl) rfl rfl)
    rows'
    { rto_floor := fun active => (active.2.1 hclose.state).elim
      persist_floor := fun active => (active.2.1 hclose.state).elim
      persist_at_una := fun active => (active.2.1 hclose.state).elim
      time_wait_exact := fun active => (active.2.1 hclose.state).elim
      time_wait_only := fun _ => ⟨by rw [hclose.timers, conn.Timers.NONE_eq], hclose.reopen_tw_far⟩
      user_timeout_valid := (absurd hclose.user_timeout_at ·)
      idle_positive_and_eligible := fun armed => by simp [hclose.timers, conn.Timers.NONE_eq] at armed
      idle_deadlines_exact := closed_idle_deadlines_exact hclose.state hclose.timers hclose.keep_alive_at
        hclose.user_timeout_at hclose.keep_alive_owed
      rtt_min_floor := hclose.rtt_config ▸ hNb.rtt_min_floor i row hslot
      timers_wake_eq := by rw [hclose.timers]; simp [conn.Timers.NONE_eq] }
    fun _ => TcpLayerTopFrameHostDue.changedDue_of_closed hclose.state hclose.reset
  have onTime := onTime_after moved hrel rel' hR hR' hRows rows' fun recoverable => by
    obtain ⟨acked, -, waiting⟩ :=
      TcpLayerTopRecoverable.ackDeadlines_and_live_of_rel_recoverable hClk hR hRows hclk_le recoverable
    have waiting := waiting i row inc hact
    rw [← hxt] at waiting
    have last := lastAck_ack_and_fin (es := es) (acked nmId hrmi.in_names inc hinc_mem) waiting hrs hdone rfl
    rw [hincF_proto]
    exact ⟨last.1, fun _ => last.2, (absurd hclose.state ·)⟩
  rw [← hnow1_clk]
  refine ⟨es, rel', fun e member t read => Option.some.inj (read.symm.trans (times e member)), onTime,
    cs', hR', rows', floors', due', hcs'_ne, ?_⟩
  rw [hcs'_nm]
  exact TcpLayerTopCloseRowEnd.rowEnd_of_last_ack (inc := inc) (m := m) (x := x) (react := rsE)
    hR hRows hslot live hcs_eq hrmi (htrk 0 (Nat.zero_le _)) hrs hdone hend1 rfl
    hrsE' (by rw [hincF_ent]; simp) hincF_proto hclose

#print axioms TcpLayerTopCloseArriveLastAckFinish.lastAck_close_step

end TcpLayerTopCloseArriveLastAckFinish
