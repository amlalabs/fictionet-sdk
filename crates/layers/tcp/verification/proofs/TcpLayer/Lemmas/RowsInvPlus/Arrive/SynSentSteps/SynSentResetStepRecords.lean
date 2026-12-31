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
import TcpLayer.Inv.TopInv.RowDefs.WindowWaitsOpening
import TcpLayer.Lemmas.Close.Spec.ResetRecord
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Endpoint
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.Arrive.RfcCore.RowMatch
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Traces
import TcpLayer.Lemmas.Data.Arrive.Rst.NoPendingEndpointObligationsSnocResetReport
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.RelOnTime
import TcpLayer.Lemmas.Data.Rfc.HostRx.HostReadsSnocConnReceived
import TcpLayer.Lemmas.Data.Rfc.HostRx.HostReadsSnocConnReceivedOfTcb
import TcpLayer.Lemmas.Data.Rfc.React.HostReadsSnocConnNonWireReact
import TcpLayer.Lemmas.Data.Rfc.React.Trace.EndpointTraceUntimedSnocNonWireReact
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Handshake.SynRecv.EndedLog
import TcpLayer.Lemmas.Handshake.SynSent.Agreed
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Row
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Spec.ReducedThisWindowSnocNp
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Step.PhaseSynSentOfRow
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Step.SynSentDropStepRel
import TcpLayer.Lemmas.Handshake.SynSent.Recv
import TcpLayer.Lemmas.Handshake.SynSent.ResetStep
import TcpLayer.Lemmas.Handshake.SynSent.ZeroMss.Abort.CloseRelOfRecords
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Recoverable.Ports
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ReplaceListenRowNowWith
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynSentSteps.RecordsInvSynSentConnRst
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Conn.TimersNone
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseArriveUntaken (toAddr dg_addresses_ok dg_datagram_ok
  accepted_syn_transport_unicast below_transport_eq decode_ok_hdr_facts decode_received_ok_hdr_facts
  seg_of_spec SameRows find_for_congr_ok NetMatches find_for_conn_ends
  be32_hdr_ports_flags take_with_ce_phase3_to_general_received take_with_ce_no_match_eq)
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusArrive TcpLayerTopRowsInvPlusSteps
open TcpLayerTopDataPhaseSelectPlus
open TcpLayerTopRowRecovery TcpLayerTopRowReads TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerTopHandshakeSynSentZeroMssAbort
open TcpLayerTopHandshakeSynSentCrossingArrive TcpLayerTopHandshakeSynSentCrossingStep
open TcpLayerTopHandshakeSynSentDropStep TcpLayerTopHandshakeSynSentResetStep
open TcpLayerTopHandshakeSynSentDropRow TcpLayerTopHandshakeSynSentConnRstRow
open TcpLayerTopHandshakeConnRstStep
open TcpLayerTopHandshakeSynRecvRstObs (QuietRst quietRst_replyRst quietRst_rstTx rstHeld rstHeld_ok)
open TcpLayerTopHandshakeSynRecvRstRfc (replyRstTx rstTx)
open TcpLayerTopHandshakeSynRecvArmRstItem (rstStamp rstMore tx_tos_rst_spec owedItem_replyRst)
open TcpLayerTopDataGeneralRx (rxRcvNxt rxRcvWnd)
open TcpLayerStepClock (effNow stepped stepped_clock step_clock_eq)
open TcpLayerTopTimersTickRelOut (TickFrame)
open TcpLayerAcceptable (lift_seq_spec ok_of_spec lifted)
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpTopRel_of_rowsEquiv)
open TcpLayerTopDataGeneralDefs (TcpObsEq)
open TcpLayerArrive (ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusArriveSynSent

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- `SYN-SENT` `dropSilent` arrival upgraded with `RecordsStep`, on a sent row or on an
unsent active-OPEN row (`openTcb`). -/
theorem synSent_drop_step_records
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row : conn.Conn Bf Rn} {n' : U64}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hst : row.state = .SynSent)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (openTcb : phase inc.agreed inc.proto ≠ .start ∨
      listens inc.log = false ∧ activeOpen inc.log = true)
    (hdrop : x.d.action = .dropSilent)
    (hrec : ∀ net, network inc.pair = some net → Received net x.bytes (.accept x.seg))
    (hecho : if x.seg.header.flags.rst then OptionChoice (x.seg.tsValues.map (·.2)) x.d.rstEcho
      else x.d.rstEcho = none)
    (hts : x.d.tsVal = none) (hverd : x.d.verdict = .outsideWindow)
    (hinv : x.d.invalidate = false)
    (hqd : x.d.queued = ((receiveState inc.agreed inc.proto).map (·.queued)).getD [])
    (hrtt : x.d.rttSampleTicks = none)
    (hactok : ∀ net, network inc.pair = some net →
      if discardsSyn x.arrival || (x.seg.header.flags.syn && net.localGroup) then
        x.d.action = .dropSilent
      else ActionOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) inc.agreed inc.proto x)
    (hce : x.d.ceHonored = false) (hiw : x.d.inWindow = x.seg.isSyn)
    (hxt : x.t = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key)
      tcpEndpointConfig inc.agreed (entries inc.log) x)
    (hs'_clk : s'.clock.val = max (callTime now) s.clock.val)
    (hs'_owed : s'.owed = s.owed) (hs'_start : s'.owed_start = s.owed_start)
    (hs'_len : s'.owed_len = s.owed_len) (hs'_key : s'.key = s.key)
    (hs'_turn : s'.turn = s.turn) (hs'_rep : s'.reports_owed = s.reports_owed)
    (hs'_adv : s'.advice_owed = s.advice_owed) (hs'_dm : s'.deferred_mask = s.deferred_mask)
    (hs'_da : s'.deferred_at = s.deferred_at)
    (hs'_cnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hs'_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ =
      ok (some { row with now := n', owes := true }))
    (hnow' : n'.val = s'.clock.val) (hnow_ge : row.now.val ≤ n'.val)
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption)
    (hs'_ck : s'.cookies = s.cookies := by first | rfl | assumption)
    (hs'_am : s'.cookie_ack_mtu = s.cookie_ack_mtu := by first | rfl | assumption)
    (hs'_dev : s'.device_mtu = s.device_mtu := by first | rfl | assumption) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let t := r.clock l now
    let nm := slotRecordId at_ row
    let ev : CallsEv Msg := .host (.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩)
    TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ [ev]) (h ++ [.below b]) ∧
    r.At t [ev] ∧
    OnTime r l [ev] t t ∧
    RecordsStep mem laws config key cookieKey deviceMtu s cs s' (l ++ [ev]) := by
  intro r t nm ev
  obtain ⟨hrel', hat', hot'⟩ := synSent_drop_step_rel_of_tcb (hs'_ck := hs'_ck) (hs'_am := hs'_am) (hs'_dev := hs'_dev) (s' := s') (n' := n')
    hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 openTcb hdrop hrec hecho hts hverd hinv hqd hrtt
    hactok hce hiw hxt hb hfits hretRoute hdispatch hchallenge hs'_clk hs'_owed hs'_start hs'_len
    hs'_key hs'_turn hs'_rep hs'_adv hs'_dm hs'_da hs'_cnt hs'_other hs'_at hnow' hnow_ge
  refine ⟨hrel', hat', hot', ?_⟩
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hlive : row.state ≠ .Closed := by rw [hst]; exact conn.State.noConfusion
  have hne : x.d.action ≠ .process := by rw [hdrop]; decide
  have hps : peerSyn inc.proto = none := peerSyn_none_of_synSent hst hmatch0
  have hnc : crossingSynAck inc.proto x = false :=
    TcpLayerTopHandshakeSynSentDropSpec.crossingSynAck_false_of_peerSyn_none hps x
  have ht_val : t = max (callTime now) s.clock.val := by
    show (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now = max (callTime now) s.clock.val
    unfold tcpHostForm HostCalls.form; dsimp only [Rfc.clock]
    have hlat : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l = s.clock.val :=
      hrel.clock_inv.clock_eq.symm
    change max (callTime now) ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l) = max (callTime now) s.clock.val
    rw [hlat]
  have hnow_le_t : s.clock.val ≤ t := by rw [ht_val]; omega
  let inc' : Inc Msg := { inc with own := inc.own ++ [.entry (.received x m)] }
  let cs' : Nat → List (Inc Msg) := fun n => if n = nm then init ++ [inc'] else cs n
  have hent' : entries inc'.log = entries inc.log ++ [.received x m] := by
    change entries (inc.carried ++ (inc.own ++ [.entry (.received x m)])) =
      entries (inc.carried ++ inc.own) ++ [.received x m]
    rw [← List.append_assoc, TcpLayerTopDataRfc.entries_snoc_entry]
  have hproto' : inc'.proto = inc.proto ++ [.received x] := by
    change proj (entries inc'.log) = proj (entries inc.log) ++ [.received x]
    rw [hent', TcpLayerTopRowRecovery.proj_snoc_received]
  have hinc_mem : inc ∈ cs nm := by rw [hcs_nm]; simp
  have hrec_nm := hR.1 nm hmatch0.in_names
  obtain ⟨net, hnet, hown_ok, htr0⟩ := hrec_nm.2.2.2.2.2.2.2.2 inc hinc_mem
  have hflt : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤ 2147483648 := by
    intro hiss_some
    have hwf0 := (hRows.slot_wf at_ row hslot).connected hft
    have := hwf0.iss_le_una
    have := hwf0.una_le_next
    have := hwf0.next_le_max
    have hmax_le : row.send.max.val - row.send.una.val ≤ 1073741826 := (span_of_room hwf0.send_room)
    by_cases hsent : row.send.iss.val < row.send.max.val
    · have hs := hmatch0.snd_sync hft hsent
      rw [hs.2.1, hs.2.2.1, UInt32.toNat_sub]
      simp only [TcpLayerArrive.ofNat32, Nat.reducePow]; omega
    · have heq_im : row.send.max.val = row.send.iss.val := by
        have := hwf0.iss_le_una; have := hwf0.una_le_next; have := hwf0.next_le_max; omega
      have hnone := TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto
        (hmatch0.unsent_syn_no_syns hft heq_im).1
      rw [hnone] at hiss_some; cases hiss_some
  have htime_tr : ∀ y ∈ entries inc.log, y.time ≤ x.t := by
    intro y hy
    have h1 := TcpLayerTopDataRelOnTime.inc_entries_time_le_of_host_le hR hrel.clock_inv.host_time_le
      hmatch0.in_names inc hinc_mem y hy
    rw [hxt]; exact Nat.le_trans h1 hnow_le_t
  have htime_p : ∀ last0, inc.proto.getLast? = some last0 → last0.time ≤ x.t := by
    intro last0 hl0
    have h1 := TcpLayerTopDataRelOnTime.inc_proto_time_le_of_host_le hR hrel.clock_inv.host_time_le
      hmatch0.in_names inc hinc_mem last0 (List.mem_of_getLast? hl0)
    rw [hxt]; exact Nat.le_trans h1 hnow_le_t
  have hports' : ConnectionPortsOk (inc.proto ++ [.received x]) := by
    have hp_mem := TcpLayerTopRecoverable.hostReads_entries_ports_localAddr hR hmatch0.in_names inc hinc_mem
    unfold ConnectionPortsOk; dsimp only
    have hall : ∀ q ∈ (inc.proto ++ [Event.received x]).filterMap (fun (e : Event) => match e with
        | .sent s0 => some (s0.seg.header.srcPort, s0.seg.header.dstPort)
        | .received r0 => some (r0.seg.header.dstPort, r0.seg.header.srcPort)
        | _ => none), q = (inc.pair.localSocket.port, inc.pair.remoteSocket.port) := by
      intro q hq
      obtain ⟨e, he, hfe⟩ := List.mem_filterMap.mp hq
      rcases List.mem_append.mp he with he | he
      · obtain ⟨en, hen, hev⟩ := List.mem_filterMap.mp he
        cases en with
        | sent s0 n0 =>
          simp [Entry.event?] at hev; subst hev; simp only [Option.some.injEq] at hfe
          have h1 := hp_mem.1 s0 n0 hen; rw [← hfe, h1.1, h1.2.1]
        | received r0 m0 =>
          simp [Entry.event?] at hev; subst hev; simp only [Option.some.injEq] at hfe
          have h1 := hp_mem.2 r0 m0 hen; rw [← hfe, h1.1, h1.2.1]
        | wire w =>
          simp [Entry.event?] at hev; subst hev
          have hsh := htr0.1 (.wire w) hen
          cases w <;> simp at hsh hfe
        | user _ uc => cases uc <;> simp [Entry.event?] at hev; subst hev; simp at hfe
        | _ => simp [Entry.event?] at hev
      · simp only [List.mem_singleton] at he; subst he; simp only [Option.some.injEq] at hfe
        rw [← hfe, hfits.1, hfits.2.1]
    intro a ha b hb; rw [hall a ha, hall b hb]
  have hss_sync := hmatch0.state_sync hft
  have hntw : timeWait inc.agreed inc.proto = false := by rw [hss_sync.1, hst]
  have hnla : lastAck inc.agreed inc.proto = true → ourFinAcked inc.agreed inc.proto = false := by
    rw [hss_sync.2.2.1, hst]; simp
  have hrecv_net : RecvOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) inc.agreed inc.proto x :=
    TcpLayerTopHandshakeSynSentRecv.recvOk_preSync_np net _ inc.agreed inc.proto x
      hps hne (hrec net hnet) hecho hts hverd hinv hqd hrtt (hactok net hnet) hce hiw
  have hvalid' := TcpLayerTopDataArriveRfcCore.validTraceUntimed_snoc_nonProcess_open
    htr0.2.2.2.2.1 hmatch0.not_ended hmatch0.not_awaiting_rst hmatch0.not_pending_abort
    hnla hntw hports' rfl htime_p hne hnc hrecv_net
  have hloc_net : m.localAddress = net.localAddress := by
    rw [hfits.2.2]; unfold network at hnet
    cases hla : inc.pair.localSocket.address <;> cases hra : inc.pair.remoteSocket.address <;>
      simp [hla, hra] at hnet <;> subst hnet <;> rfl
  have htr' := TcpLayerTopDataArriveRfcCore.endpointTraceUntimed_snoc_nonProcess
    htr0 hmatch0.no_pending_obl hmatch0.not_ended hntw hchallenge htime_tr hvalid'
    hloc_net hretRoute hmatch0.no_abort_call hne
    (fun _ _ hr => by rw [hdrop] at hr; cases hr) hflt
  have hinc'_ok : inc'.Ok (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key 0 tcpEndpointConfig
      (hostStaleOffer (toHostLog l) cs nm inc) (hostHandedOff (toHostLog l) cs nm inc) := by
    refine ⟨net, hnet, fun e0 he0 => ?_, by rw [show entries inc'.toConn.log = _ from hent']; exact_flag htr'⟩
    simp only [inc', List.mem_append, List.mem_singleton] at he0
    rcases he0 with he0 | rfl
    · exact hown_ok e0 he0
    · trivial
  obtain ⟨hnres, hnreop⟩ := start_not_reopened_not_resumed_of_synSent hR hst hcs_nm hmatch0
  have hreop' : IncReopens (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key 0 (init ++ [inc']) :=
    TcpLayerTopHandshakeSynRecvEndedLog.incReopens_snoc_end inc inc' init
      (by rw [← hcs_nm]; exact hrec_nm.2.2.2.1) hnres rfl hnreop
  have hR' : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs' (tcpCookieTags cookieKey) := by
    rw [toHostLog_append]
    exact TcpLayerTopDataRfcHostRx.hostReads_snoc_conn_received_of_tcb hR hmatch0.in_names hcs_nm
      hmatch0.not_ended openTcb
      (fun ev0 hev0 te hte => Nat.le_trans (hrel.clock_inv.host_time_le ev0 hev0 te hte)
        (by rw [hxt]; exact hnow_le_t))
      hfits ⟨by rw [hdrop]; decide, by rw [hdrop]; decide⟩ hreop' hdispatch hRows.handOffs_complete
      (TcpLayerTopDataRfcHostRx.incOk_snoc_received_non_stale hR hmatch0.in_names hcs_nm
        hRows.handOffs_complete (by simp [isTwSynDrop, hntw]) hinc'_ok)
  have hno' := TcpLayerTopDataArriveRfcCore.noPendingEndpointObligations_snoc_nonProcessReply
    tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened x m (Or.inr hdrop) hflt
    hmatch0.no_pending_obl
  have hrs_none : receiveState inc.agreed inc.proto = none :=
    TcpLayerTopHandshakeSynSentAgreedBase.receiveState_none_of_noProc _ _
      (TcpLayerTopHandshakeSynSentAgreed.noProc_of_peerSyn_none htr0.events_ok hps)
  have hedge := hmatch0.syn_sent_edge hst
  have hmatch' : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ [ev]) nm
      { row with now := n', owes := true } inc' :=
    TcpLayerTopDataArriveRfcCore.rowMatchesInc_snoc_nonProcess_open (bufLaw laws) (runsLaw laws)
      hft hmatch0 (Or.inr hdrop) hnc (fun rs h => by rw [hrs_none] at h; cases h) hflt
      (TcpLayerTopFrame.rowBounds_of_rowsInv hRows hslot hft) (by rw [hedge.2]; omega)
      (fun rs h => by rw [hrs_none] at h; cases h) id (.inl ⟨rfl, fun ack => nomatch hdrop.symm.trans ack⟩)
      (fun p hp => by
        cases p <;> first
          | exact absurd hp (by decide)
          | exact hnow_ge
          | simp [TcpLayerTopFrame.Part.Same, TcpLayerUser.connSynTimestampOffer])
      ⟨rfl, rfl, rfl, rfl⟩
      (fun _ tc htc => by
        rw [TcpLayerTopHandshakeSynSentDropRow.tsState_none_of_peerSyn_none _ _
          (by rw [TcpLayerTopHandshakeSynSentDropSpec.peerSyn_snoc_np hne]; exact hps)] at htc
        cases htc)
      (by
        rw [TcpLayerTopHandshakeSynSentDropSpec.eceOn_snoc_rx hce hne]
        exact (hmatch0.ecn_sync hft).2.2.2.1)
      (fun rb k => by
        have hel : TcpProtoSpec.invalidAckPaceEligible (tcpLocalConfigOf rb deviceMtu k) inc.agreed inc.proto x = false := by
          by_cases hlt : row.send.iss.val < row.send.max.val
          · have hph : phase inc.agreed inc.proto = .synSent := by
              rw [hmatch0.phase_eq]; simp [rowPhase, hst, hlt]
            unfold TcpProtoSpec.invalidAckPaceEligible; simp [hph]
          · have hph : phase inc.agreed inc.proto = .start := by
              rw [hmatch0.phase_eq]; simp [rowPhase, hst, hlt]
            unfold TcpProtoSpec.invalidAckPaceEligible; simp [hph]
        rw [TcpProtoSpec.invalidAckAt_snoc _ _ 500 rfl]
        simp only [TcpProtoSpec.invalidAckAtStep, hel, Bool.false_eq_true, ↓reduceIte]
        exact hmatch0.invalid_ack_sync hft rb k)
  have hsyns : crossingSyns inc'.proto = false →
      ∀ s1 ∈ ourSyns inc'.proto, ∀ s2 ∈ ourSyns inc'.proto, s1.wsValues.isEmpty = s2.wsValues.isEmpty := by
    rw [hproto', TcpLayerTopDataArriveRfcCore.crossingSyns_snoc_nonProcess _ _ hne,
      TcpLayerTopDataRfcRx.ourSyns_snoc_received]
    exact hRows.all_syns_ws nm hmatch0.in_names inc hinc_mem
  have hquiet : ∀ h0 ∈ toHostLog [ev], TcpLayerTopDataGeneralProcEvs.QuietOf nm x.t h0 := by
    intro h0 hh0
    simp only [ev, toHostLog, List.mem_singleton] at hh0; subst hh0
    exact ⟨_, rfl, rfl, rfl⟩
  have Hstep : TcpLayerTopFrameHost.SlotStep deviceMtu mem laws s s' cs cs' l [ev] x.t at_ row
      { row with now := n', owes := true } init inc inc' :=
    { slot := hslot, at_row := hs'_at, count := hs'_cnt, other := hs'_other,
      generation_eq := rfl, cs_nm := hcs_nm, cs'_nm := ite_eq_left rfl,
      cs'_other := fun n hn => ite_eq_right hn,
      start_eq := rfl, pair_eq := rfl, carried_eq := rfl, agreed_eq := rfl,
      match0 := hmatch0, quiet := hquiet,
      clk_le := by rw [hs'_clk]; exact Nat.le_max_right _ _,
      reports_owed := fun h0 => by rw [hs'_rep]; exact h0 }
  have hRows' := TcpLayerTopFrameHostRows.rowsInv_after (way := .of_arrival (.inl hne)) Hstep hR hRows hR' hrel'.clock_inv
    (TcpLayerTopFrameHostRows.changedRows_now_owes Hstep hRows hlive hnow_ge hmatch' hsyns)
    (TcpLayerTopFrameHost.changedPairs_of_same Hstep hRows rfl rfl) hlive (fun _ => rfl)
    (by intro n y u member impossible;
        change HostEv.conn n y ∈ [HostEv.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩] at member
        obtain rfl := (HostEv.conn.inj (List.mem_singleton.mp member)).2
        cases impossible)
  have hNB' := TcpLayerTopFrameHostDue.notBefore_after Hstep hRows hNB
    (TcpLayerTopFrameHostDue.changedNotBefore_now Hstep hNB hnow_ge (fun _ => rfl)
      (fun htw => by rw [hst] at htw; cases htw))
  have howed_eq : owedReplies inc'.agreed inc'.proto = owedReplies inc.agreed inc.proto := by
    show owedReplies inc.agreed inc'.proto = _
    rw [hproto', TcpLayerTopDataArriveRfcCore.owedReplies_snoc_dropSilent _ _ _ hdrop]
  have hsnd1 := TcpLayerTopHandshakeSynSentDropSpec.sndState_snoc_np hne inc.agreed inc.proto
  have hsnd_eq : sndState inc'.agreed inc'.proto = sndState inc.agreed inc.proto := by
    show sndState inc.agreed inc'.proto = _
    rw [hproto']; exact hsnd1
  have hnoNewAck : TcpLayerTopFrameHostDue.NoNewAck inc inc' := by
    intro idx r0 hidx hneeds hnoAck
    rw [hproto'] at hidx hneeds
    by_cases hlt : idx < inc.proto.length
    · rw [List.getElem?_append_left hlt] at hidx
      rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hneeds
      refine ⟨hidx, hneeds, fun k tx0 hik hk => ?_⟩
      have hklt : k < inc.proto.length := (List.getElem?_eq_some_iff.mp hk).1
      have hk' : inc'.proto[k]? = some (.sent tx0) := by
        rw [hproto', List.getElem?_append_left hklt]; exact hk
      have hres := hnoAck k tx0 hik hk'
      rwa [hproto', List.take_append_of_le_length (Nat.le_of_lt hlt)] at hres
    · exfalso
      rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hidx
      have hlen : idx - inc.proto.length < 1 := by
        have := (List.getElem?_eq_some_iff.mp hidx).1; simpa using this
      have hk : idx - inc.proto.length = 0 := by omega
      rw [hk] at hidx
      simp only [List.getElem?_cons_zero, Option.some.injEq, Event.received.injEq] at hidx
      subst hidx
      unfold needsAck at hneeds
      rw [TcpLayerTopDataArriveRfcCore.rx_taken_false_of_ne_process hne] at hneeds
      cases hneeds
  have hDue' := TcpLayerTopFrameHostDue.due_after Hstep hRows hDue
    (TcpLayerTopFrameHostDue.changedDue_now_owes Hstep hDue (fun _ => rfl)
      howed_eq hsnd_eq hnoNewAck hnow_ge hent' (by simp)
      (fun before => .of_opening hmatch' (.inr (.inl hst)) before.opening))
  refine ⟨cs', hR', hRows', hNB', hDue', fun hold => ?_⟩
  exact recordsInv_synSent_drop n' true hold hRows hs'_cnt hs'_other hslot hst hs'_at
    hcs_nm (ite_eq_left rfl) (fun n hn => ite_eq_right hn) hnow_ge hdrop rfl hent' hsnd_eq

/-- `SYN-SENT` acceptable-ACK reset arrival (`row' = resetRow ...`) upgraded with `RecordsStep`
(discharging `RecordsInv` via `recordsInv_of_closed_or_listen`). -/
theorem synSent_reset_step_records
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row row' : conn.Conn Bf Rn} {n' : U64}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hst : row.state = .SynSent)
    (hsent : row.send.iss.val < row.send.max.val)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hreset : arrive.Conn.reset mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := n', owes := true } = ok row')
    (hrst : x.d.action = .reset)
    (hrec : ∀ net, network inc.pair = some net → Received net x.bytes (.accept x.seg))
    (hecho : if x.seg.header.flags.rst then OptionChoice (x.seg.tsValues.map (·.2)) x.d.rstEcho
      else x.d.rstEcho = none)
    (hts : x.d.tsVal = none) (hverd : x.d.verdict = .outsideWindow)
    (hinv : x.d.invalidate = false)
    (hqd : x.d.queued = ((receiveState inc.agreed inc.proto).map (·.queued)).getD [])
    (hrtt : x.d.rttSampleTicks = none)
    (hactok : ∀ net, network inc.pair = some net →
      if discardsSyn x.arrival || (x.seg.header.flags.syn && net.localGroup) then
        x.d.action = .dropSilent
      else ActionOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) inc.agreed inc.proto x)
    (hce : x.d.ceHonored = false) (hiw : x.d.inWindow = x.seg.isSyn)
    (hxt : x.t = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key)
      tcpEndpointConfig inc.agreed (entries inc.log) x)
    (hs'_clk : s'.clock.val = max (callTime now) s.clock.val)
    (hs'_owed : s'.owed = s.owed) (hs'_start : s'.owed_start = s.owed_start)
    (hs'_len : s'.owed_len = s.owed_len) (hs'_key : s'.key = s.key)
    (hs'_turn : s'.turn = s.turn) (hs'_rep : s'.reports_owed = true)
    (hs'_adv : s'.advice_owed = s.advice_owed) (hs'_dm : s'.deferred_mask = s.deferred_mask)
    (hs'_da : s'.deferred_at = s.deferred_at)
    (hs'_cnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hs'_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some row'))
    (hnow' : n'.val ≤ s'.clock.val)
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption)
    (hs'_ck : s'.cookies = s.cookies := by first | rfl | assumption)
    (hs'_am : s'.cookie_ack_mtu = s.cookie_ack_mtu := by first | rfl | assumption)
    (hs'_dev : s'.device_mtu = s.device_mtu := by first | rfl | assumption) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let t := r.clock l now
    let nm := slotRecordId at_ row
    let ev1 : CallsEv Msg := .host (.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩)
    let ev2 : CallsEv Msg := .queueReport nm t .aborted
    TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ [ev1, ev2]) (h ++ [.below b]) ∧
    r.At t [ev1, ev2] ∧
    OnTime r l [ev1, ev2] t t ∧
    RecordsStep mem laws config key cookieKey deviceMtu s cs s' (l ++ [ev1, ev2]) := by
  intro r t nm ev1 ev2
  obtain ⟨hrel', hat', hot'⟩ := synSent_reset_step_rel (hs'_ck := hs'_ck) (hs'_am := hs'_am) (hs'_dev := hs'_dev) (s' := s')
    hrel hR hRows hNB hDue hslot hst hsent hcs_nm hmatch0 hreset hrst hrec hecho hts hverd hinv
    hqd hrtt hactok hce hiw hxt hb hfits hretRoute hdispatch hchallenge hs'_clk hs'_owed hs'_start
    hs'_len hs'_key hs'_turn hs'_rep hs'_adv hs'_dm hs'_da hs'_cnt hs'_other hs'_at hnow'
  refine ⟨hrel', hat', hot', ?_⟩
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hlive : row.state ≠ .Closed := by rw [hst]; exact conn.State.noConfusion
  have hne : x.d.action ≠ .process := by rw [hrst]; decide
  have hps : peerSyn inc.proto = none := peerSyn_none_of_synSent hst hmatch0
  have hnc : crossingSynAck inc.proto x = false :=
    TcpLayerTopDataArriveRst.crossingSynAck_false_of_reset inc.proto x hrst
  have hph : phase inc.agreed inc.proto ≠ .start := by
    rw [phase_synSent_of_row hmatch0 hst hsent]; decide
  have hnr : row.reset = conn.Reset.None := hRows.live_no_reset at_ row hslot hlive
  have hns : ({ row with now := n', owes := true } : conn.Conn Bf Rn).state ≠ .SynReceived := by
    change row.state ≠ .SynReceived; rw [hst]; exact conn.State.noConfusion
  obtain ⟨cm, hres, hdef0, hsound⟩ := TcpLayerTopCloseArriveSyncSpec.reset_sync_spec (report := .Aborted)
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { row with now := n', owes := true } hns (congrArg TcpLayerReset.closeReport hst)
  rw [hreset] at hres
  obtain rfl := Result.ok_injective hres
  have ht_val : t = max (callTime now) s.clock.val := by
    show (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now = max (callTime now) s.clock.val
    unfold tcpHostForm HostCalls.form; dsimp only [Rfc.clock]
    have hlat : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l = s.clock.val :=
      hrel.clock_inv.clock_eq.symm
    change max (callTime now) ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l) = max (callTime now) s.clock.val
    rw [hlat]
  have hnow_le_t : s.clock.val ≤ t := by rw [ht_val]; omega
  let inc1 : Inc Msg := { inc with own := inc.own ++ [.entry (.received x m)] }
  let inc2 : Inc Msg := { inc1 with own := inc1.own ++ [.entry (.report t .aborted)] }
  let cs1 : Nat → List (Inc Msg) := fun n => if n = nm then init ++ [inc1] else cs n
  let cs2 : Nat → List (Inc Msg) := fun n => if n = nm then init ++ [inc2] else cs n
  have hent1 : entries inc1.log = entries inc.log ++ [.received x m] := by
    change entries (inc.carried ++ (inc.own ++ [.entry (.received x m)])) =
      entries (inc.carried ++ inc.own) ++ [.received x m]
    rw [← List.append_assoc, TcpLayerTopDataRfc.entries_snoc_entry]
  have hent2 : entries inc2.log = (entries inc.log ++ [.received x m]) ++ [.report t .aborted] := by
    change entries (inc.carried ++ ((inc.own ++ [.entry (.received x m)]) ++ [.entry (.report t .aborted)])) =
      (entries (inc.carried ++ inc.own) ++ [.received x m]) ++ [.report t .aborted]
    rw [← List.append_assoc, TcpLayerTopDataRfc.entries_snoc_entry,
      ← List.append_assoc, TcpLayerTopDataRfc.entries_snoc_entry]
  have hproto1 : inc1.proto = inc.proto ++ [.received x] := by
    change proj (entries inc1.log) = proj (entries inc.log) ++ [.received x]
    rw [hent1, TcpLayerTopRowRecovery.proj_snoc_received]
  have hproto2 : inc2.proto = inc.proto ++ [.received x] := by
    change proj (entries inc2.log) = proj (entries inc.log) ++ [.received x]
    rw [hent2]
    unfold proj; rw [List.filterMap_append]; simp [Entry.event?]
  have hend2 : ended inc2.proto = true := by
    rw [hproto2]; exact TcpLayerTopDataArriveRst.ended_snoc_reset inc.proto x hrst
  have hinc_mem : inc ∈ cs nm := by rw [hcs_nm]; simp
  have hrec_nm := hR.1 nm hmatch0.in_names
  obtain ⟨net, hnet, hown_ok, htr0⟩ := hrec_nm.2.2.2.2.2.2.2.2 inc hinc_mem
  have hflt : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤ 2147483648 := by
    intro _
    have hwf0 := (hRows.slot_wf at_ row hslot).connected hft
    have := hwf0.iss_le_una
    have := hwf0.una_le_next
    have := hwf0.next_le_max
    have hmax_le : row.send.max.val - row.send.una.val ≤ 1073741826 := (span_of_room hwf0.send_room)
    have hs := hmatch0.snd_sync hft hsent
    rw [hs.2.1, hs.2.2.1, UInt32.toNat_sub]
    simp only [TcpLayerArrive.ofNat32, Nat.reducePow]; omega
  have htime_tr0 : ∀ y ∈ entries inc.log, y.time ≤ x.t := by
    intro y hy
    have h1 := TcpLayerTopDataRelOnTime.inc_entries_time_le_of_host_le hR hrel.clock_inv.host_time_le
      hmatch0.in_names inc hinc_mem y hy
    rw [hxt]; exact Nat.le_trans h1 hnow_le_t
  have htime_p : ∀ last0, inc.proto.getLast? = some last0 → last0.time ≤ x.t := by
    intro last0 hl0
    have h1 := TcpLayerTopDataRelOnTime.inc_proto_time_le_of_host_le hR hrel.clock_inv.host_time_le
      hmatch0.in_names inc hinc_mem last0 (List.mem_of_getLast? hl0)
    rw [hxt]; exact Nat.le_trans h1 hnow_le_t
  have hports' : ConnectionPortsOk (inc.proto ++ [.received x]) := by
    have hp_mem := TcpLayerTopRecoverable.hostReads_entries_ports_localAddr hR hmatch0.in_names inc hinc_mem
    unfold ConnectionPortsOk; dsimp only
    have hall : ∀ q ∈ (inc.proto ++ [Event.received x]).filterMap (fun (e : Event) => match e with
        | .sent s0 => some (s0.seg.header.srcPort, s0.seg.header.dstPort)
        | .received r0 => some (r0.seg.header.dstPort, r0.seg.header.srcPort)
        | _ => none), q = (inc.pair.localSocket.port, inc.pair.remoteSocket.port) := by
      intro q hq
      obtain ⟨e, he, hfe⟩ := List.mem_filterMap.mp hq
      rcases List.mem_append.mp he with he | he
      · obtain ⟨en, hen, hev⟩ := List.mem_filterMap.mp he
        cases en with
        | sent s0 n0 =>
          simp [Entry.event?] at hev; subst hev; simp only [Option.some.injEq] at hfe
          have h1 := hp_mem.1 s0 n0 hen; rw [← hfe, h1.1, h1.2.1]
        | received r0 m0 =>
          simp [Entry.event?] at hev; subst hev; simp only [Option.some.injEq] at hfe
          have h1 := hp_mem.2 r0 m0 hen; rw [← hfe, h1.1, h1.2.1]
        | wire w =>
          simp [Entry.event?] at hev; subst hev
          have hsh := htr0.1 (.wire w) hen
          cases w <;> simp at hsh hfe
        | user _ uc => cases uc <;> simp [Entry.event?] at hev; subst hev; simp at hfe
        | _ => simp [Entry.event?] at hev
      · simp only [List.mem_singleton] at he; subst he; simp only [Option.some.injEq] at hfe
        rw [← hfe, hfits.1, hfits.2.1]
    intro a ha b hb; rw [hall a ha, hall b hb]
  have hss_sync := hmatch0.state_sync hft
  have hntw : timeWait inc.agreed inc.proto = false := by rw [hss_sync.1, hst]
  have hnla : lastAck inc.agreed inc.proto = true → ourFinAcked inc.agreed inc.proto = false := by
    rw [hss_sync.2.2.1, hst]; simp
  have hrecv_net : RecvOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) inc.agreed inc.proto x :=
    TcpLayerTopHandshakeSynSentRecv.recvOk_preSync_np net _ inc.agreed inc.proto x
      hps hne (hrec net hnet) hecho hts hverd hinv hqd hrtt (hactok net hnet) hce hiw
  have hvalid' := TcpLayerTopDataArriveRfcCore.validTraceUntimed_snoc_nonProcess_open
    htr0.2.2.2.2.1 hmatch0.not_ended hmatch0.not_awaiting_rst hmatch0.not_pending_abort
    hnla hntw hports' rfl htime_p hne hnc hrecv_net
  have hloc_net : m.localAddress = net.localAddress := by
    rw [hfits.2.2]; unfold network at hnet
    cases hla : inc.pair.localSocket.address <;> cases hra : inc.pair.remoteSocket.address <;>
      simp [hla, hra] at hnet <;> subst hnet <;> rfl
  have htr1 := TcpLayerTopDataArriveRfcCore.endpointTraceUntimed_snoc_nonProcess_open
    htr0 hmatch0.no_pending_obl hmatch0.not_ended hntw hchallenge hph htime_tr0 hvalid'
    hloc_net hretRoute hmatch0.no_abort_call hne hflt
  have hinc1_ok : inc1.Ok (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key 0 tcpEndpointConfig
      (hostStaleOffer (toHostLog l) cs nm inc) (hostHandedOff (toHostLog l) cs nm inc) := by
    refine ⟨net, hnet, fun e0 he0 => ?_, by rw [show entries inc1.toConn.log = _ from hent1]; exact_flag htr1⟩
    simp only [inc1, List.mem_append, List.mem_singleton] at he0
    rcases he0 with he0 | rfl
    · exact hown_ok e0 he0
    · trivial
  obtain ⟨hnres, hnreop⟩ := start_not_reopened_not_resumed_of_synSent hR hst hcs_nm hmatch0
  have hreop1 : IncReopens (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key 0 (init ++ [inc1]) :=
    TcpLayerTopHandshakeSynRecvEndedLog.incReopens_snoc_end inc inc1 init
      (by rw [← hcs_nm]; exact hrec_nm.2.2.2.1) hnres rfl hnreop
  have contextual1 := TcpLayerTopDataRfcHostRx.incOk_snoc_received_non_stale hR hmatch0.in_names hcs_nm
    hRows.handOffs_complete (by simp [isTwSynDrop, hntw]) hinc1_ok
  have hR1 : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l ++ [.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩]) cs1 (tcpCookieTags cookieKey) :=
    TcpLayerTopDataRfcHostRx.hostReads_snoc_conn_received hR hmatch0.in_names hcs_nm
      hmatch0.not_ended hph
      (fun ev0 hev0 te hte => Nat.le_trans (hrel.clock_inv.host_time_le ev0 hev0 te hte)
        (by rw [hxt]; exact hnow_le_t))
      hfits ⟨by rw [hrst]; decide, by rw [hrst]; decide⟩ hreop1 hdispatch hRows.handOffs_complete contextual1
  have complete1 := TcpLayerTopFrameToListen.handOffsComplete_snoc_conn_ne
    (nm := nm) (x := ⟨some inc.pair, none, .entry (.received x m)⟩) hRows.handOffs_complete
    (fun _ impossible => nomatch impossible)
  obtain ⟨net0, readNet, _, trace1⟩ := contextual1
  change network inc.pair = some net0 at readNet
  rw [hnet] at readNet
  obtain rfl := Option.some.inj readNet
  change EndpointTraceUntimed _ _ _ _ _ inc1.agreed (entries inc1.log) inc1.start.isReopened
    (hostStaleOffer (toHostLog l ++ [.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩]) cs1 nm inc1)
    (hostHandedOff (toHostLog l ++ [.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩]) cs1 nm inc1) (inc1.own.any Ev.isRebuilt) at trace1
  rw [hent1] at trace1
  have hrep_ph : Report.aborted = resetReport inc.agreed inc.proto := by
    rw [resetReport, phase_synSent_of_row hmatch0 hst hsent, hntw]; rfl
  have htr2 : EndpointTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key net 0 tcpEndpointConfig
      inc.agreed ((entries inc.log ++ [.received x m]) ++ [.report t .aborted]) inc.start.isReopened
      (hostStaleOffer (toHostLog l ++ [.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩]) cs1 nm inc1)
      (hostHandedOff (toHostLog l ++ [.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩]) cs1 nm inc1) (inc1.own.any Ev.isRebuilt) := by
    refine TcpLayerTopDataRfcReactTrace.endpointTraceUntimed_snoc_nonWireReact
      (Or.inr (Or.inr ⟨t, .aborted, rfl⟩)) trace1
      (fun y hy => by
        rcases List.mem_append.mp hy with hy | hy
        · have := htime_tr0 y hy; rw [hxt] at this; exact this
        · simp only [List.mem_singleton] at hy; subst hy; simp only [Entry.time, hxt]; exact Nat.le_refl t)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro i hi_end
      have hi_eq : i = (entries inc.log).length := by simp at hi_end; omega
      subst hi_eq
      refine ⟨fun _ _ _ _ => ⟨t, ?_⟩, fun t0 c0 hi _ => by simp at hi⟩
      rw [hrep_ph, List.take_left]; rfl
    · intro i _ _ hi_end hi; have : i = (entries inc.log).length := by simp at hi_end; omega
      subst this; simp at hi
    · intro i _ hi_end hi; have : i = (entries inc.log).length := by simp at hi_end; omega
      subst this; simp at hi
    · intro i _ hi_end hi; have : i = (entries inc.log).length := by simp at hi_end; omega
      subst this; simp [probeTimedOut] at hi
    · intro i tu hi hlive0 hph0
      have hlt : i < (entries inc.log).length := by
        have hlen := (List.getElem?_eq_some_iff.mp hi).1
        simp only [List.length_append, List.length_singleton] at hlen
        by_contra hge
        have hieq : i = (entries inc.log).length := by omega
        subst hieq; simp at hi
      rw [List.getElem?_append_left hlt] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hlive0 hph0 ⊢
      obtain ⟨ha, hb0⟩ := hmatch0.no_pending_obl.2.2.2.2.1 i tu hi hlive0 hph0
      exact ⟨by simp; omega, fun hq0 => by have := hb0 hq0; simp; omega⟩
    · intro i tu hi hut
      have hlt : i < (entries inc.log).length := by
        have hlen := hi.elim (List.getElem?_eq_some_iff.mp · |>.1) (List.getElem?_eq_some_iff.mp · |>.1)
        simp only [List.length_append, List.length_singleton] at hlen
        by_contra hge
        have hieq : i = (entries inc.log).length := by omega
        subst hieq; simp at hi
      rw [List.getElem?_append_left hlt] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hut
      have := hmatch0.no_pending_obl.2.2.2.2.2.2.2.2.2.2.2.1 i tu hi hut; simp; omega
    · intro i _ hi_end hi; have : i = (entries inc.log).length := by simp at hi_end; omega
      subst this; simp at hi
    · intro _ _ h0; cases h0
    · intro _ _ h0; cases h0
    · intro _ _ h0; cases h0
    · intro _ _ h0; cases h0
    · intro _ _ h0; cases h0
    · intro _ _ _ _ h0; cases h0
    · intro t0 r0 hrep_eq
      injection hrep_eq with ht0 hr0; subst hr0
      have hresp : inResponse (entries inc.log ++ [Entry.received x m] ++ [Entry.report t .aborted])
          (entries inc.log).length (entries inc.log ++ [Entry.received x m]).length = true := by
        have hlen : (entries inc.log ++ [Entry.received x m]).length = (entries inc.log).length + 1 := by simp
        rw [hlen]; exact TcpProtoSpec.inResponse_next _ _
      exact Or.inl ⟨(entries inc.log).length, x, m, hresp, by simp, hrst,
        by rw [List.take_left]; exact hntw⟩
  have hinc2_ok : inc2.Ok (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key 0 tcpEndpointConfig
      (hostStaleOffer (toHostLog l ++ [.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩]) cs1 nm inc1)
      (hostHandedOff (toHostLog l ++ [.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩]) cs1 nm inc1) := by
    refine ⟨net, hnet, fun e0 he0 => ?_, by rw [show entries inc2.toConn.log = _ from hent2]; exact_flag htr2⟩
    simp only [inc2, inc1, List.mem_append, List.mem_singleton] at he0
    rcases he0 with (he0 | rfl) | rfl
    · exact hown_ok e0 he0
    · trivial
    · trivial
  have hcs2_fun : (fun n => if n = nm then init ++ [inc2] else cs1 n) = cs2 := by
    funext n; by_cases hn : n = nm <;> simp [cs2, cs1, hn]
  have hR2 : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev1, ev2])) cs2 (tcpCookieTags cookieKey) := by
    have hlog_eq : toHostLog (l ++ [ev1, ev2]) =
        (toHostLog l ++ [.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩]) ++
        [.conn nm ⟨none, none, .entry (.report t .aborted)⟩] := by
      rw [toHostLog_append]; simp [ev1, ev2, toHostLog, List.append_assoc]
    rw [hlog_eq, ← hcs2_fun]
    refine TcpLayerTopDataRfcReact.hostReads_snoc_conn_nonWireReact
      (nm := nm) (init := init) (last := inc1) (Or.inr (Or.inr ⟨t, .aborted, rfl⟩)) hR1
      (by rw [TcpLayerTopRecoverable.names_append]; exact List.mem_append_left _ hmatch0.in_names)
      (by simp [cs1]) ?_ hinc2_ok ?_ complete1
    · intro ev0 hev0 te hte
      rcases List.mem_append.mp hev0 with hev0 | hev0
      · exact Nat.le_trans (hrel.clock_inv.host_time_le ev0 hev0 te hte) hnow_le_t
      · simp only [List.mem_singleton] at hev0; subst hev0
        simp only [HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hte
        rw [← hte, hxt]; exact Nat.le_refl _
    · show nextStart inc1.toConn ≠ .listen
      unfold nextStart
      rw [show inc1.toConn.proto = inc.proto ++ [.received x] from hproto1,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      simp [hrst]
  have hquiet : ∀ h0 ∈ toHostLog [ev1, ev2], TcpLayerTopDataGeneralProcEvs.QuietOf nm t h0 := by
    intro h0 hh0
    simp only [ev1, ev2, toHostLog, List.mem_cons, List.not_mem_nil, or_false] at hh0
    rcases hh0 with rfl | rfl
    · exact ⟨_, rfl, rfl, by simp only [Ev.time, Entry.time]; exact congrArg some hxt⟩
    · exact ⟨_, rfl, rfl, rfl⟩
  let rowReset := resetRow ({ row with now := n', owes := true } : conn.Conn Bf Rn) cm
  have Hstep : TcpLayerTopFrameHost.SlotStep deviceMtu mem laws s s' cs cs2 l [ev1, ev2] t at_ row
      rowReset init inc inc2 :=
    { slot := hslot, at_row := hs'_at, count := hs'_cnt, other := hs'_other,
      generation_eq := rfl, cs_nm := hcs_nm, cs'_nm := ite_eq_left rfl,
      cs'_other := fun n hn => ite_eq_right hn,
      start_eq := rfl, pair_eq := rfl, carried_eq := rfl, agreed_eq := rfl,
      match0 := hmatch0, quiet := hquiet,
      clk_le := by rw [hs'_clk]; exact Nat.le_max_right _ _,
      reports_owed := fun _ => hs'_rep }
  have hwf0 := hRows.slot_wf at_ row hslot
  have hno2 := TcpLayerTopDataArriveRst.noPendingEndpointObligations_snoc_reset_report
    tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened x m t .aborted hrst hflt
    hmatch0.no_pending_obl
  have hsyns2 : crossingSyns inc2.proto = false →
      ∀ s1 ∈ ourSyns inc2.proto, ∀ s2 ∈ ourSyns inc2.proto, s1.wsValues.isEmpty = s2.wsValues.isEmpty := by
    rw [hproto2, TcpLayerTopDataArriveRfcCore.crossingSyns_snoc_nonProcess _ _ hne,
      TcpLayerTopDataRfcRx.ourSyns_snoc_received]
    exact hRows.all_syns_ws nm hmatch0.in_names inc hinc_mem
  have hnoListen2 : nextStart inc2.toConn ≠ .listen := by
    unfold nextStart
    rw [show inc2.toConn.proto = inc.proto ++ [.received x] from hproto2,
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    simp [hrst]
  have hreopClean' : ∀ nm0 ∈ names (toHostLog (l ++ [ev1, ev2])), ∀ inc0 ∈ cs2 nm0,
      ∀ y m0, (inc0.start = .reopened ∧
        inc0.carried.getLast? = some (.entry (.received y m0))) →
        y.d.queued = [] ∧ y.seg.header.flags.fin = false := by
    intro nm0 hnm0 inc0 hinc0 y m0 hcar
    have hnm_l := (TcpLayerTopFrameHost.names_after Hstep nm0).mp hnm0
    rcases TcpLayerTopFrameHost.mem_cs' Hstep hinc0 with ⟨rfl, hp⟩ | ⟨rfl, rfl⟩ | ⟨_, hold⟩
    · exact hRows.reopen_no_syn_data _ hnm_l inc0 (TcpLayerTopFrameHost.mem_init Hstep hp) y m0 hcar
    · exact hRows.reopen_no_syn_data _ hnm_l inc hinc_mem y m0 hcar
    · exact hRows.reopen_no_syn_data _ hnm_l inc0 hold y m0 hcar
  have hlisClean' : ∀ nm0 ∈ names (toHostLog (l ++ [ev1, ev2])), ∀ inc0 ∈ cs2 nm0,
      nextStart inc0.toConn = .listen → proj (entries (startPrefix inc0.agreed inc0.log)) = [] := by
    intro nm0 hnm0 inc0 hinc0 hnl
    have hnm_l := (TcpLayerTopFrameHost.names_after Hstep nm0).mp hnm0
    rcases TcpLayerTopFrameHost.mem_cs' Hstep hinc0 with ⟨rfl, hp⟩ | ⟨rfl, rfl⟩ | ⟨_, hold⟩
    · exact hRows.listen_start_clean _ hnm_l inc0 (TcpLayerTopFrameHost.mem_init Hstep hp) hnl
    · exact False.elim (hnoListen2 hnl)
    · exact hRows.listen_start_clean _ hnm_l inc0 hold hnl
  have hchangedRows : TcpLayerTopFrameHostRows.ChangedRows mem laws config key cookieKey deviceMtu s' cs2
      (l ++ [ev1, ev2]) at_ rowReset inc2 := by
    refine
      { cold_mask_sound := hsound
        live_no_reset := fun hc => (hc rfl).elim
        live_no_close_report := fun hc => (hc rfl).elim
        est_fin_none := fun he => by cases he
        est_recv_fin := fun he => by cases he
        closed_fin_none := fun _ => rfl
        iss_lt := hRows.iss_lt at_ row hslot
        rx_shift_eq := hRows.rx_shift_eq at_ row hslot
        retrans_limits_wf := hRows.retrans_limits_wf at_ row hslot
        next_rtt_default := hRows.next_rtt_default at_ row hslot
        syn_una_iss_sync := fun hf => hf.elim
        ts_offset_sync := fun hf => hf.elim
        receive_shift_sync := fun hf => hf.elim
        pre_sync_clean := by
          refine ⟨fun _ => ?_, fun h0 => conn.State.noConfusion h0, fun h0 => conn.State.noConfusion h0⟩
          have hfw := hwf0.connected hft
          exact hfw.window_limit
        send_max_le_buf := fun hf => hf.elim
        reopen_no_syn_data := fun y m0 hcar => hRows.reopen_no_syn_data _ hmatch0.in_names inc hinc_mem y m0 hcar
        listen_start_clean := fun hnl => False.elim (hnoListen2 hnl)
        all_syns_ws := hsyns2
        slot_wf := ?_
        closed_inc_ended := fun _ => ?_
        reopen_saved_sync := fun _ hftw => by cases hftw }
    · exact hwf0.ended hwf0.recv_ring (TcpLayerTopCloseHelpers.ringWf_clear hwf0.send_ring) rfl
        (TcpLayerTopTimersTickCloseRow.runsInv_cleared _ _ _ _) (TcpLayerTopTimersTickCloseRow.runsInv_cleared _ _ _ _)
        (by change TcpLayerTopCloseSpec.resetOwes row.reset = _; rw [hnr]; rfl) hdef0
    · have ent : entries inc2.log = entries inc.log ++ [.received x m, .report t .aborted] := by
        rw [hent2]; simp
      exact TcpLayerTopTimersTickLogParts.ClosedIncOk.of_ended hend2 hnet
        (by rw [hproto2]; exact TcpLayerTopDataArriveRst.owedReplies_snoc_reset inc.agreed inc.proto x hrst)
        (by rw [hproto2]; exact TcpLayerTopDataArriveRfcCore.pendingAbort_snoc_rx inc.agreed inc.proto x)
        (by rw [ent]; exact (by exact_flag hno2))
        (TcpLayerTopDataRelOnTime.closed_inc_ended_timed_of_rowsInv hrel'.clock_inv hR2
          hreopClean' hlisClean' ((TcpLayerTopFrameHost.names_after Hstep nm).mpr hmatch0.in_names)
          (by simp [cs2]) hend2)
  have hchangedPairs : TcpLayerTopFrameHost.ChangedPairs mem s' at_ rowReset :=
    { unique_tcb := fun _ _ _ _ hf1 _ => False.elim hf1 }
  have hRows' := TcpLayerTopFrameHostRows.rowsInv_after (way := .of_arrival (.inl hne)) Hstep hR hRows hR2 hrel'.clock_inv
    hchangedRows hchangedPairs hlive (fun notClosed => False.elim (notClosed rfl))
    (by
      intro n y u member impossible
      simp only [ev1, ev2, toHostLog, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with first | second
      · obtain rfl := (HostEv.conn.inj first).2; cases impossible
      · obtain rfl := (HostEv.conn.inj second).2; cases impossible)
  have hNB' := TcpLayerTopFrameHostDue.notBefore_after Hstep hRows hNB
    { rtt_min_floor := hNB.rtt_min_floor at_ row hslot
      timers_wake_eq := by simp only [rowReset, resetRow, conn.Timers.NONE_eq, Nat.min_self]
      user_timeout_valid := fun h0 => False.elim (h0 rfl)
      idle_positive_and_eligible := fun h0 =>
        False.elim (h0 (by simp only [rowReset, resetRow, conn.Timers.NONE_eq]))
      idle_deadlines_exact := ⟨by simp only [rowReset, resetRow, conn.Timers.NONE_eq, Nat.min_self],
        fun _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩,
        fun _ => by
          refine ⟨?_, ?_⟩
          · unfold keepAliveDeadline; simp [rowReset, resetRow]
          · unfold userTimeoutDeadline; simp [rowReset, resetRow],
        KaOwedDue.of_no rfl⟩
      time_wait_only := fun _ => ⟨by simp only [rowReset, resetRow, conn.Timers.NONE_eq], rfl⟩
      rto_floor := fun ha => (ha.2.1 rfl).elim
      persist_floor := fun ha => (ha.2.1 rfl).elim
      persist_at_una := fun ha => (ha.2.1 rfl).elim
      time_wait_exact := fun ha => (ha.2.1 rfl).elim }
  have hDue' := TcpLayerTopFrameHostDue.due_after Hstep hRows hDue
    { owed_conn_replies := fun ha => (ha.2.1 rfl).elim
      active_open_syn_due := fun ha => (ha.2.1 rfl).elim
      ack_deadline_armed := fun _ _ ha => (ha.2.1 rfl).elim
      unacked_rto_armed := fun _ ha => (ha.2.1 rfl).elim
      unacked_retransmit_armed := fun ha => (ha.2.1 rfl).elim
      window_waits := fun ha => (ha.2.1 rfl).elim
      fin_queued_progress := fun ha => (ha.2.1 rfl).elim
      fin_queued_ready := fun ha => (ha.2.1 rfl).elim
      text_kept := fun ha => (ha.2.1 rfl).elim
      resend_kept := fun ha => (ha.2.1 rfl).elim
      unsent_progress := fun ha => (ha.2.1 rfl).elim
      pending_reset_tracked := fun h0 => False.elim (h0 hnr) }
  refine ⟨cs2, hR2, hRows', hNB', hDue', fun hold => ?_⟩
  exact recordsInv_of_closed_or_listen hold hRows hs'_cnt hs'_other
    (fun n hn _ => ite_eq_right hn) (fun n hn => .inl (ite_eq_right hn)) hslot hs'_at (Or.inl rfl)
    (fun _ => by
      rw [show cs2 (slotRecordId at_ rowReset) = init ++ [inc2] from ite_eq_left rfl]
      exact TcpLayerTopCloseRowEnd.rowEnd_of_accepted_reset hR hRows hslot hft hcs_nm hmatch0 hrst
        (fun rs read => by rw [hqd, read]; rfl) ⟨rfl, rfl, rfl, rfl⟩ rfl)

end

#print axioms synSent_drop_step_records
#print axioms synSent_reset_step_records
end TcpLayerTopRowsInvPlusArriveSynSent
