import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrive.DuePlus.SelectedTickPlusReceipt
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Data.Align.AckDeadlinesAndFreshOfRecoverable
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.Arrive.RfcCore.RowMatch
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Step.IncReopensSnocLastNonProcess
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Traces
import TcpLayer.Lemmas.Data.Arrive.Rst.ArriveResetStepWith
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.HostBurst.InternalConnEvFlatMapEmpty
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.RelOnTime
import TcpLayer.Lemmas.Data.Rfc.HostRx.HostReadsSnocConnReceived
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Resumed
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Spec.ReducedThisWindowSnocNp
import TcpLayer.Lemmas.Recoverable.Ports
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.RowsInvPlus.Arrive.OpenData.FinishOpenDueUntakenPlus
import TcpLayer.Lemmas.RowsInvPlus.Close.ArriveResetRecordsStep
import TcpLayer.Lemmas.RowsInvPlus.Proc
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.TwRecords.SavedEstTwReopen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock step_clock_eq)
open TcpLayerTickRowForTake TcpLayerTopTimersTickSlot TcpLayerTopTimersTickRelOut
open TcpLayerTopTimersTickReturnRun (R2Hit)
open TcpLayerTopRowRecovery TcpLayerTopRowReads TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusSteps TcpLayerTopRowsInvPlusArrive
open TcpLayerTopRowsInvPlusProc TcpLayerTopRowsInvPlusClose
open TcpLayerTopDataGeneralDefs (TcpObsEq tcpTopRel_of_obsEq tcpTopRel_of_obsEq_with_records)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxAction TcpLayerTopDataGeneralRxRecv
open TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralOpenBranch TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut UrgentSet)
open TcpLayerTopDataKept TcpLayerTopDataHostBurst TcpLayerTopDataRelOnTime
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx TcpLayerTopDataRfcHostRx TcpLayerTopDataRfcReact
open TcpLayerTopDataArrivePrep TcpLayerTopDataArriveRfcCore TcpLayerTopDataArriveRst
open TcpLayerTopDataArriveQuiet (effNow_route_eq fin_bit_u8_false_of_nat flags_fin_false_of_u8)
open TcpLayerTopDataArriveQuietInputs (DataQuietGoPlusStep recordsInv_of_now_bump
  tcpTopInvPlus_of_obsEq)
open TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseArriveUntaken (takes_arrive_of_take_with_ce decode_received_ok_hdr_facts
  NetMatches dg_addresses_ok find_for_conn_ends toAddr)
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed)
open TcpLayerTopCloseArriveClosingGo (below_of_dgArrival takeSeg_facts runSack runSackLen)
open TcpLayerTopCloseArrivePeerFin (open_data_has_four_tuple open_data_state_ne
  open_data_sync_state open_data_open_with_state open_data_state6 open_data_ack_always_go
  take_general_open_ticked take_general_open_ticked_closed fin_bit_u8_of_nat flags_fin_of_u8)
open TcpLayerTopCloseArriveDuePlus (IsCloseOrOpenState)
open TcpLayerTopHandshakeSpecs TcpLayerTopHandshakeRowSpecs TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs TcpLayerTopHandshakeConnOps TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeHostLog TcpLayerTopHandshakeArriveDispatch TcpLayerTopHandshakeListenSynTrace
open TcpLayerTopHandshakeArriveListenSyn
open TcpLayerTopFrameHost TcpLayerTopFrameHostDue
open TcpLayerTopCloseArriveTwListener (listener_dispatch ends_pair listener_row_reads OfferTimestampsRead)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerScoreboard (ok_inj bind_ok_inv)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusArriveOpenData

section CoreSteps

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **`ProcOut` + `RowRecords` gives a carried `RecordsStep`.**
Discharges `ReopenKept` unconditionally from `ProcRowOk.from_tw_clear`. -/
theorem arrive_process_step_records_of_out
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore} {rest : List (CallsEv Msg)} {urg : Option Nat}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hft : HasFourTuple row.state)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hout : ProcOut mem laws config key s' cs l
      ((tcpHostForm config.receive_bytes key).clock l now) at_ row row' init inc x m rest inc' urg)
    (hrecords : RowRecords (runsLaw laws) row inc → RowRecords (runsLaw laws) row' inc')
    (hs'_clk : s'.clock.val = max (callTime now) s.clock.val)
    (hs'_owed : s'.owed = s.owed) (hs'_start : s'.owed_start = s.owed_start)
    (hs'_len : s'.owed_len = s.owed_len) (hs'_key : s'.key = s.key) (hs'_turn : s'.turn = s.turn)
    (hs'_rep : s'.reports_owed = (s.reports_owed || row.reports.pending || row'.reports.pending))
    (hs'_adv : s'.advice_owed = s.advice_owed)
    (hs'_dm : s'.deferred_mask = s.deferred_mask) (hs'_da : s'.deferred_at = s.deferred_at)
    (hs'_cnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hs'_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some row'))
    (hss : row.state ≠ .SynSent ∨ row'.state ≠ .TimeWait := by proc_ss)
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let es := procEv (slotRecordId at_ row) inc.pair x m :: rest
    TcpTopRel mem laws config key s' (l ++ es) (h ++ [.below b]) ∧
    r.At t es ∧
    OnTime r l es t t ∧
    RecordsStep mem laws config key s cs s' (l ++ es) := by
  have ht_eq : (tcpHostForm config.receive_bytes key).clock l now = s'.clock.val := by
    rw [hs'_clk, hrel.clock_inv.clock_eq]
    rfl
  refine arrive_process_step_records (cs' := Function.update cs (slotRecordId at_ row) (init ++ [inc']))
    (hdtw := TcpLayerTopDataGeneralGo.procOut_deferredTwLive hrel hNB hslot hft hcs_nm hmatch0 hout
      (by
        have h2 := TcpLayerTopDataKept.latest_le_clock (receiveBytes := config.receive_bytes)
          (key := key) l now
        rw [← hrel.clock_inv.clock_eq] at h2
        exact h2) hss)
    hrel hR hRows hNB hDue hslot hft hcs_nm hmatch0 hout.time hb hout.rest_internal
    (fun hnone e he r hqr => by
      obtain ⟨n, hsome, _⟩ := hout.rest_reports e he r hqr
      rw [hnone] at hsome; cases hsome)
    hout.rest_urgent
    (by simp) (fun n hne => by simp [hne])
    hout.reads hout.carried hout.syns hout.acks
    hs'_clk hs'_owed hs'_start hs'_len hs'_key hs'_turn hs'_rep hs'_adv hs'_dm hs'_da
    hs'_cnt hs'_other hs'_at
    hout.gen hout.ends hout.not_closed hout.not_listen (by rw [← ht_eq]; exact hout.now_le)
    hout.deferred hout.reports_none hout.reports_some hout.advice hout.ok hrecords
    (fun _ hftw => by rw [hout.ok.from_tw_clear] at hftw; cases hftw)

/-- **Carried non-`.process` arrival step on an open-data row (`RecordsStep` + `TcpTopRel`).**
Uses `TcpLayerTopRowsInvPlusProc.arrive_process_step_records` with `rest := []`, `urg := none`
and `rowRecords_nonProcess_open`. -/
theorem arrive_nonProcess_step_records
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row : conn.Conn Bf Rn}
    {ak ow ece : Bool} {ch : conn.ChallengeLimit} {cm : U8}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hopen : IsCloseOrOpenState row.state)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hact : IsNonProcessReply x.d.action)
    (hnc : crossingSynAck inc.proto x = false)
    (hq : ∀ rs, receiveState inc.agreed inc.proto = some rs → x.d.queued = rs.queued)
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hrow_now : x.t = row.now.val)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
      inc.agreed (entries inc.log) x)
    (hrecv : ∀ net, network inc.pair = some net →
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x)
    (hs'_clk : s'.clock.val = max (callTime now) s.clock.val)
    (hs'_owed : s'.owed = s.owed) (hs'_start : s'.owed_start = s.owed_start)
    (hs'_len : s'.owed_len = s.owed_len) (hs'_key : s'.key = s.key) (hs'_turn : s'.turn = s.turn)
    (hs'_rep : s'.reports_owed = (s.reports_owed || row.reports.pending || row.reports.pending))
    (hs'_adv : s'.advice_owed = s.advice_owed)
    (hs'_dm : s'.deferred_mask = s.deferred_mask) (hs'_da : s'.deferred_at = s.deferred_at)
    (hs'_cnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hs'_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ =
      ok (some (owing row ak ow ch ece cm)))
    (hece_eq : ece = row.ecn.ece_owed)
    (hchal_le : ch.count.val ≤ row.settings.challenge_limit.val)
    (hchal_sync : ch = row.challenge ∨
      ∃ after_ch, conn.Conn.owe_challenge_ack
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row = ok after_ch ∧
        ch = after_ch.challenge ∧
        (TcpLayerTopCloseArriveSyncSpec.challengeAckAvailable row = true →
          ∀ (rb' : Usize) (k' : Std.Array U8 32#usize),
            challengeAnswered (tcpLocalConfigOf rb' k') inc.agreed inc.proto x = true))
    (hnow' : row.now.val ≤ s'.clock.val)
    (hdef' : (cm.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (hcold' : ColdMaskSound (owing row ak ow ch ece cm))
    (howes_mono : row.owes = true → ow = true)
    (hack_mono : row.ack_owed = true → ak = true)
    (hreply_owes : x.d.action = .replyAck → RowReadyOrDeferred (owing row ak ow ch ece cm))
    (hreply_ack : x.d.action = .replyAck → ak = true)
    (hts_sync' : row.agreed.stamps = conn.Stamps.On →
      ∀ tc, tsState inc.agreed (inc.proto ++ [.received x]) = some tc →
        tc.st.tsRecent = UInt32.ofNat row.ts_recent.val ∧
        tc.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧
        tc.lastRecordMs = row.recv_cold.ts_recent_at.val ∧
        (tc.st.tsRecentValid = false →
          TcpProtoSpec.tsIdleLimitMs < row.now.val - row.recv_cold.ts_recent_at.val) ∧
        row.last_ack_sent.val ≤ row.recv.next.val ∧
        row.recv.edge.val - row.last_ack_sent.val ≤ 1073741824)
    (hece_sync' : eceOn (inc.proto ++ [.received x]) = true ↔ ece = true)
    (hlim' : (cm.val &&& conn.COLD_LIMITED.val) = (row.cold_mask.val &&& conn.COLD_LIMITED.val))
    (hiw' : (cm.val &&& conn.COLD_IW.val) = (row.cold_mask.val &&& conn.COLD_IW.val))
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let nm := slotRecordId at_ row
    let ev : CallsEv Msg := .host (.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩)
    TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ [.below b]) ∧
    r.At t [ev] ∧
    OnTime r l [ev] t t ∧
    RecordsStep mem laws config key s cs s' (l ++ [ev]) := by
  intro r t nm ev
  let row' : conn.Conn Bf Rn := owing row ak ow ch ece cm
  let inc' : Inc Msg := { inc with own := inc.own ++ [.entry (.received x m)] }
  let cs' : Nat → List (Inc Msg) := fun n => if n = nm then init ++ [inc'] else cs n
  have hne := isNonProcessReply_ne_process hact
  have hft : HasFourTuple row.state := hopen.four
  have hne_st := hopen.ne_all
  have hphase : phase inc.agreed inc.proto = .synchronized := by
    rw [hmatch0.phase_eq]
    cases hst : row.state <;> simp [IsCloseOrOpenState, IsOpenDataState, hst] at hopen <;> simp [rowPhase, hst]
  have hph_ne : phase inc.agreed inc.proto ≠ .start := by rw [hphase]; nofun
  have hpeer := TcpLayerTopHandshakeSynRecvEndNextResumed.peerSyn_isSome_of_synchronized _ _ hphase
  have hclk := hrel.clock_inv
  have ht_val : t = max (callTime now) s.clock.val := by
    change max (callTime now) ((tcpHostForm config.receive_bytes key).latest l) = max (callTime now) s.clock.val
    rw [← hclk.clock_eq]
  have hle_l : r.latest l ≤ t := latest_le_clock l now
  have hnow_le_t : s.clock.val ≤ t := by rw [ht_val]; omega
  have hproto_inc' : inc'.proto = inc.proto ++ [.received x] := by
    show proj (entries (inc.carried ++ (inc.own ++ [.entry (.received x m)]))) =
      proj (entries (inc.carried ++ inc.own)) ++ [.received x]
    rw [← List.append_assoc, entries_snoc_entry, TcpLayerTopRowRecovery.proj_snoc_received]
  have hent_inc' : entries inc'.log = entries inc.log ++ [.received x m] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.received x m)])) =
      entries (inc.carried ++ inc.own) ++ [.received x m]
    rw [← List.append_assoc, entries_snoc_entry]
  have hinc_mem : inc ∈ cs nm := by rw [hcs_nm]; simp
  have hrec_nm := hR.1 nm hmatch0.in_names
  have hinc_ok0 := hrec_nm.2.2.2.2.2.2.2.2 inc hinc_mem
  have hwf0 := hRows.slot_wf at_ row hslot
  have hft_wf0 := hwf0.connected hft
  have hflt_row : row.send.iss.val ≤ row.send.una.val ∧ row.send.una.val ≤ row.send.max.val ∧
      row.send.max.val - row.send.una.val ≤ 1073741826 :=
    ⟨hft_wf0.iss_le_una, Nat.le_trans hft_wf0.una_le_next hft_wf0.next_le_max, (span_of_room hft_wf0.send_room)⟩
  have hflt_at : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤ 2147483648 := by
    intro hiss_some
    by_cases hlt : row.send.iss.val < row.send.max.val
    · have hs := hmatch0.snd_sync hft hlt
      rw [hs.2.1, hs.2.2.1, UInt32.toNat_sub]
      simp only [TcpLayerArrive.ofNat32, Nat.reducePow]
      omega
    · have heq_im : row.send.max.val = row.send.iss.val := by omega
      have hnil := (hmatch0.unsent_syn_no_syns hft heq_im).1
      have hnone := TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto hnil
      rw [hnone] at hiss_some; cases hiss_some
  -- 1. `inc'.Ok` and `HostReads`:
  have hinc'_ok : inc'.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
    obtain ⟨net, hnet, hown_ok, htr0⟩ := hinc_ok0
    refine ⟨net, hnet, ?_, ?_⟩
    · intro e0 he0
      simp only [inc', List.mem_append, List.mem_singleton] at he0
      rcases he0 with he0 | rfl
      · exact hown_ok e0 he0
      · trivial
    · have hvalid0 := htr0.2.2.2.2.1
      have htime_tr : ∀ y ∈ entries inc.log, y.time ≤ x.t := by
        intro y hy
        have h1' := inc_entries_time_le_of_host_le hR hclk.host_time_le hmatch0.in_names inc hinc_mem y hy
        rw [hxt]; exact Nat.le_trans h1' hnow_le_t
      have htime_p : ∀ last0, inc.proto.getLast? = some last0 → last0.time ≤ x.t := by
        intro last0 hl0
        have h1' := inc_proto_time_le_of_host_le hR hclk.host_time_le hmatch0.in_names inc hinc_mem last0
          (List.mem_of_getLast? hl0)
        rw [hxt]; exact Nat.le_trans h1' hnow_le_t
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
              have hsh := htr0.1 (.wire w) hen; cases w <;> simp at hsh hfe
            | user _ uc => cases uc <;> simp [Entry.event?] at hev; subst hev; simp at hfe
            | _ => simp [Entry.event?] at hev
          · simp only [List.mem_singleton] at he; subst he; simp only [Option.some.injEq] at hfe
            rw [← hfe, hfits.1, hfits.2.1]
        intro a ha b hb; rw [hall a ha, hall b hb]
      have hss := hmatch0.state_sync hft
      have hntw_p : timeWait inc.agreed inc.proto = false := by
        rw [hss.1]; cases hs : row.state <;> first | exact absurd hs hne_st.2.1 | rfl
      have hnla_p : lastAck inc.agreed inc.proto = true → ourFinAcked inc.agreed inc.proto = false := by
        rw [hss.2.2.1, hss.2.2.2]; cases hs : row.state <;> simp
      have hvalid' := validTraceUntimed_snoc_nonProcess_open hvalid0 hmatch0.not_ended
        hmatch0.not_awaiting_rst hmatch0.not_pending_abort hnla_p hntw_p
        hports' rfl htime_p hne hnc (hrecv net hnet)
      have hloc_net : m.localAddress = net.localAddress := by
        rw [hfits.2.2]
        unfold network at hnet
        cases hla : inc.pair.localSocket.address <;> cases hra : inc.pair.remoteSocket.address <;>
          simp [hla, hra] at hnet <;> (subst hnet; rfl)
      rw [show entries inc'.toConn.log = entries inc.log ++ [.received x m] from hent_inc']
      exact endpointTraceUntimed_snoc_nonProcess_open htr0 hmatch0.no_pending_obl
        hmatch0.not_ended hntw_p hchallenge hph_ne htime_tr hvalid' hloc_net hretRoute
        hmatch0.no_abort_call hne hflt_at
  have hreop_nm' : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (init ++ [inc']) :=
    TcpLayerTopDataArriveRfcCore.incReopens_snoc_last_nonProcess
      (by rw [← hcs_nm]; exact hrec_nm.2.2.2.1)
      (by rw [← hcs_nm]; exact hrec_nm.2.1)
      (by rw [← hcs_nm]; exact hrec_nm.2.2.1)
      hact
      (fun net hnet => by
        obtain ⟨net0, hnet0, _, htr'⟩ := hinc'_ok
        rw [show inc'.pair = inc.pair from rfl, hnet] at hnet0
        obtain rfl := Option.some.inj hnet0
        have h1 := htr'.2.2.2.2.1
        rw [show proj (entries inc'.log) = inc.proto ++ [.received x] from hproto_inc'] at h1
        exact h1)
      (fun prev hprev e0 he0 => by
        have hmem_p : prev ∈ cs nm := by rw [hcs_nm]; exact List.mem_append_left _ hprev
        have h1' := inc_proto_time_le_of_host_le hR hclk.host_time_le hmatch0.in_names prev hmem_p e0
          (List.mem_of_getLast? he0)
        rw [hxt]; exact Nat.le_trans h1' hnow_le_t)
  have hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs' := by
    rw [toHostLog_append]
    exact hostReads_snoc_conn_received hR hmatch0.in_names hcs_nm hmatch0.not_ended hph_ne
      (fun ev0 hev0 te hte => Nat.le_trans (hclk.host_time_le ev0 hev0 te hte) (by rw [hxt]; exact hnow_le_t))
      hinc'_ok hfits ⟨by rcases hact with h0 | h0 <;> simp [h0], by rcases hact with h0 | h0 <;> simp [h0]⟩
      hreop_nm' hdispatch
  -- 2. `RowMatchesInc` on `row'`:
  have hrn : row.state ≠ .SynSent → ∀ rs, receiveState inc.agreed inc.proto = some rs → x.d.rcvNxt = rs.next := by
    intro hne_ss rs hrs
    obtain ⟨net0, hnet0, _, _⟩ := hinc_ok0
    have hsy : synced inc.agreed inc.proto = true := by
      unfold synced; rw [hphase]
    have hro := ((hrecv net0 hnet0).2.2.2.2.2.2.2.2.2.2 hsy).2.1
    unfold RcvNxtOk at hro; rw [hrs] at hro; exact hro
  have hmatch' : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) nm row' inc' :=
    rowMatchesInc_snoc_nonProcess_open (bufLaw laws) (runsLaw laws) hft hmatch0 hact hnc hq hflt_at
      hflt_row hft_wf0.window_limit (hrn hne_st.2.2.2.2) hack_mono
      (fun hrep => ⟨hreply_ack hrep, hne_st.2.2.2.2⟩)
      (fun p hp => by
        cases p <;> first
          | exact absurd (by decide) hp
          | simp [row', TcpLayerTopFrame.Part.Same, owing, TcpLayerUser.connSynTimestampOffer])
      ⟨rfl, rfl, rfl⟩ hts_sync' hece_sync'
  -- 3. `ProcRowOk` on `row'` (`s'`, `l ++ [ev]`):
  have hact0 : ActiveRowInc mem laws s cs l at_ row inc :=
    ⟨hslot, hne_st.1, by rw [hcs_nm]; simp, hmatch0⟩
  have hnames_eq : ∀ n, n ∈ names (toHostLog (l ++ [ev])) ↔ n ∈ names (toHostLog l) := by
    intro n
    rw [toHostLog_append, TcpLayerTopHandshakeHostLog.names_append, List.mem_append]
    simp only [ev, toHostLog, names, List.mem_singleton]
    exact ⟨fun h0 => h0.elim id (fun heq => heq ▸ hmatch0.in_names), Or.inl⟩
  have hrow_rd_mono : RowReadyOrDeferred row → RowReadyOrDeferred row' := by
    intro h0; rcases h0 with ho | hd
    · exact Or.inl (howes_mono ho)
    · exact Or.inr (by change (cm.val &&& conn.COLD_DEFERRED.val) ≠ 0; rw [hdef']; exact hd)
  have hsyns' : crossingSyns inc'.proto = false →
      (∀ s1 ∈ ourSyns inc'.proto, ∀ s2 ∈ ourSyns inc'.proto, s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
      (∀ s1 ∈ peerSyns inc'.proto, ∀ s2 ∈ peerSyns inc'.proto, s1.wsValues.isEmpty = s2.wsValues.isEmpty) := by
    intro hcr
    rw [hproto_inc', TcpLayerTopHandshakeSynSentDropSpec.crossingSyns_snoc_np hne] at hcr
    rw [hproto_inc', TcpLayerTopRowsInvPlusClose.ourSyns_snoc_received,
      TcpLayerTopHandshakeSynSentDropSpec.peerSyns_snoc_np hne hnc]
    exact hRows.all_syns_ws nm hmatch0.in_names inc hinc_mem hcr
  have hack' : r.Recoverable l t →
      AckDeadlinesOkCalls (l ++ [ev]) nm inc'.agreed inc'.proto ∧
      ∀ idx rx, inc'.proto[idx]? = some (.received rx) →
        needsAck inc'.agreed (inc'.proto.take idx) rx = true →
        rx.t + ackDelayMs ≤ t →
        (∃ k tx, idx < k ∧ k < inc'.proto.length ∧ inc'.proto[k]? = some (.sent tx) ∧
          tx.t < rx.t + ackDelayMs ∧ acksRx inc'.agreed (inc'.proto.take idx) rx tx = true) ∨
        AckDeferredBelow (l ++ [ev]) nm rx := by
    intro hrec
    have hsub : ∀ z ∈ l, z ∈ l ++ [ev] := fun _ hz => List.mem_append_left _ hz
    have hproto_le_l : ∀ ev0 ∈ inc.proto, ev0.time ≤ t := by
      intro ev0 hev0
      have h1' := inc_proto_time_le_of_host_le hR hclk.host_time_le hmatch0.in_names inc hinc_mem ev0 hev0
      rw [hclk.clock_eq] at h1'; exact Nat.le_trans h1' hle_l
    obtain ⟨hd0, hfr0⟩ := TcpLayerTopDataAlign.ackDeadlines_and_fresh_of_recoverable hrec hR hmatch0.in_names
      hcs_nm hmatch0.not_ended (hRows.reopen_no_syn_data nm hmatch0.in_names)
      (hRows.listen_start_clean nm hmatch0.in_names) hproto_le_l
    rw [hproto_inc']
    refine ⟨?_, ?_⟩
    · intro idx j rx hij hidx hneeds ⟨ej, hej, hle_ej⟩
      have hlt_idx : idx < inc.proto.length := by
        have hle_i : idx ≤ inc.proto.length := by
          have := (List.getElem?_eq_some_iff.mp hidx).1; simp at this; omega
        rcases Nat.lt_or_eq_of_le hle_i with hlt | heq
        · exact hlt
        · subst heq; simp at hidx; subst hidx
          unfold needsAck at hneeds; rw [rx_taken_false_of_ne_process hne] at hneeds; cases hneeds
      rw [getElem?_snoc_lt hlt_idx] at hidx
      rw [take_snoc_of_le (Nat.le_of_lt hlt_idx)] at hneeds
      have hle_j : j ≤ inc.proto.length := by
        have := (List.getElem?_eq_some_iff.mp hej).1; simp at this; omega
      rcases Nat.lt_or_eq_of_le hle_j with hltj | heqj
      · rw [getElem?_snoc_lt hltj] at hej
        rcases hd0 idx j rx hij hidx hneeds ⟨ej, hej, hle_ej⟩ with ⟨k, tx, hik, hkj, hk, htk, hacks⟩ | hdb
        · left
          exact ⟨k, tx, hik, hkj, by rw [getElem?_snoc_lt (by omega)]; exact hk, htk,
            by rw [take_snoc_of_le (Nat.le_of_lt hlt_idx)]; exact hacks⟩
        · exact Or.inr (TcpLayerTopDataKept.ackDeferredBelow_mono hsub hdb)
      · subst heqj; simp at hej; subst hej
        have hxt_le : rx.t + ackDelayMs ≤ t := by simpa [Event.time, hxt] using hle_ej
        rcases hfr0 idx rx hidx hneeds hxt_le with ⟨k, tx, hik, hkl, hk, htk, hacks⟩ | hdb
        · left
          exact ⟨k, tx, hik, hkl, by rw [getElem?_snoc_lt hkl]; exact hk, htk,
            by rw [take_snoc_of_le (Nat.le_of_lt hlt_idx)]; exact hacks⟩
        · exact Or.inr (TcpLayerTopDataKept.ackDeferredBelow_mono hsub hdb)
    · intro idx rx hidx hneeds hle_t
      have hlt_idx : idx < inc.proto.length := by
        have hle_i : idx ≤ inc.proto.length := by
          have := (List.getElem?_eq_some_iff.mp hidx).1; simp at this; omega
        rcases Nat.lt_or_eq_of_le hle_i with hlt | heq
        · exact hlt
        · subst heq; simp at hidx; subst hidx
          unfold needsAck at hneeds; rw [rx_taken_false_of_ne_process hne] at hneeds; cases hneeds
      rw [getElem?_snoc_lt hlt_idx] at hidx
      rw [take_snoc_of_le (Nat.le_of_lt hlt_idx)] at hneeds
      rcases hfr0 idx rx hidx hneeds hle_t with ⟨k, tx, hik, hkl, hk, htk, hacks⟩ | hdb
      · left
        exact ⟨k, tx, hik, by simp; omega, by rw [getElem?_snoc_lt hkl]; exact hk, htk,
          by rw [take_snoc_of_le (Nat.le_of_lt hlt_idx)]; exact hacks⟩
      · exact Or.inr (TcpLayerTopDataKept.ackDeferredBelow_mono hsub hdb)
  have hfrom_tw : row'.reopen.from_tw = false := by
    cases hftw : row.reopen.from_tw with
    | false => exact hftw
    | true =>
      have h0 := hRows.reopen_saved_sync at_ row inc hact0 hftw
      exact absurd h0.1 hne_st.2.2.2.1
  have hok : ProcRowOk mem laws config key s' (l ++ [ev]) at_ row' inc' :=
    { cold_mask_sound := hcold'
      live_no_reset := hRows.live_no_reset at_ row hslot
      live_no_close_report := hRows.live_no_close_report at_ row hslot
      est_fin_none := hRows.est_fin_none at_ row hslot
      est_recv_fin := hRows.est_recv_fin at_ row hslot
      rx_shift_eq := hRows.rx_shift_eq at_ row hslot
      retrans_limits_wf := hRows.retrans_limits_wf at_ row hslot
      next_rtt_default := hRows.next_rtt_default at_ row hslot
      syn_una_iss_sync := hRows.syn_una_iss_sync at_ row hslot
      ts_offset_sync := hRows.ts_offset_sync at_ row hslot
      receive_shift_sync := hRows.receive_shift_sync at_ row hslot
      pre_sync_clean := hRows.pre_sync_clean at_ row hslot
      send_max_le_buf := hRows.send_max_le_buf at_ row hslot
      slot_wf := by
        refine { hwf0 with
            challenge_le := hchal_le
            closed := fun hcl => absurd hcl hne_st.1
            listener := fun hlis => absurd hlis hne_st.2.2.1
            connected := fun _ => ?_ }
        have a2 := hft_wf0.iss_le_una
        have a3 := hft_wf0.una_le_next
        have a4 := hft_wf0.next_le_max
        have a5 := hft_wf0.max_lt_limit
        have a6 := hft_wf0.send_room
        have a7 := hft_wf0.send_window_limit
        have a8 := hft_wf0.max_window_limit
        have a9 := hft_wf0.send_shift_le
        have a10 := hft_wf0.receive_shift_le
        have a11 := hft_wf0.irs_min
        have a12 := hft_wf0.irs_le_next
        have a13 := hft_wf0.next_le_edge
        have a14 := hft_wf0.window_limit
        have a17 := hft_wf0.config_valid
        have a18 := hft_wf0.estimate_bounded
        have a26 := hft_wf0.congestion_wf
        obtain ⟨_, _, _, hgen_pos⟩ := hft_wf0.matched
        exact { hft_wf0 with
            matched := ⟨hmatch', hgen_pos⟩ }
      rto_floor := hNB.rto_floor at_ row inc hact0
      persist_floor := hNB.persist_floor at_ row inc hact0
      persist_at_una := (hNB.persist_at_una at_ row inc hact0).clock_mono (by rw [hs'_clk]; omega)
      time_wait_exact := fun htw => absurd htw hne_st.2.1
      time_wait_only := hNB.time_wait_only at_ row hslot
      user_timeout_valid := hNB.user_timeout_valid at_ row hslot
      idle_positive_and_eligible := hNB.idle_positive_and_eligible at_ row hslot
      idle_deadlines_exact := hNB.idle_deadlines_exact at_ row hslot
      rtt_min_floor := hNB.rtt_min_floor at_ row hslot
      timers_wake_eq := hNB.timers_wake_eq at_ row hslot
      owed_conn_replies := fun how_ne => by
        rcases hact with hr | hd
        · exact hreply_owes hr
        · rw [hproto_inc', owedReplies_snoc_dropSilent _ _ _ hd] at how_ne
          exact hrow_rd_mono (hDue.owed_conn_replies at_ row inc hact0 how_ne)
      active_open_syn_due := fun hss => absurd hss hne_st.2.2.2.2
      ack_deadline_armed := fun idx rx hidx hneeds hno_ack => by
        rw [hproto_inc'] at hidx
        have hle_idx : idx ≤ inc.proto.length := by
          have := (List.getElem?_eq_some_iff.mp hidx).1; simp at this; omega
        rcases Nat.lt_or_eq_of_le hle_idx with hlt | heq
        · rw [getElem?_snoc_lt hlt] at hidx
          rw [hproto_inc', take_snoc_of_le (Nat.le_of_lt hlt)] at hneeds
          have hno_ack0 : ∀ k tx, idx < k → inc.proto[k]? = some (.sent tx) →
              acksRx inc.agreed (inc.proto.take idx) rx tx = false := by
            intro k tx hik hk
            have hklt : k < inc.proto.length := (List.getElem?_eq_some_iff.mp hk).1
            have := hno_ack k tx hik (by rw [hproto_inc', getElem?_snoc_lt hklt]; exact hk)
            rwa [hproto_inc', take_snoc_of_le (Nat.le_of_lt hlt)] at this
          obtain ⟨h1, h2, h3, hdisj⟩ := hDue.ack_deadline_armed at_ row inc idx rx hact0 hidx hneeds hno_ack0
          refine ⟨h1, h2, h3, ?_⟩
          rcases hdisj with ⟨ha, ho⟩ | ⟨ha, hdef, hsub⟩ | htimer
          · exact Or.inl ⟨hack_mono ha, howes_mono ho⟩
          · refine Or.inr (Or.inl ⟨hack_mono ha, by change (cm.val &&& conn.COLD_DEFERRED.val) ≠ 0; rw [hdef']; exact hdef, ?_⟩)
            rcases hsub with hdb | hle_c
            · exact Or.inl (TcpLayerTopDataKept.ackDeferredBelow_mono (fun _ h0 => List.mem_append_left _ h0) hdb)
            · exact Or.inr (Nat.le_trans hle_c (by rw [hs'_clk]; omega))
          · exact Or.inr (Or.inr htimer)
        · subst heq; simp at hidx; subst hidx
          unfold needsAck at hneeds; rw [rx_taken_false_of_ne_process hne] at hneeds; cases hneeds
      unacked_rto_armed := fun t0 heo => by
        have heo0 : earliestOutstanding inc.agreed inc.proto = some t0 := by
          unfold earliestOutstanding at heo ⊢
          rw [hproto_inc', sndState_snoc_nonProcess _ _ _ hne] at heo; exact heo
        obtain ⟨hlt, hdisj⟩ := hDue.unacked_rto_armed at_ row inc t0 hact0 heo0
        refine ⟨hlt, ?_⟩
        rcases hdisj with hrd | hrt | hsat
        · exact Or.inl (hrow_rd_mono hrd)
        · exact Or.inr (Or.inl hrt)
        · exact Or.inr (Or.inr (hsat.of_frame (le_refl _) id (by rw [hs'_clk]; omega)))
      unacked_retransmit_armed := fun hlt => by
        rcases hDue.unacked_retransmit_armed at_ row inc hact0 hlt with hrt | hsat | hl
        · exact Or.inl hrt
        · exact Or.inr (Or.inl (hsat.of_frame (le_refl _) id (by rw [hs'_clk]; omega)))
        · exact absurd hl hne_st.2.2.1
      zwp_armed := fun b0 hpw hbuf => by
        have hpw0 : peerAckWindow inc.agreed inc.proto = some (b0, 0) := by
          unfold peerAckWindow at hpw ⊢
          rw [hproto_inc', sndState_snoc_nonProcess _ _ _ hne] at hpw; exact hpw
        obtain ⟨hz1, hz2⟩ := hDue.zwp_armed at_ row inc b0 hact0 hpw0 hbuf
        refine ⟨fun heq => ?_, fun hlt => ?_⟩
        · rcases hz1 heq with hrd | hp | hrt | hsat
          · exact Or.inl (hrow_rd_mono hrd)
          · exact Or.inr (Or.inl hp)
          · exact Or.inr (Or.inr (Or.inl hrt))
          · exact Or.inr (Or.inr (Or.inr (hsat.of_frame (le_refl _) id (by rw [hs'_clk]; omega))))
        · rcases hz2 hlt with hrd | hrt | hsat
          · exact Or.inl (hrow_rd_mono hrd)
          · exact Or.inr (Or.inl hrt)
          · exact Or.inr (Or.inr (hsat.of_frame (le_refl _) id (by rw [hs'_clk]; omega)))
      fin_queued_progress := fun hfin => by
        rcases hDue.fin_queued_progress at_ row inc hact0 hfin with hrd | hbuf | hp | hsat
        · exact Or.inl (hrow_rd_mono hrd)
        · exact Or.inr (Or.inl hbuf)
        · exact Or.inr (Or.inr (Or.inl hp))
        · exact Or.inr (Or.inr (Or.inr (by change seq.FAR.val ≤ s'.clock.val + max 1000 row.rtt.rto.val; rw [hs'_clk]; omega)))
      fin_queued_ready := fun hfin huna hlen hfree =>
        hrow_rd_mono (hDue.fin_queued_ready at_ row inc hact0 hfin huna hlen hfree)
      unsent_progress := fun hft_i hne_ss hpos heq => by
        rcases hDue.unsent_progress at_ row inc hact0 hft_i hne_ss hpos heq with hrd | hp | hsat
        · exact Or.inl (hrow_rd_mono hrd)
        · exact Or.inr (Or.inl hp)
        · exact Or.inr (Or.inr (by change seq.FAR.val ≤ s'.clock.val + max 1000 row.rtt.rto.val; rw [hs'_clk]; omega))
      pending_reset_tracked := fun hrst_ne =>
        howes_mono (hDue.pending_reset_tracked at_ row hslot hrst_ne)
      pending_report_pullable := fun hnot_np => absurd hmatch'.no_pending_obl hnot_np
      from_tw_clear := hfrom_tw
      ecn_hold_clock := (hrel.clock_inv.row_ecn_hold_clock at_ row hslot).of_frame rfl id rfl
        (by rw [hs'_clk]; omega)
      fresh_isn := FreshIsnClock.of_state ⟨hne_st.2.2.2.2, hne_st.2.2.2.1⟩ }
  exact arrive_process_step_records (rest := []) (urg := none) (cs' := cs') (inc' := inc') (row' := row')
    (hdtw := fun _ => TcpLayerTopInv.DeferredTwLive.of_ne hne_st.2.1)
    hrel hR hRows hNB hDue hslot hft hcs_nm hmatch0 hxt hb
    (fun _ he => by cases he) (fun _ _ he => by cases he) (fun _ h0 => by cases h0)
    (by simp [cs', nm]) (fun n hne0 => by simp [cs', nm, hne0]) hR' rfl hsyns' hack'
    hs'_clk hs'_owed hs'_start hs'_len hs'_key hs'_turn hs'_rep hs'_adv hs'_dm hs'_da
    hs'_cnt hs'_other hs'_at rfl rfl hne_st.1 hne_st.2.2.1 hnow' hdef'
    (fun _ => ⟨rfl, rfl⟩) (fun _ h0 => by cases h0) rfl hok
    (fun oldRec => rowRecords_nonProcess_open (mem := mem)
      oldRec hopen hpeer hne hnc hrow_now hece_eq hack_mono hchal_sync rfl hent_inc' hlim' hiw')
    (ReopenKept.of_not_synReceived hne_st.2.2.2.1)

/-- **Carried accepted-`<RST>` arrival step on an open-data row (`RecordsStep` + `TcpTopRel`).**
Uses `TcpLayerTopDataArriveRst.arrive_reset_step_with` + `arrive_reset_recordsStep`. -/
theorem arrive_reset_step_records
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hopen : IsCloseOrOpenState row.state)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hrst : x.d.action = .reset)
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
      inc.agreed (entries inc.log) x)
    (hrecv : ∀ net, network inc.pair = some net →
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x)
    (hs'_clk : s'.clock.val = max (callTime now) s.clock.val)
    (hs'_owed : s'.owed = s.owed) (hs'_start : s'.owed_start = s.owed_start)
    (hs'_len : s'.owed_len = s.owed_len) (hs'_key : s'.key = s.key) (hs'_turn : s'.turn = s.turn)
    (hs'_rep : s'.reports_owed = true)
    (hs'_adv : s'.advice_owed = s.advice_owed)
    (hs'_dm : s'.deferred_mask = s.deferred_mask) (hs'_da : s'.deferred_at = s.deferred_at)
    (hs'_cnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hs'_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some row'))
    (hstate : row'.state = .Closed)
    (hgen : row'.generation = row.generation)
    (howes : row'.owes = false)
    (hreset : row'.reset = row.reset)
    (hadv_row : row'.retrans.negative_advice_owed = row.retrans.negative_advice_owed)
    (hr2_syn : row'.retrans.r2_syn_ms = row.retrans.r2_syn_ms)
    (htimers : row'.timers = conn.Timers.NONE)
    (hut_at : row'.user_timeout_at = seq.FAR)
    (hka_at : row'.keep_alive_at = seq.FAR)
    (hka_owed : row'.keep_alive_owed = conn.KeepAlive.No)
    (hrtt_cfg : row'.rtt_config = row.rtt_config)
    (hut_ms : row'.user_timeout_ms = row.user_timeout_ms)
    (hka_ms : row'.keep_alive_ms = row.keep_alive_ms)
    (hidle : row'.idle = row.idle)
    (hack_delay : row'.ack_delay_ms = row.ack_delay_ms)
    (hchal : row'.challenge.count.val ≤ row'.settings.challenge_limit.val)
    (htw_far : row'.tw_at_far = false)
    (hreports : row'.reports = { row.reports with close := .Aborted, pending := true })
    (hrecv_edge : row'.recv = row.recv)
    (hring_recv : RingWf (bufLaw laws) row'.recv_buffer)
    (hring_send : RingWf (bufLaw laws) row'.send_buffer)
    (hrx_st : row'.recv_buffer.storage = row.recv_buffer.storage)
    (htx_st : row'.send_buffer.storage = row.send_buffer.storage)
    (hearly_rows : row'.early.rows = row.early.rows)
    (hsacked_rows : row'.sacked.rows = row.sacked.rows)
    (hearly_len : row'.early.len = 0#usize)
    (hsacked_len : row'.sacked.len = 0#usize)
    (hdef0 : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (hcold' : ColdMaskSound row')
    (hnow' : row'.now.val ≤ s'.clock.val)
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption)
    (hnext_rtt : row'.next_rtt_config = row.next_rtt_config := by first | rfl | assumption) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let nm := slotRecordId at_ row
    let ev1 : CallsEv Msg := .host (.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩)
    let ev2 : CallsEv Msg := .queueReport nm t .aborted
    TcpTopRel mem laws config key s' (l ++ [ev1, ev2]) (h ++ [.below b]) ∧
    r.At t [ev1, ev2] ∧
    OnTime r l [ev1, ev2] t t ∧
    RecordsStep mem laws config key s cs s' (l ++ [ev1, ev2]) := by
  intro r t nm ev1 ev2
  have hft : HasFourTuple row.state := hopen.four
  have hne_st := hopen.ne_all
  have hph_sync : phase inc.agreed inc.proto = .synchronized := by
    rw [hmatch0.phase_eq]
    cases hst : row.state <;> simp [IsCloseOrOpenState, IsOpenDataState, hst] at hopen <;> simp [rowPhase, hst]
  have hph_ne : phase inc.agreed inc.proto ≠ .start := by rw [hph_sync]; decide
  obtain ⟨⟨hRel', hAt', hOT'⟩, hStepWit⟩ := TcpLayerTopDataArriveRst.arrive_reset_step_with
    (x := x) (m := m) (s' := s') (now := now) (b := b) (rep := .aborted) (crep := .Aborted)
    hrel hR hRows hNB hDue hslot hft hne_st.2.1 hph_ne hcs_nm hmatch0 hrst hxt hb hfits hretRoute
    hdispatch hchallenge hrecv hs'_clk hs'_owed hs'_start hs'_len hs'_key hs'_turn hs'_rep
    hs'_adv hs'_dm hs'_da hs'_cnt hs'_other hs'_at
    hstate hgen howes hreset
    (fun hadv => by rw [hadv_row]; exact hrel.host_queue.advice_owed_sound hadv at_ row hslot)
    hr2_syn htimers hut_at hka_at hka_owed hrtt_cfg hut_ms hka_ms hidle hack_delay hchal htw_far
    (Or.inl ⟨rfl, rfl⟩) (by unfold resetReport; rw [hph_sync]; rfl) hreports
    (congrArg (·.edge) hrecv_edge) (congrArg (·.next) hrecv_edge)
    hring_recv hring_send hrx_st htx_st hearly_rows hsacked_rows hearly_len hsacked_len
    hdef0 hcold' hnow'
  exact ⟨hRel', hAt', hOT', arrive_reset_recordsStep hs'_cnt hs'_other hslot hs'_at hstate hStepWit⟩

end CoreSteps

#print axioms arrive_process_step_records_of_out
#print axioms arrive_nonProcess_step_records
#print axioms arrive_reset_step_records
end TcpLayerTopRowsInvPlusArriveOpenData
