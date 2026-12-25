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
import TcpLayer.Lemmas.Timers.UserTimeoutMask
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.Arrive.RfcCore.RowMatch
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Step.ArriveNonProcessStepRel
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Step.IncReopensSnocLastNonProcess
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Traces
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Take.ConnectionPortsOkSnocRx
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.RelOnTime
import TcpLayer.Lemmas.Data.Rfc.HostRx.HostReadsSnocConnReceived
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Rfc
import TcpLayer.Lemmas.Recoverable.Extend
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.RowRecordsSynRecvNonProc
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Inv.TopInv.SynAckHeldReads
import TcpLayer.Inv.PathRetry.Kept
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Timers.Waited
import TcpLayer.Lemmas.Late.AnsweredKept

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowRecovery TcpLayerTopRowReads TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopHandshakeSynRecvRstRfc (replyRstTx rstTx)
open TcpLayerTopHandshakeSynRecvRstObs (QuietRst quietRst_rstTx rstHeld rstHeld_ok)
open TcpLayerStepClock (effNow)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusArriveSynRecv

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerArrive (ok_inj bind_ok_inv)

section HostStepPlusHelpers

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Carried non-processing arrival step (`nonProc`) on a `SYN-RECEIVED` row. -/
theorem synRecv_nonProcess_step_plus
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg}
    {x : Rx} {m : RecvMore}
    (eff : U64) (ak ow : Bool) (ch : conn.ChallengeLimit) (ece : Bool) (cm : U8) (invAt : U64)
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRowsPlus : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hact : TcpLayerTopDataArriveRfcCore.IsNonProcessReply x.d.action)
    (ordinary : x.d.action = .replyAck → passiveSynRetry inc.agreed inc.proto x = false)
    (hnc : crossingSynAck inc.proto x = false)
    (hq : ∀ rs, receiveState inc.agreed inc.proto = some rs → x.d.queued = rs.queued)
    (hxt : x.t = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes deviceMtu key)
      tcpEndpointConfig inc.agreed (entries inc.log) x)
    (hrecv : ∀ net, network inc.pair = some net →
      RecvOk net (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed inc.proto x)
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
      ok (some (TcpEffect.waitedRow (owing { row with now := eff } ak ow ch ece cm invAt))))
    (hchal_le : ch.count.val ≤ row.settings.challenge_limit.val)
    (hnow' : eff.val ≤ s'.clock.val)
    (hle : row.now.val ≤ eff.val)
    (hdef' : (cm.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (hcold' : ColdMaskSound (owing { row with now := eff } ak ow ch ece cm invAt))
    (howes_mono : row.owes = true → ow = true)
    (hack_mono : row.ack_owed = true → ak = true)
    (flagSource : row.send.max ≠ row.send.iss → x.d.action = .replyAck ∨
      ((x.d.action = .dropSilent ∨ x.d.action = .replyRst) ∧ (ak = true → row.ack_owed = true)))
    (hreply_owes : x.d.action = .replyAck → RowReadyOrDeferred (owing { row with now := eff } ak ow ch ece cm invAt))
    (hreply_ack : x.d.action = .replyAck → ak = true)
    (hts_sync' : row.agreed.stamps = conn.Stamps.On →
      ∀ tc, tsState inc.agreed (inc.proto ++ [.received x]) = some tc →
        tc.st.tsRecent = UInt32.ofNat row.ts_recent.val ∧
        tc.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧
        tc.lastRecordMs = row.recv_cold.ts_recent_at.val ∧
        (tc.st.tsRecentValid = false →
          TcpProtoSpec.tsIdleLimitMs < eff.val - row.recv_cold.ts_recent_at.val) ∧
        row.last_ack_sent.val ≤ row.recv.next.val ∧
        row.recv.edge.val - row.last_ack_sent.val ≤ 1073741824)
    (hece_sync' : row.agreed.ecn = .On ∨ row.state = .SynSent →
      (eceOn (inc.proto ++ [.received x]) = true ↔ ece = true))
    (hextra : NonProcExtra deviceMtu { row with now := eff }
      (owing { row with now := eff } ak ow ch ece cm invAt) inc.agreed (entries inc.log) x m)
    (hlim' : (cm.val &&& conn.COLD_LIMITED.val) = (row.cold_mask.val &&& conn.COLD_LIMITED.val))
    (hinv_sync' : ∀ (rb : Usize) (k : Std.Array U8 32#usize),
      match TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb deviceMtu k) inc.agreed (inc.proto ++ [.received x]) with
      | none => invAt = seq.FAR
      | some t => invAt.val = t)
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption)
    (hs'_ck : s'.cookies = s.cookies := by first | rfl | assumption)
    (hs'_am : s'.cookie_ack_mtu = s.cookie_ack_mtu := by first | rfl | assumption)
    (hs'_dev : s'.device_mtu = s.device_mtu := by first | rfl | assumption) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let t := r.clock l now
    let nm := slotRecordId at_ row
    let ev : CallsEv Msg := .host (.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩)
    TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ [ev]) (h ++ [.below b]) ∧
    r.At t [ev] ∧
    OnTime r l [ev] t t := by
  intro r t nm ev
  let row' := owing { row with now := eff } ak ow ch ece cm invAt
  have hRows := hRowsPlus.1
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hnot_tw : row.state ≠ .TimeWait := by rw [hsr]; nofun
  have hne_cl : row.state ≠ .Closed := by rw [hsr]; nofun
  have hphase : phase inc.agreed inc.proto = .synReceived := by
    rw [hmatch0.phase_eq]; simp [rowPhase, hsr]
  have hph_ne : phase inc.agreed inc.proto ≠ .start := by rw [hphase]; nofun
  have hpeer := TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ hphase
  have hne : x.d.action ≠ .process := TcpLayerTopDataArriveRfcCore.isNonProcessReply_ne_process hact
  have hnoFlag (drop : x.d.action = .dropSilent) (sent : row.send.iss.val < row.send.max.val)
      (flag : ak = true) : row.ack_owed = true :=
    ((flagSource (fun eq => by rw [eq] at sent; exact Nat.lt_irrefl _ sent)).resolve_left
      (by rw [drop]; nofun)).2 flag
  obtain ⟨hRel', hAt, hOT⟩ := TcpLayerTopDataArriveRfcCore.arrive_nonProcess_step_rel (hs'_ck := hs'_ck) (hs'_am := hs'_am) (hs'_dev := hs'_dev)
    (hdrop_ack := fun drop _ sent flag => hnoFlag drop sent flag)
    (x := x) (m := m) (s' := s') (row' := row') (now := now) (b := b)
    hrel hR hRows hNB hDue hslot hft hnot_tw hph_ne hcs_nm hmatch0 hact ordinary hnc hq hxt hb hfits
    hretRoute hdispatch hchallenge hrecv hs'_clk hs'_owed hs'_start hs'_len hs'_key hs'_turn
    hs'_rep hs'_adv hs'_dm hs'_da hs'_cnt hs'_other hs'_at
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl hchal_le hnow' hle hdef' hcold' howes_mono hack_mono hreply_owes hreply_ack
    hts_sync' hece_sync' hinv_sync'
  rw [waitedRow_syn (row := row') ((hRows.syn_una_iss_sync at_ row hslot hft).1 (Or.inr hsr))] at hs'_at
  have hclk := hrel.clock_inv
  have ht_val : t = max (callTime now) s.clock.val := by
    show (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now = max (callTime now) s.clock.val
    change max (callTime now) ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l) = _
    rw [← hclk.clock_eq]
  have hnow_le_t : s.clock.val ≤ t := by rw [ht_val]; exact Nat.le_max_right _ _
  let inc' : Inc Msg := { inc with own := inc.own ++ [.entry (.received x m)] }
  let cs' : Nat → List (Inc Msg) := fun n => if n = nm then init ++ [inc'] else cs n
  have hproto_inc' : inc'.proto = inc.proto ++ [.received x] := by
    show proj (entries (inc.carried ++ (inc.own ++ [.entry (.received x m)]))) =
      proj (entries (inc.carried ++ inc.own)) ++ [.received x]
    rw [← List.append_assoc, TcpLayerTopDataRfc.entries_snoc_entry, TcpLayerTopRowRecovery.proj_snoc_received]
  have hent_inc' : entries inc'.log = entries inc.log ++ [.received x m] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.received x m)])) =
      entries (inc.carried ++ inc.own) ++ [.received x m]
    rw [← List.append_assoc, TcpLayerTopDataRfc.entries_snoc_entry]
  have hflt_at : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤ 2147483648 := by
    intro hiss_some
    have hwf0 := (hRows.slot_wf at_ row hslot).connected hft
    by_cases hlt : row.send.iss.val < row.send.max.val
    · have hs := hmatch0.snd_sync hft hlt
      have hroom := hwf0.send_room.1
      have hun := hwf0.una_le_next
      have hnm := hwf0.next_le_max
      rw [hs.2.1, hs.2.2.1, UInt32.toNat_sub]; simp only [TcpLayerArrive.ofNat32, Nat.reducePow]; omega
    · have heq_im : row.send.max.val = row.send.iss.val := by
        have := hwf0.iss_le_una; have := hwf0.una_le_next; have := hwf0.next_le_max; omega
      have hnone := TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto
        (hmatch0.unsent_syn_no_syns hft heq_im).1
      rw [hnone] at hiss_some; cases hiss_some
  have hinc_mem : inc ∈ cs nm := by rw [hcs_nm]; simp
  have hrec_nm := hR.1 nm hmatch0.in_names
  have hinc_ok0 : inc.Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (hostStaleOffer (toHostLog l) cs nm inc) (hostHandedOff (toHostLog l) cs nm inc) :=
    hrec_nm.2.2.2.2.2.2.2.2 inc hinc_mem
  have hinc'_ok : inc'.Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (hostStaleOffer (toHostLog l) cs nm inc) (hostHandedOff (toHostLog l) cs nm inc) := by
    obtain ⟨net0, hnet0, hown_ok, htr0⟩ := hinc_ok0
    refine ⟨net0, hnet0, fun e0 he0 => ?_, ?_⟩
    · simp only [inc', List.mem_append, List.mem_singleton] at he0
      rcases he0 with he0 | rfl
      · exact hown_ok e0 he0
      · trivial
    · have htime_tr : ∀ y ∈ entries inc.log, y.time ≤ x.t := fun y hy => by
        rw [hxt]
        exact Nat.le_trans (TcpLayerTopDataRelOnTime.inc_entries_time_le_of_host_le hR
          hclk.host_time_le hmatch0.in_names inc hinc_mem y hy) hnow_le_t
      have htime_p : ∀ last0, inc.proto.getLast? = some last0 → last0.time ≤ x.t := fun last0 hl0 => by
        rw [hxt]
        exact Nat.le_trans (TcpLayerTopDataRelOnTime.inc_proto_time_le_of_host_le hR
          hclk.host_time_le hmatch0.in_names inc hinc_mem last0 (List.mem_of_getLast? hl0)) hnow_le_t
      have hports' := TcpLayerTopDataGeneralGo.connectionPortsOk_snoc_rx hR hmatch0.in_names
        hinc_mem ⟨hfits.1, hfits.2.1⟩
      have hss := hmatch0.state_sync hft
      have hntw_p : timeWait inc.agreed inc.proto = false := by rw [hss.1, hsr]
      have hnla_p : lastAck inc.agreed inc.proto = true → ourFinAcked inc.agreed inc.proto = false := by
        rw [hss.2.2.1, hsr]; simp
      have hvalid' := TcpLayerTopDataArriveRfcCore.validTraceUntimed_snoc_nonProcess_open htr0.2.2.2.2.1
        hmatch0.not_ended hmatch0.not_awaiting_rst hmatch0.not_pending_abort hnla_p hntw_p
        hports' rfl htime_p hne hnc (hrecv net0 hnet0)
      have hloc_net : m.localAddress = net0.localAddress :=
        hfits.2.2.trans (TcpLayerTopRecoverable.network_localAddress hnet0).symm
      rw [show entries inc'.toConn.log = entries inc.log ++ [.received x m] from hent_inc']
      exact (TcpLayerTopDataArriveRfcCore.endpointTraceUntimed_snoc_nonProcess_open htr0
        hmatch0.no_pending_obl hmatch0.not_ended hntw_p hchallenge hph_ne htime_tr hvalid'
        hloc_net hretRoute hmatch0.no_abort_call hne hflt_at).cookie_eq
        (TcpLayerCookie.any_isRebuilt_snoc_entry _ _).symm
  have hreop_nm' : IncReopens (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 (init ++ [inc']) :=
    TcpLayerTopDataArriveRfcCore.incReopens_snoc_last_nonProcess
      (by rw [← hcs_nm]; exact hrec_nm.2.2.2.1)
      (by rw [← hcs_nm]; exact hrec_nm.2.1)
      (by rw [← hcs_nm]; exact hrec_nm.2.2.1)
      hact
      (fun net0 hnet0 => by
        obtain ⟨net1, hnet1, _, htr'⟩ := hinc'_ok
        obtain rfl := Option.some.inj (hnet0.symm.trans hnet1)
        have h0 := htr'.2.2.2.2.1
        rwa [show proj (entries inc'.log) = inc.proto ++ [.received x] from hproto_inc'] at h0)
      (fun prev hprev e0 he0 => by
        rw [hxt]
        exact Nat.le_trans (TcpLayerTopDataRelOnTime.inc_proto_time_le_of_host_le hR
          hclk.host_time_le hmatch0.in_names prev (by rw [hcs_nm]; exact List.mem_append_left _ hprev)
          e0 (List.mem_of_getLast? he0)) hnow_le_t)
  have notTw : timeWait inc.agreed inc.proto = false := by
    rw [(hmatch0.state_sync hft).1, hsr]
  have hR' : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs' (tcpCookieTags cookieKey) := by
    rw [toHostLog_append]
    exact TcpLayerTopDataRfcHostRx.hostReads_snoc_conn_received hR hmatch0.in_names hcs_nm
      hmatch0.not_ended hph_ne
      (fun ev0 hev0 te hte => Nat.le_trans (hclk.host_time_le ev0 hev0 te hte) (by rw [hxt]; exact hnow_le_t))
      hfits ⟨by rcases hact with h0 | h0 <;> simp [h0], by rcases hact with h0 | h0 <;> simp [h0]⟩
      hreop_nm' hdispatch hRows.handOffs_complete
      (TcpLayerTopDataRfcHostRx.incOk_snoc_received_non_stale hR hmatch0.in_names hcs_nm
        hRows.handOffs_complete (by simp [isTwSynDrop, notTw]) hinc'_ok)
  have hwf0 := hRows.slot_wf at_ row hslot
  have hfw0 := hwf0.connected hft
  have hflt_row : row.send.iss.val ≤ row.send.una.val ∧ row.send.una.val ≤ row.send.max.val ∧
      row.send.max.val - row.send.una.val ≤ 1073741826 :=
    ⟨hfw0.iss_le_una, Nat.le_trans hfw0.una_le_next hfw0.next_le_max, (span_of_room hfw0.send_room)⟩
  have hrn : row.state ≠ .SynSent → ∀ rs, receiveState inc.agreed inc.proto = some rs →
      x.d.rcvNxt = rs.next := by
    intro _ rs hrs
    obtain ⟨net0, hnet0, _, _⟩ := hinc_ok0
    have hsy : synced inc.agreed inc.proto = true := by
      unfold synced; rw [hmatch0.phase_eq]; simp [rowPhase, hsr]
    have hro := ((hrecv net0 hnet0).2.2.2.2.2.2.2.2.2.2 hsy).2.1
    unfold RcvNxtOk at hro; rw [hrs] at hro; exact hro
  have hmatch' : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ [ev]) nm row' inc' :=
    TcpLayerTopDataArriveRfcCore.rowMatchesInc_snoc_nonProcess_open (bufLaw laws) (runsLaw laws)
      hft hmatch0 hact hnc hq hflt_at hflt_row
      hfw0.window_limit (hrn (by rw [hsr]; nofun)) hack_mono
      (.inl ⟨rfl, fun hrep => ⟨ordinary hrep, hreply_ack hrep, by rw [hsr]; nofun⟩⟩)
      (fun p hp => by
        cases p <;> first
          | exact absurd (by decide) hp
          | simp [row', TcpLayerTopFrame.Part.Same, owing, TcpLayerUser.connSynTimestampOffer, hle])
      ⟨rfl, rfl, rfl, rfl⟩ hts_sync' hece_sync' hinv_sync'
  have H : TcpLayerTopFrameHost.SlotStep deviceMtu mem laws s s' cs cs' l [ev] x.t at_ row row' init inc inc' :=
    { slot := hslot, at_row := hs'_at, count := hs'_cnt, other := hs'_other,
      generation_eq := rfl, cs_nm := hcs_nm, cs'_nm := ite_eq_left rfl,
      cs'_other := fun n hn0 => ite_eq_right hn0,
      start_eq := rfl, pair_eq := rfl, carried_eq := rfl, agreed_eq := rfl,
      match0 := hmatch0,
      quiet := fun h0 hh0 => by
        simp only [ev, toHostLog, List.mem_singleton] at hh0; subst hh0
        exact ⟨_, rfl, rfl, rfl⟩,
      clk_le := by rw [hs'_clk]; exact Nat.le_max_right _ _,
      reports_owed := fun h0 => by rw [hs'_rep]; exact h0 }
  have hsyns : crossingSyns inc'.proto = false →
      ∀ s1 ∈ ourSyns inc'.proto, ∀ s2 ∈ ourSyns inc'.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty := by
    rw [hproto_inc', TcpLayerTopDataArriveRfcCore.crossingSyns_snoc_nonProcess _ _ hne,
      TcpLayerTopDataRfcRx.ourSyns_snoc_received]
    exact hRows.all_syns_ws nm hmatch0.in_names inc hinc_mem
  have hC : TcpLayerTopFrameHostRows.ChangedRows mem laws config key cookieKey deviceMtu s' cs' (l ++ [ev]) at_ row' inc' := by
    refine
      { cold_mask_sound := hcold'
        live_no_reset := hRows.live_no_reset at_ row hslot
        live_no_close_report := hRows.live_no_close_report at_ row hslot
        est_fin_none := hRows.est_fin_none at_ row hslot
        est_recv_fin := hRows.est_recv_fin at_ row hslot
        closed_fin_none := hRows.closed_fin_none at_ row hslot
        iss_lt := hRows.iss_lt at_ row hslot
        rx_shift_eq := hRows.rx_shift_eq at_ row hslot
        retrans_limits_wf := hRows.retrans_limits_wf at_ row hslot
        next_rtt_default := hRows.next_rtt_default at_ row hslot
        syn_una_iss_sync := hRows.syn_una_iss_sync at_ row hslot
        ts_offset_sync := hRows.ts_offset_sync at_ row hslot
        receive_shift_sync := hRows.receive_shift_sync at_ row hslot
        pre_sync_clean := hRows.pre_sync_clean at_ row hslot
        send_max_le_buf := hRows.send_max_le_buf at_ row hslot
        reopen_no_syn_data := fun y m0 hcar =>
          hRows.reopen_no_syn_data _ hmatch0.in_names inc hinc_mem y m0 hcar
        listen_start_clean := fun next =>
          (TcpLayerTopFrameHostRows.nextStart_ne_listen _ hmatch'.not_ended next).elim
        all_syns_ws := hsyns
        slot_wf := ?_
        closed_inc_ended := fun hno =>
          (hno ⟨at_, row', TcpLayerTopFrameHost.slot_at H, hne_cl, rfl, hmatch'⟩).elim
        reopen_saved_sync := ?_ }
    · have f21 := hfw0.keep_alive_from
      have f22 := hfw0.una_since
      have f23 := hfw0.outstanding_since
      have f24 := hfw0.last_heard
      have f29 := hfw0.probe_since
      obtain ⟨-, -, -, hg⟩ := hfw0.matched
      refine { hwf0 with
          challenge_le := hchal_le
          closed := fun hc => (hne_cl hc).elim
          listener := fun hl => absurd hl (by change row.state ≠ .Listen; rw [hsr]; nofun)
          connected := fun _ => { hfw0 with
              keep_alive_from := le_trans f21 hle
              una_since := le_trans f22 hle
              outstanding_since := le_trans f23 hle
              last_heard := le_trans f24 hle
              probe_since := f29.imp_right (fun hp => le_trans hp hle)
              matched := ⟨inc', TcpLayerTopFrameHost.getLast_at H, hmatch', hg⟩ } }
    · intro _ hftw
      obtain ⟨state, passive, seat⟩ :=
        hRows.reopen_saved_sync at_ row inc (TcpLayerTopFrameHost.active_before H hne_cl) hftw
      exact ⟨state, passive, by reopen_seat seat⟩
  have hRows' := TcpLayerTopFrameHostRows.rowsInv_after (way := .of_arrival (.inl hne)) H hR hRows hR' hRel'.clock_inv hC
    (TcpLayerTopFrameHost.changedPairs_of_same H hRows rfl rfl) hne_cl (fun _ => rfl)
    (by intro n tag u member; simp [ev, toHostLog] at member; obtain ⟨_, rfl⟩ := member; nofun)
  have hact0 : ActiveRowInc deviceMtu mem laws s cs l at_ row inc := TcpLayerTopFrameHost.active_before H hne_cl
  have hsnd_eq : sndState inc'.agreed inc'.proto = sndState inc.agreed inc.proto := by
    rw [show inc'.agreed = inc.agreed from rfl, hproto_inc']
    exact TcpLayerTopDataArriveRfcCore.sndState_snoc_nonProcess _ _ _ hne
  have heo_eq : earliestOutstanding inc'.agreed inc'.proto = earliestOutstanding inc.agreed inc.proto :=
    TcpLayerTopFrameHostDue.earliestOutstanding_congr hsnd_eq
  have hpw_eq : peerAckWindow inc'.agreed inc'.proto = peerAckWindow inc.agreed inc.proto := by
    unfold peerAckWindow
    rw [hsnd_eq]
  have hNB' : NotBeforeInv deviceMtu mem laws s' cs' (l ++ [ev]) :=
    TcpLayerTopFrameHostDue.notBefore_after H hRows hNB
      { rto_floor := fun _ htimer => by
          obtain ⟨arm, ht, hfloor⟩ := hNB.rto_floor at_ row inc hact0 htimer
          exact ⟨arm, ht.trans hle, hfloor⟩
        persist_floor := fun _ htimer => by
          obtain ⟨arm, ht, hfloor⟩ := hNB.persist_floor at_ row inc hact0 htimer
          exact ⟨arm, ht.trans hle, hfloor⟩
        persist_at_una := fun _ => (hNB.persist_at_una at_ row inc hact0).clock_mono H.clk_le
        time_wait_exact := fun _ htw => absurd htw hnot_tw
        time_wait_only := hNB.time_wait_only at_ row hslot
        user_timeout_valid := hNB.user_timeout_valid at_ row hslot
        idle_positive_and_eligible := fun htimer => by
          obtain ⟨he, arm, ht, hin⟩ := hNB.idle_positive_and_eligible at_ row hslot htimer
          exact ⟨he, arm, ht.trans hle, hin⟩
        idle_deadlines_exact := by
          obtain ⟨e1, e2, e3, e4, e5⟩ := hNB.idle_deadlines_exact at_ row hslot
          exact ⟨e1, e2, e3, fun on => ⟨(e4 on).1, (e4 on).2.trans (userTimeoutDeadline_mask row hdef').symm⟩,
            KaOwedDue.frame e5 rfl rfl rfl rfl rfl rfl rfl hle (ready := fun _ eligible => by
              change TcpEffect.KeepAliveEligible row.state at eligible
              rw [hsr] at eligible
              rcases eligible with is | is | is <;> cases is)⟩
        rtt_min_floor := hNB.rtt_min_floor at_ row hslot
        timers_wake_eq := hNB.timers_wake_eq at_ row hslot }
  have hrdy_mono : RowReadyOrDeferred row → RowReadyOrDeferred row' := by
    rintro (how0 | hcb0)
    · exact Or.inl (howes_mono how0)
    · exact Or.inr (by change (cm.val &&& _) ≠ 0; rw [hdef']; exact hcb0)
  have hDue' : DueInv deviceMtu mem laws s' cs' (l ++ [ev]) :=
    TcpLayerTopFrameHostDue.due_after H hRows hDue
      { owed_conn_replies := fun _ howed' => by
          rcases hact with hrep | hdrop
          · exact Or.inl (hreply_owes hrep)
          · have owedKept : owedReplies inc'.agreed inc'.proto =
                owedReplies inc.agreed inc.proto := by
              rw [show inc'.agreed = inc.agreed from rfl, hproto_inc',
                TcpLayerTopDataArriveRfcCore.owedReplies_snoc_dropSilent _ _ _ hdrop]
            rw [owedKept] at howed'
            rcases hDue.owed_conn_replies at_ row inc hact0 howed' with ready | held
            · exact Or.inl (hrdy_mono ready)
            · have ackKept : ak = row.ack_owed := by
                rw [held.ack_clear]
                exact Bool.eq_false_iff.mpr (fun flag =>
                  absurd (hnoFlag hdrop held.iss_lt_max flag) (by rw [held.ack_clear]; decide))
              exact Or.inr (held.frame H.clk_le owedKept rfl rfl rfl ackKept rfl rfl rfl rfl)
        active_open_syn_due := fun _ hss => absurd hss (by change row.state ≠ .SynSent; rw [hsr]; nofun)
        ack_deadline_armed := fun idx rx _ hidx hneeds hno_ack => by
          rw [hproto_inc'] at hidx hneeds hno_ack
          have hlt_idx : idx < inc.proto.length := by
            have hle_i : idx ≤ inc.proto.length := by
              have := (List.getElem?_eq_some_iff.mp hidx).1; simp at this; omega
            rcases Nat.lt_or_eq_of_le hle_i with hlt | rfl
            · exact hlt
            · simp at hidx; subst hidx
              unfold needsAck at hneeds
              rw [TcpLayerTopDataArriveRfcCore.rx_taken_false_of_ne_process hne] at hneeds
              cases hneeds
          rw [List.getElem?_append_left hlt_idx] at hidx
          rw [List.take_append_of_le_length (Nat.le_of_lt hlt_idx)] at hneeds hno_ack
          obtain ⟨h1, h2, h3, hdisj⟩ := hDue.ack_deadline_armed at_ row inc idx rx hact0 hidx hneeds
            (fun k tx hik hk => hno_ack k tx hik (by
              rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hk).1]
              exact hk))
          refine ⟨h1, h2, h3, ?_⟩
          rcases hdisj with ⟨ha, ho⟩ | ⟨ha, hdef, hsub⟩ | h3'
          · exact Or.inl ⟨hack_mono ha, howes_mono ho⟩
          · exact Or.inr (Or.inl ⟨hack_mono ha, by change (cm.val &&& _) ≠ 0; rwa [hdef'],
              hsub.imp (TcpLayerTopDataKept.ackDeferredBelow_mono (fun _ h0 => List.mem_append_left _ h0))
                (fun hc => Nat.le_trans hc H.clk_le)⟩)
          · exact Or.inr (Or.inr h3')
        unacked_rto_armed := fun t0 _ heo => by
          rw [heo_eq] at heo
          obtain ⟨hlt, hdisj⟩ := hDue.unacked_rto_armed at_ row inc t0 hact0 heo
          exact ⟨hlt, hdisj.imp hrdy_mono (fun h2 => h2.imp id
            (fun hsat => hsat.of_frame le_rfl id H.clk_le))⟩
        unacked_retransmit_armed := fun _ hlt =>
          (hDue.unacked_retransmit_armed at_ row inc hact0 hlt).imp id
            (fun h2 => h2.imp (fun hsat => hsat.of_frame le_rfl id H.clk_le) id)
        zwp_armed := fun b0 _ hpw hbuf => by
          rw [hpw_eq] at hpw
          obtain ⟨hz1, hz2⟩ := hDue.zwp_armed at_ row inc b0 hact0 hpw hbuf
          exact ⟨fun heq => (hz1 heq).imp hrdy_mono (fun h2 => h2.imp id (fun h3 => h3.imp id
            (fun hsat => hsat.of_frame le_rfl id H.clk_le))),
            fun hlt => (hz2 hlt).imp hrdy_mono (fun h2 => h2.imp id
              (fun hsat => hsat.of_frame le_rfl id H.clk_le))⟩
        window_waits := fun active => .of_opening active.2.2.2 (.inr (.inr hsr))
        fin_queued_progress := fun _ hfin =>
          (hDue.fin_queued_progress at_ row inc hact0 hfin).imp hrdy_mono (fun h2 => h2.imp id
            (fun h3 => h3.imp id (fun hsat => Nat.le_trans hsat (Nat.add_le_add_right H.clk_le _))))
        fin_queued_ready := fun _ hfin huna hlen hfree =>
          (hDue.fin_queued_ready at_ row inc hact0 hfin huna hlen hfree).imp_left hrdy_mono
        text_kept := fun _ => (hDue.text_kept at_ row inc hact0).of_frame hrdy_mono
        resend_kept := fun _ => (hDue.resend_kept at_ row inc hact0).of_frame hrdy_mono H.clk_le
          (answered := TcpLayerLetGo.answered_kept hent_inc' (by simp) (by rw [hsnd_eq]; exact fun _ => id))
        unsent_progress := fun _ hft0 hnss hbuf heq =>
          (hDue.unsent_progress at_ row inc hact0 hft0 hnss hbuf heq).imp hrdy_mono (fun h2 => h2.imp id
            (fun hsat => Nat.le_trans hsat (Nat.add_le_add_right H.clk_le _)))
        pending_reset_tracked := fun hr => howes_mono (hDue.pending_reset_tracked at_ row hslot hr) }
  have hRec' : RecordsInv deviceMtu laws s' cs' :=
    recordsInv_step hRowsPlus.2 hs'_cnt hs'_other (fun n hn0 => ite_eq_right hn0) hslot hs'_at
      (fun old => by
        change LastRecords deviceMtu (runsLaw laws) row' (cs' nm)
        rw [show cs' nm = init ++ [inc'] from ite_eq_left rfl]
        rw [hcs_nm] at old
        exact old.of_snoc (row' := row') (inc' := inc') (fun hold =>
          rowRecords_synRecv_nonProc (inc' := inc') (x := x) (m := m) eff ak ow ch ece cm invAt hold hsr hle hne
            (hact.elim (fun e => .inr (.inl e)) .inl) hnc
            rfl hent_inc' hextra.1 hpeer ordinary hack_mono flagSource hextra.2 hlim'
            (established_false_of_synReceived inc.agreed inc.proto (by
              rw [hmatch0.phase_eq]; unfold rowPhase; rw [hsr])))
          (OrphanDeadlineStep.of_state (by change row.state ≠ .FinWait2; rw [hsr]; exact conn.State.noConfusion))
          (fun r => r.of_received rfl rfl rfl rfl rfl id rfl hent_inc' hsnd_eq))
      (fun _ => .of_four (by change HasFourTuple row.state; rw [hsr]; trivial))
  exact ⟨⟨hRel'.kept, hRel'.clock_inv, hRel'.host_queue,
    ⟨cs', hR', ⟨hRows', hRec'⟩, hNB', hDue'⟩, hRel'.only_logged, hRel'.opened⟩, hAt, hOT⟩

end HostStepPlusHelpers

#print axioms synRecv_nonProcess_step_plus
end TcpLayerTopRowsInvPlusArriveSynRecv
