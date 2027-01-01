import FictionetLayerTcp
import TcpLayer.Inv.TopInv.RowDefs.WindowWaitsOpening
import TcpLayer.Lemmas.Close.Abort.Records.PathLimitGe32OfRoom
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
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.Arrive.Rst.ArriveResetStepWith
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Handshake.Conn.Rst.Host
import TcpLayer.Lemmas.Handshake.Conn.Rst.Log
import TcpLayer.Lemmas.Handshake.Conn.Rst.Step.AckDeadlinesSnocRst
import TcpLayer.Lemmas.Handshake.Conn.Rst.Step.ConnRstStepRel
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Match
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Rfc.ValidTraceUntimedSnocReplyRst
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Trace.ConnRstAfter
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Spec.ReducedThisWindowSnocNp
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.NonProcExtraOfUnsentRun
import TcpLayer.Lemmas.RowsInvPlus.Proc
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Send.Rfc
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Inv.PathRetry.Kept
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Frame.V6Device

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowRecovery TcpLayerTopRowReads TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopHandshakeSynRecvClassifyEnv
open TcpLayerTopHandshakeSynRecvUnsentRfc TcpLayerTopHandshakeSynRecvUnsentEnv
open TcpLayerTopHandshakeSynRecvRstRfc (replyRstTx rstTx)
open TcpLayerTopHandshakeSynRecvRstObs (QuietRst quietRst_rstTx rstHeld rstHeld_ok)
open TcpLayerTopHandshakeSynRecvEndNextListen (listenRow)
open TcpLayerTopHandshakeConnRstStep (rstInc)
open TcpLayerStepClock (effNow)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusArriveSynRecv

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerArrive (ok_inj bind_ok_inv)

section HostStepPlusHelpers

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- Carried `<RST>`-reply step on a `SYN-RECEIVED` row (`replyRst` or `replyRst0`). -/
theorem synRecv_connRst_step_plus
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg}
    {net : Network} {x : Rx} {m : RecvMore}
    {stamp : Option UInt32} {more : SendMore} {item : Owed} {tsval : UInt32}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRowsPlus : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hnet : network inc.pair = some net)
    (hact : x.d.action = .replyRst)
    (hack : x.seg.header.flags.ack = true)
    (htsval : stamp.isSome = true →
      tsval = (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key).tsValue net x.seg.header.dstPort
        x.seg.header.srcPort ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) ∨
        (tsval = 0 ∧ tsOkNow inc.agreed inc.proto = false))
    (htsClock : stamp.isSome = true → tsval ≠ 0 →
      TsClockOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key).clock 0 (bytesSent inc.proto) mslMs)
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
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key)
      tcpEndpointConfig inc.agreed (entries inc.log) x)
    (hrecv : RecvOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) inc.agreed inc.proto x)
    (n' : U64) (ow : Bool) (hn : row.now.val ≤ n'.val) (hn' : n'.val ≤ s'.clock.val)
    (how : row.owes = true → ow = true)
    (hts_sync' : row.agreed.stamps = conn.Stamps.On →
      ∀ tc, tsState inc.agreed (inc.proto ++ [.received x]) = some tc →
        tc.st.tsRecent = UInt32.ofNat row.ts_recent.val ∧
        tc.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧
        tc.lastRecordMs = row.recv_cold.ts_recent_at.val ∧
        (tc.st.tsRecentValid = false →
          TcpProtoSpec.tsIdleLimitMs < n'.val - row.recv_cold.ts_recent_at.val) ∧
        row.last_ack_sent.val ≤ row.recv.next.val ∧
        row.recv.edge.val - row.last_ack_sent.val ≤ 1073741824)
    (hece_sync' : row.agreed.ecn = .On ∨ row.state = .SynSent →
      (eceOn (inc.proto ++ [.received x]) = true ↔ row.ecn.ece_owed = true))
    (hmore_loc : more.localAddress = inc.pair.localSocket.address)
    (hipf : more.ttl = ttlNow tcpEndpointConfig (entries inc.log ++ [.received x m]) ∧
      match userRoute (entries inc.log ++ [.received x m]) with
      | some r => more.sourceRoute = some r
      | none =>
        openedPassively (entries inc.log ++ [.received x m]) = true →
          returnRoutes (entries inc.log ++ [.received x m]) ≠ [] →
          ∃ r ∈ returnRoutes (entries inc.log ++ [.received x m]), more.sourceRoute = some r)
    (hs'_clk : s'.clock.val = max (callTime now) s.clock.val)
    (hs'_start : s'.owed_start = s.owed_start)
    (hs'_cap : ((owedLaw laws).view s'.owed).length = ((owedLaw laws).view s.owed).length)
    (hs'_len : s'.owed_len.val = s.owed_len.val + 1)
    (hs'_lt : s.owed_len.val < ((owedLaw laws).view s.owed).length)
    (hs'_old : ∀ k, k < s.owed_len.val →
      ((owedLaw laws).view s'.owed).val[(s.owed_start.val + k) % ((owedLaw laws).view s.owed).length]? =
        ((owedLaw laws).view s.owed).val[(s.owed_start.val + k) % ((owedLaw laws).view s.owed).length]?)
    (hs'_new : ((owedLaw laws).view s'.owed).val[(s.owed_start.val + s.owed_len.val) %
        ((owedLaw laws).view s.owed).length]? = some item)
    (hitem : OwedItemMatches item (.conn inc.pair.localSocket.address inc.pair.remoteSocket.address
      (replyRstTx net x.seg ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) stamp
        (rstHeld inc.agreed (inc.proto ++ [.received x])) (tsval := tsval)) more))
    (hs'_key : s'.key = s.key) (hs'_turn : s'.turn = s.turn)
    (hs'_rep : s'.reports_owed = s.reports_owed) (hs'_adv : s'.advice_owed = s.advice_owed)
    (hs'_dm : s'.deferred_mask = s.deferred_mask) (hs'_da : s'.deferred_at = s.deferred_at)
    (hs'_cnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hs'_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ =
      ok (some { row with now := n', owes := ow }))
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption)
    (hs'_ck : s'.cookies = s.cookies := by first | rfl | assumption)
    (hs'_dev : s'.device_mtu = s.device_mtu := by first | rfl | assumption) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let t := r.clock l now
    let nm := slotRecordId at_ row
    let tx := replyRstTx net x.seg t stamp (rstHeld inc.agreed (inc.proto ++ [.received x]))
      (tsval := tsval)
    let ev : CallsEv Msg := .connRstOwe t nm inc.pair x m tx more
    TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ [ev]) (h ++ [.below b]) ∧
    r.At t [ev] ∧
    OnTime r l [ev] t t := by
  intro r t nm tx ev
  set hold := rstHeld inc.agreed (inc.proto ++ [.received x])
  have hRows := hRowsPlus.1
  have hclk := hrel.clock_inv
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hne : x.d.action ≠ .process := by rw [hact]; decide
  have hph : phase inc.agreed inc.proto ≠ .start := by
    rw [hmatch0.phase_eq]; unfold rowPhase; rw [hsr]; simp
  have ht_val : t = max (callTime now) s.clock.val := by
    show (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now = max (callTime now) s.clock.val
    change max (callTime now) ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l) = _
    rw [← hclk.clock_eq]
  have hnow_le_t : s.clock.val ≤ t := by rw [ht_val]; omega
  have hss := hmatch0.state_sync hft
  have hntw : timeWait inc.agreed inc.proto = false := by rw [hss.1, hsr]
  have hnla : lastAck inc.agreed inc.proto = false := by rw [hss.2.2.1, hsr]
  have hwf0 := (hRows.slot_wf at_ row hslot).connected hft
  have hflt_row : row.send.iss.val ≤ row.send.una.val ∧ row.send.una.val ≤ row.send.max.val ∧
      row.send.max.val - row.send.una.val ≤ 1073741826 :=
    ⟨hwf0.iss_le_una, Nat.le_trans hwf0.una_le_next hwf0.next_le_max, (span_of_room hwf0.send_room)⟩
  have hflt : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤ 2147483648 := by
    intro hiss_some
    by_cases hlt : row.send.iss.val < row.send.max.val
    · have hs := hmatch0.snd_sync hft hlt
      have := hwf0.una_le_next; have := hwf0.next_le_max; have := hwf0.send_room.1
      rw [hs.2.1, hs.2.2.1, UInt32.toNat_sub]; simp only [TcpLayerArrive.ofNat32, Nat.reducePow]; omega
    · have heq_im : row.send.max.val = row.send.iss.val := by
        have := hwf0.iss_le_una; have := hwf0.una_le_next; have := hwf0.next_le_max; omega
      have hnone := TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto
        (hmatch0.unsent_syn_no_syns hft heq_im).1
      rw [hnone] at hiss_some; cases hiss_some
  have htime_L : ∀ e ∈ toHostLog l, ∀ te, e.time = some te → te ≤ t :=
    fun e he te hte => Nat.le_trans (hclk.host_time_le e he te hte) hnow_le_t
  have hhold : ∀ y, hold y = true → ∃ q, receiveState inc.agreed (inc.proto ++ [.received x]) = some q ∧
      y ∈ q.queued ∧ q.fin ≠ some y := rstHeld_ok _ _
  have htx_eq : tx = rstTx net x.seg t stamp hold (tsval := tsval) :=
    (TcpLayerTopHandshakeSynRecvRstRfc.rstTx_of_ack net x.seg t stamp hold hack tsval).symm
  obtain ⟨hR'0, -, hno', hproto2⟩ := TcpLayerTopHandshakeConnRstLog.connRst_hostReads_rstTx
    (stamp := stamp) (hold := hold) (more := more) (tsval := tsval)
    hR hmatch0.in_names hcs_nm hnet htime_L hxt hmatch0.not_ended hmatch0.not_awaiting_rst
    hmatch0.not_pending_abort hnla hntw hmatch0.no_abort_call hmatch0.no_pending_obl hph hflt
    hmatch0.path_room
    (by
      cases net <;> simp only [Network.version, LocalConfig.pathVersion, fixedHeaderLen]
      · exact TcpLayerTopCloseAbort.tcpDeviceMms_ge_32_of_range .v4
          hrel.clock_inv.device_mtu_range (fun e => nomatch e)
      · exact TcpLayerTopCloseAbort.tcpDeviceMms_ge_32_of_range .v6
          hrel.clock_inv.device_mtu_range
          (fun _ => (hmatch0.v6_version hft hnet rfl).imp id
            (fun _ => by omega))) rfl
    hchallenge hrecv hact (fun h0 => by rw [hack] at h0; cases h0) htsval htsClock hnc hfits
    hretRoute hdispatch hhold hmore_loc hipf hRows.handOffs_complete
  rw [← htx_eq] at hR'0 hno' hproto2
  have hrn : ∀ rs, receiveState inc.agreed inc.proto = some rs → x.d.rcvNxt = rs.next := by
    intro rs hrs
    have hsy : synced inc.agreed inc.proto = true := by
      unfold synced; rw [hmatch0.phase_eq]; unfold rowPhase; rw [hsr]
    have hro := (hrecv.2.2.2.2.2.2.2.2.2.2 hsy).2.1
    unfold RcvNxtOk at hro; rw [hrs] at hro; exact hro
  have hmatch' := TcpLayerTopHandshakeSynRecvRstMatch.rowMatchesInc_connRst_synRecv
    (bufLaw laws) (runsLaw laws) (row := { row with now := n' }) (net := net) (t := t)
    (stamp := stamp) (more := more)
    hsr (TcpLayerTopTimersTickRfc.rmi_now_bump hmatch0 hn) hact hack hnc hq hrn hflt_row
    (TcpLayerTopHandshakeSynRecvRstMatch.rstHeld_covers _ _) hno' hts_sync' hece_sync'
  rw [← TcpLayerTopHandshakeSynRecvRstRfc.rstTx_of_ack net x.seg
    ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) stamp hold hack tsval] at hitem
  have hmatchR := hmatch'
  rw [← TcpLayerTopHandshakeSynRecvRstRfc.rstTx_of_ack net x.seg t stamp _ hack tsval] at hmatchR
  have step := TcpLayerTopHandshakeConnRstStep.connRst_step_rel_rstTx (hs'_ck := hs'_ck) (hs'_dev := hs'_dev) (ow := ow)
    hrel hR hRows hNB hDue hslot (Or.inr hsr) hcs_nm hmatch0 hph hnet hact
    (fun h0 => by rw [hack] at h0; cases h0) htsval htsClock hnc hxt hb hfits
    hretRoute hdispatch hchallenge hrecv hhold hmore_loc hipf hs'_clk hs'_start hs'_cap hs'_len hs'_lt
    hs'_old hs'_new hitem hs'_key hs'_turn hs'_rep hs'_adv hs'_dm hs'_da hs'_cnt hs'_other n' hn hn' hs'_at
    how hmatchR
  have step' : TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ [ev]) (h ++ [.below b]) ∧ r.At t [ev] ∧
      OnTime r l [ev] t t := by
    simpa only [TcpLayerTopHandshakeSynRecvRstRfc.rstTx_of_ack net x.seg (hack := hack)
      (tsval := tsval)] using step
  obtain ⟨hRel', hAt, hOT⟩ := step'
  let inc2 := rstInc inc x m tx more
  let cs' : Nat → List (Inc Msg) := fun n => if n = nm then init ++ [inc2] else cs n
  have hR' : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs' (tcpCookieTags cookieKey) := by
    rw [toHostLog_append, TcpLayerTopHandshakeConnRstHost.toHostLog_connRst]
    exact hR'0
  have hinc_mem : inc ∈ cs nm := by rw [hcs_nm]; simp
  have hquiet_tx : QuietRst tx := by rw [htx_eq]; exact quietRst_rstTx net x.seg t stamp hold tsval
  obtain ⟨howed2, -, -, -, hsnd2⟩ := TcpLayerTopHandshakeSynRecvRstTrace.connRst_after_rstTx net
    inc.agreed inc.proto x t stamp hold _ rfl hmatch0.no_owed_rst hact hmatch0.not_ended tsval
  have hsnd1 := TcpLayerTopHandshakeSynSentDropSpec.sndState_snoc_np hne inc.agreed inc.proto
  have hproto2' : inc2.proto = (inc.proto ++ [.received x]) ++ [.sent tx] := hproto2
  have hsyns : crossingSyns inc2.proto = false →
      ∀ s1 ∈ ourSyns inc2.proto, ∀ s2 ∈ ourSyns inc2.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty := by
    rw [hproto2', TcpLayerTopHandshakeSynRecvRstObs.crossingSyns_snoc_quiet _ _ hquiet_tx,
      TcpLayerTopHandshakeSynRecvRstObs.ourSyns_snoc_quiet _ _ hquiet_tx,
      TcpLayerTopDataArriveRfcCore.crossingSyns_snoc_nonProcess _ _ hne,
      TcpLayerTopDataRfcRx.ourSyns_snoc_received]
    exact hRows.all_syns_ws nm hmatch0.in_names inc hinc_mem
  have hmatch'' := TcpLayerTopFrameHost.rowMatchesInc_owes ow hmatch'
  have H : TcpLayerTopFrameHost.SlotStep deviceMtu mem laws s s' cs cs' l [ev] x.t at_ row
      { row with now := n', owes := ow } init inc inc2 :=
    { slot := hslot, at_row := hs'_at, count := hs'_cnt, other := hs'_other,
      generation_eq := rfl, cs_nm := hcs_nm, cs'_nm := ite_eq_left rfl,
      cs'_other := fun n hn0 => ite_eq_right hn0,
      start_eq := rfl, pair_eq := rfl, carried_eq := rfl,
      match0 := hmatch0,
      quiet := TcpLayerTopHandshakeConnRstHost.quietOf_connRst hxt.symm,
      clk_le := by rw [hs'_clk]; exact Nat.le_max_right _ _,
      reports_owed := fun h0 => by rw [hs'_rep]; exact h0 }
  have hRows' := TcpLayerTopFrameHostRows.rowsInv_after H hR hRows hR' hRel'.clock_inv
    (TcpLayerTopFrameHostRows.changedRows_now_owes H hRows (by rw [hsr]; nofun) hn hmatch'' hsyns)
    (TcpLayerTopFrameHost.changedPairs_of_same H hRows rfl rfl) (by rw [hsr]; nofun) (fun _ => rfl)
    TcpLayerTopHandshakeConnRstHost.noHandOff_connRst
    (TcpLayerTopHandshakeConnRstHost.oneWay_connRst hquiet_tx.rst hne)
  have hNB' := TcpLayerTopFrameHostDue.notBefore_after H hRows hNB
    (TcpLayerTopFrameHostDue.changedNotBefore_now H hNB hn how (by rw [hsr]; nofun))
  have hDue' := TcpLayerTopFrameHostDue.due_after H hRows hDue
    (TcpLayerTopFrameHostDue.changedDue_now_owes H hDue how
      (by rw [hproto2', htx_eq]; exact howed2)
      (by rw [hproto2', htx_eq]; exact hsnd2.trans hsnd1)
      (TcpLayerTopFrameHostDue.noNewAck_snoc_unprocessed (x := x) (tx := tx) rfl
        (by rw [hproto2']; simp) hne) hn (TcpLayerTopHandshakeConnRstStep.rstInc_entries ..) (by simp)
      (fun before => .of_opening hmatch'' (.inr (.inr hsr)) before.opening))
  have hRec' : RecordsInv deviceMtu laws s' cs' :=
    recordsInv_step hRowsPlus.2 hs'_cnt hs'_other (fun n hn0 => ite_eq_right hn0) hslot hs'_at
      (fun old => by
        change LastRecords deviceMtu (runsLaw laws) { row with now := n', owes := ow } (cs' nm)
        rw [show cs' nm = init ++ [inc2] from ite_eq_left rfl]
        rw [hcs_nm] at old
        exact old.of_snoc (row' := { row with now := n', owes := ow }) (inc' := inc2)
          (expiry := fun _ => .of_not_silent (TcpLayerSynExpiry.not_silent_of_appended_receive
            (TcpLayerTopHandshakeConnRstStep.rstInc_entries inc x m tx more)))
          (fun holdRec => rowRecords_synRecv_rstInc (tsval := tsval) n' ow holdRec hmatch0 hsr hn hact hack hnc)
          (OrphanDeadlineStep.of_state (by change row.state ≠ .FinWait2; rw [hsr]; exact conn.State.noConfusion))
          (fun r => r.of_inert_snd (es := [.received x m, .sent tx more]) rfl rfl rfl rfl rfl id rfl
            (by
              show entries (TcpLayerTopRecoverable.extendLast
                (TcpLayerTopRecoverable.extendLast inc (.entry (.received x m)))
                (.entry (.sent tx more))).log = _
              rw [TcpLayerTopCloseHelpers.entries_extendLast_entry,
                TcpLayerTopCloseHelpers.entries_extendLast_entry, List.append_assoc]
              rfl)
            (by
              show sndState inc2.agreed inc2.proto = sndState inc.agreed inc.proto
              rw [hproto2', htx_eq]
              exact hsnd2.trans hsnd1)
            (fun e member z m' same => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at member
              rcases member with rfl | rfl
              · cases same
              · cases same
                exact Or.inr hquiet_tx.rst)
            (fun e member t' n same => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at member
              rcases member with rfl | rfl <;> cases same)))
  exact ⟨⟨hRel'.kept, hRel'.clock_inv, hRel'.host_queue,
    ⟨cs', hR', ⟨hRows', hRec'⟩, hNB', hDue'⟩, hRel'.only_logged, hRel'.opened⟩, hAt, hOT⟩

/-- Carried active `<RST>` refusal step (`reset`) on a `SYN-RECEIVED` row. -/
theorem synRecv_reset_step_plus
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg}
    {x : Rx} {m : RecvMore}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRowsPlus : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hrst : x.d.action = .reset)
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
    (hrecv : ∀ net, network inc.pair = some net →
      RecvOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) inc.agreed inc.proto x)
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
    (hstate : row'.state = .Closed) (hgen : row'.generation = row.generation)
    (howes : row'.owes = false) (hreset : row'.reset = row.reset)
    (hadv_row : s.advice_owed = false → row'.retrans.negative_advice_owed = false)
    (hretrans_lim : row'.retrans.r2_syn_ms = row.retrans.r2_syn_ms)
    (htimers : row'.timers = conn.Timers.NONE)
    (hut_at : row'.user_timeout_at = seq.FAR) (hka_at : row'.keep_alive_at = seq.FAR)
    (hka_owed : row'.keep_alive_owed = conn.KeepAlive.No)
    (hrtt_cfg : row'.rtt_config = row.rtt_config)
    (hut_ms : row'.user_timeout_ms = row.user_timeout_ms)
    (hka_ms : row'.keep_alive_ms = row.keep_alive_ms)
    (hidle : row'.idle = row.idle) (hack_delay : row'.ack_delay_ms = row.ack_delay_ms)
    (hchal : row'.challenge = row.challenge)
    (hreopen_tw : row'.tw_at_far = false)
    (hreports : row'.reports = { row.reports with close := .Refused, pending := true })
    (hrx_edge : row'.recv.edge = row.recv.edge) (hrx_next : row'.recv.next = row.recv.next)
    (hrx_wf : RingSized row'.recv_buffer)
    (htx_wf : RingSized row'.send_buffer)
    (hrx_st : row'.recv_buffer.storage = row.recv_buffer.storage)
    (htx_st : row'.send_buffer.storage = row.send_buffer.storage)
    (hearly_rows : row'.early.rows = row.early.rows)
    (hsacked_rows : row'.sacked.rows = row.sacked.rows)
    (hearly_len : row'.early.len = 0#usize) (hsacked_len : row'.sacked.len = 0#usize)
    (hdef0 : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (hcold' : ColdMaskSound row') (hnow' : row'.now.val ≤ s'.clock.val)
    (keeps : TcpLayerTopCloseRowEnd.ResetKeeps row row')
    (queued : ∀ rs, receiveState inc.agreed inc.proto = some rs → x.d.queued = rs.queued)
    (hsettings : row'.settings = row.settings := by first | rfl | assumption)
    (htx_empty : row'.send_buffer.len = 0#usize := by first | rfl | assumption)
    (hflight : row'.flight = TcpEffect.flightCleared row.flight := by first | rfl | assumption)
    (horphaned : row'.orphaned = row.orphaned := by first | rfl | assumption)
    (hrx_size : row'.recv_buffer.size = row.recv_buffer.size := by first | rfl | assumption)
    (htx_size : row'.send_buffer.size = row.send_buffer.size := by first | rfl | assumption)
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption)
    (hnext_rtt : row'.next_rtt_config = row.next_rtt_config := by first | rfl | assumption)
    (hs'_ck : s'.cookies = s.cookies := by first | rfl | assumption)
    (hs'_dev : s'.device_mtu = s.device_mtu := by first | rfl | assumption)
    (hfin_none : row'.send.fin = conn.Fin.None := by first | rfl | assumption)
    (hiss_kept : row'.send.iss = row.send.iss := by first | rfl | assumption)
    (hmax_kept : row'.send.max = row.send.max := by first | rfl | assumption)
    (hinitial_kept : row'.send_cold.iw_sent = row.send_cold.iw_sent := by first | rfl | assumption)
    (hfirst : row'.retrans.first_handoff = .None := by first | rfl | assumption) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let t := r.clock l now
    let nm := slotRecordId at_ row
    let ev1 : CallsEv Msg := .host (.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩)
    let ev2 : CallsEv Msg := .queueReport nm t .refused
    TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ [ev1, ev2]) (h ++ [.below b]) ∧
    r.At t [ev1, ev2] ∧
    OnTime r l [ev1, ev2] t t := by
  intro r t nm ev1 ev2
  have hRows := hRowsPlus.1
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hnot_tw : row.state ≠ .TimeWait := by rw [hsr]; nofun
  have hph0 : phase inc.agreed inc.proto = .synReceived := by
    rw [hmatch0.phase_eq]; unfold rowPhase; rw [hsr]
  have hph_ne : phase inc.agreed inc.proto ≠ .start := by rw [hph0]; nofun
  have hrep_ph : Report.refused =
      if phase inc.agreed inc.proto = .synReceived then .refused else .aborted := by
    rw [hph0]; rfl
  obtain ⟨⟨hRel', hAt, hOT⟩, cs', hR', rows', nb', due', off, record⟩ :=
    TcpLayerTopDataArriveRst.arrive_reset_step_with (hs'_ck := hs'_ck) (hs'_dev := hs'_dev)
    (x := x) (m := m) (row' := row') (s' := s') (rep := .refused) (crep := .Refused) (now := now) (b := b)
    hrel hR hRows hNB hDue hslot hft hnot_tw hph_ne hcs_nm hmatch0 hrst hxt hb hfits hretRoute
    hdispatch hchallenge hrecv hs'_clk hs'_owed hs'_start hs'_len hs'_key hs'_turn hs'_rep hs'_adv
    hs'_dm hs'_da hs'_cnt hs'_other hs'_at hstate hgen howes hreset hadv_row hretrans_lim htimers
    hut_at hka_at hka_owed hrtt_cfg hut_ms hka_ms hidle hack_delay hchal hreopen_tw
    (Or.inr ⟨rfl, rfl⟩) hrep_ph hreports hrx_edge hrx_next hrx_wf htx_wf hrx_st htx_st
    hearly_rows hsacked_rows hearly_len hsacked_len hdef0 hcold' hnow'
    (hsettings := hsettings) (hflight := hflight) (horphaned := horphaned) (hrx_size := hrx_size) (htx_size := htx_size)
  have records' := recordsInv_gone hRowsPlus.2 hs'_cnt hs'_other hslot hs'_at
    (by rw [hstate]; exact id) off
    (fun _ => by
      rw [TcpLayerTopCloseRowEnd.recordId_same hgen, record]
      exact TcpLayerTopCloseRowEnd.rowEnd_of_accepted_reset hR hRows hslot hft hcs_nm hmatch0 hrst
        queued keeps hgen)
  exact ⟨⟨hRel'.kept, hRel'.clock_inv, hRel'.host_queue,
    ⟨cs', hR', ⟨rows', records'⟩, nb', due'⟩, hRel'.only_logged, hRel'.opened⟩, hAt, hOT⟩

#print axioms synRecv_connRst_step_plus
#print axioms synRecv_reset_step_plus

end HostStepPlusHelpers

end TcpLayerTopRowsInvPlusArriveSynRecv
