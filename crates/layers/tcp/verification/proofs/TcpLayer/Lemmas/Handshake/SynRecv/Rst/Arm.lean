import FictionetLayerTcp
import TcpLayer.Lemmas.Close.Abort.Records.PathLimitGe32OfRoom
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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Handshake.Conn.Rst.Log
import TcpLayer.Lemmas.Handshake.Conn.Rst.Step.AckDeadlinesSnocRst
import TcpLayer.Lemmas.Handshake.Conn.Rst.Step.ConnRstStepRel
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Match
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Rfc.ValidTraceUntimedSnocReplyRst
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Frame.V6Device

/-! # A SYN-RECEIVED row's bad ACK and its reset: the `TcpTopRel` step

RFC 9293 §3.10.7.4, fifth check, SYN-RECEIVED STATE: an arriving segment
whose acknowledgment is not acceptable is answered with
<SEQ=SEG.ACK><CTL=RST>. The SYN-RECEIVED classifier
(`TcpLayerTopHandshakeSynRecvClassify`, outcome `replyRst`) leaves the row
`{ row with owes := row.ack_owed || row.owes }` and the reply `.Reset sg.ack`,
which the host queues with `owe_with_ts`.

`arrive_replyRst_synRecv_step_rel`: `TcpLayerTopHandshakeConnRstStep.connRst_step_rel`
for a SYN-RECEIVED row, its row-against-log premise discharged by
`TcpLayerTopHandshakeSynRecvRstMatch.rowMatchesInc_connRst_synRecv`. The reset
declares held every queued position but the FIN (`rstHeld`). The remaining
premises are those of `connRst_step_rel` and, for the row's timestamp and ECE
facts after the arrival, those `TcpLayerTopDataArriveRfcCore.arrive_nonProcess_step_rel`
takes.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopDataKept TcpLayerTopDataRelOnTime

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvRstArm

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopHandshakeSynRecvRstRfc (replyRstTx)
open TcpLayerTopHandshakeSynRecvRstObs (rstHeld rstHeld_ok)

variable {M Bf Rn Rw Ow : Type}

theorem arrive_replyRst_synRecv_step_rel
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {net : Network}
    {x : Rx} {m : RecvMore} {stamp : Option UInt32} {more : SendMore}
    {item : Owed} {tsval : UInt32}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hst : row.state = .SynReceived)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hnet : network inc.pair = some net)
    -- The arrival:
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
    (n' : U64) (hn : row.now.val ≤ n'.val) (hn' : n'.val ≤ s'.clock.val)
    -- The row's timestamp and ECE facts against the log with the arrival:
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
    -- The reset:
    (hmore_loc : more.localAddress = inc.pair.localSocket.address)
    (hipf : more.ttl = ttlNow tcpEndpointConfig (entries inc.log ++ [.received x m]) ∧
      match userRoute (entries inc.log ++ [.received x m]) with
      | some r => more.sourceRoute = some r
      | none =>
        openedPassively (entries inc.log ++ [.received x m]) = true →
          returnRoutes (entries inc.log ++ [.received x m]) ≠ [] →
          ∃ r ∈ returnRoutes (entries inc.log ++ [.received x m]), more.sourceRoute = some r)
    -- The host after `owe_with_ts`:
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
    -- The classifier's `replyRst` row:
    (hs'_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ =
      ok (some { row with now := n', owes := row.ack_owed || row.owes }))
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption)
    (hs'_ck : s'.cookies = s.cookies := by first | rfl | assumption)
    (hs'_am : s'.cookie_ack_mtu = s.cookie_ack_mtu := by first | rfl | assumption)
    (hs'_dev : s'.device_mtu = s.device_mtu := by first | rfl | assumption) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let t := r.clock l now
    let tx := replyRstTx net x.seg t stamp (rstHeld inc.agreed (inc.proto ++ [.received x]))
      (tsval := tsval)
    let ev : CallsEv Msg := .connRstOwe t (slotRecordId at_ row) inc.pair x m tx more
    TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ [ev]) (h ++ [.below b]) ∧
    r.At t [ev] ∧
    OnTime r l [ev] t t := by
  intro r t tx ev
  set nm := slotRecordId at_ row with hnm_def
  set hold := rstHeld inc.agreed (inc.proto ++ [.received x]) with hhold_def
  have hclk := hrel.clock_inv
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hph : phase inc.agreed inc.proto ≠ .start := by
    rw [hmatch0.phase_eq]; unfold rowPhase; rw [hst]; simp
  have ht_val : t = max (callTime now) s.clock.val := by
    show (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now = max (callTime now) s.clock.val
    unfold tcpHostForm HostCalls.form; dsimp only [Rfc.clock]
    have hlat : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l = s.clock.val := hclk.clock_eq.symm
    change max (callTime now) ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l) = max (callTime now) s.clock.val
    rw [hlat]
  have hnow_le_t : s.clock.val ≤ t := by rw [ht_val]; omega
  -- The log facts `connRst_hostReads` reads.
  have hss := hmatch0.state_sync hft
  have hntw : timeWait inc.agreed inc.proto = false := by rw [hss.1, hst]
  have hnla : lastAck inc.agreed inc.proto = false := by rw [hss.2.2.1, hst]
  have hwf0 := (hRows.slot_wf at_ row hslot).connected hft
  have hflt_row : row.send.iss.val ≤ row.send.una.val ∧ row.send.una.val ≤ row.send.max.val ∧
      row.send.max.val - row.send.una.val ≤ 1073741826 :=
    ⟨hwf0.iss_le_una, Nat.le_trans hwf0.una_le_next hwf0.next_le_max, (span_of_room hwf0.send_room)⟩
  have hflt : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤
        2147483648 := by
    intro hiss_some
    by_cases hlt : row.send.iss.val < row.send.max.val
    · have hs := hmatch0.snd_sync hft hlt
      rw [hs.2.1, hs.2.2.1, UInt32.toNat_sub]
      simp only [TcpLayerArrive.ofNat32, Nat.reducePow]
      omega
    · have heq_im : row.send.max.val = row.send.iss.val := by omega
      have hnone := TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto
        (hmatch0.unsent_syn_no_syns hft heq_im).1
      rw [hnone] at hiss_some; cases hiss_some
  have htime_L : ∀ e ∈ toHostLog l, ∀ te, e.time = some te → te ≤ t :=
    fun e he te hte => Nat.le_trans (hclk.host_time_le e he te hte) hnow_le_t
  have hhold : ∀ y, hold y = true → ∃ q, receiveState inc.agreed (inc.proto ++ [.received x]) = some q ∧
      y ∈ q.queued ∧ q.fin ≠ some y := rstHeld_ok _ _
  obtain ⟨-, -, hno', -⟩ := TcpLayerTopHandshakeConnRstLog.connRst_hostReads_rstTx
    (stamp := stamp) (hold := hold) (more := more) (tsval := tsval)
    hR hmatch0.in_names hcs_nm hnet htime_L hxt hmatch0.not_ended hmatch0.not_awaiting_rst
    hmatch0.not_pending_abort hnla hntw hmatch0.no_abort_call hmatch0.no_pending_obl hph hflt
    hmatch0.path_room
    (by
      cases net <;> simp only [Network.version, LocalConfig.pathVersion, tcpLocalConfigOf,
        fixedHeaderLen]
      · exact TcpLayerTopCloseAbort.tcpDeviceMms_ge_32_of_range .v4
          hrel.clock_inv.device_mtu_range (fun e => nomatch e)
      · exact TcpLayerTopCloseAbort.tcpDeviceMms_ge_32_of_range .v6
          hrel.clock_inv.device_mtu_range
          (fun _ => (hmatch0.v6_version hft hnet rfl).imp id
            (fun _ => by omega))) rfl
    hchallenge hrecv hact (fun h0 => by rw [hack] at h0; cases h0) htsval htsClock hnc hfits
    hretRoute hdispatch hhold hmore_loc hipf hRows.handOffs_complete
  rw [TcpLayerTopHandshakeSynRecvRstRfc.rstTx_of_ack net x.seg t stamp hold hack tsval] at hno'
  -- RCV.NXT of the arrival (`RecvOk`, the synchronized checks).
  have hrn : ∀ rs, receiveState inc.agreed inc.proto = some rs → x.d.rcvNxt = rs.next := by
    intro rs hrs
    have hsy : synced inc.agreed inc.proto = true := by
      unfold synced; rw [hmatch0.phase_eq]; unfold rowPhase; rw [hst]
    have hro := (hrecv.2.2.2.2.2.2.2.2.2.2 hsy).2.1
    unfold RcvNxtOk at hro; rw [hrs] at hro; exact hro
  have hmatch' := TcpLayerTopHandshakeSynRecvRstMatch.rowMatchesInc_connRst_synRecv
    (bufLaw laws) (runsLaw laws) (row := { row with now := n' }) (net := net) (t := t) (stamp := stamp) (more := more)
    hst (TcpLayerTopTimersTickRfc.rmi_now_bump hmatch0 hn) hact hack hnc hq hrn hflt_row
    (TcpLayerTopHandshakeSynRecvRstMatch.rstHeld_covers _ _) hno' hts_sync' hece_sync'
  rw [← TcpLayerTopHandshakeSynRecvRstRfc.rstTx_of_ack net x.seg
    ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) stamp hold hack tsval] at hitem
  rw [← TcpLayerTopHandshakeSynRecvRstRfc.rstTx_of_ack net x.seg t stamp hold hack tsval] at hmatch'
  have step := TcpLayerTopHandshakeConnRstStep.connRst_step_rel_rstTx (ow := row.ack_owed || row.owes)
    hrel hR hRows hNB hDue hslot (Or.inr hst) hcs_nm hmatch0 hph hnet hact
    (fun h0 => by rw [hack] at h0; cases h0) htsval htsClock hnc hxt hb hfits
    hretRoute hdispatch hchallenge hrecv hhold hmore_loc hipf hs'_clk hs'_start hs'_cap hs'_len hs'_lt
    hs'_old hs'_new hitem hs'_key hs'_turn hs'_rep hs'_adv hs'_dm hs'_da hs'_cnt hs'_other n' hn hn' hs'_at
    (fun h0 => by rw [h0, Bool.or_true]) hmatch'
  simpa only [TcpLayerTopHandshakeSynRecvRstRfc.rstTx_of_ack net x.seg (hack := hack) (tsval := tsval)]
    using step

#print axioms arrive_replyRst_synRecv_step_rel

end TcpLayerTopHandshakeSynRecvRstArm
