import TcpLayer.Lemmas.Data.Arrive.RfcCore.Step.ArriveNonProcessStepRelOfCursor
import TcpLayer.Lemmas.Timers.RowTimersKept
import TcpLayer.Lemmas.Cookie.Tag

/-! # A non-processing arrival that keeps SND.NXT

`arrive_nonProcess_step_rel_of_tcb` is `arrive_nonProcess_step_rel_of_cursor` for a row whose
send variables all stay and whose answered segment is no passive SYN retry. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopDataKept
open TcpLayerTopDataUserHelpers TcpLayerTopDataRfc TcpLayerTopDataRfcRx
open TcpLayerTopDataRfcHostRx TcpLayerTopDataRelOnTime TcpLayerTopDataAlign
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataArriveRfcCore

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- Master `TcpTopRel` + `At` + `OnTime` preservation for any non-`.process`,
non-ending arrival (`IsNonProcessReply`: `.replyAck` or `.dropSilent`) on an
open data row `at_`, updating only `s.clock` and slot `at_` to `row'`. -/
theorem arrive_nonProcess_step_rel_of_tcb
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg}
    {x : Rx} {m : RecvMore}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hft : HasFourTuple row.state)
    (hnot_tw : row.state ≠ .TimeWait)
    (hopen : phase inc.agreed inc.proto ≠ .start ∨
      listens inc.log = false ∧ activeOpen inc.log = true)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hact : IsNonProcessReply x.d.action)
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
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key)
      tcpEndpointConfig inc.agreed (entries inc.log) x)
    (hrecv : ∀ net, network inc.pair = some net →
      RecvOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) inc.agreed inc.proto x)
    -- Host-state update on `s'`:
    (hs'_clk : s'.clock.val = max (callTime now) s.clock.val)
    (hs'_owed : s'.owed = s.owed)
    (hs'_start : s'.owed_start = s.owed_start)
    (hs'_len : s'.owed_len = s.owed_len)
    (hs'_key : s'.key = s.key)
    (hs'_turn : s'.turn = s.turn)
    (hs'_rep : s'.reports_owed = s.reports_owed)
    (hs'_adv : s'.advice_owed = s.advice_owed)
    (hs'_dm : s'.deferred_mask = s.deferred_mask)
    (hs'_da : s'.deferred_at = s.deferred_at)
    (hs'_cnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hs'_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ =
      ok (some (TcpEffect.waitedRow row')))
    -- Row-field preservation on `row'`:
    (hstate : row'.state = row.state)
    (hgen : row'.generation = row.generation)
    (hends : row'.ends = row.ends)
    (hbound : row'.bound = row.bound)
    (hsend : row'.send = row.send)
    (hrecv_f : row'.recv = row.recv)
    (hsendBuf : row'.send_buffer = row.send_buffer)
    (hrecvBuf : row'.recv_buffer = row.recv_buffer)
    (hearly : row'.early = row.early)
    (hsettings : row'.settings = row.settings)
    (hrcold : { row'.recv_cold with invalid_ack_at := row.recv_cold.invalid_ack_at } = row.recv_cold)
    (hscold : row'.send_cold = row.send_cold)
    (hsacked : row'.sacked = row.sacked)
    (hagreed : row'.agreed = row.agreed)
    (hnagle : row'.nagle = row.nagle)
    (hcc : row'.cc = row.cc)
    (hretrans : row'.retrans = row.retrans)
    (hut_ms : row'.user_timeout_ms = row.user_timeout_ms)
    (hka_ms : row'.keep_alive_ms = row.keep_alive_ms)
    (hut_at : row'.user_timeout_at = row.user_timeout_at)
    (hka_at : row'.keep_alive_at = row.keep_alive_at)
    (hka_owed : row'.keep_alive_owed = row.keep_alive_owed)
    (hidle : row'.idle = row.idle)
    (hprobes : row'.probes_unanswered = row.probes_unanswered)
    (hprobe_ans : row'.probe_answered = row.probe_answered)
    (hreports : row'.reports = row.reports)
    (htos : row'.tos = row.tos)
    (hhop : row'.hop_limit = row.hop_limit)
    (hopened : row'.opened = row.opened)
    (hcong : row'.congestion = row.congestion)
    (hkarn : row'.karn = row.karn)
    (htimers : row'.timers = row.timers)
    (hreset : row'.reset = row.reset)
    (htw_at_far : row'.tw_at_far = row.tw_at_far)
    (hreopen : row'.reopen = row.reopen)
    (hrtt : row'.rtt = row.rtt)
    (hrtt_cfg : row'.rtt_config = row.rtt_config)
    (hack_delay : row'.ack_delay_ms = row.ack_delay_ms)
    (htx_base : row'.tx_base_sum = row.tx_base_sum)
    (htx_max : row'.tx_max_len = row.tx_max_len)
    (hka_from : row'.keep_alive_from = row.keep_alive_from)
    (hlast_ka : row'.last_keep_alive = row.last_keep_alive)
    (hout_since : row'.retrans.retry_since = row.retrans.retry_since)
    (idleClocks : (row'.incarnation.last_heard, row'.incarnation.idle_timeout_from) =
      (row.incarnation.last_heard, row.incarnation.idle_timeout_from))
    (hoffer_ts : row'.offer_timestamps = row.offer_timestamps)
    (hecn_en : row'.ecn.enabled = row.ecn.enabled)
    (hhas_rxw : row'.has_rx_ack_window = row.has_rx_ack_window)
    (hlast_rxw : row'.last_rx_ack_window = row.last_rx_ack_window)
    (hecn_cwr : row'.ecn.cwr_owed = row.ecn.cwr_owed)
    (hecn_red : row'.ecn.reduced_until = row.ecn.reduced_until)
    (hecn_hold : row'.ecn.timer_hold = row.ecn.timer_hold)
    (hecn_end : row'.ecn.hold_end = row.ecn.hold_end := by first | rfl | assumption)
    (hchal : row'.challenge.count.val ≤ row'.settings.challenge_limit.val)
    (hnow' : row'.now.val = s'.clock.val)
    (hnow_ge : row.now.val ≤ row'.now.val)
    (hdef' : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (hcold' : ColdMaskSound row')
    (howes_mono : row.owes = true → row'.owes = true)
    (hack_mono : row.ack_owed = true → row'.ack_owed = true)
    (hreply_owes : x.d.action = .replyAck → RowReadyOrDeferred row')
    (hreply_ack : x.d.action = .replyAck → row'.ack_owed = true)
    (hts_sync' : row'.agreed.stamps = conn.Stamps.On →
      ∀ tc, tsState inc.agreed (inc.proto ++ [.received x]) = some tc →
        tc.st.tsRecent = UInt32.ofNat row'.ts_recent.val ∧
        tc.st.lastAckSent = UInt32.ofNat row'.last_ack_sent.val ∧
        tc.lastRecordMs = row'.recv_cold.ts_recent_at.val ∧
        (tc.st.tsRecentValid = false →
          TcpProtoSpec.tsIdleLimitMs < row'.now.val - row'.recv_cold.ts_recent_at.val) ∧
        row'.last_ack_sent.val ≤ row'.recv.next.val ∧
        row'.recv.edge.val - row'.last_ack_sent.val ≤ 1073741824)
    (hece_sync' : row'.agreed.ecn = .On ∨ row'.state = .SynSent →
      (eceOn (inc.proto ++ [.received x]) = true ↔ row'.ecn.ece_owed = true))
    (hinv_sync' : ∀ (rb : Usize) (k : Std.Array U8 32#usize),
      match TcpProtoSpec.invalidAckAt (tcpLocalConfigOf rb deviceMtu k) inc.agreed (inc.proto ++ [.received x]) with
      | none => row'.incarnation.recv_cold.invalid_ack_at = seq.FAR
      | some t => row'.incarnation.recv_cold.invalid_ack_at.val = t)
    (hisn : row'.isn = row.isn := by first | rfl | assumption)
    (hchosen : row'.incarnation.isn_chosen_at = row.incarnation.isn_chosen_at := by
      first | rfl | assumption)
    (hresend : row'.incarnation.resend = row.incarnation.resend := by first | rfl | assumption)
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption)
    (hnext_rtt : row'.next_rtt_config = row.next_rtt_config := by first | rfl | assumption)
    (horphaned : row'.orphaned = row.orphaned := by first | rfl | assumption)
    (hs'_ck : s'.cookies = s.cookies := by first | rfl | assumption)
    (hs'_am : s'.cookie_ack_mtu = s.cookie_ack_mtu := by first | rfl | assumption)
    (hs'_dev : s'.device_mtu = s.device_mtu := by first | rfl | assumption)
    (hlport : row'.listener_port = row.listener_port := by first | rfl | assumption)
    (hdrop_ack : x.d.action = .dropSilent → row.state = .SynReceived →
      row.send.iss.val < row.send.max.val → row'.ack_owed = true → row.ack_owed = true := by
      first | exact fun _ _ _ flag => flag | assumption)
    (hflight : row'.flight = row.flight := by first | rfl | assumption)
    (hended : row'.incarnation.ended = row.incarnation.ended := by first | rfl | assumption) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let t := r.clock l now
    let nm := slotRecordId at_ row
    let ev : CallsEv Msg := .host (.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩)
    TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ [ev]) (h ++ [.below b]) ∧
    r.At t [ev] ∧
    OnTime r l [ev] t t := by
  intro r t nm ev
  obtain ⟨rel, atTime, onTime, -⟩ :=
    arrive_nonProcess_step_rel_of_cursor (nx := row.send.next) (row' := TcpEffect.waitedRow row')
      hrel hR hRows hNB hDue hslot hft hnot_tw hopen hcs_nm hmatch0 hact
      (.inl ⟨rfl, fun answered => ⟨ordinary answered, hreply_ack answered⟩⟩) hnc hq hxt hb hfits
      hretRoute hdispatch hchallenge hrecv hs'_clk hs'_owed hs'_start hs'_len hs'_key hs'_turn
      hs'_rep hs'_adv hs'_dm hs'_da hs'_cnt hs'_other hs'_at hstate hgen hends hbound
      (hsend.trans rfl) hrecv_f hsendBuf hrecvBuf hearly hsettings hrcold hscold hsacked (.inl hagreed)
      hnagle hcc hretrans hut_ms hka_ms hka_owed hidle hprobes hprobe_ans hreports
      htos hhop hopened hcong hkarn
      (by rw [(TimersWaited.of_waited row').others, htimers])
      ((PersistWaited.of_waited row').frame (by rw [htimers]) rfl rfl rfl rfl rfl rfl)
      (fun wake => (wake.of_frame (by rw [← htimers]) hsend (by rw [hsendBuf])).waited)
      (fun shut => (TcpEffect.waitTimers_starts (row := row') shut).imp_left (·.trans (congrArg (·.persist) htimers))) (Started.of_waited row')
      ((TcpLayerRowTimers.RowTimers.of_inv hNB hslot).kept hstate hsend hsettings hretrans hut_ms hka_ms
        hut_at hka_at hka_owed hidle hprobes hprobe_ans hopened htimers hrtt hka_from hlast_ka hout_since
        (congrArg Prod.fst idleClocks) (congrArg Prod.snd idleClocks) hnow_ge hdef' howes_mono (by rw [hsendBuf])).waited
      hreset htw_at_far hreopen hrtt hrtt_cfg hack_delay
      htx_base htx_max hka_from hlast_ka hout_since (congrArg Prod.fst idleClocks) hoffer_ts hecn_en hhas_rxw hlast_rxw
      hecn_cwr hecn_red hecn_hold hchal hnow' hnow_ge hdef' hcold' howes_mono hack_mono hreply_owes
      hts_sync' hece_sync' hinv_sync'
      (hecn_end := hecn_end) (hisn := hisn) (hchosen := hchosen) (hresend := hresend) (hs'_gen := hs'_gen) (hnext_rtt := hnext_rtt) (horphaned := horphaned) (hended := hended)
      (hdrop_ack := hdrop_ack) (hs'_ck := hs'_ck) (hs'_am := hs'_am) (hs'_dev := hs'_dev) (hlport := hlport) (hflight := hflight)
  exact ⟨rel, atTime, onTime⟩

end TcpLayerTopDataArriveRfcCore
