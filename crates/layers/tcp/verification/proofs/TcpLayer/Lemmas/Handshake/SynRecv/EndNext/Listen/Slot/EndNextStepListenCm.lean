import RfcFormTcpUniq
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.Rfc.React.Trace.EndpointTraceUntimedSnocNonWireReact
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Handshake.SynRecv.BoundLocal
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.ListenRowMatch
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.Slot.HostReadsPassiveResetListen
import TcpLayer.Lemmas.Handshake.SynRecv.ListenRules
import TcpLayer.Lemmas.Handshake.SynRecv.ToListen
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Reads.Lists
import TcpLayer.Lemmas.Timers.Tick.Return.Reads.HostReadsAppendReincarnateEntriesOfMidTcbs
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Effect.Conn.TimersNone
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Late.AnsweredKept

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopHandshakeSynRecvEndNextDefs
open TcpLayerTopHandshakeSynRecvToListen TcpLayerTopHandshakeSynRecvEndNextListen

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvEndNextListenSlot

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- Append the report to the ended passive connection's receive trace. -/
theorem endpointTrace_abandoned_report {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Msg)} {reopened : Bool}
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (x : Rx) (m : RecvMore) (octets : Nat)
    (action : x.d.action = .toListen)
    (positive : 0 < queued a tr) (covers : queued a tr ≤ octets)
    (time : ∀ e ∈ tr, e.time ≤ x.t)
    (receive : EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.received x m]) reopened staleOffer handedOff cookie)
    (noPending : NoPendingEndpointObligations cfg a (tr ++ [.received x m]) reopened (cookie := cookie)) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      (tr ++ [.received x m, .report x.t (.abandoned octets)]) reopened staleOffer handedOff cookie := by
  let before := tr ++ [Entry.received x m]
  have len : before.length = tr.length + 1 := by simp [before]
  have tailIndex {i : Nat} (hi : i + 1 = before.length) : i = tr.length := by omega
  have tail : before[tr.length]? = some (.received x m) := by simp [before]
  have valid : EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      (before ++ [.report x.t (.abandoned octets)]) reopened staleOffer handedOff cookie := by
    apply TcpLayerTopDataRfcReactTrace.endpointTraceUntimed_snoc_nonWireReact
      (Or.inr (Or.inr ⟨x.t, .abandoned octets, rfl⟩)) receive
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact time e he
      · rw [List.mem_singleton] at he
        subst e
        exact Nat.le_refl _
    · intro i hi
      obtain rfl := tailIndex hi
      refine ⟨?_, ?_⟩
      · intro y my found reset
        rw [tail] at found
        obtain ⟨rfl, rfl⟩ := Entry.received.inj (Option.some.inj found)
        rw [action] at reset
        cases reset
      · intro _ _ found _
        rw [tail] at found
        cases found
    · intro i _ _ hi found
      obtain rfl := tailIndex hi
      rw [tail] at found
      cases found
    · intro i _ hi found
      obtain rfl := tailIndex hi
      rw [tail] at found
      cases found
    · intro i _ hi found
      obtain rfl := tailIndex hi
      rcases found with ⟨found, -⟩ | ⟨found, -⟩ <;> rw [tail] at found <;> cases found
    · exact noPending.2.2.2.2.1
    · exact noPending.2.2.2.2.2.2.2.2.2.2.2.1
    · intro i _ hi found
      obtain rfl := tailIndex hi
      rw [tail] at found
      cases found
    · intro _ _ impossible
      cases impossible
    · intro _ _ impossible
      cases impossible
    · intro _ _ impossible
      cases impossible
    · intro _ _ impossible
      cases impossible
    · intro _ _ impossible
      cases impossible
    · intro _ _ _ _ impossible
      cases impossible
    · intro t report actual
      obtain ⟨rfl, rfl⟩ := Entry.report.inj actual
      exact Or.inl (abandoned_report_response a tr x m octets action positive covers)
  simpa [before, List.append_assoc] using valid

open TcpLayerTopTimersTickReads (extendMany extendMany_log) in
open TcpLayerTopTimersTickReturnReads (endIncWith) in
/-- The validated passive return-to-LISTEN segment and its report belong to
the same ended incarnation. -/
theorem endInc_passive_reset_report_ok {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {staleOffer : Nat → List (Option Bool)} {handedOff : Bool}
    (inc : Inc Msg) (x : Rx) (m : RecvMore) (octets : Nat)
    (action : x.d.action = .toListen)
    (positive : 0 < queued inc.agreed (entries inc.log))
    (covers : queued inc.agreed (entries inc.log) ≤ octets)
    (time : ∀ e ∈ entries inc.log, e.time ≤ x.t)
    (receive : (endInc inc x m).Ok cfgOf secret tolPpm cfg staleOffer handedOff)
    (noPending : NoPendingEndpointObligations cfg inc.agreed
      (entries (endInc inc x m).log) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt)) :
    (endIncWith inc [.received x m] (.report x.t (.abandoned octets))).Ok cfgOf secret tolPpm cfg staleOffer handedOff := by
  let endedRow := endIncWith inc [.received x m] (.report x.t (.abandoned octets))
  obtain ⟨net, network, oldOwn, oldTrace⟩ := receive
  refine ⟨net, network, ?_, ?_⟩
  · intro e member
    change e ∈ inc.own ++ [.entry (.received x m), .entry (.report x.t (.abandoned octets))] at member
    rw [show inc.own ++ [.entry (.received x m), .entry (.report x.t (.abandoned octets))] =
      (endInc inc x m).own ++ [.entry (.report x.t (.abandoned octets))] by
        simp [endInc, List.append_assoc]] at member
    rcases List.mem_append.mp member with old | new
    · exact oldOwn e old
    · rw [List.mem_singleton] at new
      subst e
      trivial
  · have original : entries (endInc inc x m).log = entries inc.log ++ [.received x m] := by
      change entries (inc.carried ++ (inc.own ++ [.entry (.received x m)])) = _
      rw [← List.append_assoc, TcpLayerTopDataRfc.entries_snoc_entry]
      rfl
    rw [original] at noPending oldTrace
    change EndpointTraceUntimed cfgOf secret net tolPpm cfg inc.agreed
      (entries endedRow.log) inc.start.isReopened staleOffer handedOff (endedRow.own.any Ev.isRebuilt)
    have finished : entries endedRow.log =
        entries inc.log ++ [.received x m, .report x.t (.abandoned octets)] := by
      change entries (endIncWith inc [.received x m] (.report x.t (.abandoned octets))).log = _
      rw [endIncWith, extendMany_log, TcpLayerTopDataRfc.entries_append]
      rfl
    rw [finished]
    have sameFlag : (endInc inc x m).own.any Ev.isRebuilt = endedRow.own.any Ev.isRebuilt :=
      (TcpLayerCookie.any_isRebuilt_snoc_entry _ _).trans
        (TcpLayerCookie.any_isRebuilt_append fun e member => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp member; rfl).symm
    exact (endpointTrace_abandoned_report x m octets action positive covers time oldTrace
      (by exact_flag noPending)).cookie_eq sameFlag

/-- Append an abandoned-SEND report to an ended passive connection trace whose
qualifying return to LISTEN is a wire close (`.hardIcmp true` or
`.toListenTimeout`). -/
theorem endpointTrace_abandoned_wire_report {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {cfg : EndpointConfig} {a : Agreed} {before : List (Entry Msg)} {reopened : Bool}
    (t octets j : Nat) (c : CloseCause)
    (cause : c = .hardIcmp true ∨ c = .toListenTimeout)
    (atClose : before[j]? = some (.wire (.closed t c)))
    (inResp : inResponse (before ++ [.report t (.abandoned octets)]) j before.length = true)
    (positive : 0 < queued a (before.take j))
    (covers : queued a (before.take j) ≤ octets)
    (time : ∀ e ∈ before, e.time ≤ t)
    (lastNotInput : ∀ i, i + 1 = before.length →
      (∀ x m, before[i]? ≠ some (.received x m)) ∧
      (∀ tc cc, before[i]? = some (.wire (.closed tc cc)) →
        cc ≠ .finished ∧ cc ≠ .timeWaitDone ∧ cc ≠ .timeout) ∧
      (∀ ti ie, before[i]? ≠ some (.icmp ti ie)) ∧
      (∀ te, before[i]? ≠ some (.timerExpired te)))
    {offer : Nat → List (Option Bool)} {handed cookie : Bool}
    (validBefore : EndpointTraceUntimed cfgOf secret net tolPpm cfg a before reopened offer handed cookie)
    (noPending : NoPendingEndpointObligations cfg a before reopened (cookie := cookie)) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      (before ++ [.report t (.abandoned octets)]) reopened offer handed cookie := by
  apply TcpLayerTopDataRfcReactTrace.endpointTraceUntimed_snoc_nonWireReact
    (Or.inr (Or.inr ⟨t, .abandoned octets, rfl⟩)) validBefore
  · exact time
  · intro i hi
    refine ⟨fun x m found _ => ((lastNotInput i hi).1 x m found).elim,
      fun tc cc found hcc => ?_⟩
    have complete := noPending
    obtain ⟨_, reportsComplete, _⟩ := complete
    have beforeEnd := reportsComplete i tc cc found hcc
    omega
  · intro i ti ie hi found
    exact ((lastNotInput i hi).2.2.1 ti ie found).elim
  · intro i te hi found
    exact ((lastNotInput i hi).2.2.2 te found).elim
  · intro i tp hi found r2 threshold reached unanswered
    have := noPending.2.2.2.2.2.2.1 i tp found r2 threshold reached unanswered
    omega
  · exact noPending.2.2.2.2.1
  · exact noPending.2.2.2.2.2.2.2.2.2.2.2.1
  · intro i tc hi found
    exact ((lastNotInput i hi).2.1 tc .timeout found).2.2.elim rfl
  · intro _ _ impossible; cases impossible
  · intro _ _ impossible; cases impossible
  · intro _ _ impossible; cases impossible
  · intro _ _ impossible; cases impossible
  · intro _ _ impossible; cases impossible
  · intro _ _ _ _ impossible; cases impossible
  · intro t' report actual
    obtain ⟨rfl, rfl⟩ := Entry.report.inj actual
    exact Or.inr ⟨j, t, c, inResp, atClose, cause, positive, covers⟩

/-- Appending entries that neither submit SEND data nor transmit segments
leaves `queued` unchanged. -/
theorem queued_append_nonSend (a : Agreed) (tr extra : List (Entry Msg))
    (noSend : ∀ e ∈ extra, (∀ t d u p, e ≠ .user t (.send d u p)) ∧ (∀ x m, e ≠ .sent x m)) :
    queued a (tr ++ extra) = queued a tr := by
  induction extra using List.reverseRecOn with
  | nil => simp
  | append_singleton rest e ih =>
    have ih' := ih (fun x hx => noSend x (List.mem_append_left _ hx))
    have he := noSend e (List.mem_append_right _ List.mem_cons_self)
    rw [← List.append_assoc]
    have hwritten : written (tr ++ rest ++ [e]) = written (tr ++ rest) := by
      unfold written sendStream
      rw [List.filterMap_append, List.flatten_append, List.length_append]
      cases e with
      | user t call =>
        cases call with
        | send d u p => exact (he.1 t d u p rfl).elim
        | _ => simp
      | _ => simp
    have hsent : sentNew a (tr ++ rest ++ [e]) = sentNew a (tr ++ rest) := by
      rw [TcpProtoSpec.SendStream.sentNew_snoc]
      cases e with
      | sent x m => exact (he.2 x m rfl).elim
      | _ => simp
    unfold queued at ih' ⊢
    rw [hwritten, hsent, ih']

/-! ## `EndNextStep` for the return to LISTEN -/

variable {M Bf Rn Rw Ow : Type}

/-- The return to LISTEN with the LISTEN row's cold mask `cm` and `changed`
flag as the row's step left them (`reset` refreshes the mask for an <RST>). -/
theorem endNextStep_listen_cm {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {now : U64} {at_ : Usize} {row : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore} (rs : conn.ReopenState)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ row)
    (hst : row.state = .SynReceived)
    (hop : row.opened = conn.Opened.Passive)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hact : x.d.action = .toListen)
    (hxt : x.t = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hinc1_ok : (endInc inc x m).Ok (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key 0 tcpEndpointConfig
      (hostStaleOffer (toHostLog l) cs (slotRecordId at_ row) inc)
      (hostHandedOff (toHostLog l) cs (slotRecordId at_ row) inc))
    (hinc1_pending : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries (endInc inc x m).log) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt))
    (hinc1_syns : TcpProtoSpec.crossingSyns (endInc inc x m).proto = false →
      ∀ s1 ∈ TcpProtoSpec.ourSyns (endInc inc x m).proto,
        ∀ s2 ∈ TcpProtoSpec.ourSyns (endInc inc x m).proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty)
    (hclk' : s'.clock.val = max (callTime now) s.clock.val)
    (howed : s'.owed = s.owed) (hstart : s'.owed_start = s.owed_start) (hlen : s'.owed_len = s.owed_len)
    (hkey : s'.key = s.key) (hturn : s'.turn = s.turn) (hrep : s'.reports_owed = s.reports_owed)
    (hadv : s'.advice_owed = s.advice_owed) (hdm : s'.deferred_mask = s.deferred_mask)
    (hda : s'.deferred_at = s.deferred_at)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hother : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (n' : U64) (hn : row.now.val ≤ n'.val) (hn' : n'.val ≤ s'.clock.val)
    (cm : U8) (ch : Bool) (hcm : (cm.val &&& conn.COLD_DEFERRED.val) = 0)
    (hcold : ColdMaskSound { listenRow { row with now := n' } rs with incarnation.cold_mask := cm, changed := ch })
    (hat : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some ({ listenRow { row with now := n' } rs with incarnation.cold_mask := cm, changed := ch })))
    (hrs : rs.from_tw = false)
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption)
    (hs'_ck : s'.cookies = s.cookies := by first | rfl | assumption)
    (hs'_am : s'.cookie_ack_mtu = s.cookie_ack_mtu := by first | rfl | assumption)
    (hs'_dev : s'.device_mtu = s.device_mtu := by first | rfl | assumption) :
    EndNextStep mem laws config key cookieKey deviceMtu s s' cs l now at_ row ({ listenRow { row with now := n' } rs with incarnation.cold_mask := cm, changed := ch }) init inc x m
      (listenNext inc x m) := by
  set nm := slotRecordId at_ row with hnm_def
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hnft : ¬ HasFourTuple ({ listenRow { row with now := n' } rs with incarnation.cold_mask := cm, changed := ch }).state := id
  have hproto := listenNext_proto hm hst hop x m
  have hnres : inc.start.isResumed = false := hm.syn_recv_not_resumed hst
  have hf := hm.syn_recv_listen_carried hst hop
  dsimp only at hf
  obtain ⟨hnreop, _, _, hprojlc, haw_l, hall, _⟩ := hf
  have hawait : awaitsAt nm (toHostLog (l ++ [endEv nm inc.pair x m])) =
      some ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩ := by
    rw [toHostLog_append]
    exact (TcpLayerTopHandshakeHostLog.awaitsAt_snoc_non_open nm (toHostLog l)
      ⟨some inc.pair, none, .entry (.received x m)⟩ rfl).trans haw_l
  obtain ⟨net, hnet, _, hetu1⟩ := id hinc1_ok
  have hloc : ∀ a, boundToAddr row.bound = some a → net.localAddress = a := by
    refine TcpLayerTopHandshakeSynRecvBoundLocal.bound_local hm hst hop net
      (entries (endInc inc x m).log) ?_ hetu1.open_ok
    show (entries inc.log).Sublist (entries (inc.carried ++ (inc.own ++ [.entry (.received x m)])))
    rw [← List.append_assoc, TcpLayerTopHandshakeSynRecvBoundLocal.entries_append]
    exact List.sublist_append_left _ _
  have hv0 : ValidTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key net 0 inc.agreed [] :=
    validTraceUntimed_nil _ _ _ _ _ hetu1.valid_trace
  have hrec := hR.1 nm hm.in_names
  rw [hcs_nm] at hrec
  have hnames : nm ∈ names (toHostLog (l ++ [endEv nm inc.pair x m])) := by
    rw [toHostLog_append, TcpLayerTopHandshakeHostLog.names_append]
    exact List.mem_append_left _ hm.in_names
  have hm0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ [endEv nm inc.pair x m]) nm
      (listenRow { row with now := n' } rs) (listenNext inc x m) :=
    listenRow_match (TcpLayerTopTimersTickRfc.rmi_now_bump hm hn) hst hop x m rs hnames hawait
      (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key net rfl hv0 hloc
  have hm' : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ [endEv nm inc.pair x m]) nm
      ({ listenRow { row with now := n' } rs with incarnation.cold_mask := cm, changed := ch }) (listenNext inc x m) :=
    rmi_cold_changed cm ch hm0
  have htn : (listenRow { row with now := n' } rs).timers.retransmit = seq.FAR ∧
      (listenRow { row with now := n' } rs).timers.persist = seq.FAR ∧
      (listenRow { row with now := n' } rs).timers.time_wait = seq.FAR ∧
      (listenRow { row with now := n' } rs).timers.ack = seq.FAR ∧
      (listenRow { row with now := n' } rs).timers.idle = seq.FAR := by
    simp only [listenRow]; rewrite [conn.Timers.NONE_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hwf := hRows.slot_wf at_ row hslot
  have hwfF := hwf.connected hft
  refine
    { slot := hslot, syn_recv := hst, cs_nm := hcs_nm, match0 := hm, act := hact, xt := hxt,
      fits := hfits, dispatch := hdispatch, inc1_ok := hinc1_ok,
      inc1_pending := hinc1_pending, inc1_syns_ws := hinc1_syns,
      d_own := rfl, d_pair := rfl, d_agreed := rfl, d_not_ended := listenNext_not_ended hm hst hop x m,
      follows := follows_listenNext _ x m hact,
      d_ok := incOk_listenNext (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key net hm hst hop hnet x m rfl hv0
        hloc,
      reopens := ?_, d_clean := ?_, d_syns_ws := ?_, to_end := fun _ => rfl,
      clk := hclk', owed := howed, owed_start := hstart, owed_len := hlen, key_eq := hkey,
      turn := hturn, reports_owed := hrep, advice_owed := hadv, deferred_mask := hdm,
      deferred_at := hda, count := hcnt, other := hother, at_row := hat,
      next_state := .inl rfl,
      not_closed := (fun h => by cases h), not_syn_sent := (fun h => by cases h),
      not_established := (fun h => by cases h),
      generation := rfl, reset := rfl, reports_kept := ⟨rfl, rfl, rfl⟩, negative_advice := rfl,
      cold := hcold,
      now_le := hn',
      deferred_bit := fun h => absurd hcm h,
      tw_live := fun h => absurd hcm h,
      rx_storage := rfl, rtt_config := rfl, from_tw := hrs,
      ends_eq := fun h => absurd h hnft,
      retrans_wf := hRows.retrans_limits_wf at_ row hslot,
      next_rtt_default := hRows.next_rtt_default at_ row hslot,
      iss_lt := hRows.iss_lt at_ row hslot,
      syn_una_iss := fun h => absurd h hnft, ts_offset := fun h => absurd h hnft,
      receive_shift := fun h => absurd h hnft,
      pre_sync := ⟨(fun h => by cases h),
        fun _ => ⟨rfl, rfl, rfl, hwfF.window_limit⟩, fun h => by cases h⟩,
      send_max_le_buf := fun h => absurd h hnft,
      slot_wf := slotWf_listen_cold cm ch rfl (listenRow_slotWf rs hst (slotWf_now_bump (slotWf_of_rowsInv hRows hslot) hn) hm0),
      rto_floor := fun h => absurd htn.1 h, persist_floor := fun h => absurd htn.2.1 h,
      persist_at_una := fun h => absurd htn.2.1 h,
      fin_ready := fun h => by simp [listenRow] at h,
      text_ready := .of_empty rfl,
      resend_ready := .of_listen rfl htn.1 (TcpLayerLetGo.answered_of_idle (by rw [(hm'.listen_sync rfl).2.2.1]; rfl)),
      start_clean := fun _ => by
        have hph : phase inc.agreed inc.proto = .synReceived := by
          rw [hm.phase_eq]; simp [rowPhase, hst]
        have hlog : (endInc inc x m).log = inc.log ++ [.entry (.received x m)] := by
          show inc.carried ++ (inc.own ++ [.entry (.received x m)]) =
            (inc.carried ++ inc.own) ++ [.entry (.received x m)]
          rw [List.append_assoc]
        have hne : phase inc.agreed (proj (entries (inc.log ++ [.entry (.received x m)]))) ≠ .start := by
          rw [Uniq.entries_append, Uniq.proj_append]
          exact phase_ne_start_of_synReceived _ _ _ hph
        show proj (entries (startPrefix inc.agreed (endInc inc x m).log)) = []
        rw [hlog, Uniq.startPrefix_snoc _ _ _ hne]
        have hlc := hprojlc
        unfold listenCarried at hlc
        dsimp only at hlc
        rw [Uniq.entries_append, Uniq.proj_append] at hlc
        exact (List.append_eq_nil_iff.mp hlc).1,
      time_wait_exact := (fun h => by cases h), time_wait_only := fun _ => ⟨htn.2.2.1, rfl⟩,
      user_timeout_valid := fun h => absurd rfl h, idle_positive := fun h => absurd htn.2.2.2.2 h,
      idle_exact := ⟨by simp [listenRow, conn.Timers.NONE_eq], fun _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩,
        fun _ => ⟨by simp [keepAliveDeadline, listenRow], by simp [userTimeoutDeadline, listenRow]⟩,
        KaOwedDue.of_no rfl⟩,
      wake_eq := by simp [listenRow, conn.Timers.NONE_eq],
      owed_ready := fun h => absurd (by rw [hproto]; rfl : owedReplies (listenNext inc x m).agreed
        (listenNext inc x m).proto = []) h,
      ack_armed := fun idx rx hidx => by rw [hproto] at hidx; simp at hidx,
      rto_armed := fun t0 h => by
        rw [hproto] at h
        simp [earliestOutstanding, sndState, withPrefix, withPrefixAux, SndState.init] at h,
      fin_progress := (fun h => by cases h),
      unsent_progress := fun h => absurd h hnft }
  · exact incReopens_end_next inc (endInc inc x m) (listenNext inc x m) init hrec.2.2.2.1 hnres rfl
      (fun h => by cases h) (fun _ _ h => absurd h hnreop)
  · intro y m0 hcar
    cases hcar.1
  · rw [hproto]; intro _; exact fun s1 hs1 => by simp [ourSyns, txs] at hs1

end TcpLayerTopHandshakeSynRecvEndNextListenSlot
