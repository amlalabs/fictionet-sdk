import TcpLayer.Lemmas.Data.General.Proc.Host.ArriveProcessStepRelWith

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopDataKept TcpLayerTopDataHostBurst TcpLayerTopDataRelOnTime
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopHandshakeHostLog (totalOwn current_append_left current_append_right incAt_append_left)
open TcpLayerTopRecoverable (subLog_length_last subLog_getElem_of_conn subLog_take_length_lt_of_conn
  handoffIsnFloor_append_cases handoffRead_eq_of_current_key)
open TcpLayerTopCloseReopen (phase_start_of_peerSyn_none_ourSyns_nil peerSyn_none_of_phase_start
  mem_entries_of_entry)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace TcpLayerTopDataGeneralProcHost

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerArrive (ok_inj)

variable {M Bf Rn Rw Ow : Type}


theorem arrive_process_step_rel
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore} {rest : List (CallsEv Msg)} {urg : Option Nat}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hft : HasFourTuple row.state)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hxt : x.t = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hrest : ∀ e ∈ rest, IsInternalConnEv (slotRecordId at_ row) x.t e)
    (hno_rep : urg = none → ∀ e ∈ rest, ∀ r, e ≠ .queueReport (slotRecordId at_ row) x.t r)
    (hurgent_events : ∀ n, urg = some n →
      (rest.filter fun e => match e with | .queueReport .. => true | _ => false) =
        [.queueReport (slotRecordId at_ row) x.t (.urgent n)])
    -- The record's logs after the events:
    (hcs'_nm : cs' (slotRecordId at_ row) = init ++ [inc'])
    (hcs'_other : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n)
    (hR' : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ procEv (slotRecordId at_ row) inc.pair x m :: rest)) cs' (tcpCookieTags cookieKey))
    (hcarried' : inc'.carried = inc.carried)
    (hsyns' : TcpProtoSpec.crossingSyns inc'.proto = false →
      ∀ s1 ∈ TcpProtoSpec.ourSyns inc'.proto, ∀ s2 ∈ TcpProtoSpec.ourSyns inc'.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty)
    (hack' : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) →
      AckDeadlinesOkCalls (l ++ procEv (slotRecordId at_ row) inc.pair x m :: rest)
          (slotRecordId at_ row) inc'.agreed inc'.proto ∧
        ∀ idx r, inc'.proto[idx]? = some (.received r) →
          needsAck inc'.agreed (inc'.proto.take idx) r = true →
          r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now →
          (∃ k tx, idx < k ∧ k < inc'.proto.length ∧ inc'.proto[k]? = some (.sent tx) ∧
            tx.t < r.t + ackDelayMs ∧ acksRx inc'.agreed (inc'.proto.take idx) r tx = true) ∨
          AckDeferredBelow (l ++ procEv (slotRecordId at_ row) inc.pair x m :: rest)
            (slotRecordId at_ row) r)
    -- Host-state update on `s'`:
    (hs'_clk : s'.clock.val = max (callTime now) s.clock.val)
    (hs'_owed : s'.owed = s.owed)
    (hs'_start : s'.owed_start = s.owed_start)
    (hs'_len : s'.owed_len = s.owed_len)
    (hs'_key : s'.key = s.key)
    (hs'_turn : s'.turn = s.turn)
    (hs'_rep : s'.reports_owed = (s.reports_owed || row.reports.pending || row'.reports.pending))
    (hs'_adv : s'.advice_owed = s.advice_owed)
    (hs'_dm : s'.deferred_mask = s.deferred_mask)
    (hs'_da : s'.deferred_at = s.deferred_at)
    (hs'_cnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hs'_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ =
      ok (some (TcpEffect.waitedRow row')))
    -- The row after the arrival:
    (hgen : row'.generation = row.generation)
    (hends : row'.ends = row.ends)
    (hst'_cl : row'.state ≠ .Closed)
    (hst'_lis : row'.state ≠ .Listen)
    (hnow' : row'.now.val = s'.clock.val)
    (hdef' : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (hrep_row : urg = none → row'.reports.pending = row.reports.pending ∧
      rowPendingReports row' = rowPendingReports row)
    (hurgent_row : ∀ n, urg = some n → TcpLayerTopDataGeneralGo.UrgentSet row.reports row'.reports n)
    (hadv_row : row'.retrans.negative_advice_owed = row.retrans.negative_advice_owed)
    (step : TcpEffect.TimerStep row' { row with now := row'.now })
    (closing : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 → TwLive s.deferred_at row')
    (burst : ∃ es, entries inc'.log = entries inc.log ++ .received x m :: es ∧
      ∀ e ∈ es, TcpLayerTopDataGeneralGoAckObs.ReactEntry e)
    (hok : ProcRowOk mem laws (config.places (slotRecordId at_ row)) key cookieKey deviceMtu s'
      (l ++ procEv (slotRecordId at_ row) inc.pair x m :: rest) at_ row' inc')
    (pawsKept : inc'.agreed.pawsEnabled = true)
    (agreedKept : (TcpProtoSpec.peerSyn inc.proto).isSome = true →
      TcpLayerTopAgreedSameBase.Same inc.agreed inc'.agreed inc.proto)
    (takesFirst : TcpProtoSpec.peerSyn inc.proto = none → TakesFirst inc'.agreed inc'.proto)
    (handoffIssued : row.reopen.from_tw = true → (sndState inc.agreed inc.proto).iss ≠ none)
    (refused : x.d.action ≠ .process → row'.state ≠ .SynReceived → CountKept row row')
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption)
    (hs'_ck : s'.cookies = s.cookies := by first | rfl | assumption)
    (hs'_am : s'.cookie_ack_mtu = s.cookie_ack_mtu := by first | rfl | assumption)
    (hs'_dev : s'.device_mtu = s.device_mtu := by first | rfl | assumption) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let t := r.clock l now
    let es := procEv (slotRecordId at_ row) inc.pair x m :: rest
    TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ [.below b]) ∧
    r.At t es ∧
    OnTime r l es t t := by
  intro r t es
  obtain ⟨hrel', hat, hot, -⟩ := arrive_process_step_rel_with (hs'_ck := hs'_ck) (hs'_am := hs'_am) (hs'_dev := hs'_dev)
    hrel hR hRows hNB hDue hslot hft hcs_nm hmatch0 hxt hb hrest hno_rep hurgent_events hcs'_nm
    hcs'_other hR' hcarried' hsyns' hack' hs'_clk hs'_owed hs'_start hs'_len hs'_key hs'_turn
    hs'_rep hs'_adv hs'_dm hs'_da hs'_cnt hs'_other hs'_at hgen hends hst'_cl hst'_lis hnow' hdef'
    hrep_row hurgent_row hadv_row step closing burst hok pawsKept agreedKept takesFirst handoffIssued refused
  exact ⟨hrel', hat, hot⟩

#print axioms arrive_process_step_rel_with
#print axioms arrive_process_step_rel

end TcpLayerTopDataGeneralProcHost
