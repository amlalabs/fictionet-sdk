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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Host.ArriveProcessStepRel
import TcpLayer.Lemmas.Data.General.Proc.Host.HandoffIssued
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.HostBurst.InternalConnEvFlatMapEmpty
import TcpLayer.Lemmas.RowsInvPlus.Prepare.PersistRecords
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

/-! # The processed-row arrival step, carried

`TcpLayerTopDataGeneralProcHost.arrive_process_step_rel` names the witness
`cs'` of the grown log. With the new row's records against its record's new
last log as one more input next to `ProcRowOk` (`hrecords`, from the old row's
records against the old last log) and the new row's path retry against the new
last log (`hretry`, from the old row's), the step is a records step from the old
witness `cs`. `handoffIssued` is `arrive_process_step_rel`'s, closed by the
row's state when it is not SYN-RECEIVED.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopDataKept TcpLayerTopDataHostBurst TcpLayerTopDataRelOnTime
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopRowsInvPlus

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusProc

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type}

/-- **The processed-row arrival step, carried.** -/
theorem arrive_process_step_records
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
    (hok : TcpLayerTopDataGeneralProcRow.ProcRowOk mem laws (config.places (slotRecordId at_ row)) key cookieKey deviceMtu s'
      (l ++ procEv (slotRecordId at_ row) inc.pair x m :: rest) at_ row' inc')
    (hrecords : RowRecords deviceMtu (runsLaw laws) row inc →
      RowRecords deviceMtu (runsLaw laws) row' inc' ∧ OrphanDeadlineStep row row' inc inc')
    (hretry : TcpLayerPathRetry.RowRetry (runsLaw laws) row (init ++ [inc]) →
      TcpLayerPathRetry.RowRetry (runsLaw laws) row' (init ++ [inc']))
    (pawsKept : inc'.agreed.pawsEnabled = true)
    (agreedKept : (TcpProtoSpec.peerSyn inc.proto).isSome = true →
      TcpLayerTopAgreedSameBase.Same inc.agreed inc'.agreed inc.proto)
    (takesFirst : TcpProtoSpec.peerSyn inc.proto = none → TakesFirst inc'.agreed inc'.proto)
    (refused : x.d.action ≠ .process → row'.state ≠ .SynReceived → CountKept row row')
    (handoffIssued : row.state ≠ .SynReceived ∨
      (row.reopen.from_tw = true → (sndState inc.agreed inc.proto).iss ≠ none) := by proc_issued)
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption)
    (hs'_ck : s'.cookies = s.cookies := by first | rfl | assumption)
    (hs'_am : s'.cookie_ack_mtu = s.cookie_ack_mtu := by first | rfl | assumption)
    (hs'_dev : s'.device_mtu = s.device_mtu := by first | rfl | assumption) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let t := r.clock l now
    let es := procEv (slotRecordId at_ row) inc.pair x m :: rest
    TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ [.below b]) ∧
    r.At t es ∧
    OnTime r l es t t ∧
    RecordsStep mem laws config key cookieKey deviceMtu s cs s' (l ++ es) := by
  intro r t es
  obtain ⟨rel, at_t, on, rows, notBefore, due⟩ :=
    TcpLayerTopDataGeneralProcHost.arrive_process_step_rel_with (hs'_ck := hs'_ck) (hs'_am := hs'_am) (hs'_dev := hs'_dev)
      hrel hR hRows hNB hDue hslot hft hcs_nm hmatch0 hxt hb hrest hno_rep hurgent_events hcs'_nm
      hcs'_other hR' hcarried' hsyns' hack' hs'_clk hs'_owed hs'_start hs'_len hs'_key hs'_turn
      hs'_rep hs'_adv hs'_dm hs'_da hs'_cnt hs'_other hs'_at hgen hends hst'_cl hst'_lis hnow'
      hdef' hrep_row hurgent_row hadv_row step closing burst hok pawsKept agreedKept takesFirst
      (TcpLayerTopDataGeneralProcHost.handoffIssued_of_state hRows hslot hft hcs_nm hmatch0
        handoffIssued) refused
  refine ⟨rel, at_t, on, cs', hR', rows, notBefore, due, fun hold => ?_⟩
  have hid : slotRecordId at_ row' = slotRecordId at_ row := by
    unfold slotRecordId; rw [hgen]
  refine recordsInv_step hold hs'_cnt hs'_other hcs'_other hslot hs'_at (fun last => ?_)
    (fun _ => .of_open hst'_cl)
  rw [show slotRecordId at_ (TcpEffect.waitedRow row') = slotRecordId at_ row from hid, hcs'_nm]
  rw [hcs_nm] at last
  obtain ⟨records, deadline⟩ := hrecords last.snoc_last
  obtain ⟨_, appended, _⟩ := burst
  exact TcpLayerTopRowsInvPlusPrepare.lastRecords_waited
    (LastRecords.of_snoc last (fun _ => records) deadline hretry
      (expiry := fun _ => .of_not_silent (TcpLayerSynExpiry.not_silent_of_appended_receive appended)))
    (rows.syn_una_iss_sync at_ (TcpEffect.waitedRow row')
      (hslot.imp fun _ at_ => ⟨hs'_cnt.trans at_.1, at_.2.1, hs'_at⟩) (four_of_live hst'_cl hst'_lis)).1

#print axioms arrive_process_step_records

/-- `TcpLayerTopDataGeneralGo.arrive_process_step_rel_of_out` with its records step: the
processed-row host step from the row's `ProcOut`, the new row's records from the old
row's (`hrecords`) (`TcpLayerTopRowsInvPlusProc.arrive_process_step_records`). -/
theorem arrive_process_step_records_of_out
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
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
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hout : TcpLayerTopDataGeneralGo.ProcOut mem laws config key cookieKey deviceMtu s' cs l
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) at_ row row' init inc x m rest inc' urg)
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
    (hrecords : TcpLayerTopRowsInvPlus.RowRecords deviceMtu (runsLaw laws) row inc →
      TcpLayerTopRowsInvPlus.RowRecords deviceMtu (runsLaw laws) row' inc' ∧ OrphanDeadlineStep row row' inc inc')
    (hretry : TcpLayerPathRetry.RowRetry (runsLaw laws) row (init ++ [inc]) →
      TcpLayerPathRetry.RowRetry (runsLaw laws) row' (init ++ [inc']))
    (hss : row.state ≠ .SynSent ∨ (row'.state ≠ .TimeWait ∧ row'.state ≠ .SynSent) := by proc_ss)
    (handoffIssued : row.state ≠ .SynReceived ∨
      (row.reopen.from_tw = true → (sndState inc.agreed inc.proto).iss ≠ none) := by proc_issued)
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption)
    (hs'_ck : s'.cookies = s.cookies := by first | rfl | assumption)
    (hs'_am : s'.cookie_ack_mtu = s.cookie_ack_mtu := by first | rfl | assumption)
    (hs'_dev : s'.device_mtu = s.device_mtu := by first | rfl | assumption) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let t := r.clock l now
    let es := procEv (slotRecordId at_ row) inc.pair x m :: rest
    TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ [.below b]) ∧
      r.At t es ∧ OnTime r l es t t ∧
      TcpLayerTopRowsInvPlus.RecordsStep mem laws config key cookieKey deviceMtu s cs s' (l ++ es) := by
  refine TcpLayerTopRowsInvPlusProc.arrive_process_step_records (hs'_ck := hs'_ck) (hs'_am := hs'_am) (hs'_dev := hs'_dev) (cs' :=
      Function.update cs (slotRecordId at_ row) (init ++ [inc'])) (init := init) (urg := urg)
    (handoffIssued := handoffIssued)
    (pawsKept := TcpLayerTopDataGeneralGo.procOut_paws hRows hft hcs_nm hmatch0 hout hss)
    (agreedKept := fun seen => by
      rw [hout.agreed seen]; exact TcpLayerTopAgreedSameBase.same_refl _ _)
    (takesFirst := hout.takesFirst) (refused := fun other => absurd hout.taken other)
    (step := hout.timer) (burst := hout.burst)
    (closing := TcpLayerTopDataGeneralGo.procOut_twLive hrel hNB hslot hft hcs_nm hmatch0 hout
      (by
        have h2 := TcpLayerTopDataKept.latest_le_clock (cookieKey := cookieKey) (deviceMtu := deviceMtu) (receiveBytes := config.receive_bytes)
          (key := key) l now
        rw [← hrel.clock_inv.clock_eq] at h2
        exact h2) hss)
    hrel hR hRows hNB hDue hslot hft hcs_nm hmatch0 hout.time hb hout.rest_internal ?_
    hout.rest_urgent (by simp) (fun n hn => by simp [Function.update, hn]) hout.reads hout.carried
    hout.syns hout.acks hs'_clk hs'_owed hs'_start hs'_len hs'_key hs'_turn hs'_rep hs'_adv hs'_dm
    hs'_da hs'_cnt hs'_other hs'_at hout.gen hout.ends hout.not_closed hout.not_listen ?_
    hout.deferred hout.reports_none hout.reports_some hout.advice hout.ok hrecords hretry
  · intro hnone e he r hr
    obtain ⟨n, hn, -⟩ := hout.rest_reports e he r hr
    rw [hnone] at hn
    cases hn
  · have hclk_t : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now = max (callTime now) s.clock.val := by
      unfold tcpHostForm HostCalls.form; dsimp only [Rfc.clock]
      have hlat : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l = s.clock.val :=
        hrel.clock_inv.clock_eq.symm
      change max (callTime now) ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l) = max (callTime now) s.clock.val
      rw [hlat]
    rw [hs'_clk, ← hclk_t]; exact hout.now_eq

#print axioms arrive_process_step_records_of_out

end TcpLayerTopRowsInvPlusProc
