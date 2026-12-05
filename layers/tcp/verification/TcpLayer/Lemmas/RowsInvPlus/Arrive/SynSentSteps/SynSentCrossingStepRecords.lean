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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.HostBurst.InternalConnEvFlatMapEmpty
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Handshake.Conn.Rst.Host
import TcpLayer.Lemmas.Handshake.Conn.Rst.Log
import TcpLayer.Lemmas.Handshake.Conn.Rst.Step.AckDeadlinesSnocRst
import TcpLayer.Lemmas.Handshake.Conn.Rst.Step.ConnRstStepRel
import TcpLayer.Lemmas.Handshake.RowSpecs.CallSetRefused
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Rfc.ValidTraceUntimedSnocReplyRst
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Trace.ConnRstAfter
import TcpLayer.Lemmas.Handshake.SynSent.Agreed
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Row
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Step
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Row
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Spec.ReducedThisWindowSnocNp
import TcpLayer.Lemmas.Handshake.SynSent.Due.SynSentSentControlOnly
import TcpLayer.Lemmas.Handshake.SynSent.DuePlus.RowsInvPlusOfRowsEquiv
import TcpLayer.Lemmas.Handshake.SynSent.Recv
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.Sack.Merge.SackIsLostOfHistory
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynSentSteps.RecordsInvSynSentConnRst
import TcpLayer.Lemmas.RowsInvPlus.Proc
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.Send.Rfc
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseArriveUntaken (toAddr dg_addresses_ok dg_datagram_ok
  accepted_syn_transport_unicast below_transport_eq decode_ok_hdr_facts decode_received_ok_hdr_facts
  seg_of_spec SameRows find_for_loop_congr_ok find_for_congr_ok NetMatches find_for_conn_ends
  be32_hdr_ports_flags take_with_ce_phase3_to_general_received take_with_ce_no_match_eq)
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusArrive TcpLayerTopRowsInvPlusSteps
open TcpLayerTopRowsInvPlusProc TcpLayerTopDataPhaseSelectPlus
open TcpLayerTopRowRecovery TcpLayerTopRowReads TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerTopHandshakeSynSentDue
open TcpLayerTopHandshakeSynSentDuePlus
open TcpLayerTopHandshakeSynSentCrossingArrive TcpLayerTopHandshakeSynSentCrossingStep
open TcpLayerTopHandshakeSynSentDropStep
open TcpLayerTopHandshakeSynSentDropRow TcpLayerTopHandshakeSynSentConnRstRow
open TcpLayerTopHandshakeConnRstStep
open TcpLayerTopHandshakeSynRecvRstObs (QuietRst quietRst_replyRst quietRst_rstTx rstHeld rstHeld_ok)
open TcpLayerTopHandshakeSynRecvRstRfc (replyRstTx rstTx)
open TcpLayerTopHandshakeSynRecvArmRstItem (tx_tos_rst_spec)
open TcpLayerTopDataGeneralRx (rxRcvNxt rxRcvWnd)
open TcpLayerStepClock (effNow stepped stepped_clock step_clock_eq)
open TcpLayerTopTimersTickRelOut (TickFrame)
open TcpLayerAcceptable (lift_seq_spec ok_of_spec lifted)
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpTopRel_of_rowsEquiv)
open TcpLayerTopDataGeneralDefs (TcpObsEq)
open TcpLayerArrive (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusArriveSynSent

section
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Transfer `TcpTopInvPlus` across `TcpRowsEquiv`. -/
theorem tcpTopInvPlus_of_rowsEquiv {s0 s : Tcp M Bf Rn Rw Ow}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    (heq : TcpRowsEquiv mem s0 s) (H : TcpTopInvPlus mem laws config key s l h) :
    TcpTopInvPlus mem laws config key s0 l h := by
  obtain ⟨cs, reads, rowsPlus, nb, due⟩ := H.witness
  have rel0 := tcpTopRel_of_rowsEquiv heq H.toRel
  exact ⟨rel0.kept, rel0.clock_inv, rel0.host_queue,
    ⟨cs, reads, rowsInvPlus_of_rowsEquiv heq rowsPlus,
      notBeforeInv_of_rowsEquiv heq nb, dueInv_of_rowsEquiv heq due⟩,
    rel0.no_wire_close, rel0.no_rtt_cleared, rel0.open_first⟩

/-- `SYN-SENT` reset-reply step (`connRst_step_rel_rstTx`) upgraded with `RecordsStep`
via `recordsInv_synSent_connRst`. -/
theorem connRst_step_records_rstTx
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row : conn.Conn Bf Rn} {ow : Bool}
    {init : List (Inc Msg)} {inc : Inc Msg} {net : Network}
    {x : Rx} {m : RecvMore} {stamp : Option UInt32} {hold : UInt32 → Bool} {more : SendMore}
    {item : Owed}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hst : row.state = .SynSent)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (openTcb : phase inc.agreed inc.proto ≠ .start ∨
      listens inc.log = false ∧ activeOpen inc.log = true)
    (hnet : network inc.pair = some net)
    (hact : x.d.action = .replyRst)
    (htsStart : phase inc.agreed inc.proto = .start → x.seg.isInitialSyn = true →
      x.d.timestampOffer = tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened)
    (hstamp : x.seg.header.flags.ack = false → ∀ e, stamp = some e → e ∈ x.seg.tsValues.map (·.1))
    (hnc : crossingSynAck inc.proto x = false)
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key)
      tcpEndpointConfig inc.agreed (entries inc.log) x)
    (hrecv : RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x)
    (hhold : ∀ y, hold y = true → ∃ q, receiveState inc.agreed (inc.proto ++ [.received x]) = some q ∧
      y ∈ q.queued ∧ q.fin ≠ some y)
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
      (rstTx net x.seg ((tcpHostForm config.receive_bytes key).clock l now) stamp hold) more))
    (hs'_key : s'.key = s.key) (hs'_turn : s'.turn = s.turn)
    (hs'_rep : s'.reports_owed = s.reports_owed) (hs'_adv : s'.advice_owed = s.advice_owed)
    (hs'_dm : s'.deferred_mask = s.deferred_mask) (hs'_da : s'.deferred_at = s.deferred_at)
    (hs'_cnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (n' : U64) (hn : row.now.val ≤ n'.val) (hn' : n'.val ≤ s'.clock.val)
    (hs'_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ =
      ok (some { row with now := n', owes := ow }))
    (how : row.owes = true → ow = true)
    (hmatch' : RowMatchesInc (bufLaw laws) (runsLaw laws)
      (l ++ [.connRstOwe ((tcpHostForm config.receive_bytes key).clock l now) (slotRecordId at_ row)
        inc.pair x m (rstTx net x.seg ((tcpHostForm config.receive_bytes key).clock l now) stamp hold)
        more])
      (slotRecordId at_ row) { row with now := n' }
      (rstInc inc x m (rstTx net x.seg ((tcpHostForm config.receive_bytes key).clock l now)
        stamp hold) more))
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let tx := rstTx net x.seg t stamp hold
    let ev : CallsEv Msg := .connRstOwe t (slotRecordId at_ row) inc.pair x m tx more
    TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ [.below b]) ∧
    r.At t [ev] ∧
    OnTime r l [ev] t t ∧
    RecordsStep mem laws config key s cs s' (l ++ [ev]) := by
  intro r t tx ev
  have hpeer := peerSyn_none_of_synSent hst hmatch0
  have tsOff := TcpLayerTopHandshakeSynSentRecv.tsOkNow_false_of_peerSyn_none inc.agreed hpeer
  obtain ⟨hrel', hat', hot'⟩ := connRst_step_rel_rstTx_of_tcb (s' := s') (ow := ow) (tsval := 0)
    hrel hR hRows hNB hDue hslot (Or.inl hst) hcs_nm hmatch0 openTcb hnet hact htsStart hstamp
    (fun _ => Or.inr ⟨rfl, tsOff⟩) (fun _ nonzero => (nonzero rfl).elim) hnc hxt hb hfits
    hretRoute hdispatch hchallenge hrecv hhold hmore_loc hipf hs'_clk hs'_start hs'_cap hs'_len
    hs'_lt hs'_old hs'_new hitem hs'_key hs'_turn hs'_rep hs'_adv hs'_dm hs'_da hs'_cnt hs'_other
    n' hn hn' hs'_at how hmatch'
  refine ⟨hrel', hat', hot', ?_⟩
  set nm := slotRecordId at_ row
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hlive : row.state ≠ .Closed := by rw [hst]; exact conn.State.noConfusion
  have hne : x.d.action ≠ .process := by rw [hact]; decide
  have ht_val : t = max (callTime now) s.clock.val := by
    show (tcpHostForm config.receive_bytes key).clock l now = max (callTime now) s.clock.val
    unfold tcpHostForm HostCalls.form; dsimp only [Rfc.clock]
    have hlat : (tcpHostForm config.receive_bytes key).latest l = s.clock.val :=
      hrel.clock_inv.clock_eq.symm
    change max (callTime now) ((tcpHostForm config.receive_bytes key).latest l) = max (callTime now) s.clock.val
    rw [hlat]
  have hnow_le_t : s.clock.val ≤ t := by rw [ht_val]; omega
  have hinc_mem : inc ∈ cs nm := by rw [hcs_nm]; simp
  have hss_sync := hmatch0.state_sync hft
  have hntw : timeWait inc.agreed inc.proto = false := by rw [hss_sync.1, hst]
  have hnla : lastAck inc.agreed inc.proto = false := by rw [hss_sync.2.2.1, hst]
  have hflt : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤ 2147483648 := by
    intro hiss_some
    have hwf0 := (hRows.slot_wf at_ row hslot).connected hft
    have := hwf0.iss_le_una
    have := hwf0.una_le_next
    have := hwf0.next_le_max
    have hiss_le : row.send.iss.val ≤ row.send.una.val := hwf0.iss_le_una
    have huna_le : row.send.una.val ≤ row.send.max.val := Nat.le_trans hwf0.una_le_next hwf0.next_le_max
    have hmax_le : row.send.max.val - row.send.una.val ≤ 1073741826 := (span_of_room hwf0.send_room)
    by_cases hlt : row.send.iss.val < row.send.max.val
    · have hs := hmatch0.snd_sync hft hlt
      rw [hs.2.1, hs.2.2.1, UInt32.toNat_sub]
      simp only [TcpLayerArrive.ofNat32, Nat.reducePow]; omega
    · have heq_im : row.send.max.val = row.send.iss.val := by omega
      have hnone := TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto
        (hmatch0.unsent_syn_no_syns hft heq_im).1
      rw [hnone] at hiss_some; cases hiss_some
  have htime_L : ∀ e ∈ toHostLog l, ∀ te, e.time = some te → te ≤ t :=
    fun e he te hte => Nat.le_trans (hrel.clock_inv.host_time_le e he te hte) hnow_le_t
  obtain ⟨hR'0, -, -, hproto2⟩ := TcpLayerTopHandshakeConnRstLog.connRst_hostReads_rstTx_of_tcb
    (tsval := 0) (stamp := stamp) (hold := hold) (more := more)
    hR hmatch0.in_names hcs_nm hnet htime_L hxt hmatch0.not_ended hmatch0.not_awaiting_rst
    hmatch0.not_pending_abort hnla hntw hmatch0.no_abort_call hmatch0.no_pending_obl openTcb hflt
    hmatch0.path_room
    (by cases net <;> simp [Network.version, LocalConfig.pathVersion, tcpLocalConfigOf, fixedHeaderLen]) rfl
    hchallenge hrecv hact htsStart hstamp (fun _ => Or.inr ⟨rfl, tsOff⟩)
    (fun _ nonzero => (nonzero rfl).elim) hnc hfits hretRoute hdispatch hhold hmore_loc hipf
  set inc2 := rstInc inc x m tx more
  have hproto2' : inc2.proto = (inc.proto ++ [.received x]) ++ [.sent tx] := hproto2
  let cs' : Nat → List (Inc Msg) := fun n => if n = nm then init ++ [inc2] else cs n
  have hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs' := by
    rw [toHostLog_append, TcpLayerTopHandshakeConnRstHost.toHostLog_connRst]
    exact hR'0
  have hquiet_tx := quietRst_rstTx net x.seg t stamp hold
  obtain ⟨howed2, -, -, -, hsnd2⟩ := TcpLayerTopHandshakeSynRecvRstTrace.connRst_after_rstTx net
    inc.agreed inc.proto x t stamp hold _ rfl hmatch0.no_owed_rst hact hmatch0.not_ended
  have hsnd1 := TcpLayerTopHandshakeSynSentDropSpec.sndState_snoc_np hne inc.agreed inc.proto
  have hsyns : crossingSyns inc2.proto = false →
      (∀ s1 ∈ ourSyns inc2.proto, ∀ s2 ∈ ourSyns inc2.proto, s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
      (∀ s1 ∈ peerSyns inc2.proto, ∀ s2 ∈ peerSyns inc2.proto, s1.wsValues.isEmpty = s2.wsValues.isEmpty) := by
    rw [hproto2', TcpLayerTopHandshakeSynRecvRstObs.crossingSyns_snoc_quiet _ _ hquiet_tx,
      TcpLayerTopHandshakeSynRecvRstObs.ourSyns_snoc_quiet _ _ hquiet_tx,
      TcpLayerTopTimersSendRfc.peerSyns_snoc_sent,
      TcpLayerTopDataArriveRfcCore.crossingSyns_snoc_nonProcess _ _ hne,
      TcpLayerTopDataRfcRx.ourSyns_snoc_received,
      TcpLayerTopDataArriveRfcCore.peerSyns_snoc_nonProcess _ _ hne hnc]
    exact hRows.all_syns_ws nm hmatch0.in_names inc hinc_mem
  have hmatch'' := TcpLayerTopFrameHost.rowMatchesInc_owes ow hmatch'
  have Hstep : TcpLayerTopFrameHost.SlotStep mem laws s s' cs cs' l [ev] x.t at_ row
      { row with now := n', owes := ow } init inc inc2 :=
    { slot := hslot, at_row := hs'_at, count := hs'_cnt, other := hs'_other,
      generation_eq := rfl, cs_nm := hcs_nm, cs'_nm := ite_eq_left rfl,
      cs'_other := fun n hn => ite_eq_right hn,
      start_eq := rfl, pair_eq := rfl, carried_eq := rfl, agreed_eq := rfl,
      match0 := hmatch0, quiet := TcpLayerTopHandshakeConnRstHost.quietOf_connRst hxt.symm,
      clk_le := by rw [hs'_clk]; exact Nat.le_max_right _ _,
      reports_owed := fun h0 => by rw [hs'_rep]; exact h0 }
  have hRows' := TcpLayerTopFrameHostRows.rowsInv_after Hstep hR hRows hR' hrel'.clock_inv
    (TcpLayerTopFrameHostRows.changedRows_now_owes Hstep hRows hlive hn hmatch'' hsyns)
    (TcpLayerTopFrameHost.changedPairs_of_same Hstep hRows rfl rfl rfl)
  have hNB' := TcpLayerTopFrameHostDue.notBefore_after Hstep hRows hNB
    (TcpLayerTopFrameHostDue.changedNotBefore_now Hstep hNB hn
      (fun htw => by rw [hst] at htw; cases htw))
  have hDue' := TcpLayerTopFrameHostDue.due_after Hstep hRows hDue
    (TcpLayerTopFrameHostDue.changedDue_now_owes Hstep hDue how
      (by rw [hproto2']; exact howed2) (by rw [hproto2']; exact hsnd2.trans hsnd1)
      (TcpLayerTopFrameHostDue.noNewAck_snoc_unprocessed (x := x) (tx := tx) rfl
        (by rw [hproto2']; simp) hne))
  have hent2 : entries inc2.log = (entries inc.log ++ [.received x m]) ++ [.sent tx more] := by
    show entries (TcpLayerTopRecoverable.extendLast
      { inc with own := inc.own ++ [.entry (.received x m)] } (.entry (.sent tx more))).log = _
    rw [TcpLayerTopCloseHelpers.entries_extendLast_entry]
    show entries (inc.carried ++ (inc.own ++ [.entry (.received x m)])) ++ [.sent tx more] = _
    rw [← List.append_assoc, TcpLayerTopDataRfc.entries_snoc_entry]
    rfl
  refine ⟨cs', hR', hRows', hNB', hDue', fun holdRec => ?_⟩
  exact recordsInv_synSent_connRst n' ow holdRec hRows hs'_cnt hs'_other hslot hst hpeer hs'_at
    hcs_nm (ite_eq_left rfl) (fun n hn _ => ite_eq_right hn) hn hact hquiet_tx howed2 rfl hent2

/-- The crossing `<SYN>` on a `SYN-SENT` row, its SYN sent or not, keeps the learned path and
the SACK scoreboard (`heard` and `agree` write neither), and the agreement takes the send
MSS `send_mss_for` computed, which fits the kept path with the agreed option octets
(RFC 9293 section 3.7.1; RFC 7323 section 3.2: the TSopt is agreed only if both SYNs
carried it). -/
theorem crossing_path_sack {row after : conn.Conn Bf Rn} {inc : Inc Msg} {a' : Agreed} {x : Rx}
    {m : RecvMore} {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {bytes : Slice U8} {v nativeClock : U64}
    (state : row.state = .SynSent)
    (stampsEq : sg.stamps = (decoded.options.timestamps.map fun ts => (ts.value, ts.echo)))
    (noAck : ((sg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((sg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((sg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := nativeClock, owes := true }
      decoded.options.mss (core.option.Option.is_some sg.stamps) = ok v)
    (positive : v ≠ 0#u64) (shiftBound : row.agreed.receive_shift.val ≤ 14)
    (arrival : arrive.Conn.arrive_syn_sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := nativeClock }
      decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted sg bytes
      row.agreed.receive_shift = ok (.None, after))
    (path : RowPathCong row inc) (sack : RowSackCong (runsLaw laws) row inc)
    (noProc : TcpLayerTopHandshakeSynSentAgreedBase.NoProc inc.proto)
    (unaIss : row.send.una = row.send.iss)
    (readsAfter : RowReads after (crossingInc inc a' x m)) :
    RowPathCong after (crossingInc inc a' x m) ∧
      RowSackCong (runsLaw laws) after (crossingInc inc a' x m) := by
  have fourTuple : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨after', arrival', stateAfter, _, endsAfter, _, _, _, _, _, _, issAfter, unaAfter, _, _,
      nextAfter, _⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_facts
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := nativeClock } decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted sg bytes row.agreed.receive_shift v noAck noRst synSet room
      positive shiftBound
  rw [arrival] at arrival'
  obtain rfl := (Prod.mk.inj (ok_inj arrival')).2
  obtain ⟨c1, c2, _, _, _, _, _, _, _, _, _, hheard, hagree, _, arrival''⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := nativeClock } decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted sg bytes row.agreed.receive_shift v noAck noRst synSet room
      positive shiftBound
  rw [arrival] at arrival''
  have afterShape := (Prod.mk.inj (ok_inj arrival'')).2
  have agreedAfter : after.agreed =
      (if TcpLayerTopHandshakeSynSentCrossingRow.CrossingEcnSetup c2 sg.flags then
        { c2.incarnation.agreed with ecn := .On } else c2.incarnation.agreed) := by rw [afterShape]
  have stampsAfter : after.agreed.stamps = c2.agreed.stamps := by rw [agreedAfter]; split <;> rfl
  have tsParts := (TcpLayerTier1.agree_parts _ _ _ _ _ _ _ _ _ _ _ hagree).2
  have heardParts : c1.send_cold = row.send_cold ∧ c1.sacked = row.sacked ∧ c1.reopen = row.reopen ∧
      TcpLayerUser.connSynTimestampOffer c1 = TcpLayerUser.connSynTimestampOffer row ∧
      c1.ends.network = row.ends.network ∧ c1.settings = row.settings := by
    obtain ⟨d, hd, hoff, hon⟩ := TcpLayerTopCloseArriveSyncSpec.heard_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { ({ row with now := nativeClock } : conn.Conn Bf Rn) with owes := true } nativeClock
    rw [hheard] at hd; obtain rfl := ok_inj hd
    cases hid : row.incarnation.idle
    · rw [hoff hid]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨tm, heq, -⟩ := hon hid; rw [heq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have agreeKeep : c2.send_cold = c1.send_cold ∧ c2.sacked = c1.sacked ∧ c2.reopen = c1.reopen ∧
      c2.congestion.mss = v := by
    have hsmss0 := (TcpLayerTier1.agree_parts _ _ _ _ _ _ _ _ _ _ _ hagree).1
    have hsmss_eq : c2.incarnation.agreed.send_mss = v := by
      have hcongr : ∀ (c0 : conn.Conn Bf Rn),
          c0.incarnation.send_cold = row.incarnation.send_cold →
          c0.incarnation.ends.network = row.incarnation.ends.network →
          c0.settings = row.settings →
          arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst c0 decoded.options.mss sg.stamps.isSome =
          arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst
            { row with now := nativeClock, owes := true }
            decoded.options.mss (core.option.Option.is_some sg.stamps) := by
        intro c0 hsc hnet0 hset0
        unfold arrive.Conn.send_mss_for arrive.Conn.receive_mss conn.Conn.syn_timestamp_offer
        dsimp only
        rw [hsc, hnet0, hset0]
        cases sg.stamps <;> rfl
      exact ok_inj (((hcongr _ heardParts.1 heardParts.2.2.2.2.1 heardParts.2.2.2.2.2).symm.trans
        hsmss0).symm.trans room)
    have hagree' := hagree
    unfold arrive.Conn.agree at hagree'
    obtain ⟨ours, -, hagree'⟩ := TcpLayerArrive.bind_ok_inv hagree'
    obtain ⟨⟨i, i1, s0⟩, -, hagree'⟩ := TcpLayerArrive.bind_ok_inv hagree'
    simp only [uncurry_apply_pair] at hagree'
    obtain ⟨b0, -, hagree'⟩ := TcpLayerArrive.bind_ok_inv hagree'
    obtain ⟨⟨i2, s1, kr, rc, stamps1⟩, -, hagree'⟩ := TcpLayerArrive.bind_ok_inv hagree'
    simp only [uncurry_apply_pair] at hagree'
    obtain ⟨b1, -, hagree'⟩ := TcpLayerArrive.bind_ok_inv hagree'
    obtain ⟨s2, -, hagree'⟩ := TcpLayerArrive.bind_ok_inv hagree'
    obtain ⟨i3, -, hagree'⟩ := TcpLayerArrive.bind_ok_inv hagree'
    obtain ⟨b3, -, hagree'⟩ := TcpLayerArrive.bind_ok_inv hagree'
    obtain ⟨repair, -, hagree'⟩ := TcpLayerArrive.bind_ok_inv hagree'
    obtain ⟨⟨s3, b4⟩, -, hagree'⟩ := TcpLayerArrive.bind_ok_inv hagree'
    simp only [uncurry_apply_pair] at hagree'
    obtain ⟨b5, -, hagree'⟩ := TcpLayerArrive.bind_ok_inv hagree'
    obtain ⟨cgn, hcgn, hagree'⟩ := TcpLayerArrive.bind_ok_inv hagree'
    obtain ⟨cg1, hcg1, hagree'⟩ := TcpLayerArrive.bind_ok_inv hagree'
    obtain ⟨mask, hmask⟩ := TcpLayerTier1.refresh_cold_mask_eq
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst _
    rw [hmask] at hagree'
    obtain rfl := ok_inj hagree'
    have hcgn_mss : cgn.mss = i3 := by
      unfold congestion.Congestion.opened at hcgn
      obtain ⟨out, hout, hcgn⟩ := TcpLayerArrive.bind_ok_inv hcgn
      unfold congestion.Congestion.new at hout
      obtain ⟨_, -, hout⟩ := TcpLayerArrive.bind_ok_inv hout
      obtain ⟨_, -, hout⟩ := TcpLayerArrive.bind_ok_inv hout
      rw [← ok_inj hcgn, ← ok_inj hout]
    refine ⟨rfl, rfl, rfl, ?_⟩
    have hcg1_mss : cg1.mss = i3 := by
      split at hcg1 <;> rw [← ok_inj hcg1] <;> exact hcgn_mss
    exact hcg1_mss.trans hsmss_eq
  rw [stampsEq] at tsParts
  have hpath_after : after.send_cold.path_mss = row.send_cold.path_mss := by
    rw [afterShape]; exact congrArg (·.path_mss) (agreeKeep.1.trans heardParts.1)
  have hcmss_after : after.congestion.mss = v := by
    rw [afterShape]; exact agreeKeep.2.2.2
  have hsacked_after : after.sacked = row.sacked := by
    rw [afterShape]; exact agreeKeep.2.1.trans heardParts.2.1
  refine ⟨?_, ?_⟩
  · refine path.of_mss (fun _ _ => ⟨fourTuple, by rw [state]; exact conn.State.noConfusion⟩)
      (congrArg (·.network) endsAfter) hpath_after ?_ (fun cfg => by
        rw [crossingInc_proto]; exact pathLimit_append_quiet cfg inc.proto [.received x]
          (fun e he _ _ => by rw [List.mem_singleton] at he; subst he; exact ⟨nofun, nofun⟩))
    intro _ _ _
    have hle_p : v.val + (if core.option.Option.is_some sg.stamps &&
        TcpLayerUser.connSynTimestampOffer { row with now := nativeClock, owes := true } then 12 else 0) ≤
        row.send_cold.path_mss.val := send_mss_for_le_path_sub room positive
    rw [hpath_after, hcmss_after]
    have hopt_le : rowOptions after ≤ (if core.option.Option.is_some sg.stamps &&
        TcpLayerUser.connSynTimestampOffer { row with now := nativeClock, owes := true } then 12 else 0) := by
      unfold rowOptions
      rw [stampsAfter]
      cases hstA : c2.agreed.stamps
      · simp
      · have hts_on : (core.option.Option.is_some sg.stamps &&
            TcpLayerUser.connSynTimestampOffer { row with now := nativeClock, owes := true }) = true := by
          by_cases hoff : TcpLayerUser.connSynTimestampOffer row = true
          · cases hsg : decoded.options.timestamps with
            | none =>
              have := (tsParts.2 (heardParts.2.2.2.1.trans hoff)).1 (by rw [hsg]; rfl)
              rw [this] at hstA; cases hstA
            | some ts0 =>
              have : core.option.Option.is_some sg.stamps = true := by rw [stampsEq, hsg]; rfl
              change (core.option.Option.is_some sg.stamps && TcpLayerUser.connSynTimestampOffer row) = true
              rw [this, hoff]; rfl
          · have := (tsParts.1 (heardParts.2.2.2.1.trans (Bool.eq_false_iff.mpr hoff))).1
            rw [this] at hstA; cases hstA
        rw [hts_on]; decide
    omega
  · -- no SYN of the peer processed yet: SACK is not agreed before the crossing SYN, so
    -- neither history holds a block
    have hps : peerSyn inc.proto = none :=
      List.find?_eq_none.mpr (fun r hr hp => by
        simp only [Bool.and_eq_true, beq_iff_eq] at hp
        exact noProc r hr hp.2)
    have hsa : sackAgreed inc.proto = false := by
      unfold sackAgreed
      rw [hps]
      simp
    have hnil : ∀ a, sackedBlocksSinceRto a (entries inc.log) = [] := fun a =>
      TcpLayerTopRowSackMerge.sackedBlocks_nil_of_not_agreed a _ hsa
    have hnil' : sackedBlocksSinceRto (crossingInc inc a' x m).agreed
        (entries (crossingInc inc a' x m).log) = [] := by
      rw [crossingInc_entries, show (crossingInc inc a' x m).agreed = a' from rfl,
        sackedBlocksSinceRto_snoc, hnil a']
      unfold sackHistStep
      dsimp only
      rw [show sackAgreed (proj (entries inc.log)) = false from hsa]
      split
      · simp
      · rfl
    -- the crossing rewinds SND.NXT to the ISS, where SND.UNA is, and a SYN-RECEIVED row is
    -- not in fast recovery
    have firstAfter : TcpLayerTopRowSack.FirstOwed (runsLaw laws) after (crossingInc inc a' x m) := by
      refine TcpLayerTopRowSack.FirstOwed.of_go_back
        (readsAfter.syn_recv_fresh stateAfter).not_fast ?_
      have h1 : after.incarnation.send.una.val = row.incarnation.send.una.val :=
        congrArg UScalar.val unaAfter
      have h2 : after.incarnation.send.next.val = row.incarnation.send.iss.val :=
        congrArg UScalar.val nextAfter
      have h3 : row.incarnation.send.una.val = row.incarnation.send.iss.val :=
        congrArg UScalar.val unaIss
      show after.incarnation.send.next.val ≤ after.incarnation.send.una.val
      omega
    exact sack.of_hist_nil (fun _ => fourTuple) (by rw [hsacked_after]) (fun _ => hnil inc.agreed)
      (fun _ => hnil') firstAfter

/-- `SYN-SENT` crossing `<SYN>` step (`synSent_crossing_step_rel`) upgraded with `RecordsStep`
via `TcpLayerTopRowsInvPlusProc.arrive_process_step_records`. -/
theorem synSent_crossing_step_records
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore} {a' : Agreed}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hst : row.state = .SynSent)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hproc : x.d.action = .process) (hsyn : x.seg.isSyn = true)
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair x m]))
      (Function.update cs (slotRecordId at_ row) (init ++ [crossingInc inc a' x m])))
    (hs'_clk : s'.clock.val = max (callTime now) s.clock.val)
    (hs'_owed : s'.owed = s.owed) (hs'_start : s'.owed_start = s.owed_start)
    (hs'_len : s'.owed_len = s.owed_len) (hs'_key : s'.key = s.key)
    (hs'_turn : s'.turn = s.turn)
    (hs'_rep : s'.reports_owed = (row'.reports.pending || (row.reports.pending || s.reports_owed)))
    (hs'_adv : s'.advice_owed = (row.retrans.negative_advice_owed || s.advice_owed))
    (hs'_dm : s'.deferred_mask = s.deferred_mask) (hs'_da : s'.deferred_at = s.deferred_at)
    (hs'_cnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hs'_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some row'))
    (hgen : row'.generation = row.generation) (hends : row'.ends = row.ends)
    (hst' : row'.state = .SynReceived) (hnow' : row'.now.val ≤ s'.clock.val)
    (hdef' : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (hrep_row : row'.reports = row.reports)
    (hadv_row : row'.retrans.negative_advice_owed = row.retrans.negative_advice_owed)
    (hok : TcpLayerTopDataGeneralProcRow.ProcRowOk mem laws config key s'
      (l ++ [TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair x m])
      at_ row' (crossingInc inc a' x m))
    (hrecords : RowRecords (runsLaw laws) row inc →
      RowRecords (runsLaw laws) row' (crossingInc inc a' x m))
    (hkept : ReopenKept row row')
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let es := [TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair x m]
    TcpTopRel mem laws config key s' (l ++ es) (h ++ [.below b]) ∧
    r.At t es ∧ OnTime r l es t t ∧
    RecordsStep mem laws config key s cs s' (l ++ es) := by
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hps : peerSyn inc.proto = none := peerSyn_none_of_synSent hst hmatch0
  have hinc_mem : inc ∈ cs (slotRecordId at_ row) := by rw [hcs_nm]; simp
  obtain ⟨_, _, _, htr0⟩ := (hR.1 _ hmatch0.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have hnp : TcpLayerTopHandshakeSynSentAgreedBase.NoProc inc.proto :=
    TcpLayerTopHandshakeSynSentAgreed.noProc_of_peerSyn_none
      htr0.events_ok hps
  have hproto := crossingInc_proto inc a' x m
  have hpending : row'.reports.pending = row.reports.pending := by rw [hrep_row]
  have hrows_rep : rowPendingReports row' = rowPendingReports row := by
    unfold rowPendingReports; rw [hrep_row]
  have hrep_eq : s'.reports_owed = (s.reports_owed || row.reports.pending || row'.reports.pending) := by
    rw [hs'_rep, hpending]
    cases row.reports.pending <;> cases s.reports_owed <;> rfl
  have hadv_eq : s'.advice_owed = s.advice_owed := by
    rw [hs'_adv]
    cases hro : s.advice_owed with
    | true => exact Bool.or_true _
    | false => rw [hrel.host_queue.advice_owed_sound hro at_ row hslot]; rfl
  refine arrive_process_step_records (rest := []) (urg := none)
    (hdtw := fun _ => TcpLayerTopInv.DeferredTwLive.of_ne (by rw [hst']; intro h0; cases h0))
    (cs' := Function.update cs (slotRecordId at_ row) (init ++ [crossingInc inc a' x m]))
    (inc' := crossingInc inc a' x m)
    hrel hR hRows hNB hDue hslot hft hcs_nm hmatch0 hxt hb
    (fun _ h0 => by cases h0) (fun _ _ h0 => by cases h0) (fun _ h0 => by cases h0)
    (by simp) (fun n hn => by simp [hn]) hR' rfl ?_ ?_
    hs'_clk hs'_owed hs'_start hs'_len hs'_key hs'_turn hrep_eq hadv_eq hs'_dm hs'_da
    hs'_cnt hs'_other hs'_at hgen hends (by rw [hst']; intro h0; cases h0)
    (by rw [hst']; intro h0; cases h0) hnow' hdef' (fun _ => ⟨hpending, hrows_rep⟩)
    (fun _ h0 => by cases h0) hadv_row hok hrecords hkept
  · rw [hproto]; exact crossing_syns hnp x hproc hsyn hmatch0.our_syns_ws
  · intro _; rw [hproto]
    exact (fun h0 => ⟨h0.1, fun idx r0 hi hn hle => Or.inl (h0.2 idx r0 hi hn hle)⟩)
      (crossing_acks _ _ _ hnp x _ hxt)

/-- `TcpLayerTopDataGeneralGo.arrive_process_step_rel_of_out` upgraded with `RecordsStep`
via `TcpLayerTopRowsInvPlusProc.arrive_process_step_records`. -/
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
    (hout : TcpLayerTopDataGeneralGo.ProcOut mem laws config key s' cs l
      ((tcpHostForm config.receive_bytes key).clock l now) at_ row row' init inc x m rest inc' urg)
    (hs'_clk : s'.clock.val = max (callTime now) s.clock.val)
    (hs'_owed : s'.owed = s.owed) (hs'_start : s'.owed_start = s.owed_start)
    (hs'_len : s'.owed_len = s.owed_len) (hs'_key : s'.key = s.key)
    (hs'_turn : s'.turn = s.turn)
    (hs'_rep : s'.reports_owed = (s.reports_owed || row.reports.pending || row'.reports.pending))
    (hs'_adv : s'.advice_owed = s.advice_owed)
    (hs'_dm : s'.deferred_mask = s.deferred_mask) (hs'_da : s'.deferred_at = s.deferred_at)
    (hs'_cnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hs'_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some row'))
    (hrecords : RowRecords (runsLaw laws) row inc → RowRecords (runsLaw laws) row' inc')
    (hkept : ReopenKept row row')
    (hss : row.state ≠ .SynSent ∨ row'.state ≠ .TimeWait := by proc_ss)
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let es := TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair x m :: rest
    TcpTopRel mem laws config key s' (l ++ es) (h ++ [.below b]) ∧
    r.At t es ∧ OnTime r l es t t ∧
    RecordsStep mem laws config key s cs s' (l ++ es) := by
  have hclk_t : (tcpHostForm config.receive_bytes key).clock l now = max (callTime now) s.clock.val := by
    unfold tcpHostForm HostCalls.form; dsimp only [Rfc.clock]
    have hlat : (tcpHostForm config.receive_bytes key).latest l = s.clock.val :=
      hrel.clock_inv.clock_eq.symm
    change max (callTime now) ((tcpHostForm config.receive_bytes key).latest l) = max (callTime now) s.clock.val
    rw [hlat]
  refine arrive_process_step_records
    (hdtw := TcpLayerTopDataGeneralGo.procOut_deferredTwLive hrel hNB hslot hft hcs_nm hmatch0 hout
      (by
        have h2 := TcpLayerTopDataKept.latest_le_clock (receiveBytes := config.receive_bytes)
          (key := key) l now
        rw [← hrel.clock_inv.clock_eq] at h2
        exact h2) hss)
    (cs' := Function.update cs (slotRecordId at_ row) (init ++ [inc'])) (init := init) (urg := urg)
    hrel hR hRows hNB hDue hslot hft hcs_nm hmatch0 hout.time hb hout.rest_internal ?_ hout.rest_urgent
    (by simp) (fun n hn => by simp [Function.update, hn]) hout.reads hout.carried hout.syns
    hout.acks hs'_clk hs'_owed hs'_start hs'_len hs'_key hs'_turn hs'_rep hs'_adv hs'_dm hs'_da
    hs'_cnt hs'_other hs'_at hout.gen hout.ends hout.not_closed hout.not_listen
    (by rw [hs'_clk, ← hclk_t]; exact hout.now_le) hout.deferred hout.reports_none hout.reports_some
    hout.advice hout.ok hrecords hkept
  intro hnone e he r0 hr
  obtain ⟨n, hn, -⟩ := hout.rest_reports e he r0 hr
  rw [hnone] at hn; cases hn

end

#print axioms tcpTopInvPlus_of_rowsEquiv
#print axioms connRst_step_records_rstTx
#print axioms crossing_path_sack
#print axioms synSent_crossing_step_records
#print axioms arrive_process_step_records_of_out
end TcpLayerTopRowsInvPlusArriveSynSent
