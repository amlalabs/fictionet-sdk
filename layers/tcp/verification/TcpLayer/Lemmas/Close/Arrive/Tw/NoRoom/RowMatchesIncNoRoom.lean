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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Spec.ReopenFromTimeWaitFrameSpec
import TcpLayer.Lemmas.Close.Arrive.Tw.NoRoom.RestoreRowOf
import TcpLayer.Lemmas.Close.Arrive.Tw.Rfc.State
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Endpoint
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Frame.Events
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Handshake.Conn.Rst.Step.AckDeadlinesSnocRst
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Resumed
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs.End
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Sack.Newest
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Send.Rfc
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Conn.TimersNone
import TcpLayer.Inv.TopInv.RowClauses.Frame

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopCloseArriveSpec TcpLayerTopCloseArriveCommon
open TcpLayerTopFrame (Fld Obs Part RxQuiet TxQuiet appendOwn_agreed appendOwn_start)
open TcpLayerTopHandshakeSynRecvEndNextResumed (restoredRow)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTwNoRoom

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- The restored TIME-WAIT row `c` against the record's log after the zero-room
SYN `x` (`replyRst`) and its reset `tx`. -/
theorem rowMatchesInc_noRoom
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {l evs : List (CallsEv Msg)} {nm : Nat} {row c : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {tx : Tx} {more : SendMore}
    (hst : row.state = .TimeWait)
    (hm : RowMatchesInc lwB lwE l nm row inc)
    (hb : TcpLayerTopFrame.RowBounds row)
    (hrx : RxQuiet inc.agreed inc.proto x)
    (htx : TxQuiet inc.agreed (inc.proto ++ [.received x]) tx)
    (hev : ∀ h0 ∈ toHostLog evs, TcpLayerTopFrame.NonOpenOf nm h0)
    (howed : owedReplies inc.agreed ((inc.proto ++ [.received x]) ++ [.sent tx]) =
      owedReplies inc.agreed inc.proto)
    (hno' : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries (TcpLayerTopFrame.Inc.appendOwn inc [.entry (.received x m), .entry (.sent tx more)]).log)
      inc.start.isReopened)
    (hts' : row.agreed.stamps = conn.Stamps.On →
      ∀ tc, tsState inc.agreed (inc.proto ++ [.received x]) = some tc →
        tc.st.tsRecent = UInt32.ofNat row.ts_recent.val ∧
        tc.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧
        tc.lastRecordMs = row.recv_cold.ts_recent_at.val ∧
        (tc.st.tsRecentValid = false →
          TcpProtoSpec.tsIdleLimitMs < c.now.val - row.recv_cold.ts_recent_at.val) ∧
        row.last_ack_sent.val ≤ row.recv.next.val ∧
        row.recv.edge.val - row.last_ack_sent.val ≤ 1073741824)
    (hece' : eceOn (inc.proto ++ [.received x]) = true ↔ row.ecn.ece_owed = true)
    (hsame : ∀ p, p ∉ restoreParts → p.Same row c)
    (hsb : row.send_buffer.len = 0#usize) (hsbc : c.send_buffer.len = 0#usize)
    (hrb : row.recv_buffer.len = 0#usize) (hrbc : c.recv_buffer.len = 0#usize)
    (hearly : row.early.len = 0#usize) (hearlyc : c.early.len = 0#usize)
    (hlh : row.last_heard.val ≤ c.last_heard.val)
    (hkf : row.keep_alive_from.val ≤ c.keep_alive_from.val)
    (hack0 : row.ack_owed = false)
    (hprobes : c.probes_unanswered.val ≤ row.probes_unanswered.val)
    (hecs : c.ecn.ece_owed = row.ecn.ece_owed ∧ c.ecn.cwr_owed = row.ecn.cwr_owed ∧
      c.ecn.reduced_until = row.ecn.reduced_until)
    (hx_rst : x.d.action = .replyRst) :
    RowMatchesInc lwB lwE (l ++ evs) nm c
      (TcpLayerTopFrame.Inc.appendOwn inc [.entry (.received x m), .entry (.sent tx more)]) := by
  have hqr := htx.quiet
  have hne : x.d.action ≠ .process := hrx.ne_process
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hne_ss : row.state ≠ .SynSent := by rw [hst]; intro h; cases h
  have same (p : Part) (hp : p ∉ restoreParts := by decide) : p.Same row c := hsame p hp
  have cst : c.state = .TimeWait := (same .state).trans hst
  have e_una : c.send.una = row.send.una := same .sendUna
  have e_max : c.send.max = row.send.max := same .sendMax
  have e_iss : c.send.iss = row.send.iss := same .sendIss
  have e_fin : c.send.fin = row.send.fin := same .sendFin
  have e_agreed : c.agreed = row.agreed := same .agreed
  have e_ends : c.ends = row.ends := same .ends
  have e_cong : c.congestion = row.congestion := same .congestion
  have e_rxw1 : c.has_rx_ack_window = row.has_rx_ack_window := (same .rxAckWindow).1
  have e_rxw2 : c.last_rx_ack_window = row.last_rx_ack_window := (same .rxAckWindow).2
  have cft : HasFourTuple c.state := by rw [cst]; trivial
  have hp2 : (TcpLayerTopFrame.Inc.appendOwn inc
      [.entry (.received x m), .entry (.sent tx more)]).proto =
      (inc.proto ++ [.received x]) ++ [.sent tx] := by
    rw [TcpLayerTopFrame.appendOwn_proto, List.append_assoc]; rfl
  have hent2 : entries (TcpLayerTopFrame.Inc.appendOwn inc
      [.entry (.received x m), .entry (.sent tx more)]).log =
      (entries inc.log ++ [.received x m]) ++ [.sent tx more] := by
    rw [TcpLayerTopFrame.appendOwn_entries, List.append_assoc]; rfl
  have hk := TcpLayerTopFrame.rxTx_kept (nm := nm) (l := l) (mx := m) (mt := more) hrx htx hev
  let keptL : List Obs := .owed :: .obl :: Obs.names :: Obs.awaits :: TcpLayerTopFrame.rxKept
  have hlog : ∀ o ∈ keptL, o.Kept nm l inc (l ++ evs) [.entry (.received x m), .entry (.sent tx more)] := by
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · simp only [Obs.Kept, TcpLayerTopFrame.keptOf]
      rw [hp2]; exact howed
    rcases List.mem_cons.mp ho with rfl | ho
    · simp only [Obs.Kept, TcpLayerTopFrame.keptOf]
      exact fun _ => hno'
    exact hk o ho
  have lf (f : Fld) (hf : ∀ o ∈ f.logReads, o ∈ keptL := by decide) :=
    Fld.log_frame f hm (fun _ => hb) (fun o ho => hlog o (hf o ho)) (TcpLayerTopFrame.rowMatchesInc_field hm f)
  have htext : textStart c = textStart row := by
    unfold textStart; rw [same .sendUna, same .sendIss]
  have hcong := TcpLayerTopDataArriveRfcCore.cong_observers_snoc_nonProcess inc.agreed (entries inc.log) x m hne
  have hcongq := TcpLayerTopHandshakeSynRecvRstObsEnd.cong_observers_snoc_quiet (a := inc.agreed)
    (tr := entries inc.log ++ [Entry.received x m]) (x := tx) (m := more) (hq := hqr)
  have hecn := TcpLayerTopDataArriveRfcCore.ecn_observers_snoc_nonProcess inc.agreed inc.proto x hne hrx.noCross
  have hecnq := TcpLayerTopHandshakeSynRecvRstObs.ecn_observers_snoc_quiet (a := inc.agreed)
    (p := inc.proto ++ [Event.received x]) (x := tx) (hq := hqr)
  have hunamax : row.send.una = row.send.max := hm.tw_una_max hst
  have hboard : TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len =
      TcpLayerSackInv.boardOf (lwE.view row.early.rows) row.early.len := by
    simp [TcpLayerSackInv.boardOf, hearly, hearlyc]
  have hfin : keptPeerFin c = keptPeerFin row := by
    unfold keptPeerFin
    rw [same .recvFin, same .recvColdFin, same .recvNext, same .recvEdge]
  refine TcpLayerTopFrame.rowMatchesInc_frame hm (fun _ => hb) restoreParts hsame keptL hlog ?_
  frame_rest
  case listen_sync =>
    intro h; rw [cst] at h; cases h
  case syn_sent_syns =>
    intro h; rw [cst] at h; cases h
  case syn_recv_listen_carried =>
    intro h; rw [cst] at h; cases h
  case syn_unacked_no_text =>
    intro _ _ h; rw [cst] at h; cases h
  case retrans_sync =>
    intro _ hlt
    rw [same .sendUna, same .sendMax, hunamax] at hlt
    exact absurd hlt (Nat.lt_irrefl _)
  case sent_before =>
    intro _ y h1 h2
    rw [htext] at h1
    rw [htext, hsbc] at h2
    have h3 := Nat.lt_of_lt_of_le h2 (Nat.min_le_left _ _)
    change y < textStart row + 0 at h3
    omega
  case written_eq =>
    intro _
    have h0 := lf .written_eq (by decide) hft
    rw [htext, hsbc, same .sendMax]
    rw [hsb] at h0
    exact h0
  case send_buf_bytes =>
    intro _
    have h0 := lf .send_buf_bytes (by decide) hft
    try dsimp only [Fld.holds] at h0 ⊢
    obtain ⟨hlen, -⟩ := h0
    rw [hsb] at hlen
    refine ⟨?_, fun k hk => ?_⟩
    · rw [hsbc, htext, same .sendFin, same .sendUna, same .sendIss]; exact hlen
    · rw [hsbc] at hk; exact absurd hk (Nat.not_lt_zero _)
  case recv_buf_bytes =>
    intro _ _
    have h0 := lf .recv_buf_bytes (by decide) hft hne_ss
    try dsimp only [Fld.holds] at h0 ⊢
    obtain ⟨e1, e2, e3, -⟩ := h0
    rw [hrb] at e1
    refine ⟨?_, ?_, ?_, fun k hk => ?_⟩
    · rw [hrbc]; exact e1
    · rw [same .recvNext, same .recvFin, same .recvIrs]; exact e2
    · rw [(same .recvColdUrgent).1, (same .recvColdUrgent).2, same .recvFin, same .recvIrs]; exact e3
    · rw [hrbc] at hk; exact absurd hk (Nat.not_lt_zero _)
  case rcv_sync =>
    dsimp only [Fld.holds]
    rw [same .state, same .recvNext, same .recvFin, same .recvEdge, hboard, hfin]
    exact lf .rcv_sync (by decide)
  case recv_early_bytes =>
    intro _ _ r hr
    rw [hearlyc] at hr
    simp [TcpLayerSackInv.boardOf] at hr
  case early_above_next =>
    intro _ r hr
    rw [hearlyc] at hr
    simp [TcpLayerSackInv.boardOf] at hr
  case early_last_newest =>
    exact TcpLayerTopSackNewest.earlyLastNewest_of_len_zero (by rw [hearlyc]; rfl)
  case ka_owed_rxs_due =>
    intro hft ho hm hp r hr
    have h0 := lf .ka_owed_rxs_due (by decide)
    rw [same .keepAliveOwed] at ho
    rw [same .sendMax, same .sendUna] at hm
    rw [same .state] at hft
    rw [same .keepAliveMs]
    exact le_trans (h0 hft ho hm (Nat.lt_of_lt_of_le hp hprobes) r hr) (same .now)
  case kept_fin_backed =>
    dsimp only [Fld.holds]
    rw [same .state, hboard, hfin, same .recvColdFin]
    exact lf .kept_fin_backed (by decide)
  case alive_sync =>
    intro _
    have h0 := lf .alive_sync (by decide) hft
    obtain ⟨a1, a2, -⟩ := h0
    refine ⟨Nat.le_trans hprobes a1, fun hon => ?_, fun h => absurd cst h, fun h => absurd cst h⟩
    rw [same .idle] at hon
    obtain ⟨b1, b2, b3⟩ := a2 hon
    exact ⟨fun r hr => Nat.le_trans (b1 r hr) hlh, fun r hr => Nat.le_trans (b2 r hr) hkf,
      fun t0 ht0 => Nat.le_trans (b3 t0 ht0) hkf⟩
  case ack_allowance_sync =>
    dsimp only [Fld.holds, appendOwn_agreed]
    intro _ _
    have halw : ackAllowance inc.agreed (inc.proto ++ [.received x]) =
        if (ackAllowance inc.agreed inc.proto).2 then (1, false)
        else ((ackAllowance inc.agreed inc.proto).1 + 1, false) := by
      unfold ackAllowance
      rw [TcpLayerTopCloseArriveOpenFinRfc.withPrefix_snoc_of, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
    rw [hp2, TcpLayerTopHandshakeSynRecvRstObs.ackAllowance_snoc_quiet (hq := hqr), halw,
      same .recvUnack, same .ackOwed, hack0]
    have hle0 := (hm.ack_allowance_sync hft hne_ss).1
    split_ifs with hb'
    · have hz := (hm.ack_allowance_sync hft hne_ss).2.1 hb'
      rw [hz]; exact ⟨by decide, (fun h => by cases h), fun h => by cases h⟩
    · exact ⟨by omega, (fun h => by cases h), fun h => by cases h⟩
  case ack_owed_read =>
    dsimp only [Fld.holds, appendOwn_agreed]
    intro _ _ _ h0
    rw [hp2, TcpLayerTopHandshakeSynRecvRstObs.ackAllowance_snoc_quiet (hq := hqr)] at h0
    have := ackAllowance_snoc_received_pos inc.agreed inc.proto x
    omega
  case ts_sync =>
    dsimp only [Fld.holds, appendOwn_agreed]
    intro _ hs
    rw [same .agreed] at hs
    obtain ⟨p1, p2, p3, p4, p5, p6, _⟩ := hm.ts_sync hft hs
    rw [hp2]
    simp only [TcpLayerTopHandshakeSynRecvRstObs.bytesSent_snoc_quiet (hq := hqr),
      TcpLayerTopDataArriveRfcCore.bytesSent_snoc_rx]
    obtain ⟨st1, st2⟩ := same .sendColdTs
    rw [st1, st2]
    refine ⟨fun hne' => ?_, p2, Nat.le_trans p3 (same .now), p4, p5, p6, fun tc htc => ?_⟩
    · rw [TcpLayerTopHandshakeSynRecvRstObs.tsState_snoc_quiet (hq := hqr), Option.isSome_map]
      exact TcpLayerTopDataArriveRfcCore.tsState_isSome_snoc_nonProcess _ _ _ hne
        (p1 (by rw [← same .state]; exact hne'))
    · rw [TcpLayerTopHandshakeSynRecvRstObs.tsState_snoc_quiet (hq := hqr)] at htc
      obtain ⟨tc1, htc1, rfl⟩ := Option.map_eq_some_iff.mp htc
      rw [same .tsRecent, same .lastAckSent, same .recvColdTs, same .recvNext, same .recvEdge]
      exact hts' hs tc1 htc1
  case ecn_sync =>
    dsimp only [Fld.holds, appendOwn_agreed]
    intro _
    obtain ⟨he1, he2, he3, -, he5, he6, he7, -, he10⟩ := hm.ecn_sync hft
    obtain ⟨se1, se2, se3⟩ := hecs
    rw [hp2, hent2, hecnq.1, hecnq.2.1, hecnq.2.2.1, hecnq.2.2.2.1, hecnq.2.2.2.2,
      hecn.1, hecn.2.1, hecn.2.2.1, hecn.2.2.2, hcongq.2.2.2.2.2, hcong.2.2.2.2.2,
      e_agreed, se1, se2, se3, e_una, TcpLayerTier1.eceDataEnd_congr e_fin e_max,
      TcpLayerTier1.ecnReductionCeiling_congr e_iss e_max,
      TcpLayerTopTimersSendRfc.peerSyn_snoc_sent,
      TcpLayerTopDataArriveRfcCore.peerSyn_snoc_nonProcess _ _ hne]
    exact ⟨he1, he2, he3, hece', he5, he6, he7, fun h => absurd cst h,
      TcpLayerTopInv.reductionWindow_keep he10
        ((TcpLayerTopHandshakeSynRecvRstObsEnd.lastReductionOffset_snoc_quiet _ _ _ _ hqr).trans
          (TcpLayerTopCloseArriveTwRfc.lastReductionOffset_snoc_received _ _ _ _))
        ((TcpLayerTopHandshakeSynRecvRstObsEnd.stream_calls_snoc_quiet inc.agreed _ tx more hqr).2.2.1.trans
          (TcpLayerTopCloseArriveTwRfc.sentNew_snoc_received _ _ _ _))
        ((TcpLayerTopHandshakeSynRecvRstObs.ackedStreamOffset_snoc_quiet _ _ tx hqr).trans
          (TcpLayerTopDataArriveRfcCore.ackedStreamOffset_snoc_nonProcess _ _ _ hne))
        rfl rfl rfl rfl (fun g => Or.imp_right (fun h => by rw [cst] at h; cases h) g)
        (by rw [e_iss])⟩
  case cong_sync =>
    dsimp only [Fld.holds, appendOwn_agreed]
    intro _ hest
    rw [hp2, TcpLayerTopHandshakeSynRecvRstObs.established_snoc_quiet (hq := hqr),
      TcpLayerTopDataArriveRfcCore.established_snoc_nonProcess _ _ _ hne] at hest
    have previous := hm.cong_sync hft hest
    unfold rowCongestionHistory rowPreviousLoss rowAvoidanceHistory rowRepairHistory at previous ⊢
    obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, _⟩ := previous
    have hrx2 : rxs ((inc.proto ++ [.received x]) ++ [.sent tx]) = rxs inc.proto ++ [x] := by
      simp [rxs, List.filterMap_append, Event.rx?]
    have hfx : [x].filter (fun r => r.d.action == .process && r.seg.header.flags.ack) = [] := by
      simp [hne]
    obtain ⟨sl1, sl2, sl3, sl4, sl5, sl6, sl7⟩ := same .sendColdLoss
    simp only [appendOwn_agreed, hent2, hp2, hcongq.1, hcongq.2.1, hcongq.2.2.1, hcongq.2.2.2.1,
      hcongq.2.2.2.2.1, hcong.1, hcong.2.1, hcong.2.2.1, hcong.2.2.2.1,
      TcpLayerTopDataArriveRfcCore.rtoRecoveryPoint_snoc_nonProcess _ _ _ _ hne,
      hrx2, List.filter_append, hfx, List.append_nil,
      e_cong, e_agreed, e_ends, e_una, e_max, e_rxw1, e_rxw2, sl1, sl2, sl3, sl4, sl5, sl6, sl7]
    refine ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, ?_, hc9, hc10, hc11, hc12, ?_, ?_⟩
    · intro ep hep
      obtain ⟨e1, e2, e3, e4, e5, e6, -⟩ := hc8 ep hep
      have hq : ∀ k, (entries inc.log).length ≤ k →
          episodeDataSend inc.agreed
            (entries inc.log ++ ([Entry.received x m] ++ [Entry.sent tx more])) k = false := by
        intro k hk
        have hcase : k - (entries inc.log).length = 0 ∨ k - (entries inc.log).length = 1 ∨
            2 ≤ k - (entries inc.log).length := by omega
        unfold episodeDataSend
        rw [List.getElem?_append_right hk]
        rcases hcase with h | h | h
        · rw [h]; simp
        · rw [h]; simp [streamSend, hqr.rst]
        · have hlen : ([Entry.received x m] ++ [Entry.sent tx more] : List (Entry Msg)).length ≤
              k - (entries inc.log).length := by simp; omega
          rw [List.getElem?_eq_none hlen]
      refine ⟨e1, e2, e3, e4, e5, fun hpos => ⟨(e6 hpos).1, ?_⟩,
        fun _ _ _ _ _ _ _ _ ⟨y, low, high, _⟩ _ => ?_⟩
      · rw [List.append_assoc]; exact (e6 hpos).2.append_quiet hq
      rw [hunamax] at low
      exact (Nat.not_lt.mpr low high).elim
    · intro _ _ _ _ _ _ y low high _
      rw [hunamax] at low
      exact (Nat.not_lt.mpr low high).elim
    · intro _ _ _ _ _ _ _
      refine ⟨fun impossible => (impossible cst).elim, ?_⟩
      intro _ _ _ _ _ _ _ y low high _
      rw [hunamax] at low
      exact (Nat.not_lt.mpr low high).elim
  case cubic_sync =>
    exact fun _ notTimeWait => (notTimeWait cst).elim
  case invalid_ack_sync =>
    intro _ rb k
    have hne_elig : TcpProtoSpec.invalidAckPaceEligible (tcpLocalConfigOf rb k) inc.agreed inc.proto x = false := by
      unfold TcpProtoSpec.invalidAckPaceEligible; simp [hx_rst]
    have hinv : c.incarnation.recv_cold.invalid_ack_at = row.incarnation.recv_cold.invalid_ack_at :=
      hsame .recvColdInvalidAck (by decide)
    rw [TcpLayerTopFrame.appendOwn_agreed, hp2,
      TcpProtoSpec.invalidAckAt_snoc_nonReceived _ _ _ _ (fun _ h => by cases h),
      TcpProtoSpec.invalidAckAt_snoc _ _ 500 rfl]
    simp only [TcpProtoSpec.invalidAckAtStep, hne_elig, Bool.false_eq_true, ↓reduceIte, hinv]
    exact hm.invalid_ack_sync hft rb k

/-- The restored row keeps every part of the row before the tick but `restoreParts`. -/
theorem restore_same {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {lw : PoolProofs.Lawful bR bM} {row live tentative : conn.Conn B E} {now1 : U64} {mask : U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    (pres : TwPreserved row live now1)
    (facts : ReopenNativeFacts lw live tentative decoded seg live.ends now1)
    (can : canReopenTw row seg = true) (state : row.state = .TimeWait)
    (fromTw : row.reopen.from_tw = false)
    (idle : row.idle = conn.Idle.Off ↔ (row.keep_alive_ms = seq.FAR ∧ row.user_timeout_ms = seq.FAR))
    (rto : row.timers.retransmit = seq.FAR) (now : row.now.val ≤ now1.val)
    (kao0 : row.keep_alive_owed = conn.KeepAlive.No) :
    ∀ p, p ∉ restoreParts → p.Same row (restoredRow tentative live.incarnation mask) := by
  obtain ⟨owed0, ack0, -, -, -, -⟩ := canReopen_facts can
  have settings : tentative.settings = row.settings := facts.settings.trans pres.settings
  have ackOwed : live.ack_owed = false := by
    have h := pres.ack_inactive.mpr ⟨owed0, ack0⟩
    exact h.1
  let c := restoredRow tentative live.incarnation mask
  have eSend : c.send = row.send := pres.send
  have eRecv : c.recv = row.recv := pres.recv
  have eRecvCold : c.recv_cold = row.recv_cold := pres.recv_cold
  have eSendCold : c.send_cold = row.send_cold := pres.send_cold
  have eSettings : c.settings = row.settings := settings
  intro p hp
  cases p
  case sendBuffer | recvBuffer | recvEarly | lastHeard | keepAliveFrom | retransState | ecnState | probesUnanswered =>
    exact absurd (by simp [restoreParts]) hp
  case state => show conn.State.TimeWait = row.state; exact state.symm
  case probeAt =>
    show live.incarnation.retrans.probe_at = row.incarnation.retrans.probe_at
    exact congrArg conn.RetransLimits.probe_at pres.retrans
  case resend => exact pres.resend
  case orphaned => exact facts.orphaned.trans pres.orphaned
  case ends => exact pres.ends
  case bound => exact facts.bound.trans pres.bound
  case now => show row.now.val ≤ tentative.now.val; rw [facts.now_eq]; exact now
  case opened => exact pres.opened
  case reopenFromTw => show false = row.reopen.from_tw; exact fromTw.symm
  case agreed => exact pres.agreed
  case offerTs =>
    show TcpLayerUser.connSynTimestampOffer c = TcpLayerUser.connSynTimestampOffer row
    unfold TcpLayerUser.connSynTimestampOffer
    rw [eSendCold, show c.offer_timestamps = row.offer_timestamps from
      congrArg conn.Settings.offer_timestamps eSettings]
  case ecnEnabled => exact pres.ecn_enabled
  case sendIss => show c.send.iss = row.send.iss; rw [eSend]
  case sendUna => show c.send.una = row.send.una; rw [eSend]
  case sendNext => show c.send.next = row.send.next; rw [eSend]
  case sendMax => show c.send.max = row.send.max; rw [eSend]
  case sendWindow => show c.send.window = row.send.window; rw [eSend]
  case sendWl => exact ⟨by rw [eSend], by rw [eSend]⟩
  case sendMaxWindow => show c.send.max_window = row.send.max_window; rw [eSend]
  case sendFin => show c.send.fin = row.send.fin; rw [eSend]
  case recvNext => show c.recv.next = row.recv.next; rw [eRecv]
  case recvEdge => show c.recv.edge = row.recv.edge; rw [eRecv]
  case recvIrs => show c.recv.irs = row.recv.irs; rw [eRecv]
  case recvFin => show c.recv.fin = row.recv.fin; rw [eRecv]
  case recvUrgent => show c.recv.urgent = row.recv.urgent; rw [eRecv]
  case recvUnack => show c.recv.unacknowledged = row.recv.unacknowledged; rw [eRecv]
  case recvColdUrgent => exact ⟨by rw [eRecvCold], by rw [eRecvCold]⟩
  case recvColdTs => show c.recv_cold.ts_recent_at = row.recv_cold.ts_recent_at; rw [eRecvCold]
  case recvColdFin => show c.recv_cold.early_fin = row.recv_cold.early_fin; rw [eRecvCold]
  case recvColdLast => show c.recv_cold.early_last = row.recv_cold.early_last; rw [eRecvCold]
  case recvColdInvalidAck => show c.recv_cold.invalid_ack_at = row.recv_cold.invalid_ack_at; rw [eRecvCold]
  case sendColdTs => exact ⟨by rw [eSendCold], by rw [eSendCold]⟩
  case sendColdLoss =>
    exact ⟨by rw [eSendCold], by rw [eSendCold], by rw [eSendCold], by rw [eSendCold],
      by rw [eSendCold], by rw [eSendCold], by rw [eSendCold]⟩
  case sendColdUrgent => exact ⟨by rw [eSendCold], by rw [eSendCold]⟩
  case crossing => show c.send_cold.crossing = row.send_cold.crossing; rw [eSendCold]
  case rxAckWindow => exact ⟨pres.has_rx_ack_window, pres.last_rx_ack_window⟩
  case tsRecent => exact pres.ts_recent
  case lastAckSent => exact pres.last_ack_sent
  case ackOwed => exact ackOwed.trans owed0.symm
  case nagle => exact congrArg conn.Settings.nagle eSettings
  case ccAlgorithm => exact congrArg conn.Settings.algorithm eSettings
  case retransLimits => exact congrArg conn.Settings.r2_ms eSettings
  case userTimeoutMs => exact congrArg conn.Settings.user_timeout_ms eSettings
  case keepAliveMs => exact congrArg conn.Settings.keep_alive_ms eSettings
  case reportsEnabled => exact congrArg conn.Settings.reports eSettings
  case tos => exact congrArg conn.Settings.tos eSettings
  case hopLimit => exact congrArg conn.Settings.hop_limit eSettings
  case congestion => exact pres.congestion
  case cubic => exact congrArg conn.Cc.cubic pres.cc
  case repair => exact congrArg congestion.Congestion.repair pres.congestion
  case timersAck =>
    show conn.Timers.NONE.ack = row.timers.ack
    rw [ack0]; rewrite [conn.Timers.NONE_eq]; rfl
  case timersRetransmit =>
    show conn.Timers.NONE.retransmit = row.timers.retransmit
    rw [rto]; rewrite [conn.Timers.NONE_eq]; rfl
  case idle =>
    show (if (tentative.settings.keep_alive_ms &&& tentative.settings.user_timeout_ms) = seq.FAR
      then conn.Idle.Off else conn.Idle.On) = row.idle
    rw [settings]
    by_cases far : (row.settings.keep_alive_ms &&& row.settings.user_timeout_ms) = seq.FAR
    · simp only [far, ↓reduceIte]; exact (idle.mpr ((and_eq_far_iff _ _).mp far)).symm
    · simp only [far, ↓reduceIte]
      cases hI : row.idle
      · exact absurd ((and_eq_far_iff _ _).mpr (idle.mp hI)) far
      · rfl
  case keepAliveOwed => exact (pres.probe_clear kao0).trans kao0.symm
  case probeAnswered => exact pres.probe_answered
  case outstandingSince => exact pres.outstanding_since
  case rtt => exact pres.rtt
  case karn => exact pres.karn
  case settingsRead => exact Part.settingsRead_of_eq eSettings

end

section host
open TcpLayerTopFrameHost TcpLayerTopFrameHostDue TcpLayerTopFrameHostRows
open TcpLayerTopDataKept TcpLayerTopDataRelOnTime TcpLayerTopDataGeneralProcEvs
open TcpLayerTopHandshakeConnRstStep (rstInc ackDeadlines_snoc_rst)
open TcpLayerTopHandshakeSynRecvRstRfc (rstTx)
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)} {l evs : List (CallsEv Msg)}
  {tq : Nat} {at_ : Usize} {row c : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc inc2 : Inc Msg}

/-- `ChangedRows` for the restored TIME-WAIT row. -/
theorem changedRows_restore {config : memory.Config} {key : Std.Array U8 32#usize}
    (H : SlotStep mem laws s s' cs cs' l evs tq at_ row c init inc inc2)
    (hRows : RowsInv mem laws config key s cs l)
    (hst : row.state = .TimeWait) (cst : c.state = .TimeWait)
    (cold : ColdMaskSound c)
    (eReset : c.reset = row.reset) (eReports : c.reports = row.reports)
    (eSettings : c.settings = row.settings)
    (eSend : c.send = row.send) (eRecv : c.recv = row.recv) (eAgreed : c.agreed = row.agreed)
    (eEnds : c.ends = row.ends) (eSendCold : c.send_cold = row.send_cold)
    (eCongestion : c.congestion = row.congestion) (eRtt : c.rtt = row.rtt)
    (eIdle : c.idle = row.idle) (eIsn : c.incarnation.isn = row.incarnation.isn)
    (sbuf : c.send_buffer = { row.send_buffer with start := 0#usize, len := 0#usize })
    (rbuf : c.recv_buffer = { row.recv_buffer with start := 0#usize, len := 0#usize })
    (hsb0 : row.send_buffer.len = 0#usize) (hrb0 : row.recv_buffer.len = 0#usize)
    (eEarly : c.early = { row.early with len := 0#usize, dropped := 0#u64 })
    (eSacked : c.sacked = { row.sacked with len := 0#usize, dropped := 0#u64 })
    (r2 : c.retrans.r2_syn_ms = row.retrans.r2_syn_ms)
    (unaSince : c.retrans.una_since = row.retrans.una_since)
    (probeSince : c.retrans.probe_since = row.retrans.probe_since)
    (outSince : c.outstanding_since = row.outstanding_since)
    (chal : c.challenge.count.val ≤ c.settings.challenge_limit.val)
    (eCc : c.cc = row.cc) (eTxSum : c.tx_base_sum = row.tx_base_sum)
    (eTxLen : c.tx_max_len = row.tx_max_len) (eRttConfig : c.rtt_config = row.rtt_config)
    (now : row.now.val ≤ c.now.val) (heard : c.last_heard = c.now) (kaf : c.keep_alive_from = c.now)
    (fromTw : c.reopen.from_tw = false)
    (hmatch' : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ evs) (slotRecordId at_ row) c inc2)
    (hsyns : TcpProtoSpec.crossingSyns inc2.proto = false →
      (∀ s1 ∈ TcpProtoSpec.ourSyns inc2.proto, ∀ s2 ∈ TcpProtoSpec.ourSyns inc2.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
      (∀ s1 ∈ TcpProtoSpec.peerSyns inc2.proto, ∀ s2 ∈ TcpProtoSpec.peerSyns inc2.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty))
    (eNextRtt : c.next_rtt_config = row.next_rtt_config := by first | rfl | assumption) :
    ChangedRows mem laws config key s' cs' (l ++ evs) at_ c inc2 := by
  have hlive : row.state ≠ .Closed := by rw [hst]; intro h; cases h
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hid : slotRecordId at_ c = slotRecordId at_ row := TcpLayerTopFrameHost.recordId_eq H
  have hmatchc : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ evs) (slotRecordId at_ c) c inc2 := by
    rw [hid]; exact hmatch'
  have hwf := hRows.slot_wf at_ row H.slot
  have clive : c.state ≠ .Closed := by rw [cst]; exact conn.State.noConfusion
  have csbl : c.send_buffer.len = row.send_buffer.len := by rw [sbuf, hsb0]
  have crbl : c.recv_buffer.len = row.recv_buffer.len := by rw [rbuf, hrb0]
  have crbs : c.recv_buffer.storage = row.recv_buffer.storage := by rw [rbuf]
  have csbs : c.send_buffer.storage = row.send_buffer.storage := by rw [sbuf]
  have htext : textStart c = textStart row := by unfold textStart; rw [eSend]
  refine
    { toRowClauses := (hRows.rows at_ row H.slot).frame [.coldMask, .coldTx, .coldRx, .recvFin,
        .recvNext, .recvEdge, .recvLen, .earlyLen, .offerTimestamps]
        (by
          row_same <;> first
            | (rw [cst, hst])
            | rw [eReports]
            | rw [eSend]
            | rw [eSendCold]
            | rw [eAgreed])
        (by
          row_rest
          case coldMaskSound =>
            exact cold
          case estRecvFin =>
            exact fun h => absurd cst (by rw [h]; intro h'; cases h')
          case tsOffsetSync =>
            exact (hRows.ts_offset_sync at_ row H.slot).of_stamps (fun _ => hft)
              (by rw [cst]; nofun) eEnds (by rw [eSendCold]) (by rw [eAgreed])
          case preSyncClean =>
            exact ⟨fun h => absurd cst (by rw [h]; intro h'; cases h'),
              fun h => absurd cst (by rw [h]; intro h'; cases h'),
              fun h => absurd cst (by rw [h]; intro h'; cases h')⟩)
      reopen_no_syn_data := fun y m0 hcar =>
        hRows.reopen_no_syn_data _ H.match0.in_names inc (TcpLayerTopFrameHost.inc_mem H) y m0
          (by rw [← H.start_eq, ← H.carried_eq]; exact hcar)
      listen_start_clean := fun next =>
        (TcpLayerTopFrameHostRows.nextStart_ne_listen _ hmatch'.not_ended next).elim
      all_syns_ws := hsyns
      slot_wf := ?_
      closed_inc_ended := fun hno =>
        (hno ⟨at_, _, TcpLayerTopFrameHost.slot_at H, clive, rfl, hmatchc⟩).elim
      reopen_saved_sync := fun _ h => by rw [fromTw] at h; cases h }
  have a1 := hwf.recv_ring
  have a2 := hwf.send_ring
  have a3 := hwf.recv_storage
  have a4 := hwf.send_storage
  have a5 := hwf.early_rows
  have a6 := hwf.sacked_rows
  have a9 := hwf.ack_delay_le
  have a10 := hwf.challenge_le
  have a11 := hwf.keep_alive_ms_ok
  have a12 := hwf.user_timeout_ms_ok
  have a13 := hwf.idle_off_iff
  have hft0 := hwf.connected
  refine ⟨?_, ?_, by rw [crbs]; exact a3, by rw [csbs]; exact a4, by rw [eEarly]; exact a5,
    by rw [eSacked]; exact a6, ?_, ?_, by rw [show c.ack_delay_ms = row.ack_delay_ms from
      congrArg conn.Settings.ack_delay_ms eSettings]; exact a9, chal,
    by rw [show c.keep_alive_ms = row.keep_alive_ms from
      congrArg conn.Settings.keep_alive_ms eSettings]; exact a11,
    by rw [show c.user_timeout_ms = row.user_timeout_ms from
      congrArg conn.Settings.user_timeout_ms eSettings]; exact a12,
    by rw [eSettings]; exact hwf.keep_alive_intvl_ms_ok,
    by rw [eSettings]; exact hwf.keep_alive_probes_ok,
    by rw [eIdle, show c.keep_alive_ms = row.keep_alive_ms from
      congrArg conn.Settings.keep_alive_ms eSettings, show c.user_timeout_ms = row.user_timeout_ms from
      congrArg conn.Settings.user_timeout_ms eSettings]; exact a13,
    fun h => absurd cst (by rw [h]; intro h'; cases h'),
    fun h => absurd cst (by rw [h]; intro h'; cases h'), fun _ => ?_⟩
  · rw [rbuf]; exact ringWf_reset _ _ a1
  · rw [sbuf]; exact ringWf_reset _ _ a2
  · unfold TcpLayerSackInv.SackBoardInv
    rw [eSacked]
    exact TcpLayerSackInv.runs_clear_inv (runsLaw laws) row.sacked _ _ _ rfl
  · rw [eEarly]
    exact TcpLayerSackInv.runs_clear_inv (runsLaw laws) row.early _ _ _ rfl
  · obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18,
      f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, -, -, -, hg⟩ := hft0 hft
    refine ⟨by rw [eSend]; exact f1, by rw [eSend]; exact f2, by rw [eSend]; exact f3,
      by rw [eSend]; exact f4, by rw [eSend]; exact f5,
      slotSpan_of_eqs f6 eSend (by rw [sbuf]; exact Nat.zero_le _) eIsn,
      by rw [eSend]; exact f7, by rw [eSend]; exact f8, by rw [eAgreed]; exact f9,
      by rw [eAgreed]; exact f10, by rw [eRecv]; exact f11, by rw [eRecv]; exact f12,
      by rw [eRecv]; exact f13, by rw [eRecv]; exact f14, by rw [eRecv, eAgreed]; exact f15,
      by rw [eRecv]; exact f16, by rw [eRttConfig]; exact f17, by rw [eRtt]; exact f18,
      by rw [eRtt]; exact f19, by rw [eRtt]; exact f20, by rw [kaf],
      by rw [unaSince]; exact Nat.le_trans f22 now,
      by rw [outSince]; exact Nat.le_trans f23 now, by rw [heard], ?_,
      by rw [eCongestion, eCc]; exact f26, ?_, by rw [eRecv, crbs, crbl]; exact f28,
      by rw [probeSince]; exact f29.imp_right (fun h => Nat.le_trans h now),
      inc2, TcpLayerTopFrameHost.getLast_at H, hmatchc, by rw [H.generation_eq]; exact hg⟩
    · unfold TxChecksumAndMtuOk at f25 ⊢
      rw [eEnds, eTxSum, eTxLen]; exact f25
    · intro at' hfin
      rw [eSend] at hfin
      rw [htext, csbl, eSend]
      exact f27 at' hfin

end host

end TcpLayerTopCloseArriveTwNoRoom

namespace TcpLayerTopRowsInvPlusClose

open TcpLayerTopAssembly
open TcpLayerTopRowRecovery TcpLayerTopRowReads TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusSteps
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveTwClassify TcpLayerTopCloseArriveTwNoRoom
open TcpLayerTopHandshakeConnRstStep (rstInc)

section TwNoRoom
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-- `RowRecords` preserved across `RestoreRow row c` and `rstInc inc x m tx more`. -/
theorem rowRecords_tw_noRoom
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row c : conn.Conn Bf Rn}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} {tx : Tx} {more : SendMore}
    (old : RowRecords lwE row inc)
    (htw : row.state = .TimeWait)
    (R : RestoreRow row c)
    (hest : established inc.agreed inc.proto = true)
    (hprobes0 : c.probes_unanswered = 0#u8)
    (hhandoff : c.retrans.first_handoff = row.retrans.first_handoff)
    (hprobe_seen : c.retrans.probe_seen = row.retrans.probe_seen)
    (hprobe_ans : c.probe_answered = row.probe_answered)
    (hece : c.ecn.ece_owed = row.ecn.ece_owed)
    (hlast_send : row.incarnation.last_send.val ≤ c.incarnation.last_send.val)
    (hchal_win : c.challenge.window_ms = row.challenge.window_ms)
    (hchal_cnt : c.challenge.count.val ≤ row.challenge.count.val)
    (huna_max : row.send.una = row.send.max)
    (hiss_max : row.send.iss.val < row.send.max.val)
    (hu : (sndState inc.agreed inc.proto).una = UInt32.ofNat row.send.una.val)
    (hnxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat row.send.max.val)
    (hx_ne : x.d.action ≠ .process)
    (hnc : crossingSynAck inc.proto x = false)
    (htx_syn : tx.seg.header.flags.syn = false)
    (htx_data : tx.seg.data = [])
    (htx_rst : tx.seg.header.flags.rst = true) (hkarn : c.karn = row.karn) :
    RowRecords lwE c (rstInc inc x m tx more) :=
  ⟨rowRecovery_tw_noRoom old.1 old.2.1.tw_no_handoff htw R hest hhandoff hlast_send
      huna_max hiss_max old.2.1.fast_una_le hu hnxt hx_ne htx_syn htx_data htx_rst hkarn,
   rowReads_tw_noRoom old.2.1 htw R hprobes0 hhandoff hprobe_seen hprobe_ans hece
      hchal_win hchal_cnt hx_ne hnc htx_syn htx_data huna_max
      (fun t => absurd ((old.1.resent_sync (TcpLayerTopRowReads.four_of_timeWait htw)).2.2.2.2 t)
        (by rw [huna_max]; exact Nat.lt_irrefl _)),
   RowPathCong.of_idle (fun _ => R.state),
   RowSackCong.of_empty (first := TcpLayerTopRowSack.FirstOwed.of_none_out (by rw [R.send]; have := congrArg UScalar.val huna_max; omega)) (by rw [R.sacked]; rfl) (fun _ => by
     show sackedBlocksSinceRto inc.agreed (entries (rstInc inc x m tx more).log) = []
     rw [rstInc_entries, TcpLayerTopRowSack.sackedBlocks_append inc.agreed _ _
       (fun e he t h => by
         simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
         rcases he with rfl | rfl <;> cases h)
       (fun e he x' m' h => by
         simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
         rcases he with rfl | rfl
         · cases h
           exact hx_ne
         · cases h)]
     exact old.2.2.2.hist_nil_of_una_eq_max (by rw [htw]; trivial) (by rw [huna_max]))⟩

/-- `LastRecords` preserved across `RestoreRow row c` onto `init ++ [rstInc inc x m tx more]`. -/
theorem lastRecords_tw_noRoom
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row c : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore} {tx : Tx} {more : SendMore}
    (old : LastRecords lwE row (init ++ [inc]))
    (htw : row.state = .TimeWait)
    (R : RestoreRow row c)
    (hest : established inc.agreed inc.proto = true)
    (hprobes0 : c.probes_unanswered = 0#u8)
    (hhandoff : c.retrans.first_handoff = row.retrans.first_handoff)
    (hprobe_seen : c.retrans.probe_seen = row.retrans.probe_seen)
    (hprobe_ans : c.probe_answered = row.probe_answered)
    (hece : c.ecn.ece_owed = row.ecn.ece_owed)
    (hlast_send : row.incarnation.last_send.val ≤ c.incarnation.last_send.val)
    (hchal_win : c.challenge.window_ms = row.challenge.window_ms)
    (hchal_cnt : c.challenge.count.val ≤ row.challenge.count.val)
    (huna_max : row.send.una = row.send.max)
    (hiss_max : row.send.iss.val < row.send.max.val)
    (hu : (sndState inc.agreed inc.proto).una = UInt32.ofNat row.send.una.val)
    (hnxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat row.send.max.val)
    (hx_ne : x.d.action ≠ .process)
    (hnc : crossingSynAck inc.proto x = false)
    (htx_syn : tx.seg.header.flags.syn = false)
    (htx_data : tx.seg.data = [])
    (htx_rst : tx.seg.header.flags.rst = true) (hkarn : c.karn = row.karn) :
    LastRecords lwE c (init ++ [rstInc inc x m tx more]) :=
  old.of_snoc
    (ReopenKept.of_not_synReceived (by rw [R.state]; exact conn.State.noConfusion))
    (fun r => rowRecords_tw_noRoom r htw R hest hprobes0 hhandoff hprobe_seen hprobe_ans hece
      hlast_send hchal_win hchal_cnt huna_max hiss_max hu hnxt hx_ne hnc htx_syn htx_data htx_rst hkarn)
    (.of_state (by rw [R.state]; exact conn.State.noConfusion))

/-- `RecordsInv` preserved across a single-slot `TIME-WAIT` no-room restore step. -/
theorem recordsInv_tw_noRoom {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {at_ : Usize} {row c : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore} {tx : Tx} {more : SendMore}
    (hold : RecordsInv laws s cs)
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hslot : SlotSome mem s at_ row)
    (at_row : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some c))
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hcs'_nm : cs' (slotRecordId at_ row) = init ++ [rstInc inc x m tx more])
    (hcs'_other : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n)
    (htw : row.state = .TimeWait)
    (R : RestoreRow row c)
    (hest : established inc.agreed inc.proto = true)
    (hprobes0 : c.probes_unanswered = 0#u8)
    (hhandoff : c.retrans.first_handoff = row.retrans.first_handoff)
    (hprobe_seen : c.retrans.probe_seen = row.retrans.probe_seen)
    (hprobe_ans : c.probe_answered = row.probe_answered)
    (hece : c.ecn.ece_owed = row.ecn.ece_owed)
    (hlast_send : row.incarnation.last_send.val ≤ c.incarnation.last_send.val)
    (hchal_win : c.challenge.window_ms = row.challenge.window_ms)
    (hchal_cnt : c.challenge.count.val ≤ row.challenge.count.val)
    (huna_max : row.send.una = row.send.max)
    (hiss_max : row.send.iss.val < row.send.max.val)
    (hu : (sndState inc.agreed inc.proto).una = UInt32.ofNat row.send.una.val)
    (hnxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat row.send.max.val)
    (hx_ne : x.d.action ≠ .process)
    (hnc : crossingSynAck inc.proto x = false)
    (htx_syn : tx.seg.header.flags.syn = false)
    (htx_data : tx.seg.data = [])
    (htx_rst : tx.seg.header.flags.rst = true) (hkarn : c.karn = row.karn) :
    RecordsInv laws s' cs' := by
  have hid : slotRecordId at_ c = slotRecordId at_ row :=
    recordId_of_generation R.generation
  refine recordsInv_step hold count other hcs'_other hslot at_row (fun last => ?_)
  rw [hid, hcs'_nm]
  rw [hcs_nm] at last
  exact lastRecords_tw_noRoom last htw R hest hprobes0 hhandoff hprobe_seen hprobe_ans hece
    hlast_send hchal_win hchal_cnt huna_max hiss_max hu hnxt hx_ne hnc htx_syn htx_data htx_rst hkarn

end TwNoRoom
end TcpLayerTopRowsInvPlusClose
