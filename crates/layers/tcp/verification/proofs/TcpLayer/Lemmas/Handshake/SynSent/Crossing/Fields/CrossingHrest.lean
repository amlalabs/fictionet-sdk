import TcpLayer.Lemmas.Handshake.SynSent.WindowOffered
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Common
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Rtt.Fns
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.User.Common
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Fields.CrossingOurFinSeqNone
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Fields.CrossingWindowProbe
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Row.Ok.CrossingRowMatchesInc
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Step
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Spec.ReducedThisWindowSnocNp
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckAgreedSackSync
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckRxUrgentFloor
import TcpLayer.Lemmas.Sack.Newest
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.ClosuresKeptOne
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Lemmas.Frame.SmssLeSendMss

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopFrame
open TcpLayerTopHandshakeSynSentAgreedBase (NoProc noProc_snoc_received sndState_agreed_noProc)
open TcpLayerTopHandshakeSynSentCrossingStep (crossingInc crossingInc_entries crossingInc_proto)
open TcpLayerTopHandshakeSynSentEstFields (SynSentSnd maxWnd_noProc ofNat_succ owedReplies_synAck
  demandedReply_process_ne_rst ackAllowance_snoc_rx)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentCrossingFields

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {a' : Agreed} {x : Rx} {m : RecvMore}

/-! ## Fields -/

theorem crossing_no_owed_rst (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hnp : NoProc inc.proto)
    (hact : x.d.action = .process) :
    Fld.no_owed_rst.holds deviceMtu lwB lwE l' nm row' (crossingInc inc a' x m) := by
  have h0 := rowMatchesInc_field hm .no_owed_rst
  simp only [Fld.holds] at h0 ⊢
  intro o ho
  rw [crossingInc_agreed, crossingInc_proto, owedReplies_synAck hnp hact] at ho
  cases hd : demandedReply a' inc.proto x with
  | none => rw [hd] at ho; exact h0 o ho
  | some r =>
    rw [hd] at ho
    rcases List.mem_append.mp ho with ho | ho
    · exact h0 o ho
    · simp only [List.mem_singleton] at ho
      exact demandedReply_process_ne_rst hact hd o ho.symm

/-- `rx_ack_window_sync`: the `<SYN>` carries no ACK, and the row keeps the
last window it took. -/
theorem crossing_rx_ack_window_sync (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hst : row.state = .SynSent) (hackf : x.seg.header.flags.ack = false)
    (hhas : row'.has_rx_ack_window = row.has_rx_ack_window)
    (hlast : row'.last_rx_ack_window = row.last_rx_ack_window) :
    Fld.rx_ack_window_sync.holds deviceMtu lwB lwE l' nm row' (crossingInc inc a' x m) := by
  have h := rowMatchesInc_field hm .rx_ack_window_sync
  simp only [Fld.holds] at h ⊢
  intro _
  rw [crossingInc_proto, TcpLayerTopHandshakePreEstRxTrace.rxs_snoc_rx, List.filter_append, hhas,
    hlast]
  simp only [List.filter_cons, List.filter_nil, hackf, Bool.and_false, Bool.false_eq_true,
    ↓reduceIte, List.append_nil]
  exact h (by rw [hst]; trivial)

/-- `written_eq`: the received `<SYN>` writes and sends nothing; SND.UNA,
ISS, SND.MAX and the send buffer are the SYN-SENT row's. -/
theorem crossing_written_eq (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hst : row.state = .SynSent) (hnp : NoProc inc.proto)
    (hiss : row'.send.iss = row.send.iss) (huna : row'.send.una = row.send.una)
    (hmx : row'.send.max = row.send.max) (hbuf : row'.send_buffer = row.send_buffer) :
    Fld.written_eq.holds deviceMtu lwB lwE l' nm row' (crossingInc inc a' x m) := by
  have h := rowMatchesInc_field hm .written_eq
  have hts : textStart row' = textStart row := by
    unfold textStart
    rw [huna, hiss]
  simp only [Fld.holds] at h ⊢
  intro _
  rw [crossingInc_entries, TcpLayerTopHandshakePreEstRxTrace.written_snoc_rx,
    TcpLayerTopHandshakePreEstRxTrace.sentNew_snoc_rx, crossingInc_agreed, hts, hbuf, hmx,
    ← TcpLayerTopHandshakeSynSentAgreedUserCommon.sentNew_noProc inc.agreed a'
      (tr := entries inc.log) hnp]
  exact h (by rw [hst]; trivial)

/-- `send_buf_bytes`: the send stream and the row's send side are unchanged. -/
theorem crossing_send_buf_bytes (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hst : row.state = .SynSent)
    (hiss : row'.send.iss = row.send.iss) (huna : row'.send.una = row.send.una)
    (hfinr : row'.send.fin = row.send.fin) (hbuf : row'.send_buffer = row.send_buffer) :
    Fld.send_buf_bytes.holds deviceMtu lwB lwE l' nm row' (crossingInc inc a' x m) := by
  have h := rowMatchesInc_field hm .send_buf_bytes
  have hts : textStart row' = textStart row := by
    unfold textStart
    rw [huna, hiss]
  simp only [Fld.holds] at h ⊢
  intro _
  rw [crossingInc_entries, TcpLayerTopHandshakePreEstRxTrace.sendStream_snoc_rx, hts, hbuf, hiss,
    hfinr, huna]
  exact h (by rw [hst]; trivial)

/-- `retrans_timer_ge_lastSend`: the received `<SYN>` sends nothing, and the
retransmission timer, SND.UNA and SND.MAX are the SYN-SENT row's. -/
theorem crossing_retrans_timer_ge_lastSend (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hst : row.state = .SynSent) (hnp : NoProc inc.proto)
    (hrt : row'.timers.retransmit = row.timers.retransmit)
    (huna : row'.send.una = row.send.una) (hmx : row'.send.max = row.send.max)
    (hnest : established a' (inc.proto ++ [.received x]) = false) :
    Fld.retrans_timer_ge_lastSend.holds deviceMtu lwB lwE l' nm row' (crossingInc inc a' x m) := by
  have h := rowMatchesInc_field hm .retrans_timer_ge_lastSend
  simp only [Fld.holds] at h ⊢
  intro _
  have hno : synRtoReinit tcpEndpointConfig.rto a' (entries inc.log) (.received x m) = false := by
    apply synRtoReinit_false_of_unestablished
    rw [TcpProtoSpec.SendStream.proj_append]
    exact hnest
  rw [crossingInc_entries, crossingInc_agreed, TcpLayerTopHandshakeSynSentDropSpec.lastSend_snoc_rx
    (hno := hno),
    hrt, huna, hmx,
    ← TcpLayerTopHandshakeSynSentAgreedRttFns.lastSend_noProc inc.agreed a' tcpEndpointConfig.rto
      (q := entries inc.log) hnp]
  exact h (by rw [hst]; trivial)

/-- `rto_sync`: before establishment a received segment leaves the RTO, and
the row keeps its RTT state. -/
theorem crossing_rto_sync (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hst : row.state = .SynSent) (hnp : NoProc inc.proto)
    (hnest : established a' (inc.proto ++ [.received x]) = false)
    (hrtt : row'.rtt = row.rtt) :
    Fld.rto_sync.holds deviceMtu lwB lwE l' nm row' (crossingInc inc a' x m) := by
  have h := rowMatchesInc_field hm .rto_sync
  simp only [Fld.holds] at h ⊢
  intro _
  rw [crossingInc_entries, crossingInc_agreed, hrtt]
  refine TcpLayerRtoWhole.stored_kept
    (TcpLayerTopHandshakePreEstRxTrace.rtoAfter_snoc_rx_not_est tcpEndpointConfig.rto a'
      (entries inc.log) x m hnest) (by simp [Entry.isRtt]) ?_
  rw [← TcpLayerTopHandshakeSynSentAgreedRttFns.rtoAfter_noProc inc.agreed a' tcpEndpointConfig.rto
      (q := entries inc.log) hnp,
    ← TcpLayerTopHandshakeSynSentAgreedRttFns.wholeRto_noProc inc.agreed a' tcpEndpointConfig.rto
      (q := entries inc.log) hnp]
  exact h (by rw [hst]; trivial)

/-- `live_sync`: the connection stays live, now in SYN-RECEIVED. -/
theorem crossing_live_sync (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hst : row.state = .SynSent) (hsent : row.send.iss.val < row.send.max.val)
    (hst' : row'.state = .SynReceived) (hact : x.d.action = .process)
    (hph' : phase a' (inc.proto ++ [.received x]) = .synReceived) :
    Fld.live_sync.holds deviceMtu lwB lwE l' nm row' (crossingInc inc a' x m) := by
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have h := rowMatchesInc_field hm .live_sync
  have hph := rowMatchesInc_field hm .phase_eq
  simp only [Fld.holds] at h hph ⊢
  intro _
  refine ⟨?_, fun hs => by rw [hst'] at hs; cases hs⟩
  have hl := (h hft).1
  have hph0 : phase inc.agreed (proj (entries inc.log)) = .synSent := by
    show phase inc.agreed inc.proto = _
    rw [hph]
    unfold rowPhase
    rw [hst]
    simp [hsent]
  have hph1 : phase a' (proj (entries inc.log) ++ [.received x]) = .synReceived := hph'
  have hproj : proj (entries (crossingInc inc a' x m).log) =
      proj (entries inc.log) ++ [.received x] := crossingInc_proto inc a' x m
  unfold connectionLive at hl ⊢
  have hrx : ([Entry.received x m] : List (Entry Msg)).any Entry.openCall = false := by
    simp [Entry.openCall]
  rw [hproj, crossingInc_entries, crossingInc_agreed, crossingInc_start, List.any_append, hrx,
    Bool.or_false, TcpLayerTopHandshakePreEstRxTrace.ended_snoc_rx, hact, hph1]
  rw [hph0] at hl
  revert hl
  generalize (entries inc.log).any Entry.openCall = A
  generalize ended (proj (entries inc.log)) = E
  generalize inc.start.isReopened = R
  cases A <;> cases E <;> cases R <;> decide

/-- `agreed_sync` under an Agreed `a'` with the row's shifts and Timestamps
(as `crossingAgreed` is): the effective send MSS bound named, and no
crossing-options obligation before establishment. -/
theorem crossing_agreed_sync (hs : SynSentSnd row inc) (hnp : NoProc inc.proto)
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = false)
    (hinit : x.seg.isInitialSyn = true)
    (hsm : row'.agreed.send_mss.val ≤
      min a'.sendMss (TcpEffect.deviceMss row'.ends.network deviceMtu).val -
        (match row'.agreed.stamps with | .On => 12 | .Off => 0))
    (hr : a'.rcvShift = row'.agreed.receive_shift.val)
    (hsd : a'.sndShift = row'.agreed.send_shift.val)
    (htsok : a'.tsOk = (match row'.agreed.stamps with | .On => true | .Off => false))
    (hpaws : a'.pawsEnabled = true) :
    Fld.agreed_sync.holds deviceMtu lwB lwE l' nm row' (crossingInc inc a' x m) := by
  simp only [Fld.holds, crossingInc_agreed, crossingInc_proto]
  intro _ _
  refine ⟨hsm, hr, hsd, htsok, hpaws, fun hest _ => ?_⟩
  rw [not_established_crossing hs hnp hact hackf hinit] at hest
  cases hest

/-- The fields `crossingNeeds` lists, for the SYN-RECEIVED row of a bare
crossing `<SYN>`, from the SYN-SENT row, its match, the log facts and the
native row facts below; `ts_sync`, `ecn_sync`, `alive_sync`, `karn_sync` and
`retrans_sync` named, and with timestamps agreed our SYN-SENT offer and the
crossing `<SYN>`'s TSopt (`hstamps`, for `crossing_offers`). -/
theorem crossing_hrest {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} {tolPpm : Nat}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hst : row.state = .SynSent)
    (huna0 : row.send.una = row.send.iss) (hmax : row.send.max.val = row.send.iss.val + 1)
    (hnotSent : ∀ at', row.send.fin ≠ conn.Fin.Sent at')
    (hst' : row'.state = .SynReceived)
    (hnp : NoProc inc.proto) (hact : x.d.action = .process) (answered : x.replyWithheld = false)
    (hackf : x.seg.header.flags.ack = false) (hsyn : x.seg.isSyn = true)
    (hinit : x.seg.isInitialSyn = true) (hq : x.d.queued = [])
    (hrcv : receiveState a' (inc.proto ++ [.received x]) =
      some { next := x.seg.header.seq + 1, queued := x.d.queued, fin := none, finDone := false })
    (howed0 : owedReplies inc.agreed inc.proto = [])
    (hsa0 : sentAcks inc.agreed inc.proto = [])
    (hrs : receivedStream (entries inc.log) = [])
    (hnoCong : ∀ j, congestionNow ((entries inc.log).take j) = none)
    (hpass : passiveOpen (inc.proto ++ [.received x]) = false)
    (hreo : reopenedLog (inc.proto ++ [.received x]) = false)
    (hstart : inc.start = .fresh ∨ inc.start = .listen)
    (hup0 : rcvUpOffset a' (inc.proto ++ [.received x]) = none)
    (hv : ValidTraceUntimed cfgOf secret net tolPpm a' (inc.proto ++ [.received x]))
    (hno : NoPendingEndpointObligations tcpEndpointConfig a' (entries inc.log ++ [.received x m])
      inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt))
    (maxLim : row.send.max.val < seq.LIMIT.val)
    (taken : peerWindow x.seg 0 = row'.send.taken.val) (width : row'.send.taken.val ≤ 65535)
    (edge : row'.send.edge = core.num.U64.saturating_add row.send.una row'.send.taken)
    (hiss : row'.send.iss = row.send.iss) (huna : row'.send.una = row.send.una)
    (hmx : row'.send.max = row.send.max) (hfinr : row'.send.fin = row.send.fin)
    (hbuf : row'.send_buffer = row.send_buffer) (hnext : row'.send.next = row'.send.iss)
    (hwin : peerWindow x.seg 0 = row'.send.window.val)
    (hmw : peerWindow x.seg 0 = row'.send.max_window.val)
    (hwl1 : x.seg.header.seq = UInt32.ofNat row'.send.wl1.val)
    (hwl2 : x.seg.header.ack = UInt32.ofNat row'.send.wl2.val)
    (hirs : x.seg.header.seq = UInt32.ofNat row'.recv.irs.val)
    (hrnext : row'.recv.next.val = row'.recv.irs.val + 1)
    (offered : row'.recv.edge.val ≤ row'.recv.next.val + min row.recv_buffer.size.val 65535)
    (hurg : row'.recv.urgent = row'.recv.next)
    (hrfin : row'.recv.fin = false) (hkf : keptPeerFin row' = none)
    (hefar : row'.recv_cold.early_fin = seq.FAR)
    (hlen0 : row'.recv_buffer.len = 0#usize) (hearly : row'.early.len = 0#usize)
    (hsig : row'.recv_cold.urgent_signaled = false)
    (hunack : row'.recv.unacknowledged = 0#u8) (hackt : row'.timers.ack = seq.FAR)
    (hhas : row'.has_rx_ack_window = row.has_rx_ack_window)
    (hlast : row'.last_rx_ack_window = row.last_rx_ack_window)
    (hrt : row'.timers.retransmit = row.timers.retransmit) (hrtt : row'.rtt = row.rtt)
    (hmss : row'.agreed.receive_mss = TcpEffect.deviceMss row'.ends.network deviceMtu)
    (hopen : row'.opened = conn.Opened.Active) (htw : row'.reopen.from_tw = false)
    (hecn : row'.agreed.ecn = .On → x.seg.isEcnSetupSyn = true)
    (hscale : row'.agreed.scaling = conn.Scaling.On ↔ x.seg.wsValues.isEmpty = false)
    (hshift : row'.agreed.scaling = conn.Scaling.On →
      ∃ sc ∈ x.seg.wsValues, row'.agreed.send_shift.val = effectiveShift sc)
    (hts : row'.agreed.stamps = conn.Stamps.On → x.seg.tsValues ≠ [])
    (hsack : row'.agreed.sack = conn.Sack.On ↔ x.seg.hasSackPermitted = true)
    (hrepair : row'.congestion.repair = .Sack → row'.agreed.sack = .On)
    (hsm : row'.agreed.send_mss.val ≤
      min a'.sendMss (TcpEffect.deviceMss row'.ends.network deviceMtu).val -
        (match row'.agreed.stamps with | .On => 12 | .Off => 0))
    (hsendPos : row'.agreed.send_mss ≠ 0#u64)
    (hcmss : row'.congestion.mss = row'.agreed.send_mss)
    (hr : a'.rcvShift = row'.agreed.receive_shift.val)
    (hsd : a'.sndShift = row'.agreed.send_shift.val)
    (htsok : a'.tsOk = (match row'.agreed.stamps with | .On => true | .Off => false))
    (hpaws : a'.pawsEnabled = true)
    (hTs : Fld.ts_sync.holds deviceMtu lwB lwE l' nm row' (crossingInc inc a' x m))
    (hEcn : Fld.ecn_sync.holds deviceMtu lwB lwE l' nm row' (crossingInc inc a' x m))
    (hAlive : Fld.alive_sync.holds deviceMtu lwB lwE l' nm row' (crossingInc inc a' x m))
    (hKarn : Fld.karn_sync.holds deviceMtu lwB lwE l' nm row' (crossingInc inc a' x m))
    (hRetrans : Fld.retrans_sync.holds deviceMtu lwB lwE l' nm row' (crossingInc inc a' x m))
    (hstamps : row'.agreed.stamps = .On →
      TcpLayerUser.connSynTimestampOffer row = true ∧ (!x.seg.tsValues.isEmpty) = true)
    (hoffer : TcpLayerUser.connSynTimestampOffer row' = TcpLayerUser.connSynTimestampOffer row)
    (hprobes : Part.probes.Same row row') :
    ∀ f ∈ TcpLayerTopHandshakeSynSentCrossingRowOk.crossingNeeds,
      f.holds deviceMtu lwB lwE l' nm row' (crossingInc inc a' x m) := by
  have hsent : row.send.iss.val < row.send.max.val := by omega
  have hs : SynSentSnd row inc :=
    TcpLayerTopHandshakeSynSentEstFields.synSentSnd_of_match hm hst hsent (by omega) huna0
  have hfin := crossing_ourFinSeq_none hm hst hnotSent
  have hph' := phase_snoc_crossing (a' := a') hs hnp hact hackf hsyn hinit hfin
  have hnest := not_established_crossing (a' := a') hs hnp hact hackf hinit
  have hph0 : phase inc.agreed inc.proto = .synSent := by
    have h := rowMatchesInc_field hm .phase_eq
    simp only [Fld.holds] at h
    rw [h]
    unfold rowPhase
    rw [hst]
    simp [hsent]
  have hpass' : passiveOpen (crossingInc inc a' x m).proto = false := by
    rw [crossingInc_proto]
    exact hpass
  have hupv : row'.recv.urgent.val = row'.recv.irs.val + 1 := by
    rw [hurg]
    exact hrnext
  have unacked : (sndState a' (inc.proto ++ [.received x])).synAcked = false := by
    rw [sndState_crossingInc hs hnp hact hackf hinit]
    exact hs.synAcked
  intro f hf
  rw [TcpLayerTopHandshakeSynSentCrossingRowOk.crossingNeeds_eq] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact crossing_no_owed_rst hm hnp hact
  · exact crossing_no_pending_obl hno
  · exact crossing_phase_eq hs hnp hact hackf hsyn hinit hfin hst'
  · exact (TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_syn_recv_fields hopen htw hpass'
      hstart).1
  · exact (TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_syn_recv_fields hopen htw hpass'
      hstart).2.1
  · exact TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_syn_recv_reopen_log htw
      (by rw [crossingInc_proto]; exact hreo)
  · exact (TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_syn_recv_fields hopen htw hpass'
      hstart).2.2.1
  · exact (TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_syn_recv_fields hopen htw hpass'
      hstart).2.2.2
  · exact crossing_agreed_scaling_sync hnp hact hsyn hscale hshift hts
  · exact crossing_agreed_sack_sync hm hst hnp hact hsyn hsack
  · exact fun _ => hrepair
  · exact crossing_live_sync hm hst hsent hst' hact hph'
  · exact crossing_snd_sync hs hnp hact hackf hinit huna0 hmax hiss huna hmx hwin hmw hwl1 hwl2
  · exact crossing_edge_sync hs hnp hact hackf hinit huna0 hiss huna (by omega) taken width edge
  · exact TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_unsent_syn_no_syns
      (by rw [hiss, hmx]; exact hsent)
  · exact crossing_rcv_sync hnp hrcv hq hsa0 hirs hrnext hrfin hkf
  · exact TcpLayerTopHandshakeSynSentWindow.syn_window_offered hm hst hnp hact hsyn (crossingInc_proto inc a' x m) hv
      hirs hrnext (crossing_rcv_sync hnp hrcv hq hsa0 hirs hrnext hrfin hkf) (Nat.le_refl _) offered
  · exact crossing_rx_ack_window_sync hm hst hackf hhas hlast
  · exact crossing_rx_urgent_sync hup0 hsig (by omega)
  · exact crossing_agreed_sync hs hnp hact hackf hinit hsm hr hsd htsok hpaws
  · exact hTs
  · exact crossing_cong_sync hs hnp hact hackf hinit
  · exact hEcn
  · exact crossing_owed_sync hnp hact hph0 howed0 hackf hnext
  · exact TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_receive_mss_ok hmss
  · exact TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_device_mss_sync hsm hsendPos
  · exact TcpLayerTopFrame.smss_le_send_mss_of_eq hcmss
  · exact crossing_syn_ack_peer_sync hnp hsyn hact (by rw [hrnext, ofNat_succ, hirs])
  · exact crossing_ecn_setup_syn_ack hnp hinit hact hecn
  · exact hAlive
  · exact crossing_ack_allowance_sync hunack answered
  · exact crossing_ack_owed_read answered
  · exact crossing_ack_timer_unacked hackt
  · exact hRetrans
  · exact crossing_window_probe_sync hm (by rw [hst]; trivial) (by rw [hst]; nofun) huna0 hprobes unacked
  · exact crossing_rto_sync hm hst hnp hnest hrtt
  · exact crossing_retrans_timer_ge_lastSend hm hst hnp hrt huna hmx hnest
  · exact crossing_last_send_rto hs hnp hact hackf hinit
  · exact hKarn
  · exact crossing_sent_before hs hnp hact hackf hinit huna0 hmax hiss huna hmx hv
  · exact crossing_written_eq hm hst hnp hiss huna hmx hbuf
  · exact crossing_send_buf_bytes hm hst hiss huna hfinr hbuf
  · exact crossing_recv_buf_bytes
      (rcvdData_crossing hnp hrcv) hrs hlen0 hrfin
      hrnext hsig
  · exact TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_recv_early_bytes hearly
  · exact TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_early_above_next hearly
  · exact crossing_kept_fin_backed hkf
  · exact crossing_rx_urgent_floor hup0 (by omega)
  · exact crossing_crossing_offers hm hst hnp hinit hact hstamps
  · exact crossing_syn_recv_crossing_offer hm hst
      (Or.inl (by
        intro hnil
        have h := hph0
        unfold phase at h
        rw [hnil] at h
        split at h
        · cases h
        · split at h
          · cases h
          · simp at h)) hoffer
  · exact fun _ _ => Or.inl hefar
  · exact crossing_syn_unacked_syn_acks hnp hact hinit hv
  · exact TcpLayerTopInv.syn_ack_ts_stamps_of_synSent hm hst (by rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto, TcpLayerTopHandshakePreEstRxTrace.ourSyns_snoc_rx])
  · refine TcpLayerTopInv.syn_ack_ts_offer_of_ourSyns_ne ?_
    rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto, TcpLayerTopHandshakePreEstRxTrace.ourSyns_snoc_rx]
    exact ourSyns_ne_of_sent hm (by rw [hst]; trivial) (by omega)
  · exact crossing_unacked_rx_le hnp hrcv hst'
  · show StreamClosed deviceMtu _ _ _
    rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_entries]
    exact StreamClosed.noCong_snoc hnoCong
      (fun h => by unfold twLive at h; simp only [show proj (entries inc.log) = inc.proto from rfl, TcpLayerTopHandshakeSynSentAgreedEventCommon.timeWait_false _ hnp, Bool.false_and] at h; cases h)
      (TcpLayerTopHandshakeSynSentAgreedEventCommon.established_false _ hnp)
  · exact TcpLayerTopSackNewest.earlyLastNewest_of_len_zero (by rw [hearly]; rfl)
  · intro hft' _ _ hp
    have ha := (hAlive hft').1
    rw [crossingInc_agreed, TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_entries,
      TcpLayerTopHandshakeSynSentEstFields.keepAlivesUnanswered_snoc_proc _ _ _ hact] at ha
    omega

end

end TcpLayerTopHandshakeSynSentCrossingFields

#print axioms TcpLayerTopHandshakeSynSentCrossingFields.crossing_no_owed_rst
#print axioms TcpLayerTopHandshakeSynSentCrossingFields.crossing_rx_ack_window_sync
#print axioms TcpLayerTopHandshakeSynSentCrossingFields.crossing_written_eq
#print axioms TcpLayerTopHandshakeSynSentCrossingFields.crossing_send_buf_bytes
#print axioms TcpLayerTopHandshakeSynSentCrossingFields.crossing_retrans_timer_ge_lastSend
#print axioms TcpLayerTopHandshakeSynSentCrossingFields.crossing_rto_sync
#print axioms TcpLayerTopHandshakeSynSentCrossingFields.crossing_live_sync
#print axioms TcpLayerTopHandshakeSynSentCrossingFields.crossing_agreed_sync
#print axioms TcpLayerTopHandshakeSynSentCrossingFields.crossing_hrest
